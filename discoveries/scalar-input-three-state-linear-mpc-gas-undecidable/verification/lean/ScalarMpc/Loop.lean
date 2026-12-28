import Mathlib.Computability.Primrec.List
import Mathlib.Logic.Function.Iterate
namespace ScalarMpc.Register.Source
open List.Vector
noncomputable section
abbrev Store := ℕ → ℕ

/-- Finite syntax, with iteration count sampled only on entry. -/
inductive Block where
  | clear (i : ℕ)
  | inc (i : ℕ)
  | copy (src dst : ℕ)
  | seq (p q : Block)
  | loop (src : ℕ) (p : Block)

namespace Block
def exec : Block → Store → Store
  | .clear i, s => Function.update s i 0
  | .inc i, s => Function.update s i (s i + 1)
  | .copy i j, s => Function.update s j (s i)
  | .seq p q, s => q.exec (p.exec s)
  | .loop i p, s => p.exec^[s i] s

def Under {n} (u : Fin n → ℕ) (b : ℕ) := ∀ i, u i < b
def preserved (b : ℕ) (s t : Store) := ∀ i, i < b → t i = s i
def read {n} (u : Fin n → ℕ) (s : Store) := List.Vector.ofFn fun i => s (u i)

def Implements {n} (f : List.Vector ℕ n → ℕ) :=
  ∀ b (u : Fin n → ℕ), Under u b → ∃ p : Block, ∀ s : Store,
    p.exec s b = f (read u s) ∧ preserved b s (p.exec s)

lemma same {n} {s t : Store} {u : Fin n → ℕ} {b} (hu : Under u b)
    (ht : preserved b s t) : read u t = read u s := by
  unfold read
  exact congrArg List.Vector.ofFn (funext fun i => ht _ (hu i))

lemma args {m n} {g : Fin n → List.Vector ℕ m → ℕ} (hg : ∀ i, Implements (g i))
    (b) (u : Fin m → ℕ) (hu : Under u b) (k : ℕ) (hk : k ≤ n) :
    ∃ p : Block, ∀ s : Store, preserved b s (p.exec s) ∧
      ∀ i : Fin n, i.val < k → p.exec s (b+i.val) = g i (read u s) := by
  induction k with
  | zero => exact ⟨.clear b,fun s => ⟨fun i hi => Function.update_of_ne hi.ne _ _,fun i hi => by omega⟩⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih (by omega)
    obtain ⟨q,hq⟩ := hg ⟨k,hk⟩ (b+k) u (fun i => (hu i).trans_le (by omega))
    refine ⟨.seq p q,fun s => ?_⟩
    obtain ⟨hs,hs'⟩ := hp s
    obtain ⟨ht,ht'⟩ := hq (p.exec s)
    rw [exec]
    refine ⟨fun i hi => (ht' _ (by omega)).trans (hs _ hi),fun i hi => ?_⟩
    by_cases he : i.val = k
    · have ei : i = ⟨k,hk⟩ := Fin.ext he
      subst i
      exact ht.trans (congrArg _ (same hu hs))
    · exact (ht' _ (by omega)).trans (hs' _ (by omega))

lemma compose {m n} {g : Fin n → List.Vector ℕ m → ℕ} {f : List.Vector ℕ n → ℕ}
    (hf : Implements f) (hg : ∀ i, Implements (g i)) :
    Implements fun a => f (List.Vector.ofFn fun i => g i a) := by
  intro b u hu
  obtain ⟨p,hp⟩ := args hg b u hu n le_rfl
  obtain ⟨q,hq⟩ := hf (b+n) (fun i => b+i.val) (fun i => by dsimp; omega)
  refine ⟨.seq p (.seq q (.copy (b+n) b)),fun s => ?_⟩
  obtain ⟨hs,hs'⟩ := hp s
  obtain ⟨ht,ht'⟩ := hq (p.exec s)
  simp only [exec, Function.update_self]
  constructor
  · rw [ht]
    exact congrArg f (congrArg List.Vector.ofFn (funext fun i => hs' i i.isLt))
  · intro i hi
    rw [Function.update_of_ne hi.ne,ht' i (by omega),hs i hi]

lemma proj {n} (i : Fin n) : Implements (fun v : List.Vector ℕ n => v.get i) := by
  intro b u _
  refine ⟨.copy (u i) b,fun s => ⟨?_,fun j hj => Function.update_of_ne hj.ne _ _⟩⟩
  simp [exec,read]

lemma successor : Implements (fun v : List.Vector ℕ 1 => v.head.succ) := by
  intro b u _
  refine ⟨.seq (.copy (u 0) b) (.inc b),fun s => ⟨?_,?_⟩⟩
  · simp [exec,read]
  · intro i hi
    simp [exec,hi.ne]

end Block
end
end ScalarMpc.Register.Source
