import ScalarMpc.Loop
namespace ScalarMpc.Register.Source.Block
open List.Vector
noncomputable section

def indexes {n} (b : ℕ) (u : Fin n → ℕ) : Fin (n+2) → ℕ :=
  Fin.cases b (Fin.cases (b+1) u)

lemma indexes_under {n b} {u : Fin n → ℕ} (hu : Under u b) : Under (indexes b u) (b+2) := by
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [indexes]
  · exact Nat.lt_succ_self (b+1)
  · simpa [indexes] using (hu k).trans_le (show b ≤ b+2 by omega)

lemma read_indexes {n b} {u : Fin n → ℕ} (s : Store) :
    read (indexes b u) s = s b ::ᵥ s (b+1) ::ᵥ read u s := by
  apply List.Vector.ext
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [read,indexes]
  · rw [get_cons_succ,get_cons_zero,read,get_ofFn]; rfl
  · simp [read,indexes]

def recval {n : ℕ} (f : List.Vector ℕ n → ℕ) (g : List.Vector ℕ (n+2) → ℕ)
    (v : List.Vector ℕ n) (k : ℕ) : ℕ :=
  k.rec (f v) fun j a => g (j ::ᵥ a ::ᵥ v)

lemma recursion {n} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (hf : Implements f) (hg : Implements g) :
    Implements fun v : List.Vector ℕ (n+1) => recval f g v.tail v.head := by
  intro b u hu
  let w : Fin n → ℕ := fun i => u i.succ
  have hw : Under w b := fun i => hu i.succ
  obtain ⟨p,hp⟩ := hf (b+1) w (fun i => (hw i).trans_le (by omega))
  obtain ⟨q,hq⟩ := hg (b+2) (indexes b w) (indexes_under hw)
  let init := seq p (clear b)
  let body := seq q (seq (copy (b+2) (b+1)) (inc b))
  refine ⟨seq init (seq (loop (u 0) body) (copy (b+1) b)), fun s => ?_⟩
  let t := fun k : ℕ => body.exec^[k] (init.exec s)
  have inv (k : ℕ) : preserved b s (t k) ∧ t k b = k ∧
      t k (b+1) = recval f g (read w s) k := by
    induction k with
    | zero =>
      obtain ⟨hp₁,hp₂⟩ := hp s
      change preserved b s (init.exec s) ∧ init.exec s b = 0 ∧ init.exec s (b+1) = f (read w s)
      refine ⟨fun i hi => ?_,?_⟩
      · simp only [init,exec,Function.update_of_ne hi.ne]
        exact hp₂ i (by omega)
      · simp [init,exec,hp₁]
    | succ k ih =>
      obtain ⟨he,hi,hv⟩ := ih
      obtain ⟨h₁,h₂⟩ := hq (t k)
      rw [read_indexes,hi,hv,same hw he] at h₁
      have et : t (k+1) = body.exec (t k) := Function.iterate_succ_apply' _ _ _
      rw [et]
      have hidx := h₂ b (by omega)
      refine ⟨fun i hil => ?_,?_,?_⟩
      · have hne : i ≠ b+1 := by omega
        simp only [body,exec,Function.update_of_ne hil.ne,Function.update_of_ne hne]
        exact (h₂ i (by omega)).trans (he _ hil)
      · simp [body,exec,hidx,hi]
      · simp [body,exec,h₁,recval]
  obtain ⟨he,_,hv⟩ := inv (s (u 0))
  have count : init.exec s (u 0) = s (u 0) := (inv 0).1 _ (hu 0)
  have hloop : (loop (u 0) body).exec (init.exec s) = t (s (u 0)) := by
    change body.exec^[(init.exec s (u 0))] (init.exec s) = _
    rw [count]
  rw [exec,exec,exec,hloop]
  refine ⟨?_,fun i hi => (Function.update_of_ne hi.ne _ _).trans (he i hi)⟩
  rw [Function.update_self]
  simp only [read,tail_ofFn,head_ofFn]
  exact hv

theorem compile {n} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) : Implements f := by
  induction hf with
  | zero =>
    intro b u _
    exact ⟨clear b,fun s => ⟨Function.update_self _ _ _,fun i hi => Function.update_of_ne hi.ne _ _⟩⟩
  | succ => exact successor
  | get i => exact proj i
  | comp _ _ _ hp hq => exact compose hp hq
  | prec _ _ hp hq => exact recursion hp hq

end
end ScalarMpc.Register.Source.Block
