import ScalarMpc.ScanBits
import ScalarMpc.ScanReduced

namespace ScalarMpc.Register
open Function
noncomputable section

/-- Deterministic one-tape Turing machine with a two-way infinite tape.
On each state/symbol pair it may halt with a bit. Otherwise it enters a
new state, writes one symbol and moves (none = stay, false = left, true =
right). Both tables are arbitrary. The two symbols for input need not even
be distinct from each other or the blank. -/
structure BinaryTM (Q A : Type) where
  initial : Q
  blank : A
  digit : Bool → A
  halt : Q × A → Option Bool
  move : Q × A → Q × A × Option Bool

namespace BinaryTM
variable {Q A : Type} (M : BinaryTM Q A)

/-- Both stacks have implicit infinite blank suffixes. The right stack
begins with the scanned cell, the left with its immediate neighbour. -/
abbrev Config (Q A : Type) := Q × List A × List A

def start (k : ℕ) : Config Q A := (M.initial,[],(binary k).map M.digit)

def read (s : Config Q A) : Q × A := (s.1,s.2.2.head?.getD M.blank)

def step (s : Config Q A) : Config Q A :=
  let t := M.move (M.read s)
  let l := s.2.1
  let r := s.2.2.tail
  if (M.halt (M.read s)).isSome then s
  else if t.2.2 = some true then (t.1,t.2.1 :: l,r)
  else if t.2.2 = some false then (t.1,l.tail,l.head?.getD M.blank :: t.2.1 :: r)
  else (t.1,l,t.2.1 :: r)

def result (k t : ℕ) := M.halt (M.read (M.step^[t] (M.start k)))

def Returns (k : ℕ) (b : Bool) := ∃ t, M.result k t = some b

lemma frozen {s : Config Q A} {b : Bool} (h : M.halt (M.read s) = some b) : M.step s = s := by
  simp [step,h]

lemma stable {k i j : ℕ} {b : Bool} (hij : i ≤ j) (hi : M.result k i = some b) :
    M.result k j = some b := by
  have stop : M.step (M.step^[i] (M.start k)) = M.step^[i] (M.start k) := M.frozen hi
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hij
  unfold result
  rw [Nat.add_comm,iterate_add_apply,iterate_fixed stop]
  exact hi

section Effective
variable [Primcodable Q] [Primcodable A]

lemma prim_start : Primrec M.start :=
  (Primrec.const M.initial).pair ((Primrec.const []).pair
    (Primrec.list_map prim_binary ((Primrec.dom_finite M.digit).comp Primrec.snd).to₂))

lemma prim_read : Primrec M.read :=
  Primrec.fst.pair (Primrec.option_getD.comp
    (Primrec.list_head?.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const M.blank))

variable [Fintype Q] [Fintype A]

lemma prim_step : Primrec M.step := by
  have ht := (Primrec.dom_finite M.move).comp M.prim_read
  have hq := Primrec.fst.comp ht
  have hx := Primrec.fst.comp (Primrec.snd.comp ht)
  have hd := Primrec.snd.comp (Primrec.snd.comp ht)
  have hl : Primrec (fun s : Config Q A => s.2.1) := Primrec.fst.comp Primrec.snd
  have hr : Primrec (fun s : Config Q A => s.2.2.tail) :=
    Primrec.list_tail.comp (Primrec.snd.comp Primrec.snd)
  have hh := Primrec.option_isSome.comp ((Primrec.dom_finite M.halt).comp M.prim_read)
  have hy := Primrec.option_getD.comp (Primrec.list_head?.comp hl) (Primrec.const M.blank)
  have hw := Primrec.list_cons.comp hx hr
  exact Primrec.ite (Primrec.eq.comp hh (Primrec.const true)) Primrec.id
    (Primrec.ite (Primrec.eq.comp hd (Primrec.const (some true)))
      (hq.pair ((Primrec.list_cons.comp hx hl).pair hr))
      (Primrec.ite (Primrec.eq.comp hd (Primrec.const (some false)))
        (hq.pair ((Primrec.list_tail.comp hl).pair (Primrec.list_cons.comp hy hw)))
        (hq.pair (hl.pair hw))))

lemma prim_result : Primrec₂ M.result := by
  have ht : Primrec (fun p : ℕ × ℕ => M.step^[p.2] (M.start p.1)) :=
    Primrec.nat_iterate Primrec.snd (M.prim_start.comp Primrec.fst)
      (M.prim_step.comp Primrec.snd).to₂
  exact ((Primrec.dom_finite M.halt).comp (M.prim_read.comp ht)).to₂

end Effective

/-- Existence of a terminating computation with the stated answer agrees
exactly with membership in a partial recursive Boolean function. -/
theorem simulation [Fintype Q] [Fintype A] :
    ∃ f : ℕ →. Bool, Partrec f ∧ ∀ k b, b ∈ f k ↔ M.Returns k b := by
  let _ := Primcodable.ofEquiv _ (Fintype.equivFin Q)
  let _ := Primcodable.ofEquiv _ (Fintype.equivFin A)
  refine ⟨_,Partrec.rfindOpt M.prim_result.to_comp,fun k b => ?_⟩
  exact Nat.rfindOpt_mono (f := M.result k) (fun h e => M.stable h e)

end BinaryTM

/-- Every binary-input Turing machine fails to return the correct answer
on a promised instance. The counterexample can be taken from one fixed
family with constant row count. -/
theorem scalar_mpc_turing :
    ∃ m : ℕ, 0 < m ∧ ∀ (Q A : Type) [Fintype Q] [Fintype A] (M : BinaryTM Q A),
      ∃ (k : ℕ) (D : MPCInstance) (T : Vec3 → Vec3),
        Presents k D ∧ Reduced k ∧ D.m = m ∧ D.Realizes T ∧ (∀ i, D.h i = 0) ∧
        (∀ i, D.d i = -1) ∧ D.b = ![0,0,1] ∧
        ¬ ∃ b, M.Returns k b ∧ (b = true ↔ IsGAS T) := by
  classical
  obtain ⟨g,m,hg,h⟩ := scalar_mpc_reduced
  obtain ⟨D,_,_,_,hm,_⟩ := h 0
  refine ⟨m,hm ▸ D.hm,?_⟩
  intro Q A _ _ M
  obtain ⟨f,hf,he⟩ := M.simulation
  by_contra hn
  apply Source.diagonal hf hg.to_comp
  intro e
  obtain ⟨I,T,hp,hk,hi,hr,hh,hd,hb,ht⟩ := h e
  have yes : ∃ b, M.Returns (g e) b ∧ (b = true ↔ IsGAS T) :=
    by_contra fun no => hn ⟨g e,I,T,hp,hk,hi,hr,hh,hd,hb,no⟩
  obtain ⟨b,ho,hc⟩ := yes
  exact ⟨b,(he _ _).mpr ho,hc.trans ht⟩

end
end ScalarMpc.Register
#print axioms ScalarMpc.Register.BinaryTM.simulation
#print axioms ScalarMpc.Register.scalar_mpc_turing
