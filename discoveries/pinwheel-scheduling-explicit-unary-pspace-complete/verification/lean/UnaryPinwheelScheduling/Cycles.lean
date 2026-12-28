import UnaryPinwheelScheduling.Transition
open UnaryPinwheel Guard
noncomputable section
namespace Machine
set_option linter.unusedSectionVars false
open scoped Classical
variable {Q A G : Type} [Fintype Q] [Fintype A] [Fintype G] {p : ℕ}
  [DecidableEq Q] [DecidableEq A] [DecidableEq G] [Canon.Indexer Q] [Canon.Indexer A] [Canon.Indexer G]
variable (M : Program Q A G) (v : Word) (hp : 0 < p)

def nxt {P : ℕ} (hP : 1 ≤ P) (i : Fin P) : Fin P := ⟨(i.val + 1) % P, Nat.mod_lt _ hP⟩

def Cyclic (h : 0 < p) := ∃ (P : ℕ) (hP : 1 ≤ P) (xs : Fin P → Bits p Q A G),
  ∀ i, Edge M v h (xs i) (xs (nxt hP i))

lemma cyc_iff [Nonempty Q] : HasBoolCycle (compile (rules M v hp)) ↔ Cyclic M v hp := by
  constructor
  · rintro ⟨P,hP,xs,h⟩
    exact ⟨P,hP,fun i => unpack (xs i),fun i => (arc ..).mp (h i)⟩
  · rintro ⟨P,hP,xs,h⟩
    refine ⟨P,hP,fun i => pack (xs i),fun i => (arc ..).mpr ?_⟩
    simp only [unpack_pack]
    exact h i

lemma cycle_reset {P : ℕ} (hP : 1 ≤ P) (xs : Fin P → Bits p Q A G)
    (h : ∀ i, Edge M v hp (xs i) (xs (nxt hP i))) :
    ∃ i, xs i = root p (start M v) := by
  let : NeZero P := ⟨by omega⟩
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => val (clock (xs i))) Finset.univ_nonempty
  obtain ⟨o,_,ha⟩ := (edge_spec ..).mp (h i)
  refine ⟨nxt hP i,?_⟩
  unfold Act at ha
  cases he : M.out o.1 with
  | none =>
    rw [he] at ha
    exact False.elim ((not_lt_of_ge (hm (nxt hP i) (Finset.mem_univ _))) ha.2)
  | some b => rw [he] at ha; cases b; exact False.elim ha; exact ha

lemma no_reject (halt : Halts M v p false) (cycle : Cyclic M v hp) : False := by
  obtain ⟨t,ht,hu⟩ := halt
  obtain ⟨P,hP,xs,h⟩ := cycle
  have see (i : ℕ) (hi : i ≤ t) : ∃ j, data (xs j) = repr p (orbit M v i) := by
    induction i with
    | zero =>
      obtain ⟨j,hj⟩ := cycle_reset M v hp hP xs h
      exact ⟨j,by rw [hj];rfl⟩
    | succ i ih =>
      obtain ⟨j,hj⟩ := ih (by omega)
      have a := (edge_repr M v hp _ _ _ hj (hu i (by omega))).mp (h j)
      cases e : M.out (orbit M v i).pc with
      | none => rw [e] at a;exact ⟨nxt hP j,a.1⟩
      | some b =>
        rw [steady M v i e t (by omega),e] at ht
        cases ht
        rw [e] at a
        exact False.elim a
  obtain ⟨j,hj⟩ := see t le_rfl
  have a := (edge_repr M v hp _ _ _ hj (hu t le_rfl)).mp (h j)
  rw [ht] at a
  exact a
end Machine
