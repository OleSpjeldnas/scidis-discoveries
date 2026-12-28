import UnaryPinwheelScheduling.Guard
open UnaryPinwheel
noncomputable section
namespace Guard
open scoped Classical
variable {I J : Type} [Canon.Indexer I] [Fintype I] [Fintype J] [Nonempty J] [Canon.Indexer J]
def chooseOne (I J : Type) [Fintype I] [Fintype J] [Nonempty J] [Canon.Indexer J] : Clause (N I J) :=
  clean (posLit (gate I ((Canon.rank J).symm ⟨0,Fintype.card_pos⟩))) ((ls J).map fun j => posLit (gate I j))
def compile (R : J → List (Req I)) : CNFRelation (num I) (num J) where
  hpos := by have h := Fintype.card_pos (α:=J);unfold cnfN num;omega
  clauses := chooseOne I J :: (ls J).flatMap (fun j => (R j).flatMap (emit j))

omit [Canon.Indexer I] in
lemma one (x y : Fin (num I) → Bool) (z : Fin (num J) → Bool) :
    evalClause (packXYZ x y z) (chooseOne I J) ↔ ∃ j : J, unpack z j = true := by
  simp [chooseOne,clean_spec,evalLit_posLit,at_gate]
  exact fun h => ⟨_,h⟩

lemma selected (R : J → List (Req I)) (x y : Fin (num I) → Bool) (z : Fin (num J) → Bool) :
    evalCNF (compile R) (packXYZ x y z) ↔
    (∃ j : J, unpack z j = true) ∧
      ∀ j : J, unpack z j = true → Sat (unpack x) (unpack y) (R j) := by
  simp only [evalCNF,compile,List.forall_mem_cons,one,List.forall_mem_flatMap,mem_ls,true_implies,
    emit_spec,Sat]
  exact and_congr_right fun _ => ⟨fun h j e a ha => h j a ha e,fun h j a ha e => h j e a ha⟩

def pack (v : I → Bool) (i : Fin (num I)) := v ((Canon.rank I).symm i)
@[simp] lemma unpack_pack (v : I → Bool) : unpack (pack v) = v := by
  funext i; simp [pack,unpack]
@[simp] lemma pack_unpack (v : Fin (num I) → Bool) : pack (unpack (I:=I) v) = v := by
  funext i;simp [pack,unpack]

theorem arc (R : J → List (Req I)) (x y : Fin (num I) → Bool) :
    boolArc (compile R) x y ↔ ∃ j, Sat (unpack x) (unpack y) (R j) := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨⟨j,e⟩,k⟩ := (selected ..).mp h
    exact ⟨j,k j e⟩
  · rintro ⟨j,h⟩
    refine ⟨pack (fun t : J => decide (t = j)),(selected ..).mpr ?_⟩
    rw [unpack_pack]
    exact ⟨⟨j,by simp⟩,fun t e => by obtain rfl := of_decide_eq_true e;exact h⟩

def mass {n} (cs : List (Clause n)) := (cs.map fun c => c.lits.length+3).sum
@[simp] lemma mass_cons {n} (c : Clause n) (cs : List (Clause n)) :
    mass (c::cs) = c.lits.length + 3 + mass cs := rfl
lemma clean_le {n} (a : Fin (2*n)) (l : List (Fin (2*n))) :
    (clean a l).lits.length ≤ l.length + 1 := (List.dedup_sublist _).length_le
omit [Nonempty J] in
lemma emit_le (j : J) (a : Req I) : mass (emit j a) ≤ 12 := by
  have h {n} (l : List (Fin (2*n))) (x : Fin (2*n)) (hl : l.length ≤ 2) :
      (clean x l).lits.length + 3 ≤ 6 := by have := clean_le x l; omega
  cases a with
  | copy i k =>
    simp only [emit,mass_cons]
    exact Nat.add_le_add (h _ _ (by simp)) (Nat.add_le_add (h _ _ (by simp)) (le_refl 0))
  | pin v b =>
    simp only [emit,mass_cons]
    exact (h _ _ (by simp)).trans (by decide)
  | ban =>
    simp only [emit,mass_cons]
    exact (h _ _ (by simp)).trans (by decide)
  | skip => exact Nat.zero_le _
lemma flat_le {n : ℕ} {α : Type} (l : List α) (f : α → List (Clause n)) (k : ℕ)
    (h : ∀ a, mass (f a) ≤ k) : mass (l.flatMap f) ≤ l.length * k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_cons,Nat.succ_mul,add_comm]
    simpa [mass] using Nat.add_le_add (h a) ih

theorem compile_le (R : J → List (Req I)) (k : ℕ) (hk : ∀ j, (R j).length ≤ k) :
    mass (compile R).clauses ≤ num J + 4 + num J * (k * 12) := by
  apply Nat.add_le_add
  · unfold chooseOne
    have h := clean_le (posLit (gate I ((Canon.rank J).symm ⟨0,Fintype.card_pos⟩))) ((ls J).map fun j => posLit (gate I j))
    simp only [List.length_map,len_ls] at h
    unfold num
    dsimp only
    omega
  · conv_rhs => lhs; rw [show num J = (ls J).length from len_ls.symm]
    exact flat_le _ _ _ (fun j => (flat_le _ _ 12 (emit_le j)).trans (Nat.mul_le_mul_right _ (hk j)))
end Guard
#print axioms Guard.arc
#print axioms Guard.compile_le
