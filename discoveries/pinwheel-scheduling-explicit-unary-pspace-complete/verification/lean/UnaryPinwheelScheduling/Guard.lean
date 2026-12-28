import UnaryPinwheelScheduling.Canonical
open UnaryPinwheel
noncomputable section
namespace Guard
open scoped Classical
variable {I J : Type}
inductive Req (I : Type)
  | pin (v : I ⊕ I) (b : Bool)
  | copy (src dst : I)
  | ban
  | skip

def holds (x y : I → Bool) : Req I → Prop
  | .pin v b => Sum.elim x y v = b
  | .copy i j => x i = y j
  | .ban => False
  | .skip => True

def Sat (x y : I → Bool) (l : List (Req I)) := ∀ a ∈ l, holds x y a

def ls (α : Type) [Fintype α] [Canon.Indexer α] := Canon.values α
@[simp] lemma mem_ls [Fintype I] [Canon.Indexer I] (i : I) : i ∈ ls I := Canon.complete _
@[simp] lemma len_ls [Fintype I] [Canon.Indexer I] : (ls I).length = Fintype.card I := by simp [ls,Canon.values]
variable [Fintype I] [Fintype J]
abbrev num (I : Type) [Fintype I] := Fintype.card I
abbrev N (I J : Type) [Fintype I] [Fintype J] := cnfN (num I) (num J)
abbrev Lit (I J : Type) [Fintype I] [Fintype J] := Fin (2*N I J)

def clean {n : ℕ} (a : Fin (2*n)) (l : List (Fin (2*n))) : Clause n where
  lits := (a::l).dedup
  hne := by
    have h := List.mem_dedup.mpr (show a ∈ a::l from List.mem_cons_self)
    intro he;rw [he] at h;cases h
  hnodup := List.nodup_dedup _

lemma clean_spec {n : ℕ} (a : Fin (2*n)) (l : List (Fin (2*n))) (f : Fin n → Bool) :
    evalClause f (clean a l) ↔ evalLit f a = true ∨ ∃ v ∈ l, evalLit f v = true := by
  constructor
  · rintro ⟨i,h⟩
    have g := List.mem_dedup.mp (List.get_mem (a::l).dedup i)
    rcases List.mem_cons.mp g with e|e
    · exact .inl (e ▸ h)
    · exact .inr ⟨_,e,h⟩
  · intro h
    obtain ⟨x,hx,e⟩ : ∃ x ∈ a::l, evalLit f x = true := by
      rcases h with h|⟨x,hx,e⟩
      · exact ⟨a,by simp,h⟩
      · exact ⟨x,List.mem_cons_of_mem _ hx,e⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_dedup.mpr hx)
    exact ⟨i,hi.symm ▸ e⟩

variable [Canon.Indexer I] [Canon.Indexer J]
def wire (J : Type) [Fintype J] : I ⊕ I → Fin (N I J)
  | .inl i => ⟨(Canon.rank I i).val,by unfold N cnfN num;omega⟩
  | .inr i => ⟨num I + (Canon.rank I i).val,by unfold N cnfN num;omega⟩
def gate (I : Type) [Fintype I] (j : J) : Fin (N I J) :=
  ⟨num I + num I + (Canon.rank J j).val,by unfold N cnfN num;omega⟩

def unpack (x : Fin (num I) → Bool) (i : I) := x (Canon.rank I i)
variable (x y : Fin (num I) → Bool) (z : Fin (num J) → Bool)
omit [Canon.Indexer J] in
lemma at_wire (i : I ⊕ I) :
    packXYZ x y z (wire J i) = Sum.elim (unpack x) (unpack y) i := by
  rcases i with i|i
  · simp [wire,packXYZ,num,unpack]
  · simp [wire,packXYZ,num,unpack]
omit [Canon.Indexer I] in
lemma at_gate (j : J) : packXYZ x y z (gate I j) = unpack z j := by
  simp [gate,packXYZ,num,unpack,show ¬ num I + num I + (Canon.rank J j).val < num I by omega]

def emit (j : J) : Req I → List (Clause (N I J))
  | .pin v b => [clean (negLit (gate I j)) [if b then posLit (wire J v) else negLit (wire J v)]]
  | .copy i k =>
    [clean (negLit (gate I j)) [negLit (wire J (.inl i : I ⊕ I)),posLit (wire J (.inr k : I ⊕ I))],
     clean (negLit (gate I j)) [posLit (wire J (.inl i : I ⊕ I)),negLit (wire J (.inr k : I ⊕ I))]]
  | .ban => [clean (negLit (gate I j)) []]
  | .skip => []

lemma emit_spec (j : J) (a : Req I) :
    (∀ c ∈ emit j a, evalClause (packXYZ x y z) c) ↔
    (unpack z j = true → holds (unpack x) (unpack y) a) := by
  cases a with
  | pin v b =>
    cases b <;> simp [emit,clean_spec,evalLit_posLit,evalLit_negLit,at_gate,at_wire,holds] <;>
      cases unpack z j <;> simp
  | copy i k =>
    simp [emit,clean_spec,evalLit_posLit,evalLit_negLit,at_gate,at_wire,holds]
    cases unpack z j <;> cases unpack x i <;> cases unpack y k <;> simp
  | ban => simp [emit,clean_spec,evalLit_negLit,at_gate,holds]
  | skip => simp [emit,holds]
end Guard
