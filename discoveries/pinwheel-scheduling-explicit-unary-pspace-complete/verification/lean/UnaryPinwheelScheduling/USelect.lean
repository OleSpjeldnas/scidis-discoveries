import UnaryPinwheelScheduling.UEmit
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}
open Guard
variable {I J : Γ.X → Type} [∀ x, Fintype (I x)] [∀ x, Fintype (J x)]
  [∀ x, Indexer (I x)] [∀ x, Indexer (J x)]
variable (a : Dom Γ I) (b : Dom Γ J) {j : ∀ x, J x}

lemma selectorLits (D E : Type) [Fintype D] [Fintype E] [Indexer E] [Nonempty E] :
    (chooseOne D E).lits = (ls E).map (fun j => posLit (gate D j)) := by
  have nd : (ls E).Nodup := List.nodup_ofFn.mpr (Canon.rank E).symm.injective
  have hi : Function.Injective (fun j : E => posLit (gate D j)) := by
    intro u v e
    apply (Canon.rank E).injective
    apply Fin.ext
    have h := congrArg Fin.val e
    simp only [posLit,gate] at h
    omega
  unfold chooseOne clean
  dsimp only
  have hm : posLit (gate D ((Canon.rank E).symm ⟨0,Fintype.card_pos⟩)) ∈
      (ls E).map (fun j => posLit (gate D j)) := List.mem_map.mpr ⟨_,mem_ls _,rfl⟩
  rw [List.dedup_cons_of_mem hm,(nd.map hi).dedup]
def reqRows {I J : Type} [Fintype I] [Fintype J] [Indexer I] [Indexer J] (j : J)
    (l : List (Req I)) := l.flatMap (generated j)
lemma reqCons {r : ∀ x, Req (I x)} {l : ∀ x, List (Req (I x))}
    (p : Rows Γ (fun x => generated (j x) (r x))) (q : Rows Γ (fun x => reqRows (j x) (l x))) :
    Rows Γ (fun x => reqRows (j x) (r x :: l x)) := p.append q
lemma reqAppend {l t : ∀ x, List (Req (I x))}
    (p : Rows Γ (fun x => reqRows (j x) (l x))) (q : Rows Γ (fun x => reqRows (j x) (t x))) :
    Rows Γ (fun x => reqRows (j x) (l x ++ t x)) := by
  simp only [reqRows,List.flatMap_append]
  exact p.append q
lemma reqMap {D : Γ.X → Type} [∀ x, Fintype (D x)] [∀ x, Indexer (D x)] (h : Dom Γ D)
    {f : ∀ x, D x → Req (I x)}
    (p : ∀ {Δ} (m : Map Δ Γ) (v : ∀ x, D (m x)), KeyR Δ v →
      Rows Δ (fun x => generated (j (m x)) (f (m x) (v x)))) :
    Rows Γ (fun x => reqRows (j x) ((ls (D x)).map (f x))) := by
  simp only [reqRows,List.flatMap_map]
  exact Rows.lsFlat h p

variable [∀ x, Nonempty (J x)]
include a b
lemma Dom.selectRows : Rows Γ (fun x => clauseTestRows (chooseOne (I x) (J x))) := by
  apply Digits.test (a.nR b)
  simp only [digits,selectorLits]
  apply Digits.ofValid (b.card.congr (by simp [ls,values]))
  intro Δ m i hi e
  apply (((k 2).mul (((a.card.add a.card).up m).add hi)).add (k 1)).congr
  intro x
  simp [ls,values,List.getElem_ofFn,gate,posLit,num]
lemma Dom.compiled {F : ∀ x, J x → List (Req (I x))}
    (p : ∀ {Δ} (m : Map Δ Γ) (v : ∀ x, J (m x)), KeyR Δ v →
      Rows Δ (fun x => reqRows (v x) (F (m x) (v x)))) :
    Calendar Γ (fun x => calendarOfCNF (Guard.compile (F x))) := by
  apply boardFromTests a.card b.card
  simp only [testsOf,Guard.compile,List.flatMap_cons,List.flatMap_assoc]
  apply Rows.append (a.selectRows b)
  apply Rows.lsFlat b
  intro Δ m v hv
  exact p m v hv
end Loop.U
#print axioms Loop.U.Dom.compiled
