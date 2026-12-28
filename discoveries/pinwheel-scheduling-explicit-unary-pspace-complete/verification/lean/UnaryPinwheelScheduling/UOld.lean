import UnaryPinwheelScheduling.UCalendar
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}

open PolyBridge.Cal PolyBridge.Win
variable {c : Γ.X → PrescribedCalendar}

lemma blockers {l : Γ.X → LinkSpec} (hk : R Γ (fun x => (l x).k))
    (hq : R Γ (fun x => (l x).q)) (hd : R Γ (fun x => (l x).desig.val)) :
    Dom Γ (fun x => (l x).BlockerIdx) := by
  apply (fin hk).sigma
  intro Δ m v hv
  apply fin
  have e : Tst Δ (fun x => v x = (l (m x)).desig) :=
    key_eq hv (b:=fun x => (l (m x)).desig) (hd.up m)
  exact e.ite ((hk.up m).sub (k 1)) ((hq.up m).sub (k 1))

namespace Calendar
variable (h : Calendar Γ c)
include h
lemma kR {l : ∀ x, L (c x)} (hl : KeyR Γ l) : R Γ (fun x => Cal.k (c x) (l x)) := by
  apply R.optCases (sndK hl)
  · intro Δ m e
    have he (x) : l (m x) = ((l (m x)).1,none) := Prod.ext rfl (e x)
    exact ((h.up m).masters ((fstK hl).up m)).card.congr (fun x => by
      conv => rhs; rw [he x]
      rfl)
  · intro Δ m a ha e
    exact (k 2).congr (fun x => by
      rw [show l (m x) = ((l (m x)).1,some (a x)) from Prod.ext rfl (e x)]
      rfl)

lemma endR {l : ∀ x, L (c x)} (hl : KeyR Γ l)
    {i : ∀ x, Fin (Cal.k (c x) (l x))} (hi : KeyR Γ i) :
    KeyR Γ (fun x => endpoint (c x) (l x) (i x)) := by
  apply R.optCases (sndK hl)
  · intro Δ m e
    have he (x) : (i (m x)).val < Fintype.card (Master (c (m x)) (l (m x)).1) := by
      have a := (i (m x)).isLt
      change (i (m x)).val < Cal.k _ ((l (m x)).1,(l (m x)).2) at a
      have t : Cal.k (c (m x)) (l (m x)) = Fintype.card (Master (c (m x)) (l (m x)).1) := by
        rw [show l (m x) = ((l (m x)).1,none) from Prod.ext rfl (e x)]
        rfl
      exact lt_of_lt_of_eq a t
    apply (((h.up m).masters ((fstK hl).up m)).unrank (fun x => ⟨_,he x⟩) (hi.up m)).congr
    intro x
    have aux (C : PrescribedCalendar) (u : L C) (v : Fin (Cal.k C u))
        (hu : u.2 = none) (b : v.val < Fintype.card (Master C u.1)) :
        indexKey (masterEq C u.1 ⟨_,b⟩) = indexKey (endpoint C u v) := by
      rcases u with ⟨u,_|w⟩
      · rfl
      · cases hu
    exact aux _ _ _ (e x) (he x)
  · intro Δ m a ha e
    have t := (h.up m).rowR ((fstK hl).up m) ha
    have b := (k 1).pair (((fstK hl).up m).pair ha)
    apply (((hi.up m).eq (k 0)).ite t b).congr
    intro x
    have aux (C : PrescribedCalendar) (u : L C) (v : Fin (Cal.k C u))
        (w : A C) (hu : u.2 = some w) :
        (if indexKey v = 0 then indexKey (row C u.1 w)
         else Nat.pair 1 (Nat.pair (indexKey u.1) (indexKey w))) =
        indexKey (endpoint C u v) := by
      rcases u with ⟨u,_|a⟩
      · cases hu
      · obtain rfl := Option.some.inj hu
        simp only [endpoint,apply_ite indexKey]
        rfl
    exact aux _ _ _ _ (e x)
lemma oldBlocks : Dom Γ (fun x => Σ l, (spec (c x) l).BlockerIdx) := by
  apply h.lset.sigma
  intro Δ m l hl
  exact blockers (l:=fun x => spec (c (m x)) (l x)) ((h.up m).kR hl) ((h.up m).qR hl) (k 0)
lemma oldJobs : Dom Γ (fun x => O (c x)) := h.jobs.sum h.oldBlocks
lemma oldPeriod {j : ∀ x, O (c x)} (hj : KeyR Γ j) :
    R Γ (fun x => (oldF (c x)).b (j x)) := by
  apply R.sumCases hj
  · intro Δ m v hv e
    simp only [e]
    apply R.sumCases hv
    · intro Θ u a ha ea
      simp only [ea]
      exact k 2
    · intro Θ u a ha ea
      simp only [ea]
      apply R.sumCases ha
      · intro Λ w b hb eb
        simp only [eb]
        exact k 2
      · intro Λ w b hb eb
        simp only [eb]
        exact h.height.up (m.comp (u.comp w))
  · intro Δ m v hv e
    simp only [e]
    exact ((k 2).mul (h.height.up m)).mul ((h.up m).qR (fstS hv))

lemma oldShift {j : ∀ x, O (c x)} (hj : KeyR Γ j) :
    R Γ (fun x => (oldF (c x)).d (j x)) := by
  apply R.sumCases hj
  · intro Δ m v hv e
    simp only [e]
    apply R.sumCases hv
    · intro Θ u a ha ea
      simp only [ea]
      apply R.sumCases ha
      · intro Λ w b hb eb
        simp only [eb]
        exact (h.up (m.comp (u.comp w))).ascR hb
      · intro Λ w b hb eb
        simp only [eb]
        exact (h.count.up (m.comp (u.comp w))).sub (k 1)
    · intro Θ u a ha ea
      simp only [ea]
      exact k 0
  · intro Δ m v hv e
    simp only [e]
    exact k 0
lemma oldFixed {j : ∀ x, O (c x)} (hj : KeyR Γ j) :
    KeyR Γ (fun x => (oldF (c x)).fixed (j x)) := by
  apply R.sumCases hj
  · intro Δ m v hv e
    simp only [e]
    apply R.sumCases hv
    · intro Θ u a ha ea
      simp only [ea]
      exact k 0
    · intro Θ u a ha ea
      simp only [ea]
      apply R.sumCases ha
      · intro Λ w b hb eb
        simp only [eb]
        exact hb.add (k 1)
      · intro Λ w b hb eb
        simp only [eb]
        have ht : KeyR Λ (fun x => (b x).val) := hb
        exact (sndK ht).add (k 1)
  · intro Δ m v hv e
    simp only [e]
    have hl := fstS hv
    have hb : KeyR Δ (fun x => (v x).2.1) := fstS (sndS hv)
    exact ((h.up m).endR hl hb).add (k 1)
end Calendar
end Loop.U
#print axioms Loop.U.Calendar.oldFixed
#print axioms Loop.U.Calendar.oldJobs
