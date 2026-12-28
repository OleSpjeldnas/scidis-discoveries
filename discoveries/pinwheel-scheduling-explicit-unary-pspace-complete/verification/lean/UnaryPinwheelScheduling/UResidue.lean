import UnaryPinwheelScheduling.UWindow
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}

open PolyBridge.Cal PolyBridge.Win PolyBridge.Free
lemma vacancyFormula (l : LinkSpec) (hd : l.desig.val = 0) (v : Fin l.q) :
    (Canon.vacancy l v).val = if v.val < l.k - 1 then v.val + 1 else 0 := by
  have h := Canon.vacancy_ok l v
  let e := Canon.vacancy l v
  have ze : l.desig = ⟨0,by have := l.hk;omega⟩ := Fin.ext hd
  change v ∈ freeSetOf l e at h
  unfold freeSetOf at h
  change e.val = _
  by_cases he : e = l.desig
  · simp only [he, ↓reduceDIte,Finset.mem_filter,Finset.mem_univ,true_and] at h
    rw [he,hd,ite_eq_right (not_lt.mpr h)]
  · simp only [he, ↓reduceDIte,Finset.mem_singleton] at h
    have hq := congrArg Fin.val h
    have hp : e.val ≠ 0 := fun t => he (Fin.ext (t.trans hd.symm))
    simp only [ze,Equiv.swap_self,Equiv.refl_apply] at hq
    have := e.isLt
    split <;> omega

lemma vacancyR {l : Γ.X → LinkSpec} (hk : R Γ (fun x => (l x).k)) (hd : ∀ x, (l x).desig.val = 0)
    {v : ∀ x, Fin (l x).q} (hv : KeyR Γ v) : KeyR Γ (fun x => Canon.vacancy (l x) (v x)) :=
  ((hv.lt (hk.sub (k 1))).ite (hv.add (k 1)) (k 0)).congr
    (fun x => (vacancyFormula _ (hd x) _).symm)
lemma resR {n t : Γ.X → ℕ} (hn : R Γ n) (ht : R Γ t) (p : ∀ x, 0 < n x) :
    KeyR Γ (fun x => res (p x) (t x)) := by
  apply (ht.mod hn).congr
  intro x
  change _ = (res (p x) (t x)).val
  rw [← Int.ofNat_inj,res_cast,Int.natCast_emod]

variable {c : Γ.X → PrescribedCalendar}
namespace Calendar
variable (h : Calendar Γ c) {t : Γ.X → ℕ}
include h
lemma tagR (ht : R Γ t) : KeyR Γ (fun x => tag (c x) (t x)) := by
  apply h.iset.unique _ (P:=fun x i => t x % (c x).M = (2*i.val) % (c x).M)
  · intro Δ m v hv
    exact ((ht.mod h.height).up m).eq (((k 2).mul hv).mod (h.height.up m))
  · intro x v
    rw [eq_comm (a:=v),tag_iff,day,zero_add]
    rw [show (2:ℤ) = ((2:ℕ):ℤ) from rfl,← Int.natCast_mul,Int.natCast_modEq_iff]
    rfl
lemma vacR {l : ∀ x, L (c x)} (hl : KeyR Γ l) (ht : R Γ t) :
    KeyR Γ (fun x => vac (l x) (t x)) :=
  vacancyR (l:=fun x => spec (c x) (l x)) (h.kR hl) (fun _ => rfl)
    (resR (h.qR hl) ht (fun x => (qspec (c x) (l x)).2.pos))
lemma freeR {g : ∀ x, G (c x)} (hg : KeyR Γ g) (ht : R Γ t) :
    KeyR Γ (fun x => free (g x) (t x)) := by
  have hl : KeyR Γ (fun x => (tag (c x) (t x),g x)) := (h.tagR ht).pair hg
  exact h.endR hl (h.vacR hl ht)
lemma subR (ht : R Γ t) : KeyR Γ (fun x => Win.sub (c x) (t x)) :=
  resR h.tR ht (fun _ => tp _)
lemma freeIdxR {i : ∀ x, Index (c x)} (hi : KeyR Γ i) (ht : R Γ t) :
    KeyR Γ (fun x => freeIdx (i x) (t x)) := by
  have hl : KeyR Γ (fun x => (i x,Win.sub (c x) (t x))) := hi.pair (h.subR ht)
  exact vacancyR (l:=fun x => link (c x) (i x,Win.sub (c x) (t x))) h.kWin (fun _ => rfl)
    (resR (h.qwR hl) ht (fun x => (qs _ _).2.pos))
end Calendar

abbrev primary {c : PrescribedCalendar} (a : A c ⊕ G c) : Job c :=
  .inl (.inl (.inl (.inl a)))
lemma appCases {j : ∀ x, App (c x)} (hj : KeyR Γ j) (F : ∀ x, Job (c x) → ℕ)
    (a : ∀ {Δ} (m : Map Δ Γ) (v : ∀ x, A (c (m x)) ⊕ G (c (m x))), KeyR Δ v →
      R Δ (fun x => F (m x) (primary (v x))))
    (b : ∀ {Δ} (m : Map Δ Γ) (v : ∀ x, Index (c (m x))), KeyR Δ v →
      R Δ (fun x => F (m x) (Win.new _ (v x)))) :
    R Γ (fun x => F x (j x).val) := by
  have t : KeyR Γ (fun x => (j x).val) := hj
  apply R.sumCases t
  · intro Δ m v hv e
    simp only [e]
    apply R.sumCases hv
    · intro Θ u y hy ey
      simp only [ey]
      apply R.sumCases hy
      · intro Λ w z hz ez
        simp only [ez]
        apply R.sumCases hz
        · intro CtxR r s hs es
          simp only [es]
          exact a (((m.comp u).comp w).comp r) s hs
        · intro CtxR r s hs es
          apply (k 0).congr
          intro x
          have q := (j (m (u (w (r x))))).2
          simp only [e,ey,ez,es] at q
          generalize s x = d at q; cases d <;> cases q
      · intro Λ w z hz ez
        apply (k 0).congr
        intro x
        have q := (j (m (u (w x)))).2
        simp only [e,ey,ez] at q
        cases q
    · intro Θ u y hy ey
      simp only [ey]
      exact b (m.comp u) y hy
  · intro Δ m v hv e
    apply (k 0).congr
    intro x
    have q := (j (m x)).2
    simp only [e] at q
    generalize v x = d at q; cases d <;> cases q
end Loop.U
#print axioms Loop.U.Calendar.freeIdxR
