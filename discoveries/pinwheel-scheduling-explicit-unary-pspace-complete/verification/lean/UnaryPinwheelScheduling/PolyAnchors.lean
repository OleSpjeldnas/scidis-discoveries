import UnaryPinwheelScheduling.PolyPeriodic
import UnaryPinwheelScheduling.PolyShadow
import UnaryPinwheelScheduling.PolyEmit
noncomputable section
namespace PolyBridge.Free
open UnaryPinwheel Win
open scoped Classical
set_option maxHeartbeats 1200000
variable {c : PrescribedCalendar}
structure Solid (c : PrescribedCalendar) where
  phase : All c → ℤ
  column : Hard c → Name c
  app : App c → ℤ → Name c
  asc : ∀ j t, t ≡ phase (.inl j) [ZMOD (span (.inl j):ℤ)] →
    (app j (t+span (.inl j))).val ≤ (app j t).val + delta (.inl j)
  inj : ∀ t i j, t ≡ phase i [ZMOD (span i:ℤ)] → t ≡ phase j [ZMOD (span j:ℤ)] →
    Sum.elim (fun a => app a t) column i = Sum.elim (fun a => app a t) column j → i = j

theorem solid (h : PW (word c)) : Nonempty (Solid c) := by
  obtain ⟨S⟩ := (ordinaryDaily_iff_PW_dailyToPinwheelWord (ordinary c)).2 h
  obtain ⟨R,_,hr⟩ := rigid_run S
  let e := (enum c).symm
  let f := fun i => R.phase (e i)
  let g := fun i => R.hour (e i)
  have b (i) : (ordinary c).b (e i) = span i := congrArg span ((enum c).apply_symm_apply i)
  have d (i) : (ordinary c).d (e i) = delta i := congrArg delta ((enum c).apply_symm_apply i)
  have due (i t) (ht : t ≡ f i [ZMOD (span i:ℤ)]) :
      t % (ordinary c).b (e i) = R.phase (e i) := by
    rw [←b] at ht
    exact Eq.trans ht (Int.emod_eq_of_lt (R.hphase_lo (e i)) (R.hphase_hi (e i)))
  let a := fun j => g (.inl j)
  let k := fun i => g (.inr i) (f (.inr i))
  have atH (i t) (ht : t ≡ f i [ZMOD (span i:ℤ)]) :
      g i t = Sum.elim (fun j => a j t) k i := by
    cases i with
    | inl j => rfl
    | inr j => exact hr _ (by rw [d];rfl) t (due _ _ ht)
  refine ⟨⟨f,k,a,?_,?_⟩⟩
  · intro j t ht
    have u := R.hascent _ _ (due _ _ ht)
    rw [b,d] at u;exact u
  · intro t i j h g he
    exact e.injective (R.hdistinct _ _ _ (due _ _ h) (due _ _ g)
      ((atH _ _ h).trans (he.trans (atH _ _ g).symm)))

namespace Solid
variable (S : Solid c)
def θ (i : Hard c) := S.phase (.inr i)
def per (i : Hard c) := span (.inr i)
lemma excl {i j : Hard c} (he : S.column i = S.column j)
    {t : ℤ} (hi : t ≡ S.θ i [ZMOD (per i:ℤ)]) (hj : t ≡ S.θ j [ZMOD (per j:ℤ)]) :
    i = j := Sum.inr.inj (S.inj _ _ _ hi hj he)
lemma meet {i j : Hard c} (he : S.column i = S.column j)
    (hc : (per i).Coprime (per j)) : i = j := by
  obtain ⟨t,u,v⟩ := crt_two_int (span_pos _) (span_pos _) hc (S.θ i) (S.θ j)
  exact S.excl he u v

abbrev IY (x : Name c) := Fin (Y c - 1) × Fin (P c x - 1)
def ax (x : Name c) (i : Fin (X c - 1)) : Hard c :=
  ⟨x,first (pp c x).pos,.inl i⟩
def ay (x : Name c) (i : IY x) : Hard c :=
  ⟨x,plus i.2,.inl ⟨i.1.val,by simp only [axis,plus,Nat.add_one_ne_zero,ite_false];exact i.1.isLt⟩⟩
lemma px (x : Name c) (i : Fin (X c - 1)) : per (ax x i) = X c * P c x := mul_comm _ _
lemma py (x : Name c) (i : IY x) : per (ay x i) = Y c * P c x := by
  simp only [per,ay,span,len,axis,plus,Nat.add_one_ne_zero,ite_false,mul_comm]
lemma ppair {x y : Name c} (h : x ≠ y) : (P c x).Coprime (P c y) :=
  (Nat.coprime_primes (pp c x) (pp c y)).mpr fun e =>
    h (Fin.ext (Nat.add_right_cancel ((primesAfter_spec _).1.injective e)))
lemma xysep {x y : Name c} {i : Fin (X c-1)} {j : IY y}
    (h : S.column (ax x i) = S.column (ay y j)) : x = y := by
  by_contra hn
  apply hn
  apply congrArg Sigma.fst (S.meet h ?_)
  rw [px,py]
  exact ((xpyp c).mul_right (cop_lt (pp c y) (xp c).pos ((xy c).trans (yp_lt c y))).symm).mul_left
    ((cop_lt (pp c x) (yp c).pos (yp_lt c x)).mul_right (ppair hn))
end Solid
end PolyBridge.Free
#print axioms PolyBridge.Free.solid
