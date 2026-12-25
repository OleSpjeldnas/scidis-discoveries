import QFnnReachSigned

namespace QFnnReach

theorem lift_trc (H δ : Nat) (w : Flt) (he : H + 1 ≤ w.e) (hk : w.k % 2 ^ δ = 0) :
    liftF H δ (trc δ (lowr (H + 1) w)) = w := by
  cases w with
  | mk s e k =>
    show (⟨s, e - (H + 1) + (H + 1), k / 2 ^ δ * 2 ^ δ⟩ : Flt) = ⟨s, e, k⟩
    simp only at he hk
    rw [Nat.sub_add_cancel he, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hk)]

/-! ## 9. MSB-first literals, unsigned-extended encodings: `reduceMSB` on signed inputs

All intended values have non-negative exponents (chart `0`, where an unsigned-extended code is
the exponent itself). A negative exponent has code `≥ 2^(E-1)`; the step gadget excludes it
using only exactness (via chart `P`), the pins exclude it with the full-width masks, except for
`U`, whose mask `expT (2^(E-1) - 1)` leaves the top exponent bit open: there the code
`2^(E-1) + 1` must not be the code of a negative exponent (`hU1`). -/

structure UP (P E H : Nat) : Prop where
  hE : 3 ≤ E
  hH : H = 2 ^ (E - 1)
  hP : P + 2 = H

namespace UP
variable {P E H : Nat} (hu : UP P E H)
include hu

theorem E2 : 2 ≤ E := by have := hu.hE; omega

theorem shift : shiftE E = P := by unfold shiftE; have := hu.hH; have := hu.hP; omega

theorem H_ge : 4 ≤ H := by
  have := hu.hE
  rw [hu.hH]
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ E - 1 by omega); simpa using this

theorem H4 : H % 4 = 0 := by
  have := hu.hE
  rw [hu.hH, show E - 1 = (E - 3) + 2 by omega, Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl]
  omega

theorem HE : 2 ^ E = 2 * H := by rw [hu.hH]; exact two_pow_E hu.E2

theorem ch {s : Bool} {e k : Nat} (hs : s = false) (he : e < H) (hk : k < 2 ^ P) :
    Ch P E 0 ⟨s, e, k⟩ :=
  ⟨hs, Nat.zero_le _, by show e < 2 ^ (E - 1) + 0; rw [← hu.hH]; omega, hk⟩

theorem chP {s : Bool} {e k : Nat} (hs : s = false) (he : e < H + P) (hk : k < 2 ^ P) :
    Ch P E P ⟨s, e, k⟩ :=
  ⟨hs, by show P ≤ e + shiftE E; rw [hu.shift]; omega,
    by show e < 2 ^ (E - 1) + P; rw [← hu.hH]; omega, hk⟩

theorem range {x : Int} (h1 : -(P : Int) ≤ x) (h2 : x < H) :
    -(2 ^ (E - 1) - 2 : Int) ≤ x ∧ x < (2 ^ (E - 1) : Int) := by
  have := hu.hH; have := hu.hP
  rw [ipow2]; omega

end UP

def outU {P E : Nat} (R : SignedArith P E) (ord : Nat → List Nat) (xs : Nat → FZS)
    (T M v : Nat) : FZS :=
  paperNeuronGS R (ord v) (netG T M v) xs

theorem outU_oB {P E : Nat} (R : SignedArith P E) (ord : Nat → List Nat) (xs : Nat → FZS)
    (T M s r : Nat) (hr : r < 6) :
    outU R ord xs T M (oB T M s + r) = paperNeuronGS R (ord (oB T M s + r)) (stepN T M s r) xs := by
  unfold outU; rw [netG_oB T M s r hr]

theorem outU_nL {P E : Nat} (R : SignedArith P E) (ord : Nat → List Nat) (xs : Nat → FZS)
    (T M r : Nat) (hr : r < 6) : outU R ord xs T M (nL T M + r) =
    paperNeuronGS R (ord (nL T M + r)) ([NeuronG.constB 2, .constB 4, .constB 3, .constB 5,
      .copy (7 + 3 * T + M), .addB (7 + 3 * T + M) 4].getD r (.constB 0)) xs := by
  unfold outU; rw [netG_nL T M r hr]

theorem outU_lt {P E : Nat} (R : SignedArith P E) (ord : Nat → List Nat) (xs : Nat → FZS)
    (T M v : Nat) (hv : v < nL T M) :
    outU R ord xs T M v = paperNeuronGS R (ord v) (ofN (netFn T M v)) xs := by
  unfold outU; rw [netG_lt T M v hv]

theorem rep_expTG {P E : Nat} {σ : Nat → Nat → Bool} (T M v J : Nat)
    (hY : ∀ j, j < J → Rep P E σ (.var (oYk T M j)) ⟨false, 2 ^ j, 0⟩) :
    ∀ j, j ≤ J → Rep P E σ (expT T M v j) ⟨false, v % 2 ^ j, 0⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    have h := rep_const (P := P) (E := E) (σ := σ) (c := 0) (Nat.two_pow_pos P)
    rw [show v % 2 ^ 0 = 0 by rw [Nat.pow_zero, Nat.mod_one]]; exact h
  | succ j ihj =>
    intro hj
    have ih := ihj (by omega)
    rw [expT]
    have h2 : Rep P E σ (if v.testBit j then .var (oYk T M j) else .const 0)
        ⟨false, if v.testBit j then 2 ^ j else 0, 0⟩ := by
      cases hb : v.testBit j
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact rep_const (Nat.two_pow_pos P)
      · simp only [↓reduceIte]; exact hY j (by omega)
    have h3 := rep_or ih h2
    have e : fO ⟨false, v % 2 ^ j, 0⟩ ⟨false, if v.testBit j then 2 ^ j else 0, 0⟩ =
        ⟨false, v % 2 ^ (j + 1), 0⟩ := by simp [fO, mod_two_pow_succ]
    rw [e] at h3; exact h3

section UextMSB
variable {P E H : Nat} (hu : UP P E H) (enc : UnsignedExtEnc E)
include hu

theorem wF_c0 (w : Flt) (hw : w.e < H) : wF enc.toExpEnc (chartF E 0 w) = w := by
  apply wF_chart
  rw [show (w.e : Int) - ((0 : Nat) : Int) = ((w.e : Nat) : Int) by omega]
  exact enc.nonneg_eq w.e (by rw [← hu.hH]; exact hw)

theorem relu_invU {x : FZS} (hx : x.wf P E) {w : Flt} (h : wF enc.toExpEnc (reluS x) = w)
    (hwH : w.e < H) (hw0 : w ≠ ⟨false, 0, 0⟩) : x = chartF E 0 w ∧ w.s = false := by
  cases x with
  | zero => exact absurd h.symm hw0
  | flt s e k =>
    cases s with
    | true => exact absurd h.symm hw0
    | false =>
      subst h
      refine ⟨?_, rfl⟩
      have hh := hu.hH
      change enc.code e < H at hwH
      by_cases he : e < 0
      · exfalso
        have := enc.neg_ge e hx.1 he
        omega
      · obtain ⟨n, rfl⟩ : ∃ n : Nat, e = n := ⟨e.toNat, by omega⟩
        have hn : n < 2 ^ (E - 1) := by have := hx.2.1; rw [ipow2] at this; omega
        show FZS.flt false (n : Int) k =
          .flt false (((enc.code (n : Int) : Nat) : Int) - ((0 : Nat) : Int)) k
        rw [enc.nonneg_eq n hn]; simp

/-- A word with exponent field `< H` read off `relu(x)` pins `x` in chart `0`. -/
theorem pinU_relu {σ : Nat → Nat → Bool} {a t : Term} {z : FZS} {w : Flt} (hz : z.wf P E)
    (hw : w.wf P E) (hws : w.s = false) (hwH : w.e < H) (hw0 : w ≠ ⟨false, 0, 0⟩)
    (ha : Rep P E σ a (wF enc.toExpEnc (reluS z))) (ht : Rep P E σ t w) :
    (Fml.eq a t).holdsMSB (1 + E + P) σ ↔ z = chartF E 0 w := by
  rw [eq_rep ha ht (wF_wf _ (reluS_wf hz)) hw]
  constructor
  · intro h; exact (relu_invU hu enc hz h hwH hw0).1
  · rintro rfl; rw [chart_relu hws, wF_c0 hu enc w hwH]

variable (R : SignedArith P E) (T M d : Nat) (ord : Nat → List Nat) (xs : Nat → FZS)

omit enc in
theorem constsU (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hwf : ∀ v, v < d → (xs v).wf P E) :
    outU R ord xs T M (nL T M) = chartF E 0 ⟨false, 1, 0⟩ ∧
    outU R ord xs T M (nL T M + 1) = chartF E 0 ⟨false, 2, 0⟩ ∧
    outU R ord xs T M (nL T M + 2) = chartF E 0 ⟨false, 1, 2 ^ (P - 1)⟩ ∧
    outU R ord xs T M (nL T M + 3) = chartF E 0 ⟨false, 2, 2 ^ (P - 2)⟩ := by
  have hE2 := hu.E2; have hHg := hu.H_ge; have hpp := hu.hP
  have hP1 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hP4 : 2 ^ P = 4 * 2 ^ (P - 2) := by
    rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
  have h0 := outU_nL R ord xs T M 0 (by omega); simp only [Nat.add_zero] at h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]
    exact gS_const R hE2 (hord _) hd2 xs hwf 2 ⟨false, 1, 0⟩ (hu.ch rfl (by omega)
      (Nat.two_pow_pos P)) (by simp [val])
  · rw [outU_nL R ord xs T M 1 (by omega)]
    exact gS_const R hE2 (hord _) hd2 xs hwf 4 ⟨false, 2, 0⟩ (hu.ch rfl (by omega)
      (Nat.two_pow_pos P)) (by simp [val])
  · rw [outU_nL R ord xs T M 2 (by omega)]
    exact gS_const R hE2 (hord _) hd2 xs hwf 3 ⟨false, 1, 2 ^ (P - 1)⟩ (hu.ch rfl (by omega)
      (Nat.pow_lt_pow_right (by decide) (by omega))) (by simp only [val, Nat.add_zero]; omega)
  · rw [outU_nL R ord xs T M 3 (by omega)]
    exact gS_const R hE2 (hord _) hd2 xs hwf 5 ⟨false, 2, 2 ^ (P - 2)⟩ (hu.ch rfl (by omega)
      (Nat.pow_lt_pow_right (by decide) (by omega))) (by simp only [val, Nat.add_zero]; omega)

omit enc in
theorem outU_copyY (s : Nat) (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hwf : ∀ v, v < d → (xs v).wf P E) (hdY : iY T M s < d) {w : Flt} (hw : w.s = false)
    (hy : xs (iY T M s) = chartF E 0 w) :
    outU R ord xs T M (oB T M s) = chartF E 0 w := by
  have h := outU_oB R ord xs T M s 0 (by omega)
  simp only [Nat.add_zero] at h
  rw [h]
  show paperNeuronGS R _ (.copy (iY T M s)) xs = _
  rw [gS_copy R hu.E2 (hord _) hd2 xs hwf _ hdY, hy, chart_relu hw]

omit enc in
/-- `Y + 1` for `Y = 2^e`, `1 ≤ e ≤ P`. -/
theorem outU_PY (s e : Nat) (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hwf : ∀ v, v < d → (xs v).wf P E) (hdY : iY T M s < d)
    (hy : xs (iY T M s) = chartF E 0 ⟨false, e, 0⟩) (he1 : 1 ≤ e) (heP : e ≤ P) :
    outU R ord xs T M (oB T M s + 4) = chartF E 0 ⟨false, e, 2 ^ (P - e)⟩ := by
  have hHg := hu.H_ge; have hpp := hu.hP
  rw [outU_oB R ord xs T M s 4 (by omega)]
  have hEP : 2 ^ e * 2 ^ (P - e) = 2 ^ P := by rw [← Nat.pow_add]; congr 1; omega
  have hPe : 2 ^ (P - e) < 2 ^ P := Nat.pow_lt_pow_right (by decide) (by omega)
  exact gS_addB R hu.E2 (hord _) hd2 xs hwf 1 _ hdY ⟨false, 0, 0⟩ _ _ hy
    (hu.ch rfl (by omega) (Nat.two_pow_pos P)) (by simp [val])
    (hu.ch rfl (by omega) (Nat.two_pow_pos P)) (hu.ch rfl (by omega) hPe)
    (by simp only [val, Nat.add_zero, Nat.pow_zero, Nat.one_mul]; rw [Nat.mul_add, hEP])

/-- The basis step over signed inputs: negative exponents of `Y` are excluded using only
exactness of the representable results `2Y`, `3Y`, `Y + 1` and injectivity of the encoding. -/
theorem stepU_iff (s : Nat) (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hwf : ∀ v, v < d → (xs v).wf P E)
    (hdY : iY T M s < d) (hdZ : iZ T M s < d) (hdY' : iY T M (s - 1) < d)
    (hdP : 2 * 2 ^ (s + 1) ≤ P)
    (hc0 : outU R ord xs T M (nL T M) = chartF E 0 ⟨false, 1, 0⟩)
    (hc1 : outU R ord xs T M (nL T M + 1) = chartF E 0 ⟨false, 2, 0⟩)
    (hc2 : outU R ord xs T M (nL T M + 2) = chartF E 0 ⟨false, 1, 2 ^ (P - 1)⟩)
    (hY : outU R ord xs T M (oYk T M (s + 1)) = chartF E 0 ⟨false, 2 ^ (s + 1), 0⟩)
    (hM : outU R ord xs T M (oMk T M (s + 1)) =
      chartF E 0 ⟨false, 2 ^ (s + 1), 2 ^ (P - 2 ^ (s + 1))⟩)
    (hYin : 0 < s → xs (iY T M (s - 1)) = chartF E 0 ⟨false, 2 ^ (s + 1), 0⟩) :
    (stepFml T M s).holdsMSB (1 + E + P)
        (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) ↔
      xs (iY T M s) = chartF E 0 ⟨false, 2 * 2 ^ (s + 1), 0⟩ ∧
        xs (iZ T M s) = chartF E 0 ⟨false, 0, 2 ^ (P - 2 ^ (s + 1))⟩ := by
  have hE2 := hu.E2; have hh := hu.hH; have hpp := hu.hP; have hH4 := hu.H4
  have hHg := hu.H_ge; have hEH := hu.HE; have hsh := hu.shift
  have hD2 : 2 ≤ 2 ^ (s + 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ s + 1 by omega); simpa using this
  have hDe : 2 ^ (s + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
  have hs0D : s = 0 → 2 ^ (s + 1) = 2 := by intro h; subst h; rfl
  generalize 2 ^ (s + 1) = D at *
  have hP1 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hP4 : 2 ^ P = 4 * 2 ^ (P - 2) := by
    rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
  have hAD : 2 ^ D * 2 ^ (P - D) = 2 ^ P := by rw [← Nat.pow_add]; congr 1; omega
  have hDD : 2 ^ D * 2 ^ (P - 2 * D) = 2 ^ (P - D) := by rw [← Nat.pow_add]; congr 1; omega
  have hPA : 2 ^ (P - D) < 2 ^ P := Nat.pow_lt_pow_right (by decide) (by omega)
  have hPB : 2 ^ (P - 2 * D) < 2 ^ (P - D) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hA2 : 2 ^ (P - D) * 2 ≤ 2 ^ P := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hq2 : Ch P E 0 ⟨false, 1, 0⟩ := hu.ch rfl (by omega) (Nat.two_pow_pos P)
  have hq3 : Ch P E 0 ⟨false, 1, 2 ^ (P - 1)⟩ := hu.ch rfl (by omega) (by omega)
  -- the outputs of step `s`
  have o0 : outU R ord xs T M (oB T M s) = reluS (xs (iY T M s)) := by
    have := outU_oB R ord xs T M s 0 (by omega); simp only [Nat.add_zero] at this
    rw [this]; exact gS_copy R hE2 (hord _) hd2 xs hwf _ hdY
  have o1 : outU R ord xs T M (oB T M s + 1) = reluS (xs (iZ T M s)) := by
    rw [outU_oB R ord xs T M s 1 (by omega)]; exact gS_copy R hE2 (hord _) hd2 xs hwf _ hdZ
  have o2 : ∀ o e k : Nat, xs (iY T M s) = chartF E o ⟨false, e, k⟩ → Ch P E o ⟨false, e, k⟩ →
      Ch P E o ⟨false, e + 1, k⟩ →
      outU R ord xs T M (oB T M s + 2) = chartF E o ⟨false, e + 1, k⟩ := by
    intro o e k hy hyc hzc
    rw [outU_oB R ord xs T M s 2 (by omega)]
    exact gS_scale0 R hE2 (hord _) hd2 xs hwf 2 _ hdY ⟨false, 1, 0⟩ _ _ hy hq2 (by simp [val])
      hyc hzc (by simp only [val, Nat.pow_succ]; grind)
  have o3a : ∀ o e k : Nat, xs (iY T M s) = chartF E o ⟨false, e, k⟩ → Ch P E o ⟨false, e, k⟩ →
      Ch P E o ⟨false, e + 1, 2 ^ (P - 1) + 3 * k / 2⟩ → k % 4 = 0 → 3 * k < 2 ^ P →
      outU R ord xs T M (oB T M s + 3) = chartF E o ⟨false, e + 1, 2 ^ (P - 1) + 3 * k / 2⟩ := by
    intro o e k hy hyc hzc hk4 hk3
    rw [outU_oB R ord xs T M s 3 (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    exact gS_scale0 R hE2 (hord _) hd2 xs hwf 3 _ hdY ⟨false, 1, 2 ^ (P - 1)⟩ _ _ hy hq3
      (by simp only [val]; omega) hyc hzc
      (by simp only [val, Nat.pow_succ]; rw [hj, show 3 * (2 * j) / 2 = 3 * j by omega, hP1]; grind)
  have o3b : ∀ o e k : Nat, xs (iY T M s) = chartF E o ⟨false, e, k⟩ → Ch P E o ⟨false, e, k⟩ →
      Ch P E o ⟨false, e + 2, (3 * k - 2 ^ P) / 4⟩ → k % 4 = 0 → ¬ 3 * k < 2 ^ P → k < 2 ^ P →
      outU R ord xs T M (oB T M s + 3) = chartF E o ⟨false, e + 2, (3 * k - 2 ^ P) / 4⟩ := by
    intro o e k hy hyc hzc hk4 hk3 hkw
    rw [outU_oB R ord xs T M s 3 (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, k = 4 * j := ⟨k / 4, by omega⟩
    exact gS_scale0 R hE2 (hord _) hd2 xs hwf 3 _ hdY ⟨false, 1, 2 ^ (P - 1)⟩ _ _ hy hq3
      (by simp only [val]; omega) hyc hzc
      (by
        simp only [val, Nat.pow_add]
        rw [hj, hP4, show (3 * (4 * j) - 4 * 2 ^ (P - 2)) / 4 = 3 * j - 2 ^ (P - 2) by omega,
          show 4 * 2 ^ (P - 2) + (3 * j - 2 ^ (P - 2)) = 3 * 2 ^ (P - 2) + 3 * j by omega]
        grind)
  have o4P : ∀ n : Nat, xs (iY T M s) = chartF E P ⟨false, n, 0⟩ → n < P →
      outU R ord xs T M (oB T M s + 4) = chartF E P ⟨false, P, 2 ^ n⟩ := by
    intro n hy hn
    rw [outU_oB R ord xs T M s 4 (by omega)]
    exact gS_addB R hE2 (hord _) hd2 xs hwf 1 _ hdY ⟨false, P, 0⟩ _ _ hy
      (hu.chP rfl (by omega) (Nat.two_pow_pos P)) (by simp [val, Nat.pow_add])
      (hu.chP rfl (by omega) (Nat.two_pow_pos P))
      (hu.chP rfl (by omega) (Nat.pow_lt_pow_right (by decide) hn))
      (by simp only [val, Nat.add_zero]; rw [Nat.mul_add, Nat.mul_comm (2 ^ P) (2 ^ n), Nat.add_comm])
  have o5 : xs (iZ T M s) = chartF E 0 ⟨false, 0, 2 ^ (P - D)⟩ →
      outU R ord xs T M (oB T M s + 5) = chartF E 0 ⟨false, D, 2 ^ (P - D) + 2 ^ (P - 2 * D)⟩ := by
    intro hz
    have hzc : Ch P E 0 ⟨false, 0, 2 ^ (P - D)⟩ := hu.ch rfl (by omega) hPA
    have hzw : Ch P E 0 ⟨false, D, 2 ^ (P - D) + 2 ^ (P - 2 * D)⟩ := hu.ch rfl (by omega) (by omega)
    rw [outU_oB R ord xs T M s 5 (by omega)]
    by_cases hs : s = 0
    · subst hs
      have hD : D = 2 := hs0D rfl
      subst hD
      exact gS_addB R hE2 (hord _) hd2 xs hwf 4 _ hdZ ⟨false, 2, 0⟩ _ _ hz
        (hu.ch rfl (by omega) (Nat.two_pow_pos P)) (by simp [val]) hzc hzw
        (by simp only [val]; grind)
    · have hy := hYin (by omega)
      show paperNeuronGS R _ (if s = 0 then _ else _) xs = _
      rw [ifN hs]
      exact gS_add R hE2 (hord _) xs hwf _ _ (by unfold iY iZ; omega) hdY' hdZ _ _ _ hy hz
        (hu.ch rfl (by omega) (Nat.two_pow_pos P)) hzc hzw
        (by simp only [val]; grind)
  -- words
  have rcU : ∀ v (e k : Nat), outU R ord xs T M v = chartF E 0 ⟨false, e, k⟩ → e < H →
      Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) (.var v) ⟨false, e, k⟩ :=
    fun v e k h he => rep_varF _ _ v (by rw [h, wF_c0 hu enc _ he])
  have rcP : ∀ v (e k : Nat), outU R ord xs T M v = chartF E P ⟨false, e, k⟩ →
      Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) (.var v)
        ⟨false, enc.code ((e : Int) - (P : Int)), k⟩ :=
    fun v e k h => rep_varF _ _ v (by rw [h]; rfl)
  have w00 : Flt.wf P E ⟨false, 0, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  have wY : (wF enc.toExpEnc (reluS (xs (iY T M s)))).wf P E := wF_wf _ (reluS_wf (hwf _ hdY))
  have wZ : (wF enc.toExpEnc (reluS (xs (iZ T M s)))).wf P E := wF_wf _ (reluS_wf (hwf _ hdZ))
  have wM : Flt.wf P E ⟨false, D, 2 ^ (P - D)⟩ := fwf (by omega) hPA
  have wYk : Flt.wf P E ⟨false, D, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  have wC : Flt.wf P E (fX ⟨false, 1, 2 ^ (P - 1)⟩ ⟨false, 1, 0⟩) :=
    fX_wf (fwf (by omega) (by omega)) (fwf (by omega) (Nat.two_pow_pos P))
  have r0 := rep_var (P := P) enc.toExpEnc (outU R ord xs T M) (oB T M s)
  rw [o0] at r0
  have r1 := rep_var (P := P) enc.toExpEnc (outU R ord xs T M) (oB T M s + 1)
  rw [o1] at r1
  have rc0 := rcU _ _ _ hc0 (by omega)
  have rc1 := rcU _ _ _ hc1 (by omega)
  have rc2 := rcU _ _ _ hc2 (by omega)
  have rY := rcU _ _ _ hY (by omega)
  have rM := rcU _ _ _ hM (by omega)
  have rz : Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) (.const 0)
      ⟨false, 0, 0⟩ := rep_const (Nat.two_pow_pos P)
  have r3 : Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) (.const 3)
      ⟨false, 0, 3⟩ := rep_const (by omega)
  simp only [stepFml, holdsMSB_conj, holdsMSB_neg]
  rw [eq_rep r0 rz wY w00, eq_rep (rep_and r0 (rep_or rc0 rc1)) rz (fA_wf (fO_wf
    (fwf (by omega) (by omega)) (fwf (by omega) (by omega)))) w00, eq_rep (rep_and r0 r3) rz
    (fA_wf (fwf (by omega) (by omega))) w00, eq_rep r1 (rep_xor rM rY) wZ (fX_wf wM wYk)]
  have hZ0 : (⟨false, 0, 2 ^ (P - D)⟩ : Flt) ≠ ⟨false, 0, 0⟩ :=
    fun h => Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos (P - D)) (congrArg Flt.k h)
  have hfX : fX ⟨false, D, 2 ^ (P - D)⟩ ⟨false, D, 0⟩ = ⟨false, 0, 2 ^ (P - D)⟩ := by
    simp [fX]
  rw [hfX]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨hZf, -⟩ := relu_invU hu enc (hwf _ hdZ) h5 (by show 0 < H; omega) hZ0
    have r5 := rcU _ _ _ (o5 hZf) (by omega)
    generalize hyv : wF enc.toExpEnc (reluS (xs (iY T M s))) = y at h1 h2 h3 h4 h6 r0 wY
    obtain ⟨e, k, hxe, hyd⟩ : ∃ (e : Int) (k : Nat),
        xs (iY T M s) = .flt false e k ∧ y = ⟨false, enc.code e, k⟩ := by
      cases hx : xs (iY T M s) with
      | zero => rw [hx] at hyv; exact absurd hyv.symm h1
      | flt sg e k =>
        cases sg with
        | true => rw [hx] at hyv; exact absurd hyv.symm h1
        | false => exact ⟨e, k, rfl, by rw [hx] at hyv; exact hyv.symm⟩
    subst hyd
    have he4 : enc.code e % 4 = 0 := by rw [← and3]; simpa [fA, fO] using congrArg Flt.e h2
    have hk4 : k % 4 = 0 := by rw [← and3]; simpa [fA] using congrArg Flt.k h3
    have hxw := hwf _ hdY
    rw [hxe, flt_wf_iff hE2, hsh, ← hh] at hxw
    obtain ⟨hlo, hhi, hkP⟩ := hxw
    have he2 : e + 2 < (H : Int) := by
      by_cases hneg : e < 0
      · omega
      · obtain ⟨a, rfl⟩ : ∃ a : Nat, e = a := ⟨e.toNat, by omega⟩
        rw [enc.nonneg_eq a (by rw [← hh]; omega)] at he4
        omega
    obtain ⟨n, hnI⟩ : ∃ n : Nat, (n : Int) = e + P := ⟨(e + P).toNat, by omega⟩
    have hxP : xs (iY T M s) = chartF E P ⟨false, n, k⟩ := by
      rw [hxe]; show FZS.flt false e k = .flt false ((n : Int) - (P : Int)) k; congr 1; omega
    have hyc : Ch P E P ⟨false, n, k⟩ := hu.chP rfl (by omega) hkP
    have hcw : ∀ x : Int, -(P : Int) ≤ x → x < H → enc.code x < 2 ^ E := fun x h1 h2 =>
      enc.code_lt x (hu.range h1 h2).1 (hu.range h1 h2).2
    have hk0 : k = 0 := by
      have r2 := rcP _ _ _ (o2 P n k hxP hyc (hu.chP rfl (by omega) hkP))
      by_cases hk3 : 3 * k < 2 ^ P
      · have r3' := rcP _ _ _ (o3a P n k hxP hyc (hu.chP rfl (by omega) (by omega)) hk4 hk3)
        rw [eq_rep (rep_xor r3' r2) (rep_xor rc2 rc0)
          (fX_wf (fwf (hcw _ (by omega) (by omega)) (by omega))
            (fwf (hcw _ (by omega) (by omega)) hkP)) wC] at h4
        have := congrArg Flt.k h4
        simp only [fX, Nat.xor_zero] at this
        rw [xor_top (by omega) (by omega)] at this
        have := xor_zero_eq (show 3 * k / 2 ^^^ k = 0 by omega)
        omega
      · exfalso
        have r3' := rcP _ _ _ (o3b P n k hxP hyc (hu.chP rfl (by omega) (by omega)) hk4 hk3 hkP)
        rw [eq_rep (rep_xor r3' r2) (rep_xor rc2 rc0)
          (fX_wf (fwf (hcw _ (by omega) (by omega)) (by omega))
            (fwf (hcw _ (by omega) (by omega)) hkP)) wC] at h4
        have := congrArg Flt.e h4
        simp only [fX, Nat.xor_self] at this
        have hc := xor_zero_eq this
        have := enc.code_inj _ _ (hu.range (by omega) (by omega)).1 (hu.range (by omega) (by omega)).2
          (hu.range (by omega) (by omega)).1 (hu.range (by omega) (by omega)).2 hc
        omega
    subst hk0
    by_cases hneg : e < 0
    · exfalso
      have r4 := rcP _ _ _ (o4P n hxP (by omega))
      rw [eq_rep (rep_xor r4 r0) (rep_xor r5 rM)
        (fX_wf (fwf (hcw _ (by omega) (by omega)) (Nat.pow_lt_pow_right (by decide) (by omega)))
          (fwf (hcw _ (by omega) (by omega)) (Nat.two_pow_pos P)))
        (fX_wf (fwf (by omega) (by omega)) wM)] at h6
      have := congrArg Flt.e h6
      simp only [fX, Nat.xor_self] at this
      rw [show ((P : Nat) : Int) - (P : Int) = ((0 : Nat) : Int) by omega,
        enc.nonneg_eq 0 (by rw [← hh]; omega), Nat.zero_xor] at this
      have := enc.neg_ge e (hu.range (by omega) (by omega)).1 hneg
      omega
    · obtain ⟨a, rfl⟩ : ∃ a : Nat, e = a := ⟨e.toNat, by omega⟩
      have hca := enc.nonneg_eq a (by rw [← hh]; omega)
      rw [hca] at h1 he4 r0
      have ha1 : 1 ≤ a := by
        apply Nat.pos_of_ne_zero; intro h0; apply h1; rw [h0]
      have hYf' : xs (iY T M s) = chartF E 0 ⟨false, a, 0⟩ := by
        rw [hxe]; rfl
      have r4 := rcU _ _ _ (outU_PY hu R T M d ord xs s a hd2 hord hwf hdY hYf' ha1 (by omega))
        (by omega)
      rw [eq_rep (rep_xor r4 r0) (rep_xor r5 rM) (fX_wf (fwf (by omega)
        (Nat.pow_lt_pow_right (by decide) (by omega))) (fwf (by omega) (Nat.two_pow_pos P)))
        (fX_wf (fwf (by omega) (by omega)) wM)] at h6
      have := congrArg Flt.k h6
      simp only [fX, Nat.xor_zero] at this
      rw [pow_pow_xor (by omega)] at this
      have := congrArg (fun x => x.testBit (P - a)) this
      simp only [Nat.testBit_two_pow, decide_true] at this
      have := of_decide_eq_true this.symm
      refine ⟨?_, hZf⟩
      rw [hYf', show a = 2 * D by omega]
  · rintro ⟨hYv, hZv⟩
    have hy : wF enc.toExpEnc (reluS (xs (iY T M s))) = ⟨false, 2 * D, 0⟩ := by
      rw [hYv, chart_relu rfl, wF_c0 hu enc _ (by show 2 * D < H; omega)]
    have hz : wF enc.toExpEnc (reluS (xs (iZ T M s))) = ⟨false, 0, 2 ^ (P - D)⟩ := by
      rw [hZv, chart_relu rfl, wF_c0 hu enc _ (by show 0 < H; omega)]
    have hYc : Ch P E 0 ⟨false, 2 * D, 0⟩ := hu.ch rfl (by omega) (Nat.two_pow_pos P)
    rw [hy] at r0 ⊢
    rw [hz]
    refine ⟨fun h => by have := congrArg Flt.e h; simp at this; omega, ?_, ?_, ?_, rfl, ?_⟩
    · have := and3 (2 * D); simp [fA, fO, this]; omega
    · simp [fA]
    · have r2 := rcU _ _ _ (o2 0 (2 * D) 0 hYv hYc (hu.ch rfl (by omega) (Nat.two_pow_pos P)))
        (by omega)
      have r3' := rcU _ _ _ (o3a 0 (2 * D) 0 hYv hYc (hu.ch rfl (by omega)
        (by show 2 ^ (P - 1) + 3 * 0 / 2 < 2 ^ P; omega)) rfl
        (by show 3 * 0 < 2 ^ P; rw [Nat.mul_zero]; exact Nat.two_pow_pos P)) (by omega)
      rw [eq_rep (rep_xor r3' r2) (rep_xor rc2 rc0)
        (fX_wf (fwf (by omega) (by show 2 ^ (P - 1) + 3 * 0 / 2 < 2 ^ P; omega))
          (fwf (by omega) (Nat.two_pow_pos P))) wC]
      simp [fX]
    · have r4 := rcU _ _ _ (outU_PY hu R T M d ord xs s (2 * D) hd2 hord hwf hdY hYv
        (by omega) (by omega)) (by omega)
      have r5 := rcU _ _ _ (o5 hZv) (by omega)
      rw [eq_rep (rep_xor r4 r0) (rep_xor r5 rM) (fX_wf (fwf (by omega)
        (Nat.pow_lt_pow_right (by decide) (by omega))) (fwf (by omega) (Nat.two_pow_pos P)))
        (fX_wf (fwf (by omega) (by omega)) wM)]
      simp only [fX, Nat.xor_self, Nat.xor_zero, Bool.xor_self]
      rw [pow_pow_xor (by omega)]

/-- The basis gadget of `reduceMSB` over signed inputs holds iff every guessed basis input has its
intended (chart-`0`) value; then `Y_j = 2^(2^j)` for all `j ≤ K + 1`. -/
theorem basisU_iff (K : Nat) (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hdd : 7 + 3 * T + M + 1 + 2 * K ≤ d) (hwf : ∀ v, v < d → (xs v).wf P E)
    (hKP : 2 * 2 ^ K ≤ P) :
    ((allRange K (stepFml T M)).holdsMSB (1 + E + P)
        (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) ↔
      ∀ s, s < K → xs (iY T M s) = chartF E 0 ⟨false, 2 * 2 ^ (s + 1), 0⟩ ∧
        xs (iZ T M s) = chartF E 0 ⟨false, 0, 2 ^ (P - 2 ^ (s + 1))⟩) ∧
    ((∀ s, s < K → xs (iY T M s) = chartF E 0 ⟨false, 2 * 2 ^ (s + 1), 0⟩) →
      ∀ j, j ≤ K + 1 → outU R ord xs T M (oYk T M j) = chartF E 0 ⟨false, 2 ^ j, 0⟩) := by
  obtain ⟨c0, c1, c2, c3⟩ := constsU hu R T M d ord xs hd2 hord hwf
  have hpowK : ∀ s, s ≤ K → 2 ^ s ≤ 2 ^ K := fun s hs => Nat.pow_le_pow_right (by decide) hs
  have hIH : ∀ s, s ≤ K →
      (∀ s', s' < s → xs (iY T M s') = chartF E 0 ⟨false, 2 * 2 ^ (s' + 1), 0⟩) →
      outU R ord xs T M (oYk T M (s + 1)) = chartF E 0 ⟨false, 2 ^ (s + 1), 0⟩ ∧
      outU R ord xs T M (oMk T M (s + 1)) =
        chartF E 0 ⟨false, 2 ^ (s + 1), 2 ^ (P - 2 ^ (s + 1))⟩ ∧
      (0 < s → xs (iY T M (s - 1)) = chartF E 0 ⟨false, 2 ^ (s + 1), 0⟩) := by
    intro s hs hc
    cases s with
    | zero =>
      refine ⟨?_, ?_, fun h => absurd h (by omega)⟩
      · simpa [oYk] using c1
      · simpa [oMk] using c3
    | succ s =>
      have hy := hc s (by omega)
      rw [show 2 * 2 ^ (s + 1) = 2 ^ (s + 1 + 1) by rw [Nat.pow_succ]; omega] at hy
      have hle := hpowK (s + 1) hs
      have hpos := Nat.two_pow_pos (s + 1)
      have hdY : iY T M s < d := by unfold iY; omega
      refine ⟨?_, ?_, fun _ => hy⟩
      · simp only [oYk, show s + 1 + 1 ≠ 0 by omega, show s + 1 + 1 ≠ 1 by omega, ↓reduceIte,
          show s + 1 + 1 - 2 = s by omega]
        exact outU_copyY hu R T M d ord xs s hd2 hord hwf hdY rfl hy
      · simp only [oMk, show s + 1 + 1 ≠ 1 by omega, ↓reduceIte, show s + 1 + 1 - 2 = s by omega]
        exact outU_PY hu R T M d ord xs s _ hd2 hord hwf hdY hy (by rw [Nat.pow_succ]; omega)
          (by rw [Nat.pow_succ]; omega)
  have hstep : ∀ s, s < K →
      (∀ s', s' < s → xs (iY T M s') = chartF E 0 ⟨false, 2 * 2 ^ (s' + 1), 0⟩) →
      ((stepFml T M s).holdsMSB (1 + E + P)
          (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) ↔
        xs (iY T M s) = chartF E 0 ⟨false, 2 * 2 ^ (s + 1), 0⟩ ∧
          xs (iZ T M s) = chartF E 0 ⟨false, 0, 2 ^ (P - 2 ^ (s + 1))⟩) := by
    intro s hs hc
    obtain ⟨hY, hM, hYin⟩ := hIH s (by omega) hc
    have hdY : iY T M s < d := by unfold iY; omega
    have hdZ : iZ T M s < d := by unfold iZ; omega
    exact stepU_iff hu enc R T M d ord xs s hd2 hord hwf hdY hdZ (by unfold iY; omega)
      (by have := hpowK (s + 1) (by omega); rw [Nat.pow_succ] at this ⊢; omega)
      c0 c1 c2 hY hM hYin
  refine ⟨?_, ?_⟩
  · rw [holdsMSB_allRange]
    constructor
    · intro h
      have key : ∀ t, t ≤ K → ∀ s, s < t →
          xs (iY T M s) = chartF E 0 ⟨false, 2 * 2 ^ (s + 1), 0⟩ ∧
          xs (iZ T M s) = chartF E 0 ⟨false, 0, 2 ^ (P - 2 ^ (s + 1))⟩ := by
        intro t
        induction t with
        | zero => intro _ s hs; omega
        | succ t ih =>
          intro ht s hs
          by_cases hst : s < t
          · exact ih (by omega) s hst
          · have : s = t := by omega
            subst this
            exact (hstep s (by omega) (fun s' h' => (ih (by omega) s' h').1)).mp (h s (by omega))
      exact key K (Nat.le_refl K)
    · intro hc s hs
      exact (hstep s hs (fun s' _ => (hc s' (by omega)).1)).mpr (hc s hs)
  · intro hc j hj
    cases j with
    | zero => simpa [oYk] using c0
    | succ s => exact (hIH s (by omega) (fun s' _ => hc s' (by omega))).1

omit enc in
theorem outU_copyL (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hwf : ∀ v, v < d → (xs v).wf P E) (v : Nat) (hv : v < 7 + 3 * T + M) (hvd : v < d) :
    outU R ord xs T M v = reluS (xs v) := by
  rw [outU_lt R ord xs T M v (by unfold nL; omega)]
  unfold netFn; rw [ifP hv]
  exact gS_copy R hu.E2 (hord v) hd2 xs hwf v hvd

omit enc in
theorem outU_mark (i a : Nat) (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hwf : ∀ v, v < d → (xs v).wf P E) (hi : i < M) (hdd : 7 + 3 * T + M ≤ d)
    (hJ : xs 0 = chartF E 0 ⟨false, 1, 0⟩)
    (hX : xs (7 + 3 * T + i) = chartF E 0 ⟨false, a + 1, 0⟩) (ha1 : 1 ≤ a) (haP : a ≤ P) :
    outU R ord xs T M (7 + 3 * T + M + i) = chartF E 0 ⟨false, a + 1, 2 ^ (P - a)⟩ := by
  have hHg := hu.H_ge; have hpp := hu.hP
  rw [outU_lt R ord xs T M _ (by unfold nL; omega)]
  unfold netFn
  rw [ifN (by omega), ifP (by omega),
    show 7 + 3 * T + (7 + 3 * T + M + i - (7 + 3 * T + M)) = 7 + 3 * T + i by omega]
  have hEP : 2 ^ a * 2 ^ (P - a) = 2 ^ P := by rw [← Nat.pow_add]; congr 1; omega
  have hPa : 2 ^ (P - a) < 2 ^ P := Nat.pow_lt_pow_right (by decide) (by omega)
  exact gS_add R hu.E2 (hord _) xs hwf _ 0 (by omega) (by omega) (by omega) _ _ _ hX hJ
    (hu.ch rfl (by omega) (Nat.two_pow_pos P)) (hu.ch rfl (by omega) (Nat.two_pow_pos P))
    (hu.ch rfl (by omega) hPa)
    (by simp only [val, Nat.pow_succ]; grind)

omit enc in
/-- `Ush = U + 4` for `U = 2 (1 + k/2^P)`, `k` even. -/
theorem outU_ush (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hwf : ∀ v, v < d → (xs v).wf P E) (hdU : 7 + 3 * T + M < d) (k : Nat)
    (hU : xs (7 + 3 * T + M) = chartF E 0 ⟨false, 1, k⟩) (hk : k < 2 ^ P) (hk2 : k % 2 = 0) :
    outU R ord xs T M (nL T M + 5) = chartF E 0 ⟨false, 2, 2 ^ (P - 1) + k / 2⟩ := by
  have hHg := hu.H_ge; have hpp := hu.hP
  have hP1 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [outU_nL R ord xs T M 5 (by omega)]
  show paperNeuronGS R _ (.addB (7 + 3 * T + M) ((4 : Nat) : Int)) xs = _
  exact gS_addB R hu.E2 (hord _) hd2 xs hwf 4 _ hdU ⟨false, 2, 0⟩ _ _ hU
    (hu.ch rfl (by omega) (Nat.two_pow_pos P)) (by simp [val])
    (hu.ch rfl (by omega) hk) (hu.ch rfl (by omega) (by omega))
    (by
      obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      simp only [val, show 2 * j / 2 = j by omega]
      rw [hP1]; grind)

/-- The masked exponent pin of `U` (mask `2^(E-1) - 1`): a code `≡ 1 mod 2^(E-1)` read off
`relu(z)` is `1`, provided `2^(E-1) + 1` is not the code of a negative exponent. -/
theorem relu_U1
    (hU1 : ∀ e : Int, -(2 ^ (E - 1) - 2 : Int) ≤ e → e < 0 → enc.code e ≠ 2 ^ (E - 1) + 1)
    {z : FZS} (hz : z.wf P E) {x : Flt} (hx : wF enc.toExpEnc (reluS z) = x)
    (h : x.e % 2 ^ (E - 1) = 1) : x.e = 1 := by
  have hh := hu.hH; have hHg := hu.H_ge; have hEH := hu.HE
  cases z with
  | zero => subst hx; simp [wF, reluS] at h
  | flt s e k =>
    cases s with
    | true => subst hx; simp [wF, reluS] at h
    | false =>
      subst hx
      change enc.code e % 2 ^ (E - 1) = 1 at h
      change enc.code e = 1
      rw [← hh] at h
      have hlt := enc.code_lt e hz.1 hz.2.1
      by_cases hneg : e < 0
      · exfalso
        have h1 := enc.neg_ge e hz.1 hneg
        have hm : enc.code e % H = enc.code e - H := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        exact hU1 e hz.1 hneg (by omega)
      · obtain ⟨n, rfl⟩ : ∃ n : Nat, e = n := ⟨e.toNat, by omega⟩
        have hn : n < 2 ^ (E - 1) := by have := hz.2.1; rw [ipow2] at this; omega
        rw [enc.nonneg_eq n hn] at h ⊢
        rw [Nat.mod_eq_of_lt (by omega)] at h
        exact h

/-- The pins and the `U` gadget of `reduceMSB` over signed inputs hold iff `J = 2`,
`X_i = 2^(ex i + 1)`, `U = 2 (2 - 2^{-p₀})`, and the free inputs are `2 (1 + k/2^P)` with
`2^q ∣ k`. -/
theorem pinsU_iff
    (hU1 : ∀ e : Int, -(2 ^ (E - 1) - 2 : Int) ≤ e → e < 0 → enc.code e ≠ 2 ^ (E - 1) + 1)
    {p0 q : Nat} (ex : Nat → Nat) (hd2 : 2 ≤ d)
    (hord : ∀ v, (ord v).Perm (List.range d)) (hdU : 7 + 3 * T + M < d)
    (hwf : ∀ v, v < d → (xs v).wf P E) (hPq : P = p0 + q) (hp0 : 2 ≤ p0)
    (hM4 : 4 ≤ M) (hex : ∀ i, i < M → 1 ≤ ex i ∧ ex i ≤ p0) (hex3 : ex 3 = p0)
    (hYk : ∀ j, j < E - 1 → outU R ord xs T M (oYk T M j) = chartF E 0 ⟨false, 2 ^ j, 0⟩) :
    (pinFml T M E ex).holdsMSB (1 + E + P)
        (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) ↔
      xs 0 = chartF E 0 ⟨false, 1, 0⟩ ∧
      (∀ i, i < M → xs (7 + 3 * T + i) = chartF E 0 ⟨false, ex i + 1, 0⟩) ∧
      xs (7 + 3 * T + M) = chartF E 0 ⟨false, 1, 2 ^ P - 2 ^ (q + 1)⟩ ∧
      (∀ u, u < 6 + 3 * T → ∃ k, xs (u + 1) = chartF E 0 ⟨false, 1, k⟩ ∧ k % 2 ^ q = 0) := by
  obtain ⟨c0, c1, -, -⟩ := constsU hu R T M d ord xs hd2 hord hwf
  have hE2 := hu.E2; have hh := hu.hH; have hpp := hu.hP; have hEH := hu.HE
  have hHg := hu.H_ge
  have hqP : 2 ^ q ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
  have hq1 : 2 ^ (q + 1) ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
  have hq2 : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ]; omega
  have hP1 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hq0 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hP4 : 4 ≤ 2 ^ P := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ P by omega); simpa using this
  have rw0 : ∀ v (w : Flt), outU R ord xs T M v = chartF E 0 w → w.e < H →
      Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) (.var v) w :=
    fun v w h he => rep_varF _ _ v (by rw [h, wF_c0 hu enc _ he])
  have hrexp : ∀ v, v < H → Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i)
      (expT T M v (E - 1)) ⟨false, v, 0⟩ := by
    intro v hv
    have h := rep_expTG T M v (E - 1) (fun j hj => rw0 _ _ (hYk j hj) (by
      show 2 ^ j < H; rw [hh]; exact Nat.pow_lt_pow_right (by decide) hj)) (E - 1) (Nat.le_refl _)
    rwa [Nat.mod_eq_of_lt (by rw [← hh]; exact hv)] at h
  have rv : ∀ v, v < 7 + 3 * T + M →
      Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i)
        (.var v) (wF enc.toExpEnc (reluS (xs v))) := by
    intro v hv
    have := rep_var (P := P) enc.toExpEnc (outU R ord xs T M) v
    rwa [outU_copyL hu R T M d ord xs hd2 hord hwf v hv (by omega)] at this
  have r4 : Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i)
      (.var (nL T M + 4)) (wF enc.toExpEnc (reluS (xs (7 + 3 * T + M)))) := by
    have := rep_var (P := P) enc.toExpEnc (outU R ord xs T M) (nL T M + 4)
    rwa [outU_nL R ord xs T M 4 (by omega),
      show [NeuronG.constB 2, .constB 4, .constB 3, .constB 5, .copy (7 + 3 * T + M),
        .addB (7 + 3 * T + M) 4].getD 4 (.constB 0) = .copy (7 + 3 * T + M) from rfl,
      gS_copy R hE2 (hord _) hd2 xs hwf _ hdU] at this
  have rN0 := rw0 _ _ c0 (by show 1 < H; omega)
  have rN1 := rw0 _ _ c1 (by show 2 < H; omega)
  have rz : Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) (.const 0)
      ⟨false, 0, 0⟩ := rep_const (Nat.two_pow_pos P)
  have r1 : Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) (.const 1)
      ⟨false, 0, 1⟩ := rep_const (by omega)
  have w10 : Flt.wf P E ⟨false, 1, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  have w00 : Flt.wf P E ⟨false, 0, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  have hne : ∀ e k : Nat, e ≠ 0 → (⟨false, e, k⟩ : Flt) ≠ ⟨false, 0, 0⟩ :=
    fun e k h h' => h (congrArg Flt.e h')
  -- `J` and the `X` pins
  have A1 := pinU_relu hu enc (hwf 0 (by omega)) w10 rfl (by show 1 < H; omega)
    (hne 1 0 (by omega)) (rv 0 (by omega)) rN0
  have A2 : (∀ i, i < M → (Fml.eq (.var (7 + 3 * T + i)) (expT T M (ex i + 1) (E - 1))).holdsMSB
      (1 + E + P) (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i)) ↔
      ∀ i, i < M → xs (7 + 3 * T + i) = chartF E 0 ⟨false, ex i + 1, 0⟩ :=
    forall_congr' fun i => imp_congr_right fun hi => by
      have := hex i hi
      exact pinU_relu hu enc (hwf _ (by omega)) (fwf (by omega) (Nat.two_pow_pos P)) rfl
        (by show ex i + 1 < H; omega) (hne _ 0 (by omega)) (rv _ (by omega))
        (hrexp _ (by omega))
  -- the `U` gadget, given its value
  have UV : ∀ k, xs (7 + 3 * T + M) = chartF E 0 ⟨false, 1, k⟩ → k < 2 ^ P → k % 2 = 0 →
      xs 0 = chartF E 0 ⟨false, 1, 0⟩ →
      (∀ i, i < M → xs (7 + 3 * T + i) = chartF E 0 ⟨false, ex i + 1, 0⟩) →
      ((Fml.eq (Term.xor (.var (nL T M + 4)) (.var (nL T M + 5)))
        (.or (Term.xor (.var (7 + 3 * T + M + 3)) (.var (7 + 3 * T + 3)))
          (.or (.var (nL T M)) (.var (nL T M + 1))))).holdsMSB (1 + E + P)
        (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) ↔
        k = 2 ^ P - 2 ^ (q + 1)) := by
    intro k hU hk hk2 hJ hX
    have r4' : Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i)
        (.var (nL T M + 4)) ⟨false, 1, k⟩ := by
      rw [hU, chart_relu rfl, wF_c0 hu enc _ (by show 1 < H; omega)] at r4; exact r4
    have r5 := rw0 _ _ (outU_ush hu R T M d ord xs hd2 hord hwf hdU k hU hk hk2)
      (by show 2 < H; omega)
    have hX3 := hX 3 (by omega)
    rw [hex3] at hX3
    have rm := rw0 _ _ (outU_mark hu R T M d ord xs 3 p0 hd2 hord hwf (by omega) (by omega) hJ
      hX3 (by omega) (by omega)) (by show p0 + 1 < H; omega)
    have rx : Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i)
        (.var (7 + 3 * T + 3)) ⟨false, p0 + 1, 0⟩ := by
      have := rv (7 + 3 * T + 3) (by omega)
      rwa [hX3, chart_relu rfl, wF_c0 hu enc _ (by show p0 + 1 < H; omega)] at this
    rw [eq_rep (rep_xor r4' r5) (rep_or (rep_xor rm rx) (rep_or rN0 rN1))
      (fX_wf (fwf (by omega) hk) (fwf (by omega) (by omega)))
      (fO_wf (fX_wf (fwf (by omega) (Nat.pow_lt_pow_right (by decide) (by omega)))
        (fwf (by omega) (Nat.two_pow_pos P))) (fO_wf w10 (fwf (by omega) (Nat.two_pow_pos P))))]
    simp only [fX, fO, Flt.mk.injEq, Nat.xor_self, Nat.xor_zero, Nat.or_zero,
      Bool.xor_self, Bool.or_self, true_and]
    rw [show P - p0 = q by omega]
    constructor
    · rintro ⟨-, h⟩; exact u_bits hk (by omega) h
    · rintro rfl; exact ⟨by decide, u_bits_rev (by omega)⟩
  simp only [pinFml, holdsMSB_conj, holdsMSB_allRange]
  rw [A1, A2]
  have rL := hrexp (2 ^ (E - 1) - 1) (by omega)
  have hU3 : ∀ x : Flt, x.wf P E → wF enc.toExpEnc (reluS (xs (7 + 3 * T + M))) = x →
      ((Fml.eq (.and (.var (nL T M + 4)) (expT T M (2 ^ (E - 1) - 1) (E - 1)))
        (.var (nL T M))).holdsMSB (1 + E + P)
          (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) ↔
        x.e % 2 ^ (E - 1) = 1) ∧
      ((Fml.eq (.and (.var (nL T M + 4)) (.const 1)) (.const 0)).holdsMSB (1 + E + P)
          (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) ↔
        x.k % 2 = 0) := by
    intro x hxw hx
    rw [hx] at r4
    rw [eq_rep (rep_and r4 rL) rN0 (fA_wf (fwf (by omega) (Nat.two_pow_pos P))) w10,
      eq_rep (rep_and r4 r1) rz (fA_wf (fwf (by omega) (by omega))) w00]
    simp only [fA, Flt.mk.injEq, Bool.and_false, Nat.and_zero, true_and, and_true,
      Nat.and_two_pow_sub_one_eq_mod]
    have := Nat.and_two_pow_sub_one_eq_mod x.k 1
    simp only [Nat.pow_one, show 2 - 1 = 1 from rfl] at this
    rw [this]
  have hfree : ∀ x : Flt, x.wf P E → ∀ u, u < 6 + 3 * T →
      wF enc.toExpEnc (reluS (xs (u + 1))) = x →
      outU R ord xs T M (nL T M + 5) = chartF E 0 ⟨false, 2, 2 ^ P - 2 ^ q⟩ →
      ((Fml.eq (.and (.var (u + 1)) (Lt T M)) (.var (nL T M))).holdsMSB (1 + E + P)
          (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i) ↔
        x.s = false ∧ x.e = 1 ∧ x.k % 2 ^ q = 0) := by
    intro x hxw u hu hx h5
    have ru := rv (u + 1) (by omega)
    rw [hx] at ru
    have rLt : Rep P E (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i)
        (Lt T M) ⟨true, 2 ^ E - 1, 2 ^ q - 1⟩ := by
      have h := rep_xor (rw0 _ _ h5 (by show 2 < H; omega)) rN1
      have e : fX ⟨false, 2, 2 ^ P - 2 ^ q⟩ ⟨false, 2, 0⟩ = ⟨false, 0, 2 ^ P - 2 ^ q⟩ := by
        simp [fX]
      rw [e] at h
      unfold Lt
      exact rep_not_mant (by omega) h
    rw [eq_rep (rep_and ru rLt) rN0 (fA_wf (fwf (by omega) (by omega))) w10]
    simp only [fA, Flt.mk.injEq, Bool.and_true, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hxw.1]
  have hUsh : xs (7 + 3 * T + M) = chartF E 0 ⟨false, 1, 2 ^ P - 2 ^ (q + 1)⟩ →
      outU R ord xs T M (nL T M + 5) = chartF E 0 ⟨false, 2, 2 ^ P - 2 ^ q⟩ := by
    intro hU
    rw [outU_ush hu R T M d ord xs hd2 hord hwf hdU _ hU (by omega) (by omega)]
    congr 2; omega
  constructor
  · rintro ⟨hJ, hX, h3, h4, h5, h6⟩
    have hxw : (wF enc.toExpEnc (reluS (xs (7 + 3 * T + M)))).wf P E :=
      wF_wf _ (reluS_wf (hwf _ hdU))
    obtain ⟨e3, e4⟩ := hU3 _ hxw rfl
    have he := relu_U1 hu enc hU1 (hwf _ hdU) rfl (e3.mp h3)
    have hk2 := e4.mp h4
    generalize hx : wF enc.toExpEnc (reluS (xs (7 + 3 * T + M))) = x at he hk2 hxw
    obtain ⟨hUf, hus⟩ := relu_invU hu enc (hwf _ hdU) hx (by rw [he]; omega)
      (fun h => by rw [h] at he; simp at he)
    have hUf' : xs (7 + 3 * T + M) = chartF E 0 ⟨false, 1, x.k⟩ := by
      rw [hUf]; cases x; simp only at hus he ⊢; rw [hus, he]
    have hk := (UV _ hUf' hxw.2 hk2 hJ hX).mp h5
    rw [hk] at hUf'
    refine ⟨hJ, hX, hUf', fun u huT => ?_⟩
    have hxw' : (wF enc.toExpEnc (reluS (xs (u + 1)))).wf P E :=
      wF_wf _ (reluS_wf (hwf _ (by omega)))
    obtain ⟨hs, he1, hkq⟩ := (hfree _ hxw' u huT rfl (hUsh hUf')).mp (h6 u huT)
    generalize hy : wF enc.toExpEnc (reluS (xs (u + 1))) = y at hs he1 hkq
    obtain ⟨hf, -⟩ := relu_invU hu enc (hwf _ (by omega)) hy (by rw [he1]; omega)
      (fun h => by rw [h] at he1; simp at he1)
    refine ⟨y.k, ?_, hkq⟩
    rw [hf]; cases y; simp only at hs he1 ⊢; rw [hs, he1]
  · rintro ⟨hJ, hX, hU, hF⟩
    have hxU : wF enc.toExpEnc (reluS (xs (7 + 3 * T + M))) =
        ⟨false, 1, 2 ^ P - 2 ^ (q + 1)⟩ := by
      rw [hU, chart_relu rfl, wF_c0 hu enc _ (by show 1 < H; omega)]
    obtain ⟨e3, e4⟩ := hU3 _ (fwf (by omega) (by omega)) hxU
    refine ⟨hJ, hX, e3.mpr (show 1 % 2 ^ (E - 1) = 1 from Nat.mod_eq_of_lt (by omega)),
      e4.mpr (show (2 ^ P - 2 ^ (q + 1)) % 2 = 0 by omega),
      (UV _ hU (by omega) (by omega) hJ hX).mpr rfl, fun u huT => ?_⟩
    obtain ⟨k, hk, hkq⟩ := hF u huT
    have hkw := hwf (u + 1) (by omega)
    rw [hk] at hkw
    exact (hfree ⟨false, 1, k⟩ (fwf (by omega) hkw.2.2) u huT
      (by rw [hk, chart_relu rfl, wF_c0 hu enc _ (by show 1 < H; omega)]) (hUsh hU)).mpr
      ⟨rfl, rfl, hkq⟩

end UextMSB

/-- Assembly for unsigned-extended encodings: basis gadget, pins, and the `Lt`-masked tiling
formula, over signed inputs. -/
theorem mainU {P E H K W N p0 δ T M d : Nat} {Ht Vt : Nat → Nat → Bool} {init : List Nat}
    {ex : Nat → Nat} (hu : UP P E H) (enc : UnsignedExtEnc E)
    (hU1 : ∀ e : Int, -(2 ^ (E - 1) - 2 : Int) ≤ e → e < 0 → enc.code e ≠ 2 ^ (E - 1) + 1)
    (R : SignedArith P E) (ord : Nat → List Nat)
    (hord : ∀ v, (ord v).Perm (List.range d)) (hPδ : P = p0 + δ)
    (hW : 1 ≤ W) (hN : N = W * W) (hp0 : p0 = N + W) (hKE : E = K + 3)
    (hKP : 2 * 2 ^ K ≤ P)
    (hd : d = 7 + 3 * T + M + 1 + 2 * K) (hM : M = init.length + 4) (hm : init.length ≤ W)
    (hT : ∀ t ∈ init, t < T)
    (hex0 : ex 0 = 1) (hex1 : ex 1 = W) (hex2 : ex 2 = N) (hex3 : ex 3 = p0)
    (hexc : ∀ c, ex (4 + c) = c + 1) :
    (∃ xs : Nat → FZS, (∀ v, v < d → (xs v).wf P E) ∧
      (Fml.conj (allRange K (stepFml T M)) (Fml.conj (pinFml T M E ex)
        (Fml.trL (Lt T M) (phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) Ht Vt init)))).holdsMSB
        (1 + E + P) (fun v i => (outU R ord xs T M v).word P E enc.toExpEnc i))
      ↔ SolvW W T Ht Vt init := by
  subst hPδ
  have hNW : W ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left W hW
  have hexr := hexr_of (M := M) hW hN hp0 hex0 hex1 hex2 hex3 hexc (by omega)
  have hE2 := hu.E2; have hh := hu.hH; have hpp := hu.hP; have hEH := hu.HE
  have hHg := hu.H_ge; have hsh := hu.shift
  have hpE : p0 < 2 ^ E := by omega
  have hd2 : 2 ≤ d := by omega
  have hdel : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
  have hd1 : 2 ^ (δ + 1) = 2 * 2 ^ δ := by rw [Nat.pow_succ]; omega
  have hPd : 2 ^ (δ + 1) ≤ 2 ^ (p0 + δ) := Nat.pow_le_pow_right (by decide) (by omega)
  have hP1 : 2 ^ (p0 + δ) = 2 * 2 ^ (p0 + δ - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hcode0 : ∀ a, 0 + 1 ≤ a → a ≤ 0 + p0 + 1 →
      enc.code ((a : Int) - ((0 : Nat) : Int)) = a := by
    intro a h1 h2
    rw [show (a : Int) - ((0 : Nat) : Int) = ((a : Nat) : Int) by omega]
    exact enc.nonneg_eq a (by omega)
  -- the tiling part, for any `xs` whose `U` is pinned
  have tiling : ∀ xs : Nat → FZS, (∀ v, v < d → (xs v).wf (p0 + δ) E) →
      xs (7 + 3 * T + M) = chartF E 0 ⟨false, 1, 2 ^ (p0 + δ) - 2 ^ (δ + 1)⟩ →
      ∀ ys : Nat → Flt, (∀ v, v < 7 + 3 * T + M → xs v = chartF E 0 (liftF 0 δ (ys v))) →
      (∀ v, v < 7 + 3 * T + M → (ys v).wf p0 E) → ys 0 = ⟨false, 0, 0⟩ →
      (∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0) →
      (∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩) →
      ((Fml.trL (Lt T M) (phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) Ht Vt init)).holdsMSB
        (1 + E + (p0 + δ)) (fun v i => (outU R ord xs T M v).word (p0 + δ) E enc.toExpEnc i) ↔
        GoodP p0 W N T Ht Vt init (fun v j => mb p0 (ys v) j)) := by
    intro xs hwf hU ys hxs hwfy hJ hfree hX
    obtain ⟨-, c1, -, -⟩ := constsU hu R T M d ord xs hd2 hord hwf
    have hUsh : outU R ord xs T M (nL T M + 5) =
        chartF E 0 ⟨false, 2, 2 ^ (p0 + δ) - 2 ^ δ⟩ := by
      rw [outU_ush hu R T M d ord xs hd2 hord hwf (by omega) _ hU (by omega) (by omega)]
      congr 2; omega
    have rw0 : ∀ v (w : Flt), outU R ord xs T M v = chartF E 0 w → w.e < H →
        Rep (p0 + δ) E (fun v i => (outU R ord xs T M v).word (p0 + δ) E enc.toExpEnc i)
          (.var v) w :=
      fun v w h he => rep_varF _ _ v (by rw [h, wF_c0 hu enc _ he])
    have hLt : Rep (p0 + δ) E
        (fun v i => (outU R ord xs T M v).word (p0 + δ) E enc.toExpEnc i)
        (Lt T M) ⟨true, 2 ^ E - 1, 2 ^ δ - 1⟩ := by
      have h := rep_xor (rw0 _ _ hUsh (by show 2 < H; omega)) (rw0 _ _ c1 (by show 2 < H; omega))
      have e : fX ⟨false, 2, 2 ^ (p0 + δ) - 2 ^ δ⟩ ⟨false, 2, 0⟩ =
          ⟨false, 0, 2 ^ (p0 + δ) - 2 ^ δ⟩ := by simp [fX]
      rw [e] at h; unfold Lt; exact rep_not_mant (by omega) h
    exact tilingS (o := 0) (h := 0) enc.toExpEnc hE2 R ord hord (by omega) hW hN hp0 hpE hM hm
      hT hex0 hex1 hex2 hex3 hexc (by omega) (by omega) hcode0 xs hwf _
      (fun v hv => outU_lt R ord xs T M v (by unfold nL; omega)) (Lt T M)
      (window_of_rep rfl hLt) ys hxs hwfy hJ hfree hX
  constructor
  · rintro ⟨xs, hwf, hb', hpin, htil⟩
    obtain ⟨hbi, hbv⟩ := basisU_iff hu enc R T M d ord xs K hd2 hord (by omega) hwf hKP
    have hYk := hbv (fun s hs => ((hbi.mp hb') s hs).1)
    obtain ⟨hJ, hX, hU, hF⟩ := (pinsU_iff hu enc R T M d ord xs hU1 (q := δ) ex hd2 hord
      (by omega) hwf rfl (by omega) (by omega) hexr hex3 (fun j hj => hYk j (by omega))).mp hpin
    let ys : Nat → Flt := fun v => trc δ (lowr 1 (wF enc.toExpEnc (xs v)))
    have hys : ∀ v (w : Flt), w.e < H → xs v = chartF E 0 w → ys v = trc δ (lowr 1 w) := by
      intro v w hw h
      show trc δ (lowr 1 (wF enc.toExpEnc (xs v))) = _
      rw [h, wF_c0 hu enc _ hw]
    have hxs : ∀ v, v < 7 + 3 * T + M → xs v = chartF E 0 (liftF 0 δ (ys v)) := by
      intro v hv
      by_cases h0 : v = 0
      · subst h0
        rw [hys 0 _ (by show 1 < H; omega) hJ,
          lift_trc 0 δ _ (by show 0 + 1 ≤ 1; omega) (Nat.zero_mod _), hJ]
      by_cases h1 : v < 7 + 3 * T
      · obtain ⟨k, hk, hkq⟩ := hF (v - 1) (by omega)
        rw [show v - 1 + 1 = v by omega] at hk
        rw [hys v _ (by show 1 < H; omega) hk, lift_trc 0 δ _ (by show 0 + 1 ≤ 1; omega) hkq, hk]
      · have := hX (v - (7 + 3 * T)) (by omega)
        rw [show 7 + 3 * T + (v - (7 + 3 * T)) = v by omega] at this
        have hev := hexr (v - (7 + 3 * T)) (by omega)
        rw [hys v _ (by show ex (v - (7 + 3 * T)) + 1 < H; omega) this,
          lift_trc 0 δ _ (by show 0 + 1 ≤ ex (v - (7 + 3 * T)) + 1; omega) (Nat.zero_mod _), this]
    have hwfy : ∀ v, v < 7 + 3 * T + M → (ys v).wf p0 E := by
      intro v hv
      have h := hwf v (by omega)
      rw [hxs v hv] at h
      unfold chartF at h
      rw [flt_wf_iff hE2] at h
      obtain ⟨-, h2, h3⟩ := h
      simp only [liftF] at h2 h3
      refine ⟨by omega, ?_⟩
      rw [Nat.pow_add] at h3
      exact Nat.lt_of_mul_lt_mul_right h3
    have hJy : ys 0 = ⟨false, 0, 0⟩ := by
      rw [hys 0 _ (by show 1 < H; omega) hJ]
      show (⟨false, 1 - 1, 0 / 2 ^ δ⟩ : Flt) = _
      rw [Nat.sub_self, Nat.zero_div]
    have hfreey : ∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0 := by
      intro u hu
      obtain ⟨k, hk, _⟩ := hF u hu
      rw [hys _ _ (by show 1 < H; omega) hk]
      exact ⟨rfl, Nat.sub_self _⟩
    have hXy : ∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩ := by
      intro i hi
      have := hexr i hi
      rw [hys _ _ (by show ex i + 1 < H; omega) (hX i hi)]
      show (⟨false, ex i + 1 - 1, 0 / 2 ^ δ⟩ : Flt) = _
      rw [Nat.zero_div, Nat.add_sub_cancel]
    exact good_solvable hW hN hp0 hm hT
      ((tiling xs hwf hU ys hxs hwfy hJy hfreey hXy).mp htil)
  · rintro ⟨τ, hτ, hinit, hH, hV⟩
    let ys : Nat → Flt := fun v =>
      ⟨false, if 7 + 3 * T ≤ v then ex (v - (7 + 3 * T)) else 0, kOf p0 (Pw p0 W N T τ v)⟩
    have hk0 : ∀ v, (v = 0 ∨ 7 + 3 * T ≤ v) → kOf p0 (Pw p0 W N T τ v) = 0 := by
      intro v hv
      unfold kOf
      apply natOfBits_false
      intro i
      simp [Pw, P0_out hv]
    have hle : ∀ v, v < 7 + 3 * T + M → (ys v).e ≤ p0 := by
      intro v hv
      show (if 7 + 3 * T ≤ v then ex (v - (7 + 3 * T)) else 0) ≤ p0
      split
      · exact (hexr _ (by omega)).2
      · exact Nat.zero_le _
    have hwfy : ∀ v, v < 7 + 3 * T + M → (ys v).wf p0 E := fun v hv =>
      ⟨by have := hle v hv; omega, kOf_lt p0 _⟩
    have hJ : ys 0 = ⟨false, 0, 0⟩ := by
      show (⟨false, if 7 + 3 * T ≤ 0 then ex (0 - (7 + 3 * T)) else 0,
        kOf p0 (Pw p0 W N T τ 0)⟩ : Flt) = ⟨false, 0, 0⟩
      rw [hk0 0 (Or.inl rfl), ifN (by omega)]
    have hfree : ∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0 := by
      intro u _
      refine ⟨rfl, ?_⟩
      show (if 7 + 3 * T ≤ u + 1 then ex (u + 1 - (7 + 3 * T)) else 0) = 0
      rw [ifN (by omega)]
    have hX : ∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩ := by
      intro i _
      show (⟨false, if 7 + 3 * T ≤ 7 + 3 * T + i then ex (7 + 3 * T + i - (7 + 3 * T)) else 0,
        kOf p0 (Pw p0 W N T τ (7 + 3 * T + i))⟩ : Flt) = ⟨false, ex i, 0⟩
      rw [hk0 _ (Or.inr (by omega)), ifP (by omega), show 7 + 3 * T + i - (7 + 3 * T) = i by omega]
    have hF : (fun v j => mb p0 (ys v) j) = Pw p0 W N T τ := by
      funext v j
      show mb p0 ⟨false, _, kOf p0 (Pw p0 W N T τ v)⟩ j = Pw p0 W N T τ v j
      rw [mb_kOf]
      unfold Pw
      cases decide (1 ≤ j ∧ j ≤ p0) <;> rfl
    let xs : Nat → FZS := fun v =>
      if v < 7 + 3 * T + M then chartF E 0 (liftF 0 δ (ys v))
      else if v = 7 + 3 * T + M then chartF E 0 ⟨false, 1, 2 ^ (p0 + δ) - 2 ^ (δ + 1)⟩
      else if (v - (7 + 3 * T + M) - 1) % 2 = 0 then
        chartF E 0 ⟨false, 2 * 2 ^ ((v - (7 + 3 * T + M) - 1) / 2 + 1), 0⟩
      else chartF E 0 ⟨false, 0, 2 ^ (p0 + δ - 2 ^ ((v - (7 + 3 * T + M) - 1) / 2 + 1))⟩
    have hxlo : ∀ v, v < 7 + 3 * T + M → xs v = chartF E 0 (liftF 0 δ (ys v)) :=
      fun v hv => ifP hv
    have hxU : xs (7 + 3 * T + M) = chartF E 0 ⟨false, 1, 2 ^ (p0 + δ) - 2 ^ (δ + 1)⟩ := by
      show (if _ then _ else _) = _
      rw [ifN (by omega), ifP rfl]
    have hxY : ∀ s, xs (iY T M s) = chartF E 0 ⟨false, 2 * 2 ^ (s + 1), 0⟩ := by
      intro s
      show (if _ then _ else _) = _
      unfold iY
      rw [ifN (by omega), ifN (by omega), ifP (by omega),
        show (7 + 3 * T + M + 1 + 2 * s - (7 + 3 * T + M) - 1) / 2 = s by omega]
    have hxZ : ∀ s, xs (iZ T M s) = chartF E 0 ⟨false, 0, 2 ^ (p0 + δ - 2 ^ (s + 1))⟩ := by
      intro s
      show (if _ then _ else _) = _
      unfold iZ
      rw [ifN (by omega), ifN (by omega), ifN (by omega),
        show (7 + 3 * T + M + 2 + 2 * s - (7 + 3 * T + M) - 1) / 2 = s by omega]
    have hwfx : ∀ v, v < d → (xs v).wf (p0 + δ) E := by
      intro v hv
      by_cases h1 : v < 7 + 3 * T + M
      · rw [hxlo v h1]
        have hl := hle v h1
        have e : liftF 0 δ (ys v) = ⟨false, (ys v).e + (0 + 1), (ys v).k * 2 ^ δ⟩ := rfl
        rw [e]
        exact (hu.ch rfl (by omega) (by
          rw [Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right (kOf_lt _ _) (Nat.two_pow_pos δ))).wf hE2
      by_cases h2 : v = 7 + 3 * T + M
      · subst h2; rw [hxU]
        exact (hu.ch rfl (by omega) (by omega)).wf hE2
      have hs : (v - (7 + 3 * T + M) - 1) / 2 < K := by omega
      have hpow : 2 ^ ((v - (7 + 3 * T + M) - 1) / 2 + 1) ≤ 2 ^ K :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpos := Nat.two_pow_pos ((v - (7 + 3 * T + M) - 1) / 2 + 1)
      by_cases h3 : (v - (7 + 3 * T + M) - 1) % 2 = 0
      · rw [show v = iY T M ((v - (7 + 3 * T + M) - 1) / 2) by unfold iY; omega, hxY]
        exact (hu.ch rfl (by omega) (Nat.two_pow_pos _)).wf hE2
      · rw [show v = iZ T M ((v - (7 + 3 * T + M) - 1) / 2) by unfold iZ; omega, hxZ]
        exact (hu.ch rfl (by omega) (Nat.pow_lt_pow_right (by decide) (by omega))).wf hE2
    obtain ⟨hbi, hbv⟩ := basisU_iff hu enc R T M d ord xs K hd2 hord (by omega) hwfx hKP
    have hYk := hbv (fun s _ => hxY s)
    have hJx : xs 0 = chartF E 0 ⟨false, 1, 0⟩ := by
      rw [hxlo 0 (by omega), hJ]
      show chartF E 0 ⟨false, 0 + (0 + 1), 0 * 2 ^ δ⟩ = _
      simp only [Nat.zero_add, Nat.zero_mul]
    have hXx : ∀ i, i < M → xs (7 + 3 * T + i) = chartF E 0 ⟨false, ex i + 1, 0⟩ := by
      intro i hi; rw [hxlo _ (by omega), hX i hi]
      show chartF E 0 ⟨false, ex i + (0 + 1), 0 * 2 ^ δ⟩ = _
      simp only [Nat.zero_add, Nat.zero_mul]
    have hFx : ∀ u, u < 6 + 3 * T →
        ∃ k, xs (u + 1) = chartF E 0 ⟨false, 1, k⟩ ∧ k % 2 ^ δ = 0 := by
      intro u hu
      refine ⟨(ys (u + 1)).k * 2 ^ δ, ?_, Nat.mul_mod_left _ _⟩
      rw [hxlo _ (by omega)]
      obtain ⟨hs, he⟩ := hfree u hu
      show chartF E 0 ⟨(ys (u + 1)).s, (ys (u + 1)).e + (0 + 1), (ys (u + 1)).k * 2 ^ δ⟩ = _
      simp only [hs, he, Nat.zero_add]
    refine ⟨xs, hwfx, hbi.mpr (fun s _ => ⟨hxY s, hxZ s⟩),
      (pinsU_iff hu enc R T M d ord xs hU1 (q := δ) ex hd2 hord (by omega) hwfx rfl (by omega)
        (by omega) hexr hex3 (fun j hj => hYk j (by omega))).mpr ⟨hJx, hXx, hxU, hFx⟩, ?_⟩
    apply (tiling xs hwfx hxU ys hxlo hwfy hJ hfree hX).mpr
    rw [hF]
    exact complete_good hW hN hp0 hm hτ hinit hH hV

/-! ### Correctness of `reduceMSB` on signed inputs, unsigned-extended encodings -/

/-- **Theorem 4.** MSB-first literals (`reduceMSB`), signed §2 domain, every unsigned-extended
exponent encoding in which `2^(E-1) + 1` is not the code of a negative exponent (`hU1`; e.g. two's
complement), every operand-level arithmetic, every summation order. -/
theorem reduction_correct_msb_signed_uext (I : TilingInst) (hI : I.wf)
    (enc : UnsignedExtEnc (reduceMSB I).E)
    (hU1 : ∀ e : Int, -(2 ^ ((reduceMSB I).E - 1) - 2 : Int) ≤ e → e < 0 →
      enc.code e ≠ 2 ^ ((reduceMSB I).E - 1) + 1)
    (R : SignedArith (reduceMSB I).p (reduceMSB I).E)
    (ord : Nat → List Nat) (hord : ∀ v, (ord v).Perm (List.range (reduceMSB I).d)) :
    (reduceMSB I).SatSignedMSB enc.toExpEnc R ord ↔ I.Solvable := by
  have hN1 : 1 ≤ 4 ^ I.n := Nat.one_le_pow _ _ (by decide)
  have h22 : 2 ^ (2 * I.n + 2) = 4 * 4 ^ I.n := by
    rw [Nat.pow_add, Nat.pow_mul]; simp [Nat.mul_comm]
  have hK : 2 ^ (2 * I.n) = 4 ^ I.n := by rw [Nat.pow_mul]
  have hWN : 2 ^ I.n ≤ 4 ^ I.n := by
    rw [four_pow]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos I.n)
  have hu : UP (4 * 4 ^ I.n - 2) (2 * I.n + 3) (4 * 4 ^ I.n) :=
    ⟨by omega, by rw [show 2 * I.n + 3 - 1 = 2 * I.n + 2 by omega, h22], by omega⟩
  have key := mainU (P := 4 * 4 ^ I.n - 2) (E := 2 * I.n + 3) (H := 4 * 4 ^ I.n) (K := 2 * I.n)
    (W := 2 ^ I.n) (N := 4 ^ I.n) (p0 := 4 ^ I.n + 2 ^ I.n)
    (δ := 4 * 4 ^ I.n - 2 - (4 ^ I.n + 2 ^ I.n)) (T := I.T) (M := I.init.length + 4)
    (d := (reduceMSB I).d) (Ht := I.H) (Vt := I.V) (init := I.init) (ex := mkExp I.n)
    hu enc hU1 R ord hord (by omega) Nat.one_le_two_pow (four_pow I.n) rfl rfl (by omega) rfl rfl
    hI.1 hI.2 (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp]) (by simp [mkExp])
    (mkExp_add4 I.n)
  refine Iff.trans ?_ key
  have hσ : ∀ (xs : Nat → FZS), ∀ v, v < nL I.T (I.init.length + 4) + 6 + 6 * (2 * I.n) → ∀ i,
      (paperNeuronGS R (ord v) ((reduceMSB I).net.getD v (.constB 0)) xs).word
        (reduceMSB I).p (reduceMSB I).E enc.toExpEnc i =
      (outU R ord xs I.T (I.init.length + 4) v).word (4 * 4 ^ I.n - 2) (2 * I.n + 3)
        enc.toExpEnc i := by
    intro xs v hv i
    have : (reduceMSB I).net.getD v (.constB 0) = netG I.T (I.init.length + 4) v := by
      show ((List.range _).map _).getD v _ = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]; rfl
    rw [this]; rfl
  constructor
  · rintro ⟨xs, hwf, -, h2⟩
    exact ⟨xs, hwf, (Fml.holdsMSB_congr (hσ xs) _ (phi2_okMSB I hI)).mp h2⟩
  · rintro ⟨xs, hwf, h2⟩
    exact ⟨xs, hwf, fun _ _ => rfl, (Fml.holdsMSB_congr (hσ xs) _ (phi2_okMSB I hI)).mpr h2⟩

end QFnnReach
