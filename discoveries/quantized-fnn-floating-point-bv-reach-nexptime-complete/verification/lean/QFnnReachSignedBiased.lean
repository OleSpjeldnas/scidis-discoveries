import QFnnReachSigned

namespace QFnnReach

/-! ## 8. `reduceMSBBiased`: exponent basis, pins, assembly -/

theorem outB_base {P E : Nat} (R : SignedArith P E) (ord : Nat → List Nat) (xs : Nat → FZS)
    (T M m r : Nat) (hr : r < 8) : outB R ord xs T M m (nL T M + r) =
    paperNeuronGS R (ord (nL T M + r)) ((baseB T M m).getD r (.constB 0)) xs := by
  unfold outB; rw [netGB_base T M m r hr]

theorem outB_lt {P E : Nat} (R : SignedArith P E) (ord : Nat → List Nat) (xs : Nat → FZS)
    (T M m v : Nat) (hv : v < nL T M) :
    outB R ord xs T M m v = paperNeuronGS R (ord v) (ofN (netFn T M v)) xs := by
  unfold outB; rw [netGB_lt T M m v hv]

/-- The OR of the `Y_j ⊕ C₀` selected by the bits of `v`: the word of `⟨0, v mod 2^j, 0⟩`. -/
theorem rep_expOrB {P E : Nat} {σ : Nat → Nat → Bool} (T M v J : Nat)
    (hY : ∀ j, j < J →
      Rep P E σ (Term.xor (.var (oYB T M j)) (.var (nL T M))) ⟨false, 2 ^ j, 0⟩) :
    ∀ j, j ≤ J → Rep P E σ (expOrB T M v j) ⟨false, v % 2 ^ j, 0⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    have h := rep_const (P := P) (E := E) (σ := σ) (c := 0) (Nat.two_pow_pos P)
    rw [show v % 2 ^ 0 = 0 by rw [Nat.pow_zero, Nat.mod_one]]; exact h
  | succ j ihj =>
    intro hj
    have ih := ihj (by omega)
    rw [expOrB]
    have h2 : Rep P E σ
        (if v.testBit j then Term.xor (.var (oYB T M j)) (.var (nL T M)) else .const 0)
        ⟨false, if v.testBit j then 2 ^ j else 0, 0⟩ := by
      cases hb : v.testBit j
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact rep_const (Nat.two_pow_pos P)
      · simp only [↓reduceIte]; exact hY j (by omega)
    have h3 := rep_or ih h2
    have e : fO ⟨false, v % 2 ^ j, 0⟩ ⟨false, if v.testBit j then 2 ^ j else 0, 0⟩ =
        ⟨false, v % 2 ^ (j + 1), 0⟩ := by simp [fO, mod_two_pow_succ]
    rw [e] at h3; exact h3

theorem lift_trc (H δ : Nat) (w : Flt) (he : H + 1 ≤ w.e) (hk : w.k % 2 ^ δ = 0) :
    liftF H δ (trc δ (lowr (H + 1) w)) = w := by
  cases w with
  | mk s e k =>
    show (⟨s, e - (H + 1) + (H + 1), k / 2 ^ δ * 2 ^ δ⟩ : Flt) = ⟨s, e, k⟩
    simp only at he hk
    rw [Nat.sub_add_cancel he, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hk)]

section BiasedMSB2
variable {P E c H B : Nat} (hp : BP P E c H B) (R : SignedArith P E) (T M d : Nat)
  (ord : Nat → List Nat) (xs : Nat → FZS)
include hp

theorem outB_copyY (s : Nat) (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hwf : ∀ v, v < d → (xs v).wf P E) (hdY : iY T M s < d) {w : Flt} (hw : w.s = false)
    (hy : xs (iY T M s) = chartF E B w) :
    outB R ord xs T M (2 ^ c) (oBB T M s) = chartF E B w := by
  have h := outB_step R ord xs T M (2 ^ c) s 0 (by omega)
  simp only [Nat.add_zero] at h
  rw [h]
  show paperNeuronGS R _ (.copy (iY T M s)) xs = _
  rw [gS_copy R hp.E2 (hord _) hd2 xs hwf _ hdY, hy, chart_relu hw]

/-- The basis gadget of `reduceMSBBiased` holds iff every guessed basis input has its intended
value; then `Y_j = 2^(c + 2^j)` for all `j ≤ K + 2`. -/
theorem basisB_iff (K : Nat) (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hdd : 7 + 3 * T + M + 1 + 2 * K ≤ d) (hwf : ∀ v, v < d → (xs v).wf P E)
    (hKH : ∀ s, s < K → 2 * 2 ^ (s + 2) + 8 ≤ H) :
    ((allRange K (stepFB T M)).holdsMSB (1 + E + P)
        (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i) ↔
      ∀ s, s < K → xs (iY T M s) = chartF E B ⟨false, H + 2 * 2 ^ (s + 2), 0⟩ ∧
        xs (iZ T M s) = chartF E B ⟨false, H, 2 ^ (P - 2 ^ (s + 2))⟩) ∧
    ((∀ s, s < K → xs (iY T M s) = chartF E B ⟨false, H + 2 * 2 ^ (s + 2), 0⟩) →
      ∀ j, j ≤ K + 2 →
        outB R ord xs T M (2 ^ c) (oYB T M j) = chartF E B ⟨false, H + 2 ^ j, 0⟩) := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := constsB hp R T M d ord xs hd2 hord hwf
  have hb := hp.hB; have hpp := hp.hP; have hcc := hp.hc
  have hIH : ∀ s, s ≤ K →
      (∀ s', s' < s → xs (iY T M s') = chartF E B ⟨false, H + 2 * 2 ^ (s' + 2), 0⟩) →
      outB R ord xs T M (2 ^ c) (oYB T M (s + 2)) = chartF E B ⟨false, H + 2 ^ (s + 2), 0⟩ ∧
      outB R ord xs T M (2 ^ c) (oMB T M (s + 2)) =
        chartF E B ⟨false, H + 2 ^ (s + 2), 2 ^ (P - 2 ^ (s + 2))⟩ ∧
      (0 < s → xs (iY T M (s - 1)) = chartF E B ⟨false, H + 2 ^ (s + 2), 0⟩) := by
    intro s hs hc
    cases s with
    | zero =>
      refine ⟨?_, ?_, fun h => absurd h (by omega)⟩
      · simpa [oYB] using c3
      · simpa [oMB] using c5
    | succ s =>
      have hy := hc s (by omega)
      have hk := hKH s (by omega)
      have h4 : 2 ^ (s + 2) = 4 * 2 ^ s := by
        rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm]
      have h8 : 2 ^ (s + 1 + 2) = 8 * 2 ^ s := by
        rw [Nat.pow_add, Nat.pow_add, show (2 : Nat) ^ 2 = 4 from rfl, Nat.pow_one]; omega
      have e2 : 2 * 2 ^ (s + 2) = 2 ^ (s + 1 + 2) := by omega
      rw [e2] at hy
      have hdY : iY T M s < d := by unfold iY; omega
      have hpos : 1 ≤ 2 ^ (s + 1 + 2) := Nat.one_le_two_pow
      refine ⟨?_, ?_, fun _ => hy⟩
      · rw [show oYB T M (s + 1 + 2) = oBB T M s by
          unfold oYB; rw [ifN (by omega), ifN (by omega), ifN (by omega),
            show s + 1 + 2 - 3 = s by omega]]
        exact outB_copyY hp R T M d ord xs s hd2 hord hwf hdY rfl hy
      · rw [show oMB T M (s + 1 + 2) = oBB T M s + 4 by
          unfold oMB; rw [ifN (by omega), show s + 1 + 2 - 3 = s by omega]]
        exact outB_YC hp R T M d ord xs s (2 ^ (s + 1 + 2)) hd2 hord hwf hdY hy hpos
          (by omega) (by omega)
  have hstep : ∀ s, s < K →
      (∀ s', s' < s → xs (iY T M s') = chartF E B ⟨false, H + 2 * 2 ^ (s' + 2), 0⟩) →
      ((stepFB T M s).holdsMSB (1 + E + P)
          (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i) ↔
        xs (iY T M s) = chartF E B ⟨false, H + 2 * 2 ^ (s + 2), 0⟩ ∧
          xs (iZ T M s) = chartF E B ⟨false, H, 2 ^ (P - 2 ^ (s + 2))⟩) := by
    intro s hs hc
    obtain ⟨hY, hM, hYin⟩ := hIH s (by omega) hc
    have hdY : iY T M s < d := by unfold iY; omega
    have hdZ : iZ T M s < d := by unfold iZ; omega
    exact stepB_iff hp R T M d ord xs s hd2 hord hwf hdY hdZ (by unfold iY; omega) (hKH s hs)
      c0 c1 c2 c3 c4 hY hM hYin
  refine ⟨?_, ?_⟩
  · rw [holdsMSB_allRange]
    constructor
    · intro h
      have key : ∀ t, t ≤ K → ∀ s, s < t →
          xs (iY T M s) = chartF E B ⟨false, H + 2 * 2 ^ (s + 2), 0⟩ ∧
          xs (iZ T M s) = chartF E B ⟨false, H, 2 ^ (P - 2 ^ (s + 2))⟩ := by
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
    match j, hj with
    | 0, _ => simpa [oYB] using c1
    | 1, _ => simpa [oYB] using c2
    | s + 2, hj => exact (hIH s (by omega) (fun s' _ => hc s' (by omega))).1

theorem outB_copyL (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hwf : ∀ v, v < d → (xs v).wf P E) (v : Nat) (hv : v < 7 + 3 * T + M) (hvd : v < d) :
    outB R ord xs T M (2 ^ c) v = reluS (xs v) := by
  rw [outB_lt R ord xs T M _ v (by unfold nL; omega)]
  unfold netFn; rw [ifP hv]
  exact gS_copy R hp.E2 (hord v) hd2 xs hwf v hvd

theorem outB_mark (i a : Nat) (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hwf : ∀ v, v < d → (xs v).wf P E) (hi : i < M) (hdd : 7 + 3 * T + M ≤ d)
    (hJ : xs 0 = chartF E B ⟨false, H + 1, 0⟩)
    (hX : xs (7 + 3 * T + i) = chartF E B ⟨false, H + (a + 1), 0⟩) (ha1 : 1 ≤ a) (haP : a ≤ P)
    (haB : a + 2 ≤ B) :
    outB R ord xs T M (2 ^ c) (7 + 3 * T + M + i) =
      chartF E B ⟨false, H + (a + 1), 2 ^ (P - a)⟩ := by
  have hb := hp.hB; have hcc := hp.hc; have hH8 := hp.H_ge
  rw [outB_lt R ord xs T M _ _ (by unfold nL; omega)]
  unfold netFn
  rw [ifN (by omega), ifP (by omega),
    show 7 + 3 * T + (7 + 3 * T + M + i - (7 + 3 * T + M)) = 7 + 3 * T + i by omega]
  have hEP : 2 ^ (H + (a + 1)) * 2 ^ (P - a) = 2 ^ (H + 1) * 2 ^ P := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hPa : 2 ^ (P - a) < 2 ^ P := Nat.pow_lt_pow_right (by decide) (by omega)
  exact gS_add R hp.E2 (hord _) xs hwf _ 0 (by omega) (by omega) (by omega) _ _ _ hX hJ
    (hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos P))
    (hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos P))
    (hp.ch rfl (by omega) (by omega) hPa)
    (by simp only [val, Nat.add_zero]; rw [Nat.mul_add, hEP])

/-- `Ush = U + 4·2^c` for `U = 2^(c+1) (1 + k/2^P)`, `k` even. -/
theorem outB_ush (hd2 : 2 ≤ d) (hord : ∀ v, (ord v).Perm (List.range d))
    (hwf : ∀ v, v < d → (xs v).wf P E) (hdU : 7 + 3 * T + M < d) (k : Nat)
    (hU : xs (7 + 3 * T + M) = chartF E B ⟨false, H + 1, k⟩) (hk : k < 2 ^ P) (hk2 : k % 2 = 0) :
    outB R ord xs T M (2 ^ c) (nL T M + 7) = chartF E B ⟨false, H + 2, 2 ^ (P - 1) + k / 2⟩ := by
  have hb := hp.hB; have hcc := hp.hc; have hH8 := hp.H_ge; have hpp := hp.hP
  have hP1 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hH2 : 2 ^ (H + 2) = 2 * 2 ^ (H + 1) := by
    rw [show H + 2 = (H + 1) + 1 by omega, Nat.pow_succ]; omega
  rw [outB_base R ord xs T M _ 7 (by omega)]
  show paperNeuronGS R _ (.addB (7 + 3 * T + M) ((4 * 2 ^ c : Nat) : Int)) xs = _
  exact gS_addB R hp.E2 (hord _) hd2 xs hwf (4 * 2 ^ c) _ hdU ⟨false, H + 2, 0⟩ _ _ hU
    (hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos P))
    (hp.valH 2 0 4 (by simp only [Nat.reducePow]; omega))
    (hp.ch rfl (by omega) (by omega) hk) (hp.ch rfl (by omega) (by omega) (by omega))
    (by
      obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      simp only [val, show 2 * j / 2 = j by omega, Nat.add_zero]
      rw [hH2, hP1]
      generalize 2 ^ (H + 1) = A
      generalize 2 ^ (P - 1) = Q
      grind)

theorem pinB_relu {σ : Nat → Nat → Bool} {a t : Term} {z : FZS} {w : Flt} (hz : z.wf P E)
    (hw : w.wf P E) (hws : w.s = false) (hw0 : w.e ≠ 0)
    (ha : Rep P E σ a (wF (encB hp) (reluS z))) (ht : Rep P E σ t w) :
    (Fml.eq a t).holdsMSB (1 + E + P) σ ↔ z = chartF E B w := by
  rw [eq_rep ha ht (wF_wf _ (reluS_wf hz)) hw]
  constructor
  · intro h; exact (hp.relu_inv hz h hw0).1
  · rintro rfl; rw [chart_relu hws, hp.wF_cB]

/-- The pins and the `U` gadget of `reduceMSBBiased` hold iff `J = 2^(c+1)`,
`X_i = 2^(c + ex i + 1)`, `U = 2^(c+1) (2 - 2^{-p₀})`, and the free inputs are
`2^(c+1) (1 + k/2^P)` with `2^q ∣ k`. -/
theorem pinsB_iff {p0 q : Nat} (ex : Nat → Nat) (hd2 : 2 ≤ d)
    (hord : ∀ v, (ord v).Perm (List.range d)) (hdU : 7 + 3 * T + M < d)
    (hwf : ∀ v, v < d → (xs v).wf P E) (hPq : P = p0 + q) (hp0 : 2 ≤ p0) (hpB : p0 + 2 ≤ B)
    (hM4 : 4 ≤ M) (hex : ∀ i, i < M → 1 ≤ ex i ∧ ex i ≤ p0) (hex3 : ex 3 = p0)
    (hYk : ∀ j, j < E - 1 →
      outB R ord xs T M (2 ^ c) (oYB T M j) = chartF E B ⟨false, H + 2 ^ j, 0⟩) :
    (pinFB T M E ex).holdsMSB (1 + E + P)
        (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i) ↔
      xs 0 = chartF E B ⟨false, H + 1, 0⟩ ∧
      (∀ i, i < M → xs (7 + 3 * T + i) = chartF E B ⟨false, H + (ex i + 1), 0⟩) ∧
      xs (7 + 3 * T + M) = chartF E B ⟨false, H + 1, 2 ^ P - 2 ^ (q + 1)⟩ ∧
      (∀ u, u < 6 + 3 * T → ∃ k, xs (u + 1) = chartF E B ⟨false, H + 1, k⟩ ∧ k % 2 ^ q = 0) := by
  obtain ⟨c0, c1, c2, -, -, -⟩ := constsB hp R T M d ord xs hd2 hord hwf
  have hE2 := hp.E2; have hh := hp.hH; have hb := hp.hB; have hpp := hp.hP; have hEH := hp.HE
  have hH8 := hp.H_ge; have hcc := hp.hc
  have hqP : 2 ^ q ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
  have hq1 : 2 ^ (q + 1) ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
  have hq2 : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ]; omega
  have hP1 : 2 ^ P = 2 * 2 ^ (P - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hq0 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hP4 : 4 ≤ 2 ^ P := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ P by omega); simpa using this
  have hrexp : ∀ v, v < H → Rep P E (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i)
      (expTB T M E v) ⟨false, H + v, 0⟩ := by
    intro v hv
    have hYr : ∀ j, j < E - 1 →
        Rep P E (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i)
          (Term.xor (.var (oYB T M j)) (.var (nL T M))) ⟨false, 2 ^ j, 0⟩ := by
      intro j hj
      have h := rep_xor (rep_cB hp (hYk j hj)) (rep_cB hp c0)
      have e : fX ⟨false, H + 2 ^ j, 0⟩ ⟨false, H, 0⟩ = ⟨false, 2 ^ j, 0⟩ := by
        simp only [fX, Bool.xor_self, Nat.xor_self]; rw [hh, pow_pow_xor hj]
      rwa [e] at h
    have h := rep_or (rep_cB hp c0) (rep_expOrB T M v (E - 1) hYr (E - 1) (Nat.le_refl _))
    have e : fO ⟨false, H, 0⟩ ⟨false, v % 2 ^ (E - 1), 0⟩ = ⟨false, H + v, 0⟩ := by
      simp only [fO, Bool.or_false, Nat.or_zero]
      rw [← hh, Nat.mod_eq_of_lt hv, hh, or_top (by rw [← hh]; exact hv)]
    rw [e] at h; exact h
  have rv : ∀ v, v < 7 + 3 * T + M →
      Rep P E (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i)
        (.var v) (wF (encB hp) (reluS (xs v))) := by
    intro v hv
    have := rep_var (P := P) (encB hp) (outB R ord xs T M (2 ^ c)) v
    rwa [outB_copyL hp R T M d ord xs hd2 hord hwf v hv (by omega)] at this
  have r6 : Rep P E (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i)
      (.var (nL T M + 6)) (wF (encB hp) (reluS (xs (7 + 3 * T + M)))) := by
    have := rep_var (P := P) (encB hp) (outB R ord xs T M (2 ^ c)) (nL T M + 6)
    rwa [outB_base R ord xs T M _ 6 (by omega),
      show (baseB T M (2 ^ c)).getD 6 (.constB 0) = .copy (7 + 3 * T + M) from rfl,
      gS_copy R hE2 (hord _) hd2 xs hwf _ hdU] at this
  have rc0 := rep_cB (P := P) hp c0
  have rc1 := rep_cB (P := P) hp c1
  have rc2 := rep_cB (P := P) hp c2
  have rz : Rep P E (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i) (.const 0)
      ⟨false, 0, 0⟩ := rep_const (Nat.two_pow_pos P)
  have r1 : Rep P E (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i) (.const 1)
      ⟨false, 0, 1⟩ := rep_const (by omega)
  have w1 : Flt.wf P E ⟨false, H + 1, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  have w00 : Flt.wf P E ⟨false, 0, 0⟩ := fwf (by omega) (Nat.two_pow_pos P)
  -- `J` and the `X` pins
  have A1 := pinB_relu hp (hwf 0 (by omega)) w1 rfl (by show H + 1 ≠ 0; omega) (rv 0 (by omega)) rc1
  have A2 : (∀ i, i < M → (Fml.eq (.var (7 + 3 * T + i)) (expTB T M E (ex i + 1))).holdsMSB
      (1 + E + P) (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i)) ↔
      ∀ i, i < M → xs (7 + 3 * T + i) = chartF E B ⟨false, H + (ex i + 1), 0⟩ :=
    forall_congr' fun i => imp_congr_right fun hi => by
      have := hex i hi
      exact pinB_relu hp (hwf _ (by omega)) (fwf (by omega) (Nat.two_pow_pos P)) rfl
        (by show H + (ex i + 1) ≠ 0; omega) (rv _ (by omega)) (hrexp _ (by omega))
  -- the `U` gadget, given its value
  have UV : ∀ k, xs (7 + 3 * T + M) = chartF E B ⟨false, H + 1, k⟩ → k < 2 ^ P → k % 2 = 0 →
      xs 0 = chartF E B ⟨false, H + 1, 0⟩ →
      (∀ i, i < M → xs (7 + 3 * T + i) = chartF E B ⟨false, H + (ex i + 1), 0⟩) →
      ((Fml.eq (Term.xor (.var (nL T M + 6)) (.var (nL T M + 7)))
        (.or (Term.xor (.var (7 + 3 * T + M + 3)) (.var (7 + 3 * T + 3)))
          (Term.xor (.var (nL T M + 1)) (.var (nL T M + 2))))).holdsMSB (1 + E + P)
        (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i) ↔
        k = 2 ^ P - 2 ^ (q + 1)) := by
    intro k hU hk hk2 hJ hX
    have r6' : Rep P E (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i)
        (.var (nL T M + 6)) ⟨false, H + 1, k⟩ := by
      rw [hU, chart_relu rfl, hp.wF_cB] at r6; exact r6
    have r7 := rep_cB (P := P) hp (outB_ush hp R T M d ord xs hd2 hord hwf hdU k hU hk hk2)
    have hX3 := hX 3 (by omega)
    rw [hex3] at hX3
    have rm := rep_cB (P := P) hp (outB_mark hp R T M d ord xs 3 p0 hd2 hord hwf (by omega)
      (by omega) hJ hX3 (by omega) (by omega) hpB)
    have rx : Rep P E (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i)
        (.var (7 + 3 * T + 3)) ⟨false, H + (p0 + 1), 0⟩ := by
      have := rv (7 + 3 * T + 3) (by omega); rwa [hX3, chart_relu rfl, hp.wF_cB] at this
    rw [eq_rep (rep_xor r6' r7) (rep_or (rep_xor rm rx) (rep_xor rc1 rc2))
      (fX_wf (fwf (by omega) hk) (fwf (by omega) (by omega)))
      (fO_wf (fX_wf (fwf (by omega) (Nat.pow_lt_pow_right (by decide) (by omega)))
        (fwf (by omega) (Nat.two_pow_pos P))) (fX_wf w1 (fwf (by omega) (Nat.two_pow_pos P))))]
    have eR : fO (fX ⟨false, H + (p0 + 1), 2 ^ (P - p0)⟩ ⟨false, H + (p0 + 1), 0⟩)
        (fX ⟨false, H + 1, 0⟩ ⟨false, H + 2, 0⟩) = ⟨false, (H + 1) ^^^ (H + 2), 2 ^ q⟩ := by
      simp only [fX, fO, Nat.xor_self, Nat.xor_zero, Nat.zero_or, Nat.or_zero, Bool.xor_self,
        Bool.or_self]
      rw [show P - p0 = q by omega]
    rw [eR]
    show (⟨false, (H + 1) ^^^ (H + 2), k ^^^ (2 ^ (P - 1) + k / 2)⟩ : Flt) = _ ↔ _
    constructor
    · intro h; exact u_bits hk (by omega) (congrArg Flt.k h)
    · rintro rfl; rw [u_bits_rev (by omega)]
  have rL := hrexp (2 ^ (E - 1) - 1) (by omega)
  have hU3 : ∀ x : Flt, x.wf P E → wF (encB hp) (reluS (xs (7 + 3 * T + M))) = x →
      ((Fml.eq (.and (.var (nL T M + 6)) (expTB T M E (2 ^ (E - 1) - 1))) (.var (nL T M + 1))).holdsMSB
        (1 + E + P) (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i) ↔
          x.e = H + 1) ∧
      ((Fml.eq (.and (.var (nL T M + 6)) (.const 1)) (.const 0)).holdsMSB
        (1 + E + P) (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i) ↔
          x.k % 2 = 0) := by
    intro x hxw hx
    rw [hx] at r6
    rw [eq_rep (rep_and r6 rL) rc1 (fA_wf (fwf (by omega) (Nat.two_pow_pos P))) w1,
      eq_rep (rep_and r6 r1) rz (fA_wf (fwf (by omega) (by omega))) w00]
    have eL : H + (2 ^ (E - 1) - 1) = 2 ^ E - 1 := by omega
    simp only [fA, Flt.mk.injEq, Bool.and_false, Nat.and_zero, true_and, and_true, eL,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hxw.1]
    have := Nat.and_two_pow_sub_one_eq_mod x.k 1
    simp only [Nat.pow_one, show 2 - 1 = 1 from rfl] at this
    rw [this]
  have hfree : ∀ x : Flt, x.wf P E → ∀ u, u < 6 + 3 * T →
      wF (encB hp) (reluS (xs (u + 1))) = x →
      outB R ord xs T M (2 ^ c) (nL T M + 7) = chartF E B ⟨false, H + 2, 2 ^ P - 2 ^ q⟩ →
      ((Fml.eq (.and (.var (u + 1)) (LtB T M)) (.var (nL T M + 1))).holdsMSB
        (1 + E + P) (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i) ↔
        x.s = false ∧ x.e = H + 1 ∧ x.k % 2 ^ q = 0) := by
    intro x hxw u hu hx h7
    have ru := rv (u + 1) (by omega)
    rw [hx] at ru
    have rLt : Rep P E (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i)
        (LtB T M) ⟨true, 2 ^ E - 1, 2 ^ q - 1⟩ := by
      have h := rep_xor (rep_cB (P := P) hp h7) rc2
      have e : fX ⟨false, H + 2, 2 ^ P - 2 ^ q⟩ ⟨false, H + 2, 0⟩ =
          ⟨false, 0, 2 ^ P - 2 ^ q⟩ := by simp [fX]
      rw [e] at h
      unfold LtB
      exact rep_not_mant (by omega) h
    rw [eq_rep (rep_and ru rLt) rc1 (fA_wf (fwf (by omega) (by omega))) w1]
    simp only [fA, Flt.mk.injEq, Bool.and_true, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hxw.1]
  have hUsh : xs (7 + 3 * T + M) = chartF E B ⟨false, H + 1, 2 ^ P - 2 ^ (q + 1)⟩ →
      outB R ord xs T M (2 ^ c) (nL T M + 7) = chartF E B ⟨false, H + 2, 2 ^ P - 2 ^ q⟩ := by
    intro hU
    rw [outB_ush hp R T M d ord xs hd2 hord hwf hdU _ hU (by omega) (by omega)]
    congr 2; omega
  simp only [pinFB, holdsMSB_conj, holdsMSB_allRange]
  rw [A1, A2]
  constructor
  · rintro ⟨hJ, hX, h3, h4, h5, h6⟩
    have hxw : (wF (encB hp) (reluS (xs (7 + 3 * T + M)))).wf P E := wF_wf _ (reluS_wf (hwf _ hdU))
    obtain ⟨e3, e4⟩ := hU3 _ hxw rfl
    have he := e3.mp h3
    have hk2 := e4.mp h4
    generalize hx : wF (encB hp) (reluS (xs (7 + 3 * T + M))) = x at he hk2 hxw
    obtain ⟨hUf, hus⟩ := hp.relu_inv (hwf _ hdU) hx (by rw [he]; omega)
    have hUf' : xs (7 + 3 * T + M) = chartF E B ⟨false, H + 1, x.k⟩ := by
      rw [hUf]; cases x; simp only at hus he ⊢; rw [hus, he]
    have hk := (UV _ hUf' hxw.2 hk2 hJ hX).mp h5
    rw [hk] at hUf'
    refine ⟨hJ, hX, hUf', fun u hu => ?_⟩
    have hxw' : (wF (encB hp) (reluS (xs (u + 1)))).wf P E :=
      wF_wf _ (reluS_wf (hwf _ (by omega)))
    obtain ⟨hs, he1, hkq⟩ := (hfree _ hxw' u hu rfl (hUsh hUf')).mp (h6 u hu)
    generalize hy : wF (encB hp) (reluS (xs (u + 1))) = y at hs he1 hkq
    obtain ⟨hf, -⟩ := hp.relu_inv (hwf _ (by omega)) hy (by rw [he1]; omega)
    refine ⟨y.k, ?_, hkq⟩
    rw [hf]; cases y; simp only at hs he1 ⊢; rw [hs, he1]
  · rintro ⟨hJ, hX, hU, hF⟩
    have hxU : wF (encB hp) (reluS (xs (7 + 3 * T + M))) = ⟨false, H + 1, 2 ^ P - 2 ^ (q + 1)⟩ := by
      rw [hU, chart_relu rfl, hp.wF_cB]
    obtain ⟨e3, e4⟩ := hU3 _ (fwf (by omega) (by omega)) hxU
    refine ⟨hJ, hX, e3.mpr rfl, e4.mpr (show (2 ^ P - 2 ^ (q + 1)) % 2 = 0 by omega),(UV _ hU (by omega) (by omega) hJ hX).mpr rfl,
      fun u hu => ?_⟩
    obtain ⟨k, hk, hkq⟩ := hF u hu
    have hkw := hwf (u + 1) (by omega)
    rw [hk] at hkw
    exact (hfree ⟨false, H + 1, k⟩ (fwf (by omega) hkw.2.2) u hu
      (by rw [hk, chart_relu rfl, hp.wF_cB]) (hUsh hU)).mpr ⟨rfl, rfl, hkq⟩

end BiasedMSB2

/-- Assembly for the biased encodings: basis gadget, pins, and the `LtB`-masked tiling formula. -/
theorem mainB {P E c H B K W N p0 δ T M d : Nat} {Ht Vt : Nat → Nat → Bool} {init : List Nat}
    {ex : Nat → Nat} (hp : BP P E c H B) (R : SignedArith P E) (ord : Nat → List Nat)
    (hord : ∀ v, (ord v).Perm (List.range d)) (hPδ : P = p0 + δ)
    (hW : 1 ≤ W) (hN : N = W * W) (hp0 : p0 = N + W) (hKE : E = K + 4)
    (hKH : ∀ s, s < K → 2 * 2 ^ (s + 2) + 8 ≤ H) (hpB : p0 + 2 ≤ B)
    (hd : d = 7 + 3 * T + M + 1 + 2 * K) (hM : M = init.length + 4) (hm : init.length ≤ W)
    (hT : ∀ t ∈ init, t < T)
    (hex0 : ex 0 = 1) (hex1 : ex 1 = W) (hex2 : ex 2 = N) (hex3 : ex 3 = p0)
    (hexc : ∀ c, ex (4 + c) = c + 1) :
    (∃ xs : Nat → FZS, (∀ v, v < d → (xs v).wf P E) ∧
      (Fml.conj (allRange K (stepFB T M)) (Fml.conj (pinFB T M E ex)
        (Fml.trL (LtB T M) (phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) Ht Vt init)))).holdsMSB
        (1 + E + P) (fun v i => (outB R ord xs T M (2 ^ c) v).word P E (encB hp) i))
      ↔ SolvW W T Ht Vt init := by
  subst hPδ
  have hNW : W ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left W hW
  have hexr := hexr_of (M := M) hW hN hp0 hex0 hex1 hex2 hex3 hexc (by omega)
  have hE2 := hp.E2; have hh := hp.hH; have hb := hp.hB; have hpp := hp.hP; have hEH := hp.HE
  have hH8 := hp.H_ge; have hcc := hp.hc; have hsh := hp.shift
  have hpE : p0 < 2 ^ E := by omega
  have hd2 : 2 ≤ d := by omega
  have hdel : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
  have hd1 : 2 ^ (δ + 1) = 2 * 2 ^ δ := by rw [Nat.pow_succ]; omega
  have hPd : 2 ^ (δ + 1) ≤ 2 ^ (p0 + δ) := Nat.pow_le_pow_right (by decide) (by omega)
  have hP1 : 2 ^ (p0 + δ) = 2 * 2 ^ (p0 + δ - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hcodeB : ∀ a, H + 1 ≤ a → a ≤ H + p0 + 1 → (encB hp).code ((a : Int) - (B : Int)) = a := by
    intro a h1 h2
    show ((a : Int) - (B : Int) + (2 ^ (E - 1) - (c : Int))).toNat = a
    rw [ipow2, ← hh]; omega
  -- the tiling part, for any `xs` whose `U` is pinned
  have tiling : ∀ xs : Nat → FZS, (∀ v, v < d → (xs v).wf (p0 + δ) E) →
      xs (7 + 3 * T + M) = chartF E B ⟨false, H + 1, 2 ^ (p0 + δ) - 2 ^ (δ + 1)⟩ →
      ∀ ys : Nat → Flt, (∀ v, v < 7 + 3 * T + M → xs v = chartF E B (liftF H δ (ys v))) →
      (∀ v, v < 7 + 3 * T + M → (ys v).wf p0 E) → ys 0 = ⟨false, 0, 0⟩ →
      (∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0) →
      (∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩) →
      ((Fml.trL (LtB T M) (phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) Ht Vt init)).holdsMSB
        (1 + E + (p0 + δ)) (fun v i => (outB R ord xs T M (2 ^ c) v).word (p0 + δ) E (encB hp) i) ↔
        GoodP p0 W N T Ht Vt init (fun v j => mb p0 (ys v) j)) := by
    intro xs hwf hU ys hxs hwfy hJ hfree hX
    obtain ⟨-, -, c2, -, -, -⟩ := constsB hp R T M d ord xs hd2 hord hwf
    have hUsh : outB R ord xs T M (2 ^ c) (nL T M + 7) =
        chartF E B ⟨false, H + 2, 2 ^ (p0 + δ) - 2 ^ δ⟩ := by
      rw [outB_ush hp R T M d ord xs hd2 hord hwf (by omega) _ hU (by omega) (by omega)]
      congr 2; omega
    have hLt : Rep (p0 + δ) E
        (fun v i => (outB R ord xs T M (2 ^ c) v).word (p0 + δ) E (encB hp) i)
        (LtB T M) ⟨true, 2 ^ E - 1, 2 ^ δ - 1⟩ := by
      have h := rep_xor (rep_cB (P := p0 + δ) hp hUsh) (rep_cB (P := p0 + δ) hp c2)
      have e : fX ⟨false, H + 2, 2 ^ (p0 + δ) - 2 ^ δ⟩ ⟨false, H + 2, 0⟩ =
          ⟨false, 0, 2 ^ (p0 + δ) - 2 ^ δ⟩ := by simp [fX]
      rw [e] at h; unfold LtB; exact rep_not_mant (by omega) h
    exact tilingS (o := B) (h := H) (encB hp) hE2 R ord hord (by omega) hW hN hp0 hpE hM hm hT
      hex0 hex1 hex2 hex3 hexc (by rw [← hh]; omega) (by rw [hsh]; omega) hcodeB xs hwf _
      (fun v hv => outB_lt R ord xs T M _ v (by unfold nL; omega)) (LtB T M)
      (window_of_rep rfl hLt) ys hxs hwfy hJ hfree hX
  constructor
  · rintro ⟨xs, hwf, hb', hpin, htil⟩
    obtain ⟨hbi, hbv⟩ := basisB_iff hp R T M d ord xs K hd2 hord (by omega) hwf hKH
    have hYk := hbv (fun s hs => ((hbi.mp hb') s hs).1)
    obtain ⟨hJ, hX, hU, hF⟩ := (pinsB_iff hp R T M d ord xs (q := δ) ex hd2 hord (by omega) hwf
      rfl (by omega) hpB (by omega) hexr hex3 (fun j hj => hYk j (by omega))).mp hpin
    let ys : Nat → Flt := fun v => trc δ (lowr (H + 1) (wF (encB hp) (xs v)))
    have hys : ∀ v w, xs v = chartF E B w → ys v = trc δ (lowr (H + 1) w) := by
      intro v w h; show trc δ (lowr (H + 1) (wF (encB hp) (xs v))) = _; rw [h, hp.wF_cB]
    have hxs : ∀ v, v < 7 + 3 * T + M → xs v = chartF E B (liftF H δ (ys v)) := by
      intro v hv
      by_cases h0 : v = 0
      · subst h0; rw [hys 0 _ hJ, lift_trc H δ _ (Nat.le_refl _) (Nat.zero_mod _), hJ]
      by_cases h1 : v < 7 + 3 * T
      · obtain ⟨k, hk, hkq⟩ := hF (v - 1) (by omega)
        rw [show v - 1 + 1 = v by omega] at hk
        rw [hys v _ hk, lift_trc H δ _ (Nat.le_refl _) hkq, hk]
      · have := hX (v - (7 + 3 * T)) (by omega)
        rw [show 7 + 3 * T + (v - (7 + 3 * T)) = v by omega] at this
        rw [hys v _ this, lift_trc H δ _ (Nat.add_le_add_left (Nat.le_add_left 1 _) H)
          (Nat.zero_mod _), this]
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
      rw [hys 0 _ hJ]
      show (⟨false, H + 1 - (H + 1), 0 / 2 ^ δ⟩ : Flt) = _
      rw [Nat.sub_self, Nat.zero_div]
    have hfreey : ∀ u, u < 6 + 3 * T → (ys (u + 1)).s = false ∧ (ys (u + 1)).e = 0 := by
      intro u hu
      obtain ⟨k, hk, _⟩ := hF u hu
      rw [hys _ _ hk]
      exact ⟨rfl, Nat.sub_self _⟩
    have hXy : ∀ i, i < M → ys (7 + 3 * T + i) = ⟨false, ex i, 0⟩ := by
      intro i hi
      rw [hys _ _ (hX i hi)]
      show (⟨false, H + (ex i + 1) - (H + 1), 0 / 2 ^ δ⟩ : Flt) = _
      rw [Nat.zero_div, show H + (ex i + 1) - (H + 1) = ex i by omega]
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
      if v < 7 + 3 * T + M then chartF E B (liftF H δ (ys v))
      else if v = 7 + 3 * T + M then chartF E B ⟨false, H + 1, 2 ^ (p0 + δ) - 2 ^ (δ + 1)⟩
      else if (v - (7 + 3 * T + M) - 1) % 2 = 0 then
        chartF E B ⟨false, H + 2 * 2 ^ ((v - (7 + 3 * T + M) - 1) / 2 + 2), 0⟩
      else chartF E B ⟨false, H, 2 ^ (p0 + δ - 2 ^ ((v - (7 + 3 * T + M) - 1) / 2 + 2))⟩
    have hxlo : ∀ v, v < 7 + 3 * T + M → xs v = chartF E B (liftF H δ (ys v)) :=
      fun v hv => ifP hv
    have hxU : xs (7 + 3 * T + M) = chartF E B ⟨false, H + 1, 2 ^ (p0 + δ) - 2 ^ (δ + 1)⟩ := by
      show (if _ then _ else _) = _
      rw [ifN (by omega), ifP rfl]
    have hxY : ∀ s, xs (iY T M s) = chartF E B ⟨false, H + 2 * 2 ^ (s + 2), 0⟩ := by
      intro s
      show (if _ then _ else _) = _
      unfold iY
      rw [ifN (by omega), ifN (by omega), ifP (by omega),
        show (7 + 3 * T + M + 1 + 2 * s - (7 + 3 * T + M) - 1) / 2 = s by omega]
    have hxZ : ∀ s, xs (iZ T M s) = chartF E B ⟨false, H, 2 ^ (p0 + δ - 2 ^ (s + 2))⟩ := by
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
        have e : liftF H δ (ys v) = ⟨false, (ys v).e + (H + 1), (ys v).k * 2 ^ δ⟩ := rfl
        rw [e]
        exact (hp.ch rfl (by omega) (by omega) (by
          rw [Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right (kOf_lt _ _) (Nat.two_pow_pos δ))).wf hE2
      by_cases h2 : v = 7 + 3 * T + M
      · subst h2; rw [hxU]
        exact (hp.ch rfl (by omega) (by omega) (by omega)).wf hE2
      have hs : (v - (7 + 3 * T + M) - 1) / 2 < K := by omega
      have hk := hKH _ hs
      have hpos := Nat.two_pow_pos ((v - (7 + 3 * T + M) - 1) / 2 + 2)
      by_cases h3 : (v - (7 + 3 * T + M) - 1) % 2 = 0
      · rw [show v = iY T M ((v - (7 + 3 * T + M) - 1) / 2) by unfold iY; omega, hxY]
        exact (hp.ch rfl (by omega) (by omega) (Nat.two_pow_pos _)).wf hE2
      · rw [show v = iZ T M ((v - (7 + 3 * T + M) - 1) / 2) by unfold iZ; omega, hxZ]
        exact (hp.ch rfl (by omega) (by omega)
          (Nat.pow_lt_pow_right (by decide) (by omega))).wf hE2
    obtain ⟨hbi, hbv⟩ := basisB_iff hp R T M d ord xs K hd2 hord (by omega) hwfx hKH
    have hYk := hbv (fun s _ => hxY s)
    have hJx : xs 0 = chartF E B ⟨false, H + 1, 0⟩ := by
      rw [hxlo 0 (by omega), hJ]
      show chartF E B ⟨false, 0 + (H + 1), 0 * 2 ^ δ⟩ = _
      rw [Nat.zero_add, Nat.zero_mul]
    have hXx : ∀ i, i < M → xs (7 + 3 * T + i) = chartF E B ⟨false, H + (ex i + 1), 0⟩ := by
      intro i hi; rw [hxlo _ (by omega), hX i hi]
      show chartF E B ⟨false, ex i + (H + 1), 0 * 2 ^ δ⟩ = _
      rw [Nat.zero_mul, show ex i + (H + 1) = H + (ex i + 1) by omega]
    have hFx : ∀ u, u < 6 + 3 * T →
        ∃ k, xs (u + 1) = chartF E B ⟨false, H + 1, k⟩ ∧ k % 2 ^ δ = 0 := by
      intro u hu
      refine ⟨(ys (u + 1)).k * 2 ^ δ, ?_, Nat.mul_mod_left _ _⟩
      rw [hxlo _ (by omega)]
      obtain ⟨hs, he⟩ := hfree u hu
      show chartF E B ⟨(ys (u + 1)).s, (ys (u + 1)).e + (H + 1), (ys (u + 1)).k * 2 ^ δ⟩ = _
      rw [hs, he, Nat.zero_add]
    refine ⟨xs, hwfx, hbi.mpr (fun s _ => ⟨hxY s, hxZ s⟩),
      (pinsB_iff hp R T M d ord xs (q := δ) ex hd2 hord (by omega) hwfx rfl (by omega) hpB
        (by omega) hexr hex3 (fun j hj => hYk j (by omega))).mpr ⟨hJx, hXx, hxU, hFx⟩, ?_⟩
    apply (tiling xs hwfx hxU ys hxlo hwfy hJ hfree hX).mpr
    rw [hF]
    exact complete_good hW hN hp0 hm hτ hinit hH hV

/-! ### Variable/constant bounds of `reduceMSBBiased` -/

theorem reduceMSBBiased_E (c : Nat) (I : TilingInst) : 2 ≤ (reduceMSBBiased c I).E := by
  show 2 ≤ 2 * I.n + 4; omega

theorem oYB_lt (T M K j : Nat) (hj : j ≤ K + 2) : oYB T M j < nL T M + 8 + 6 * K := by
  unfold oYB oBB
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem LtB_ok (T M K : Nat) : (LtB T M).ok (nL T M + 8 + 6 * K) 2 :=
  xor_ok (show _ < _ by omega) (show _ < _ by omega)

theorem stepsB_ok (T M K : Nat) : (allRange K (stepFB T M)).ok (nL T M + 8 + 6 * K) 2 := by
  refine allRange_ok.mpr fun s hs => ?_
  have h1 := oYB_lt T M K (s + 2) (by omega)
  have h2 : oMB T M (s + 2) < nL T M + 8 + 6 * K := by unfold oMB oBB; split <;> omega
  have hB : ∀ r, r < 6 → oBB T M s + r < nL T M + 8 + 6 * K := fun r hr => by unfold oBB; omega
  have hB0 := hB 0 (by omega); have hB1 := hB 1 (by omega); have hB2 := hB 2 (by omega)
  have hB3 := hB 3 (by omega); have hB4 := hB 4 (by omega); have hB5 := hB 5 (by omega)
  simp only [Nat.add_zero] at hB0
  simp only [stepFB, Fml.ok, Term.ok, Term.xor]
  repeat' apply And.intro
  all_goals first | omega | decide

theorem expOrB_ok {Bv Bc : Nat} (T M v : Nat) (hN : nL T M < Bv) :
    ∀ j, (∀ j', j' < j → oYB T M j' < Bv) → (expOrB T M v j).ok Bv Bc
  | 0, _ => Nat.two_pow_pos Bc
  | j + 1, h => ⟨expOrB_ok T M v hN j (fun j' hj' => h j' (by omega)), by
      show (if v.testBit j then Term.xor (.var (oYB T M j)) (.var (nL T M)) else .const 0).ok Bv Bc
      split
      · exact xor_ok (h j (by omega)) hN
      · exact Nat.two_pow_pos Bc⟩

theorem pinsB_ok (T M K : Nat) (ex : Nat → Nat) (hM : 4 ≤ M) :
    (pinFB T M (K + 4) ex).ok (nL T M + 8 + 6 * K) 2 := by
  have hE : ∀ j', j' < K + 4 - 1 → oYB T M j' < nL T M + 8 + 6 * K :=
    fun j' hj' => oYB_lt T M K j' (by omega)
  have hN : ∀ r, r < 8 → nL T M + r < nL T M + 8 + 6 * K := fun r hr => by omega
  have hl : ∀ v, v < 7 + 3 * T + M + M → v < nL T M + 8 + 6 * K :=
    fun v hv => by unfold nL; omega
  have hX : ∀ w, (expTB T M (K + 4) w).ok (nL T M + 8 + 6 * K) 2 :=
    fun w => ⟨hN 0 (by omega), expOrB_ok T M w (hN 0 (by omega)) _ hE⟩
  exact ⟨⟨hl 0 (by omega), hN 1 (by omega)⟩,
    allRange_ok.mpr fun i hi => ⟨hl _ (by omega), hX _⟩,
    ⟨⟨hN 6 (by omega), hX _⟩, hN 1 (by omega)⟩,
    ⟨⟨hN 6 (by omega), show 1 < 2 ^ 2 by decide⟩, Nat.two_pow_pos 2⟩,
    ⟨xor_ok (hN 6 (by omega)) (hN 7 (by omega)),
      xor_ok (hl _ (by omega)) (hl _ (by omega)), xor_ok (hN 1 (by omega)) (hN 2 (by omega))⟩,
    allRange_ok.mpr fun u hu => ⟨⟨hl _ (by omega), LtB_ok T M K⟩, hN 1 (by omega)⟩⟩

theorem phi2B_ok (c : Nat) (I : TilingInst) (hI : I.wf) :
    (reduceMSBBiased c I).phi2.ok (nL I.T (I.init.length + 4) + 8 + 6 * (2 * I.n)) 2 :=
  ⟨stepsB_ok _ _ _, pinsB_ok _ _ (2 * I.n) _ (by omega),
    Fml.ok_trL (LtB_ok _ _ _) _ (Fml.ok_mono (by unfold nL; omega) _
      (phi2_ok I.T (2 * I.n + 4) (I.init.length + 4) I.H I.V I.init (Nat.le_refl _) hI.2))⟩

/-! ### Correctness of `reduceMSBBiased` -/

/-- **Theorem 3.** MSB-first literals, signed §2 domain, biased exponent encodings
(`c = 2`: §2 minimum at code 0; `c = 1`: IEEE-754 bias), every operand-level arithmetic, every
summation order. -/
theorem reduction_correct_msb_signed_biased (I : TilingInst) (hI : I.wf) (c : Nat)
    (hc : c = 1 ∨ c = 2) (R : SignedArith (reduceMSBBiased c I).p (reduceMSBBiased c I).E)
    (ord : Nat → List Nat) (hord : ∀ v, (ord v).Perm (List.range (reduceMSBBiased c I).d)) :
    (reduceMSBBiased c I).SatSignedMSB (biasedEnc _ c (reduceMSBBiased_E c I) hc) R ord ↔
      I.Solvable := by
  have hN1 : 1 ≤ 4 ^ I.n := Nat.one_le_pow _ _ (by decide)
  have hK : 2 ^ (2 * I.n) = 4 ^ I.n := by rw [Nat.pow_mul]
  have hH : 8 * 4 ^ I.n = 2 ^ (2 * I.n + 4 - 1) := by
    rw [show 2 * I.n + 4 - 1 = 2 * I.n + 3 by omega, Nat.pow_add, hK]; simp [Nat.mul_comm]
  have hWN : 2 ^ I.n ≤ 4 ^ I.n := by
    rw [four_pow]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos I.n)
  have hp : BP (8 * 4 ^ I.n - 2) (2 * I.n + 4) c (8 * 4 ^ I.n) (8 * 4 ^ I.n - c) :=
    ⟨by omega, hH, by omega, by omega, hc⟩
  have hKH : ∀ s, s < 2 * I.n → 2 * 2 ^ (s + 2) + 8 ≤ 8 * 4 ^ I.n := by
    intro s hs
    have h1 : 2 ^ (s + 2) ≤ 2 ^ (2 * I.n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (2 * I.n + 1) = 2 * 4 ^ I.n := by rw [Nat.pow_succ, hK]; omega
    have h4 : 4 ≤ 4 ^ I.n := by
      have := Nat.pow_le_pow_right (show 0 < 4 by decide) (show 1 ≤ I.n by omega); simpa using this
    omega
  have key := mainB (P := 8 * 4 ^ I.n - 2) (E := 2 * I.n + 4) (c := c) (H := 8 * 4 ^ I.n)
    (B := 8 * 4 ^ I.n - c) (K := 2 * I.n) (W := 2 ^ I.n) (N := 4 ^ I.n)
    (p0 := 4 ^ I.n + 2 ^ I.n) (δ := 8 * 4 ^ I.n - 2 - (4 ^ I.n + 2 ^ I.n)) (T := I.T)
    (M := I.init.length + 4) (d := (reduceMSBBiased c I).d) (Ht := I.H) (Vt := I.V)
    (init := I.init) (ex := mkExp I.n) hp R ord hord (by omega) Nat.one_le_two_pow (four_pow I.n)
    rfl rfl hKH (by omega) rfl rfl hI.1 hI.2 (by simp [mkExp]) (by simp [mkExp])
    (by simp [mkExp]) (by simp [mkExp]) (mkExp_add4 I.n)
  refine Iff.trans ?_ key
  have hσ : ∀ (xs : Nat → FZS), ∀ v, v < nL I.T (I.init.length + 4) + 8 + 6 * (2 * I.n) → ∀ i,
      (paperNeuronGS R (ord v) ((reduceMSBBiased c I).net.getD v (.constB 0)) xs).word
        (reduceMSBBiased c I).p (reduceMSBBiased c I).E (biasedEnc _ c (reduceMSBBiased_E c I) hc) i =
      (outB R ord xs I.T (I.init.length + 4) (2 ^ c) v).word (8 * 4 ^ I.n - 2) (2 * I.n + 4)
        (encB hp) i := by
    intro xs v hv i
    have : (reduceMSBBiased c I).net.getD v (.constB 0) =
        netGB I.T (I.init.length + 4) (2 ^ c) v := by
      show ((List.range _).map _).getD v _ = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]; rfl
    rw [this]; rfl
  constructor
  · rintro ⟨xs, hwf, -, h2⟩
    exact ⟨xs, hwf, (Fml.holdsMSB_congr (hσ xs) _ (phi2B_ok c I hI)).mp h2⟩
  · rintro ⟨xs, hwf, h2⟩
    exact ⟨xs, hwf, fun _ _ => rfl, (Fml.holdsMSB_congr (hσ xs) _ (phi2B_ok c I hI)).mpr h2⟩

/-! ### Constants, `p`, size of `reduceMSBBiased` -/

theorem netGB_weights (T M m v : Nat) :
    (∀ j, ((netGB T M m v).wt j).natAbs ≤ 3) ∧ (netGB T M m v).bias.natAbs ≤ 17 * m := by
  have hcopy : ∀ u, (∀ j, ((NeuronG.copy u).wt j).natAbs ≤ 3) ∧
      (NeuronG.copy u).bias.natAbs ≤ 17 * m :=
    fun u => ⟨fun j => by simp only [NeuronG.wt]; split <;> decide, by simp [NeuronG.bias]⟩
  have hadd : ∀ u w, (∀ j, ((NeuronG.add u w).wt j).natAbs ≤ 3) ∧
      (NeuronG.add u w).bias.natAbs ≤ 17 * m :=
    fun u w => ⟨fun j => by simp only [NeuronG.wt]; split <;> split <;> decide,
      by simp [NeuronG.bias]⟩
  have hconst : ∀ b : Nat, b ≤ 17 * m → (∀ j, ((NeuronG.constB (b : Int)).wt j).natAbs ≤ 3) ∧
      (NeuronG.constB (b : Int)).bias.natAbs ≤ 17 * m :=
    fun b hb => ⟨fun j => by simp [NeuronG.wt], by simpa [NeuronG.bias] using hb⟩
  have haddB : ∀ u (b : Nat), b ≤ 17 * m → (∀ j, ((NeuronG.addB u (b : Int)).wt j).natAbs ≤ 3) ∧
      (NeuronG.addB u (b : Int)).bias.natAbs ≤ 17 * m :=
    fun u b hb => ⟨fun j => by simp only [NeuronG.wt]; split <;> decide,
      by simpa [NeuronG.bias] using hb⟩
  have hscale : ∀ (w : Nat) u, w ≤ 3 → (∀ j, ((NeuronG.scale (w : Int) u).wt j).natAbs ≤ 3) ∧
      (NeuronG.scale (w : Int) u).bias.natAbs ≤ 17 * m :=
    fun w u hw => ⟨fun j => by simp only [NeuronG.wt]; split <;> simp <;> omega,
      by simp [NeuronG.bias]⟩
  unfold netGB
  split
  · unfold ofN; split
    · exact hcopy _
    · exact hadd _ _
  · split
    · generalize v - nL T M = r
      match r with
      | 0 => exact hconst m (by omega)
      | 1 => exact hconst (2 * m) (by omega)
      | 2 => exact hconst (4 * m) (by omega)
      | 3 => exact hconst (16 * m) (by omega)
      | 4 => exact hconst (3 * m) (by omega)
      | 5 => exact hconst (17 * m) (by omega)
      | 6 => exact hcopy _
      | 7 => exact haddB _ (4 * m) (by omega)
      | _ + 8 => exact hconst 0 (by omega)
    · generalize (v - (nL T M + 8)) / 6 = s
      generalize (v - (nL T M + 8)) % 6 = r
      match r with
      | 0 => exact hcopy _
      | 1 => exact hcopy _
      | 2 => exact hscale 2 _ (by omega)
      | 3 => exact hscale 3 _ (by omega)
      | 4 => exact haddB _ m (by omega)
      | n + 5 =>
        rw [show stepNB T M m s (n + 5) = if s = 0 then .addB (iZ T M 0) ((16 * m : Nat) : Int)
          else .add (iY T M (s - 1)) (iZ T M s) from rfl]
        split
        · exact haddB _ (16 * m) (by omega)
        · exact hadd _ _

/-- Every BV literal of `reduceMSBBiased c I` is `0`, `1` or `3`; every weight has
`|w| ≤ 3` and every bias has `|b| ≤ 17 · 2^c ≤ 68`. -/
theorem reduceMSBBiased_consts (c : Nat) (I : TilingInst) :
    (reduceMSBBiased c I).phi1.allConsts (· ≤ 3) ∧ (reduceMSBBiased c I).phi2.allConsts (· ≤ 3) ∧
    ∀ nr ∈ (reduceMSBBiased c I).net,
      (∀ j, (nr.wt j).natAbs ≤ 3) ∧ nr.bias.natAbs ≤ 17 * 2 ^ c := by
  refine ⟨by simp [Fml.allConsts, reduceMSBBiased, trueF, Fml.consts, Term.consts], ?_, ?_⟩
  · intro x hx
    simp only [reduceMSBBiased, Fml.consts, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · have := Fml.ok_consts _ (stepsB_ok I.T (I.init.length + 4) (2 * I.n)) x hx
      simp at this; omega
    · have := Fml.ok_consts _ (pinsB_ok I.T (I.init.length + 4) (2 * I.n) (mkExp I.n) (by omega))
        x hx
      simp at this; omega
    · have := consts_trLF _ (by simp [LtB, Term.xor, Term.consts]) _ x hx; omega
  · intro nr hnr
    simp only [reduceMSBBiased, List.mem_map] at hnr
    obtain ⟨v, -, rfl⟩ := hnr
    exact netGB_weights _ _ _ v

/-- `p = 2^(E-1) - 2 = 8·4^n - 2` and `log₂ p ≤ 2n + 3`. -/
theorem reduceMSBBiased_log2_p (c : Nat) (I : TilingInst) :
    (reduceMSBBiased c I).p = 2 ^ ((reduceMSBBiased c I).E - 1) - 2 ∧
      Nat.log2 (reduceMSBBiased c I).p ≤ 2 * I.n + 3 := by
  have hK : 2 ^ (2 * I.n) = 4 ^ I.n := by rw [Nat.pow_mul]
  have hH : 2 ^ (2 * I.n + 3) = 8 * 4 ^ I.n := by rw [Nat.pow_add, hK]; simp [Nat.mul_comm]
  have hN1 : 1 ≤ 4 ^ I.n := Nat.one_le_pow _ _ (by decide)
  refine ⟨?_, log2_le_of_lt ?_⟩
  · show 8 * 4 ^ I.n - 2 = 2 ^ (2 * I.n + 4 - 1) - 2
    rw [show 2 * I.n + 4 - 1 = 2 * I.n + 3 by omega, hH]
  · show 8 * 4 ^ I.n - 2 < 2 ^ (2 * I.n + 3); omega

theorem expOrB_nodes (T M v : Nat) : ∀ j, (expOrB T M v j).nodes ≤ 10 * j + 1
  | 0 => by simp [expOrB, Term.nodes]
  | j + 1 => by
    have := expOrB_nodes T M v j
    simp only [expOrB, Term.nodes]
    split <;> simp only [Term.nodes, Term.xor] <;> omega

/-- Polynomial size: `S = T + |init| + n + 1`. -/
theorem reduceMSBBiased_size (c : Nat) (I : TilingInst) (hI : I.wf) :
    (reduceMSBBiased c I).phi1.size + (reduceMSBBiased c I).phi2.size +
        (reduceMSBBiased c I).net.length ≤ 200000 * (I.T + I.init.length + I.n + 1) ^ 3 ∧
    (reduceMSBBiased c I).d ≤ 12 * (I.T + I.init.length + I.n + 1) := by
  generalize hS : I.T + I.init.length + I.n + 1 = S
  have hS1 : 1 ≤ S := by omega
  refine ⟨?_, by simp only [reduceMSBBiased]; omega⟩
  have s2 := Fml.size_le _ (phi2B_ok c I hI)
  have n0 : ∀ s, (stepFB I.T (I.init.length + 4) s).nodes ≤ 150 := fun s => by
    simp [stepFB, Fml.nodes, Term.nodes, Term.xor]
  have n1 := allRange_nodes (2 * I.n) 150 _ (fun s _ => n0 s)
  have hX : ∀ w, (expTB I.T (I.init.length + 4) (2 * I.n + 4) w).nodes ≤ 10 * (2 * I.n + 3) + 3 := by
    intro w
    have := expOrB_nodes I.T (I.init.length + 4) w (2 * I.n + 4 - 1)
    simp only [expTB, Term.nodes]
    omega
  have nX := allRange_nodes (I.init.length + 4) (10 * (2 * I.n + 3) + 5)
    (fun i => Fml.eq (.var (7 + 3 * I.T + i))
      (expTB I.T (I.init.length + 4) (2 * I.n + 4) (mkExp I.n i + 1)))
    (fun i _ => by have := hX (mkExp I.n i + 1); simp only [Fml.nodes, Term.nodes]; omega)
  have nF := allRange_nodes (6 + 3 * I.T) 14
    (fun u => Fml.eq (.and (.var (u + 1)) (LtB I.T (I.init.length + 4)))
      (.var (nL I.T (I.init.length + 4) + 1)))
    (fun _ _ => by simp [Fml.nodes, Term.nodes, LtB, Term.xor])
  have nE := hX (2 ^ (2 * I.n + 4 - 1) - 1)
  have nT := Fml.nodes_trL (L := LtB I.T (I.init.length + 4)) (by simp [LtB, Term.xor, Term.nodes])
    (phi2F I.T (2 * I.n + 4) (7 + 3 * I.T + (I.init.length + 4))
      (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4)) I.H I.V I.init)
  have n2 := phi2_nodes I.T (2 * I.n + 4) (7 + 3 * I.T + (I.init.length + 4))
    (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4)) I.H I.V I.init
  have hP : (reduceMSBBiased c I).phi2.nodes ≤ 5000 * (S * S) := by
    have hTT : I.T * I.T ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
    have hSS : S ≤ S * S := Nat.le_mul_of_pos_left S hS1
    have hME : (I.init.length + 4) * (10 * (2 * I.n + 3) + 5 + 1) ≤ (5 * S) * (36 * S) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h180 : (5 * S) * (36 * S) = 180 * (S * S) := by rw [Nat.mul_mul_mul_comm]
    simp only [reduceMSBBiased, pinFB, Fml.nodes, Term.nodes, Term.xor] at nX nF nE nT ⊢
    omega
  have hNL : nL I.T (I.init.length + 4) + 8 + 6 * (2 * I.n) + 2 + 2 ≤ 30 * S := by
    unfold nL; omega
  have hS3 : S ^ 3 = S * S * S := by simp [Nat.pow_succ]
  have hmul := Nat.mul_le_mul hP hNL
  have h150 : 5000 * (S * S) * (30 * S) = 150000 * (S * S * S) := by
    rw [Nat.mul_mul_mul_comm, Nat.mul_assoc]
  have hlen : (reduceMSBBiased c I).net.length =
      nL I.T (I.init.length + 4) + 8 + 6 * (2 * I.n) := by
    simp [reduceMSBBiased]
  have hp1 : (reduceMSBBiased c I).phi1.size = 5 := by
    simp [reduceMSBBiased, trueF, Fml.size, Term.size, Nat.log2_zero]
  have hSSS : S ≤ S * S * S := Nat.le_trans (Nat.le_mul_of_pos_left S hS1)
    (Nat.le_mul_of_pos_right _ hS1)
  rw [hlen, hp1, hS3]
  omega

end QFnnReach
