import Switch.PolicyBound
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp

/-! # Existence of the policy with the claimed mean backlog -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Switch
open PolB

lemma one_le_Lam' {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Lam n := by
  unfold Lam
  have : (1:ℝ) ≤ 2 * n := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  linarith [Real.log_nonneg this]

/-- Splitting of a multigraph with degrees `≤ d` into matchings, as a function. -/
noncomputable def split (hK : KoenigStatement) {n : ℕ} (d : ℕ) (M : QMat n) : Fin d → Sched n := by
  classical
  exact if h : ∀ v, deg M v ≤ d then (hK n d M h).choose
    else fun _ => ⟨fun _ _ => false, by constructor <;> simp⟩

lemma split_spec (hK : KoenigStatement) {n : ℕ} (d : ℕ) (M : QMat n) (h : ∀ v, deg M v ≤ d) (i j : Fin n) :
    M i j = ∑ k, ((split hK d M k).1 i j).toNat := by
  unfold split
  rw [dif_pos h]
  exact (hK n d M h).choose_spec i j

theorem policy (hCl : ClassesStatement) (hSch : SchemeStatement) (hDy : DyadicStatement)
    (hK : KoenigStatement) (hTer : TerminalStatement) (hRes : ResidualStatement)
    (hP : ProbToolsStatement) : PolicyStatement := by
  refine ⟨10 ^ 12, by norm_num, ?_⟩
  intro n hn lam hA ε hε hε2 hload
  classical
  obtain ⟨I, cls, own, hI, hown, hwt⟩ := hCl n hn lam hA
  have hΛ := one_le_Lam' hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  set τ := ⌈((I:ℝ) + 4) / ε⌉₊ with hτ
  have hτlo : ((I:ℝ) + 4) ≤ τ * ε := by
    have := Nat.le_ceil (((I:ℝ) + 4) / ε)
    rwa [div_le_iff₀ hε] at this
  have hτhi : (τ:ℝ) ≤ 7 * Lam n / ε := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ ((I:ℝ) + 4) / ε by positivity)).le
    have h2 : (1:ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    calc (τ:ℝ) ≤ ((I:ℝ) + 4) / ε + 1 := h1
      _ ≤ ((I:ℝ) + 4) / ε + 1 / ε := by linarith
      _ = ((I:ℝ) + 5) / ε := by ring
      _ ≤ 7 * Lam n / ε := by gcongr; linarith
  have hI0 : (0:ℝ) ≤ I := Nat.cast_nonneg _
  have h8 : 8 ≤ τ := by
    have : (8:ℝ) ≤ τ := by nlinarith [(Nat.cast_nonneg τ : (0:ℝ) ≤ τ)]
    exact_mod_cast this
  have hτ0 : (0:ℝ) < τ := by exact_mod_cast (show 0 < τ by omega)
  have hIτ : I ≤ τ := by
    have : (I:ℝ) ≤ τ := by nlinarith
    exact_mod_cast this
  let Sc : ∀ c, Scheme (cls c) τ := fun c => Classical.choice (hSch n hn lam hA (cls c) τ h8)
  obtain ⟨mm, hmm, hmmT⟩ := hTer n
  set hh := Nat.clog 2 n with hhh
  have hh1 : n ≤ 2 ^ hh := Nat.le_pow_clog (by norm_num) n
  have hh2 : 2 ^ hh ≤ 2 * n := by
    rcases Nat.lt_or_ge 1 n with h | h
    · have := Nat.pow_pred_clog_lt_self 2 h
      have h3 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
      have : 2 ^ hh = 2 * 2 ^ (Nat.clog 2 n).pred := by
        rw [← pow_succ', ← hhh, Nat.pred_eq_sub_one]; congr 1; omega
      omega
    · have : n = 1 := by omega
      rw [hhh, this]; simp
  have hh1R : (n:ℝ) ≤ 2 ^ hh := by exact_mod_cast hh1
  have hh2R : (2:ℝ) ^ hh ≤ 2 * n := by exact_mod_cast hh2
  set g : ℝ := 2 ^ hh / n with hgdef
  have hg : 0 < g := by positivity
  set T : ℕ := 2 ^ hh * τ with hTdef
  have hTR : (T:ℝ) = 2 ^ hh * τ := by rw [hTdef]; push_cast; ring
  let cr : QMat n := fun i j => if own i j = none then ⌈(T:ℝ) * lam i j + g⌉₊ else 0
  set res := masked lam (fun i j => (own i j).isNone) with hresdef
  have hent : ∀ i j, (∑ c, (cls c).Q i j) + res i j = lam i j := by
    intro i j
    have hc : ∀ c, (cls c).Q i j = if own i j = some c then lam i j else 0 := by
      intro c
      show masked lam (cls c).mask i j = _
      unfold masked
      by_cases h : own i j = some c
      · rw [if_pos ((hown c i j).mpr h), if_pos h]
      · rw [if_neg (fun h' => h ((hown c i j).mp h')), if_neg h]
    simp only [hc, hresdef, masked]
    cases h : own i j with
    | none => simp
    | some c => simp
  have hdeg : ∀ v, (∑ c, degR (cls c).Q v) + degR res v = degR lam v := by
    intro v
    cases v with
    | inl i =>
      simp only [degR]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hent i j
    | inr j =>
      simp only [degR]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hent i j
  have hcre : ∀ i j, (cr i j : ℝ) ≤ T * res i j + (g + 1) := by
    intro i j
    have hl := hA.nonneg i j
    simp only [cr, hresdef, masked]
    cases h : own i j with
    | none =>
      simp only [if_true, Option.isNone_none]
      have := (Nat.ceil_lt_add_one (show 0 ≤ (T:ℝ) * lam i j + g by positivity)).le
      linarith
    | some c =>
      simp only [reduceCtorEq, if_false, Option.isNone_some, Nat.cast_zero, mul_zero, zero_add, Bool.false_eq_true]
      linarith
  have hcrd : ∀ v, (deg cr v : ℝ) / 2 ^ hh ≤ τ * degR res v + 2 := by
    intro v
    have h1 : (deg cr v : ℝ) ≤ T * degR res v + n * (g + 1) := by
      cases v with
      | inl i =>
        simp only [deg, degR]; push_cast
        calc _ ≤ ∑ j, ((T:ℝ) * res i j + (g + 1)) := Finset.sum_le_sum fun j _ => hcre i j
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
      | inr j =>
        simp only [deg, degR]; push_cast
        calc _ ≤ ∑ i, ((T:ℝ) * res i j + (g + 1)) := Finset.sum_le_sum fun i _ => hcre i j
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
    have h2 : (n:ℝ) * (g + 1) ≤ 2 * 2 ^ hh := by
      have : (n:ℝ) * g = 2 ^ hh := by rw [hgdef]; field_simp
      linarith
    rw [div_le_iff₀ (by positivity)]
    rw [hTR] at h1
    nlinarith
  let kk : Option ((c : Fin I) × Fin (Sc c).m) → ℕ := fun a => Option.elim a hh (fun p => (Sc p.1).h + p.2)
  let gg : Option ((c : Fin I) × Fin (Sc c).m) → Port n → ℝ := fun a v =>
    Option.elim a (deg cr v : ℝ) (fun p => ((Sc p.1).f p.2 v : ℝ))
  have hcap : ∀ v, 1 + ∑ a, gg a v / 2 ^ kk a ≤ ((τ - I : ℕ) : ℝ) := by
    intro v
    rw [Fintype.sum_option, Fintype.sum_sigma, Nat.cast_sub hIτ]
    have h1 : ∀ c, ∑ j : Fin (Sc c).m, gg (some ⟨c, j⟩) v / 2 ^ kk (some ⟨c, j⟩) ≤ τ * degR (cls c).Q v := by
      intro c
      have := (Sc c).f_cap v
      rw [Finset.sum_range] at this
      exact this
    have h2 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => h1 c
    rw [← Finset.mul_sum] at h2
    have h3 : gg none v / 2 ^ kk none ≤ τ * degR res v + 2 := hcrd v
    have h4 := hdeg v
    have h5 := hload v
    have h6 : (τ:ℝ) * ((∑ c, degR (cls c).Q v) + degR res v) ≤ τ * (1 - ε) := by
      rw [h4]; gcongr
    rw [mul_add] at h6
    linarith
  obtain ⟨F, hF1, hF2⟩ := hDy n (Option ((c : Fin I) × Fin (Sc c).m)) kk gg (τ - I) hcap
  let P : Pol lam :=
    { I := I, cls := cls, own := own, own_iff := hown, d := τ - I, τ := τ
      τ_eq := by omega
      τ_pos := by omega
      Sc := Sc, mm := mm, mm_max := hmm, hh := hh, cr := cr
      cr_own := fun i j h => if_neg h
      F := F
      F_causal := hF1
      sk := split hK (τ - I)
      Yok := fun Y => ∀ a b v, (deg (Y a b) v : ℝ) ≤ gg a v
      Yok_of := by
        intro Y h1 h2 a b v
        rcases a with _ | p
        · exact Nat.cast_le.mpr (h1 b v)
        · exact Nat.cast_le.mpr (h2 p b v)
      sk_eq := fun Y hY b i j => split_spec hK _ _ ((hF2 Y hY).1 b) i j
      F_lo := fun Y hY i j B => ((hF2 Y hY).2 i j B).1
      F_hi := fun Y hY i j B => ((hF2 Y hY).2 i j B).2 }
  have hQ1 : ∀ c v, degR (cls c).Q v ≤ 1 := fun c v =>
    (degR_mono (masked_le hA _) v).trans ((hload v).trans (by linarith))
  have hT : ∀ c : Fin P.I, ∀ K, ∑ k ∈ Finset.range K,
      ∫ ω, (total (tqEnd P.mm (P.per c) (fun k => P.R c k ω) k) : ℝ) ∂(mu lam)
      ≤ K * (P.per c * wt (P.cls c).Q) := by
    intro c K
    have hcast : ((P.per c : ℕ) : ℝ) = 2 ^ ((P.Sc c).h + (P.Sc c).m) := by unfold Pol.per; push_cast; rfl
    refine hmmT lam hA (P.per c) (P.per c * P.τ) (P.per_pos c) (fun k ω => P.R c k ω)
      (degR (P.cls c).Q) (wt (P.cls c).Q) (degR_nonneg (masked_nonneg hA _)) (hQ1 c) (sum_degR _)
      (fun k ω ω' h => P.R_causal c k ω ω' h) ?_ ?_ K
    · intro k v; rw [hcast]; exact (P.Sc c).left_mean k v
    · intro k v; rw [hcast]; exact (P.Sc c).left_sq k v
  obtain ⟨B0, hB⟩ := P.bound hP hA hRes hT g hg (by
    intro i j ho
    have h1 : P.cr i j = ⌈(T:ℝ) * lam i j + g⌉₊ := if_pos ho
    have h2 := Nat.le_ceil ((T:ℝ) * lam i j + g)
    have h3 : (P.TT : ℝ) = T := rfl
    rw [h1, h3]; linarith) hwt
  refine ⟨P.psi, B0, fun N => (hB N).trans ?_⟩
  gcongr
  -- constants
  have hwc : ∀ c : Fin P.I, 0 ≤ wt (P.cls c).Q := fun c => wt_nonneg (masked_nonneg hA _)
  have hc : ∀ c : Fin P.I, 7 * P.sw c + P.τ * wt (P.cls c).Q ≤ 3 * 10 ^ 10 * Lam n * τ * n := by
    intro c
    have hκ := (P.cls c).kap_pos
    have h1 : P.sw c ≤ 4 * 10 ^ 9 * Lam n * τ * n := by
      unfold Pol.sw
      calc _ ≤ (10 ^ 9 * Lam n * τ / (P.cls c).kap) * (4 * (P.cls c).kap * n) :=
            mul_le_mul (P.Sc c).size (P.cls c).weight (hwc c) (by positivity)
        _ = _ := by field_simp
    have h2 : wt (P.cls c).Q ≤ 4 * n := by
      refine (P.cls c).weight.trans ?_
      have := (P.cls c).kap_le
      nlinarith
    have h3 : (P.τ:ℝ) * wt (P.cls c).Q ≤ τ * (4 * n) := by
      show (τ:ℝ) * _ ≤ _
      gcongr
    have h4 : (τ:ℝ) * n ≤ Lam n * (τ * n) := le_mul_of_one_le_left (by positivity) hΛ
    nlinarith
  have hsumc : ∑ c, (7 * P.sw c + P.τ * wt (P.cls c).Q) ≤ 6 * 10 ^ 10 * Lam n ^ 2 * τ * n := by
    calc _ ≤ ∑ _c : Fin P.I, 3 * 10 ^ 10 * Lam n * τ * n := Finset.sum_le_sum fun c _ => hc c
      _ = I * (3 * 10 ^ 10 * Lam n * τ * n) := by simp [P]
      _ ≤ (2 * Lam n) * (3 * 10 ^ 10 * Lam n * τ * n) := by gcongr
      _ = _ := by ring
  have hTT : (P.TT : ℝ) = 2 ^ hh * τ := hTR
  have h5 : (P.TT : ℝ) / (2 * g) = n * τ / 2 := by
    rw [hTT, hgdef]; field_simp
  have h6 : (P.TT : ℝ) ≤ 2 * n * τ := by rw [hTT]; gcongr
  have h7 : (n:ℝ) * τ ≤ Lam n ^ 2 * (n * τ) := le_mul_of_one_le_left (by positivity) (by nlinarith)
  calc _ ≤ 7 * 10 ^ 10 * Lam n ^ 2 * n * τ := by rw [h5]; nlinarith
    _ ≤ 7 * 10 ^ 10 * Lam n ^ 2 * n * (7 * Lam n / ε) := by gcongr
    _ = 49 * 10 ^ 10 * Lam n ^ 3 * n / ε := by ring
    _ ≤ _ := by gcongr; norm_num

end Switch
