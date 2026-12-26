import Switch.SchemeC

/-! # The batching scheme of one class -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Switch
namespace SchemePf

variable {n : ℕ} {lam : Fin n → Fin n → ℝ}
variable {D : ClassData lam} {τ : ℕ} {L : Levels (Lam n) D.kap τ} {N : Targets D L}

lemma block_len (t b : ℕ) : (((b + 1) * t : ℕ) : ℝ) - ((b * t : ℕ) : ℝ) = t := by push_cast; ring

lemma block_mean (hP : ProbToolsStatement) (hA : Adm lam) (D : ClassData lam) (t b : ℕ) (v : Port n) :
    ∫ ω, (deg (Ar D.mask (b * t) ((b + 1) * t) ω) v : ℝ) ∂(mu lam) = t * degR D.Q v := by
  rw [int_Ar hP hA D.mask (Nat.mul_le_mul_right _ (Nat.le_succ b)), block_len]

lemma block_var (hP : ProbToolsStatement) (hA : Adm lam) (L : Levels (Lam n) D.kap τ) (b : ℕ) (v : Port n) :
    ∫ ω, ((deg (Ar D.mask (b * L.t L.m) ((b + 1) * L.t L.m) ω) v : ℝ) - L.t L.m * degR D.Q v) ^ 2 ∂(mu lam) ≤
      1 / 1000000 * (2 ^ (L.h + L.m) * degR D.Q v) ^ 2 := by
  have h := var_Ar hP hA D.mask (Nat.mul_le_mul_right (L.t L.m) (Nat.le_succ b)) v
  rw [Nat.succ_eq_add_one, block_len] at h
  refine h.trans ?_
  change (L.t L.m : ℝ) * degR D.Q v ≤ _
  rcases q_dich hA D v with hq | hq
  · rw [hq]; simp
  · have hq0 := q_nonneg hA D v
    have h1 : (L.t L.m : ℝ) ≤ D.kap * (2 ^ (L.h + L.m) / 1000) ^ 2 := L.var
    calc (L.t L.m : ℝ) * degR D.Q v ≤ D.kap * (2 ^ (L.h + L.m) / 1000) ^ 2 * degR D.Q v :=
          mul_le_mul_of_nonneg_right h1 hq0
      _ ≤ degR D.Q v * (2 ^ (L.h + L.m) / 1000) ^ 2 * degR D.Q v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (by positivity)) hq0
      _ = _ := by ring

lemma fd_leftover (sf : SelFacts N) (b : ℕ) (v : Port n) :
    Fd (fun ω => (deg (leftover D.mask τ L.h L.m (x N) b ω) v : ℝ)) := by
  simp only [deg_leftover sf]
  exact ((fd_Ar D.mask _ _ v).map (· - 2 * (N.F (L.m - 1) v : ℝ))).map₂ (fd_Th sf v L.m L.m b) (· + ·)

lemma left_sq (hP : ProbToolsStatement) (hC : ConcentrationStatement) (hn : 1 ≤ n) (hA : Adm lam)
    (sf : SelFacts N) (b : ℕ) (v : Port n) :
    ∫ ω, (deg (leftover D.mask τ L.h L.m (x N) b ω) v : ℝ) ^ 2 ∂(mu lam) ≤
      (2 ^ (L.h + L.m) * degR D.Q v / 32) ^ 2 := by
  have hv := block_var hP hA L b v
  have ht := int_Th_sq hP hC hn hA sf b v
  obtain ⟨g0, g1⟩ := mean_gap sf hA v
  have hq := q_nonneg hA D v
  set S : ℝ := 2 ^ (L.h + L.m) * degR D.Q v with hSd
  set B : ℝ := L.t L.m * degR D.Q v - 2 * N.F (L.m - 1) v with hB
  set A : Om n → ℝ := fun ω =>
    (deg (Ar D.mask (b * L.t L.m) ((b + 1) * L.t L.m) ω) v : ℝ) - L.t L.m * degR D.Q v with hAd
  have fA : Fd (fun ω => 6 * A ω ^ 2) :=
    (fd_Ar D.mask _ _ v).map (fun y => 6 * (y - L.t L.m * degR D.Q v) ^ 2)
  have fT : Fd (fun ω => 6 * Th N v L.m L.m b ω ^ 2) := (fd_Th sf v L.m L.m b).map (fun y => 6 * y ^ 2)
  have hpt : ∀ ω, (deg (leftover D.mask τ L.h L.m (x N) b ω) v : ℝ) ^ 2 ≤
      1.5 * B ^ 2 + (6 * A ω ^ 2 + 6 * Th N v L.m L.m b ω ^ 2) := by
    intro ω
    have e : (deg (leftover D.mask τ L.h L.m (x N) b ω) v : ℝ) = A ω + B + Th N v L.m L.m b ω := by
      rw [deg_leftover sf, hAd, hB]; ring
    rw [e]
    nlinarith [sq_nonneg (B - 2 * (A ω + Th N v L.m L.m b ω)), sq_nonneg (A ω - Th N v L.m L.m b ω)]
  refine (integral_mono (((fd_leftover sf b v).map (· ^ 2)).int hP)
    (((Fd.const (1.5 * B ^ 2)).map₂ (fA.map₂ fT (· + ·)) (· + ·)).int hP) hpt).trans ?_
  rw [integral_add ((Fd.const _).int hP) ((fA.map₂ fT (· + ·)).int hP),
    integral_add (fA.int hP) (fT.int hP), integral_const_mul 6 (fun ω => A ω ^ 2),
    integral_const_mul 6 (fun ω => Th N v L.m L.m b ω ^ 2)]
  simp only [integral_const, probReal_univ, one_smul]
  have h2 : B ^ 2 ≤ (0.022 * S) ^ 2 := pow_le_pow_left₀ g0 g1 2
  have h3 : 0 ≤ S ^ 2 := sq_nonneg _
  have hv' : ∫ ω, A ω ^ 2 ∂(mu lam) ≤ 1 / 1000000 * S ^ 2 := hv
  rw [mul_pow] at h2
  rw [div_pow]
  linarith

lemma left_mean (hP : ProbToolsStatement) (hC : ConcentrationStatement) (hn : 1 ≤ n) (hA : Adm lam)
    (sf : SelFacts N) (b : ℕ) (v : Port n) :
    ∫ ω, (deg (leftover D.mask τ L.h L.m (x N) b ω) v : ℝ) ∂(mu lam) ≤
      2 ^ (L.h + L.m) * degR D.Q v / 32 := by
  have h := left_sq hP hC hn hA sf b v
  have hq := q_nonneg hA D v
  set R : Om n → ℝ := fun ω => (deg (leftover D.mask τ L.h L.m (x N) b ω) v : ℝ) with hR
  have fR : Fd R := fd_leftover sf b v
  set c := ∫ ω, R ω ∂(mu lam) with hc
  have h1 : 0 ≤ ∫ ω, (R ω - c) ^ 2 ∂(mu lam) := integral_nonneg fun ω => sq_nonneg _
  have h2 : ∫ ω, (R ω - c) ^ 2 ∂(mu lam) = ∫ ω, R ω ^ 2 ∂(mu lam) - c ^ 2 := by
    have e : ∀ ω, (R ω - c) ^ 2 = R ω ^ 2 - (2 * c * R ω - c ^ 2) := fun ω => by ring
    simp only [e]
    rw [integral_sub ((fR.map (· ^ 2)).int hP) ((fR.map (fun y => 2 * c * y - c ^ 2)).int hP),
      integral_sub ((fR.map (fun y => 2 * c * y)).int hP) ((Fd.const _).int hP), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    rw [← hc]; ring
  exact le_of_sq_le_sq (by linarith) (by positivity)

lemma fd_X (sf : SelFacts N) {j : ℕ} (hj : j < L.m) (b : ℕ) (v : Port n) :
    Fd (fun ω => (deg (X N j b ω) v : ℝ)) := by
  simp only [fun ω => deg_X sf j b ω v hj]
  exact (fd_Th sf v (j + 1) j b).map ((N.F j v : ℝ) - ·)

lemma unsel_block (hP : ProbToolsStatement) (hC : ConcentrationStatement) (hn : 1 ≤ n) (hA : Adm lam)
    (sf : SelFacts N) {j : ℕ} (hj : j < L.m) (b : ℕ) (v : Port n) :
    ∫ ω, ((deg (Ar D.mask (b * L.t j) ((b + 1) * L.t j) ω) v : ℝ) - deg (X N j b ω) v) ∂(mu lam) ≤
      (16.1 * L.Dl j + 1 / 100 * (1 / 2) ^ (L.m - j) * 2 ^ (L.h + L.m)) * degR D.Q v := by
  have h1 := int_Th hP hC hn hA sf hj b v
  have h2 := t_sub_F sf hA hj v
  rw [integral_sub ((fd_Ar D.mask _ _ v).int hP) ((fd_X sf hj b v).int hP), block_mean hP hA]
  simp only [fun ω => deg_X sf j b ω v hj]
  rw [integral_sub ((Fd.const _).int hP) ((fd_Th sf v (j + 1) j b).int hP)]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

lemma unsel_port (hP : ProbToolsStatement) (hC : ConcentrationStatement) (hn : 1 ≤ n) (hA : Adm lam)
    (sf : SelFacts N) (hτ : 0 < τ) (s : ℕ) (v : Port n) :
    Fd (fun ω => (deg (Ar D.mask 0 s ω) v : ℝ) - deg (collected D.mask τ L.h L.m (x N) s ω) v) ∧
    ∫ ω, ((deg (Ar D.mask 0 s ω) v : ℝ) - deg (collected D.mask τ L.h L.m (x N) s ω) v) ∂(mu lam) ≤
      3 * 2 ^ (L.h + L.m) * degR D.Q v := by
  have hq := q_nonneg hA D v
  simp only [deg_uncollected sf]
  have fj : ∀ j ∈ Finset.range L.m, Fd (fun ω => if s / L.t j % 2 = 1 then
        ((deg (Ar D.mask ((s / L.t j - 1) * L.t j) ((s / L.t j - 1 + 1) * L.t j) ω) v : ℝ) -
          deg (X N j (s / L.t j - 1) ω) v) else 0) := by
    intro j hj
    split_ifs
    · exact (fd_Ar D.mask _ _ v).map₂ (fd_X sf (Finset.mem_range.mp hj) _ v) (· - ·)
    · exact Fd.const 0
  have fl := fd_Ar D.mask (s / L.t 0 * L.t 0) s v
  refine ⟨(Fd.sum _ fj).map₂ fl (· + ·), ?_⟩
  rw [integral_add ((Fd.sum _ fj).int hP) (fl.int hP), integral_finsetSum _ fun j hj => (fj j hj).int hP,
    int_Ar hP hA D.mask (Nat.div_mul_le_self _ _)]
  have h1 : ∀ j ∈ Finset.range L.m, ∫ ω, (if s / L.t j % 2 = 1 then
        ((deg (Ar D.mask ((s / L.t j - 1) * L.t j) ((s / L.t j - 1 + 1) * L.t j) ω) v : ℝ) -
          deg (X N j (s / L.t j - 1) ω) v) else 0) ∂(mu lam) ≤
      (16.1 * L.Dl j + 1 / 100 * (1 / 2) ^ (L.m - j) * 2 ^ (L.h + L.m)) * degR D.Q v := by
    intro j hj
    split_ifs
    · exact unsel_block hP hC hn hA sf (Finset.mem_range.mp hj) _ v
    · rw [integral_zero]; positivity
  have h2 : ((s : ℝ) - ((s / L.t 0 * L.t 0 : ℕ) : ℝ)) ≤ 2 ^ (L.h + L.m) := by
    have h3 : 0 < L.t 0 := by unfold Levels.t; positivity
    have h4 : s ≤ s / L.t 0 * L.t 0 + L.t 0 := by
      have := Nat.div_add_mod' s (L.t 0)
      have := Nat.mod_lt s h3
      omega
    have h5 : (s : ℝ) ≤ ((s / L.t 0 * L.t 0 : ℕ) : ℝ) + L.t 0 := by exact_mod_cast h4
    linarith [t0_le L]
  have h3 := Finset.sum_le_sum h1
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum] at h3
  have h6 : 16.1 * ∑ j ∈ Finset.range L.m, (L.Dl j : ℝ) +
      1 / 100 * ∑ j ∈ Finset.range L.m, (1 / 2 : ℝ) ^ (L.m - j) * 2 ^ (L.h + L.m) ≤ 
      2 * 2 ^ (L.h + L.m) := by
    have h7 := L.Dl_sum
    have h8 := geo2 L.m
    have h9 : (0:ℝ) < 2 ^ (L.h + L.m) := by positivity
    rw [← Finset.sum_mul]
    nlinarith
  have h7 := mul_le_mul_of_nonneg_right h2 hq
  have h8 := mul_le_mul_of_nonneg_right h6 hq
  rw [← Finset.sum_mul] at h8
  change _ + _ * degR D.Q v ≤ _
  linarith

lemma unsel (hP : ProbToolsStatement) (hC : ConcentrationStatement) (hn : 1 ≤ n) (hA : Adm lam)
    (sf : SelFacts N) (hτ : 0 < τ) (s : ℕ) :
    ∫ ω, ((total (Ar D.mask 0 s ω) : ℝ) - total (collected D.mask τ L.h L.m (x N) s ω)) ∂(mu lam) ≤
      3 * 2 ^ (L.h + L.m) * wt D.Q := by
  simp only [total_eq]
  push_cast
  simp only [← Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun i _ => (unsel_port hP hC hn hA sf hτ s (.inl i)).1.int hP, wt_eq,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (unsel_port hP hC hn hA sf hτ s (.inl i)).2

lemma x_causal (sf : SelFacts N) (j b : ℕ) (ω ω' : Om n)
    (h : AgreeOn (b * L.t j) ((b + 1) * L.t j) ω ω') : x N j b ω = x N j b ω' := by
  have e : (b + 1) * L.t j = b * L.t j + L.t j := by ring
  rw [e] at h
  have h1 := sf.causal j (b * L.t j) ω ω' h
  have h2 : N.low j (b * L.t j) ω = N.low j (b * L.t j) ω' := by
    cases j with
    | zero => rfl
    | succ j =>
      have e2 := t_succ L j
      change (N.sel j (b * L.t (j + 1)) ω).1 + (N.sel j (b * L.t (j + 1) + L.t j) ω).1 =
        (N.sel j (b * L.t (j + 1)) ω').1 + (N.sel j (b * L.t (j + 1) + L.t j) ω').1
      rw [sf.causal j _ ω ω' (AgreeOn.mono h le_rfl (by omega)),
        sf.causal j (b * L.t (j + 1) + L.t j) ω ω' (AgreeOn.mono h (by omega) (by omega))]
  unfold x Targets.xs
  rw [h1, h2]

end SchemePf

open SchemePf in
theorem scheme (hL : LevelsStatement) (hT : TargetsStatement) (hS : SelFactsStatement)
    (hC : ConcentrationStatement) (hP : ProbToolsStatement) : SchemeStatement := by
  intro n hn lam hA D τ hτ
  obtain ⟨L⟩ := hL (Lam n) D.kap τ (Lam_ge hn) D.kap_pos D.kap_le hτ
  obtain ⟨N⟩ := hT n hn lam hA D τ L
  have sf : SelFacts N := hS n hn lam hA D (Lam n) τ (by omega) L N
  exact ⟨{
    h := L.h
    m := L.m
    x := x N
    f := N.f
    x_causal := fun j _ b ω ω' h => SchemePf.x_causal sf j b ω ω' h
    x_deg := fun j _ b ω v => deg_x_le sf j b ω v
    f_cap := fun v => SchemePf.f_cap sf hA v
    fit := fun s ω i u => collected_le sf s ω i u
    left_mean := fun b v => SchemePf.left_mean hP hC hn hA sf b v
    left_sq := fun b v => SchemePf.left_sq hP hC hn hA sf b v
    unsel := fun s => SchemePf.unsel hP hC hn hA sf (by omega) s
    transit := SchemePf.transit sf hA
    size := L.size }⟩

end Switch
