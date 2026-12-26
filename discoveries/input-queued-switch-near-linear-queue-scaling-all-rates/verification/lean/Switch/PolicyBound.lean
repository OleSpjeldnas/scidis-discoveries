import Switch.Policy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Long-run mean backlog of the causal policy -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Switch
namespace PolB

variable {n : ℕ} {lam : Fin n → Fin n → ℝ}

lemma total_cast (q : QMat n) : (total q : ℝ) = ∑ i, ∑ j, (q i j : ℝ) := by
  unfold total; push_cast; rfl

lemma total_mono {q q' : QMat n} (h : ∀ i j, q i j ≤ q' i j) : total q ≤ total q' :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

lemma total_add (q q' : QMat n) : total (q + q') = total q + total q' := by
  simp [total, Finset.sum_add_distrib]

lemma total_deg (q : QMat n) : total q = ∑ i, deg q (.inl i) := rfl

lemma sum_degR (Q : Fin n → Fin n → ℝ) : ∑ v, degR Q v = 2 * wt Q := by
  rw [Fintype.sum_sum_type, two_mul]
  congr 1
  exact Finset.sum_comm

lemma masked_nonneg (hA : Adm lam) (mask : Fin n → Fin n → Bool) (i j : Fin n) :
    0 ≤ masked lam mask i j := by
  unfold masked; split
  · exact hA.nonneg i j
  · exact le_rfl

lemma masked_le (hA : Adm lam) (mask : Fin n → Fin n → Bool) (i j : Fin n) :
    masked lam mask i j ≤ lam i j := by
  unfold masked; split
  · exact le_rfl
  · exact hA.nonneg i j

lemma degR_nonneg {Q : Fin n → Fin n → ℝ} (h : ∀ i j, 0 ≤ Q i j) (v : Port n) : 0 ≤ degR Q v := by
  cases v <;> exact Finset.sum_nonneg fun _ _ => h _ _

lemma degR_mono {Q Q' : Fin n → Fin n → ℝ} (h : ∀ i j, Q i j ≤ Q' i j) (v : Port n) :
    degR Q v ≤ degR Q' v := by
  cases v <;> exact Finset.sum_le_sum fun _ _ => h _ _

lemma wt_nonneg {Q : Fin n → Fin n → ℝ} (h : ∀ i j, 0 ≤ Q i j) : 0 ≤ wt Q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _ _

lemma int3 {μ : Measure (Om n)} {f g h : Om n → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) :
    ∫ ω, (f ω + g ω + h ω) ∂μ = ∫ ω, f ω ∂μ + ∫ ω, g ω ∂μ + ∫ ω, h ω ∂μ := by
  have h1 := integral_add (hf.add hg) hh
  have h2 := integral_add hf hg
  simp only [Pi.add_apply] at h1 h2
  rw [h1, h2]

lemma int4 {μ : Measure (Om n)} {f g h k : Om n → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hk : Integrable k μ) :
    ∫ ω, (f ω + g ω + h ω + k ω) ∂μ =
      ∫ ω, f ω ∂μ + ∫ ω, g ω ∂μ + ∫ ω, h ω ∂μ + ∫ ω, k ω ∂μ := by
  have h1 := integral_add ((hf.add hg).add hh) hk
  have h2 := int3 hf hg hh
  simp only [Pi.add_apply] at h1 h2
  rw [h1, h2]

/-- Time sums of block functions. -/
lemma sum_div (φ : ℕ → ℝ) (h0 : ∀ k, 0 ≤ φ k) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ K, ∑ k ∈ Finset.range K, φ k ≤ K * b) (L : ℕ) (hL : 0 < L) (N : ℕ) :
    ∑ s ∈ Finset.range N, φ (s / L) ≤ (N + L) * b := by
  have e : ∀ K, ∑ s ∈ Finset.range (K * L), φ (s / L) = L * ∑ k ∈ Finset.range K, φ k := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      rw [Finset.sum_congr rfl (g := fun _ => φ K)]
      · simp
      · intro x hx
        rw [Finset.mem_range] at hx
        congr 1
        rw [mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt hx, add_zero]
  have h1 : N ≤ (N / L + 1) * L := by
    have := Nat.div_add_mod' N L
    have := Nat.mod_lt N hL
    rw [Nat.succ_mul]; omega
  calc ∑ s ∈ Finset.range N, φ (s / L) ≤ ∑ s ∈ Finset.range ((N / L + 1) * L), φ (s / L) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h1) fun _ _ _ => h0 _
    _ = L * ∑ k ∈ Finset.range (N / L + 1), φ k := e _
    _ ≤ L * (((N / L + 1 : ℕ) : ℝ) * b) := by gcongr; exact h _
    _ = ((N / L * L : ℕ) + L) * b := by push_cast; ring
    _ ≤ (N + L) * b := by
        gcongr; exact Nat.div_mul_le_self N L

section
variable (hP : ProbToolsStatement)
include hP

lemma intg (N : ℕ) (f : Om n → ℝ) (h : ∀ ω ω', AgreeOn 0 N ω ω' → f ω = f ω') :
    Integrable f (mu lam) := (hP n lam).2.1 0 N f h

omit hP in
lemma arrivals_congr {s t N : ℕ} (htN : t ≤ N) {ω ω' : Om n} (h : AgreeOn 0 N ω ω') :
    arrivals ω s t = arrivals ω' s t := by
  funext i j; unfold arrivals
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_Ico] at hr
  rw [h r (Nat.zero_le _) (by omega)]

lemma mean_arr (hA : Adm lam) (s t : ℕ) (hst : s ≤ t) (i j : Fin n) :
    ∫ ω, (arrivals ω s t i j : ℝ) ∂(mu lam) = ((t : ℝ) - s) * lam i j := by
  unfold arrivals
  simp only [Nat.cast_sum]
  rw [integral_finsetSum]
  · rw [Finset.sum_congr rfl fun r _ => (hP n lam).2.2.2.1 hA r i j]
    simp [Nat.cast_sub hst]
  · intro r _
    exact intg hP (r + 1) _ fun ω ω' h => by rw [h r (Nat.zero_le _) (by omega)]

lemma mean_mask (hA : Adm lam) (mask : Fin n → Fin n → Bool) (s t : ℕ) (hst : s ≤ t) :
    ∫ ω, (total (maskN mask (arrivals ω s t)) : ℝ) ∂(mu lam) =
      ((t : ℝ) - s) * wt (masked lam mask) := by
  have hi : ∀ i j, Integrable (fun ω : Om n => ((maskN mask (arrivals ω s t) i j : ℕ) : ℝ)) (mu lam) :=
    fun i j => intg hP t _ fun ω ω' h => by rw [arrivals_congr le_rfl h]
  simp only [total_cast]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  unfold wt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold maskN masked
  cases mask i j
  · simp
  · simpa using mean_arr hP hA s t hst i j
end

end PolB

namespace Pol
open PolB
variable {n : ℕ} {lam : Fin n → Fin n → ℝ} (P : Pol lam)

/-- Period size times class weight. -/
noncomputable def sw (c : Fin P.I) : ℝ := 2 ^ ((P.Sc c).h + (P.Sc c).m) * wt (P.cls c).Q

lemma q_causal (ψ : CausalPolicy n) (s : ℕ) (ω ω' : Om n) (h : AgreeOn 0 s ω ω') :
    qproc ψ s ω = qproc ψ s ω' := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h' : AgreeOn 0 s ω ω' := fun r h1 h2 => h r h1 (by omega)
    show next _ _ _ = next _ _ _
    rw [ih h', ψ.causal s ω ω' h']
    congr 1; funext i j; exact h s (Nat.zero_le _) (by omega) i j

lemma collected_causal (c : Fin P.I) (s : ℕ) (ω ω' : Om n) (h : AgreeOn 0 s ω ω') :
    collected (P.cls c).mask P.τ (P.Sc c).h (P.Sc c).m (P.Sc c).x s ω =
      collected (P.cls c).mask P.τ (P.Sc c).h (P.Sc c).m (P.Sc c).x s ω' := by
  have hτ := P.τ_pos
  funext i u
  unfold collected
  congr 1
  · refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at hj hb
    rw [(P.Sc c).x_causal j hj b ω ω']
    intro r _ hr2
    exact h r (Nat.zero_le _) (lt_of_lt_of_le hr2
      ((Nat.mul_le_mul_right _ hb).trans (Nat.div_mul_le_self _ _)))
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have := P.R_causal c k ω ω' (by
      intro r _ hr2
      exact h r (Nat.zero_le _) (lt_of_lt_of_le hr2
        ((Nat.mul_le_mul_right _ hk).trans (Nat.div_mul_le_self _ _))))
    exact congrFun (congrFun this i) u

lemma total_serve_iter (q : QMat n) (k : ℕ) : total ((serve P.mm)^[k] q) ≤ total q := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (total_mono fun i j => Nat.sub_le _ _).trans ih

lemma tr_total (c : Fin P.I) (ω : Om n) (b : ℕ) :
    (total (P.tr c ω b) : ℝ) ≤ 2 * P.sw c := by
  have h1 : total (P.tr c ω b) ≤ ∑ j ∈ Finset.range (P.Sc c).m, ∑ i, (P.Sc c).f j (.inl i) := by
    rw [Finset.sum_comm]
    unfold total
    refine Finset.sum_le_sum fun i _ => ?_
    unfold tr
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j hj => ?_
    split
    · simp
    · exact (P.Sc c).x_deg j (Finset.mem_range.mp hj) _ ω (.inl i)
  have h2 := (P.Sc c).transit
  have h3 : ((total (P.tr c ω b) : ℕ) : ℝ) ≤ ((∑ j ∈ Finset.range (P.Sc c).m, ∑ i, (P.Sc c).f j (.inl i) : ℕ) : ℝ) := by
    exact_mod_cast h1
  push_cast at h3
  unfold sw; linarith

section
variable (hP : ProbToolsStatement) (hA : Adm lam)
include hP hA

lemma sw_nonneg (c : Fin P.I) : 0 ≤ P.sw c := by
  unfold sw; exact mul_nonneg (by positivity) (wt_nonneg (masked_nonneg hA _))

lemma R_total (c : Fin P.I) (k : ℕ) : ∫ ω, (total (P.R c k ω) : ℝ) ∂(mu lam) ≤ P.sw c := by
  have hi : ∀ i, Integrable (fun ω => (deg (P.R c k ω) (.inl i) : ℝ)) (mu lam) := fun i =>
    intg hP ((k + 1) * (P.per c * P.τ)) _ fun ω ω' h => by
      rw [P.R_causal c k ω ω' fun r h1 h2 => h r (Nat.zero_le _) h2]
  have e : ∀ ω, (total (P.R c k ω) : ℝ) = ∑ i, (deg (P.R c k ω) (.inl i) : ℝ) := by
    intro ω; rw [total_deg]; push_cast; rfl
  simp only [e]
  rw [integral_finsetSum _ fun i _ => hi i]
  calc ∑ i, ∫ ω, (deg (P.R c k ω) (.inl i) : ℝ) ∂(mu lam)
      ≤ ∑ i, 2 ^ ((P.Sc c).h + (P.Sc c).m) * degR (P.cls c).Q (.inl i) / 32 :=
        Finset.sum_le_sum fun i _ => (P.Sc c).left_mean k (.inl i)
    _ = P.sw c / 32 := by
        rw [← Finset.sum_div, ← Finset.mul_sum]; rfl
    _ ≤ P.sw c := by have := P.sw_nonneg hP hA c; linarith

/-- Bound for the terminal queue in period `p`. -/
noncomputable def phi (c : Fin P.I) (p : ℕ) : ℝ :=
  if p = 0 then 0 else
    (∫ ω, (total (tqEnd P.mm (P.per c) (fun k => P.R c k ω) (p - 1)) : ℝ) ∂(mu lam)) + P.sw c

omit hP hA in
lemma tqEnd_causal (c : Fin P.I) (p : ℕ) (ω ω' : Om n) (h : AgreeOn 0 (p * (P.per c * P.τ)) ω ω') :
    tqEnd P.mm (P.per c) (fun k => P.R c k ω) p = tqEnd P.mm (P.per c) (fun k => P.R c k ω') p :=
  tqEnd_congr _ _ _ _ _ fun i hi => P.R_causal c i ω ω' fun r _ h2 =>
    h r (Nat.zero_le _) (lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ hi))

lemma TQ_total (c : Fin P.I) (b : ℕ) :
    ∫ ω, (total (P.TQ c ω b) : ℝ) ∂(mu lam) ≤ P.phi c (b / P.per c) := by
  unfold phi TQ
  split
  · simp [total]
  · set p := b / P.per c - 1
    have h1 : ∀ ω, (total ((serve P.mm)^[b % P.per c]
        (tqEnd P.mm (P.per c) (fun k => P.R c k ω) p + P.R c p ω)) : ℝ) ≤
        (total (tqEnd P.mm (P.per c) (fun k => P.R c k ω) p) : ℝ) + total (P.R c p ω) := by
      intro ω
      have := P.total_serve_iter (tqEnd P.mm (P.per c) (fun k => P.R c k ω) p + P.R c p ω) (b % P.per c)
      rw [total_add] at this
      exact_mod_cast this
    have hR : ∀ ω ω', AgreeOn 0 ((p + 1) * (P.per c * P.τ)) ω ω' → P.R c p ω = P.R c p ω' :=
      fun ω ω' h => P.R_causal c p ω ω' fun r _ h2 => h r (Nat.zero_le _) h2
    have hq : ∀ ω ω', AgreeOn 0 ((p + 1) * (P.per c * P.τ)) ω ω' →
        tqEnd P.mm (P.per c) (fun k => P.R c k ω) p = tqEnd P.mm (P.per c) (fun k => P.R c k ω') p :=
      fun ω ω' h => P.tqEnd_causal c p ω ω' fun r h1 h2 =>
        h r h1 (lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.le_succ p)))
    have i1 : Integrable (fun ω => (total (tqEnd P.mm (P.per c) (fun k => P.R c k ω) p) : ℝ)) (mu lam) :=
      intg hP _ _ fun ω ω' h => by rw [hq ω ω' h]
    have i2 : Integrable (fun ω => (total (P.R c p ω) : ℝ)) (mu lam) :=
      intg hP _ _ fun ω ω' h => by rw [hR ω ω' h]
    refine (integral_mono (intg hP ((p + 1) * (P.per c * P.τ)) _ fun ω ω' h => by
      rw [hq ω ω' h, hR ω ω' h]) (i1.add i2) h1).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add i1 i2]
    exact add_le_add le_rfl (P.R_total hP hA c p)

omit hP in
lemma phi_nonneg (c : Fin P.I) (p : ℕ) : 0 ≤ P.phi c p := by
  unfold phi; split
  · exact le_rfl
  · exact add_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _)
      (mul_nonneg (by positivity) (wt_nonneg (masked_nonneg hA _)))

/-- Terminal queues over time. -/
lemma phi_sum (c : Fin P.I)
    (hT : ∀ K, ∑ k ∈ Finset.range K, ∫ ω, (total (tqEnd P.mm (P.per c) (fun k => P.R c k ω) k) : ℝ) ∂(mu lam)
      ≤ K * (P.per c * wt (P.cls c).Q)) (K : ℕ) :
    ∑ p ∈ Finset.range K, P.phi c p ≤ K * (2 * P.sw c) := by
  have h0 := P.sw_nonneg hP hA c
  rcases K with _ | K
  · simp
  · rw [Finset.sum_range_succ']
    have e : ∀ p, P.phi c (p + 1) =
        (∫ ω, (total (tqEnd P.mm (P.per c) (fun k => P.R c k ω) p) : ℝ) ∂(mu lam)) + P.sw c := by
      intro p; simp [phi]
    simp only [e, Finset.sum_add_distrib]
    have h1 := hT K
    have h2 : (P.per c : ℝ) * wt (P.cls c).Q = P.sw c := by unfold per sw; push_cast; rfl
    rw [h2] at h1
    have h3 : P.phi c 0 = 0 := by simp [phi]
    rw [h3]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    nlinarith

/-- Mean backlog of a class in slot `s`. -/
lemma class_slot (c : Fin P.I) (s : ℕ) :
    ∫ ω, (∑ i, ∑ j, if P.own i j = some c then (qproc P.psi s ω i j : ℝ) else 0) ∂(mu lam) ≤
      5 * P.sw c + P.τ * wt (P.cls c).Q + P.phi c (s / (P.τ * P.per c)) := by
  set b := s / P.τ with hb
  have hbs : b * P.τ ≤ s := Nat.div_mul_le_self _ _
  have hbs' : s ≤ (b + 1) * P.τ := by
    have h1 := Nat.div_add_mod' s P.τ
    have h2 := Nat.mod_lt s P.τ_pos
    rw [← hb] at h1
    rw [Nat.succ_mul]; omega
  have hle : b * P.τ ≤ (b + 1) * P.τ := hbs.trans hbs'
  have hpt : ∀ ω, (∑ i, ∑ j, if P.own i j = some c then (qproc P.psi s ω i j : ℝ) else 0) ≤
      (((total (maskN (P.cls c).mask (arrivals ω 0 (b * P.τ))) : ℝ) -
        total (collected (P.cls c).mask P.τ (P.Sc c).h (P.Sc c).m (P.Sc c).x (b * P.τ) ω)) +
        2 * P.sw c) + (total (P.TQ c ω b) : ℝ) +
        total (maskN (P.cls c).mask (arrivals ω (b * P.τ) ((b + 1) * P.τ))) := by
    intro ω
    have h1 : ∀ i j, (if P.own i j = some c then (qproc P.psi s ω i j : ℝ) else 0) +
        (collected (P.cls c).mask P.τ (P.Sc c).h (P.Sc c).m (P.Sc c).x (b * P.τ) ω i j : ℝ) ≤
        (maskN (P.cls c).mask (arrivals ω 0 (b * P.τ)) i j : ℝ) + (P.tr c ω b i j : ℝ) +
        (P.TQ c ω b i j : ℝ) + (maskN (P.cls c).mask (arrivals ω (b * P.τ) ((b + 1) * P.τ)) i j : ℝ) := by
      intro i j
      have := P.pair_class_any (i := i) (j := j) (c := c) ω s
      exact_mod_cast this
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 i j
    simp only [Finset.sum_add_distrib, ← total_cast] at h2
    have h3 := P.tr_total c ω b
    linarith
  have i0 : Integrable (fun ω => (∑ i, ∑ j, if P.own i j = some c then (qproc P.psi s ω i j : ℝ) else 0)) (mu lam) :=
    intg hP s _ fun ω ω' h => by rw [q_causal P.psi s ω ω' h]
  have i1 : Integrable (fun ω => ((total (maskN (P.cls c).mask (arrivals ω 0 (b * P.τ))) : ℝ) -
        total (collected (P.cls c).mask P.τ (P.Sc c).h (P.Sc c).m (P.Sc c).x (b * P.τ) ω))) (mu lam) :=
    intg hP (b * P.τ) _ fun ω ω' h => by rw [arrivals_congr le_rfl h, P.collected_causal c _ ω ω' h]
  have i2 : Integrable (fun ω => (total (P.TQ c ω b) : ℝ)) (mu lam) :=
    intg hP (b * P.τ) _ fun ω ω' h => by rw [P.TQ_causal c b ω ω' h]
  have i3 : Integrable (fun ω => (total (maskN (P.cls c).mask (arrivals ω (b * P.τ) ((b + 1) * P.τ))) : ℝ)) (mu lam) :=
    intg hP ((b + 1) * P.τ) _ fun ω ω' h => by rw [arrivals_congr le_rfl h]
  have ic : Integrable (fun _ : Om n => 2 * P.sw c) (mu lam) := integrable_const _
  refine (integral_mono i0 (((i1.add ic).add i2).add i3) hpt).trans ?_
  simp only [Pi.add_apply]
  rw [int4 i1 ic i2 i3, mean_mask hP hA _ _ _ hle]
  have h4 := (P.Sc c).unsel (b * P.τ)
  have h5 := P.TQ_total hP hA c b
  rw [hb, Nat.div_div_eq_div_mul, ← hb] at h5
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h6 : (((b + 1) * P.τ : ℕ) : ℝ) - ((b * P.τ : ℕ) : ℝ) = P.τ := by push_cast; ring
  rw [h6]
  have h7 : 3 * 2 ^ ((P.Sc c).h + (P.Sc c).m) * wt (P.cls c).Q = 3 * P.sw c := by unfold sw; ring
  rw [h7] at h4
  have h8 : masked lam (P.cls c).mask = (P.cls c).Q := rfl
  rw [h8]
  linarith

/-- Mean backlog of a residual pair in slot `s`. -/
lemma res_slot {i j : Fin n} (ho : P.own i j = none) (s : ℕ) :
    ∫ ω, (qproc P.psi s ω i j : ℝ) ∂(mu lam) ≤
      (if s / P.TT = 0 then 0 else ∫ ω, (yr P.TT (P.cr i j) i j ω (s / P.TT - 1) : ℝ) ∂(mu lam)) +
        2 * (P.TT * lam i j) := by
  set k := s / P.TT with hk
  have hks : s ≤ (k + 1) * P.TT := by
    have h1 := Nat.div_add_mod' s P.TT
    have h2 := Nat.mod_lt s P.TT_pos
    rw [← hk] at h1
    rw [Nat.succ_mul]; omega
  have hl : 0 ≤ (P.TT : ℝ) * lam i j := mul_nonneg (Nat.cast_nonneg _) (hA.nonneg i j)
  have hy : ∀ m ω ω', AgreeOn 0 (m * P.TT) ω ω' →
      yr P.TT (P.cr i j) i j ω m = yr P.TT (P.cr i j) i j ω' m := by
    intro m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro ω ω' h
      show (_ + _) - _ = (_ + _) - _
      rw [ih ω ω' fun r h1 h2 => h r h1 (lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.le_succ m))),
        arrivals_congr le_rfl h]
  have i0 : Integrable (fun ω => (qproc P.psi s ω i j : ℝ)) (mu lam) :=
    intg hP s _ fun ω ω' h => by rw [q_causal P.psi s ω ω' h]
  have ia : ∀ a b, Integrable (fun ω : Om n => (arrivals ω a b i j : ℝ)) (mu lam) := fun a b =>
    intg hP b _ fun ω ω' h => by rw [arrivals_congr le_rfl h]
  have ma : ∀ m, ∫ ω, (arrivals ω (m * P.TT) ((m + 1) * P.TT) i j : ℝ) ∂(mu lam) = P.TT * lam i j := by
    intro m
    rw [mean_arr hP hA _ _ (Nat.mul_le_mul_right _ (Nat.le_succ m))]
    push_cast; ring
  by_cases h0 : k = 0
  · rw [if_pos h0]
    have h1 : ∀ ω, (qproc P.psi s ω i j : ℝ) ≤ (arrivals ω (0 * P.TT) ((0 + 1) * P.TT) i j : ℝ) := by
      intro ω
      have := P.pair_res_any ho ω s
      rw [← hk, h0, if_pos rfl, zero_add] at this
      exact_mod_cast this
    have := (integral_mono i0 (ia _ _) h1).trans (ma 0).le
    linarith
  · rw [if_neg h0]
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have h1 : ∀ ω, (qproc P.psi s ω i j : ℝ) ≤ ((yr P.TT (P.cr i j) i j ω q : ℝ) +
        (arrivals ω (q * P.TT) ((q + 1) * P.TT) i j : ℝ)) +
        (arrivals ω ((q + 1) * P.TT) ((q + 1 + 1) * P.TT) i j : ℝ) := by
      intro ω
      have := P.pair_res_any ho ω s
      rw [← hk, if_neg h0, hq] at this
      exact_mod_cast this
    have iy : Integrable (fun ω => (yr P.TT (P.cr i j) i j ω q : ℝ)) (mu lam) :=
      intg hP (q * P.TT) _ fun ω ω' h => by rw [hy q ω ω' h]
    refine (integral_mono i0 ((iy.add (ia _ _)).add (ia _ _)) h1).trans ?_
    simp only [Pi.add_apply]
    rw [int3 iy (ia _ _) (ia _ _), ma q, ma (q + 1), hq]
    simp only [Nat.succ_sub_one]
    linarith

lemma split_total (s : ℕ) :
    ∫ ω, (total (qproc P.psi s ω) : ℝ) ∂(mu lam) =
      (∑ c, ∫ ω, (∑ i, ∑ j, if P.own i j = some c then (qproc P.psi s ω i j : ℝ) else 0) ∂(mu lam)) +
        ∑ i, ∑ j, if P.own i j = none then ∫ ω, (qproc P.psi s ω i j : ℝ) ∂(mu lam) else 0 := by
  have hq : ∀ (f : QMat n → ℝ), Integrable (fun ω => f (qproc P.psi s ω)) (mu lam) := fun f =>
    intg hP s _ fun ω ω' h => by rw [q_causal P.psi s ω ω' h]
  have e : ∀ ω, (total (qproc P.psi s ω) : ℝ) =
      (∑ c, ∑ i, ∑ j, if P.own i j = some c then (qproc P.psi s ω i j : ℝ) else 0) +
        ∑ i, ∑ j, if P.own i j = none then (qproc P.psi s ω i j : ℝ) else 0 := by
    intro ω
    have hsw : (∑ c, ∑ i, ∑ j, if P.own i j = some c then (qproc P.psi s ω i j : ℝ) else 0) =
        ∑ i, ∑ j, ∑ c, if P.own i j = some c then (qproc P.psi s ω i j : ℝ) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [total_cast, hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases h : P.own i j with
    | none => simp
    | some c => simp
  simp only [e]
  rw [integral_add (hq fun q => ∑ c, ∑ i, ∑ j, if P.own i j = some c then (q i j : ℝ) else 0)
    (hq fun q => ∑ i, ∑ j, if P.own i j = none then (q i j : ℝ) else 0)]
  congr 1
  · exact integral_finsetSum _ fun c _ =>
      hq fun q => ∑ i, ∑ j, if P.own i j = some c then (q i j : ℝ) else 0
  · rw [integral_finsetSum _ fun i _ => hq fun q => ∑ j, if P.own i j = none then (q i j : ℝ) else 0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hq fun q => if P.own i j = none then (q i j : ℝ) else 0]
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> simp

/-- Long-run bound of the policy. -/
theorem bound (hRes : ResidualStatement)
    (hT : ∀ c, ∀ K, ∑ k ∈ Finset.range K,
      ∫ ω, (total (tqEnd P.mm (P.per c) (fun k => P.R c k ω) k) : ℝ) ∂(mu lam)
      ≤ K * (P.per c * wt (P.cls c).Q))
    (g : ℝ) (hg : 0 < g) (hcr : ∀ i j, P.own i j = none → g ≤ P.cr i j - P.TT * lam i j)
    (hw : wt (masked lam (fun i j => (P.own i j).isNone)) ≤ 1) :
    ∃ B0 : ℝ, ∀ N : ℕ, ∑ s ∈ Finset.range N, ∫ ω, (total (qproc P.psi s ω) : ℝ) ∂(mu lam) ≤
      ((∑ c, (7 * P.sw c + P.τ * wt (P.cls c).Q)) + (P.TT / (2 * g) + 2 * P.TT)) * N + B0 := by
  refine ⟨(∑ c, ((P.τ * P.per c : ℕ) : ℝ) * (2 * P.sw c)) +
    ∑ i, ∑ j, if P.own i j = none then (P.TT : ℝ) * (P.TT * lam i j / (2 * g)) else 0, fun N => ?_⟩
  simp only [P.split_total hP hA, Finset.sum_add_distrib]
  have h1 : ∑ s ∈ Finset.range N, ∑ c, ∫ ω, (∑ i, ∑ j,
      if P.own i j = some c then (qproc P.psi s ω i j : ℝ) else 0) ∂(mu lam) ≤
      ∑ c, ((7 * P.sw c + P.τ * wt (P.cls c).Q) * N + ((P.τ * P.per c : ℕ) : ℝ) * (2 * P.sw c)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    have h2 := sum_div (P.phi c) (P.phi_nonneg hA c) (2 * P.sw c)
      (by have := P.sw_nonneg hP hA c; linarith) (P.phi_sum hP hA c (hT c)) (P.τ * P.per c)
      (Nat.mul_pos P.τ_pos (P.per_pos c)) N
    calc _ ≤ ∑ s ∈ Finset.range N, (5 * P.sw c + P.τ * wt (P.cls c).Q + P.phi c (s / (P.τ * P.per c))) :=
          Finset.sum_le_sum fun s _ => P.class_slot hP hA c s
      _ = N * (5 * P.sw c + P.τ * wt (P.cls c).Q) +
          ∑ s ∈ Finset.range N, P.phi c (s / (P.τ * P.per c)) := by
          rw [Finset.sum_add_distrib]; simp; ring
      _ ≤ _ := by linarith
  have hTT : (0:ℝ) < P.TT := by exact_mod_cast P.TT_pos
  have h3 : ∑ s ∈ Finset.range N, ∑ i, ∑ j,
      (if P.own i j = none then ∫ ω, (qproc P.psi s ω i j : ℝ) ∂(mu lam) else 0) ≤
      ∑ i, ∑ j, ((if P.own i j = none then lam i j else 0) * ((P.TT / (2 * g) + 2 * P.TT) * N) +
        if P.own i j = none then (P.TT : ℝ) * (P.TT * lam i j / (2 * g)) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases ho : P.own i j = none
    · simp only [ho, if_true]
      set b := (P.TT : ℝ) * lam i j / (2 * g) with hb
      have hb0 : 0 ≤ b := div_nonneg (mul_nonneg hTT.le (hA.nonneg i j)) (by linarith)
      have hsum : ∀ K, ∑ k ∈ Finset.range K, (if k = 0 then 0 else
          ∫ ω, (yr P.TT (P.cr i j) i j ω (k - 1) : ℝ) ∂(mu lam)) ≤ K * b := by
        intro K
        rcases K with _ | K
        · simp
        · rw [Finset.sum_range_succ']
          simp only [Nat.succ_ne_zero, if_false, if_true, add_zero, Nat.add_sub_cancel]
          refine (hRes n lam hA P.TT (P.cr i j) i j g hg (hcr i j ho) K).trans ?_
          push_cast; nlinarith
      have h4 := sum_div (fun k => if k = 0 then 0 else
          ∫ ω, (yr P.TT (P.cr i j) i j ω (k - 1) : ℝ) ∂(mu lam))
        (fun k => by
          split
          · exact le_rfl
          · exact integral_nonneg fun _ => Nat.cast_nonneg _) b hb0 hsum P.TT P.TT_pos N
      calc _ ≤ ∑ s ∈ Finset.range N, ((if s / P.TT = 0 then 0 else
            ∫ ω, (yr P.TT (P.cr i j) i j ω (s / P.TT - 1) : ℝ) ∂(mu lam)) + 2 * (P.TT * lam i j)) :=
            Finset.sum_le_sum fun s _ => P.res_slot hP hA ho s
        _ ≤ (N + P.TT) * b + N * (2 * (P.TT * lam i j)) := by
            rw [Finset.sum_add_distrib]
            refine add_le_add h4 ?_
            simp
        _ = _ := by rw [hb]; field_simp; ring
    · simp [ho]
  have h5 : ∑ i, ∑ j, (if P.own i j = none then lam i j else 0) ≤ 1 := by
    refine le_trans (le_of_eq ?_) hw
    unfold wt masked
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    cases h : P.own i j <;> simp [h]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at h1 h3
  have h6 : (∑ i, ∑ j, (if P.own i j = none then lam i j else 0)) * ((P.TT / (2 * g) + 2 * P.TT) * N) ≤
      1 * ((P.TT / (2 * g) + 2 * P.TT) * N) := by
    gcongr
  linarith
end
end Pol
end Switch
