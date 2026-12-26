import Switch.Statements
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The terminal queue (Section 3.7): maximal matchings and quadratic drift -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Switch
namespace Terminal

variable {n : ℕ}

/-! ## Maximal matchings -/

lemma exists_maximal_sched (q : QMat n) : ∃ s : Sched n,
    (∀ i j, s.1 i j = true → 0 < q i j) ∧
    ∀ i j, 0 < q i j → (∃ j', s.1 i j' = true) ∨ ∃ i', s.1 i' j = true := by
  classical
  let A : Set (Fin n → Fin n → Bool) := {s | IsSched s ∧ ∀ i j, s i j = true → 0 < q i j}
  have hA : A.Nonempty := ⟨fun _ _ => false, by simp [A, IsSched]⟩
  obtain ⟨s, hs⟩ := (Set.toFinite A).exists_maximal hA
  obtain ⟨⟨hsch, hsup⟩, hmax⟩ := hs
  refine ⟨⟨s, hsch⟩, hsup, fun i j hq => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hr, hc⟩ := hcon
  let s' : Fin n → Fin n → Bool := fun a b => s a b || (decide (a = i) && decide (b = j))
  have hs' : ∀ a b, s' a b = true ↔ s a b = true ∨ (a = i ∧ b = j) := by
    intro a b; simp [s']
  have hmem : s' ∈ A := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a b b' h h'
      rw [hs'] at h h'
      rcases h with h | ⟨rfl, rfl⟩ <;> rcases h' with h' | ⟨h1, h2⟩
      · exact hsch.1 a b b' h h'
      · subst h1; exact absurd h (hr b)
      · exact absurd h' (hr b')
      · exact h2.symm
    · intro a a' b h h'
      rw [hs'] at h h'
      rcases h with h | ⟨rfl, rfl⟩ <;> rcases h' with h' | ⟨h1, h2⟩
      · exact hsch.2 a a' b h h'
      · subst h2; exact absurd h (hc a)
      · exact absurd h' (hc a')
      · exact h1.symm
    · intro a b h
      rcases (hs' a b).1 h with h | ⟨rfl, rfl⟩
      · exact hsup a b h
      · exact hq
  have hle : s ≤ s' := fun a b => by
    show s a b ≤ (s a b || _)
    exact le_sup_left
  have h1 : s' i j ≤ s i j := hmax hmem hle i j
  have h2 : s' i j = true := (hs' i j).2 (Or.inr ⟨rfl, rfl⟩)
  rw [h2] at h1
  exact hr j (top_le_iff.1 h1)

lemma exists_isMaximal (n : ℕ) : ∃ mm : QMat n → Sched n, IsMaximal mm := by
  choose mm h1 h2 using fun q : QMat n => exists_maximal_sched q
  exact ⟨mm, h1, h2⟩

/-! ## Quadratic drift -/

/-- The Lyapunov function. -/
def V (q : QMat n) : ℕ := ∑ v, deg q v ^ 2

lemma deg_add (q r : QMat n) (v : Port n) : deg (q + r) v = deg q v + deg r v := by
  cases v <;> simp [deg, Finset.sum_add_distrib]

lemma sum_deg (q : QMat n) : ∑ v, deg q v = 2 * total q := by
  rw [Fintype.sum_sum_type]
  simp only [deg, total]
  rw [Finset.sum_comm (f := fun j i => q i j)]
  ring

lemma total_le_cross (p s : QMat n)
    (h : ∀ i j, 0 < p i j → 1 ≤ deg s (.inl i) + deg s (.inr j)) :
    total p ≤ ∑ v, deg s v * deg p v := by
  have e : ∑ v, deg s v * deg p v =
      ∑ i, ∑ j, p i j * (deg s (.inl i) + deg s (.inr j)) := by
    rw [Fintype.sum_sum_type]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, mul_comm]; rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, mul_comm]; rfl
  rw [e]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rcases Nat.eq_zero_or_pos (p i j) with h0 | h0
  · simp [h0]
  · exact Nat.le_mul_of_pos_right _ (h i j h0)

lemma serve_step {mm : QMat n → Sched n} (hm : IsMaximal mm) (q : QMat n) :
    V (serve mm q) + 2 * total (serve mm q) ≤ V q := by
  let s : QMat n := fun i j => ((mm q).1 i j).toNat
  have hq : q = serve mm q + s := by
    funext i j
    show q i j = q i j - ((mm q).1 i j).toNat + ((mm q).1 i j).toNat
    cases h : (mm q).1 i j
    · simp
    · have := hm.1 q i j h
      simp only [Bool.toNat_true]; omega
  have hc : total (serve mm q) ≤ ∑ v, deg s v * deg (serve mm q) v := by
    refine total_le_cross _ _ fun i j hp => ?_
    have hqp : 0 < q i j := lt_of_lt_of_le hp (Nat.sub_le _ _)
    rcases hm.2 q i j hqp with ⟨j', h⟩ | ⟨i', h⟩
    · have h1 : s i j' ≤ deg s (.inl i) :=
        Finset.single_le_sum (f := fun j => s i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j')
      have h2 : s i j' = 1 := by simp [s, h]
      omega
    · have h1 : s i' j ≤ deg s (.inr j) :=
        Finset.single_le_sum (f := fun i => s i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i')
      have h2 : s i' j = 1 := by simp [s, h]
      omega
  have hV : V q = ∑ v, (deg (serve mm q) v + deg s v) ^ 2 := by
    conv_lhs => rw [hq]
    simp only [V, deg_add]
  rw [hV]
  calc V (serve mm q) + 2 * total (serve mm q)
      ≤ V (serve mm q) + 2 * ∑ v, deg s v * deg (serve mm q) v := by omega
    _ = ∑ v, (deg (serve mm q) v ^ 2 + 2 * (deg s v * deg (serve mm q) v)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]; rfl
    _ ≤ _ := Finset.sum_le_sum fun v _ => by nlinarith [Nat.zero_le (deg s v ^ 2)]

lemma total_serve_le (mm : QMat n → Sched n) (q : QMat n) : total (serve mm q) ≤ total q :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Nat.sub_le _ _

lemma serve_iter {mm : QMat n → Sched n} (hm : IsMaximal mm) (q : QMat n) (S : ℕ) :
    V ((serve mm)^[S] q) + 2 * S * total ((serve mm)^[S] q) ≤ V q := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Function.iterate_succ_apply']
    have h1 := serve_step hm ((serve mm)^[S] q)
    have h2 := Nat.mul_le_mul_left (2 * S) (total_serve_le mm ((serve mm)^[S] q))
    have e : 2 * (S + 1) * total (serve mm ((serve mm)^[S] q)) =
      2 * S * total (serve mm ((serve mm)^[S] q)) + 2 * total (serve mm ((serve mm)^[S] q)) := by ring
    omega

lemma V_add (q r : QMat n) :
    (V (q + r) : ℝ) = V q + 2 * ∑ v, (deg q v : ℝ) * deg r v + ∑ v, (deg r v : ℝ) ^ 2 := by
  simp only [V, deg_add]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

lemma period_step {mm : QMat n → Sched n} (hm : IsMaximal mm) (S : ℕ) (R : ℕ → QMat n) (k : ℕ) :
    (V (tqEnd mm S R (k + 1)) : ℝ) + 2 * S * total (tqEnd mm S R (k + 1)) ≤
      V (tqEnd mm S R k) + 2 * ∑ v, (deg (tqEnd mm S R k) v : ℝ) * deg (R k) v +
        ∑ v, (deg (R k) v : ℝ) ^ 2 := by
  rw [← V_add]
  exact_mod_cast serve_iter hm (tqEnd mm S R k + R k) S

lemma tqEnd_causal (mm : QMat n → Sched n) (S L : ℕ) (R : ℕ → Om n → QMat n)
    (hR : ∀ k ω ω', AgreeOn (k * L) ((k + 1) * L) ω ω' → R k ω = R k ω') (k : ℕ) (ω ω' : Om n)
    (h : AgreeOn 0 (k * L) ω ω') :
    tqEnd mm S (fun k => R k ω) k = tqEnd mm S (fun k => R k ω') k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hle : k * L ≤ (k + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ k)
    have h1 := ih fun r h0 hr => h r h0 (hr.trans_le hle)
    have h2 := hR k ω ω' fun r _ hr => h r (Nat.zero_le r) hr
    simp only [tqEnd, h1, h2]

/-! ## Expectations -/

lemma mean_step (hP : ProbToolsStatement) {mm : QMat n → Sched n} (hm : IsMaximal mm)
    (lam : Fin n → Fin n → ℝ) (S L : ℕ) (R : ℕ → Om n → QMat n) (q : Port n → ℝ) (w : ℝ)
    (h0 : ∀ v, 0 ≤ q v) (h1 : ∀ v, q v ≤ 1) (hw : ∑ v, q v = 2 * w)
    (hR : ∀ k ω ω', AgreeOn (k * L) ((k + 1) * L) ω ω' → R k ω = R k ω')
    (hm1 : ∀ k v, ∫ ω, (deg (R k ω) v : ℝ) ∂(mu lam) ≤ S * q v / 32)
    (hm2 : ∀ k v, ∫ ω, (deg (R k ω) v : ℝ) ^ 2 ∂(mu lam) ≤ (S * q v / 32) ^ 2) (k : ℕ) :
    (∫ ω, (V (tqEnd mm S (fun k => R k ω) (k + 1)) : ℝ) ∂(mu lam)) +
        2 * S * ∫ ω, (total (tqEnd mm S (fun k => R k ω) (k + 1)) : ℝ) ∂(mu lam) ≤
      (∫ ω, (V (tqEnd mm S (fun k => R k ω) k) : ℝ) ∂(mu lam)) +
        S / 8 * (∫ ω, (total (tqEnd mm S (fun k => R k ω) k) : ℝ) ∂(mu lam)) + S ^ 2 * w / 512 := by
  obtain ⟨-, hint, hind, -, -⟩ := hP n lam
  set Z : ℕ → Om n → QMat n := fun k ω => tqEnd mm S (fun k => R k ω) k with hZ
  have cZ : ∀ k ω ω', AgreeOn 0 (k * L) ω ω' → Z k ω = Z k ω' := tqEnd_causal mm S L R hR
  have iZ : ∀ (k : ℕ) (g : QMat n → ℝ), Integrable (fun ω => g (Z k ω)) (mu lam) := fun k g =>
    hint 0 (k * L) _ fun ω ω' h => by rw [cZ k ω ω' h]
  have iR : ∀ (g : QMat n → ℝ), Integrable (fun ω => g (R k ω)) (mu lam) := fun g =>
    hint (k * L) ((k + 1) * L) _ fun ω ω' h => by rw [hR k ω ω' h]
  have iZR : ∀ v, Integrable (fun ω => (deg (Z k ω) v : ℝ) * deg (R k ω) v) (mu lam) := fun v =>
    hint 0 ((k + 1) * L) _ fun ω ω' h => by
      have hle : k * L ≤ (k + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ k)
      rw [cZ k ω ω' fun r a b => h r a (b.trans_le hle), hR k ω ω' fun r _ b => h r (Nat.zero_le r) b]
  have iV := iZ k fun x => (V x : ℝ)
  have iS : Integrable (fun ω => 2 * ∑ v, (deg (Z k ω) v : ℝ) * deg (R k ω) v) (mu lam) :=
    (integrable_finsetSum _ fun v _ => iZR v).const_mul 2
  have iQ : Integrable (fun ω => ∑ v, (deg (R k ω) v : ℝ) ^ 2) (mu lam) :=
    iR fun x => ∑ v, (deg x v : ℝ) ^ 2
  have iVS : Integrable (fun ω => (V (Z k ω) : ℝ) +
      2 * ∑ v, (deg (Z k ω) v : ℝ) * deg (R k ω) v) (mu lam) := iV.add iS
  have main : ∫ ω, ((V (Z (k + 1) ω) : ℝ) + 2 * S * total (Z (k + 1) ω)) ∂(mu lam) ≤
      ∫ ω, ((V (Z k ω) : ℝ) + 2 * ∑ v, (deg (Z k ω) v : ℝ) * deg (R k ω) v +
        ∑ v, (deg (R k ω) v : ℝ) ^ 2) ∂(mu lam) :=
    integral_mono (iZ (k + 1) fun x => (V x : ℝ) + 2 * S * total x) (iVS.add iQ)
      fun ω => period_step hm S (fun k => R k ω) k
  rw [integral_add (iZ (k + 1) fun x => (V x : ℝ)) (iZ (k + 1) fun x => 2 * S * (total x : ℝ)),
    integral_const_mul, integral_add iVS iQ, integral_add iV iS, integral_const_mul,
    integral_finsetSum _ fun v _ => iZR v,
    integral_finsetSum _ fun v _ => iR fun x => (deg x v : ℝ) ^ 2] at main
  have hS : (0:ℝ) ≤ S := Nat.cast_nonneg S
  have b1 : ∑ v, ∫ ω, (deg (Z k ω) v : ℝ) * deg (R k ω) v ∂(mu lam) ≤
      S / 16 * ∫ ω, (total (Z k ω) : ℝ) ∂(mu lam) := by
    have e : S / 16 * ∫ ω, (total (Z k ω) : ℝ) ∂(mu lam) =
        ∑ v, (∫ ω, (deg (Z k ω) v : ℝ) ∂(mu lam)) * (S / 32) := by
      rw [← Finset.sum_mul, ← integral_finsetSum _ fun v _ => iZ k fun x => (deg x v : ℝ)]
      have : ∀ ω, ∑ v, (deg (Z k ω) v : ℝ) = 2 * total (Z k ω) := fun ω => by
        exact_mod_cast sum_deg (Z k ω)
      simp only [this]
      rw [integral_const_mul]; ring
    rw [e]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hind 0 (k * L) (k * L) ((k + 1) * L) (fun ω => (deg (Z k ω) v : ℝ))
      (fun ω => (deg (R k ω) v : ℝ)) le_rfl (fun ω ω' h => by simp only [cZ k ω ω' h])
      (fun ω ω' h => by simp only [hR k ω ω' h])]
    refine mul_le_mul_of_nonneg_left ((hm1 k v).trans ?_)
      (integral_nonneg fun ω => Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left (h1 v) hS
    linarith
  have b2 : ∑ v, ∫ ω, (deg (R k ω) v : ℝ) ^ 2 ∂(mu lam) ≤ S ^ 2 * w / 512 := by
    have e : (S:ℝ) ^ 2 * w / 512 = ∑ v, S ^ 2 / 1024 * q v := by
      rw [← Finset.mul_sum, hw]; ring
    rw [e]
    refine Finset.sum_le_sum fun v _ => (hm2 k v).trans ?_
    have h2 : q v ^ 2 ≤ q v := by nlinarith [h0 v, h1 v]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ S ^ 2 / 1024)
    calc (S * q v / 32) ^ 2 = S ^ 2 / 1024 * q v ^ 2 := by ring
      _ ≤ _ := this
  linarith

end Terminal

open Terminal in
theorem terminal (hP : ProbToolsStatement) : TerminalStatement := by
  intro n
  obtain ⟨mm, hm⟩ := exists_isMaximal n
  refine ⟨mm, hm, ?_⟩
  intro lam _ S L hS R q w h0 h1 hw hR hm1 hm2 K
  have step := mean_step hP hm lam S L R q w h0 h1 hw hR hm1 hm2
  set v : ℕ → ℝ := fun k => ∫ ω, (V (tqEnd mm S (fun k => R k ω) k) : ℝ) ∂(mu lam) with hv
  set T : ℕ → ℝ := fun k => ∫ ω, (total (tqEnd mm S (fun k => R k ω) k) : ℝ) ∂(mu lam) with hT
  have hv0 : ∀ k, 0 ≤ v k := fun k => integral_nonneg fun ω => Nat.cast_nonneg _
  have hT0 : ∀ k, 0 ≤ T k := fun k => integral_nonneg fun ω => Nat.cast_nonneg _
  have hSp : (0:ℝ) < S := by exact_mod_cast hS
  have hw0 : 0 ≤ w := by
    have := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => h0 v
    linarith
  have inv : ∀ K : ℕ, v K + 2 * S * T K + 15 / 8 * S * ∑ k ∈ Finset.range K, T k ≤
      K * (S ^ 2 * w / 512) := by
    intro K
    induction K with
    | zero => simp [hv, hT, tqEnd, V, total, deg]
    | succ K ih =>
      have := step K
      change v (K + 1) + 2 * S * T (K + 1) ≤ v K + S / 8 * T K + S ^ 2 * w / 512 at this
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  have hK := inv K
  have hSK : 0 ≤ (S:ℝ) * T K := mul_nonneg hSp.le (hT0 K)
  have hr : (0:ℝ) ≤ K * (S * w) * S := by positivity
  have hfin : (∑ k ∈ Finset.range K, T k) * S ≤ K * (S * w) * S := by
    have e : (K:ℝ) * (S ^ 2 * w / 512) = K * (S * w) * S / 512 := by ring
    have hs : 0 ≤ (∑ k ∈ Finset.range K, T k) * S :=
      mul_nonneg (Finset.sum_nonneg fun k _ => hT0 k) hSp.le
    rw [e] at hK
    linarith [hv0 K]
  exact le_of_mul_le_mul_right hfin hSp

end Switch
