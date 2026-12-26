import Switch.Statements
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The causal policy: common schedule of all classes and the residual (Section 4) -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Switch

/-- Lindley-type bound for one pair over a window. -/
lemma qproc_window {n : ℕ} (ψ : CausalPolicy n) (ω : Om n) (s t : ℕ) (i j : Fin n) :
    qproc ψ (s + t) ω i j ≤
      (qproc ψ s ω i j - ∑ r ∈ Finset.Ico s (s + t), ((ψ.act r ω).1 i j).toNat) +
        arrivals ω s (s + t) i j := by
  induction t with
  | zero => simp [arrivals]
  | succ t ih =>
    have h1 : qproc ψ (s + (t + 1)) ω i j =
        qproc ψ (s + t) ω i j - ((ψ.act (s + t) ω).1 i j).toNat + (ω (s + t, i, j)).toNat := rfl
    have h2 : ∑ r ∈ Finset.Ico s (s + (t + 1)), ((ψ.act r ω).1 i j).toNat =
        ∑ r ∈ Finset.Ico s (s + t), ((ψ.act r ω).1 i j).toNat + ((ψ.act (s + t) ω).1 i j).toNat := by
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have h3 : arrivals ω s (s + (t + 1)) i j =
        arrivals ω s (s + t) i j + (ω (s + t, i, j)).toNat := by
      unfold arrivals; rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    rw [h1, h2, h3]; omega

lemma arrivals_add {n : ℕ} (ω : Om n) {s t u : ℕ} (h : s ≤ t) (h' : t ≤ u) (i j : Fin n) :
    arrivals ω s u i j = arrivals ω s t i j + arrivals ω t u i j := by
  unfold arrivals; rw [Finset.sum_Ico_consecutive _ h h']

/-- All the data of the policy. -/
structure Pol {n : ℕ} (lam : Fin n → Fin n → ℝ) where
  I : ℕ
  cls : Fin I → ClassData lam
  own : Fin n → Fin n → Option (Fin I)
  own_iff : ∀ c i j, (cls c).mask i j = true ↔ own i j = some c
  d : ℕ
  τ : ℕ
  τ_eq : τ = d + I
  τ_pos : 0 < τ
  Sc : ∀ c, Scheme (cls c) τ
  mm : QMat n → Sched n
  mm_max : IsMaximal mm
  hh : ℕ
  cr : QMat n
  cr_own : ∀ i j, own i j ≠ none → cr i j = 0
  F : ((Option ((c : Fin I) × Fin (Sc c).m)) → ℕ → QMat n) → ℕ → QMat n
  F_causal : ∀ Y Y' b, (∀ a b', b' * 2 ^ (Option.elim a hh (fun p => (Sc p.1).h + p.2)) ≤ b →
      Y a b' = Y' a b') → F Y b = F Y' b
  sk : QMat n → Fin d → Sched n
  -- valid batches
  Yok : ((Option ((c : Fin I) × Fin (Sc c).m)) → ℕ → QMat n) → Prop
  Yok_of : ∀ Y, (∀ b v, deg (Y none b) v ≤ deg cr v) → (∀ p b v, deg (Y (some p) b) v ≤ (Sc p.1).f p.2 v) → Yok Y
  sk_eq : ∀ Y, Yok Y → ∀ b i j, F Y b i j = ∑ k, ((sk (F Y b) k).1 i j).toNat
  F_lo : ∀ Y, Yok Y → ∀ i j B,
    (∑ a, ∑ b' ∈ Finset.range (B / 2 ^ (Option.elim a hh (fun p => (Sc p.1).h + p.2))), Y a b' i j) ≤
      ∑ b ∈ Finset.range B, F Y b i j
  F_hi : ∀ Y, Yok Y → ∀ i j B, (∑ b ∈ Finset.range B, F Y b i j) ≤
    ∑ a, ∑ b' ∈ Finset.range ((B + 2 ^ (Option.elim a hh (fun p => (Sc p.1).h + p.2)) - 1) /
      2 ^ (Option.elim a hh (fun p => (Sc p.1).h + p.2))), Y a b' i j

namespace Pol
variable {n : ℕ} {lam : Fin n → Fin n → ℝ} (P : Pol lam)

abbrev Str := Option ((c : Fin P.I) × Fin (P.Sc c).m)
/-- Scale of a stream. -/
def kk (a : P.Str) : ℕ := Option.elim a P.hh (fun p => (P.Sc p.1).h + p.2)

/-- Batches: block `b ≥ 1` sends what was selected from block `b - 1`. -/
def Y (ω : Om n) : P.Str → ℕ → QMat n
  | none, b => if b = 0 then 0 else P.cr
  | some p, b => if b = 0 then 0 else (P.Sc p.1).x p.2 (b - 1) ω

/-- Frames per terminal period of class `c`. -/
def per (c : Fin P.I) : ℕ := 2 ^ ((P.Sc c).h + (P.Sc c).m)
/-- Terminal batches of class `c`. -/
def R (c : Fin P.I) (k : ℕ) (ω : Om n) : QMat n :=
  leftover (P.cls c).mask P.τ (P.Sc c).h (P.Sc c).m (P.Sc c).x k ω
/-- Terminal queue of class `c` at the start of frame `b`. -/
def TQ (c : Fin P.I) (ω : Om n) (b : ℕ) : QMat n :=
  if b / P.per c = 0 then 0 else
    (serve P.mm)^[b % P.per c]
      (tqEnd P.mm (P.per c) (fun k => P.R c k ω) (b / P.per c - 1) + P.R c (b / P.per c - 1) ω)

lemma per_pos (c : Fin P.I) : 0 < P.per c := by unfold per; positivity

lemma serve_zero : serve P.mm (0 : QMat n) = 0 := by
  funext i j; simp [serve]

lemma TQ_succ (c : Fin P.I) (ω : Om n) (b : ℕ) :
    P.TQ c ω (b + 1) = serve P.mm (P.TQ c ω b) +
      if (b + 1) % P.per c = 0 then P.R c (b / P.per c) ω else 0 := by
  have hp := P.per_pos c
  set p := P.per c with hpdef
  have hmd := Nat.div_add_mod b p
  have hlt := Nat.mod_lt b hp
  by_cases h : (b + 1) % p = 0
  · have hb : b % p = p - 1 := by
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
      have : b = p * (q - 1) + (p - 1) := by
        rcases q with _ | q
        · simp at hq
        · simp only [Nat.succ_sub_one]; rw [Nat.mul_succ] at hq; omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hd : (b + 1) / p = b / p + 1 := by
      have : b + 1 = p * (b / p + 1) := by rw [Nat.mul_succ]; omega
      rw [this, Nat.mul_div_cancel_left _ hp]
    rw [if_pos h]
    unfold TQ
    rw [← hpdef, hd, h, if_neg (Nat.succ_ne_zero _)]
    simp only [Function.iterate_zero, id, Nat.add_sub_cancel]
    congr 1
    by_cases h0 : b / p = 0
    · rw [if_pos h0, h0, serve_zero]; rfl
    · rw [if_neg h0, ← Function.iterate_succ_apply' (serve P.mm), hb]
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hq, Nat.succ_sub_one, show (p - 1).succ = p by omega]
      rfl
  · have hd : (b + 1) / p = b / p := by
      have h2 : b % p + 1 < p := by
        rcases Nat.lt_or_ge (b % p + 1) p with h3 | h3
        · exact h3
        · exfalso; apply h
          have : b + 1 = p * (b / p + 1) := by rw [Nat.mul_succ]; omega
          rw [this]; exact Nat.mul_mod_right _ _
      rw [Nat.div_eq_of_lt_le (k := b / p)]
      · rw [mul_comm]; omega
      · rw [Nat.succ_mul, mul_comm]; omega
    have hm : (b + 1) % p = b % p + 1 := by
      have := Nat.div_add_mod (b + 1) p
      rw [hd] at this; omega
    rw [if_neg h, add_zero]
    unfold TQ
    rw [← hpdef, hd, hm]
    by_cases h0 : b / p = 0
    · rw [if_pos h0, if_pos h0, serve_zero]
    · rw [if_neg h0, if_neg h0, Function.iterate_succ_apply']

/-- The schedule of slot `s`. -/
noncomputable def act (s : ℕ) (ω : Om n) : Sched n :=
  if h : s % P.τ < P.d then P.sk (P.F (P.Y ω) (s / P.τ)) ⟨s % P.τ, h⟩
  else P.mm (P.TQ ⟨s % P.τ - P.d, by
    have := Nat.mod_lt s P.τ_pos; have := P.τ_eq; omega⟩ ω (s / P.τ))


/-! ### Causality -/

lemma R_causal (c : Fin P.I) (k : ℕ) (ω ω' : Om n)
    (h : AgreeOn (k * (P.per c * P.τ)) ((k + 1) * (P.per c * P.τ)) ω ω') : P.R c k ω = P.R c k ω' := by
  funext i u
  unfold R leftover
  have h1 : maskN (P.cls c).mask (arrivals ω (k * (2 ^ ((P.Sc c).h + (P.Sc c).m) * P.τ))
        ((k + 1) * (2 ^ ((P.Sc c).h + (P.Sc c).m) * P.τ))) i u =
      maskN (P.cls c).mask (arrivals ω' (k * (2 ^ ((P.Sc c).h + (P.Sc c).m) * P.τ))
        ((k + 1) * (2 ^ ((P.Sc c).h + (P.Sc c).m) * P.τ))) i u := by
    unfold maskN arrivals
    split
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      rw [h r hr.1 hr.2]
    · rfl
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun b' hb' => ?_
  rw [Finset.mem_range] at hj
  rw [Finset.mem_Ico] at hb'
  have hpow : 2 ^ ((P.Sc c).m - j) * (2 ^ ((P.Sc c).h + j) * P.τ) = P.per c * P.τ := by
    unfold per
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [(P.Sc c).x_causal j hj b' ω ω']
  intro r hr1 hr2
  apply h r
  · calc k * (P.per c * P.τ) = k * 2 ^ ((P.Sc c).m - j) * (2 ^ ((P.Sc c).h + j) * P.τ) := by
          rw [mul_assoc, hpow]
      _ ≤ b' * (2 ^ ((P.Sc c).h + j) * P.τ) := Nat.mul_le_mul_right _ hb'.1
      _ ≤ r := hr1
  · calc r < (b' + 1) * (2 ^ ((P.Sc c).h + j) * P.τ) := hr2
      _ ≤ (k + 1) * 2 ^ ((P.Sc c).m - j) * (2 ^ ((P.Sc c).h + j) * P.τ) :=
          Nat.mul_le_mul_right _ hb'.2
      _ = (k + 1) * (P.per c * P.τ) := by rw [mul_assoc, hpow]

lemma tqEnd_congr (mm : QMat n → Sched n) (S : ℕ) (R R' : ℕ → QMat n) (k : ℕ)
    (h : ∀ i < k, R i = R' i) : tqEnd mm S R k = tqEnd mm S R' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tqEnd]
    rw [ih fun i hi => h i (by omega), h k (by omega)]

lemma TQ_causal (c : Fin P.I) (b : ℕ) (ω ω' : Om n) (h : AgreeOn 0 (b * P.τ) ω ω') :
    P.TQ c ω b = P.TQ c ω' b := by
  have hR : ∀ k < b / P.per c, P.R c k ω = P.R c k ω' := by
    intro k hk
    apply P.R_causal
    intro r _ hr2
    apply h r (Nat.zero_le _)
    calc r < (k + 1) * (P.per c * P.τ) := hr2
      _ ≤ (b / P.per c) * (P.per c * P.τ) := Nat.mul_le_mul_right _ hk
      _ = (b / P.per c * P.per c) * P.τ := by rw [mul_assoc]
      _ ≤ b * P.τ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  unfold TQ
  split
  · rfl
  · rename_i h0
    rw [tqEnd_congr P.mm (P.per c) (fun k => P.R c k ω) (fun k => P.R c k ω') _
      (fun i hi => hR i (lt_of_lt_of_le hi (Nat.sub_le _ _))),
      hR (b / P.per c - 1) (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)]

lemma Y_causal (b : ℕ) (ω ω' : Om n) (h : AgreeOn 0 (b * P.τ) ω ω') (a : P.Str) (b' : ℕ)
    (hb : b' * 2 ^ P.kk a ≤ b) : P.Y ω a b' = P.Y ω' a b' := by
  rcases a with _ | ⟨c, j⟩
  · rfl
  · simp only [Y]
    split
    · rfl
    · rename_i h0
      apply (P.Sc c).x_causal j j.2
      intro r _ hr2
      apply h r (Nat.zero_le _)
      have h1 : b' - 1 + 1 = b' := by omega
      rw [h1] at hr2
      calc r < b' * (2 ^ ((P.Sc c).h + j) * P.τ) := hr2
        _ = b' * 2 ^ ((P.Sc c).h + j) * P.τ := by rw [mul_assoc]
        _ ≤ b * P.τ := Nat.mul_le_mul_right _ hb

/-- The causal policy. -/
noncomputable def psi : CausalPolicy n where
  act := P.act
  causal := by
    intro s ω ω' h
    have h' : AgreeOn 0 (s / P.τ * P.τ) ω ω' := fun r h1 h2 =>
      h r h1 (lt_of_lt_of_le h2 (Nat.div_mul_le_self _ _))
    unfold act
    split
    · rw [P.F_causal (P.Y ω) (P.Y ω') (s / P.τ) fun a b' hb => P.Y_causal _ ω ω' h' a b' hb]
    · rw [P.TQ_causal _ _ ω ω' h']

/-! ### Offers of one frame -/

lemma Yok_Y (ω : Om n) : P.Yok (P.Y ω) := by
  apply P.Yok_of
  · intro b v
    simp only [Y]
    split
    · cases v <;> simp [deg]
    · exact le_rfl
  · rintro ⟨c, j⟩ b v
    simp only [Y]
    split
    · cases v <;> simp [deg]
    · exact (P.Sc c).x_deg j j.2 _ ω v

lemma offers (ω : Om n) (b : ℕ) (i j : Fin n) :
    ∑ r ∈ Finset.Ico (b * P.τ) (b * P.τ + P.τ), ((P.psi.act r ω).1 i j).toNat =
      P.F (P.Y ω) b i j + ∑ c, ((P.mm (P.TQ c ω b)).1 i j).toNat := by
  have hτ := P.τ_pos
  have e1 : ∑ r ∈ Finset.Ico (b * P.τ) (b * P.τ + P.τ), ((P.psi.act r ω).1 i j).toNat =
      ∑ u ∈ Finset.range (P.d + P.I), ((P.act (b * P.τ + u) ω).1 i j).toNat := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← P.τ_eq]; rfl
  have hdiv : ∀ u, u < P.τ → (b * P.τ + u) / P.τ = b ∧ (b * P.τ + u) % P.τ = u := by
    intro u hu
    constructor
    · rw [mul_comm, Nat.mul_add_div hτ, Nat.div_eq_of_lt hu, add_zero]
    · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
  rw [e1, Finset.sum_range_add, P.sk_eq _ (P.Yok_Y ω) b i j]
  congr 1
  · rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    obtain ⟨h1, h2⟩ := hdiv u (by have := P.τ_eq; have := u.2; omega)
    unfold act
    simp only [h1, h2, u.2, dite_true]
  · rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    obtain ⟨h1, h2⟩ := hdiv (P.d + u) (by have := P.τ_eq; have := u.2; omega)
    unfold act
    rw [dif_neg (by omega)]
    have h3 : ∀ (hx : (b * P.τ + (P.d + (u : ℕ))) % P.τ - P.d < P.I),
        (⟨(b * P.τ + (P.d + (u : ℕ))) % P.τ - P.d, hx⟩ : Fin P.I) = u := by
      intro hx; apply Fin.ext; simp only [h2]; omega
    rw [h3, h1]


/-! ### Backlog of a class pair at frame boundaries -/

lemma R_mask (c : Fin P.I) (k : ℕ) (ω : Om n) (i j : Fin n) (h : (P.cls c).mask i j = false) :
    P.R c k ω i j = 0 := by
  unfold R leftover maskN; simp [h]

lemma x_mask (c : Fin P.I) (j' : ℕ) (hj : j' < (P.Sc c).m) (b : ℕ) (ω : Om n) (i j : Fin n)
    (h : (P.cls c).mask i j = false) : (P.Sc c).x j' b ω i j = 0 := by
  have hτ := P.τ_pos
  have hf := (P.Sc c).fit ((b + 1) * (2 ^ ((P.Sc c).h + j') * P.τ)) ω i j
  have h0 : maskN (P.cls c).mask (arrivals ω 0 ((b + 1) * (2 ^ ((P.Sc c).h + j') * P.τ))) i j = 0 := by
    unfold maskN; simp [h]
  rw [h0, Nat.le_zero] at hf
  unfold collected at hf
  have h1 := (Nat.add_eq_zero_iff.mp hf).1
  have h2 := (Finset.sum_eq_zero_iff.mp h1) j' (Finset.mem_range.mpr hj)
  refine (Finset.sum_eq_zero_iff.mp h2) b (Finset.mem_range.mpr ?_)
  rw [Nat.mul_div_cancel _ (by positivity)]
  exact Nat.lt_succ_self b

lemma serve_mask {q : QMat n} {i j : Fin n} (h : q i j = 0) (k : ℕ) :
    ((serve P.mm)^[k] q) i j = 0 := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; simp [serve, ih]

lemma tqEnd_mask {S : ℕ} {R : ℕ → QMat n} {i j : Fin n} (h : ∀ k, R k i j = 0) (k : ℕ) :
    tqEnd P.mm S R k i j = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact P.serve_mask (by simp [ih, h k]) S

lemma TQ_mask (c : Fin P.I) (ω : Om n) (b : ℕ) (i j : Fin n) (h : (P.cls c).mask i j = false) :
    P.TQ c ω b i j = 0 := by
  unfold TQ
  split
  · rfl
  · refine P.serve_mask ?_ _
    have := P.tqEnd_mask (S := P.per c) (R := fun k => P.R c k ω) (fun k => P.R_mask c k ω i j h)
      (b / P.per c - 1)
    simp [this, P.R_mask c _ ω i j h]

lemma mm_le (q : QMat n) (i j : Fin n) : ((P.mm q).1 i j).toNat ≤ q i j := by
  cases h : (P.mm q).1 i j
  · simp
  · exact P.mm_max.1 q i j h

lemma mask_false {i j : Fin n} {c : Fin P.I} (h : P.own i j ≠ some c) : (P.cls c).mask i j = false := by
  cases hm : (P.cls c).mask i j
  · rfl
  · exact absurd ((P.own_iff c i j).mp hm) h

/-- Terminal services so far plus the current terminal queue are the batches joined so far. -/
lemma term_account (c : Fin P.I) (ω : Om n) (b : ℕ) (i j : Fin n) :
    (∑ b' ∈ Finset.range b, ((P.mm (P.TQ c ω b')).1 i j).toNat) + P.TQ c ω b i j =
      ∑ k ∈ Finset.range (b / P.per c), P.R c k ω i j := by
  induction b with
  | zero => simp [TQ]
  | succ b ih =>
    have hle := P.mm_le (P.TQ c ω b) i j
    have hp := P.per_pos c
    rw [Finset.sum_range_succ, P.TQ_succ]
    have hs : serve P.mm (P.TQ c ω b) i j = P.TQ c ω b i j - ((P.mm (P.TQ c ω b)).1 i j).toNat := rfl
    rw [Pi.add_apply, Pi.add_apply, hs, Nat.succ_div]
    by_cases h : P.per c ∣ b + 1
    · rw [if_pos (Nat.mod_eq_zero_of_dvd h), if_pos h, Finset.sum_range_succ, ← ih]; omega
    · rw [if_neg (fun h' => h (Nat.dvd_of_mod_eq_zero h')), if_neg h]
      simp only [Pi.zero_apply, add_zero]
      rw [← ih]; omega

lemma sum_streams (f : P.Str → ℕ) (c : Fin P.I) (h0 : f none = 0)
    (h : ∀ c' j, c' ≠ c → f (some ⟨c', j⟩) = 0) :
    ∑ a, f a = ∑ j : Fin (P.Sc c).m, f (some ⟨c, j⟩) := by
  rw [Fintype.sum_option, h0, zero_add, Fintype.sum_sigma]
  exact Finset.sum_eq_single c (fun c' _ hc => Finset.sum_eq_zero fun j _ => h c' j hc)
    (fun h => absurd (Finset.mem_univ c) h)

/-- Selected packets still in transit at frame `b`. -/
def tr (c : Fin P.I) (ω : Om n) (b : ℕ) : QMat n := fun i j =>
  ∑ j' ∈ Finset.range (P.Sc c).m, if b / 2 ^ ((P.Sc c).h + j') = 0 then 0 else
    (P.Sc c).x j' (b / 2 ^ ((P.Sc c).h + j') - 1) ω i j

lemma F_class {i j : Fin n} {c : Fin P.I} (ho : P.own i j = some c) (ω : Om n) (b : ℕ) :
    (∑ b' ∈ Finset.range (b + 1), P.F (P.Y ω) b' i j) ≤
        ∑ j' ∈ Finset.range (P.Sc c).m, ∑ b' ∈ Finset.range (b / 2 ^ ((P.Sc c).h + j')), (P.Sc c).x j' b' ω i j ∧
    (∑ j' ∈ Finset.range (P.Sc c).m, ∑ b' ∈ Finset.range (b / 2 ^ ((P.Sc c).h + j')), (P.Sc c).x j' b' ω i j) ≤
      (∑ b' ∈ Finset.range b, P.F (P.Y ω) b' i j) + P.tr c ω b i j := by
  have hcr : P.cr i j = 0 := P.cr_own i j (by rw [ho]; simp)
  have hY0 : ∀ b', P.Y ω none b' i j = 0 := by
    intro b'; simp only [Y]; split <;> simp [hcr]
  have hYc : ∀ c' j' b', c' ≠ c → P.Y ω (some ⟨c', j'⟩) b' i j = 0 := by
    intro c' j' b' hc
    simp only [Y]; split
    · rfl
    · exact P.x_mask c' j' j'.2 _ ω i j (P.mask_false (by rw [ho]; simpa using hc.symm))
  constructor
  · refine (P.F_hi _ (P.Yok_Y ω) i j (b + 1)).trans ?_
    rw [P.sum_streams _ c (Finset.sum_eq_zero fun b' _ => hY0 b')
      (fun c' j' hc => Finset.sum_eq_zero fun b' _ => hYc c' j' b' hc)]
    rw [Finset.sum_range]
    refine Finset.sum_le_sum fun j' _ => ?_
    simp only [Option.elim]
    have hpos : 0 < 2 ^ ((P.Sc c).h + (j' : ℕ)) := by positivity
    have e : (b + 1 + 2 ^ ((P.Sc c).h + (j' : ℕ)) - 1) / 2 ^ ((P.Sc c).h + (j' : ℕ)) =
        b / 2 ^ ((P.Sc c).h + (j' : ℕ)) + 1 := by
      rw [show b + 1 + 2 ^ ((P.Sc c).h + (j' : ℕ)) - 1 = b + 2 ^ ((P.Sc c).h + (j' : ℕ)) by omega,
        Nat.add_div_right _ hpos]
    rw [e, Finset.sum_range_succ']
    simp [Y]
  · have h := P.F_lo _ (P.Yok_Y ω) i j b
    rw [P.sum_streams _ c (Finset.sum_eq_zero fun b' _ => hY0 b')
      (fun c' j' hc => Finset.sum_eq_zero fun b' _ => hYc c' j' b' hc)] at h
    refine le_trans ?_ (Nat.add_le_add_right h _)
    unfold tr
    rw [Finset.sum_range, Finset.sum_range, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j' _ => ?_
    simp only [Option.elim]
    rcases Nat.eq_zero_or_pos (b / 2 ^ ((P.Sc c).h + (j' : ℕ))) with h0 | h0
    · simp [h0]
    · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      rw [hq, Finset.sum_range_succ, Finset.sum_range_succ']
      simp [Y]

lemma collected_frame (c : Fin P.I) (ω : Om n) (b : ℕ) (i j : Fin n) :
    collected (P.cls c).mask P.τ (P.Sc c).h (P.Sc c).m (P.Sc c).x (b * P.τ) ω i j =
      (∑ j' ∈ Finset.range (P.Sc c).m, ∑ b' ∈ Finset.range (b / 2 ^ ((P.Sc c).h + j')), (P.Sc c).x j' b' ω i j) +
        ∑ k ∈ Finset.range (b / P.per c), P.R c k ω i j := by
  unfold collected R per
  simp only [Nat.mul_div_mul_right _ _ P.τ_pos]

/-- Offers to the pair in frame `b` are at least these. -/
lemma offers_class {i j : Fin n} {c : Fin P.I} (ω : Om n) (b : ℕ) :
    P.F (P.Y ω) b i j + ((P.mm (P.TQ c ω b)).1 i j).toNat ≤
      ∑ r ∈ Finset.Ico (b * P.τ) (b * P.τ + P.τ), ((P.psi.act r ω).1 i j).toNat := by
  rw [P.offers]
  exact Nat.add_le_add_left (Finset.single_le_sum (f := fun c => ((P.mm (P.TQ c ω b)).1 i j).toNat)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)) _

lemma pair_served {i j : Fin n} {c : Fin P.I} (ho : P.own i j = some c) (ω : Om n) (b : ℕ) :
    qproc P.psi (b * P.τ) ω i j + ((∑ b' ∈ Finset.range b, P.F (P.Y ω) b' i j) +
      ∑ b' ∈ Finset.range b, ((P.mm (P.TQ c ω b')).1 i j).toNat) ≤ arrivals ω 0 (b * P.τ) i j := by
  induction b with
  | zero => simp [qproc]
  | succ b ih =>
    have h1 := qproc_window P.psi ω (b * P.τ) P.τ i j
    have h2 := P.offers_class (i := i) (j := j) (c := c) ω b
    have h3 := arrivals_add ω (Nat.zero_le (b * P.τ)) (Nat.le_add_right (b * P.τ) P.τ) i j
    have h4 := (P.F_class ho ω b).1
    have h5 := P.term_account c ω b i j
    have h6 := (P.Sc c).fit (b * P.τ) ω i j
    rw [P.collected_frame] at h6
    have h7 : maskN (P.cls c).mask (arrivals ω 0 (b * P.τ)) i j ≤ arrivals ω 0 (b * P.τ) i j := by
      unfold maskN; split <;> simp
    have h8 := P.mm_le (P.TQ c ω b) i j
    rw [Finset.sum_range_succ] at h4
    rw [Nat.succ_mul, Finset.sum_range_succ, Finset.sum_range_succ]
    omega

/-- Backlog of a class pair at the start of frame `b`. -/
lemma pair_class {i j : Fin n} {c : Fin P.I} (ho : P.own i j = some c) (ω : Om n) (b : ℕ) :
    qproc P.psi (b * P.τ) ω i j +
        collected (P.cls c).mask P.τ (P.Sc c).h (P.Sc c).m (P.Sc c).x (b * P.τ) ω i j ≤
      maskN (P.cls c).mask (arrivals ω 0 (b * P.τ)) i j + P.tr c ω b i j + P.TQ c ω b i j := by
  have h1 := P.pair_served ho ω b
  have h2 := (P.F_class ho ω b).2
  have h3 := P.term_account c ω b i j
  have h4 : maskN (P.cls c).mask (arrivals ω 0 (b * P.τ)) i j = arrivals ω 0 (b * P.τ) i j := by
    unfold maskN; rw [if_pos ((P.own_iff c i j).mpr ho)]
  rw [P.collected_frame, h4]
  omega


/-! ### Residual pairs -/

/-- Slots per residual block. -/
def TT : ℕ := 2 ^ P.hh * P.τ

lemma TT_pos : 0 < P.TT := by unfold TT; have := P.τ_pos; positivity

lemma F_res {i j : Fin n} (ho : P.own i j = none) (ω : Om n) (k : ℕ) :
    ∑ b' ∈ Finset.range (k * 2 ^ P.hh), P.F (P.Y ω) b' i j = (k - 1) * P.cr i j := by
  have hY : ∀ a b', a ≠ none → P.Y ω a b' i j = 0 := by
    intro a b' ha
    rcases a with _ | ⟨c', j'⟩
    · exact absurd rfl ha
    · simp only [Y]; split
      · rfl
      · exact P.x_mask c' j' j'.2 _ ω i j (P.mask_false (by rw [ho]; simp))
  have hpos : 0 < 2 ^ P.hh := by positivity
  have hs : ∀ K, ∑ b' ∈ Finset.range K, P.Y ω none b' i j = (K - 1) * P.cr i j := by
    intro K
    rcases K with _ | K
    · simp
    · rw [Finset.sum_range_succ']; simp [Y]
  have key : ∀ g : P.Str → ℕ, (∑ a, ∑ b' ∈ Finset.range (g a), P.Y ω a b' i j) = (g none - 1) * P.cr i j := by
    intro g
    rw [Finset.sum_eq_single none (fun a _ ha => Finset.sum_eq_zero fun b' _ => hY a b' ha)
      (fun h => absurd (Finset.mem_univ _) h), hs]
  have h1 := P.F_lo _ (P.Yok_Y ω) i j (k * 2 ^ P.hh)
  have h2 := P.F_hi _ (P.Yok_Y ω) i j (k * 2 ^ P.hh)
  rw [key] at h1 h2
  simp only [Option.elim] at h1 h2
  rw [Nat.mul_div_cancel _ hpos] at h1
  have e : (k * 2 ^ P.hh + 2 ^ P.hh - 1) / 2 ^ P.hh = k := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]; omega
  rw [e] at h2
  exact le_antisymm h2 h1

lemma offers_window (ω : Om n) (i j : Fin n) (b m : ℕ) :
    ∑ b' ∈ Finset.Ico b (b + m), P.F (P.Y ω) b' i j ≤
      ∑ r ∈ Finset.Ico (b * P.τ) (b * P.τ + m * P.τ), ((P.psi.act r ω).1 i j).toNat := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), Nat.succ_mul, ← add_assoc,
      ← Finset.sum_Ico_consecutive _ (Nat.le_add_right (b * P.τ) (m * P.τ)) (Nat.le_add_right _ _)]
    refine Nat.add_le_add ih ?_
    rw [← Nat.add_mul, P.offers]
    exact Nat.le_add_right _ _

lemma pair_res {i j : Fin n} (ho : P.own i j = none) (ω : Om n) (k : ℕ) :
    qproc P.psi ((k + 1) * P.TT) ω i j ≤
      yr P.TT (P.cr i j) i j ω k + arrivals ω (k * P.TT) ((k + 1) * P.TT) i j := by
  induction k with
  | zero =>
    have h := qproc_window P.psi ω 0 P.TT i j
    simp only [zero_add, qproc, Pi.zero_apply, Nat.zero_sub, yr, one_mul, zero_mul] at h ⊢
    exact h
  | succ k ih =>
    have h := qproc_window P.psi ω ((k + 1) * P.TT) P.TT i j
    have h1 := P.offers_window ω i j ((k + 1) * 2 ^ P.hh) (2 ^ P.hh)
    have e1 : (k + 1) * 2 ^ P.hh * P.τ = (k + 1) * P.TT := by unfold TT; ring
    have e2 : 2 ^ P.hh * P.τ = P.TT := rfl
    rw [e1, e2] at h1
    have h2 := P.F_res ho ω (k + 1)
    have h3 := P.F_res ho ω (k + 2)
    have h4 : ∑ b' ∈ Finset.Ico ((k + 1) * 2 ^ P.hh) ((k + 1) * 2 ^ P.hh + 2 ^ P.hh), P.F (P.Y ω) b' i j =
        P.cr i j := by
      have h5 := Finset.sum_range_add_sum_Ico (fun b' => P.F (P.Y ω) b' i j)
        (show (k + 1) * 2 ^ P.hh ≤ (k + 2) * 2 ^ P.hh by gcongr; omega)
      rw [h2, h3, show (k + 2) * 2 ^ P.hh = (k + 1) * 2 ^ P.hh + 2 ^ P.hh by ring] at h5
      have h6 : (k + 2 - 1) * P.cr i j = (k + 1 - 1) * P.cr i j + P.cr i j := by
        simp only [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel]; ring
      omega
    rw [h4] at h1
    have e3 : (k + 1) * P.TT + P.TT = (k + 1 + 1) * P.TT := by ring
    rw [e3] at h h1
    have hy : yr P.TT (P.cr i j) i j ω (k + 1) =
      (yr P.TT (P.cr i j) i j ω k + arrivals ω (k * P.TT) ((k + 1) * P.TT) i j) - P.cr i j := rfl
    rw [hy]
    omega

/-- Residual pair at any slot. -/
lemma pair_res_any {i j : Fin n} (ho : P.own i j = none) (ω : Om n) (s : ℕ) :
    qproc P.psi s ω i j ≤
      (if s / P.TT = 0 then 0 else yr P.TT (P.cr i j) i j ω (s / P.TT - 1) +
        arrivals ω ((s / P.TT - 1) * P.TT) (s / P.TT * P.TT) i j) +
      arrivals ω (s / P.TT * P.TT) ((s / P.TT + 1) * P.TT) i j := by
  have hT := P.TT_pos
  have hs : s = s / P.TT * P.TT + s % P.TT := (Nat.div_add_mod' s P.TT).symm
  have hlt := Nat.mod_lt s hT
  have h := qproc_window P.psi ω (s / P.TT * P.TT) (s % P.TT) i j
  rw [← hs] at h
  have h1 : arrivals ω (s / P.TT * P.TT) s i j ≤
      arrivals ω (s / P.TT * P.TT) ((s / P.TT + 1) * P.TT) i j := by
    rw [arrivals_add ω (Nat.div_mul_le_self s P.TT)
      (show s ≤ (s / P.TT + 1) * P.TT by rw [Nat.succ_mul]; omega)]
    exact Nat.le_add_right _ _
  have h2 : qproc P.psi (s / P.TT * P.TT) ω i j ≤
      if s / P.TT = 0 then 0 else yr P.TT (P.cr i j) i j ω (s / P.TT - 1) +
        arrivals ω ((s / P.TT - 1) * P.TT) (s / P.TT * P.TT) i j := by
    split
    · rename_i h0; rw [h0]; simp [qproc]
    · rename_i h0
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hq]; exact P.pair_res ho ω q
  exact h.trans (Nat.add_le_add ((Nat.sub_le _ _).trans h2) h1)

/-- Class pair at any slot. -/
lemma pair_class_any {i j : Fin n} {c : Fin P.I} (ω : Om n) (s : ℕ) :
    (if P.own i j = some c then qproc P.psi s ω i j else 0) +
        collected (P.cls c).mask P.τ (P.Sc c).h (P.Sc c).m (P.Sc c).x (s / P.τ * P.τ) ω i j ≤
      maskN (P.cls c).mask (arrivals ω 0 (s / P.τ * P.τ)) i j + P.tr c ω (s / P.τ) i j +
        P.TQ c ω (s / P.τ) i j +
        maskN (P.cls c).mask (arrivals ω (s / P.τ * P.τ) ((s / P.τ + 1) * P.τ)) i j := by
  by_cases ho : P.own i j = some c
  · have hs : s = s / P.τ * P.τ + s % P.τ := (Nat.div_add_mod' s P.τ).symm
    have hlt := Nat.mod_lt s P.τ_pos
    have h := qproc_window P.psi ω (s / P.τ * P.τ) (s % P.τ) i j
    rw [← hs] at h
    have h1 : arrivals ω (s / P.τ * P.τ) s i j ≤
        arrivals ω (s / P.τ * P.τ) ((s / P.τ + 1) * P.τ) i j := by
      rw [arrivals_add ω (Nat.div_mul_le_self s P.τ)
        (show s ≤ (s / P.τ + 1) * P.τ by rw [Nat.succ_mul]; omega)]
      exact Nat.le_add_right _ _
    have h2 := P.pair_class ho ω (s / P.τ)
    have h4 : maskN (P.cls c).mask (arrivals ω (s / P.τ * P.τ) ((s / P.τ + 1) * P.τ)) i j =
        arrivals ω (s / P.τ * P.τ) ((s / P.τ + 1) * P.τ) i j := by
      unfold maskN; rw [if_pos ((P.own_iff c i j).mpr ho)]
    rw [if_pos ho, h4]
    omega
  · rw [if_neg ho, zero_add]
    exact ((P.Sc c).fit _ ω i j).trans (by omega)

end Pol
end Switch
