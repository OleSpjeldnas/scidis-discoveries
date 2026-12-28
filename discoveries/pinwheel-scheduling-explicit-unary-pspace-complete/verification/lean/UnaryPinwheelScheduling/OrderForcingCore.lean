import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core lemmas for sliding-window order forcing

Formalizes the three core forcing arguments of Section 5:
* `windows_all_contiguous`: if `T` nonempty subsets `W_0, ..., W_{T-1} ⊆ Fin W` each have
  cardinality `K ≥ 1`, and for every cyclic step `t → (t + 1) % T` we have
  `max(W_{(t+1)%T}) - min(W_t) ≤ d` with `d ≤ K - 1`, then:
  - `d = K - 1`, and
  - EVERY window `W_t` is a contiguous interval (`max(W_t) - min(W_t) = K - 1`).
* `sliding_intervals_monotone`: if `s : Fin K → Fin K` is a bijection such that
  `|s(i + 1) - s(i)| = 1` for all `i + 1 < K`, then `s` is either the identity
  (`s i = i`) or its exact reversal (`s i = K - 1 - i`)!
* `reversal_preserves_ascent`: reflecting hours (`h ↦ w - 1 - h`) and reversing time
  preserves every ascent bound: `h₂ ≤ h₁ + d ↔ (w - 1 - h₁) ≤ (w - 1 - h₂) + d`!
-/

namespace UnaryPinwheel

/-! ## Span sum bound forces every window to be contiguous -/

/-- For any nonempty finite set `S ⊆ ℕ` of size `K ≥ 1`, `max' S - min' S ≥ K - 1`. -/
lemma nat_finset_span_ge_card_sub_one (S : Finset ℕ) (hS : S.Nonempty) :
    S.card - 1 ≤ S.max' hS - S.min' hS := by
  have hsub : S ⊆ Finset.Icc (S.min' hS) (S.max' hS) := fun x hx =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
  have hcard : S.card ≤ S.max' hS + 1 - S.min' hS := by
    calc S.card ≤ (Finset.Icc (S.min' hS) (S.max' hS)).card := Finset.card_le_card hsub
      _ = S.max' hS + 1 - S.min' hS := Nat.card_Icc _ _
  have hle : S.min' hS ≤ S.max' hS := Finset.min'_le S _ (Finset.max'_mem S hS)
  omega

/-- A nonempty finite set `S ⊆ ℕ` has `max' S - min' S = S.card - 1` iff it is the
    contiguous interval `[min' S, max' S]`. -/
lemma nat_finset_eq_Icc_of_span_eq (S : Finset ℕ) (hS : S.Nonempty)
    (hspan : S.max' hS - S.min' hS = S.card - 1) :
    S = Finset.Icc (S.min' hS) (S.max' hS) := by
  have hsub : S ⊆ Finset.Icc (S.min' hS) (S.max' hS) := fun x hx =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
  have hle : S.min' hS ≤ S.max' hS := Finset.min'_le S _ (Finset.max'_mem S hS)
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr hS
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Nat.card_Icc]
  omega

/-- **Contiguous window forcing** (Section 5, lines 191-196):
    if `T ≥ 1` windows `W t` (nonempty subsets of `ℕ` of cardinality `K ≥ 1`) satisfy
    `(max(W ((t+1)%T)) : ℤ) - (min(W t) : ℤ) ≤ d` for all `t : Fin T` with `d ≤ K - 1`,
    then `d = K - 1` and every window `W t` is a contiguous interval `[min(W t), max(W t)]`! -/
theorem windows_all_contiguous {T K d : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) (hd : d ≤ K - 1)
    (W : Fin T → Finset ℕ)
    (hcard : ∀ t : Fin T, (W t).card = K)
    (hne : ∀ t : Fin T, (W t).Nonempty := fun t => Finset.card_pos.mp (by rw [hcard t]; omega))
    (hstep : ∀ t : Fin T,
      ((W ⟨(t.val + 1) % T, Nat.mod_lt _ (by omega)⟩).max' (hne _)) ≤ (W t).min' (hne t) + d) :
    d = K - 1 ∧ ∀ t : Fin T, W t = Finset.Icc ((W t).min' (hne t)) ((W t).max' (hne t)) := by
  -- Sum the cyclic inequality over all t : Fin T: ∑ max' ≤ ∑ min' + T * d.
  have hcyc : ∑ t : Fin T, (W ⟨(t.val + 1) % T, Nat.mod_lt _ (by omega)⟩).max' (hne _) =
      ∑ t : Fin T, (W t).max' (hne t) := by
    let rot : Fin T ≃ Fin T :=
      { toFun := fun t => ⟨(t.val + 1) % T, Nat.mod_lt _ (by omega)⟩
        invFun := fun t => ⟨(t.val + T - 1) % T, Nat.mod_lt _ (by omega)⟩
        left_inv := fun t => Fin.ext (by
          dsimp only
          by_cases hlast : t.val + 1 = T
          · simp [hlast, Nat.mod_self, Nat.mod_eq_of_lt (by omega : T - 1 < T)]; omega
          · rw [Nat.mod_eq_of_lt (by have := t.isLt; omega : t.val + 1 < T)]
            have : t.val + 1 + T - 1 = t.val + T := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt])
        right_inv := fun t => Fin.ext (by
          dsimp only
          by_cases h0 : t.val = 0
          · simp [h0, show (T - 1) % T = T - 1 from Nat.mod_eq_of_lt (by omega)]
            have : T - 1 + 1 = T := by omega
            rw [this, Nat.mod_self]
          · have : (t.val + T - 1) % T = t.val - 1 := by
              have : t.val + T - 1 = (t.val - 1) + T := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := t.isLt; omega)]
            rw [this, show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt t.isLt]) }
    exact Equiv.sum_comp rot (fun t => (W t).max' (hne t))
  have hsum_step : ∑ t : Fin T, (W t).max' (hne t) ≤ ∑ t : Fin T, ((W t).min' (hne t) + d) := by
    rw [← hcyc]
    exact Finset.sum_le_sum fun t _ => hstep t
  rw [Finset.sum_add_distrib] at hsum_step
  have hconst_d : ∑ _t : Fin T, d = T * d := by simp
  rw [hconst_d] at hsum_step
  -- Each span satisfies K - 1 ≤ max' - min', and ∑ (max' - min') ≤ T * d ≤ T * (K - 1).
  have hspan_ge : ∀ t : Fin T, K - 1 ≤ (W t).max' (hne t) - (W t).min' (hne t) := fun t => by
    have := nat_finset_span_ge_card_sub_one (W t) (hne t)
    rwa [hcard t] at this
  have hsum_span_eq : ∑ t : Fin T, ((W t).max' (hne t) - (W t).min' (hne t)) +
      ∑ t : Fin T, (W t).min' (hne t) = ∑ t : Fin T, (W t).max' (hne t) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => Nat.sub_add_cancel (Finset.min'_le _ _ (Finset.max'_mem _ _))
  have hsum_span_le : ∑ t : Fin T, ((W t).max' (hne t) - (W t).min' (hne t)) ≤ T * d := by omega
  have hsum_span_ge : T * (K - 1) ≤ ∑ t : Fin T, ((W t).max' (hne t) - (W t).min' (hne t)) := by
    calc T * (K - 1) = ∑ _t : Fin T, (K - 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun t _ => hspan_ge t
  have hd_eq : d = K - 1 := by
    have h1 : T * (K - 1) ≤ T * d := hsum_span_ge.trans hsum_span_le
    have h2 : K - 1 ≤ d := Nat.le_of_mul_le_mul_left h1 hT
    omega
  refine ⟨hd_eq, fun t => ?_⟩
  have hsum_eq : ∑ t' : Fin T, ((W t').max' (hne t') - (W t').min' (hne t')) = T * (K - 1) := by
    rw [hd_eq] at hsum_span_le; omega
  have hzero : ∑ t' : Fin T, (((W t').max' (hne t') - (W t').min' (hne t')) - (K - 1)) = 0 := by
    have hsp : ∑ t' : Fin T, (((W t').max' (hne t') - (W t').min' (hne t')) - (K - 1)) +
        ∑ _t' : Fin T, (K - 1) =
        ∑ t' : Fin T, ((W t').max' (hne t') - (W t').min' (hne t')) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t' _ => Nat.sub_add_cancel (hspan_ge t')
    simp at hsp; omega
  have ht0 := (Finset.sum_eq_zero_iff.mp hzero) t (Finset.mem_univ t)
  have hge := hspan_ge t
  have hspan_eq : (W t).max' (hne t) - (W t).min' (hne t) = (W t).card - 1 := by
    rw [hcard t]; omega
  exact nat_finset_eq_Icc_of_span_eq (W t) (hne t) hspan_eq

/-! ## Interval start sequence is strictly monotone (identity or reversal) -/

/-- If `s : Fin K → Fin K` is injective and adjacent entries differ by `1`:
    `(s (i+1)).val = (s i).val + 1 ∨ (s i).val = (s (i+1)).val + 1`,
    then `s` is EITHER strictly increasing (`∀ i, (s i).val = i.val`)
    OR strictly decreasing (`∀ i, (s i).val = K - 1 - i.val`)! -/
theorem sliding_starts_id_or_rev {K : ℕ} (hK : 1 ≤ K)
    (s : Fin K → Fin K) (hinj : Function.Injective s)
    (hadj : ∀ i : ℕ, (hi : i + 1 < K) →
      (s ⟨i + 1, hi⟩).val = (s ⟨i, by omega⟩).val + 1 ∨
      (s ⟨i, by omega⟩).val = (s ⟨i + 1, hi⟩).val + 1) :
    (∀ i : Fin K, (s i).val = i.val) ∨ (∀ i : Fin K, (s i).val = K - 1 - i.val) := by
  by_cases hK1 : K = 1
  · left; intro i; have := i.isLt; have := (s i).isLt; omega
  · have hstep0 := hadj 0 (by omega)
    rcases hstep0 with hinc0 | hdec0
    · -- Ascending case: by strong induction, s(i) = s(0) + i, and s(K-1) < K forces s(0) = 0!
      have hinc_all : ∀ i : ℕ, (hi : i < K) → (s ⟨i, hi⟩).val = (s ⟨0, by omega⟩).val + i := by
        intro i
        induction i using Nat.strong_induction_on with
        | _ i ih =>
            intro hi
            cases i with
            | zero => simp
            | succ i' =>
                have hprev := ih i' (by omega) (by omega)
                rcases hadj i' hi with hup | hdn
                · omega
                · by_cases hi0 : i' = 0
                  · subst hi0; omega
                  · exfalso
                    have hprev2 := ih (i' - 1) (by omega) (by omega)
                    have heq : s ⟨i' + 1, hi⟩ = s ⟨i' - 1, by omega⟩ := Fin.ext (by omega)
                    have := congrArg Fin.val (hinj heq)
                    dsimp only at this; omega
      have hs0 : (s ⟨0, by omega⟩).val = 0 := by
        have hlast := hinc_all (K - 1) (by omega)
        have hlt := (s ⟨K - 1, by omega⟩).isLt
        omega
      left; intro i
      have := hinc_all i.val i.isLt
      simpa [hs0] using this
    · -- Descending case: by strong induction, s(i) + i = s(0), and s(K-1) < K forces s(0) = K - 1!
      right
      have hdec_all : ∀ i : ℕ, (hi : i < K) → (s ⟨i, hi⟩).val + i = (s ⟨0, by omega⟩).val := by
        intro i
        induction i using Nat.strong_induction_on with
        | _ i ih =>
            intro hi
            cases i with
            | zero => simp
            | succ i' =>
                have hprev := ih i' (by omega) (by omega)
                rcases hadj i' hi with hup | hdn
                · by_cases hi0 : i' = 0
                  · subst hi0; omega
                  · exfalso
                    have hprev2 := ih (i' - 1) (by omega) (by omega)
                    have heq : s ⟨i' + 1, hi⟩ = s ⟨i' - 1, by omega⟩ := Fin.ext (by omega)
                    have := congrArg Fin.val (hinj heq)
                    dsimp only at this; omega
                · omega
      have hs0 : (s ⟨0, by omega⟩).val = K - 1 := by
        have hlast := hdec_all (K - 1) (by omega)
        have hlt := (s ⟨0, by omega⟩).isLt
        omega
      intro i
      have h := hdec_all i.val i.isLt
      have hi := i.isLt
      change (s i).val + i.val = (s ⟨0, by omega⟩).val at h
      omega

/-! ## Reversal symmetry -/

/-- Reflecting hours (`h ↦ w - 1 - h`) and reversing time preserves every ascent bound! -/
lemma reversal_preserves_ascent {w h₁ h₂ d : ℕ} (hh₁ : h₁ < w) (hh₂ : h₂ < w) :
    h₂ ≤ h₁ + d ↔ (w - 1 - h₁) ≤ (w - 1 - h₂) + d := by
  omega

/-- Negating a phase modulo `b` preserves congruence under time reversal `z ↦ -z`. -/
lemma reversal_phase_iff {b : ℕ} (_hb : 1 ≤ b) (z p : ℤ) :
    z % (b : ℤ) = p % (b : ℤ) ↔ (-z) % (b : ℤ) = (-p) % (b : ℤ) := by
  constructor <;> intro h
  · have hdvd : (b : ℤ) ∣ z - p := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h, sub_self, Int.zero_emod])
    obtain ⟨q, hq⟩ := hdvd
    have : -z = -p + (b : ℤ) * (-q) := by linarith
    rw [this, Int.add_mul_emod_self_left]
  · have hdvd : (b : ℤ) ∣ (-z) - (-p) := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h, sub_self, Int.zero_emod])
    obtain ⟨q, hq⟩ := hdvd
    have : z = p + (b : ℤ) * (-q) := by linarith
    rw [this, Int.add_mul_emod_self_left]

end UnaryPinwheel

#print axioms UnaryPinwheel.windows_all_contiguous
#print axioms UnaryPinwheel.sliding_starts_id_or_rev
#print axioms UnaryPinwheel.reversal_preserves_ascent
#print axioms UnaryPinwheel.reversal_phase_iff
