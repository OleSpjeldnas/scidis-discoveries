import BWTEditBound.Defs
import BWTEditBound.Periodicity
import BWTEditBound.Reduction
import BWTEditBound.Shifts
import BWTEditBound.ShortLinks
import BWTEditBound.Separation
import BWTEditBound.LongLinks
import BWTEditBound.Analytic

namespace BWTEditBound

private lemma setup_bound {α : Type*} [LinearOrder α] (S : Setup α)
    (hr : 2 ≤ S.r) (hrn : S.r ≤ S.n) :
    (bwtRuns S.newWord : ℝ) ≤
      12000 * (S.r : ℝ) * (Real.log (S.n : ℝ) / Real.log (S.r : ℝ)) := by
  let B := chosenB S.r
  have hB : 4 ≤ B := four_le_chosenB S.r
  let L := 1 + Nat.log B S.n
  let G := 8 * B ^ 2 * (1 + Nat.log 2 S.n)
  have hcount : bwtRuns S.newWord ≤ S.r + 2 * S.activeSlots.card + S.colorLinks.card + 4 :=
    S.counting_1
  have hsplit : S.colorLinks.card ≤
      (S.colorLinks.filter (isShortLink B)).card +
      (S.colorLinks.filter (isLongLink B)).card := by
    have hcov : S.colorLinks ⊆
        S.colorLinks.filter (isShortLink B) ∪ S.colorLinks.filter (isLongLink B) := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, isShortLink, isLongLink]
      by_cases h : p.2 < 4 * B * p.1
      · left; exact ⟨hp, h⟩
      · right; exact ⟨hp, Nat.le_of_not_lt h⟩
    exact le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  have hshort : (S.colorLinks.filter (isShortLink B)).card ≤ 5 * G :=
    S.short_colorLinks_le hB
  have hlong : (S.colorLinks.filter (isLongLink B)).card ≤
      16 * S.activeSlots.card + 33 * S.r * L :=
    S.long_colorLinks_le hB
  have hslots : S.activeSlots.card ≤ S.r * (1 + 3 * L) + 2 * G :=
    S.activeSlots_le hB
  have hcomb : bwtRuns S.newWord ≤ 19 * S.r + 87 * S.r * L + 41 * G + 4 := by
    have hmul : S.r * (1 + 3 * L) = S.r + 3 * (S.r * L) := by ring
    have h33 : 33 * S.r * L = 33 * (S.r * L) := by ring
    have h87 : 87 * S.r * L = 87 * (S.r * L) := by ring
    omega
  exact analytic_closure hr hrn hcomb

theorem bwt_edit_runs_bound {α : Type*} [LinearOrder α]
    (T T' : List α) (h_len : 2 ≤ T.length) (h_r : 2 ≤ bwtRuns T)
    (h_edit : SingleEdit T T') :
    (bwtRuns T' : ℝ) ≤ 12000 * (bwtRuns T : ℝ) * (Real.log T.length / Real.log (bwtRuns T)) := by
  have hrn : bwtRuns T ≤ T.length := bwtRuns_le_length T
  rcases reduce_single_edit T T' h_len h_edit with ⟨S, hn, hro, hrn_new⟩ | ⟨S, hn, hro, hrn_new⟩
  · have hS_r : S.r = bwtRuns T := hro
    have hbound := setup_bound S (by rw [hS_r]; exact h_r) (by rw [hS_r, hn]; exact hrn)
    simpa [hS_r, hn, hrn_new] using hbound
  · have hS_r : S.r = bwtRuns T := hro
    have hbound := setup_bound S (by rw [hS_r]; exact h_r) (by rw [hS_r, hn]; exact hrn)
    simpa [hS_r, hn, hrn_new] using hbound

theorem side_b_corollary
    {α : ℕ → Type*} [∀ k, LinearOrder (α k)]
    (T T' : (k : ℕ) → List (α k))
    (h_edit : ∀ k, SingleEdit (T k) (T' k))
    (h_r_inf : Filter.Tendsto (fun k => (bwtRuns (T k) : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun k => (bwtRuns (T' k) : ℝ) / ((bwtRuns (T k) : ℝ) * Real.log (T k).length))
      Filter.atTop (nhds 0) :=
  side_b_from_bound
    (fun k => (T k).length)
    (fun k => bwtRuns (T k))
    (fun k => bwtRuns (T' k))
    (fun k => bwtRuns_le_length (T k))
    (fun k hlk hrk => bwt_edit_runs_bound (T k) (T' k) hlk hrk (h_edit k))
    h_r_inf

-- `BWTEditBound.nonvacuity_witness` is exported directly from `BWTEditBound.Defs`.

end BWTEditBound
