import PosetConvergence.Defs
import PosetConvergence.Isolation
import PosetConvergence.Compactness
import PosetConvergence.Asymptotics
import PosetConvergence.Martingale
import PosetConvergence.Extraction
import PosetConvergence.ExtractionMain
import PosetConvergence.ExtractionFinal
import PosetConvergence.Slicing
import PosetConvergence.SlicingMain
import PosetConvergence.SlicingLemma
import PosetConvergence.SlicingTheorem

open scoped BigOperators ENNReal

namespace PosetConvergence

/-! ## Section 3: Completing the Proof

Given the extraction theorem (Section 1) and the Slicing Lemma (Section 2),
we prove the Transfer Statement (1) for every nonempty finite list `Ps` of
nonempty finite posets, and conclude convergence of `La(n, Ps) / C(n, ⌊n/2⌋)`
and in particular the original single-poset statement `La(n, P) / C(n, ⌊n/2⌋)`.
-/

/-- Partition `[a, b]` into `s` consecutive subintervals of lengths differing by at most `1`. -/
def splitInterval (a b s : ℕ) (j : Fin s) : ℕ × ℕ :=
  let D := b - a + 1
  let q := D / s
  let r := D % s
  let start := a + j.val * q + min j.val r
  let len := q + if j.val < r then 1 else 0
  (start, start + len - 1)

lemma splitInterval_props {a b s : ℕ} (hab : a ≤ b) (hs : 0 < s)
    (hD : s ≤ b - a + 1) :
    let D := b - a + 1
    let q := D / s
    (∀ j : Fin s,
      let p := splitInterval a b s j
      a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧
      q ≤ p.2 - p.1 + 1 ∧ p.2 - p.1 + 1 ≤ q + 1) ∧
    (∀ i j : Fin s, i < j → (splitInterval a b s i).2 < (splitInterval a b s j).1) := by
  intro D q
  have hq_pos : 1 ≤ q := Nat.div_pos hD hs
  have hdiv : s * q + D % s = D := Nat.div_add_mod D s
  have hmod : D % s < s := Nat.mod_lt D hs
  constructor
  · intro j
    dsimp only [splitInterval]
    set r := D % s
    set st := a + j.val * q + min j.val r
    set ln := q + if j.val < r then 1 else 0
    have hj_lt : j.val < s := j.isLt
    have hlen_pos : 1 ≤ ln := by dsimp [ln]; split_ifs <;> omega
    have hstart_le : st + ln ≤ b + 1 := by
      have hmul : (j.val + 1) * q ≤ s * q := Nat.mul_le_mul_right q hj_lt
      have hmul' : j.val * q + q = (j.val + 1) * q := by ring
      have hmin : min j.val r + (if j.val < r then 1 else 0) ≤ r := by
        split_ifs <;> omega
      dsimp only [st, ln]
      have : j.val * q + q + (min j.val r + if j.val < r then 1 else 0) ≤ s * q + r := by omega
      have hD_eq : s * q + r = b - a + 1 := hdiv
      omega
    refine ⟨by dsimp [st]; omega, by omega, by omega, ?_, ?_⟩
    · have : st + ln - 1 - st + 1 = ln := by omega
      rw [this]; dsimp [ln]; split_ifs <;> omega
    · have : st + ln - 1 - st + 1 = ln := by omega
      rw [this]; dsimp [ln]; split_ifs <;> omega
  · intro i j hij
    dsimp only [splitInterval]
    set r := D % s
    have h1 : (i.val + 1) * q ≤ j.val * q := Nat.mul_le_mul_right q hij
    have h1' : i.val * q + q = (i.val + 1) * q := by ring
    have h2 : min i.val r + (if i.val < r then 1 else 0) ≤ min j.val r := by
      have : i.val < j.val := hij
      split_ifs <;> omega
    have hlen_pos : 1 ≤ q + (if i.val < r then 1 else 0) := by split_ifs <;> omega
    have hsum : i.val * q + min i.val r + (q + if i.val < r then 1 else 0) ≤ j.val * q + min j.val r := by
      omega
    have hlt_add : a + i.val * q + min i.val r + (q + if i.val < r then 1 else 0) ≤
        a + j.val * q + min j.val r := by omega
    have hpos : 0 < a + i.val * q + min i.val r + (q + if i.val < r then 1 else 0) :=
      Nat.lt_of_lt_of_le hlen_pos (Nat.le_add_left _ _)
    exact Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) hlt_add

/-- Conditional composition theorem (Section 3):
given an extraction theorem producing `s` `MarkedSystem`s avoiding successive
transition lists with `∑ r_j ≥ lam - ε`, the Slicing Lemma implies `TransferStatement Ps`. -/
theorem transfer_of_extraction
    (Ps : List FinPoset) (hne : Ps ≠ []) (hpos : ∀ P ∈ Ps, 0 < P.n)
    (hextract :
      ∀ (seq : ℕ → ℕ) (l u : ℕ → ℕ) (F : ∀ k, Finset (Finset (Fin (seq k)))) (lam : ℝ),
        Filter.Tendsto seq Filter.atTop Filter.atTop →
        Filter.Tendsto l Filter.atTop Filter.atTop →
        Filter.Tendsto (fun k => seq k - u k) Filter.atTop Filter.atTop →
        (∀ k, AvoidsList Ps (F k)) →
        (∀ k, ∀ X ∈ F k, l k ≤ X.card ∧ X.card ≤ u k) →
        Filter.Tendsto (fun k => lubellMass (seq k) (F k)) Filter.atTop (nhds lam) →
        0 < lam →
        ∀ ε > 0,
        ∃ (s : ℕ) (sys : Fin s → MarkedSystem)
          (S : Fin (s + 1) → ∀ P : FinPoset, Finset (Finset (Fin P.n))),
          0 < s ∧
          (∀ P ∈ Ps, (∅ : Finset (Fin P.n)) ∈ S 0 P) ∧
          (∀ P ∈ Ps, (Finset.univ : Finset (Fin P.n)) ∉ S ⟨s, Nat.lt_succ_self s⟩ P) ∧
          (∀ j : Fin s, (sys j).Qs = transitionList Ps (S j.castSucc) (S j.succ)) ∧
          lam - ε ≤ ∑ j : Fin s, (sys j).r) :
    TransferStatement Ps := by
  intro seq l u F lam hseq hl hu hFav hFrk hFlub a b c₁ c₂ hc₁ hc hwin ε hε
  by_cases hlam0 : lam ≤ 0
  · filter_upwards with m
    have := maxLubellInInterval_nonneg m Ps hpos (a m) (b m)
    linarith
  · push Not at hlam0
    obtain ⟨s, sys, S, hs_pos, hS0, hSs, hQeq, hsum_r⟩ :=
      hextract seq l u F lam hseq hl hu hFav hFrk hFlub hlam0 (ε / 2) (by linarith)
    have hs_r : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
    -- Split [a m, b m] into s equal subintervals of lengths Θ(√m).
    let aj (j : Fin s) (m : ℕ) : ℕ := (splitInterval (a m) (b m) s j).1
    let bj (j : Fin s) (m : ℕ) : ℕ := (splitInterval (a m) (b m) s j).2
    have hD_ge_s : ∀ᶠ m : ℕ in Filter.atTop, (s : ℝ) * 2 ≤ c₁ * Real.sqrt m := by
      have hlim : Filter.Tendsto (fun m : ℕ => c₁ * Real.sqrt m) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hc₁
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      exact hlim.eventually_ge_atTop ((s : ℝ) * 2)
    have hsub_win : ∀ j : Fin s,
        ∀ᶠ m : ℕ in Filter.atTop,
          aj j m ≤ bj j m ∧ bj j m ≤ m ∧
          (c₁ / (2 * s)) * Real.sqrt m ≤ ((bj j m - aj j m + 1 : ℕ) : ℝ) ∧
          ((bj j m - aj j m + 1 : ℕ) : ℝ) ≤ (c₂ / s + 1) * Real.sqrt m := by
      intro j
      filter_upwards [Filter.eventually_ge_atTop 1, hwin, hD_ge_s] with m hm ⟨hab, hbm, hlo, hhi⟩ hDs
      have hlo' : c₁ * Real.sqrt m ≤ ((b m - a m + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hab, Nat.cast_one]; exact hlo
      have hhi' : ((b m - a m + 1 : ℕ) : ℝ) ≤ c₂ * Real.sqrt m := by
        rw [Nat.cast_add, Nat.cast_sub hab, Nat.cast_one]; exact hhi
      have hDr : (s : ℝ) * 2 ≤ ((b m - a m + 1 : ℕ) : ℝ) := hDs.trans hlo'
      have hDnat : 2 * s ≤ b m - a m + 1 := by
        have h1 : ((2 * s : ℕ) : ℝ) = (s : ℝ) * 2 := by push_cast; ring
        exact Nat.cast_le.mp (h1.trans_le hDr)
      have hsp := (splitInterval_props hab hs_pos (by omega)).1 j
      have hq_lo : (c₁ / (2 * s)) * Real.sqrt m ≤ (((b m - a m + 1) / s : ℕ) : ℝ) := by
        have hdiv : ((b m - a m + 1 : ℕ) : ℝ) < (s : ℝ) * ((((b m - a m + 1) / s : ℕ) : ℝ) + 1) := by
          have := Nat.div_add_mod (b m - a m + 1) s
          have := Nat.mod_lt (b m - a m + 1) hs_pos
          have : b m - a m + 1 < s * ((b m - a m + 1) / s + 1) := by nlinarith
          exact_mod_cast this
        have hq_ge1 : (1 : ℝ) ≤ (((b m - a m + 1) / s : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_pos (by omega) hs_pos)
        have hsq : c₁ * Real.sqrt m ≤ 2 * (s : ℝ) * (((b m - a m + 1) / s : ℕ) : ℝ) := by nlinarith
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      have hq_hi : (((b m - a m + 1) / s + 1 : ℕ) : ℝ) ≤ (c₂ / s + 1) * Real.sqrt m := by
        have hdiv : (s : ℝ) * (((b m - a m + 1) / s : ℕ) : ℝ) ≤ ((b m - a m + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_div_le (b m - a m + 1) s
        have h1 : (((b m - a m + 1) / s : ℕ) : ℝ) ≤ (c₂ / s) * Real.sqrt m := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hs_r]; linarith
        have hsr : (1 : ℝ) ≤ Real.sqrt m := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt m := Real.sqrt_le_sqrt this
        push_cast; linarith
      refine ⟨hsp.2.1, hsp.2.2.1.trans hbm, ?_, ?_⟩
      · exact hq_lo.trans (by exact_mod_cast hsp.2.2.2.1)
      · exact (by exact_mod_cast hsp.2.2.2.2 : ((bj j m - aj j m + 1 : ℕ) : ℝ) ≤ _).trans hq_hi
    have hsl : ∀ j : Fin s,
        ∀ᶠ m : ℕ in Filter.atTop,
          (sys j).r - ε / (2 * s) ≤ maxLubellInInterval m (sys j).Qs (aj j m) (bj j m) :=
      fun j => slicing_lemma (sys j) (aj j) (bj j) (c₁ / (2 * s)) (c₂ / s + 1)
        (by positivity) (by
          have : c₁ / (2 * s) ≤ c₂ / s := by
            rw [div_le_div_iff₀ (by positivity) hs_r]; nlinarith
          linarith)
        (hsub_win j) (ε / (2 * s)) (by positivity)
    have hev_all : ∀ᶠ m : ℕ in Filter.atTop,
        ∀ j : Fin s, (sys j).r - ε / (2 * s) ≤ maxLubellInInterval m (sys j).Qs (aj j m) (bj j m) :=
      Filter.eventually_all.mpr hsl
    filter_upwards [hwin, hD_ge_s, hev_all] with m ⟨hab, _, hlo, _⟩ hDs hall
    have hDnat : s ≤ b m - a m + 1 := by
      have hlo' : c₁ * Real.sqrt m ≤ ((b m - a m + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hab, Nat.cast_one]; exact hlo
      have : (s : ℝ) ≤ ((b m - a m + 1 : ℕ) : ℝ) := by linarith
      exact Nat.cast_le.mp this
    have hsp := splitInterval_props hab hs_pos hDnat
    -- Take maximizing `sys j`.Qs-free families `G j` on `[aj j m, bj j m]`.
    choose G hGav hGrk hGlub using fun j : Fin s =>
      exists_maxLubellInInterval m (sys j).Qs (sys j).Qs_pos (aj j m) (bj j m)
    -- Union is pairwise disjoint and forward-ordered, hence `Ps`-free by (4)!
    have hdisj : ∀ i j : Fin s, i ≠ j → Disjoint (G i) (G j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro X hXi hXj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h1 := (hGrk i X hXi).2
        have h2 := (hGrk j X hXj).1
        have h3 := hsp.2 i j hlt
        change (splitInterval (a m) (b m) s i).2 < (splitInterval (a m) (b m) s j).1 at h3
        change X.card ≤ (splitInterval (a m) (b m) s i).2 at h1
        change (splitInterval (a m) (b m) s j).1 ≤ X.card at h2
        omega
      · have h1 := (hGrk j X hXj).2
        have h2 := (hGrk i X hXi).1
        have h3 := hsp.2 j i hgt
        change (splitInterval (a m) (b m) s j).2 < (splitInterval (a m) (b m) s i).1 at h3
        change X.card ≤ (splitInterval (a m) (b m) s j).2 at h1
        change (splitInterval (a m) (b m) s i).1 ≤ X.card at h2
        omega
    have hforward : ∀ (i j : Fin s) (X Y : Finset (Fin m)),
        X ∈ G i → Y ∈ G j → X ⊂ Y → i ≤ j := by
      intro i j X Y hXi hYj hss
      by_contra hnot; push Not at hnot
      have h1 := (hGrk j Y hYj).2
      have h2 := (hGrk i X hXi).1
      have h3 := hsp.2 j i hnot
      have hlt := Finset.card_lt_card hss
      change (splitInterval (a m) (b m) s j).2 < (splitInterval (a m) (b m) s i).1 at h3
      change Y.card ≤ (splitInterval (a m) (b m) s j).2 at h1
      change (splitInterval (a m) (b m) s i).1 ≤ X.card at h2
      omega
    have hunion_av : AvoidsList Ps (Finset.univ.biUnion G) := by
      intro P hP
      refine avoids_of_concat_transitions P s (fun k => S k P) G (hS0 P hP) (hSs P hP)
        hdisj hforward (fun j => ?_)
      have htr := avoidsTransition_of_avoidsList Ps (S j.castSucc) (S j.succ) (G j)
        (hQeq j ▸ hGav j)
      exact htr P hP
    have hunion_rk : ∀ X ∈ Finset.univ.biUnion G, a m ≤ X.card ∧ X.card ≤ b m := by
      intro X hX
      obtain ⟨j, _, hXj⟩ := Finset.mem_biUnion.mp hX
      have hj := hsp.1 j
      have hr := hGrk j X hXj
      exact ⟨hj.1.trans hr.1, hr.2.trans hj.2.2.1⟩
    have hunion_lub : lubellMass m (Finset.univ.biUnion G) = ∑ j : Fin s, lubellMass m (G j) := by
      unfold lubellMass
      exact Finset.sum_biUnion (fun i _ j _ hne => hdisj i j hne)
    calc lam - ε
        = (lam - ε / 2) - ε / 2 := by ring
      _ ≤ (∑ j : Fin s, (sys j).r) - ε / 2 := by linarith
      _ = ∑ j : Fin s, ((sys j).r - ε / (2 * s)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          congr 1; field_simp [hs_r.ne']
      _ ≤ ∑ j : Fin s, maxLubellInInterval m (sys j).Qs (aj j m) (bj j m) :=
          Finset.sum_le_sum (fun j _ => hall j)
      _ = ∑ j : Fin s, lubellMass m (G j) := by simp_rw [hGlub]
      _ = lubellMass m (Finset.univ.biUnion G) := hunion_lub.symm
      _ ≤ maxLubellInInterval m Ps (a m) (b m) :=
          lubellMass_le_maxLubellInInterval hunion_av hunion_rk

/-- Conditional convergence theorem for lists of posets:
assuming the Section 1 extraction theorem, `La(n, Ps) / C(n, ⌊n/2⌋)` converges. -/
theorem weak_poset_convergence_list_of_extraction
    (Ps : List FinPoset) (hne : Ps ≠ []) (hpos : ∀ P ∈ Ps, 0 < P.n)
    (hextract :
      ∀ (seq : ℕ → ℕ) (l u : ℕ → ℕ) (F : ∀ k, Finset (Finset (Fin (seq k)))) (lam : ℝ),
        Filter.Tendsto seq Filter.atTop Filter.atTop →
        Filter.Tendsto l Filter.atTop Filter.atTop →
        Filter.Tendsto (fun k => seq k - u k) Filter.atTop Filter.atTop →
        (∀ k, AvoidsList Ps (F k)) →
        (∀ k, ∀ X ∈ F k, l k ≤ X.card ∧ X.card ≤ u k) →
        Filter.Tendsto (fun k => lubellMass (seq k) (F k)) Filter.atTop (nhds lam) →
        0 < lam →
        ∀ ε > 0,
        ∃ (s : ℕ) (sys : Fin s → MarkedSystem)
          (S : Fin (s + 1) → ∀ P : FinPoset, Finset (Finset (Fin P.n))),
          0 < s ∧
          (∀ P ∈ Ps, (∅ : Finset (Fin P.n)) ∈ S 0 P) ∧
          (∀ P ∈ Ps, (Finset.univ : Finset (Fin P.n)) ∉ S ⟨s, Nat.lt_succ_self s⟩ P) ∧
          (∀ j : Fin s, (sys j).Qs = transitionList Ps (S j.castSucc) (S j.succ)) ∧
          lam - ε ≤ ∑ j : Fin s, (sys j).r) :
    ∃ π : ℝ, Filter.Tendsto (fun n => (LaList n Ps : ℝ) / (centralBinom n : ℝ))
      Filter.atTop (nhds π) :=
  convergence_of_transfer Ps hne hpos (transfer_of_extraction Ps hne hpos hextract)

/-! ### Unconditional Main Theorems -/

/-- Full unconditional generalized theorem (`input/submission.md`):
for every fixed nonempty finite list `Ps` of nonempty finite posets,
`La(n, Ps) / C(n, ⌊n/2⌋)` converges as `n → ∞`. -/
theorem weak_poset_convergence_list
    (Ps : List FinPoset) (hne : Ps ≠ []) (hpos : ∀ P ∈ Ps, 0 < P.n) :
    ∃ π : ℝ, Filter.Tendsto (fun n => (LaList n Ps : ℝ) / (centralBinom n : ℝ))
      Filter.atTop (nhds π) :=
  weak_poset_convergence_list_of_extraction Ps hne hpos (extraction_theorem Ps hne hpos)

/-- Full unconditional single-poset theorem (`input/question.json`, `FinPoset` form):
for every fixed nonempty finite poset `P`,
`La(n, P) / C(n, ⌊n/2⌋)` converges as `n → ∞`. -/
theorem weak_poset_convergence
    (P : FinPoset) (hpos : 0 < P.n) :
    ∃ π : ℝ, Filter.Tendsto (fun n => (La n P : ℝ) / (centralBinom n : ℝ))
      Filter.atTop (nhds π) :=
  weak_poset_convergence_list [P] (List.cons_ne_nil _ _) (fun Q hQ => by
    rw [List.mem_singleton.mp hQ]; exact hpos)

/-- `La(n, α)` directly over an arbitrary finite `PartialOrder α`. -/
noncomputable def LaOrder (n : ℕ) (α : Type*) [PartialOrder α] : ℕ :=
  sSup {k : ℕ | ∃ F : Finset (Finset (Fin n)), ¬ HasWeakCopyOrder (α := α) F ∧ F.card = k}

lemma LaOrder_eq_La (n : ℕ) (α : Type*) [Fintype α] [PartialOrder α] :
    LaOrder n α = La n (finPosetOfPartialOrder α) := by
  unfold LaOrder La LaList
  congr 1; ext k
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨F, fun Q hQ => ?_, rfl⟩
    rw [List.mem_singleton.mp hQ]
    exact mt (hasWeakCopy_iff_order α F).mp hF
  · rintro ⟨F, hF, rfl⟩
    refine ⟨F, ?_, rfl⟩
    have hP := hF (finPosetOfPartialOrder α) (List.mem_singleton_self _)
    exact mt (hasWeakCopy_iff_order α F).mpr hP

/-- Full unconditional single-poset theorem (`input/question.json`, `PartialOrder` form):
for every fixed nonempty finite partial order `(α, ≤)`,
`La(n, α) / C(n, ⌊n/2⌋)` converges as `n → ∞`. -/
theorem weak_poset_convergence_order
    (α : Type*) [Fintype α] [Nonempty α] [PartialOrder α] :
    ∃ π : ℝ, Filter.Tendsto (fun n => (LaOrder n α : ℝ) / (centralBinom n : ℝ))
      Filter.atTop (nhds π) := by
  have heq : (fun n => (LaOrder n α : ℝ) / (centralBinom n : ℝ)) =
      (fun n => (La n (finPosetOfPartialOrder α) : ℝ) / (centralBinom n : ℝ)) :=
    funext fun n => by rw [LaOrder_eq_La]
  rw [heq]
  exact weak_poset_convergence (finPosetOfPartialOrder α) Fintype.card_pos

end PosetConvergence
