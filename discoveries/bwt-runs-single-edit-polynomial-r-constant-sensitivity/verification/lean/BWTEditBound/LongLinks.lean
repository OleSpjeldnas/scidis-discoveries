import BWTEditBound.ShortLinks
import BWTEditBound.Separation
import BWTEditBound.Periodicity
import BWTEditBound.Shifts

namespace BWTEditBound

section LongLinksHelpers

private lemma listPow_getElem {α : Type*} (w : List α) (hw : 0 < w.length) :
    ∀ (i j : ℕ) (hj : j < (listPow w i).length),
      (listPow w i)[j] = w[j % w.length]'(Nat.mod_lt _ hw) := by
  intro i
  induction i with
  | zero => intro j hj; simp [listPow] at hj
  | succ i ih =>
    intro j hj
    have hlen : (listPow w (i + 1)).length = (listPow w i).length + w.length := by
      simp [listPow_length]; ring
    by_cases hlt : j < (listPow w i).length
    · have h1 : (listPow w (i + 1))[j] = (listPow w i)[j] := by
        simp only [listPow]
        exact List.getElem_append_left hlt
      rw [h1, ih j hlt]
    · have hge : (listPow w i).length ≤ j := Nat.le_of_not_lt hlt
      have hsub : j - (listPow w i).length < w.length := by omega
      have h1 : (listPow w (i + 1))[j] = w[j - (listPow w i).length]'hsub := by
        simp only [listPow]
        exact List.getElem_append_right hge
      rw [h1]
      congr 1
      have hmod : j % w.length = j - (listPow w i).length := by
        have hlen_i : (listPow w i).length = i * w.length := listPow_length w i
        have hjm : j = (j - (listPow w i).length) + i * w.length := by omega
        calc j % w.length
            = ((j - (listPow w i).length) + i * w.length) % w.length := by rw [← hjm]
          _ = (j - (listPow w i).length) % w.length := Nat.add_mul_mod_self_right _ _ _
          _ = j - (listPow w i).length := Nat.mod_eq_of_lt hsub
      exact hmod.symm

private lemma adjPairs_unique_switch_of_pairwise {α : Type*} (L : List α) (p : α → Bool)
    (hpw : L.Pairwise (fun x y => p x = true → p y = true))
    {a₁ b₁ a₂ b₂ : α}
    (h₁ : (a₁, b₁) ∈ adjPairs L) (h₂ : (a₂, b₂) ∈ adjPairs L)
    (hp₁ : p a₁ = false ∧ p b₁ = true) (hp₂ : p a₂ = false ∧ p b₂ = true) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction L with
  | nil => simp [adjPairs] at h₁
  | cons x xs ih =>
    cases xs with
    | nil => simp [adjPairs] at h₁
    | cons y ys =>
      have hpw_tail : (y :: ys).Pairwise (fun x y => p x = true → p y = true) :=
        (List.pairwise_cons.mp hpw).2
      simp only [adjPairs, List.mem_cons] at h₁ h₂
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · rcases Prod.mk.inj h₁ with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h₂ with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · rcases Prod.mk.inj h₁ with ⟨rfl, rfl⟩
        rcases List.mem_cons.mp (mem_adjPairs_mem_left h₂) with rfl | hm
        · rw [hp₁.2] at hp₂; exact absurd hp₂.1 (by decide)
        · have := (List.pairwise_cons.mp hpw_tail).1 a₂ hm hp₁.2
          rw [this] at hp₂; exact absurd hp₂.1 (by decide)
      · rcases Prod.mk.inj h₂ with ⟨rfl, rfl⟩
        rcases List.mem_cons.mp (mem_adjPairs_mem_left h₁) with rfl | hm
        · rw [hp₂.2] at hp₁; exact absurd hp₁.1 (by decide)
        · have := (List.pairwise_cons.mp hpw_tail).1 a₁ hm hp₂.2
          rw [this] at hp₁; exact absurd hp₁.1 (by decide)
      · exact ih hpw_tail h₁ h₂

private lemma pairwise_rel_of_mem_adjPairs {α : Type*} {R : α → α → Prop}
    {L : List α} (hpw : L.Pairwise R) {a b : α} (h : (a, b) ∈ adjPairs L) : R a b := by
  induction L with
  | nil => simp [adjPairs] at h
  | cons x xs ih =>
    cases xs with
    | nil => simp [adjPairs] at h
    | cons y ys =>
      simp only [adjPairs, List.mem_cons] at h
      rcases h with heq | htail
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact (List.pairwise_cons.mp hpw).1 _ (List.mem_cons_self ..)
      · exact ih (List.pairwise_cons.mp hpw).2 htail

/-- Least exponent k with d ≤ B ^ k. -/
noncomputable def expOf (B d : ℕ) : ℕ :=
  if d ≤ 1 then 0 else Nat.log B (d - 1) + 1

lemma le_pow_expOf {B d : ℕ} (hB : 2 ≤ B) : d ≤ B ^ expOf B d := by
  unfold expOf
  by_cases h : d ≤ 1
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hlt : d - 1 < B ^ (Nat.log B (d - 1) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) (d - 1)
    omega

lemma pow_expOf_le_mul {B d : ℕ} (hB : 2 ≤ B) (hd : 1 ≤ d) : B ^ expOf B d ≤ B * d := by
  unfold expOf
  by_cases h : d ≤ 1
  · simp only [h, ↓reduceIte, pow_zero]
    nlinarith
  · simp only [h, ↓reduceIte, pow_succ]
    have hle : B ^ Nat.log B (d - 1) ≤ d - 1 := Nat.pow_log_le_self B (by omega)
    calc B ^ Nat.log B (d - 1) * B ≤ (d - 1) * B := Nat.mul_le_mul_right B hle
      _ ≤ B * d := by rw [mul_comm]; exact Nat.mul_le_mul_left B (by omega)

lemma expOf_lt_L {B d n : ℕ} (hB : 2 ≤ B) (hd : 1 ≤ d) (hBd : B * d ≤ n) :
    expOf B d < 1 + Nat.log B n := by
  have h1 : B ^ expOf B d ≤ n := le_trans (pow_expOf_le_mul hB hd) hBd
  have h2 : expOf B d ≤ Nat.log B n := Nat.le_log_of_pow_le (by omega) h1
  omega

/-- At most two exponents k satisfy Λ < 4 * B ^ k and B ^ k ≤ B * Λ when B ≥ 4. -/
lemma card_allowedK_le_two {B L Λ : ℕ} (hB : 4 ≤ B) :
    ((Finset.range L).filter (fun k => Λ < 4 * B ^ k ∧ B ^ k ≤ B * Λ)).card ≤ 2 := by
  set F := (Finset.range L).filter (fun k => Λ < 4 * B ^ k ∧ B ^ k ≤ B * Λ)
  by_cases hne : F.Nonempty
  · let k0 := F.min' hne
    have hk0 : k0 ∈ F := Finset.min'_mem F hne
    have hk0_spec := (Finset.mem_filter.mp hk0).2
    have hsub : F ⊆ {k0, k0 + 1} := by
      intro k hk
      have hge : k0 ≤ k := Finset.min'_le F k hk
      have hk_spec := (Finset.mem_filter.mp hk).2
      have hle : k ≤ k0 + 1 := by
        by_contra hgt
        have h2 : k0 + 2 ≤ k := by omega
        have hpow : B ^ (k0 + 2) ≤ B ^ k := Nat.pow_le_pow_right (by omega) h2
        have hB2 : 4 * B ≤ B ^ 2 := by nlinarith
        have hbig : B * Λ < B ^ (k0 + 2) := by
          calc B * Λ < B * (4 * B ^ k0) := Nat.mul_lt_mul_of_pos_left hk0_spec.1 (by omega)
            _ = (4 * B) * B ^ k0 := by ring
            _ ≤ B ^ 2 * B ^ k0 := Nat.mul_le_mul_right _ hB2
            _ = B ^ (k0 + 2) := by ring
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _ |>.trans (by simp))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Symmetric version of separation_filter_mem allowing d large and e small. -/
private lemma separation_filter_mem_any {α : Type*} [LinearOrder α] (S : Setup α)
    {H : ℕ} {ℒ ℳ : Finset ℕ} {d e : ℕ}
    (hsub : ℒ ⊆ ℳ) (hd : d ∈ ℒ) (he : e ∈ ℒ)
    (hdS : Setup.isSmall H d) (heL : Setup.isLarge H e)
    (hadj : (d, e) ∈ adjPairs (S.sortByKey ℳ) ∨ (e, d) ∈ adjPairs (S.sortByKey ℳ)) :
    (d, e) ∈ (S.slChanges H ℒ).image Setup.normPair := by
  have hnorm : Setup.normPair (d, e) = (d, e) := by
    have : d ≤ e := by dsimp [Setup.isSmall, Setup.isLarge] at hdS heL; omega
    simp [Setup.normPair, this]
  rcases hadj with h | h
  · exact Finset.mem_image.mpr ⟨(d, e), S.separation_filter_mem h hsub hd he hdS heL, hnorm⟩
  · have hfilt : S.sortByKey (ℒ.filter (Setup.keepSL H)) =
        (S.sortByKey ℳ).filter (fun x => decide (x ∈ ℒ ∧ Setup.keepSL H x)) := by
      rw [S.sortByKey_filter ℳ (fun x => x ∈ ℒ ∧ Setup.keepSL H x)]
      congr 1; ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hx, hk⟩ => ⟨hsub hx, hx, hk⟩, fun ⟨_, hx, hk⟩ => ⟨hx, hk⟩⟩
    have hmem : (e, d) ∈ S.slChanges H ℒ := by
      rw [Setup.slChanges, Finset.mem_filter, List.mem_toFinset]
      refine ⟨?_, Or.inr ⟨heL, hdS⟩⟩
      rw [hfilt]
      exact adjPairs_filter_of_mem (fun x => decide (x ∈ ℒ ∧ Setup.keepSL H x)) h
        (by simp [he, Setup.keepSL, heL]) (by simp [hd, Setup.keepSL, hdS])
    have hnorm' : Setup.normPair (e, d) = (d, e) := by
      by_cases hle : e ≤ d
      · have heq : d = e := by dsimp [Setup.isSmall, Setup.isLarge] at hdS heL; omega
        subst heq; simp [Setup.normPair]
      · simp [Setup.normPair, hle]
    exact Finset.mem_image.mpr ⟨(e, d), hmem, hnorm'⟩

/-- A function on range N with at most one step where it changes takes ≤ 2 values. -/
private lemma card_image_range_le_two_of_one_step {β : Type*} [DecidableEq β]
    {N : ℕ} (f : ℕ → β)
    (huniq : ∀ i₁ i₂, i₁ + 1 < N → i₂ + 1 < N → f i₁ ≠ f (i₁ + 1) → f i₂ ≠ f (i₂ + 1) → i₁ = i₂) :
    ((Finset.range N).image f).card ≤ 2 := by
  by_cases hch : ∃ i, i + 1 < N ∧ f i ≠ f (i + 1)
  · rcases hch with ⟨i0, hi0, hne0⟩
    have hleft : ∀ i, i ≤ i0 → f i = f 0 := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        have hstep : f i = f (i + 1) := by
          by_contra hne
          have := huniq i i0 (by omega) hi0 hne hne0
          omega
        rw [← hstep, ih (by omega)]
    have hright : ∀ i, i0 + 1 ≤ i → i < N → f i = f (i0 + 1) := by
      intro i hge hlt
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases heq : i = i0
        · rw [heq]
        · have hstep : f i = f (i + 1) := by
            by_contra hne
            have := huniq i i0 (by omega) hi0 hne hne0
            omega
          rw [← hstep, ih (by omega) (by omega)]
    have hsub : (Finset.range N).image f ⊆ {f 0, f (i0 + 1)} := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      have hiN : i < N := Finset.mem_range.mp hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hle : i ≤ i0
      · left; exact hleft i hle
      · right; exact hright i (by omega) hiN
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _ |>.trans (by simp))
  · push Not at hch
    by_cases hN : N = 0
    · simp [hN]
    · have hconst : ∀ i, i < N → f i = f 0 := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ih => intro hi; rw [← hch i hi, ih (by omega)]
      have hsub : (Finset.range N).image f ⊆ {f 0} := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        exact Finset.mem_singleton.mpr (hconst i (Finset.mem_range.mp hi))
      exact le_trans (Finset.card_le_card hsub) (by simp)

end LongLinksHelpers

namespace Setup

variable {α : Type*} [LinearOrder α] (S : Setup α)

/-- Existence of a mismatch index between oldKey l and Z (runId l). -/
private def hasDiff (l : Fin S.n) : Prop :=
  ∃ t, S.oldKey l t ≠ S.Z (S.runId l) t

/-- LCP length Λ_l when oldKey l ≠ Z (runId l). -/
private noncomputable def lcpOf (l : Fin S.n) (h : S.hasDiff l) : ℕ :=
  by classical exact Nat.find h

private lemma lcpOf_ne (l : Fin S.n) (h : S.hasDiff l) :
    S.oldKey l (S.lcpOf l h) ≠ S.Z (S.runId l) (S.lcpOf l h) := by
  classical exact Nat.find_spec h

/-- Equation (5.1): every mismatch in slot l has length ≤ Λ_l. -/
private lemma mismatch_le_lcpOf {l : Fin S.n} (h : S.hasDiff l)
    {x : ℕ} (hxm : S.isMismatch x) (hxl : S.slot x = l) :
    x ≤ S.lcpOf l h := by
  by_contra hlt
  push Not at hlt
  have hxm_m : x ≤ S.m := le_of_lt (S.mem_dom_iff.mp hxm.1).2
  have hlen : S.lcpOf l h < (S.s x).length := by rw [S.s_length hxm_m]; exact hlt
  have h1 : S.oldKey l (S.lcpOf l h) = (S.s x)[S.lcpOf l h]'hlen := by
    have := S.eq_1_0 hxm.1
    rw [hxl] at this
    exact this (S.lcpOf l h) hlen
  have h2 : S.Z (S.runId l) (S.lcpOf l h) = (S.s x)[S.lcpOf l h]'hlen := by
    have := S.eq_1a_Z hxm
    rw [hxl] at this
    exact this (S.lcpOf l h) hlen
  exact S.lcpOf_ne l h (h1.trans h2.symm)

open Classical in
/-- The Claim in Lemma 5: mismatches in 𝒟 occupy at most 3 slots. -/
private lemma claim_D_mismatches_le_three {R H : ℕ} (hH : 1 ≤ H) (h4H : 4 * H ≤ S.n)
    (Q : List α) (hQ_len : Q.length = 4 * H) :
    ((((S.runDom R).filter (fun x => x ≤ H ∧ inCyl Q (S.k x))).filter S.isMismatch).image S.slot).card ≤ 3 := by
  classical
  set 𝒟 := (S.runDom R).filter (fun x => x ≤ H ∧ inCyl Q (S.k x))
  by_cases hcard : 𝒟.card ≤ 1
  · calc ((𝒟.filter S.isMismatch).image S.slot).card
        ≤ (𝒟.filter S.isMismatch).card := Finset.card_image_le
      _ ≤ 𝒟.card := Finset.card_filter_le _ _
      _ ≤ 1 := hcard
      _ ≤ 3 := by omega
  have h2 : 2 ≤ 𝒟.card := by omega
  have hne1 : 𝒟.Nonempty := Finset.card_pos.mp (by omega)
  let a := 𝒟.min' hne1
  have ha_mem : a ∈ 𝒟 := Finset.min'_mem 𝒟 hne1
  have hne2 : (𝒟.erase a).Nonempty := by
    have : (𝒟.erase a).card = 𝒟.card - 1 := Finset.card_erase_of_mem ha_mem
    exact Finset.card_pos.mp (by omega)
  let b := (𝒟.erase a).min' hne2
  have hb_er : b ∈ 𝒟.erase a := Finset.min'_mem (𝒟.erase a) hne2
  have hb_mem : b ∈ 𝒟 := (Finset.mem_erase.mp hb_er).2
  have hab_ne : b ≠ a := (Finset.mem_erase.mp hb_er).1
  have hab_lt : a < b := lt_of_le_of_ne (Finset.min'_le 𝒟 b hb_mem) hab_ne.symm
  let p := b - a
  have hp_pos : 0 < p := by omega
  have hap_eq : a + p = b := by omega
  have h𝒟_prop : ∀ x ∈ 𝒟, x ∈ S.dom ∧ S.runId (S.slot x) = R ∧ x ≤ H ∧ inCyl Q (S.k x) := by
    intro x hx
    have hx1 := Finset.mem_filter.mp hx
    have hx2 := Finset.mem_filter.mp hx1.1
    exact ⟨hx2.1, hx2.2, hx1.2.1, hx1.2.2⟩
  have ha_p := h𝒟_prop a ha_mem
  have hb_p := h𝒟_prop b hb_mem
  have ha_dom := S.mem_dom_iff.mp ha_p.1
  have hb_dom := S.mem_dom_iff.mp hb_p.1
  have ha_m : a ≤ S.m := le_of_lt ha_dom.2
  have hp_le_H : p < H := by omega
  -- For every x ∈ 𝒟 and i < 4H - x, Q[x + i] = X i
  have hQ_eq_X : ∀ x ∈ 𝒟, ∀ i (hi : x + i < 4 * H), Q[x + i]'(by omega) = S.X i := by
    intro x hx i hi
    have hxp := h𝒟_prop x hx
    have hxm : x ≤ S.m := le_of_lt (S.mem_dom_iff.mp hxp.1).2
    have h1 : S.k x (x + i) = Q[x + i]'(by omega) := hxp.2.2.2 (x + i) (by omega)
    have h2 : S.k x (x + i) = S.X i := by
      have hge : (S.s x).length ≤ x + i := by rw [S.s_length hxm]; omega
      simp only [Setup.k, prepend_apply_ge _ _ hge, S.s_length hxm, Nat.add_sub_cancel_left]
    exact h1.symm.trans h2
  -- X[0 : 4H - a] has period p
  let Xpre : List α := List.ofFn (fun i : Fin (4 * H - a) => S.X i)
  have hXpre_len : Xpre.length = 4 * H - a := by simp [Xpre]
  have hXpre_per : HasPeriod Xpre p := by
    refine ⟨hp_pos, fun i hi => ?_⟩
    have hi' : i + p < 4 * H - a := by omega
    simp only [Xpre, List.getElem_ofFn]
    have h1 : Q[a + (i + p)]'(by omega) = S.X (i + p) := hQ_eq_X a ha_mem (i + p) (by omega)
    have h2 : Q[b + i]'(by omega) = S.X i := hQ_eq_X b hb_mem i (by omega)
    rw [← h1, ← h2]
    congr 1; omega
  -- Define A = (X[0:p])^∞
  let P0 : List α := List.ofFn (fun i : Fin p => S.X i)
  have hP0_len : P0.length = p := by simp [P0]
  let A : ωWord α := repeatInf P0 (by omega)
  have hA_per_p : InfHasPeriod A p := by
    refine ⟨hp_pos, fun i => ?_⟩
    simp only [A, repeatInf_apply, hP0_len, Nat.add_mod_right]
  have hX_eq_A : ∀ i, i < 4 * H - a → S.X i = A i := by
    intro i hi
    have h1 : Xpre[i]'(by omega) = Xpre[i % p]'(by have := Nat.mod_lt i hp_pos; omega) :=
      HasPeriod_getElem_eq_of_mod_eq hXpre_per (by omega) (by have := Nat.mod_lt i hp_pos; omega) (by rw [Nat.mod_mod])
    have h2 : S.X i = S.X (i % p) := by simpa [Xpre] using h1
    rw [h2]
    simp only [A, repeatInf_apply, hP0_len, P0, List.getElem_ofFn]
  -- Every shift x - a for x ∈ 𝒟 preserves A
  have hshift_A : ∀ x ∈ 𝒟, x ≠ a → InfHasPeriod A (x - a) := by
    intro x hx hne
    have hxp := h𝒟_prop x hx
    have hax : a < x := lt_of_le_of_ne (Finset.min'_le 𝒟 x hx) hne.symm
    refine ⟨by omega, fun i => ?_⟩
    set j := i % p
    have hj_lt : j < p := Nat.mod_lt i hp_pos
    have hA_i : A i = A j := by
      simp only [A, repeatInf_apply, hP0_len, j, Nat.mod_mod]
    have hA_ix : A (i + (x - a)) = A (j + (x - a)) := by
      have hdiv : i = j + (i / p) * p := by
        have h := Nat.div_add_mod i p; dsimp only [j]; rw [Nat.mul_comm] at h; omega
      have : i + (x - a) = (j + (x - a)) + (i / p) * p := by omega
      rw [this]
      exact InfHasPeriod_add_mul hA_per_p (i / p) (j + (x - a))
    rw [hA_ix, hA_i]
    have h1 : j + (x - a) < 4 * H - a := by omega
    have h2 : j < 4 * H - a := by omega
    rw [← hX_eq_A (j + (x - a)) h1, ← hX_eq_A j h2]
    have hq1 : Q[a + (j + (x - a))]'(by omega) = S.X (j + (x - a)) :=
      hQ_eq_X a ha_mem (j + (x - a)) (by omega)
    have hq2 : Q[x + j]'(by omega) = S.X j := hQ_eq_X x hx j (by omega)
    rw [← hq1, ← hq2]
    congr 1; omega
  -- Least period q of A
  have hex_per : ∃ r, InfHasPeriod A r := ⟨p, hA_per_p⟩
  let q := Nat.find hex_per
  have hq_per : InfHasPeriod A q := Nat.find_spec hex_per
  have hq_min : ∀ r, InfHasPeriod A r → q ≤ r := fun r hr => Nat.find_min' hex_per hr
  have hq_pos : 0 < q := hq_per.1
  have hq_le_p : q ≤ p := hq_min p hA_per_p
  have hq_dvd : ∀ x ∈ 𝒟, q ∣ x - a := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa; simp
    · exact infLeastPeriod_dvd hq_per hq_min (hshift_A x hx hxa)
  -- g = max 𝒟 = a + N * q with N ≥ 1
  let g := 𝒟.max' hne1
  have hg_mem : g ∈ 𝒟 := Finset.max'_mem 𝒟 hne1
  have hg_p := h𝒟_prop g hg_mem
  have hg_dom := S.mem_dom_iff.mp hg_p.1
  have hg_m : g ≤ S.m := le_of_lt hg_dom.2
  have hb_le_g : b ≤ g := Finset.le_max' 𝒟 b hb_mem
  have ha_lt_g : a < g := lt_of_lt_of_le hab_lt hb_le_g
  rcases hq_dvd g hg_mem with ⟨N, hN_eq⟩
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0] at hN_eq; omega
  have hg_eq : g = a + N * q := by
    have : N * q = q * N := Nat.mul_comm N q
    omega
  -- P = A[0:q]
  let P : List α := List.ofFn (fun i : Fin q => A i)
  have hP_len : P.length = q := by simp [P]
  have hA_eq_P : ∀ i, A i = P[i % q]'(by rw [hP_len]; exact Nat.mod_lt _ hq_pos) := by
    intro i
    simp only [P, List.getElem_ofFn]
    exact InfHasPeriod_mod hq_per i
  -- s_g = s_a ++ listPow P N
  have hsg_eq : S.s g = S.s a ++ listPow P N := by
    apply List.ext_getElem
    · rw [S.s_length hg_m, List.length_append, S.s_length ha_m, listPow_length, hP_len]
      exact hg_eq
    · intro i h1 h2
      have hi_lt : i < g := by rw [← S.s_length hg_m]; exact h1
      by_cases hia : i < a
      · have hleft : (S.s a ++ listPow P N)[i]'h2 = (S.s a)[i]'(by rw [S.s_length ha_m]; exact hia) :=
          List.getElem_append_left (by rw [S.s_length ha_m]; exact hia)
        rw [hleft]
        have hkg : S.k g i = Q[i]'(by omega) := hg_p.2.2.2 i (by omega)
        have hka : S.k a i = Q[i]'(by omega) := ha_p.2.2.2 i (by omega)
        have hsg_i : S.k g i = (S.s g)[i]'h1 := by
          simp only [Setup.k, prepend, S.s_length hg_m, dite_eq_left hi_lt]
        have hsa_i : S.k a i = (S.s a)[i]'(by rw [S.s_length ha_m]; exact hia) := by
          simp only [Setup.k, prepend, S.s_length ha_m, dite_eq_left hia]
        rw [← hsg_i, ← hsa_i, hkg, hka]
      · have hge : a ≤ i := Nat.le_of_not_lt hia
        have hright : (S.s a ++ listPow P N)[i]'h2 =
            (listPow P N)[i - a]'(by rw [listPow_length, hP_len]; omega) := by
          rw [List.getElem_append_right (by rw [S.s_length ha_m]; omega)]
          simp only [S.s_length ha_m]
        rw [hright, listPow_getElem P (by rw [hP_len]; exact hq_pos) N (i - a)
          (by rw [listPow_length, hP_len]; omega)]
        have hkg : S.k g i = Q[i]'(by omega) := hg_p.2.2.2 i (by omega)
        have hsg_i : S.k g i = (S.s g)[i]'h1 := by
          simp only [Setup.k, prepend, S.s_length hg_m, dite_eq_left hi_lt]
        have hq_x : Q[a + (i - a)]'(by omega) = S.X (i - a) :=
          hQ_eq_X a ha_mem (i - a) (by omega)
        rw [← hsg_i, hkg]
        calc Q[i]'(by omega) = Q[a + (i - a)]'(by omega) := by congr 1; omega
          _ = S.X (i - a) := hq_x
          _ = A (i - a) := hX_eq_A (i - a) (by omega)
          _ = P[(i - a) % q]'(by rw [hP_len]; exact Nat.mod_lt _ hq_pos) := hA_eq_P (i - a)
          _ = P[(i - a) % P.length]'(Nat.mod_lt _ (by rw [hP_len]; exact hq_pos)) := by
              congr 1; simp [hP_len]
  -- s_g has period N * q
  have hsg_per_Nq : HasPeriod (S.s g) (N * q) := by
    have hsuf : S.s a <:+ S.s g := S.s_suffix_of_le (le_of_lt ha_lt_g) hg_m
    have hrev_eq : (S.s g).reverse = (listPow P N).reverse ++ (S.s a).reverse := by
      rw [hsg_eq, List.reverse_append]
    have hrev_pref : (S.s a).reverse <+: (S.s g).reverse := by rcases hsuf with ⟨t, ht⟩; exact ⟨t.reverse, by rw [← ht, List.reverse_append]⟩
    have hlen_u : (listPow P N).reverse.length = N * q := by
      rw [List.length_reverse, listPow_length, hP_len]
    have hrev_per : HasPeriod (S.s g).reverse (N * q) := by
      rw [← hlen_u]
      exact HasPeriod_of_append_prefix hrev_eq (by rw [hlen_u]; exact Nat.mul_pos hN_pos hq_pos) hrev_pref
    exact hasPeriod_reverse_iff.mp hrev_per
  -- Key characterization: ∀ i < g, (S.s g)[i] = P[(i + a * q - a) % q]
  have hsg_char : ∀ i (hi : i < g),
      (S.s g)[i]'(by rw [S.s_length hg_m]; exact hi) =
      P[(i + a * q - a) % q]'(by rw [hP_len]; exact Nat.mod_lt _ hq_pos) := by
    have haux : ∀ d i (hi : i < g), g - i ≤ d →
        (S.s g)[i]'(by rw [S.s_length hg_m]; exact hi) =
        P[(i + a * q - a) % q]'(by rw [hP_len]; exact Nat.mod_lt _ hq_pos) := by
      intro d
      induction d with
      | zero => intro i hi hd; omega
      | succ d ih =>
        intro i hi hd
        by_cases hia : a ≤ i
        · have hright : (S.s a ++ listPow P N)[i]'(by
              rw [List.length_append, S.s_length ha_m, listPow_length, hP_len]; omega) =
              (listPow P N)[i - a]'(by rw [listPow_length, hP_len]; omega) := by
            rw [List.getElem_append_right (by rw [S.s_length ha_m]; omega)]
            simp only [S.s_length ha_m]
          have h1 : (S.s g)[i]'(by rw [S.s_length hg_m]; exact hi) =
              (listPow P N)[i - a]'(by rw [listPow_length, hP_len]; omega) := by
            simp only [hsg_eq]; exact hright
          rw [h1, listPow_getElem P (by rw [hP_len]; exact hq_pos) N (i - a)
            (by rw [listPow_length, hP_len]; omega)]
          congr 1
          have heq_m : (i - a) + a * q = i + a * q - a := by omega
          calc (i - a) % P.length = (i - a) % q := by simp [hP_len]
            _ = ((i - a) + a * q) % q := by rw [Nat.add_mul_mod_self_right]
            _ = (i + a * q - a) % q := by rw [heq_m]
        · have hi_lt_a : i < a := Nat.lt_of_not_ge hia
          have hnext_lt : i + N * q < g := by omega
          have hstep : (S.s g)[i + N * q]'(by rw [S.s_length hg_m]; exact hnext_lt) =
              (S.s g)[i]'(by rw [S.s_length hg_m]; exact hi) :=
            hsg_per_Nq.2 i (by rw [S.s_length hg_m]; exact hnext_lt)
          rw [← hstep, ih (i + N * q) hnext_lt (by have := Nat.mul_pos hN_pos hq_pos; omega)]
          congr 1
          have hadd : i + N * q + a * q - a = (i + a * q - a) + N * q := by
            have : a ≤ a * q := Nat.le_mul_of_pos_right a hq_pos
            omega
          rw [hadd, Nat.add_mul_mod_self_right]
    intro i hi; exact haux (g - i) i hi (le_refl _)
  -- Helper: a + i * q ∈ S.dom for i ≤ N
  have hdom_i : ∀ i, i ≤ N → a + i * q ∈ S.dom := by
    intro i hi
    have hle : i * q ≤ N * q := Nat.mul_le_mul_right q hi
    exact S.mem_dom_iff.mpr ⟨by omega, by omega⟩
  -- For every i ≤ N, s (a + i * q) = s a ++ listPow P i
  have hs_i : ∀ i, i ≤ N → S.s (a + i * q) = S.s a ++ listPow P i := by
    intro i hi
    have hle_iq : i * q ≤ N * q := Nat.mul_le_mul_right q hi
    have hle_g : a + i * q ≤ g := by omega
    have hm_i : a + i * q ≤ S.m := le_trans hle_g hg_m
    apply List.ext_getElem
    · rw [S.s_length hm_i, List.length_append, S.s_length ha_m, listPow_length, hP_len]
    · intro j h1 h2
      have hj_lt : j < a + i * q := by rw [← S.s_length hm_i]; exact h1
      have hsuf_i : (S.s (a + i * q))[j]'h1 =
          (S.s g)[(N - i) * q + j]'(by rw [S.s_length hg_m]; have := Nat.sub_mul N i q; omega) := by
        rw [S.s_getElem hm_i hj_lt, S.s_getElem hg_m (by have := Nat.sub_mul N i q; omega)]
        congr 1; have := Nat.sub_mul N i q; omega
      rw [hsuf_i, hsg_char ((N - i) * q + j) (by have := Nat.sub_mul N i q; omega)]
      by_cases hja : j < a
      · have hleft : (S.s a ++ listPow P i)[j]'h2 = (S.s a)[j]'(by rw [S.s_length ha_m]; exact hja) :=
          List.getElem_append_left (by rw [S.s_length ha_m]; exact hja)
        rw [hleft]
        have hsa_j : (S.s a)[j]'(by rw [S.s_length ha_m]; exact hja) =
            (S.s g)[j]'(by rw [S.s_length hg_m]; omega) := by
          simp only [hsg_eq]
          exact (List.getElem_append_left (by rw [S.s_length ha_m]; exact hja)).symm
        rw [hsa_j, hsg_char j (by omega)]
        congr 1
        have hadd : (N - i) * q + j + a * q - a = (j + a * q - a) + (N - i) * q := by
          have : a ≤ a * q := Nat.le_mul_of_pos_right a hq_pos; omega
        rw [hadd, Nat.add_mul_mod_self_right]
      · have hge : a ≤ j := Nat.le_of_not_lt hja
        have hright : (S.s a ++ listPow P i)[j]'h2 =
            (listPow P i)[j - a]'(by rw [listPow_length, hP_len]; omega) := by
          rw [List.getElem_append_right (by rw [S.s_length ha_m]; omega)]
          simp only [S.s_length ha_m]
        rw [hright, listPow_getElem P (by rw [hP_len]; exact hq_pos) i (j - a)
          (by rw [listPow_length, hP_len]; omega)]
        congr 1
        have h1' : (N - i) * q + j + a * q - a = (j - a) + (N - i + a) * q := by
          have : (N - i + a) * q = (N - i) * q + a * q := Nat.add_mul (N - i) a q
          have : a ≤ a * q := Nat.le_mul_of_pos_right a hq_pos
          omega
        rw [h1', Nat.add_mul_mod_self_right, hP_len]
  -- Monotonicity of k (a + i * q)
  have hk_i : ∀ i, i ≤ N → S.k (a + i * q) = prepend (S.s a) (prepend (listPow P i) S.X) := by
    intro i hi; simp only [Setup.k, hs_i i hi, prepend_append]
  have hslot_mono_or :
      (∀ i j, i ≤ j → j ≤ N → S.slot (a + i * q) ≤ S.slot (a + j * q)) ∨
      (∀ i j, i ≤ j → j ≤ N → S.slot (a + j * q) ≤ S.slot (a + i * q)) := by
    rcases le_total S.X (prepend P S.X) with hle | hge
    · left
      intro i j hij hj
      apply S.slot_mono (hdom_i i (le_trans hij hj)) (hdom_i j hj)
      rw [hk_i i (le_trans hij hj), hk_i j hj]
      exact (prepend_le_prepend_iff (S.s a) _ _).mpr (prepend_listPow_mono_le P S.X hle hij)
    · right
      intro i j hij hj
      apply S.slot_mono (hdom_i j hj) (hdom_i i (le_trans hij hj))
      rw [hk_i i (le_trans hij hj), hk_i j hj]
      exact (prepend_le_prepend_iff (S.s a) _ _).mpr (prepend_listPow_mono_ge P S.X hge hij)
  -- All a + i * q lie in run R
  have hrun_i : ∀ i, i ≤ N → S.runId (S.slot (a + i * q)) = R := by
    intro i hi
    have h0 : a + 0 * q = a := by simp
    have hN : a + N * q = g := hg_eq.symm
    rcases hslot_mono_or with hinc | hdec
    · have h1 := S.runId_mono (hinc 0 i (Nat.zero_le i) hi)
      have h2 := S.runId_mono (hinc i N hi (le_refl N))
      rw [h0, ha_p.2.1] at h1
      rw [hN, hg_p.2.1] at h2
      omega
    · have h1 := S.runId_mono (hdec i N hi (le_refl N))
      have h2 := S.runId_mono (hdec 0 i (Nat.zero_le i) hi)
      rw [hN, hg_p.2.1] at h1
      rw [h0, ha_p.2.1] at h2
      omega
  -- All c (a + i * q) for i < N equal c a
  have hc_i : ∀ i, i < N → S.c (a + i * q) = S.c a := by
    intro i hi
    have hlt_i : a + i * q < g := by
      have : i * q < N * q := Nat.mul_lt_mul_of_pos_right hi hq_pos; omega
    have h1 := S.c_eq_s_getElem (hdom_i i (le_of_lt hi)) hg_p.1 hlt_i
    have h2 := S.c_eq_s_getElem ha_p.1 hg_p.1 ha_lt_g
    rw [h1, h2]
    rw [hsg_char (g - (a + i * q) - 1) (by omega), hsg_char (g - a - 1) (by omega)]
    congr 1
    have hdiff2 : g - a - 1 + a * q - a = (g - (a + i * q) - 1 + a * q - a) + i * q := by
      have : a ≤ a * q := Nat.le_mul_of_pos_right a hq_pos
      have : i * q < N * q := Nat.mul_lt_mul_of_pos_right hi hq_pos
      omega
    rw [hdiff2, Nat.add_mul_mod_self_right]
  -- Every x ∈ 𝒟 is a + i * q for some i ≤ N
  have hmem_form : ∀ x ∈ 𝒟, ∃ i ≤ N, x = a + i * q := by
    intro x hx
    have hax : a ≤ x := Finset.min'_le 𝒟 x hx
    have hxg : x ≤ g := Finset.le_max' 𝒟 x hx
    rcases hq_dvd x hx with ⟨i, hi_eq⟩
    refine ⟨i, ?_, ?_⟩
    · have : i * q ≤ N * q := by
        have := Nat.mul_comm q i; omega
      exact Nat.le_of_mul_le_mul_right this hq_pos
    · have := Nat.mul_comm q i; omega
  -- Case split on whether c a equals runColor R
  by_cases hγ : S.c a = S.runColor R
  · -- All i < N are matches; only g can be a mismatch in 𝒟
    have hsub : (𝒟.filter S.isMismatch).image S.slot ⊆ {S.slot g} := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxD, hxm⟩
      rcases hmem_form x hxD with ⟨i, hi, rfl⟩
      simp only [Finset.mem_singleton]
      by_cases hlast : i = N
      · rw [hlast, ← hg_eq]
      · exfalso
        have hci : S.c (a + i * q) = S.runColor R := (hc_i i (by omega)).trans hγ
        have hcol : S.oldCol (S.slot (a + i * q)) = S.runColor R := by
          rw [S.oldCol_eq_runColor, hrun_i i hi]
        exact hxm.2 (hci.trans hcol.symm)
    calc ((𝒟.filter S.isMismatch).image S.slot).card
        ≤ ({S.slot g} : Finset (Fin S.n)).card := Finset.card_le_card hsub
      _ = 1 := by simp
      _ ≤ 3 := by omega
  · -- All i < N are mismatches in run R; at most 1 step changes slot (by Lemma 1)
    have hmis_i : ∀ i, i < N → S.isMismatch (a + i * q) := by
      intro i hi
      refine ⟨hdom_i i (le_of_lt hi), ?_⟩
      rw [hc_i i hi, S.oldCol_eq_runColor, hrun_i i (le_of_lt hi)]
      exact hγ
    have huniq_step : ∀ i₁ i₂, i₁ + 1 < N → i₂ + 1 < N →
        S.slot (a + i₁ * q) ≠ S.slot (a + (i₁ + 1) * q) →
        S.slot (a + i₂ * q) ≠ S.slot (a + (i₂ + 1) * q) → i₁ = i₂ := by
      intro i₁ i₂ h1 h2 hne1 hne2
      have hm1 : S.isMove (a + i₁ * q) (a + (i₁ + 1) * q) :=
        ⟨by have : (i₁ + 1) * q = i₁ * q + q := Nat.succ_mul i₁ q; omega,
         hmis_i i₁ (by omega), hmis_i (i₁ + 1) h1,
         (hrun_i i₁ (by omega)).trans (hrun_i (i₁ + 1) (by omega)).symm, hne1⟩
      have hm2 : S.isMove (a + i₂ * q) (a + (i₂ + 1) * q) :=
        ⟨by have : (i₂ + 1) * q = i₂ * q + q := Nat.succ_mul i₂ q; omega,
         hmis_i i₂ (by omega), hmis_i (i₂ + 1) h2,
         (hrun_i i₂ (by omega)).trans (hrun_i (i₂ + 1) (by omega)).symm, hne2⟩
      have hsh : (a + (i₁ + 1) * q) - (a + i₁ * q) = (a + (i₂ + 1) * q) - (a + i₂ * q) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have heq := (S.move_shift_unique hm1 hm2 hsh).1
      exact Nat.eq_of_mul_eq_mul_right hq_pos (by omega)
    have hcard2 : ((Finset.range N).image (fun i => S.slot (a + i * q))).card ≤ 2 :=
      card_image_range_le_two_of_one_step (fun i => S.slot (a + i * q)) huniq_step
    have hsub : (𝒟.filter S.isMismatch).image S.slot ⊆
        ((Finset.range N).image (fun i => S.slot (a + i * q))) ∪ {S.slot g} := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxD, _⟩
      rcases hmem_form x hxD with ⟨i, hi, rfl⟩
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
      by_cases hlast : i = N
      · right; rw [hlast, ← hg_eq]
      · left; exact ⟨i, by omega, rfl⟩
    calc ((𝒟.filter S.isMismatch).image S.slot).card
        ≤ (((Finset.range N).image (fun i => S.slot (a + i * q))) ∪ {S.slot g}).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.range N).image (fun i => S.slot (a + i * q))).card + ({S.slot g} : Finset (Fin S.n)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 + 1 := by simp only [Finset.card_singleton]; omega
      _ = 3 := by omega

/-- Lemma 5 (Long color links): For B ≥ 4 and L = 1 + Nat.log B S.n,
    there are at most 16 * S + 33 * r * L long color links. -/
theorem long_colorLinks_le {B : ℕ} (hB : 4 ≤ B) :
    (S.colorLinks.filter (isLongLink B)).card ≤
      16 * S.activeSlots.card + 33 * S.r * (1 + Nat.log B S.n) := by
  classical
  let L := 1 + Nat.log B S.n
  let Long := S.colorLinks.filter (isLongLink B)
  let inCaseI : ℕ × ℕ → Prop := fun p =>
    ∃ h : S.hasDiff (S.slot p.1), S.lcpOf (S.slot p.1) h < 4 * B ^ expOf B p.1
  let CaseI := Long.filter inCaseI
  let CaseII := Long.filter (fun p => ¬ inCaseI p)
  have hsplit : Long.card ≤ CaseI.card + CaseII.card := by
    calc Long.card = (CaseI ∪ CaseII).card := by
          congr 1; ext p; simp [CaseI, CaseII]; tauto
      _ ≤ CaseI.card + CaseII.card := Finset.card_union_le _ _
  -- Bound Case I ≤ 16 * S.activeSlots.card
  let allowedK : Fin S.n → Finset ℕ := fun l =>
    if h : S.hasDiff l then
      (Finset.range L).filter (fun k => S.lcpOf l h < 4 * B ^ k ∧ B ^ k ≤ B * S.lcpOf l h)
    else ∅
  have hallK_le : ∀ l, (allowedK l).card ≤ 2 := by
    intro l
    dsimp [allowedK]
    split_ifs with h
    · exact card_allowedK_le_two hB
    · simp
  have hCaseI_sub : CaseI ⊆
      S.activeSlots.biUnion (fun l =>
        (allowedK l).biUnion (fun k =>
          (S.slChanges (B ^ k) (S.slotDom l)).image normPair)) := by
    rintro ⟨d, e⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpL, hdiff, hlcp_lt⟩
    rcases Finset.mem_filter.mp hpL with ⟨hpC, hlong⟩
    rcases S.mem_colorLinks_props hpC with ⟨hd_dom, he_dom, hde, hslot_eq, _, hadj⟩
    have hd1 : 1 ≤ d := (S.mem_dom_iff.mp hd_dom).1
    have he_lt_n : e < S.n := S.dom_lt_n he_dom
    have h4Bd : 4 * B * d ≤ e := hlong
    let k := expOf B d
    let l := S.slot d
    have hl_act : l ∈ S.activeSlots := S.colorLink_slot_active hpC
    have hk_lt_L : k < L := expOf_lt_L (by omega) hd1 (by nlinarith)
    have hd_le_H : d ≤ B ^ k := le_pow_expOf (by omega)
    have hH_le_Bd : B ^ k ≤ B * d := pow_expOf_le_mul (by omega) hd1
    have h4H_le_e : 4 * B ^ k ≤ e := by nlinarith
    have hlcp_lt' : S.lcpOf l hdiff < 4 * B ^ k := hlcp_lt
    have he_not_mis : ¬ S.isMismatch e := by
      intro hem
      have hle : e ≤ S.lcpOf l hdiff := S.mismatch_le_lcpOf hdiff hem hslot_eq.symm
      omega
    have hd_mis : S.isMismatch d := by
      rcases S.colorLink_isMismatch_or hpC with h | h
      · exact h
      · exact absurd h he_not_mis
    have hd_le_lcp : d ≤ S.lcpOf l hdiff := S.mismatch_le_lcpOf hdiff hd_mis rfl
    have hk_mem : k ∈ allowedK l := by
      show k ∈ (if h : S.hasDiff l then
        (Finset.range L).filter (fun k => S.lcpOf l h < 4 * B ^ k ∧ B ^ k ≤ B * S.lcpOf l h) else ∅)
      rw [dif_pos hdiff, Finset.mem_filter, Finset.mem_range]
      exact ⟨hk_lt_L, hlcp_lt', le_trans hH_le_Bd (Nat.mul_le_mul_left B hd_le_lcp)⟩
    have hpair_mem : (d, e) ∈ (S.slChanges (B ^ k) (S.slotDom l)).image normPair := by
      rcases hadj with ⟨l0, hl0⟩
      have hl0_eq : l0 = l := by
        rcases hl0 with h | h
        · have := S.sortByKey_mem.mp (mem_adjPairs_mem_left h)
          exact (Finset.mem_filter.mp this).2.symm
        · have := S.sortByKey_mem.mp (mem_adjPairs_mem_right h)
          exact (Finset.mem_filter.mp this).2.symm
      subst hl0_eq
      exact separation_filter_mem_any S (Finset.Subset.refl _)
        (Finset.mem_filter.mpr ⟨hd_dom, rfl⟩)
        (Finset.mem_filter.mpr ⟨he_dom, hslot_eq.symm⟩)
        hd_le_H h4H_le_e hl0
    exact Finset.mem_biUnion.mpr ⟨l, hl_act,
      Finset.mem_biUnion.mpr ⟨k, hk_mem, hpair_mem⟩⟩
  have hCaseI_le : CaseI.card ≤ 16 * S.activeSlots.card := by
    calc CaseI.card
        ≤ (S.activeSlots.biUnion (fun l =>
            (allowedK l).biUnion (fun k =>
              (S.slChanges (B ^ k) (S.slotDom l)).image normPair))).card :=
          Finset.card_le_card hCaseI_sub
      _ ≤ ∑ l ∈ S.activeSlots,
            ((allowedK l).biUnion (fun k =>
              (S.slChanges (B ^ k) (S.slotDom l)).image normPair)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ l ∈ S.activeSlots, ∑ k ∈ allowedK l,
            ((S.slChanges (B ^ k) (S.slotDom l)).image normPair).card := by
          gcongr with l
          exact Finset.card_biUnion_le
      _ ≤ ∑ l ∈ S.activeSlots, ∑ _k ∈ allowedK l, 8 := by
          gcongr with l hl k hk
          calc ((S.slChanges (B ^ k) (S.slotDom l)).image normPair).card
              ≤ (S.slChanges (B ^ k) (S.slotDom l)).card := Finset.card_image_le
            _ ≤ 8 := S.separation_bound (Nat.one_le_pow k B (by omega))
                (Finset.filter_subset _ _)
                (fun d hd => by
                  rcases Finset.mem_filter.mp hd with ⟨hdd, hdl⟩
                  simpa [hdl] using S.eq_1_0 hdd)
      _ ≤ ∑ l ∈ S.activeSlots, 16 := by
          gcongr with l hl
          simp only [Finset.sum_const, smul_eq_mul]
          have := hallK_le l; omega
      _ = 16 * S.activeSlots.card := by simp [Finset.sum_const, smul_eq_mul]; ring
  -- Bound Case II ≤ 33 * S.r * L
  let CaseIIRH : ℕ × ℕ → Finset (ℕ × ℕ) := fun rk =>
    CaseII.filter (fun p => S.runId (S.slot p.1) = rk.1 ∧ expOf B p.1 = rk.2)
  have hCaseII_sub : CaseII ⊆
      (Finset.range S.r ×ˢ Finset.range L).biUnion CaseIIRH := by
    rintro ⟨d, e⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpL, _⟩
    rcases Finset.mem_filter.mp hpL with ⟨hpC, hlong⟩
    rcases S.mem_colorLinks_props hpC with ⟨hd_dom, he_dom, _, _, _, _⟩
    have hd1 : 1 ≤ d := (S.mem_dom_iff.mp hd_dom).1
    have he_lt_n : e < S.n := S.dom_lt_n he_dom
    have h4Bd : 4 * B * d ≤ e := hlong
    refine Finset.mem_biUnion.mpr ⟨(S.runId (S.slot d), expOf B d), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (S.runId_lt_r (S.slot d)),
        Finset.mem_range.mpr (expOf_lt_L (by omega) hd1 (by nlinarith))⟩
    · exact Finset.mem_filter.mpr ⟨hp, rfl, rfl⟩
  have hCaseIIRH_le : ∀ rk ∈ Finset.range S.r ×ˢ Finset.range L,
      (CaseIIRH rk).card ≤ 33 := by
    rintro ⟨R, k⟩ hrk
    set H := B ^ k
    have hH_pos : 1 ≤ H := Nat.one_le_pow k B (by omega)
    by_cases hne_rk : (CaseIIRH (R, k)).Nonempty
    · have h4H_le_n : 4 * H ≤ S.n := by
        rcases hne_rk with ⟨⟨d0, e0⟩, hp0⟩
        rcases Finset.mem_filter.mp hp0 with ⟨hp0II, _, hk0⟩
        rcases Finset.mem_filter.mp hp0II with ⟨hp0L, _⟩
        rcases Finset.mem_filter.mp hp0L with ⟨hp0C, hlong0⟩
        rcases S.mem_colorLinks_props hp0C with ⟨hd0_dom, he0_dom, _, _, _, _⟩
        have hd0_1 : 1 ≤ d0 := (S.mem_dom_iff.mp hd0_dom).1
        have he0_n : e0 < S.n := S.dom_lt_n he0_dom
        have hH_le : H ≤ B * d0 := by
          dsimp only at hk0
          change B ^ k ≤ B * d0; rw [← hk0]; exact pow_expOf_le_mul (by omega) hd0_1
        have : 4 * B * d0 ≤ e0 := hlong0
        nlinarith
      let Q : List α := List.ofFn (fun i : Fin (4 * H) => S.Z R i)
      have hQ_len : Q.length = 4 * H := by simp [Q]
      have hQ_Z : inCyl Q (S.Z R) := fun i hi => by simp [Q]
      let 𝒟 := (S.runDom R).filter (fun x => x ≤ H ∧ inCyl Q (S.k x))
      let Sub1 := (CaseIIRH (R, k)).filter (fun p => ¬ inCyl Q (S.k p.1))
      let Sub2 := (CaseIIRH (R, k)).filter (fun p => inCyl Q (S.k p.1) ∧ S.isMismatch p.2)
      let Sub3 := (CaseIIRH (R, k)).filter (fun p => inCyl Q (S.k p.1) ∧ ¬ S.isMismatch p.2)
      have hcov : (CaseIIRH (R, k)).card ≤ Sub1.card + Sub2.card + Sub3.card := by
        have hsub : CaseIIRH (R, k) ⊆ Sub1 ∪ Sub2 ∪ Sub3 := by
          intro p hp
          simp only [Finset.mem_union, Sub1, Sub2, Sub3, Finset.mem_filter]
          by_cases h1 : inCyl Q (S.k p.1)
          · by_cases h2 : S.isMismatch p.2
            · left; right; exact ⟨hp, h1, h2⟩
            · right; exact ⟨hp, h1, h2⟩
          · left; left; exact ⟨hp, h1⟩
        calc (CaseIIRH (R, k)).card
            ≤ (Sub1 ∪ Sub2 ∪ Sub3).card := Finset.card_le_card hsub
          _ ≤ (Sub1 ∪ Sub2).card + Sub3.card := Finset.card_union_le _ _
          _ ≤ Sub1.card + Sub2.card + Sub3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      have hprops : ∀ {d e}, (d, e) ∈ CaseIIRH (R, k) →
          d ∈ S.dom ∧ e ∈ S.dom ∧ d < e ∧ S.slot d = S.slot e ∧
          S.runId (S.slot d) = R ∧ d ≤ H ∧ 4 * H ≤ e ∧
          inCyl Q (S.k e) ∧
          ((d, e) ∈ adjPairs (S.sortByKey (S.runDom R)) ∨
           (e, d) ∈ adjPairs (S.sortByKey (S.runDom R))) ∧
          (∃ l, l = S.slot d ∧ ((d, e) ∈ adjPairs (S.sortByKey (S.slotDom l)) ∨
           (e, d) ∈ adjPairs (S.sortByKey (S.slotDom l)))) ∧
          (S.isMismatch d ∨ S.isMismatch e) := by
        intro d e hp
        rcases Finset.mem_filter.mp hp with ⟨hpII, hR_eq, hk_eq⟩
        rcases Finset.mem_filter.mp hpII with ⟨hpL, hnotI⟩
        rcases Finset.mem_filter.mp hpL with ⟨hpC, hlong⟩
        rcases S.mem_colorLinks_props hpC with ⟨hd_dom, he_dom, hde, hslot_eq, _, hadj⟩
        have hd1 : 1 ≤ d := (S.mem_dom_iff.mp hd_dom).1
        have he_m : e ≤ S.m := le_of_lt (S.mem_dom_iff.mp he_dom).2
        have hd_le_H : d ≤ H := by
          dsimp only at hk_eq
          change d ≤ B ^ k; rw [← hk_eq]; exact le_pow_expOf (by omega)
        have hH_le_Bd : H ≤ B * d := by
          dsimp only at hk_eq
          change B ^ k ≤ B * d; rw [← hk_eq]; exact pow_expOf_le_mul (by omega) hd1
        have h4H_le_e : 4 * H ≤ e := by
          have : 4 * B * d ≤ e := hlong; nlinarith
        have hagree : ∀ t < 4 * H, S.oldKey (S.slot d) t = S.Z R t := by
          intro t ht
          by_contra hne
          have hdiff : S.hasDiff (S.slot d) := ⟨t, by dsimp only at hR_eq; rwa [hR_eq]⟩
          have hle_t : S.lcpOf (S.slot d) hdiff ≤ t := by
            classical exact Nat.find_min' hdiff (by dsimp only at hR_eq; rwa [hR_eq])
          exact hnotI ⟨hdiff, by dsimp only at hk_eq; rw [hk_eq]; exact lt_of_le_of_lt hle_t ht⟩
        have hke_Q : inCyl Q (S.k e) := by
          intro i hi
          have hi4H : i < 4 * H := by rw [← hQ_len]; exact hi
          have h1 : S.k e i = (S.s e)[i]'(by rw [S.s_length he_m]; omega) :=
            inCyl_prepend (S.s e) S.X i (by rw [S.s_length he_m]; omega)
          have h2 : S.oldKey (S.slot d) i = (S.s e)[i]'(by rw [S.s_length he_m]; omega) := by
            have := S.eq_1_0 he_dom
            rw [← hslot_eq] at this
            exact this i (by rw [S.s_length he_m]; omega)
          rw [h1, ← h2, hagree i hi4H]
          simp [Q]
        rcases hadj with ⟨l0, hl0⟩
        have hl0_eq : l0 = S.slot d := by
          rcases hl0 with h | h
          · exact (Finset.mem_filter.mp (S.sortByKey_mem.mp (mem_adjPairs_mem_left h))).2.symm
          · exact (Finset.mem_filter.mp (S.sortByKey_mem.mp (mem_adjPairs_mem_right h))).2.symm
        subst hl0_eq
        have hadjR : (d, e) ∈ adjPairs (S.sortByKey (S.runDom R)) ∨
            (e, d) ∈ adjPairs (S.sortByKey (S.runDom R)) := by
          rcases hl0 with h | h
          · exact Or.inl (S.adjPairs_slotDom_in_runDom hR_eq h)
          · exact Or.inr (S.adjPairs_slotDom_in_runDom hR_eq h)
        exact ⟨hd_dom, he_dom, hde, hslot_eq, hR_eq, hd_le_H, h4H_le_e, hke_Q, hadjR,
          ⟨S.slot d, rfl, hl0⟩, S.colorLink_isMismatch_or hpC⟩
      -- II.1: Sub1.card ≤ 1
      have hSub1 : Sub1.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        rintro ⟨d₁, e₁⟩ h1 ⟨d₂, e₂⟩ h2
        rcases Finset.mem_filter.mp h1 with ⟨hp1, hnd1⟩
        rcases Finset.mem_filter.mp h2 with ⟨hp2, hnd2⟩
        have pr1 := hprops hp1
        have pr2 := hprops hp2
        have hpw : (S.sortByKey (S.runDom R)).Pairwise
            (fun x y => decide (inCyl Q (S.k x)) = true → decide (inCyl Q (S.k y)) = true) := by
          refine (S.sortByKey_pairwise (S.runDom R)).imp_of_mem ?_
          intro x y hx hy hxy hxQ
          simp only [decide_eq_true_eq] at hxQ ⊢
          have hy_dom := (Finset.mem_filter.mp (S.sortByKey_mem.mp hy)).1
          have hy_R := (Finset.mem_filter.mp (S.sortByKey_mem.mp hy)).2
          exact inCyl_convex (hxy.elim le_of_lt (fun h => le_of_eq h.1)) (S.k_le_Z_of_runId hy_dom hy_R) hxQ hQ_Z
        have hdir : ∀ {d e}, d ∈ S.dom → S.runId (S.slot d) = R → ¬ inCyl Q (S.k d) →
            inCyl Q (S.k e) →
            ((d, e) ∈ adjPairs (S.sortByKey (S.runDom R)) ∨
             (e, d) ∈ adjPairs (S.sortByKey (S.runDom R))) →
            (d, e) ∈ adjPairs (S.sortByKey (S.runDom R)) := by
          intro d e hdd hRd hnd hke hadj
          rcases hadj with h | h
          · exact h
          · exfalso
            have hle_ed : S.keyLe e d :=
              pairwise_rel_of_mem_adjPairs (S.sortByKey_pairwise (S.runDom R)) h
            exact hnd (inCyl_convex (hle_ed.elim le_of_lt (fun h => le_of_eq h.1)) (S.k_le_Z_of_runId hdd hRd) hke hQ_Z)
        have h1' := hdir pr1.1 pr1.2.2.2.2.1 hnd1 pr1.2.2.2.2.2.2.2.1 pr1.2.2.2.2.2.2.2.2.1
        have h2' := hdir pr2.1 pr2.2.2.2.2.1 hnd2 pr2.2.2.2.2.2.2.2.1 pr2.2.2.2.2.2.2.2.2.1
        have heq := adjPairs_unique_switch_of_pairwise
          (S.sortByKey (S.runDom R)) (fun x => decide (inCyl Q (S.k x))) hpw h1' h2'
          ⟨by simp [hnd1], by simp [pr1.2.2.2.2.2.2.2.1]⟩
          ⟨by simp [hnd2], by simp [pr2.2.2.2.2.2.2.2.1]⟩
        exact Prod.ext heq.1 heq.2
      -- II.2: Sub2.card ≤ 8
      have hSub2 : Sub2.card ≤ 8 := by
        let ℒ := 𝒟 ∪ (S.runDom R).filter (fun x => 4 * H ≤ x ∧ S.isMismatch x)
        have hℒ_sub : ℒ ⊆ S.runDom R :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hℒ_dom : ℒ ⊆ S.dom := le_trans hℒ_sub (Finset.filter_subset _ _)
        have hℒ_Z : ∀ x ∈ ℒ, inCyl (S.s x) (S.Z R) := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxD | hxM
          · rcases Finset.mem_filter.mp hxD with ⟨hxR, hxH, hxQ⟩
            have hxm : x ≤ S.m := le_of_lt (S.mem_dom_iff.mp (Finset.mem_filter.mp hxR).1).2
            intro i hi
            have hix : i < x := by rw [← S.s_length hxm]; exact hi
            have h1 : S.Z R i = Q[i]'(by omega) := hQ_Z i (by omega)
            have h2 : S.k x i = Q[i]'(by omega) := hxQ i (by omega)
            have h3 : S.k x i = (S.s x)[i]'hi := inCyl_prepend (S.s x) S.X i hi
            rw [h1, ← h2, h3]
          · rcases Finset.mem_filter.mp hxM with ⟨hxR, _, hxmis⟩
            have hxReq : S.runId (S.slot x) = R := (Finset.mem_filter.mp hxR).2
            simpa [hxReq] using S.eq_1a_Z hxmis
        have hsub : Sub2 ⊆ (S.slChanges H ℒ).image normPair := by
          rintro ⟨d, e⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hprk, hdQ, he_mis⟩
          have pr := hprops hprk
          have hd_mem : d ∈ ℒ := Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨pr.1, pr.2.2.2.2.1⟩, pr.2.2.2.2.2.1, hdQ⟩)
          have he_mem : e ∈ ℒ := Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨pr.2.1, pr.2.2.2.1 ▸ pr.2.2.2.2.1⟩,
              pr.2.2.2.2.2.2.1, he_mis⟩)
          exact separation_filter_mem_any S hℒ_sub hd_mem he_mem pr.2.2.2.2.2.1 pr.2.2.2.2.2.2.1
            pr.2.2.2.2.2.2.2.2.1
        calc Sub2.card
            ≤ ((S.slChanges H ℒ).image normPair).card := Finset.card_le_card hsub
          _ ≤ (S.slChanges H ℒ).card := Finset.card_image_le
          _ ≤ 8 := S.separation_bound hH_pos hℒ_dom hℒ_Z
      -- II.3: Sub3.card ≤ 24
      have hSub3 : Sub3.card ≤ 24 := by
        let Slots3 := (𝒟.filter S.isMismatch).image S.slot
        have hSlots3_le : Slots3.card ≤ 3 :=
          S.claim_D_mismatches_le_three hH_pos h4H_le_n Q hQ_len
        have hsub : Sub3 ⊆ Slots3.biUnion (fun l => (S.slChanges H (S.slotDom l)).image normPair) := by
          rintro ⟨d, e⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hprk, hdQ, he_not_mis⟩
          have pr := hprops hprk
          have hd_mis : S.isMismatch d := by
            rcases pr.2.2.2.2.2.2.2.2.2.2 with h | h
            · exact h
            · exact absurd h he_not_mis
          have hd_D : d ∈ 𝒟 :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨pr.1, pr.2.2.2.2.1⟩, pr.2.2.2.2.2.1, hdQ⟩
          have hslot_mem : S.slot d ∈ Slots3 :=
            Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd_D, hd_mis⟩, rfl⟩
          rcases pr.2.2.2.2.2.2.2.2.2.1 with ⟨l, hl_eq, hadj⟩
          subst hl_eq
          exact Finset.mem_biUnion.mpr ⟨S.slot d, hslot_mem,
            separation_filter_mem_any S (Finset.Subset.refl _)
              (Finset.mem_filter.mpr ⟨pr.1, rfl⟩)
              (Finset.mem_filter.mpr ⟨pr.2.1, pr.2.2.2.1.symm⟩)
              pr.2.2.2.2.2.1 pr.2.2.2.2.2.2.1 hadj⟩
        calc Sub3.card
            ≤ (Slots3.biUnion (fun l => (S.slChanges H (S.slotDom l)).image normPair)).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ l ∈ Slots3, ((S.slChanges H (S.slotDom l)).image normPair).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _l ∈ Slots3, 8 := by
              gcongr with l hl
              calc ((S.slChanges H (S.slotDom l)).image normPair).card
                  ≤ (S.slChanges H (S.slotDom l)).card := Finset.card_image_le
                _ ≤ 8 := S.separation_bound hH_pos (Finset.filter_subset _ _)
                    (fun d hd => by
                      rcases Finset.mem_filter.mp hd with ⟨hdd, hdl⟩
                      simpa [hdl] using S.eq_1_0 hdd)
          _ = 8 * Slots3.card := by simp [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ 24 := by omega
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne_rk]; simp
  have hCaseII_le : CaseII.card ≤ 33 * S.r * L := by
    calc CaseII.card
        ≤ ((Finset.range S.r ×ˢ Finset.range L).biUnion CaseIIRH).card :=
          Finset.card_le_card hCaseII_sub
      _ ≤ ∑ rk ∈ Finset.range S.r ×ˢ Finset.range L, (CaseIIRH rk).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _rk ∈ Finset.range S.r ×ˢ Finset.range L, 33 := by
          gcongr with rk hrk; exact hCaseIIRH_le rk hrk
      _ = 33 * S.r * L := by
          simp [Finset.sum_const, Finset.card_product, smul_eq_mul]; ring
  exact le_trans hsplit (Nat.add_le_add hCaseI_le hCaseII_le)

end Setup

end BWTEditBound
