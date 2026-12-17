import KautzSingletonDD.Coverage
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform DD error and test-count bounds for the Kautz–Singleton design. -/

namespace KautzSingletonDD
open Finset

/-! ## Generic facts about `uprob` -/
section Uprob
variable {α : Type*}

lemma uprob_nonneg_m (V : Finset α) (n : ℕ) (E : Finset α → Prop) : 0 ≤ uprob V n E := by
  unfold uprob; positivity

lemma uprob_le_sum {ι : Type*} (V : Finset α) (n : ℕ) (E : Finset α → Prop) (I : Finset ι)
    (E' : ι → Finset α → Prop) (h : ∀ S, E S → ∃ i ∈ I, E' i S) :
    uprob V n E ≤ ∑ i ∈ I, uprob V n (E' i) := by
  classical
  unfold uprob
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (V.powersetCard n).filter E ⊆
      I.biUnion (fun i => (V.powersetCard n).filter (E' i)) := by
    intro S hS
    rw [mem_filter] at hS
    obtain ⟨i, hi, hE⟩ := h S hS.2
    exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨hS.1, hE⟩⟩
  have h2 := (card_le_card h1).trans card_biUnion_le
  exact_mod_cast h2

lemma uprob_or (V : Finset α) (n : ℕ) (E1 E2 : Finset α → Prop) :
    uprob V n (fun S => E1 S ∨ E2 S) ≤ uprob V n E1 + uprob V n E2 := by
  have := uprob_le_sum V n (fun S => E1 S ∨ E2 S) (Finset.univ : Finset Bool)
    (fun b => if b then E1 else E2) (by
      intro S hS
      rcases hS with h | h
      · exact ⟨true, mem_univ _, by simpa using h⟩
      · exact ⟨false, mem_univ _, by simpa using h⟩)
  simpa using this

lemma uprob_erase_aux (A Bc N N' e g : ℕ) (hAB : A ≤ Bc) (hc : 0 < N.choose (e + 1))
    (hc' : 0 < N'.choose e) (hN' : N' = N - (g + 1)) :
    (A : ℝ) / ((N.choose (e + 1) : ℕ) : ℝ) ≤
      (((e + 1 : ℕ) : ℝ) / (N : ℝ)) * ((Bc : ℝ) / ((N'.choose e : ℕ) : ℝ)) := by
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Nat.choose_zero_succ] at hc; omega
    · exact h
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hN'le : N' ≤ M := by omega
  have hkey : N * N'.choose e ≤ (e + 1) * N.choose (e + 1) := by
    have h1 : N'.choose e ≤ M.choose e := Nat.choose_le_choose e hN'le
    have h2 := Nat.add_one_mul_choose_eq M e
    rw [hM]
    calc (M + 1) * N'.choose e ≤ (M + 1) * M.choose e := Nat.mul_le_mul_left _ h1
      _ = (M + 1).choose (e + 1) * (e + 1) := h2
      _ = (e + 1) * (M + 1).choose (e + 1) := by ring
  have hnat : A * (N * N'.choose e) ≤ (e + 1) * Bc * N.choose (e + 1) := by
    calc A * (N * N'.choose e) ≤ Bc * (N * N'.choose e) := Nat.mul_le_mul_right _ hAB
      _ ≤ Bc * ((e + 1) * N.choose (e + 1)) := Nat.mul_le_mul_left _ hkey
      _ = (e + 1) * Bc * N.choose (e + 1) := by ring
  rw [div_mul_div_comm, div_le_div_iff₀ (by exact_mod_cast hc)
    (by exact_mod_cast Nat.mul_pos hNpos hc')]
  exact_mod_cast hnat

/-- Conditioning on `f ∈ S`, `G ∩ S = ∅` via the injection `S ↦ S.erase f`. -/
lemma uprob_erase [Fintype α] [DecidableEq α] (d : ℕ) (f : α) (G : Finset α) (hfG : f ∉ G)
    (E : Finset α → Prop) :
    uprob (univ : Finset α) d (fun S => f ∈ S ∧ (∀ g ∈ G, g ∉ S) ∧ E (S.erase f)) ≤
      (d / Fintype.card α : ℝ) * uprob (univ \ insert f G) (d - 1) E := by
  classical
  have hAB : (((univ : Finset α).powersetCard d).filter
        (fun S => f ∈ S ∧ (∀ g ∈ G, g ∉ S) ∧ E (S.erase f))).card ≤
      (((univ \ insert f G).powersetCard (d - 1)).filter E).card := by
    apply card_le_card_of_injOn (fun S => S.erase f)
    · intro S hS
      simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hS
      simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, hS.2.2.2⟩
      · intro x hx
        rw [mem_erase] at hx
        rw [mem_sdiff, mem_insert, not_or]
        exact ⟨mem_univ _, hx.1, fun hxG => hS.2.2.1 x hxG hx.2⟩
      · rw [card_erase_of_mem hS.2.1, hS.1.2]
    · intro S hS T hT hST
      simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hS hT
      simp only at hST
      rw [← insert_erase hS.2.1, ← insert_erase hT.2.1, hST]
  have hA0 : d = 0 → (((univ : Finset α).powersetCard d).filter
        (fun S => f ∈ S ∧ (∀ g ∈ G, g ∉ S) ∧ E (S.erase f))).card = 0 := by
    intro hd
    simp only [card_eq_zero, filter_eq_empty_iff, mem_powersetCard]
    intro S hS hf
    rw [hd, card_eq_zero] at hS
    rw [hS.2] at hf
    simp at hf
  have hcu : (univ : Finset α).card = Fintype.card α := card_univ
  have key : ∀ A Bc : ℕ, A ≤ Bc → (d = 0 → A = 0) →
      Bc ≤ ((univ \ insert f G).card).choose (d - 1) →
      (A : ℝ) / (((Fintype.card α).choose d : ℕ) : ℝ) ≤
        (d / Fintype.card α : ℝ) * (Bc / ((((univ \ insert f G).card).choose (d - 1) : ℕ) : ℝ)) := by
    intro A Bc hAB1 hA01 hBle
    set N := Fintype.card α
    set N' := (univ \ insert f G).card
    rcases Nat.eq_zero_or_pos d with hd | hd
    · rw [hA01 hd]; simp only [Nat.cast_zero, zero_div]; positivity
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hBle ⊢
    rcases Nat.eq_zero_or_pos (N.choose (e + 1)) with hc | hc
    · rw [hc]; simp only [Nat.cast_zero, div_zero]; positivity
    rcases Nat.eq_zero_or_pos (N'.choose e) with hc' | hc'
    · have : A = 0 := by omega
      rw [this]; simp only [Nat.cast_zero, zero_div]; positivity
    exact uprob_erase_aux A Bc N N' e (G.card) hAB1 hc hc' (by
      simp only [N']; rw [card_sdiff_of_subset (subset_univ _), hcu, card_insert_of_notMem hfG])
  unfold uprob
  rw [hcu]
  apply key
  · convert hAB using 2; ext S; simp only [mem_filter]
  · intro hd; convert hA0 hd using 2; ext S; simp only [mem_filter]
  · exact (card_filter_le _ _).trans (card_powersetCard _ _).le

end Uprob

/-! ## A Bonferroni-type lower bound for a union -/
lemma card_biUnion_lower {β γ : Type*} [DecidableEq β] [DecidableEq γ] (T : β → Finset γ)
    (L c : ℕ) (G : Finset β) (hL : ∀ g ∈ G, L ≤ (T g).card)
    (hc : ∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → (T g ∩ T g').card ≤ c) :
    G.card * L ≤ (G.biUnion T).card + G.card ^ 2 * c := by
  induction G using Finset.induction_on with
  | empty => simp
  | @insert g G hg ih =>
    have ih' := ih (fun x hx => hL x (mem_insert_of_mem hx))
      (fun x hx y hy hxy => hc x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
    rw [biUnion_insert, card_insert_of_notMem hg]
    have hU := card_union_add_card_inter (T g) (G.biUnion T)
    have hI : (T g ∩ G.biUnion T).card ≤ G.card * c := by
      rw [inter_biUnion]
      calc _ ≤ ∑ x ∈ G, (T g ∩ T x).card := card_biUnion_le
        _ ≤ ∑ x ∈ G, c := sum_le_sum (fun x hx => hc g (mem_insert_self _ _) x
            (mem_insert_of_mem hx) (by rintro rfl; exact hg hx))
        _ = G.card * c := by simp
    have hLg := hL g (mem_insert_self _ _)
    nlinarith

/-! ## Numeric core: from the coverage bound to `2 p*^|Y|` -/
lemma num_core (v Cn b lam : ℝ) (n K Y : ℕ) (hb : 0 < b) (hn : 1 ≤ n) (hCn : 0 ≤ Cn)
    (hlam : 0 < lam)
    (h1 : (n : ℝ) * b ≤ lam * (v - Cn - n - b))
    (h2 : v ≤ 2 * n * b)
    (h3 : 2 * n * Cn ≤ (v - n) * (1 - Real.exp (-(1 / 2))) ^ K) :
    Cn + n + b < v ∧
    (n : ℝ) * Cn / ((v - n) * (1 - (1 - b / (v - Cn - n)) ^ n) ^ K) < 1 ∧
    (1 - (1 - b / (v - Cn - n)) ^ n) ^ Y /
      (1 - (n : ℝ) * Cn / ((v - n) * (1 - (1 - b / (v - Cn - n)) ^ n) ^ K))
      ≤ 2 * (1 - Real.exp (-lam)) ^ Y := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnb : 0 < (n : ℝ) * b := mul_pos hnpos hb
  have hDb : 0 < v - Cn - n - b := by
    by_contra h; push_neg at h; nlinarith
  refine ⟨by linarith, ?_⟩
  set D := v - Cn - n with hD
  have hDpos : 0 < D := by linarith
  have hDv : D ≤ v := by rw [hD]; linarith
  have hvpos : 0 < v := by linarith
  set x := b / D with hx
  have hx0 : 0 < x := div_pos hb hDpos
  have hx1 : x < 1 := by rw [hx, div_lt_one hDpos]; linarith
  have hDb' : 0 < D - b := by linarith
  -- lower bound on (1-x)^n
  have hlow : Real.exp (-lam) ≤ (1 - x) ^ n := by
    have e1 : Real.exp (-(b / (D - b))) ≤ 1 - x := by
      have h := Real.add_one_le_exp (b / (D - b))
      have h1x : 1 - x = 1 / (b / (D - b) + 1) := by
        rw [hx]; field_simp; ring
      rw [h1x, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) h
    calc Real.exp (-lam) ≤ Real.exp (-(b / (D - b))) ^ n := by
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.2
          have : (n : ℝ) * (b / (D - b)) ≤ lam := by
            rw [mul_div_assoc', div_le_iff₀ hDb']; linarith
          linarith
      _ ≤ (1 - x) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le e1 n
  -- upper bound on (1-x)^n
  have hup : (1 - x) ^ n ≤ Real.exp (-(1 / 2)) := by
    have hnx : 1 / 2 ≤ (n : ℝ) * x := by
      have : (n : ℝ) * b / v ≤ (n : ℝ) * x := by
        rw [hx, mul_div_assoc']
        exact div_le_div_of_nonneg_left hnb.le hDpos hDv
      have h' : 1 / 2 ≤ (n : ℝ) * b / v := by
        rw [le_div_iff₀ hvpos]; linarith
      linarith
    calc (1 - x) ^ n ≤ Real.exp (-x) ^ n :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) n
      _ = Real.exp (-(n * x)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(1 / 2)) := Real.exp_le_exp.2 (by linarith)
  set p := 1 - (1 - x) ^ n with hp
  set c0 := 1 - Real.exp (-(1 / 2)) with hc0
  have hc0pos : 0 < c0 := by
    rw [hc0, sub_pos]; exact by have h := Real.exp_lt_exp.2 (show (-(1 / 2) : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at h
  have hpc : c0 ≤ p := by rw [hp, hc0]; linarith
  have hpp : p ≤ 1 - Real.exp (-lam) := by rw [hp]; linarith
  have hp0 : 0 < p := lt_of_lt_of_le hc0pos hpc
  have hvn : 0 < v - n := by linarith
  have hpK : c0 ^ K ≤ p ^ K := pow_le_pow_left₀ hc0pos.le hpc K
  have ht : (n : ℝ) * Cn / ((v - n) * p ^ K) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (v - n) * c0 ^ K ≤ (v - n) * p ^ K := mul_le_mul_of_nonneg_left hpK hvn.le
    nlinarith
  refine ⟨by linarith, ?_⟩
  have h1t : 0 < 1 - (n : ℝ) * Cn / ((v - n) * p ^ K) := by linarith
  rw [div_le_iff₀ h1t]
  have hpY : p ^ Y ≤ (1 - Real.exp (-lam)) ^ Y := pow_le_pow_left₀ hp0.le hpp Y
  have hpY0 : 0 ≤ p ^ Y := by positivity
  nlinarith

/-! ## Kautz–Singleton instance lemmas -/
section KSInst
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m : ℕ}

/-- `Cov a Y R`: every test of `Y` contains an element of `R`. -/
def Cov (a : Fin m → F) (Y : Finset (Fin m × F)) (R : Finset (Fin k → F)) : Prop :=
  ∀ y ∈ Y, ∃ s ∈ R, ev s (a y.1) = y.2

/-- The tests through `f` at the coordinates `C`. -/
def YC (a : Fin m → F) (f : Fin k → F) (C : Finset (Fin m)) : Finset (Fin m × F) :=
  C.image (fun j => (j, ev f (a j)))

/-- Tests of the maskers `G` that do not contain `f`. -/
def YG (a : Fin m → F) (f : Fin k → F) (G : Finset (Fin k → F)) : Finset (Fin m × F) :=
  G.biUnion (fun g => (univ.filter (fun j => ¬ ev g (a j) = ev f (a j))).image
    (fun j => (j, ev g (a j))))

/-- Items other than `f` agreeing with `f` at some coordinate. -/
def cands (a : Fin m → F) (f : Fin k → F) : Finset (Fin k → F) :=
  univ.filter (fun g => g ≠ f ∧ ∃ j, ev g (a j) = ev f (a j))

/-- The event `f ∈ S`, `G ∩ S = ∅`, `S \ {f}` covers `Y`. -/
def Aev (a : Fin m → F) (f : Fin k → F) (G : Finset (Fin k → F)) (Y : Finset (Fin m × F)) :
    Finset (Fin k → F) → Prop :=
  fun S => f ∈ S ∧ (∀ g ∈ G, g ∉ S) ∧ Cov a Y (S.erase f)

lemma ks_col_le (a : Fin m → F) (ha : Function.Injective a) (hk : 1 ≤ k) (j : Fin m) (v : F)
    (B : Finset (Fin k → F)) (hB : ∀ s ∈ B, ev s (a j) = v) :
    B.card ≤ Fintype.card F ^ (k - 1) := by
  have h := ks_interp_card (k := k) a ha {j} (by rw [card_singleton]; exact hk) (fun _ => v)
  rw [card_singleton] at h
  rw [← h]
  apply card_le_card
  intro s hs
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  intro j' hj'
  rw [mem_singleton] at hj'
  subst hj'
  exact hB s hs

lemma ks_hc2 (a : Fin m → F) (ha : Function.Injective a) (hk : 2 ≤ k) (y y' : Fin m × F)
    (hyy : y ≠ y') (B : Finset (Fin k → F))
    (hB : ∀ s ∈ B, ev s (a y.1) = y.2 ∧ ev s (a y'.1) = y'.2) :
    B.card ≤ Fintype.card F ^ (k - 2) := by
  by_cases h1 : y.1 = y'.1
  · rcases B.eq_empty_or_nonempty with h | ⟨s, hs⟩
    · simp [h]
    · exfalso
      obtain ⟨e1, e2⟩ := hB s hs
      apply hyy
      apply Prod.ext h1
      rw [← e1, ← e2, h1]
  · have h := ks_interp_card (k := k) a ha {y.1, y'.1} (by rw [card_pair h1]; omega)
      (fun j => if j = y.1 then y.2 else y'.2)
    rw [card_pair h1] at h
    rw [← h]
    apply card_le_card
    intro s hs
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    intro j hj
    rw [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [if_pos rfl]; exact (hB s hs).1
    · rw [if_neg (Ne.symm h1)]; exact (hB s hs).2

lemma ks_hK1 (a : Fin m → F) (ha : Function.Injective a) (f s : Fin k → F) (hs : s ≠ f)
    (C : Finset (Fin m)) (Y' : Finset (Fin m × F)) (hY' : Y' ⊆ YC a f C)
    (hmem : ∀ y ∈ Y', ev s (a y.1) = y.2) : Y'.card ≤ k - 1 := by
  calc Y'.card = (Y'.image Prod.fst).card := by
        rw [card_image_of_injOn]
        intro y hy y' hy' hyy'
        obtain ⟨j, -, rfl⟩ := mem_image.1 (hY' (mem_coe.1 hy))
        obtain ⟨j', -, rfl⟩ := mem_image.1 (hY' (mem_coe.1 hy'))
        simp only at hyy'
        rw [hyy']
    _ ≤ (univ.filter (fun j => ev s (a j) = ev f (a j))).card := by
        apply card_le_card
        intro j hj
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hj
        obtain ⟨j', -, rfl⟩ := mem_image.1 (hY' hy)
        rw [mem_filter]
        exact ⟨mem_univ _, hmem _ hy⟩
    _ ≤ k - 1 := ks_agree_card_le a ha hs

lemma ks_hK2 (a : Fin m → F) (ha : Function.Injective a) (f s : Fin k → F)
    (G : Finset (Fin k → F)) (hsG : s ∉ G) (Y' : Finset (Fin m × F)) (hY' : Y' ⊆ YG a f G)
    (hmem : ∀ y ∈ Y', ev s (a y.1) = y.2) : Y'.card ≤ (k - 1) * G.card := by
  calc Y'.card ≤ (((univ ×ˢ G).filter
          (fun p : Fin m × (Fin k → F) => ev s (a p.1) = ev p.2 (a p.1))).image
          (fun p => (p.1, ev p.2 (a p.1)))).card := by
        apply card_le_card
        intro y hy
        obtain ⟨g, hg, hy2⟩ := mem_biUnion.1 (hY' hy)
        obtain ⟨j, -, rfl⟩ := mem_image.1 hy2
        apply mem_image.2 ⟨(j, g), ?_, rfl⟩
        rw [mem_filter, mem_product]
        exact ⟨⟨mem_univ _, hg⟩, hmem _ hy⟩
    _ ≤ _ := card_image_le
    _ ≤ (k - 1) * G.card := ks_cover_count_le a ha G hsG

lemma ks_YG_lower (a : Fin m → F) (ha : Function.Injective a) (f : Fin k → F)
    (G : Finset (Fin k → F)) (hfG : f ∉ G) :
    G.card * (m - (k - 1)) ≤ (YG a f G).card + G.card ^ 2 * (k - 1) := by
  apply card_biUnion_lower
  · intro g hg
    rw [card_image_of_injective _ (fun j j' h => (Prod.ext_iff.1 h).1)]
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun j => ev g (a j) = ev f (a j))
    have h2 := ks_agree_card_le a ha (show g ≠ f by rintro rfl; exact hfG hg)
    rw [card_univ, Fintype.card_fin] at h1
    omega
  · intro g hg g' hg' hne
    calc _ ≤ ((univ.filter (fun j => ev g (a j) = ev g' (a j))).image
            (fun j => (j, ev g (a j)))).card := by
          apply card_le_card
          intro y hy
          rw [mem_inter] at hy
          obtain ⟨j, -, rfl⟩ := mem_image.1 hy.1
          obtain ⟨j', -, hjj⟩ := mem_image.1 hy.2
          simp only [Prod.mk.injEq] at hjj
          obtain ⟨rfl, hv⟩ := hjj
          exact mem_image.2 ⟨j', by rw [mem_filter]; exact ⟨mem_univ _, hv.symm⟩, rfl⟩
      _ ≤ _ := card_image_le
      _ ≤ k - 1 := ks_agree_card_le a ha hne

lemma ks_YG_upper (f : Fin k → F) (a : Fin m → F) (G : Finset (Fin k → F)) :
    (YG a f G).card ≤ G.card * m := by
  calc (YG a f G).card ≤ ∑ g ∈ G, ((univ.filter (fun j => ¬ ev g (a j) = ev f (a j))).image
        (fun j => (j, ev g (a j)))).card := card_biUnion_le
    _ ≤ ∑ g ∈ G, m := by
        apply sum_le_sum; intro g _
        calc _ ≤ _ := card_image_le
          _ ≤ (univ : Finset (Fin m)).card := card_filter_le _ _
          _ = m := by simp
    _ = G.card * m := by simp

lemma ks_cands_card (a : Fin m → F) (ha : Function.Injective a) (hk : 1 ≤ k) (f : Fin k → F) :
    (cands a f).card ≤ m * Fintype.card F ^ (k - 1) := by
  calc (cands a f).card ≤ (univ.biUnion
        (fun j : Fin m => univ.filter (fun c : Fin k → F => ev c (a j) = ev f (a j)))).card := by
        apply card_le_card; intro g hg
        simp only [cands, mem_filter, mem_univ, true_and] at hg
        obtain ⟨-, j, hj⟩ := hg
        exact mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨mem_univ _, hj⟩⟩
    _ ≤ ∑ j : Fin m, (univ.filter (fun c : Fin k → F => ev c (a j) = ev f (a j))).card :=
        card_biUnion_le
    _ ≤ ∑ _j : Fin m, Fintype.card F ^ (k - 1) := by
        apply sum_le_sum; intro j _
        exact ks_col_le a ha hk j _ _ (fun s hs => (mem_filter.1 hs).2)
    _ = _ := by simp

/-- Deterministic error reduction (events E1 / E2). -/
lemma err_cases (a : Fin m → F) (ha : Function.Injective a) (hk : 2 ≤ k) (r0 : ℕ)
    (S : Finset (Fin k → F))
    (herr : {x | DDdeclared (ksMem a) (↑S : Set (Fin k → F)) x} ≠ (↑S : Set (Fin k → F))) :
    ∃ f ∈ (univ : Finset (Fin k → F)),
      (∃ C ∈ (univ : Finset (Fin m)).powersetCard (m + 1 - (k - 1) * r0),
          Aev a f ∅ (YC a f C) S) ∨
      (∃ G ∈ (cands a f).powersetCard r0, Aev a f G (YG a f G) S) := by
  classical
  obtain ⟨i, hi, hund⟩ : ∃ i ∈ S, ¬ DDdeclared (ksMem a) (↑S : Set (Fin k → F)) i := by
    by_contra hcon
    push_neg at hcon
    apply herr
    ext x
    simp only [Set.mem_ofPred_eq, mem_coe]
    exact ⟨fun hx => dd_sound _ _ hx, fun hx => hcon x hx⟩
  refine ⟨i, mem_univ _, ?_⟩
  rcases ks_dd_error_cases a (↑S : Set (Fin k → F)) ((k - 1) * r0) (mem_coe.2 hi) hund with
    h1 | ⟨Q, hQ, hQm⟩
  · left
    have key : ∀ P : Finset (Fin m), P.card < (k - 1) * r0 →
        (∀ j, j ∉ P → ∃ s ∈ S, ev s (a j) = ev i (a j) ∧ s ≠ i) →
        ∃ C ∈ (univ : Finset (Fin m)).powersetCard (m + 1 - (k - 1) * r0),
          Aev a i ∅ (YC a i C) S := by
      intro P hP hPm
      have hNP : (univ \ P).card = m - P.card := by
        rw [card_univ_sdiff, Fintype.card_fin]
      obtain ⟨C, hCsub, hCcard⟩ := exists_subset_card_eq
        (show m + 1 - (k - 1) * r0 ≤ (univ \ P).card by rw [hNP]; omega)
      refine ⟨C, mem_powersetCard.2 ⟨subset_univ _, hCcard⟩, hi, by simp, ?_⟩
      intro y hy
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      obtain ⟨s, hs, hsj, hsi⟩ := hPm j (mem_sdiff.1 (hCsub hj)).2
      exact ⟨s, mem_erase.2 ⟨hsi, hs⟩, hsj⟩
    refine key _ h1 ?_
    intro j hjP
    simp only [mem_filter, mem_univ, true_and, not_forall] at hjP
    obtain ⟨s, hs, hsj, hsi⟩ := hjP
    exact ⟨s, mem_coe.1 hs, hsj, hsi⟩
  · right
    set M := univ.filter (fun g => g ∉ S ∧ PD (ksMem a) (↑S : Set (Fin k → F)) g ∧
      ∃ j ∈ Q, ev g (a j) = ev i (a j))
    have hQM : Q ⊆ M.biUnion (fun g => univ.filter (fun j => ev g (a j) = ev i (a j))) := by
      intro j hj
      obtain ⟨g, hgS, hgPD, hgj⟩ := hQm j hj
      exact mem_biUnion.2 ⟨g, mem_filter.2 ⟨mem_univ _, hgS, hgPD, j, hj, hgj⟩,
        mem_filter.2 ⟨mem_univ _, hgj⟩⟩
    have hcard : (k - 1) * r0 ≤ (k - 1) * M.card := by
      rw [← hQ]
      calc Q.card ≤ _ := card_le_card hQM
        _ ≤ ∑ g ∈ M, (univ.filter (fun j => ev g (a j) = ev i (a j))).card := card_biUnion_le
        _ ≤ ∑ _g ∈ M, (k - 1) := by
            apply sum_le_sum; intro g hg
            exact ks_single_masker_le a ha _ (mem_coe.2 hi) (mem_filter.1 hg).2.1
        _ = (k - 1) * M.card := by simp [mul_comm]
    have hr0 : r0 ≤ M.card := Nat.le_of_mul_le_mul_left hcard (by omega)
    obtain ⟨G, hGsub, hGcard⟩ := exists_subset_card_eq hr0
    have hGM : ∀ g ∈ G, g ∉ S ∧ PD (ksMem a) (↑S : Set (Fin k → F)) g ∧
        ∃ j ∈ Q, ev g (a j) = ev i (a j) := fun g hg => (mem_filter.1 (hGsub hg)).2
    refine ⟨G, mem_powersetCard.2 ⟨?_, hGcard⟩, hi, fun g hg => (hGM g hg).1, ?_⟩
    · intro g hg
      obtain ⟨hgS, -, j, -, hj⟩ := hGM g hg
      simp only [cands, mem_filter, mem_univ, true_and]
      exact ⟨by rintro rfl; exact hgS hi, j, hj⟩
    · intro y hy
      obtain ⟨g, hg, hy2⟩ := mem_biUnion.1 hy
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hy2
      have hjne : ¬ ev g (a j) = ev i (a j) := (mem_filter.1 hj).2
      obtain ⟨-, hPD, -⟩ := hGM g hg
      obtain ⟨s, hs, hsj⟩ := hPD (j, ev g (a j)) rfl
      refine ⟨s, mem_erase.2 ⟨?_, mem_coe.1 hs⟩, hsj⟩
      rintro rfl
      exact hjne hsj.symm

/-- One union-bound term: conditioning + coverage lemma + numeric core. -/
lemma term_bound (a : Fin m → F) (ha : Function.Injective a) (hk : 2 ≤ k) (d K : ℕ) (lam : ℝ)
    (hlam : 0 < lam) (f : Fin k → F) (G : Finset (Fin k → F)) (hfG : f ∉ G)
    (Y : Finset (Fin m × F))
    (hK : ∀ s, s ≠ f → s ∉ G → ∀ Y' ⊆ Y, (∀ y ∈ Y', ev s (a y.1) = y.2) → Y'.card ≤ K)
    (hd : 2 ≤ d) (gmax Ymax : ℕ) (hG : G.card ≤ gmax) (hY : Y.card ≤ Ymax)
    (h1 : ((d : ℝ) - 1) * (Fintype.card F : ℝ) ^ (k - 1) ≤ lam * ((Fintype.card F : ℝ) ^ k - 1
      - gmax - (Ymax : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ (k - 2) - ((d : ℝ) - 1)
      - (Fintype.card F : ℝ) ^ (k - 1)))
    (h2 : (Fintype.card F : ℝ) ^ k ≤ 2 * ((d : ℝ) - 1) * (Fintype.card F : ℝ) ^ (k - 1))
    (h3 : 2 * ((d : ℝ) - 1) * ((Ymax : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ (k - 2)) ≤
      ((Fintype.card F : ℝ) ^ k - 1 - gmax - ((d : ℝ) - 1)) * (1 - Real.exp (-(1 / 2))) ^ K) :
    uprob (univ : Finset (Fin k → F)) d (Aev a f G Y) ≤
      (d : ℝ) / (Fintype.card (Fin k → F) : ℝ) * (2 * (1 - Real.exp (-lam)) ^ Y.card) := by
  classical
  refine le_trans (uprob_erase d f G hfG (Cov a Y)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcardU : (univ : Finset (Fin k → F)).card = Fintype.card F ^ k := by simp
  have hfG' : (insert f G).card = G.card + 1 := card_insert_of_notMem hfG
  have hle : G.card + 1 ≤ Fintype.card F ^ k := by
    rw [← hfG', ← hcardU]; exact card_le_card (subset_univ _)
  have hVcard : (univ \ insert f G).card = Fintype.card F ^ k - (G.card + 1) := by
    rw [card_sdiff_of_subset (subset_univ _), hcardU, hfG']
  have hvR : ((univ \ insert f G).card : ℝ) = (Fintype.card F : ℝ) ^ k - G.card - 1 := by
    rw [hVcard, Nat.cast_sub hle]; push_cast; ring
  have hnR : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hGR : (G.card : ℝ) ≤ gmax := by exact_mod_cast hG
  have hYR : ((Y.card ^ 2 * Fintype.card F ^ (k - 2) : ℕ) : ℝ) ≤
      (Ymax : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ (k - 2) := by
    push_cast
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hY) 2
  have hc0K : 0 ≤ (1 - Real.exp (-(1 / 2))) ^ K := by
    apply pow_nonneg; rw [sub_nonneg]; exact Real.exp_le_one_iff.2 (by norm_num)
  have hd1R : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hbpos : (0 : ℝ) < ((Fintype.card F ^ (k - 1) : ℕ) : ℝ) := by positivity
  obtain ⟨hV, ht, hfin⟩ := num_core ((univ \ insert f G).card : ℝ)
    ((Y.card ^ 2 * Fintype.card F ^ (k - 2) : ℕ) : ℝ)
    ((Fintype.card F ^ (k - 1) : ℕ) : ℝ) lam (d - 1) K Y.card hbpos (by omega) (by positivity)
    hlam
    (by
      rw [hnR, hvR]; push_cast
      push_cast at hYR
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hlam.le)
      linarith)
    (by
      rw [hnR, hvR]; push_cast
      have : (0 : ℝ) ≤ G.card := by positivity
      linarith)
    (by
      rw [hnR, hvR]
      calc 2 * ((d : ℝ) - 1) * ((Y.card ^ 2 * Fintype.card F ^ (k - 2) : ℕ) : ℝ)
          ≤ 2 * ((d : ℝ) - 1) * ((Ymax : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ (k - 2)) :=
            mul_le_mul_of_nonneg_left hYR (by linarith)
        _ ≤ _ := h3
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ hc0K
            linarith)
  have hcov := coverage_bound (univ \ insert f G) (d - 1) Y (fun y s => ev s (a y.1) = y.2) K
    (Fintype.card F ^ (k - 1)) (Fintype.card F ^ (k - 2))
    (by
      intro s hs Y' hY' hmem
      rw [mem_sdiff, mem_insert, not_or] at hs
      exact hK s hs.2.1 hs.2.2 Y' hY' hmem)
    (by
      intro y _ B _ hB
      exact ks_col_le a ha (by omega) y.1 y.2 B hB)
    (by
      intro y _ y' _ hyy B _ hB
      exact ks_hc2 a ha hk y y' hyy B hB)
    (by omega) (Nat.one_le_pow _ _ hq1)
    (by exact_mod_cast hV) ht
  exact hcov.trans hfin

end KSInst

open Classical in
/-- DD error probability on the Kautz–Singleton design with evaluation points `a`, for a uniformly
random `d`-subset `S` of the `q^k` items: the DD output (set of declared items) differs from `S`. -/
noncomputable def ddErrProb {F : Type*} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) {m : ℕ}
    (a : Fin m → F) (d : ℕ) : ℝ :=
  uprob (Finset.univ : Finset (Fin k → F)) d
    (fun S => {x | DDdeclared (ksMem a) (↑S : Set (Fin k → F)) x} ≠ (↑S : Set (Fin k → F)))

lemma pow_le_two_pow_mul (p : ℝ) (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (a b c : ℕ) (h : b ≤ a + c) :
    p ^ a ≤ 2 ^ c * p ^ b := by
  have hp0 : 0 < p := by linarith
  calc p ^ a = p ^ a * 1 := by ring
    _ ≤ p ^ a * (2 * p) ^ c :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
    _ = 2 ^ c * p ^ (a + c) := by rw [mul_pow, pow_add]; ring
    _ ≤ 2 ^ c * p ^ b := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0.le hp1 h) (by positivity)

/-- Finite (non-asymptotic) DD error bound: union bound over E1 and E2. -/
lemma err_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m : ℕ}
    (a : Fin m → F) (ha : Function.Injective a) (hk : 2 ≤ k) (d r0 : ℕ) (hr0 : 1 ≤ r0)
    (lam : ℝ) (hlam : 0 < lam) (hps : 1 / 2 ≤ 1 - Real.exp (-lam)) (hd : 2 ≤ d)
    (hUm : (k - 1) * r0 ≤ m)
    (h1 : ((d : ℝ) - 1) * (Fintype.card F : ℝ) ^ (k - 1) ≤ lam * ((Fintype.card F : ℝ) ^ k - 1
      - ((r0 : ℕ) : ℝ) - (((r0 * m : ℕ) : ℝ)) ^ 2 * (Fintype.card F : ℝ) ^ (k - 2) - ((d : ℝ) - 1)
      - (Fintype.card F : ℝ) ^ (k - 1)))
    (h2 : (Fintype.card F : ℝ) ^ k ≤ 2 * ((d : ℝ) - 1) * (Fintype.card F : ℝ) ^ (k - 1))
    (h3 : 2 * ((d : ℝ) - 1) * ((((r0 * m : ℕ) : ℝ)) ^ 2 * (Fintype.card F : ℝ) ^ (k - 2)) ≤
      ((Fintype.card F : ℝ) ^ k - 1 - ((r0 : ℕ) : ℝ) - ((d : ℝ) - 1)) *
        (1 - Real.exp (-(1 / 2))) ^ ((k - 1) * r0)) :
    ddErrProb k a d ≤ (d : ℝ) * (2 * 2 ^ ((k - 1) * r0) * (m : ℝ) ^ ((k - 1) * r0) *
        (1 - Real.exp (-lam)) ^ m +
      2 * 2 ^ (r0 * (k - 1) + r0 ^ 2 * (k - 1)) * ((m : ℝ) * (Fintype.card F : ℝ) ^ (k - 1)) ^ r0 *
        (1 - Real.exp (-lam)) ^ (r0 * m)) := by
  classical
  set ps := 1 - Real.exp (-lam) with hps_def
  set U0 := (k - 1) * r0 with hU0
  set B := r0 * (k - 1) + r0 ^ 2 * (k - 1) with hB
  have hU1 : 1 ≤ U0 := Nat.mul_pos (by omega) hr0
  have hps1 : ps ≤ 1 := by have := Real.exp_pos (-lam); linarith
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  set N := Fintype.card (Fin k → F) with hNdef
  have hN : (N : ℝ) = (Fintype.card F : ℝ) ^ k := by simp [N]
  have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
  have hmr : m ≤ r0 * m := Nat.le_mul_of_pos_left m hr0
  have hT1 : ∀ f : Fin k → F, ∀ C ∈ (univ : Finset (Fin m)).powersetCard (m + 1 - U0),
      uprob (univ : Finset (Fin k → F)) d (Aev a f ∅ (YC a f C)) ≤
        d / N * (2 * (2 ^ U0 * ps ^ m)) := by
    intro f C hC
    have hCc := (mem_powersetCard.1 hC).2
    have hYc : (YC a f C).card = m + 1 - U0 := by
      rw [YC, card_image_of_injective _ (fun j j' h => (Prod.ext_iff.1 h).1), hCc]
    refine (term_bound a ha hk d U0 lam hlam f ∅ (by simp) (YC a f C) ?_ hd r0 (r0 * m)
      (by simp) ?_ h1 h2 h3).trans ?_
    · intro s hs _ Y' hY' hmem
      exact (ks_hK1 a ha f s hs C Y' hY' hmem).trans (Nat.le_mul_of_pos_right _ hr0)
    · rw [hYc]; omega
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hYc]
      have := pow_le_two_pow_mul ps hps hps1 (m + 1 - U0) m U0 (by omega)
      linarith
  have hT2 : ∀ f : Fin k → F, ∀ G ∈ (cands a f).powersetCard r0,
      uprob (univ : Finset (Fin k → F)) d (Aev a f G (YG a f G)) ≤
        d / N * (2 * (2 ^ B * ps ^ (r0 * m))) := by
    intro f G hG
    obtain ⟨hGsub, hGc⟩ := mem_powersetCard.1 hG
    have hfG : f ∉ G := fun hf => by have := hGsub hf; simp [cands] at this
    refine (term_bound a ha hk d U0 lam hlam f G hfG (YG a f G) ?_ hd r0 (r0 * m) hGc.le ?_
      h1 h2 h3).trans ?_
    · intro s _ hsG Y' hY' hmem
      have := ks_hK2 a ha f s G hsG Y' hY' hmem
      rw [hGc] at this; exact this
    · have := ks_YG_upper f a G; rw [hGc] at this; exact this
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hlow := ks_YG_lower a ha f G hfG
      rw [hGc] at hlow
      have hBm : r0 * m ≤ (YG a f G).card + B := by
        have : r0 * m ≤ r0 * (m - (k - 1)) + r0 * (k - 1) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
        rw [hB]; linarith
      have := pow_le_two_pow_mul ps hps hps1 _ _ B hBm
      linarith
  have hCs : ((univ : Finset (Fin m)).powersetCard (m + 1 - U0)).card ≤ m ^ U0 := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    have e : m + 1 - U0 = m - (U0 - 1) := by omega
    rw [e, Nat.choose_symm (by omega)]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hGs : ∀ f : Fin k → F, ((cands a f).powersetCard r0).card ≤
      (m * Fintype.card F ^ (k - 1)) ^ r0 := by
    intro f
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (ks_cands_card a ha (by omega) f) _)
  unfold ddErrProb
  calc uprob (univ : Finset (Fin k → F)) d _
      ≤ ∑ f ∈ (univ : Finset (Fin k → F)), uprob (univ : Finset (Fin k → F)) d (fun S =>
          (∃ C ∈ (univ : Finset (Fin m)).powersetCard (m + 1 - U0), Aev a f ∅ (YC a f C) S) ∨
          (∃ G ∈ (cands a f).powersetCard r0, Aev a f G (YG a f G) S)) :=
        uprob_le_sum _ _ _ _ _ (fun S hS => err_cases a ha hk r0 S hS)
    _ ≤ ∑ _f ∈ (univ : Finset (Fin k → F)), ((m : ℝ) ^ U0 * (d / N * (2 * (2 ^ U0 * ps ^ m))) +
          ((m : ℝ) * (Fintype.card F : ℝ) ^ (k - 1)) ^ r0 *
            (d / N * (2 * (2 ^ B * ps ^ (r0 * m))))) := by
        apply sum_le_sum; intro f _
        refine (uprob_or _ _ _ _).trans (add_le_add ?_ ?_)
        · refine (uprob_le_sum _ _ _ _ (fun C => Aev a f ∅ (YC a f C)) (fun S h => h)).trans ?_
          refine (sum_le_card_nsmul _ _ _ (hT1 f)).trans ?_
          rw [nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hCs
        · refine (uprob_le_sum _ _ _ _ (fun G => Aev a f G (YG a f G)) (fun S h => h)).trans ?_
          refine (sum_le_card_nsmul _ _ _ (hT2 f)).trans ?_
          rw [nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hGs f
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← hNdef]
        field_simp

lemma num_ineq (l t : ℝ) (h1 : 0 < t) (h2 : t ≤ 1 / 8) (h3 : l < 108304247 / 156250000) :
    l + t / 4 ≤ (l + t) * (1 - t / 2) := by
  nlinarith

lemma choose_s_gen (l : ℝ) (hl : 0 < l) (k : ℝ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 8 ∧
    (k - 1 + s) / (l - s) + ((k - 1) / l + k * ε) * s / (4 * l) <
      (k - 1) / l + k * ε / 2 := by
  have hc : ContinuousAt (fun s : ℝ => (k - 1 + s) / (l - s) +
      ((k - 1) / l + k * ε) * s / (4 * l)) 0 :=
    ((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
      (by simpa using hl.ne')).add
      ((continuousAt_const.mul continuousAt_id).div_const _)
  have hlt : (fun s : ℝ => (k - 1 + s) / (l - s) +
      ((k - 1) / l + k * ε) * s / (4 * l)) 0 <
      (k - 1) / l + k * ε / 2 := by
    have : 0 < k * ε / 2 := by have := mul_pos (by linarith : (0 : ℝ) < k) hε; linarith
    simp only [add_zero, sub_zero, mul_zero, zero_div]; linarith
  have hev := Filter.Tendsto.eventually_lt_const hlt hc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (r / 2) (1 / 8), by positivity, min_le_right _ _, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)

lemma choose_s (k : ℝ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 8 ∧
    (k - 1 + s) / (Real.log 2 - s) + ((k - 1) / Real.log 2 + k * ε) * s / (4 * Real.log 2) <
      (k - 1) / Real.log 2 + k * ε / 2 :=
  choose_s_gen (Real.log 2) (Real.log_pos one_lt_two) k hk ε hε

lemma ps_facts (s : ℝ) (hs : 0 < s) : 1 / 2 ≤ 1 - Real.exp (-(Real.log 2 + s)) ∧
    1 - Real.exp (-(Real.log 2 + s)) < 1 ∧
    Real.log 2 - s ≤ -Real.log (1 - Real.exp (-(Real.log 2 + s))) := by
  have he : Real.exp (-(Real.log 2 + s)) = Real.exp (-s) / 2 := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log two_pos]; ring
  have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 1 - s ≤ Real.exp (-s) := by have := Real.add_one_le_exp (-s); linarith
  have h3 := Real.exp_pos (-s)
  rw [he]
  refine ⟨by linarith, by linarith, ?_⟩
  have hp : 1 - Real.exp (-s) / 2 ≤ (1 + s) / 2 := by linarith
  have hpos : 0 < 1 - Real.exp (-s) / 2 := by linarith
  have h4 := Real.log_le_log hpos hp
  have h5 : Real.log ((1 + s) / 2) = Real.log (1 + s) - Real.log 2 :=
    Real.log_div (by linarith) (by norm_num)
  have h6 : Real.log (1 + s) ≤ s := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + s by linarith); linarith
  linarith

set_option maxHeartbeats 2000000 in
/-- For every fixed `k ≥ 2` and `ε > 0` there is a block-length rule `m = mOf q` such that,
whenever `q = |F|` is large and `d/q` is close to `ln 2` (i.e. `q/d → 1/ln 2`), the KS design with any `m`
distinct evaluation points uses `T = m q ≤ ((1-1/k)/ln 2 + ε) d log₂ N` tests (`N = q^k`) and the DD
error probability is at most `δ`. -/
theorem ks_dd_achievability (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ mOf : ℕ → ℕ, ∀ δ : ℝ, 0 < δ → ∃ Q0 : ℕ, ∃ ξ : ℝ, 0 < ξ ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (d : ℕ),
        Q0 ≤ Fintype.card F →
        |(d : ℝ) / (Fintype.card F : ℝ) - Real.log 2| ≤ ξ →
        mOf (Fintype.card F) ≤ Fintype.card F ∧
        ((mOf (Fintype.card F) * Fintype.card F : ℕ) : ℝ) ≤
          ((1 - 1 / (k : ℝ)) / Real.log 2 + ε) * (d : ℝ) *
            Real.logb 2 ((Fintype.card F : ℝ) ^ k) ∧
        ∀ a : Fin (mOf (Fintype.card F)) → F, Function.Injective a →
          ddErrProb k a d ≤ δ := by
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  norm_num at hl2a hl2b
  have hl2 : 0 < Real.log 2 := by linarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkε : 0 < (k : ℝ) * ε := mul_pos (by linarith) hε
  obtain ⟨s, hs0, hs8, hsC⟩ := choose_s (k : ℝ) hkR ε hε
  obtain ⟨hpsh, hps1, hL⟩ := ps_facts s hs0
  set lam : ℝ := Real.log 2 + s with hlam
  have hlam0 : 0 < lam := by linarith
  set ps : ℝ := 1 - Real.exp (-lam) with hps
  have hps0 : 0 < ps := by linarith
  set L : ℝ := -Real.log ps with hLdef
  have hLpos : 0 < L := by linarith
  set C : ℝ := ((k : ℝ) - 1 + s) / L with hC
  have hCpos : 0 < C := div_pos (by linarith) hLpos
  have hCL : C * L = (k : ℝ) - 1 + s := by rw [hC]; field_simp
  set r0 : ℕ := ⌈2 / s⌉₊ with hr0
  have hr0s : 2 ≤ s * r0 := by
    have := Nat.le_ceil (2 / s); rw [div_le_iff₀ hs0] at this; linarith
  have hr0pos : (0 : ℝ) < r0 := by
    by_contra h; push_neg at h; nlinarith
  have hr01 : 1 ≤ r0 := Nat.cast_pos.1 hr0pos
  set U0 : ℕ := (k - 1) * r0 with hU0
  set B : ℕ := r0 * (k - 1) + r0 ^ 2 * (k - 1) with hB
  set α : ℝ := s / (2 * ((U0 : ℝ) + r0 + 1)) with hα
  have hden : 0 < 2 * ((U0 : ℝ) + r0 + 1) := by positivity
  have hαpos : 0 < α := div_pos hs0 hden
  have hαU : α * U0 ≤ s / 2 := by
    rw [hα, div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
    have : (0 : ℝ) ≤ r0 := by positivity
    nlinarith
  have hαr : α * r0 ≤ s / 2 := by
    rw [hα, div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
    have : (0 : ℝ) ≤ U0 := by positivity
    nlinarith
  have hα1 : α ≤ s / 2 := by
    rw [hα, div_le_div_iff₀ hden (by norm_num)]
    have : (0 : ℝ) ≤ U0 := by positivity
    nlinarith
  set Kc : ℝ := (1 - Real.exp (-(1 / 2))) ^ U0 with hKc
  have hc0 : 0 < 1 - Real.exp (-(1 / 2)) := by
    have h := Real.exp_lt_exp.2 (show (-(1 / 2) : ℝ) < 0 by norm_num)
    rw [Real.exp_zero] at h; linarith
  have hKc0 : 0 < Kc := pow_pos hc0 _
  have hKc1 : Kc ≤ 1 := pow_le_one₀ hc0.le (by have := Real.exp_pos (-(1 / 2)); linarith)
  refine ⟨fun q => ⌈C * Real.log q⌉₊, ?_⟩
  intro δ hδ
  have e3 : ∀ᶠ X : ℝ in Filter.atTop, C * Real.log X ≤ X ^ α / 2 := by
    have hb := (isLittleO_log_rpow_atTop hαpos).bound (show (0 : ℝ) < 1 / (2 * C) by positivity)
    filter_upwards [hb, Filter.eventually_ge_atTop 1] with X hX hX1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hX
    have := le_abs_self (Real.log X)
    calc C * Real.log X ≤ C * (1 / (2 * C) * X ^ α) :=
          mul_le_mul_of_nonneg_left (by linarith) hCpos.le
      _ = X ^ α / 2 := by field_simp
  have e8 : ∀ᶠ X : ℝ in Filter.atTop,
      ((2 : ℝ) ^ (U0 + 1) + 2 ^ (B + 1)) * X ^ (-(s / 2)) < δ :=
    Filter.Tendsto.eventually_lt_const (by rw [mul_zero]; exact hδ)
      ((tendsto_rpow_neg_atTop (by positivity : 0 < s / 2)).const_mul _)
  have hev : ∀ᶠ X : ℝ in Filter.atTop,
      8 / s ≤ X ∧ 1 + (r0 : ℝ) ≤ X ∧ C * Real.log X ≤ X ^ α / 2 ∧ 2 ≤ X ^ α ∧
      4 * (r0 : ℝ) ^ 2 / Kc ≤ X ^ ((1 : ℝ) / 2) ∧ (U0 : ℝ) / C ≤ Real.log X ∧
      2 / ((k : ℝ) * ε) ≤ Real.log X ∧
      ((2 : ℝ) ^ (U0 + 1) + 2 ^ (B + 1)) * X ^ (-(s / 2)) < δ := by
    filter_upwards [Filter.eventually_ge_atTop (8 / s), Filter.eventually_ge_atTop (1 + (r0 : ℝ)),
      e3, (tendsto_rpow_atTop hαpos).eventually_ge_atTop 2,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (4 * (r0 : ℝ) ^ 2 / Kc),
      Real.tendsto_log_atTop.eventually_ge_atTop ((U0 : ℝ) / C),
      Real.tendsto_log_atTop.eventually_ge_atTop (2 / ((k : ℝ) * ε)), e8]
      with X h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨Q0, hQ0⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨Q0, s / 4, by positivity, ?_⟩
  intro F _ _ _ d hQ hdq
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hQ0 _ hQ
  beta_reduce
  set q := Fintype.card F with hqdef
  set X : ℝ := (q : ℝ) with hX
  set m := ⌈C * Real.log X⌉₊ with hm
  have h8s : (64 : ℝ) ≤ 8 / s := by rw [le_div_iff₀ hs0]; linarith
  have hX64 : (64 : ℝ) ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hXs : 8 ≤ s * X := by rw [div_le_iff₀ hs0] at e1; linarith
  have hlogpos : 0 < Real.log X := lt_of_lt_of_le (by positivity) e7
  have hCl0 : 0 ≤ C * Real.log X := mul_nonneg hCpos.le hlogpos.le
  have hm_lt : (m : ℝ) < C * Real.log X + 1 := Nat.ceil_lt_add_one hCl0
  have hm_ge : C * Real.log X ≤ m := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ X ^ α := by linarith
  have hXα : X ^ α ≤ X := by
    calc X ^ α ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X
  have hUm : U0 ≤ m := by
    have : (U0 : ℝ) ≤ C * Real.log X := by rw [div_le_iff₀ hCpos] at e6; linarith
    exact_mod_cast this.trans hm_ge
  have hm2 : 4 * ((r0 : ℝ) * m) ^ 2 ≤ Kc * X := by
    have hsq : X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) = X := by
      rw [← Real.rpow_add hXpos]; norm_num
    have hmm : (m : ℝ) ^ 2 ≤ X ^ ((1 : ℝ) / 2) := by
      calc (m : ℝ) ^ 2 ≤ (X ^ α) ^ 2 := pow_le_pow_left₀ (by positivity) hm_le 2
        _ = X ^ (α + α) := by rw [Real.rpow_add hXpos]; ring
        _ ≤ X ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [div_le_iff₀ hKc0] at e5
    have hh : 0 ≤ X ^ ((1 : ℝ) / 2) := by positivity
    calc 4 * ((r0 : ℝ) * m) ^ 2 = 4 * (r0 : ℝ) ^ 2 * (m : ℝ) ^ 2 := by ring
      _ ≤ X ^ ((1 : ℝ) / 2) * Kc * X ^ ((1 : ℝ) / 2) :=
          mul_le_mul e5 hmm (by positivity) (by positivity)
      _ = Kc * (X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2)) := by ring
      _ = Kc * X := by rw [hsq]
  -- d bounds
  have hdq' := abs_le.1 hdq
  have hdhi : (d : ℝ) ≤ (Real.log 2 + s / 4) * X := by
    have h : (d : ℝ) / X ≤ Real.log 2 + s / 4 := by linarith [hdq'.2]
    rwa [div_le_iff₀ hXpos] at h
  have hdlo : (Real.log 2 - s / 4) * X ≤ d := by
    have h : Real.log 2 - s / 4 ≤ (d : ℝ) / X := by linarith [hdq'.1]
    rwa [le_div_iff₀ hXpos] at h
  have hdX : (d : ℝ) ≤ X := by
    have : (Real.log 2 + s / 4) * X ≤ 1 * X :=
      mul_le_mul_of_nonneg_right (by linarith) hXpos.le
    linarith
  have hd2R : (2 : ℝ) ≤ d := by
    have : (1 / 2) * X ≤ (Real.log 2 - s / 4) * X :=
      mul_le_mul_of_nonneg_right (by linarith) hXpos.le
    linarith
  have hd2 : 2 ≤ d := by exact_mod_cast hd2R
  refine ⟨?_, ?_, ?_⟩
  · -- m ≤ q
    have : (m : ℝ) ≤ q := hm_le.trans hXα
    exact_mod_cast this
  · -- test budget
    rw [Real.logb, Real.log_pow]
    push_cast
    set A : ℝ := ((k : ℝ) - 1) / Real.log 2 + k * ε with hA
    have hApos : 0 < A := by
      have : 0 ≤ ((k : ℝ) - 1) / Real.log 2 := div_nonneg (by linarith) hl2.le
      linarith
    have hCle : C ≤ ((k : ℝ) - 1 + s) / (Real.log 2 - s) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) hL
    have hlog : 1 / Real.log X ≤ (k : ℝ) * ε / 2 := by
      rw [div_le_iff₀ hkε] at e7
      rw [div_le_iff₀ hlogpos]; linarith
    have hcoef : C + 1 / Real.log X ≤ A - A * s / (4 * Real.log 2) := by
      have : A * s / (4 * Real.log 2) = ((k - 1) / Real.log 2 + k * ε) * s / (4 * Real.log 2) := by
        rw [hA]
      linarith
    have hcl : C * Real.log X + 1 ≤ (A - A * s / (4 * Real.log 2)) * Real.log X := by
      have := mul_le_mul_of_nonneg_right hcoef hlogpos.le
      rwa [add_mul, one_div_mul_cancel hlogpos.ne'] at this
    have hmX : (m : ℝ) * X ≤ (C * Real.log X + 1) * X :=
      mul_le_mul_of_nonneg_right hm_lt.le hXpos.le
    have h2' : (C * Real.log X + 1) * X ≤
        (A - A * s / (4 * Real.log 2)) * (Real.log X * X) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcl hXpos.le
    have h3' : (A - A * s / (4 * Real.log 2)) * (Real.log X * X) ≤
        A * d * Real.log X / Real.log 2 := by
      have e : (A - A * s / (4 * Real.log 2)) * (Real.log X * X) =
          A * ((Real.log 2 - s / 4) * X) * Real.log X / Real.log 2 := by
        field_simp
      rw [e]
      apply div_le_div_of_nonneg_right _ hl2.le
      apply mul_le_mul_of_nonneg_right _ hlogpos.le
      exact mul_le_mul_of_nonneg_left hdlo hApos.le
    have hR : ((1 - 1 / (k : ℝ)) / Real.log 2 + ε) * d * (k * Real.log X / Real.log 2) =
        A * d * Real.log X / Real.log 2 := by
      rw [hA]; field_simp
    rw [hR]
    linarith
  · intro a ha
    set P : ℝ := X ^ (k - 2) with hP
    have hP1 : 1 ≤ P := one_le_pow₀ hX1
    have hk1 : X ^ (k - 1) = X * P := by
      rw [hP, ← pow_succ']; congr 1; omega
    have hk2 : X ^ k = X ^ 2 * P := by
      rw [hP, ← pow_add]; congr 1; omega
    have hXP : X ≤ X * P := le_mul_of_one_le_right hXpos.le hP1
    have hXP0 : 0 ≤ X * P := by positivity
    have hsXP : 8 * (X * P) ≤ s * (X ^ 2 * P) := by
      have := mul_le_mul_of_nonneg_right hXs hXP0
      calc 8 * (X * P) ≤ s * X * (X * P) := this
        _ = s * (X ^ 2 * P) := by ring
    have hrm : ((r0 : ℝ) * m) ^ 2 * P ≤ X * P := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : Kc * X ≤ X := mul_le_of_le_one_left hXpos.le hKc1
      linarith [sq_nonneg ((r0 : ℝ) * m)]
    set n : ℝ := (d : ℝ) - 1 with hn
    have hn_le : n ≤ (Real.log 2 + s / 4) * X := by linarith
    have hnX : n ≤ X := by linarith
    have hn_ge : X / 2 ≤ n := by
      have : (1 / 2 + 1 / 64) * X ≤ (Real.log 2 - s / 4) * X :=
        mul_le_mul_of_nonneg_right (by linarith) hXpos.le
      linarith
    have hnum : Real.log 2 + s / 4 ≤ lam * (1 - s / 2) := by
      rw [hlam]; exact num_ineq _ _ hs0 hs8 hl2b
    have hE := err_bound a ha hk d r0 hr01 lam hlam0 hpsh hd2 hUm
      (by
        rw [hk1, hk2]; push_cast
        have hbr : (1 - s / 2) * (X ^ 2 * P) ≤
            X ^ 2 * P - 1 - r0 - (r0 * m) ^ 2 * P - n - X * P := by
          linarith
        have hX2P : 0 ≤ X ^ 2 * P := by positivity
        calc n * (X * P) ≤ ((Real.log 2 + s / 4) * X) * (X * P) :=
              mul_le_mul_of_nonneg_right hn_le hXP0
          _ = (Real.log 2 + s / 4) * (X ^ 2 * P) := by ring
          _ ≤ lam * (1 - s / 2) * (X ^ 2 * P) := mul_le_mul_of_nonneg_right hnum hX2P
          _ = lam * ((1 - s / 2) * (X ^ 2 * P)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hbr hlam0.le)
      (by
        rw [hk1, hk2]
        have := mul_le_mul_of_nonneg_right (show X ≤ 2 * n by linarith) hXP0
        calc X ^ 2 * P = X * (X * P) := by ring
          _ ≤ 2 * n * (X * P) := this)
      (by
        rw [hk2]; push_cast
        have hrm' : 2 * n * ((r0 * m) ^ 2 * P) ≤ Kc * (X ^ 2 * P) / 2 := by
          have h4 : ((r0 : ℝ) * m) ^ 2 ≤ Kc * X / 4 := by linarith
          have hn0 : 0 ≤ n := by linarith
          calc 2 * n * ((r0 * m) ^ 2 * P) ≤ 2 * X * ((Kc * X / 4) * P) := by
                apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h4 (by linarith))
                  (by positivity) (by linarith)
            _ = Kc * (X ^ 2 * P) / 2 := by ring
        have hX2P : 0 ≤ X ^ 2 * P := by positivity
        have hs2 : s * (X ^ 2 * P) ≤ (1 / 8) * (X ^ 2 * P) := mul_le_mul_of_nonneg_right hs8 hX2P
        have hb : X ^ 2 * P / 2 ≤ X ^ 2 * P - 1 - r0 - n := by linarith
        have := mul_le_mul_of_nonneg_right hb hKc0.le
        calc _ ≤ Kc * (X ^ 2 * P) / 2 := hrm'
          _ = X ^ 2 * P / 2 * Kc := by ring
          _ ≤ _ := this)
    refine hE.trans ?_
    -- asymptotic bookkeeping
    have hpsm : ps ^ m ≤ X ^ (-((k : ℝ) - 1 + s)) := by
      have hlogps : Real.log ps = -L := by rw [hLdef]; ring
      calc ps ^ m = Real.exp (Real.log ps) ^ m := by rw [Real.exp_log hps0]
        _ = Real.exp (m * Real.log ps) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (Real.log X * (-((k : ℝ) - 1 + s))) := by
            apply Real.exp_le_exp.2
            rw [hlogps, ← hCL]
            linarith [mul_le_mul_of_nonneg_right hm_ge hLpos.le]
        _ = X ^ (-((k : ℝ) - 1 + s)) := (Real.rpow_def_of_pos hXpos _).symm
    have hXk1 : X ^ (k - 1) = X ^ ((k : ℝ) - 1) := by
      rw [← Real.rpow_natCast]; congr 1; rw [Nat.cast_sub (by omega)]; simp
    have hq1 : X ^ (k - 1) * ps ^ m ≤ X ^ (-s) := by
      calc X ^ (k - 1) * ps ^ m ≤ X ^ ((k : ℝ) - 1) * X ^ (-((k : ℝ) - 1 + s)) := by
            rw [hXk1]; exact mul_le_mul_of_nonneg_left hpsm (by positivity)
        _ = X ^ (-s) := by rw [← Real.rpow_add hXpos]; ring_nf
    have hq2 : X * ps ^ m ≤ X ^ (-s) := by
      have : X ≤ X ^ (k - 1) := le_self_pow₀ hX1 (by omega)
      exact (mul_le_mul_of_nonneg_right this (by positivity)).trans hq1
    have hmU : (m : ℝ) ^ U0 ≤ X ^ (s / 2) := by
      calc (m : ℝ) ^ U0 ≤ (X ^ α) ^ U0 := pow_le_pow_left₀ (by positivity) hm_le _
        _ = X ^ (α * U0) := by rw [Real.rpow_mul hXpos.le, Real.rpow_natCast]
        _ ≤ X ^ (s / 2) := Real.rpow_le_rpow_of_exponent_le hX1 hαU
    have hT1 : (d : ℝ) * (2 * 2 ^ U0 * (m : ℝ) ^ U0 * ps ^ m) ≤ 2 ^ (U0 + 1) * X ^ (-(s / 2)) := by
      have hdps : (d : ℝ) * ps ^ m ≤ X ^ (-s) :=
        (mul_le_mul_of_nonneg_right hdX (by positivity)).trans hq2
      calc (d : ℝ) * (2 * 2 ^ U0 * (m : ℝ) ^ U0 * ps ^ m) =
            2 * 2 ^ U0 * (m : ℝ) ^ U0 * ((d : ℝ) * ps ^ m) := by ring
        _ ≤ 2 * 2 ^ U0 * X ^ (s / 2) * X ^ (-s) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hmU (by positivity)) hdps
              (by positivity) (by positivity)
        _ = 2 ^ (U0 + 1) * X ^ (-(s / 2)) := by
            rw [mul_assoc _ (X ^ (s / 2)), ← Real.rpow_add hXpos, pow_succ]; ring_nf
    have hT2 : (d : ℝ) * (2 * 2 ^ B * ((m : ℝ) * X ^ (k - 1)) ^ r0 * ps ^ (r0 * m)) ≤
        2 ^ (B + 1) * X ^ (-(s / 2)) := by
      have hbase : (m : ℝ) * (X ^ (k - 1) * ps ^ m) ≤ X ^ (α - s) := by
        calc (m : ℝ) * (X ^ (k - 1) * ps ^ m) ≤ X ^ α * X ^ (-s) :=
              mul_le_mul hm_le hq1 (by positivity) (by positivity)
          _ = X ^ (α - s) := by rw [← Real.rpow_add hXpos]; ring_nf
      have hpow : ((m : ℝ) * (X ^ (k - 1) * ps ^ m)) ^ r0 ≤ X ^ (-(3 / 2 : ℝ)) := by
        calc ((m : ℝ) * (X ^ (k - 1) * ps ^ m)) ^ r0 ≤ (X ^ (α - s)) ^ r0 :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ = X ^ ((α - s) * r0) := by rw [Real.rpow_mul hXpos.le, Real.rpow_natCast]
          _ ≤ X ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX1 (by rw [sub_mul]; linarith)
      have hfin : X * X ^ (-(3 / 2 : ℝ)) ≤ X ^ (-(s / 2)) := by
        calc X * X ^ (-(3 / 2 : ℝ)) = X ^ ((1 : ℝ) + (-(3 / 2 : ℝ))) := by
              rw [Real.rpow_add hXpos, Real.rpow_one]
          _ ≤ X ^ (-(s / 2)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      have e : ((m : ℝ) * X ^ (k - 1)) ^ r0 * ps ^ (r0 * m) =
          ((m : ℝ) * (X ^ (k - 1) * ps ^ m)) ^ r0 := by
        rw [mul_comm r0 m, pow_mul, ← mul_pow, mul_assoc]
      calc (d : ℝ) * (2 * 2 ^ B * ((m : ℝ) * X ^ (k - 1)) ^ r0 * ps ^ (r0 * m)) =
            2 * 2 ^ B * ((d : ℝ) * ((m : ℝ) * (X ^ (k - 1) * ps ^ m)) ^ r0) := by
            rw [mul_assoc (2 * 2 ^ B), e]; ring
        _ ≤ 2 * 2 ^ B * (X * X ^ (-(3 / 2 : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hdX hpow (by positivity) (by positivity)
        _ ≤ 2 * 2 ^ B * X ^ (-(s / 2)) := mul_le_mul_of_nonneg_left hfin (by positivity)
        _ = 2 ^ (B + 1) * X ^ (-(s / 2)) := by rw [pow_succ]; ring
    rw [mul_add]
    have := add_le_add hT1 hT2
    linarith

end KautzSingletonDD
