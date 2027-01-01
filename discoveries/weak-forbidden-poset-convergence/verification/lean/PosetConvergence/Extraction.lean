import PosetConvergence.Defs
import PosetConvergence.Isolation
import PosetConvergence.Compactness
import PosetConvergence.Asymptotics

open scoped BigOperators ENNReal

namespace PosetConvergence

/-! ## Section 1: Extracting Marked Heights

We formalize the finite-sample random-chain construction, the face restriction
and dimension-1 insertion identities, the diagonal limit to extended integers
`EInt`, conditioning on an ordered partition `ρ`, the conditional mean drop
bound (3), and the extraction of `MarkedSystem`s avoiding the transition lists (4).
-/

/-! ### Part 1: Labels and Finite-Sample First-Occurrence Heights -/

/-- A nonempty proper order ideal of a poset `P ∈ Ps`. -/
structure IdealLabel (Ps : List FinPoset) where
  P : FinPoset
  hP : P ∈ Ps
  I : Finset (Fin P.n)
  hI : P.IsOrderIdeal I
  hne : I.Nonempty
  hne_univ : I ≠ Finset.univ

noncomputable instance instDecidableEqIdealLabel (Ps : List FinPoset) : DecidableEq (IdealLabel Ps) :=
  fun a b => Classical.propDecidable (a = b)

noncomputable instance instFintypeIdealLabel (Ps : List FinPoset) : Fintype (IdealLabel Ps) := by
  classical
  let α := Σ i : Fin Ps.length, Finset (Fin (Ps.get i).n)
  let toA : IdealLabel Ps → α := fun il =>
    let i := Classical.choose (List.mem_iff_get.mp il.hP)
    let h := Classical.choose_spec (List.mem_iff_get.mp il.hP)
    ⟨i, il.I.image (Fin.cast (congrArg FinPoset.n h.symm))⟩
  have hinj : Function.Injective toA := by
    intro a b hab
    cases a with
    | mk Pa hPa Ia hIa hnea hnu_a =>
      cases b with
      | mk Pb hPb Ib hIb hneb hnu_b =>
        dsimp [toA] at hab
        have h1 : Classical.choose (List.mem_iff_get.mp hPa) =
            Classical.choose (List.mem_iff_get.mp hPb) := congrArg Sigma.fst hab
        have hPa_eq : Ps.get (Classical.choose (List.mem_iff_get.mp hPa)) = Pa :=
          Classical.choose_spec (List.mem_iff_get.mp hPa)
        have hPb_eq : Ps.get (Classical.choose (List.mem_iff_get.mp hPb)) = Pb :=
          Classical.choose_spec (List.mem_iff_get.mp hPb)
        have hPeq : Pa = Pb := by rw [← hPa_eq, h1, hPb_eq]
        subst hPeq
        have h2 : HEq (Ia.image (Fin.cast (congrArg FinPoset.n hPa_eq.symm)))
            (Ib.image (Fin.cast (congrArg FinPoset.n hPb_eq.symm))) :=
          (Sigma.mk.inj_iff.mp hab).2
        have hIeq : Ia = Ib := by
          ext x
          have hmem_heq : ∀ (i j : Fin Ps.length) (hi : Ps.get i = Pa) (hj : Ps.get j = Pa)
              (hij : i = j),
              HEq (Ia.image (Fin.cast (congrArg FinPoset.n hi.symm)))
                (Ib.image (Fin.cast (congrArg FinPoset.n hj.symm))) →
              (x ∈ Ia ↔ x ∈ Ib) := by
            intro i j hi hj hij hheq
            subst hij
            have heq := eq_of_heq hheq
            have : Fin.cast (congrArg FinPoset.n hi.symm) x ∈
                Ia.image (Fin.cast (congrArg FinPoset.n hi.symm)) ↔
                Fin.cast (congrArg FinPoset.n hi.symm) x ∈
                Ib.image (Fin.cast (congrArg FinPoset.n hi.symm)) := by rw [heq]
            simpa only [Finset.mem_image, Fin.cast_inj, exists_eq_right] using this
          exact hmem_heq _ _ hPa_eq hPb_eq h1 h2
        subst hIeq
        rfl
  exact Fintype.ofInjective toA hinj

/-- Labels: nonempty proper order ideals, chain labels `1..L`, and the cutoff dummy. -/
inductive Label (Ps : List FinPoset) (L : ℕ) where
  | ideal : IdealLabel Ps → Label Ps L
  | chain : Fin L → Label Ps L
  | dummy : Label Ps L

noncomputable instance instDecidableEqLabel (Ps : List FinPoset) (L : ℕ) : DecidableEq (Label Ps L) :=
  fun a b => Classical.propDecidable (a = b)

noncomputable instance instFintypeLabel (Ps : List FinPoset) (L : ℕ) : Fintype (Label Ps L) := by
  let toSum : Label Ps L → (IdealLabel Ps) ⊕ (Fin L ⊕ Unit)
    | .ideal il => Sum.inl il
    | .chain c => Sum.inr (Sum.inl c)
    | .dummy => Sum.inr (Sum.inr ())
  have hinj : Function.Injective toSum := by
    intro a b hab
    cases a <;> cases b <;> simp [toSum] at hab ⊢ <;> exact hab
  exact Fintype.ofInjective toSum hinj

/-- Horizontal subset in `B_n` determined by the first `d` entries of `π : Perm (Fin n)`. -/
def horizSet {n d : ℕ} (hd : d ≤ n) (π : Equiv.Perm (Fin n)) (x : Finset (Fin d)) :
    Finset (Fin n) :=
  x.image (fun i => π ⟨i.val, lt_of_lt_of_le i.isLt hd⟩)

/-- Vertical chain set at time `t` determined by entries `d, ..., d + t - 1` of `π`. -/
def vertSet {n d : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun i : Fin n => d ≤ i.val ∧ i.val < d + t)).image π

/-- The set `x ∪ V_t` in column `x ∈ B_d` at vertical time `t`. -/
def colSet {n d : ℕ} (hd : d ≤ n) (π : Equiv.Perm (Fin n))
    (x : Finset (Fin d)) (t : ℕ) : Finset (Fin n) :=
  horizSet hd π x ∪ vertSet (d := d) π t

lemma disjoint_horizSet_vertSet {n d : ℕ} (hd : d ≤ n) (π : Equiv.Perm (Fin n))
    (x : Finset (Fin d)) (t : ℕ) :
    Disjoint (horizSet hd π x) (vertSet (d := d) π t) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy1
  obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hy2
  have hge := (Finset.mem_filter.mp hj).2.1
  have := congrArg Fin.val (π.injective hjeq)
  dsimp at this
  have := i.isLt
  omega

lemma card_horizSet {n d : ℕ} (hd : d ≤ n) (π : Equiv.Perm (Fin n)) (x : Finset (Fin d)) :
    (horizSet hd π x).card = x.card := by
  refine Finset.card_image_of_injective _ (fun i j hij => ?_)
  have := congrArg Fin.val (π.injective hij)
  exact Fin.ext this

lemma card_vertSet {n d : ℕ} (hd : d ≤ n) (π : Equiv.Perm (Fin n)) {t : ℕ} (ht : t ≤ n - d) :
    (vertSet (d := d) π t).card = t := by
  rw [vertSet, Finset.card_image_of_injective _ π.injective]
  refine Finset.card_bij (fun i _ => i.val - d) ?_ ?_ ?_ |>.trans (Finset.card_range t)
  · intro i hi
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (Finset.mem_filter.mp hi₁).2.1
    have h2 := (Finset.mem_filter.mp hi₂).2.1
    ext; omega
  · intro r hr
    have hrt := Finset.mem_range.mp hr
    exact ⟨⟨d + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
      by dsimp; omega⟩

lemma card_colSet {n d : ℕ} (hd : d ≤ n) (π : Equiv.Perm (Fin n))
    (x : Finset (Fin d)) {t : ℕ} (ht : t ≤ n - d) :
    (colSet hd π x t).card = x.card + t := by
  rw [colSet, Finset.card_union_of_disjoint (disjoint_horizSet_vertSet hd π x t),
    card_horizSet hd π x, card_vertSet hd π ht]

lemma colSet_mono_time {n d : ℕ} (hd : d ≤ n) (π : Equiv.Perm (Fin n))
    (x : Finset (Fin d)) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    colSet hd π x t₁ ⊆ colSet hd π x t₂ := by
  refine Finset.union_subset_union Finset.Subset.rfl (Finset.image_subset_image ?_)
  intro i hi
  have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by omega⟩

lemma colSet_mono_horiz {n d : ℕ} (hd : d ≤ n) (π : Equiv.Perm (Fin n))
    {x y : Finset (Fin d)} (hxy : x ⊆ y) (t : ℕ) :
    colSet hd π x t ⊆ colSet hd π y t :=
  Finset.union_subset_union (Finset.image_subset_image hxy) Finset.Subset.rfl

/-- Map `(x, t) ↦ x ∪ V_t` preserves strict product order `prodLt`. -/
lemma colSet_strict_mono_prodLt {n d : ℕ} (hd : d ≤ n) (π : Equiv.Perm (Fin n))
    {x y : Finset (Fin d)} {t₁ t₂ : ℕ} (ht₁ : t₁ ≤ n - d) (ht₂ : t₂ ≤ n - d)
    (h : prodLt (x, (t₁ : ℤ)) (y, (t₂ : ℤ))) :
    colSet hd π x t₁ ⊂ colSet hd π y t₂ := by
  have hxy : x ⊆ y := h.1
  have ht : t₁ ≤ t₂ := Int.ofNat_le.mp h.2.1
  have hne : x ≠ y ∨ t₁ ≠ t₂ := by
    by_contra hc; push Not at hc
    exact h.2.2 (Prod.ext hc.1 (congrArg Int.ofNat hc.2))
  refine ssubset_iff_subset_ne.mpr ⟨(colSet_mono_horiz hd π hxy t₁).trans (colSet_mono_time hd π y ht), ?_⟩
  intro heq
  have hc := congrArg Finset.card heq
  rw [card_colSet hd π x ht₁, card_colSet hd π y ht₂] at hc
  rcases hne with hne_x | hne_t
  · have hlt : x.card < y.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hxy, hne_x⟩)
    omega
  · have hle_c := Finset.card_le_card hxy
    omega

/-- Map `(x, t) ↦ x ∪ V_t` is injective on `B_d × {0, ..., n - d}`. -/
lemma colSet_injective {n d : ℕ} (hd : d ≤ n) (π : Equiv.Perm (Fin n))
    {x y : Finset (Fin d)} {t₁ t₂ : ℕ} (ht₁ : t₁ ≤ n - d) (ht₂ : t₂ ≤ n - d)
    (heq : colSet hd π x t₁ = colSet hd π y t₂) :
    x = y ∧ t₁ = t₂ := by
  have hx : x = y := by
    ext i
    have hiff : π ⟨i.val, lt_of_lt_of_le i.isLt hd⟩ ∈ colSet hd π x t₁ ↔
        π ⟨i.val, lt_of_lt_of_le i.isLt hd⟩ ∈ colSet hd π y t₂ := by rw [heq]
    have hnotv : ∀ t, π ⟨i.val, lt_of_lt_of_le i.isLt hd⟩ ∉ vertSet (d := d) π t := by
      intro _ hm
      obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hm
      have h1 := congrArg Fin.val (π.injective hjeq)
      have h2 := (Finset.mem_filter.mp hj).2.1
      have h3 := i.isLt; dsimp at h1 h2; omega
    have hmem_h : ∀ z : Finset (Fin d),
        π ⟨i.val, lt_of_lt_of_le i.isLt hd⟩ ∈ horizSet hd π z ↔ i ∈ z := by
      intro z; constructor
      · intro hm
        obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hm
        have hjeq' : π ⟨j.val, lt_of_lt_of_le j.isLt hd⟩ = π ⟨i.val, lt_of_lt_of_le i.isLt hd⟩ := hjeq
        have hjv : j.val = i.val := congrArg (fun x : Fin n => x.val) (π.injective hjeq')
        have : j = i := Fin.ext hjv
        rwa [← this]
      · intro hi; exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    simp only [colSet, Finset.mem_union, hnotv, or_false, hmem_h] at hiff
    exact hiff
  refine ⟨hx, ?_⟩
  subst hx
  have hc := congrArg Finset.card heq
  rw [card_colSet hd π x ht₁, card_colSet hd π x ht₂] at hc
  omega

/-- Whether label `Q` has occurred at `X` (either via a weak copy in `F ∩ 2^X`, or cutoff `|X| ≥ w`). -/
def labelOccurs {Ps : List FinPoset} {L n : ℕ} (F : Finset (Finset (Fin n))) (w : ℕ)
    (Q : Label Ps L) (X : Finset (Fin n)) : Prop :=
  w ≤ X.card ∨
  match Q with
  | .ideal il => HasWeakCopyRel (fun (a b : il.I) => il.P.lt a.val b.val)
      (fun A B => A ⊂ B) (fun A => A ∈ F ∧ A ⊆ X)
  | .chain c => HasWeakCopyRel (fun (a b : Fin (c.val + 1)) => a < b)
      (fun A B => A ⊂ B) (fun A => A ∈ F ∧ A ⊆ X)
  | .dummy => False

lemma labelOccurs_mono {Ps : List FinPoset} {L n : ℕ} (F : Finset (Finset (Fin n))) (w : ℕ)
    (Q : Label Ps L) {X Y : Finset (Fin n)} (hXY : X ⊆ Y)
    (h : labelOccurs F w Q X) : labelOccurs F w Q Y := by
  rcases h with hw | hcopy
  · left; exact hw.trans (Finset.card_le_card hXY)
  · right
    cases Q with
    | ideal il =>
      obtain ⟨f, hinj, hmem, hlt⟩ := hcopy
      exact ⟨f, hinj, fun a => ⟨(hmem a).1, (hmem a).2.trans hXY⟩, hlt⟩
    | chain c =>
      obtain ⟨f, hinj, hmem, hlt⟩ := hcopy
      exact ⟨f, hinj, fun a => ⟨(hmem a).1, (hmem a).2.trans hXY⟩, hlt⟩
    | dummy => exact hcopy.elim

/-- First-occurrence time `H_Q(x) ∈ [0, n - d]` in column `x` of permutation `π`.
Requires `w + d ≤ n` so that even column `∅` reaches cutoff size `w` at time `n - d`. -/
noncomputable def occTime {Ps : List FinPoset} {L n d w : ℕ} (hd : d ≤ n) (hw : w + d ≤ n)
    (F : Finset (Finset (Fin n))) (π : Equiv.Perm (Fin n))
    (Q : Label Ps L) (x : Finset (Fin d)) : ℕ :=
  @Nat.find (fun t => labelOccurs F w Q (colSet hd π x t)) (Classical.decPred _)
    ⟨n - d, Or.inl (by
      rw [card_colSet hd π x le_rfl]
      omega)⟩

lemma occTime_spec {Ps : List FinPoset} {L n d w : ℕ} (hd : d ≤ n) (hw : w + d ≤ n)
    (F : Finset (Finset (Fin n))) (π : Equiv.Perm (Fin n))
    (Q : Label Ps L) (x : Finset (Fin d)) :
    labelOccurs F w Q (colSet hd π x (occTime hd hw F π Q x)) :=
  @Nat.find_spec (fun t => labelOccurs F w Q (colSet hd π x t)) (Classical.decPred _) _

lemma occTime_le_iff {Ps : List FinPoset} {L n d w : ℕ} (hd : d ≤ n) (hw : w + d ≤ n)
    (F : Finset (Finset (Fin n))) (π : Equiv.Perm (Fin n))
    (Q : Label Ps L) (x : Finset (Fin d)) (t : ℕ) :
    occTime hd hw F π Q x ≤ t ↔ labelOccurs F w Q (colSet hd π x t) := by
  constructor
  · intro hle
    exact labelOccurs_mono F w Q (colSet_mono_time hd π x hle) (occTime_spec hd hw F π Q x)
  · intro hocc
    exact @Nat.find_min' (fun t => labelOccurs F w Q (colSet hd π x t)) (Classical.decPred _) _ _ hocc

lemma occTime_le_cutoff {Ps : List FinPoset} {L n d w : ℕ} (hd : d ≤ n) (hw : w + d ≤ n)
    (F : Finset (Finset (Fin n))) (π : Equiv.Perm (Fin n))
    (Q : Label Ps L) (x : Finset (Fin d)) :
    occTime hd hw F π Q x ≤ w - x.card := by
  rw [occTime_le_iff]
  left
  have hle : w - x.card ≤ n - d := by omega
  rw [card_colSet hd π x hle]; omega

lemma occTime_dummy {Ps : List FinPoset} {L n d w : ℕ} (hd : d ≤ n) (hw : w + d ≤ n)
    (F : Finset (Finset (Fin n))) (π : Equiv.Perm (Fin n))
    (x : Finset (Fin d)) (hxw : x.card ≤ w) :
    occTime (Ps := Ps) (L := L) hd hw F π .dummy x = w - x.card := by
  apply le_antisymm (occTime_le_cutoff hd hw F π .dummy x)
  by_contra hlt
  push Not at hlt
  have hspec := occTime_spec (Ps := Ps) (L := L) hd hw F π .dummy x
  rcases hspec with hcard | hfalse
  · have ht_le : occTime (Ps := Ps) (L := L) hd hw F π .dummy x ≤ n - d := by omega
    rw [card_colSet hd π x ht_le] at hcard
    omega
  · exact hfalse

lemma occTime_ge_of_min_rank {Ps : List FinPoset} {L n d w l : ℕ} (hd : d ≤ n) (hw : w + d ≤ n)
    (F : Finset (Finset (Fin n))) (hl : ∀ A ∈ F, l ≤ A.card) (hl_w : l ≤ w)
    (π : Equiv.Perm (Fin n)) (Q : Label Ps L) (x : Finset (Fin d)) :
    l - x.card ≤ occTime hd hw F π Q x := by
  by_contra hlt
  push Not at hlt
  have ht_le : occTime hd hw F π Q x ≤ n - d :=
    (occTime_le_cutoff hd hw F π Q x).trans (by omega)
  have hspec := occTime_spec hd hw F π Q x
  rcases hspec with hcard | hcopy
  · rw [card_colSet hd π x ht_le] at hcard; omega
  · have hsz : (colSet hd π x (occTime hd hw F π Q x)).card < l := by
      rw [card_colSet hd π x ht_le]; omega
    cases Q with
    | ideal il =>
      obtain ⟨f, _, hmem, _⟩ := hcopy
      obtain ⟨a, ha⟩ := il.hne
      have h1 := hl _ (hmem ⟨a, ha⟩).1
      have h2 := Finset.card_le_card (hmem ⟨a, ha⟩).2
      omega
    | chain c =>
      obtain ⟨f, _, hmem, _⟩ := hcopy
      have h1 := hl _ (hmem ⟨0, Nat.succ_pos _⟩).1
      have h2 := Finset.card_le_card (hmem ⟨0, Nat.succ_pos _⟩).2
      omega
    | dummy => exact hcopy.elim

lemma occTime_anti_horiz {Ps : List FinPoset} {L n d w : ℕ} (hd : d ≤ n) (hw : w + d ≤ n)
    (F : Finset (Finset (Fin n))) (π : Equiv.Perm (Fin n))
    (Q : Label Ps L) {x y : Finset (Fin d)} (hxy : x ⊆ y) :
    occTime hd hw F π Q y ≤ occTime hd hw F π Q x := by
  rw [occTime_le_iff]
  exact labelOccurs_mono F w Q (colSet_mono_horiz hd π hxy _) (occTime_spec hd hw F π Q x)

/-! ### Key Bijection: Dimension-1 Insertion Identity (Property 2) -/

/-- Move index `0` to position `s`, shifting `1..s` left by `1`. -/
def moveZeroTo {n : ℕ} (hn : 0 < n) (s : Fin n) : Equiv.Perm (Fin n) where
  toFun i :=
    if h : i.val < s.val then ⟨i.val + 1, by have := s.isLt; omega⟩
    else if i.val = s.val then ⟨0, hn⟩
    else i
  invFun j :=
    if j.val = 0 then s
    else if h : j.val ≤ s.val then ⟨j.val - 1, by have := j.isLt; omega⟩
    else j
  left_inv i := by
    ext; by_cases h1 : i.val < s.val
    · simp only [h1, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show i.val + 1 ≤ s.val by omega, Nat.add_sub_cancel]
    · by_cases h2 : i.val = s.val
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, show i.val ≠ 0 by omega,
          show ¬ i.val ≤ s.val by omega]
  right_inv j := by
    ext; by_cases h1 : j.val = 0
    · simp [h1]
    · by_cases h2 : j.val ≤ s.val
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte,
          show j.val - 1 < s.val by omega]
        omega
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte,
          show ¬ j.val < s.val by omega, show j.val ≠ s.val by omega]

lemma colSet_moveZeroTo_lt {n : ℕ} (hn : 0 < n) (s : Fin n)
    (π : Equiv.Perm (Fin n)) {t : ℕ} (ht : t ≤ s.val) :
    colSet (Nat.zero_le n) (π * moveZeroTo hn s) ∅ t = colSet hn π ∅ t := by
  ext y
  simp only [colSet, horizSet, vertSet, Finset.image_empty, Finset.empty_union,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, zero_add,
    Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hlt : i.val < s.val := by omega
    refine ⟨⟨i.val + 1, by have := s.isLt; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
    symm; show π (moveZeroTo hn s i) = π ⟨i.val + 1, _⟩
    congr 1; ext; change (if h : i.val < s.val then (⟨i.val + 1, _⟩ : Fin n) else _).val = i.val + 1
    simp [hlt]
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, by dsimp; omega, ?_⟩
    have hlt : j.val - 1 < s.val := by omega
    show π (moveZeroTo hn s ⟨j.val - 1, _⟩) = π j
    congr 1; ext; change (if h : j.val - 1 < s.val then (⟨j.val - 1 + 1, _⟩ : Fin n) else _).val = j.val
    simp [hlt]; omega

lemma colSet_moveZeroTo_ge {n : ℕ} (hn : 0 < n) (s : Fin n)
    (π : Equiv.Perm (Fin n)) {t : ℕ} (ht : s.val + 1 ≤ t) :
    colSet (Nat.zero_le n) (π * moveZeroTo hn s) ∅ t = colSet hn π {⟨0, by omega⟩} (t - 1) := by
  ext y
  simp only [colSet, horizSet, vertSet, Finset.image_empty, Finset.empty_union,
    Finset.image_singleton, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, zero_add,
    Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h1 : i.val < s.val
    · right
      refine ⟨⟨i.val + 1, by have := s.isLt; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      symm; show π (moveZeroTo hn s i) = π ⟨i.val + 1, _⟩
      congr 1; ext; change (if h : i.val < s.val then (⟨i.val + 1, _⟩ : Fin n) else _).val = i.val + 1
      simp [h1]
    · by_cases h2 : i.val = s.val
      · left; show π (moveZeroTo hn s i) = π ⟨0, _⟩
        congr 1; ext; change (if h : i.val < s.val then _ else if i.val = s.val then (⟨0, hn⟩ : Fin n) else _).val = 0
        simp [h1, h2]
      · right
        refine ⟨i, ⟨by omega, by omega⟩, ?_⟩
        show π i = π (moveZeroTo hn s i)
        congr 1; ext; change i.val = (if h : i.val < s.val then _ else if i.val = s.val then _ else i).val
        simp [h1, h2]
  · rintro (rfl | ⟨j, ⟨h1, h2⟩, rfl⟩)
    · refine ⟨s, by omega, ?_⟩
      show π (moveZeroTo hn s s) = π ⟨0, _⟩
      congr 1; ext; change (if h : s.val < s.val then _ else if s.val = s.val then (⟨0, hn⟩ : Fin n) else _).val = 0
      simp
    · by_cases hjs : j.val ≤ s.val
      · refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, by dsimp; omega, ?_⟩
        have hlt : j.val - 1 < s.val := by omega
        show π (moveZeroTo hn s ⟨j.val - 1, _⟩) = π j
        congr 1; ext; change (if h : j.val - 1 < s.val then (⟨j.val - 1 + 1, _⟩ : Fin n) else _).val = j.val
        simp [hlt]; omega
      · refine ⟨j, by omega, ?_⟩
        have hnot1 : ¬ j.val < s.val := by omega
        have hnot2 : j.val ≠ s.val := by omega
        show π (moveZeroTo hn s j) = π j
        congr 1; ext; change (if h : j.val < s.val then _ else if j.val = s.val then _ else j).val = j.val
        simp [hnot1, hnot2]

/-- Exact characterization of when inserting the horizontal bit at position `s`
triggers the first occurrence of `Q`. -/
lemma occTime_moveZeroTo_eq_iff {Ps : List FinPoset} {L n w : ℕ}
    (hn : 0 < n) (hw : w + 1 ≤ n) (F : Finset (Finset (Fin n)))
    (π : Equiv.Perm (Fin n)) (Q : Label Ps L) (s : Fin n) :
    occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F (π * moveZeroTo hn s) Q ∅ = s.val + 1 ↔
      occTime hn hw F π Q {⟨0, by omega⟩} + 1 ≤ s.val + 1 ∧
      s.val + 1 ≤ occTime hn hw F π Q ∅ := by
  constructor
  · intro heq
    have hspec := occTime_spec (Nat.zero_le n) (by omega : w + 0 ≤ n) F (π * moveZeroTo hn s) Q ∅
    rw [heq, colSet_moveZeroTo_ge hn s π le_rfl] at hspec
    have h1 : occTime hn hw F π Q {⟨0, by omega⟩} ≤ s.val := by
      rw [occTime_le_iff]; simpa using hspec
    have hnot : ¬ labelOccurs F w Q (colSet (Nat.zero_le n) (π * moveZeroTo hn s) ∅ s.val) := by
      intro hocc
      have hle := (occTime_le_iff (Nat.zero_le n) (by omega : w + 0 ≤ n) F (π * moveZeroTo hn s) Q ∅ s.val).mpr hocc
      omega
    rw [colSet_moveZeroTo_lt hn s π le_rfl] at hnot
    have h2 : s.val + 1 ≤ occTime hn hw F π Q ∅ := by
      by_contra hlt; push Not at hlt
      exact hnot ((occTime_le_iff hn hw F π Q ∅ s.val).mp (by omega))
    exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · rw [occTime_le_iff, colSet_moveZeroTo_ge hn s π le_rfl]
      exact (occTime_le_iff hn hw F π Q {⟨0, by omega⟩} s.val).mp (by omega)
    · by_contra hlt; push Not at hlt
      have hle : occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F (π * moveZeroTo hn s) Q ∅ ≤ s.val := by omega
      have hocc := (occTime_le_iff (Nat.zero_le n) (by omega : w + 0 ≤ n) F (π * moveZeroTo hn s) Q ∅ s.val).mp hle
      rw [colSet_moveZeroTo_lt hn s π le_rfl] at hocc
      have := (occTime_le_iff hn hw F π Q ∅ s.val).mpr hocc
      omega

/-- Sandwich bound: for every `s` and every label `Q'`,
`H_{Q'}(1) ≤ H_{Q'}^{full}(π * moveZeroTo s) ≤ H_{Q'}(0) + 1`. -/
lemma occTime_moveZeroTo_sandwich {Ps : List FinPoset} {L n w : ℕ}
    (hn : 0 < n) (hw : w + 1 ≤ n) (F : Finset (Finset (Fin n)))
    (π : Equiv.Perm (Fin n)) (Q' : Label Ps L) (s : Fin n) :
    occTime hn hw F π Q' {⟨0, by omega⟩} ≤
      occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F (π * moveZeroTo hn s) Q' ∅ ∧
    occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F (π * moveZeroTo hn s) Q' ∅ ≤
      occTime hn hw F π Q' ∅ + 1 := by
  constructor
  · let t := occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F (π * moveZeroTo hn s) Q' ∅
    have hspec := occTime_spec (Nat.zero_le n) (by omega : w + 0 ≤ n) F (π * moveZeroTo hn s) Q' ∅
    by_cases hts : t ≤ s.val
    · rw [colSet_moveZeroTo_lt hn s π hts] at hspec
      have h0 : occTime hn hw F π Q' ∅ ≤ t := (occTime_le_iff hn hw F π Q' ∅ t).mpr hspec
      exact (occTime_anti_horiz hn hw F π Q' (Finset.empty_subset _)).trans h0
    · rw [colSet_moveZeroTo_ge hn s π (by omega)] at hspec
      have h1 : occTime hn hw F π Q' {⟨0, by omega⟩} ≤ t - 1 :=
        (occTime_le_iff hn hw F π Q' {⟨0, by omega⟩} (t - 1)).mpr hspec
      omega
  · let t0 := occTime hn hw F π Q' ∅
    rw [occTime_le_iff]
    by_cases hts : t0 + 1 ≤ s.val
    · have hmono : colSet (Nat.zero_le n) (π * moveZeroTo hn s) ∅ t0 ⊆
          colSet (Nat.zero_le n) (π * moveZeroTo hn s) ∅ (t0 + 1) :=
        colSet_mono_time (Nat.zero_le n) _ ∅ (Nat.le_succ t0)
      refine labelOccurs_mono F w Q' hmono ?_
      rw [colSet_moveZeroTo_lt hn s π (by omega)]
      exact occTime_spec hn hw F π Q' ∅
    · rw [colSet_moveZeroTo_ge hn s π (by omega)]
      simpa using labelOccurs_mono F w Q'
        (colSet_mono_horiz hn π (Finset.empty_subset {⟨0, by omega⟩}) t0)
        (occTime_spec hn hw F π Q' ∅)

/-- Fundamental insertion inequality (Property 2 of `input/submission.md`):
for any events `E₁, E₀ : Perm (Fin n) → Prop` such that `E₁ π` implies `E₀ (π * moveZeroTo s)`
for every eligible `s` (`H_Q(1) + 1 ≤ s + 1 ≤ H_Q(0)`),
```
  ∑_π (H_Q(0, π) - H_Q(1, π)) * 1_{E₁ π} ≤ ∑_π 1_{E₀ π}.
```
-/
theorem insertion_drop_event_le {Ps : List FinPoset} {L n w : ℕ}
    (hn : 0 < n) (hw : w + 1 ≤ n) (hl_pos : 1 ≤ w)
    (F : Finset (Finset (Fin n))) (hF_pos : ∀ A ∈ F, 1 ≤ A.card)
    (Q : Label Ps L)
    (E₁ E₀ : Equiv.Perm (Fin n) → Prop)
    [DecidablePred E₁] [DecidablePred E₀]
    (himp : ∀ π s, E₁ π →
      occTime hn hw F π Q {⟨0, by omega⟩} + 1 ≤ s.val + 1 →
      s.val + 1 ≤ occTime hn hw F π Q ∅ →
      E₀ (π * moveZeroTo hn s)) :
    ∑ π : Equiv.Perm (Fin n),
      (if E₁ π then occTime hn hw F π Q ∅ - occTime hn hw F π Q {⟨0, by omega⟩} else 0)
    ≤ ∑ π : Equiv.Perm (Fin n), if E₀ π then 1 else 0 := by
  classical
  have hcount : ∀ π : Equiv.Perm (Fin n),
      (if E₁ π then occTime hn hw F π Q ∅ - occTime hn hw F π Q {⟨0, by omega⟩} else 0) ≤
      ∑ s : Fin n,
        if occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F (π * moveZeroTo hn s) Q ∅ = s.val + 1 ∧
           E₀ (π * moveZeroTo hn s)
        then 1 else 0 := by
    intro π
    by_cases hE : E₁ π
    · simp only [hE, ↓reduceIte]
      have hhi : occTime hn hw F π Q ∅ ≤ n := (occTime_le_cutoff hn hw F π Q ∅).trans (by omega)
      have hlo : occTime hn hw F π Q {⟨0, by omega⟩} ≤ occTime hn hw F π Q ∅ :=
        occTime_anti_horiz hn hw F π Q (Finset.empty_subset _)
      let elig := Finset.univ.filter (fun s : Fin n =>
        occTime hn hw F π Q {⟨0, by omega⟩} + 1 ≤ s.val + 1 ∧
        s.val + 1 ≤ occTime hn hw F π Q ∅)
      have helig_card : elig.card = occTime hn hw F π Q ∅ - occTime hn hw F π Q {⟨0, by omega⟩} := by
        refine Finset.card_bij
          (fun s _ => s.val - occTime hn hw F π Q {⟨0, by omega⟩})
          ?_ ?_ ?_ |>.trans (Finset.card_range _)
        · intro s hs
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
          exact Finset.mem_range.mpr (by omega)
        · intro s₁ hs₁ s₂ hs₂ heq
          have h1 := (Finset.mem_filter.mp hs₁).2.1
          have h2 := (Finset.mem_filter.mp hs₂).2.1
          ext; omega
        · intro r hr
          have hr' : r < occTime hn hw F π Q ∅ - occTime hn hw F π Q {⟨0, by omega⟩} :=
            Finset.mem_range.mp hr
          have h1 : occTime hn hw F π Q {⟨0, by omega⟩} + r < occTime hn hw F π Q ∅ := by omega
          have hlt_n : occTime hn hw F π Q {⟨0, by omega⟩} + r < n := lt_of_lt_of_le h1 hhi
          refine ⟨⟨occTime hn hw F π Q {⟨0, by omega⟩} + r, hlt_n⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; exact Nat.succ_le_of_lt h1⟩,
            by dsimp; omega⟩
      rw [← helig_card]
      calc elig.card
          = ∑ _s ∈ elig, (1 : ℕ) := by simp
        _ ≤ ∑ s ∈ elig,
              if occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F (π * moveZeroTo hn s) Q ∅ = s.val + 1 ∧
                 E₀ (π * moveZeroTo hn s)
              then 1 else 0 := by
            refine Finset.sum_le_sum (fun s hs => ?_)
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hs).2
            have heq := (occTime_moveZeroTo_eq_iff hn hw F π Q s).mpr ⟨h1, h2⟩
            have hE0 := himp π s hE h1 h2
            simp [heq, hE0]
        _ ≤ ∑ s : Fin n,
              if occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F (π * moveZeroTo hn s) Q ∅ = s.val + 1 ∧
                 E₀ (π * moveZeroTo hn s)
              then 1 else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    · simp [hE]
  calc ∑ π : Equiv.Perm (Fin n),
        (if E₁ π then occTime hn hw F π Q ∅ - occTime hn hw F π Q {⟨0, by omega⟩} else 0)
      ≤ ∑ π : Equiv.Perm (Fin n), ∑ s : Fin n,
          if occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F (π * moveZeroTo hn s) Q ∅ = s.val + 1 ∧
             E₀ (π * moveZeroTo hn s)
          then 1 else 0 := Finset.sum_le_sum (fun π _ => hcount π)
    _ = ∑ s : Fin n, ∑ π : Equiv.Perm (Fin n),
          if occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F (π * moveZeroTo hn s) Q ∅ = s.val + 1 ∧
             E₀ (π * moveZeroTo hn s)
          then 1 else 0 := Finset.sum_comm
    _ = ∑ s : Fin n, ∑ π : Equiv.Perm (Fin n),
          if occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F π Q ∅ = s.val + 1 ∧ E₀ π then 1 else 0 := by
        congr 1; funext s
        refine Finset.sum_bij (fun π _ => π * moveZeroTo hn s)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => mul_right_cancel h)
          (fun π _ => ⟨π * (moveZeroTo hn s)⁻¹, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
    _ = ∑ π : Equiv.Perm (Fin n), ∑ s : Fin n,
          if occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F π Q ∅ = s.val + 1 ∧ E₀ π then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ π : Equiv.Perm (Fin n), if E₀ π then 1 else 0 := by
        refine Finset.sum_le_sum (fun π _ => ?_)
        by_cases hE0 : E₀ π
        · simp only [hE0, and_true, ↓reduceIte]
          have hge1 : 1 ≤ occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F π Q ∅ := by
            have := occTime_ge_of_min_rank (Nat.zero_le n) (by omega : w + 0 ≤ n) F hF_pos hl_pos π Q ∅
            simpa using this
          have hlen : occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F π Q ∅ ≤ n :=
            (occTime_le_cutoff (Nat.zero_le n) (by omega : w + 0 ≤ n) F π Q ∅).trans (by omega)
          let s₀ : Fin n := ⟨occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F π Q ∅ - 1, by omega⟩
          rw [Finset.sum_eq_single s₀]
          · have : occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F π Q ∅ = s₀.val + 1 := by dsimp [s₀]; omega
            simp [this]
          · intro s _ hne
            have : occTime (Nat.zero_le n) (by omega : w + 0 ≤ n) F π Q ∅ ≠ s.val + 1 := fun heq =>
              hne (Fin.ext (by dsimp [s₀]; omega))
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp [hE0]

end PosetConvergence
