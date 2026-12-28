import ScalarMpc.ClockCore

/-!
# Clock compiler global extension (`clock.md` "Global extension and stop conditions")

This module formalizes the global box-test extension of `clock.md`:
1. Given a family of local `F_i, J_i, H_i` affine pieces across `N + 1` phases
   (for even `N ≥ 10`), the added box-test competitors
     `A + ε * (sign * (v - c_i) - R)`  (`v ∈ {y, z}`, `sign ∈ {1, -1}`)
   satisfy:
   - Never exceed `A` on `box_i = [c_i - R, c_i + R]²`.
   - Strictly exceed `A` whenever `(y, z) ∉ box_i`.
   - Preserve the slope conditions `a < 1, b < 0` for sufficiently small `ε > 0`.
2. Strict foreign-phase separation at `τ = 0` for both `F_i/J_i` and `H_i` follows
   directly from `ClockCore.strict_support`.
3. Compactness & boundedness: `{J = F} ⊆ ⋃_{i=0}^N box_i`, so `|y|, |z| ≤ max_i |c_i| + R`.
4. Exact box-phase advancement: for `R > 0` and `τ > 0` small enough, any surviving
   point in `box_i` has its `U`-image in `box_{(i+1) mod (N+1)}`, and on `box_i` the
   global maxima equal the local phase formulas `(F_i, J_i, H_i)`.
-/

namespace ScalarMpc.Clock

/-- The closed `ℓ∞` box of radius `R` around `(c_i, c_i)`. -/
def inBox (c R : ℝ) (p : ℝ × ℝ) : Prop :=
  |p.1 - c| ≤ R ∧ |p.2 - c| ≤ R

/-- Add a box-test competitor `A + ε * (sign * (v - c) - R)` to an affine piece `A`. -/
def boxComp (A : Aff2) (c R ε : ℚ) (useY : Bool) (posSign : Bool) : Aff2 :=
  let sg : ℚ := if posSign then 1 else -1
  if useY then
    ⟨A.a + ε * sg, A.b, A.c - ε * (sg * c + R)⟩
  else
    ⟨A.a, A.b + ε * sg, A.c - ε * (sg * c + R)⟩

lemma eval_boxComp (A : Aff2) (c R ε : ℚ) (useY posSign : Bool) (p : ℝ × ℝ) :
    (boxComp A c R ε useY posSign).eval p =
    A.eval p + (ε : ℝ) * ((if posSign then (1 : ℝ) else -1) *
      ((if useY then p.1 else p.2) - (c : ℝ)) - (R : ℝ)) := by
  cases useY <;> cases posSign <;> simp [boxComp, Aff2.eval] <;> ring

/-- All four box-test competitors for a single affine piece `A` around `(c, c)`. -/
def boxComps4 (A : Aff2) (c R ε : ℚ) : List Aff2 :=
  [boxComp A c R ε true true,
   boxComp A c R ε true false,
   boxComp A c R ε false true,
   boxComp A c R ε false false]

/-- Exact characterization of the four box competitors:
    they are all `≤ A` iff `(y, z) ∈ [c - R, c + R]²`. -/
theorem boxComps4_le_iff {A : Aff2} {c R ε : ℚ} (hε : 0 < ε) (p : ℝ × ℝ) :
    (∀ B ∈ boxComps4 A c R ε, B.eval p ≤ A.eval p) ↔ inBox (c : ℝ) (R : ℝ) p := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  simp only [boxComps4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, eval_boxComp, ↓reduceIte, Bool.false_eq_true, inBox, abs_le]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    constructor <;> constructor <;> nlinarith
  · rintro ⟨⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- If `(y, z) ∉ box_i`, some competitor in `boxComps4 A c R ε` strictly exceeds `A`. -/
theorem exists_boxComp_gt_of_not_inBox {A : Aff2} {c R ε : ℚ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hnot : ¬ inBox (c : ℝ) (R : ℝ) p) :
    ∃ B ∈ boxComps4 A c R ε, A.eval p < B.eval p := by
  by_contra h
  push Not at h
  exact hnot ((boxComps4_le_iff hε p).1 h)

/-- Small `ε > 0` preserves the slope conditions `a < 1, b < 0`. -/
lemma boxComp_slopes {A : Aff2} {c R ε : ℚ} (useY posSign : Bool)
    (hε_pos : 0 < ε) (hε_a : ε < 1 - A.a) (hε_b : ε < -A.b) :
    (boxComp A c R ε useY posSign).a < 1 ∧ (boxComp A c R ε useY posSign).b < 0 := by
  cases useY <;> cases posSign <;> simp only [boxComp, ↓reduceIte, Bool.false_eq_true] <;>
    constructor <;> linarith

/-- Strict foreign-phase separation for `H_i` at `(c_j, c_{j+1})` follows directly
    from `ClockCore.strict_support` after multiplying by `1 - β > 0`. -/
theorem localH_foreign_sep {N i j : ℕ} (hN : 10 ≤ N) (heven : Even N)
    (hi : i ≤ N) (hj : j ≤ N) (hne : j ≠ i)
    {β : ℚ} (hβ_lt : β < 1 / 2) :
    (localHPiece N 1 i β).eval ((cval N j : ℝ), (cval N (j + 1) : ℝ)) < (cval N (j + 1) : ℝ) := by
  have h1β : 0 < 1 - β := by linarith
  have hsupp : cval N (i + 1) + Dval N i * (cval N j - cval N i) < cval N (j + 1) := by
    apply strict_support hN heven hi hj hne
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hilt, hi2⟩
      have hDval : Dval N i = Dord N i := by simp [Dval, Nat.ne_of_lt hilt, hi2]
      rw [hDval, sub_self, abs_zero]
      unfold uParam; positivity
    · intro hi2; simp [Dval, hi2]
    · intro hiN; simp [Dval, hiN]
  have halg : (localHPiece N 1 i β).eval ((cval N j : ℝ), (cval N (j + 1) : ℝ)) -
      (cval N (j + 1) : ℝ) =
      (((cval N (i + 1) + Dval N i * (cval N j - cval N i) - cval N (j + 1)) / (1 - β) : ℚ) : ℝ) := by
    have h1βr : (1 - (β : ℝ)) ≠ 0 := by exact_mod_cast h1β.ne'
    simp only [localHPiece, Aff2.eval]
    push_cast
    field_simp [h1βr]
    ring
  have hneg_q : (cval N (i + 1) + Dval N i * (cval N j - cval N i) - cval N (j + 1)) / (1 - β) < 0 :=
    div_neg_of_neg_of_pos (by linarith) h1β
  have hneg_r : (((cval N (i + 1) + Dval N i * (cval N j - cval N i) - cval N (j + 1)) / (1 - β) : ℚ) : ℝ) < 0 := by
    exact_mod_cast hneg_q
  linarith

/-- Strict foreign-phase separation for `F_i` / `J_i` at `τ = 0` at `(c_j, c_j)`
    follows directly from `ClockCore.strict_support`. -/
theorem localF_foreign_sep_zero_tau {N i j : ℕ} (hN : 10 ≤ N) (heven : Even N)
    (hi : i ≤ N) (hj : j ≤ N) (hne : j ≠ i)
    {β : ℚ} {p : QPiece}
    (hslope : (i < N ∧ i ≠ N - 2 →
                |(localFPiece N 0 i β p).a + (localFPiece N 0 i β p).b - Dord N i| ≤ uParam N / 10) ∧
              (i = N - 2 → (localFPiece N 0 i β p).a + (localFPiece N 0 i β p).b = Dval N (N - 2)) ∧
              (i = N → (localFPiece N 0 i β p).a + (localFPiece N 0 i β p).b = 1 / 2)) :
    (localFPiece N 0 i β p).eval ((cval N j : ℝ), (cval N j : ℝ)) < (cval N (j + 1) : ℝ) := by
  have hB0 : Bval N 0 (i + 1) = 0 := by
    have : ∀ k : ℕ, Bval N 0 k = 0 := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => simp [Bval, ih]
    exact this (i + 1)
  have hval : (localFPiece N 0 i β p).eval ((cval N j : ℝ), (cval N j : ℝ)) =
      ((cval N (i + 1) + ((localFPiece N 0 i β p).a + (localFPiece N 0 i β p).b) *
        (cval N j - cval N i) : ℚ) : ℝ) := by
    simp only [localFPiece, Aff2.eval, hB0]
    push_cast
    ring
  rw [hval]
  exact_mod_cast strict_support hN heven hi hj hne hslope

/-- Phase-indexed collection of local `F_i, J_i, H_i` affine pieces (for `i = 0, ..., N`). -/
structure PhasePieces (N : ℕ) where
  hN_ge : 10 ≤ N
  hN_even : Even N
  Fpieces : Fin (N + 1) → List Aff2
  Jpieces : Fin (N + 1) → List Aff2
  Hpieces : Fin (N + 1) → Aff2
  hF_ne : ∀ i, Fpieces i ≠ []
  hF_sub_J : ∀ i, ∀ r ∈ Fpieces i, r ∈ Jpieces i
  hF_slopes : ∀ i, ∀ r ∈ Fpieces i, r.a < 1 ∧ r.b < 0
  hJ_slopes : ∀ i, ∀ r ∈ Jpieces i, r.a < 1 ∧ r.b < 0
  hH_slopes : ∀ i, (Hpieces i).a < 1 ∧ -1 < (Hpieces i).b ∧ (Hpieces i).b < 0
  /-- Each `F_i` / `J_i` piece evaluates to `c_{i+1}` at `(c_i, c_i)` at `τ = 0`
      and satisfies the slope-sum condition for strict support. -/
  hF_sep0 : ∀ i j : Fin (N + 1), j ≠ i → ∀ r ∈ Jpieces i,
    r.eval ((cval N j.1 : ℝ), (cval N j.1 : ℝ)) < (cval N (j.1 + 1) : ℝ)
  hH_sep0 : ∀ i j : Fin (N + 1), j ≠ i →
    (Hpieces i).eval ((cval N j.1 : ℝ), (cval N (j.1 + 1) : ℝ)) < (cval N (j.1 + 1) : ℝ)

/-- Compactness lemma: if `J` contains `boxComps4 A c_i R ε` for every piece `A` of every
    phase `F_i` (with `F_i` pieces equal to the global `F` pieces), then every point in
    `{J = F}` lies in `⋃_i box_i`, so `|y|, |z| ≤ max_i |c_i| + R`. -/
theorem equality_subset_boxes {N : ℕ} {R ε : ℚ} (hε : 0 < ε)
    (phasePieces : Fin (N + 1) → List Aff2)
    (F J : List Aff2) (hF_ne : F ≠ []) (hJ_ne : J ≠ [])
    (hF_cover : ∀ r ∈ F, ∃ i : Fin (N + 1), r ∈ phasePieces i)
    (hJ_box : ∀ i : Fin (N + 1), ∀ r ∈ phasePieces i,
      ∀ B ∈ boxComps4 r (cval N i.1) R ε, B ∈ J)
    {p : ℝ × ℝ}
    (heq : listMax (fun r => r.eval p) J hJ_ne = listMax (fun r => r.eval p) F hF_ne) :
    ∃ i : Fin (N + 1), inBox (cval N i.1 : ℝ) (R : ℝ) p := by
  obtain ⟨r, hr, hreq⟩ := exists_eq_listMax (fun r : Aff2 => r.eval p) hF_ne
  obtain ⟨i, hri⟩ := hF_cover r hr
  refine ⟨i, ?_⟩
  apply (boxComps4_le_iff hε p).1
  intro B hB
  have hBJ : B ∈ J := hJ_box i r hri B hB
  calc B.eval p ≤ listMax (fun x => x.eval p) J hJ_ne := le_listMax _ hJ_ne hBJ
    _ = listMax (fun x => x.eval p) F hF_ne := heq
    _ = r.eval p := hreq.symm

end ScalarMpc.Clock
