import ScalarMpc.Core

/-!
# Max-linear three-step lift and effective rational parameter selection

This module formalizes §§2–3 of `bridge.md`:
1. Finite nonempty lists of rational affine functions `Aff2` and 3-variable linear rows `Row3`,
   with attained max/min lemmas.
2. Translation by a positive integer `M` making all intercepts strictly negative while
   conjugating the guarded planar iteration `(U, D)` and preserving the equality predicate.
3. The explicit rational lifted rows `A(x,y,z)`, `B(y,z,X)`, `C(z,X,t)`, and `-λ(x+y+z)`,
   the auxiliary strictly decreasing function `W(t)`, and the exact three-step equality
   and forward-simulation identities.
4. Computable strict rational tests on `(η, λ, s)` and proof that a valid rational triple
   exists (in fact `s = 1 / (N + 1)` works for all sufficiently large `N`), yielding a
   `CoreSystem (ℝ × ℝ)` and hence `IsGAS (step φ) ↔ ¬ ∃ a, ∀ n, D (U^[n] a)`.
-/

namespace ScalarMpc

/-- A rational affine function `(u, v) ↦ a*u + b*v + c`. -/
structure Aff2 where
  a : ℚ
  b : ℚ
  c : ℚ
deriving DecidableEq, Repr

namespace Aff2

/-- Real evaluation `a*u + b*v + c`. -/
def eval (r : Aff2) (p : ℝ × ℝ) : ℝ :=
  (r.a : ℝ) * p.1 + (r.b : ℝ) * p.2 + (r.c : ℝ)

/-- Lifted real evaluation `a*u + b*v + s*c*w`. -/
def evalLift (s : ℚ) (r : Aff2) (u v w : ℝ) : ℝ :=
  (r.a : ℝ) * u + (r.b : ℝ) * v + (s : ℝ) * (r.c : ℝ) * w

/-- Translate inputs and outputs together by `-M`. -/
def translate (M : ℕ) (r : Aff2) : Aff2 :=
  ⟨r.a, r.b, r.c - (M : ℚ) * (1 - r.a - r.b)⟩

lemma eval_translate (M : ℕ) (r : Aff2) (p : ℝ × ℝ) :
    (r.translate M).eval (p.1 - M, p.2 - M) = r.eval p - M := by
  simp only [eval, translate]
  push_cast
  ring

lemma eval_translate_shift (M : ℕ) (r : Aff2) (p : ℝ × ℝ) :
    (r.translate M).eval p = r.eval (p.1 + M, p.2 + M) - M := by
  have h := eval_translate M r (p.1 + M, p.2 + M)
  simpa using h

lemma evalLift_eq_mul_eval {s : ℚ} (hs : 0 < s) (r : Aff2) {u v w : ℝ} (hw : 0 < w) :
    r.evalLift s u v w = (s : ℝ) * w * r.eval (u / ((s : ℝ) * w), v / ((s : ℝ) * w)) := by
  have hsw : (s : ℝ) * w ≠ 0 := by positivity
  simp only [evalLift, eval]
  field_simp

lemma evalLift_scale (s : ℚ) (r : Aff2) (u v : ℝ) :
    r.evalLift s ((s : ℝ) * u) ((s : ℝ) * v) 1 = (s : ℝ) * r.eval (u, v) := by
  simp only [evalLift, eval]
  ring

end Aff2

/-- Maximum of a finite nonempty list of real values. -/
def listMax {α : Type*} (f : α → ℝ) : (L : List α) → L ≠ [] → ℝ
  | [x], _ => f x
  | x :: y :: rest, _ => max (f x) (listMax f (y :: rest) (List.cons_ne_nil y rest))

lemma le_listMax {α : Type*} (f : α → ℝ) :
    ∀ {L : List α} (hL : L ≠ []) {x : α}, x ∈ L → f x ≤ listMax f L hL
  | [a], _, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx; rfl
  | a :: b :: rest, _, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact le_max_left _ _
    · exact (le_listMax f (List.cons_ne_nil b rest) (List.mem_cons.2 hx')).trans (le_max_right _ _)

lemma exists_eq_listMax {α : Type*} (f : α → ℝ) :
    ∀ {L : List α} (hL : L ≠ []), ∃ x ∈ L, f x = listMax f L hL
  | [a], _ => ⟨a, by simp, rfl⟩
  | a :: b :: rest, _ => by
    rcases le_total (f a) (listMax f (b :: rest) (List.cons_ne_nil b rest)) with h | h
    · obtain ⟨x, hx, hfx⟩ := exists_eq_listMax f (List.cons_ne_nil b rest)
      refine ⟨x, List.mem_cons_of_mem a hx, ?_⟩
      simp [listMax, max_eq_right h, hfx]
    · exact ⟨a, by simp, by simp [listMax, max_eq_left h]⟩

lemma listMax_le_iff {α : Type*} (f : α → ℝ) {L : List α} (hL : L ≠ []) {t : ℝ} :
    listMax f L hL ≤ t ↔ ∀ x ∈ L, f x ≤ t :=
  ⟨fun h _ hx => (le_listMax f hL hx).trans h,
   fun h => by obtain ⟨x, hx, hfx⟩ := exists_eq_listMax f hL; exact hfx ▸ h x hx⟩

lemma le_listMax_iff {α : Type*} (f : α → ℝ) {L : List α} (hL : L ≠ []) {t : ℝ} :
    t ≤ listMax f L hL ↔ ∃ x ∈ L, t ≤ f x :=
  ⟨fun h => by obtain ⟨x, hx, hfx⟩ := exists_eq_listMax f hL; exact ⟨x, hx, h.trans_eq hfx.symm⟩,
   fun ⟨_, hx, hfx⟩ => hfx.trans (le_listMax f hL hx)⟩

/-- Minimum of a finite nonempty list of real values. -/
def listMin {α : Type*} (f : α → ℝ) : (L : List α) → L ≠ [] → ℝ
  | [x], _ => f x
  | x :: y :: rest, _ => min (f x) (listMin f (y :: rest) (List.cons_ne_nil y rest))

lemma listMin_le {α : Type*} (f : α → ℝ) :
    ∀ {L : List α} (hL : L ≠ []) {x : α}, x ∈ L → listMin f L hL ≤ f x
  | [a], _, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx; rfl
  | a :: b :: rest, _, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (listMin_le f (List.cons_ne_nil b rest) (List.mem_cons.2 hx'))

lemma exists_eq_listMin {α : Type*} (f : α → ℝ) :
    ∀ {L : List α} (hL : L ≠ []), ∃ x ∈ L, f x = listMin f L hL
  | [a], _ => ⟨a, by simp, rfl⟩
  | a :: b :: rest, _ => by
    rcases le_total (f a) (listMin f (b :: rest) (List.cons_ne_nil b rest)) with h | h
    · exact ⟨a, by simp, by simp [listMin, min_eq_left h]⟩
    · obtain ⟨x, hx, hfx⟩ := exists_eq_listMin f (List.cons_ne_nil b rest)
      refine ⟨x, List.mem_cons_of_mem a hx, ?_⟩
      simp [listMin, min_eq_right h, hfx]

lemma le_listMin_iff {α : Type*} (f : α → ℝ) {L : List α} (hL : L ≠ []) {t : ℝ} :
    t ≤ listMin f L hL ↔ ∀ x ∈ L, t ≤ f x :=
  ⟨fun h _ hx => h.trans (listMin_le f hL hx),
   fun h => by obtain ⟨x, hx, hfx⟩ := exists_eq_listMin f hL; exact hfx ▸ h x hx⟩

lemma listMin_le_iff {α : Type*} (f : α → ℝ) {L : List α} (hL : L ≠ []) {t : ℝ} :
    listMin f L hL ≤ t ↔ ∃ x ∈ L, f x ≤ t :=
  ⟨fun h => by obtain ⟨x, hx, hfx⟩ := exists_eq_listMin f hL; exact ⟨x, hx, hfx.trans_le h⟩,
   fun ⟨_, hx, hfx⟩ => (listMin_le f hL hx).trans hfx⟩

/-- A rational linear row `Fin 3 → ℚ`. -/
abbrev Row3 := Fin 3 → ℚ

/-- Real dot product of a rational row with a vector in `ℝ³`. -/
def dotRow (r : Row3) (v : Vec3) : ℝ :=
  (r 0 : ℝ) * v 0 + (r 1 : ℝ) * v 1 + (r 2 : ℝ) * v 2

/-- Rational ℓ¹ norm of a row. -/
def rowL1 (r : Row3) : ℚ :=
  |r 0| + |r 1| + |r 2|

lemma rowL1_nonneg (r : Row3) : 0 ≤ rowL1 r := by
  unfold rowL1; positivity

lemma dotRow_continuous (r : Row3) : Continuous (dotRow r) := by
  unfold dotRow; continuity

lemma dotRow_smul (r : Row3) (t : ℝ) (v : Vec3) : dotRow r (t • v) = t * dotRow r v := by
  simp only [dotRow, Pi.smul_apply, smul_eq_mul]; ring

lemma dotRow_sub (r₁ r₂ : Row3) (v : Vec3) :
    dotRow r₁ v - dotRow r₂ v = dotRow (r₁ - r₂) v := by
  simp only [dotRow, Pi.sub_apply]; push_cast; ring

lemma abs_dotRow_le_rowL1_mul_norm (r : Row3) (v : Vec3) :
    |dotRow r v| ≤ (rowL1 r : ℝ) * ‖v‖ := by
  have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
  have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
  have h2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 2
  have ha : |dotRow r v| ≤ |(r 0 : ℝ)| * |v 0| + |(r 1 : ℝ)| * |v 1| + |(r 2 : ℝ)| * |v 2| := by
    unfold dotRow
    calc |(r 0 : ℝ) * v 0 + (r 1 : ℝ) * v 1 + (r 2 : ℝ) * v 2|
        ≤ |(r 0 : ℝ) * v 0 + (r 1 : ℝ) * v 1| + |(r 2 : ℝ) * v 2| := abs_add_le _ _
      _ ≤ |(r 0 : ℝ) * v 0| + |(r 1 : ℝ) * v 1| + |(r 2 : ℝ) * v 2| := by
          linarith [abs_add_le ((r 0 : ℝ) * v 0) ((r 1 : ℝ) * v 1)]
      _ = |(r 0 : ℝ)| * |v 0| + |(r 1 : ℝ)| * |v 1| + |(r 2 : ℝ)| * |v 2| := by
          simp [abs_mul]
  have hr : (rowL1 r : ℝ) = |(r 0 : ℝ)| + |(r 1 : ℝ)| + |(r 2 : ℝ)| := by
    simp [rowL1]
  rw [hr]
  nlinarith [abs_nonneg (r 0 : ℝ), abs_nonneg (r 1 : ℝ), abs_nonneg (r 2 : ℝ)]

lemma listMax_continuous {α : Type*} {f : α → Vec3 → ℝ} (hf : ∀ x, Continuous (f x)) :
    ∀ {L : List α} (hL : L ≠ []), Continuous (fun v => listMax (fun x => f x v) L hL)
  | [a], _ => hf a
  | a :: b :: rest, _ =>
    (hf a).max (listMax_continuous hf (List.cons_ne_nil b rest))

lemma listMax_smul {α : Type*} {f : α → Vec3 → ℝ}
    (hf : ∀ x t v, 0 ≤ t → f x (t • v) = t * f x v)
    {t : ℝ} (ht : 0 ≤ t) (v : Vec3) :
    ∀ {L : List α} (hL : L ≠ []),
      listMax (fun x => f x (t • v)) L hL = t * listMax (fun x => f x v) L hL
  | [a], _ => hf a t v ht
  | a :: b :: rest, _ => by
    simp only [listMax, hf a t v ht, listMax_smul hf ht v (List.cons_ne_nil b rest)]
    exact (mul_max_of_nonneg _ _ ht).symm

/-- Maximum evaluation of a list of rational rows. -/
def maxRow (rows : List Row3) (hrows : rows ≠ []) (v : Vec3) : ℝ :=
  listMax (fun r => dotRow r v) rows hrows

lemma maxRow_continuous (rows : List Row3) (hrows : rows ≠ []) : Continuous (maxRow rows hrows) :=
  listMax_continuous dotRow_continuous hrows

lemma maxRow_smul (rows : List Row3) (hrows : rows ≠ []) {t : ℝ} (ht : 0 ≤ t) (v : Vec3) :
    maxRow rows hrows (t • v) = t * maxRow rows hrows v :=
  listMax_smul (fun r t v _ => dotRow_smul r t v) ht v hrows

/-- A valid guarded planar max-affine system `(F, J, H)` as in `lift.md` and `bridge.md` §2. -/
structure GuardedSystem where
  F : List Aff2
  J : List Aff2
  H : List Aff2
  P : ℚ
  hF_ne : F ≠ []
  hJ_ne : J ≠ []
  hH_ne : H ≠ []
  hF_sub_J : ∀ r ∈ F, r ∈ J
  hF_slopes : ∀ r ∈ F, r.a < 1 ∧ r.b < 0
  hJ_slopes : ∀ r ∈ J, r.a < 1 ∧ r.b < 0
  hH_slopes : ∀ r ∈ H, r.a < 1 ∧ -1 < r.b ∧ r.b < 0
  hP_ge : 1 ≤ P
  hbound : ∀ p : ℝ × ℝ,
    listMax (fun r => r.eval p) J hJ_ne = listMax (fun r => r.eval p) F hF_ne →
    |p.1| ≤ (P : ℝ) ∧ |p.2| ≤ (P : ℝ)

namespace GuardedSystem

variable (G : GuardedSystem)

def evalF (p : ℝ × ℝ) : ℝ := listMax (fun r => r.eval p) G.F G.hF_ne
def evalJ (p : ℝ × ℝ) : ℝ := listMax (fun r => r.eval p) G.J G.hJ_ne
def evalH (p : ℝ × ℝ) : ℝ := listMax (fun r => r.eval p) G.H G.hH_ne

def evalFLift (s : ℚ) (u v w : ℝ) : ℝ := listMax (fun r => r.evalLift s u v w) G.F G.hF_ne
def evalJLift (s : ℚ) (u v w : ℝ) : ℝ := listMax (fun r => r.evalLift s u v w) G.J G.hJ_ne
def evalHLift (s : ℚ) (u v w : ℝ) : ℝ := listMax (fun r => r.evalLift s u v w) G.H G.hH_ne

/-- Planar iteration `U(y, z) = (F(y, z), H(z, F(y, z)))`. -/
def U (p : ℝ × ℝ) : ℝ × ℝ :=
  (G.evalF p, G.evalH (p.2, G.evalF p))

/-- Guard predicate `D(y, z) ↔ J(y, z) = F(y, z)`. -/
def D (p : ℝ × ℝ) : Prop :=
  G.evalJ p = G.evalF p

lemma evalF_le_evalJ (p : ℝ × ℝ) : G.evalF p ≤ G.evalJ p := by
  apply (listMax_le_iff _ G.hF_ne).2
  intro r hr
  exact le_listMax _ G.hJ_ne (G.hF_sub_J r hr)

lemma evalFLift_le_evalJLift (s : ℚ) (u v w : ℝ) :
    G.evalFLift s u v w ≤ G.evalJLift s u v w := by
  apply (listMax_le_iff _ G.hF_ne).2
  intro r hr
  exact le_listMax _ G.hJ_ne (G.hF_sub_J r hr)

lemma evalFLift_eq_mul {s : ℚ} (hs : 0 < s) {u v w : ℝ} (hw : 0 < w) :
    G.evalFLift s u v w = (s : ℝ) * w * G.evalF (u / ((s : ℝ) * w), v / ((s : ℝ) * w)) := by
  have hsw : 0 ≤ (s : ℝ) * w := by positivity
  apply le_antisymm
  · apply (listMax_le_iff _ G.hF_ne).2
    intro r hr
    rw [r.evalLift_eq_mul_eval hs hw]
    exact mul_le_mul_of_nonneg_left (le_listMax _ G.hF_ne hr) hsw
  · obtain ⟨r, hr, hreq⟩ := exists_eq_listMax (fun r : Aff2 => r.eval (u / ((s : ℝ) * w), v / ((s : ℝ) * w))) G.hF_ne
    rw [evalF, ← hreq, ← r.evalLift_eq_mul_eval hs hw]
    exact le_listMax _ G.hF_ne hr

lemma evalJLift_eq_mul {s : ℚ} (hs : 0 < s) {u v w : ℝ} (hw : 0 < w) :
    G.evalJLift s u v w = (s : ℝ) * w * G.evalJ (u / ((s : ℝ) * w), v / ((s : ℝ) * w)) := by
  have hsw : 0 ≤ (s : ℝ) * w := by positivity
  apply le_antisymm
  · apply (listMax_le_iff _ G.hJ_ne).2
    intro r hr
    rw [r.evalLift_eq_mul_eval hs hw]
    exact mul_le_mul_of_nonneg_left (le_listMax _ G.hJ_ne hr) hsw
  · obtain ⟨r, hr, hreq⟩ := exists_eq_listMax (fun r : Aff2 => r.eval (u / ((s : ℝ) * w), v / ((s : ℝ) * w))) G.hJ_ne
    rw [evalJ, ← hreq, ← r.evalLift_eq_mul_eval hs hw]
    exact le_listMax _ G.hJ_ne hr

lemma evalHLift_eq_mul {s : ℚ} (hs : 0 < s) {u v w : ℝ} (hw : 0 < w) :
    G.evalHLift s u v w = (s : ℝ) * w * G.evalH (u / ((s : ℝ) * w), v / ((s : ℝ) * w)) := by
  have hsw : 0 ≤ (s : ℝ) * w := by positivity
  apply le_antisymm
  · apply (listMax_le_iff _ G.hH_ne).2
    intro r hr
    rw [r.evalLift_eq_mul_eval hs hw]
    exact mul_le_mul_of_nonneg_left (le_listMax _ G.hH_ne hr) hsw
  · obtain ⟨r, hr, hreq⟩ := exists_eq_listMax (fun r : Aff2 => r.eval (u / ((s : ℝ) * w), v / ((s : ℝ) * w))) G.hH_ne
    rw [evalH, ← hreq, ← r.evalLift_eq_mul_eval hs hw]
    exact le_listMax _ G.hH_ne hr

/-- Translate all rows of `G` by `-M`. -/
def translate (M : ℕ) : GuardedSystem where
  F := G.F.map (Aff2.translate M)
  J := G.J.map (Aff2.translate M)
  H := G.H.map (Aff2.translate M)
  P := G.P + M
  hF_ne := by simpa using G.hF_ne
  hJ_ne := by simpa using G.hJ_ne
  hH_ne := by simpa using G.hH_ne
  hF_sub_J := by
    intro r hr
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    exact List.mem_map.2 ⟨r₀, G.hF_sub_J r₀ hr₀, rfl⟩
  hF_slopes := by
    intro r hr
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    simpa [Aff2.translate] using G.hF_slopes r₀ hr₀
  hJ_slopes := by
    intro r hr
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    simpa [Aff2.translate] using G.hJ_slopes r₀ hr₀
  hH_slopes := by
    intro r hr
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    simpa [Aff2.translate] using G.hH_slopes r₀ hr₀
  hP_ge := by linarith [G.hP_ge]
  hbound := by
    intro p hp
    have hmap : ∀ {L : List Aff2} (hL : L ≠ []) (q : ℝ × ℝ),
        listMax (fun r => r.eval q) (L.map (Aff2.translate M)) (by simpa using hL) =
        listMax (fun r => r.eval (q.1 + M, q.2 + M)) L hL - M := by
      intro L hL q
      apply le_antisymm
      · apply (listMax_le_iff _ _).2
        intro r hr
        obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
        rw [Aff2.eval_translate_shift]
        linarith [le_listMax (fun r : Aff2 => r.eval (q.1 + M, q.2 + M)) hL hr₀]
      · obtain ⟨r₀, hr₀, hreq⟩ := exists_eq_listMax (fun r : Aff2 => r.eval (q.1 + M, q.2 + M)) hL
        rw [← hreq, ← Aff2.eval_translate_shift M r₀ q]
        exact le_listMax _ _ (List.mem_map.2 ⟨r₀, hr₀, rfl⟩)
    rw [hmap G.hJ_ne p, hmap G.hF_ne p] at hp
    have hp' : listMax (fun r => r.eval (p.1 + M, p.2 + M)) G.J G.hJ_ne =
               listMax (fun r => r.eval (p.1 + M, p.2 + M)) G.F G.hF_ne := by linarith
    obtain ⟨h1, h2⟩ := G.hbound (p.1 + M, p.2 + M) hp'
    push_cast
    constructor
    · have := abs_sub p.1 (- (M : ℝ))
      rw [abs_le] at h1 ⊢
      constructor <;> linarith
    · rw [abs_le] at h2 ⊢
      constructor <;> linarith

lemma listMax_map_translate (M : ℕ) {L : List Aff2} (hL : L ≠ []) (q : ℝ × ℝ) :
    listMax (fun r => r.eval q) (L.map (Aff2.translate M)) (by simpa using hL) =
    listMax (fun r => r.eval (q.1 + M, q.2 + M)) L hL - M := by
  apply le_antisymm
  · apply (listMax_le_iff _ _).2
    intro r hr
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    rw [Aff2.eval_translate_shift]
    linarith [le_listMax (fun r : Aff2 => r.eval (q.1 + M, q.2 + M)) hL hr₀]
  · obtain ⟨r₀, hr₀, hreq⟩ := exists_eq_listMax (fun r : Aff2 => r.eval (q.1 + M, q.2 + M)) hL
    rw [← hreq, ← Aff2.eval_translate_shift M r₀ q]
    exact le_listMax _ _ (List.mem_map.2 ⟨r₀, hr₀, rfl⟩)

lemma translate_D_iff (M : ℕ) (p : ℝ × ℝ) :
    (G.translate M).D p ↔ G.D (p.1 + M, p.2 + M) := by
  unfold D evalJ evalF translate
  dsimp only
  rw [listMax_map_translate M G.hJ_ne p, listMax_map_translate M G.hF_ne p]
  constructor <;> intro h <;> linarith

lemma translate_U (M : ℕ) (p : ℝ × ℝ) :
    (G.translate M).U p =
    ((G.U (p.1 + M, p.2 + M)).1 - M, (G.U (p.1 + M, p.2 + M)).2 - M) := by
  unfold U evalF evalH translate
  dsimp only
  rw [listMax_map_translate M G.hF_ne p, listMax_map_translate M G.hH_ne]
  congr 1
  simp only [sub_add_cancel]

/-- Translation preserves existence of survivors in both directions. -/
theorem translate_hasSurvivor_iff (M : ℕ) :
    (∃ a : ℝ × ℝ, ∀ n, (G.translate M).D (((G.translate M).U)^[n] a)) ↔
    (∃ a : ℝ × ℝ, ∀ n, G.D (G.U^[n] a)) := by
  let sh : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + M, p.2 + M)
  have hiter : ∀ n p, sh (((G.translate M).U)^[n] p) = G.U^[n] (sh p) := by
    intro n
    induction n with
    | zero => intro p; simp
    | succ n ih =>
      intro p
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih p]
      rw [G.translate_U M]
      simp [sh]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨sh a, fun n => ?_⟩
    rw [← hiter n a]
    exact (G.translate_D_iff M _).1 (ha n)
  · rintro ⟨a, ha⟩
    refine ⟨(a.1 - M, a.2 - M), fun n => ?_⟩
    rw [G.translate_D_iff M]
    change G.D (sh (((G.translate M).U)^[n] (a.1 - M, a.2 - M)))
    rw [hiter n]
    simpa [sh] using ha n

/-- A guarded system whose intercepts are all strictly negative. -/
def NegIntercepts : Prop :=
  (∀ r ∈ G.F, r.c < 0) ∧ (∀ r ∈ G.J, r.c < 0) ∧ (∀ r ∈ G.H, r.c < 0)

/-- Existence of a positive integer translation making all intercepts strictly negative. -/
theorem exists_negIntercepts_translate : ∃ M : ℕ, 0 < M ∧ (G.translate M).NegIntercepts := by
  have hneg_row : ∀ r : Aff2, 0 < 1 - r.a - r.b → ∃ M : ℕ, ∀ m ≥ M, (r.translate m).c < 0 := by
    intro r hpos
    obtain ⟨M, hM⟩ := exists_nat_gt (r.c / (1 - r.a - r.b))
    refine ⟨M, fun m hm => ?_⟩
    have hm_gt : r.c / (1 - r.a - r.b) < (m : ℚ) := lt_of_lt_of_le hM (by exact_mod_cast hm)
    have hmul : r.c < (m : ℚ) * (1 - r.a - r.b) := (div_lt_iff₀ hpos).1 hm_gt
    simp only [Aff2.translate]
    linarith
  have hlist : ∀ L : List Aff2, (∀ r ∈ L, 0 < 1 - r.a - r.b) →
      ∃ M : ℕ, ∀ m ≥ M, ∀ r ∈ L, (r.translate m).c < 0 := by
    intro L hL
    induction L with
    | nil => exact ⟨0, fun _ _ _ hr => nomatch hr⟩
    | cons a rest ih =>
      obtain ⟨M₁, hM₁⟩ := hneg_row a (hL a (by simp))
      obtain ⟨M₂, hM₂⟩ := ih (fun r hr => hL r (List.mem_cons_of_mem a hr))
      refine ⟨max M₁ M₂, fun m hm r hr => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hr'
      · exact hM₁ m (le_trans (le_max_left _ _) hm)
      · exact hM₂ m (le_trans (le_max_right _ _) hm) r hr'
  obtain ⟨MF, hMF⟩ := hlist G.F (fun r hr => by have := G.hF_slopes r hr; linarith)
  obtain ⟨MJ, hMJ⟩ := hlist G.J (fun r hr => by have := G.hJ_slopes r hr; linarith)
  obtain ⟨MH, hMH⟩ := hlist G.H (fun r hr => by have := G.hH_slopes r hr; linarith)
  let M := max 1 (max MF (max MJ MH))
  refine ⟨M, by omega, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    exact hMF M (le_trans (le_max_left _ _) (le_max_right _ _)) r₀ hr₀
  · intro r hr
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    exact hMJ M (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) r₀ hr₀
  · intro r hr
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    exact hMH M (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) r₀ hr₀

/-! ### Explicit rational lifted rows `A`, `B`, `C`, `-λ` -/

def rowA (s : ℚ) (f h : Aff2) : Row3 :=
  let q := (1 + s * h.c) + (1 + h.b) * s * f.c
  ![q, -q + (1 + h.b) * f.a, -q + (1 + h.b) * f.b + h.a]

def rowB (s : ℚ) (j h : Aff2) : Row3 :=
  let r := 1 + s * h.c
  let D := r + s * j.c * (1 + h.b)
  ![r * j.a / D, (r * j.b - s * j.c * h.a) / D, s * j.c / D]

def rowC (s : ℚ) (h : Aff2) : Row3 :=
  let r := 1 + s * h.c
  ![h.a / r, s * h.c / r, (h.b - s * h.c) / r]

def rowLam (lam : ℚ) : Row3 :=
  ![-lam, -lam, -lam]

def rowsA (s : ℚ) : List Row3 :=
  G.F.flatMap fun f => G.H.map fun h => rowA s f h

def rowsB (s : ℚ) : List Row3 :=
  G.J.flatMap fun j => G.H.map fun h => rowB s j h

def rowsC (s : ℚ) : List Row3 :=
  G.H.map fun h => rowC s h

lemma rowsA_ne (s : ℚ) : G.rowsA s ≠ [] := by
  intro hempty
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil G.F G.hF_ne
  obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil G.H G.hH_ne
  have : rowA s f h ∈ G.rowsA s := by
    simp [rowsA]; exact ⟨f, hf, h, hh, rfl⟩
  simp [hempty] at this

lemma rowsB_ne (s : ℚ) : G.rowsB s ≠ [] := by
  intro hempty
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil G.J G.hJ_ne
  obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil G.H G.hH_ne
  have : rowB s j h ∈ G.rowsB s := by
    simp [rowsB]; exact ⟨j, hj, h, hh, rfl⟩
  simp [hempty] at this

lemma rowsC_ne (s : ℚ) : G.rowsC s ≠ [] := by
  simpa [rowsC] using G.hH_ne

def allRows (s lam : ℚ) : List Row3 :=
  rowLam lam :: (G.rowsA s ++ G.rowsB s ++ G.rowsC s)

lemma allRows_ne (s lam : ℚ) : G.allRows s lam ≠ [] :=
  List.cons_ne_nil _ _

def valA (s : ℚ) (v : Vec3) : ℝ := maxRow (G.rowsA s) (G.rowsA_ne s) v
def valB (s : ℚ) (v : Vec3) : ℝ := maxRow (G.rowsB s) (G.rowsB_ne s) v
def valC (s : ℚ) (v : Vec3) : ℝ := maxRow (G.rowsC s) (G.rowsC_ne s) v
def phi (s lam : ℚ) (v : Vec3) : ℝ := maxRow (G.allRows s lam) (G.allRows_ne s lam) v

lemma valA_le_phi (s lam : ℚ) (v : Vec3) : G.valA s v ≤ G.phi s lam v := by
  apply (listMax_le_iff _ _).2
  intro r hr
  exact le_listMax _ _ (by simp [allRows, hr])

lemma valB_le_phi (s lam : ℚ) (v : Vec3) : G.valB s v ≤ G.phi s lam v := by
  apply (listMax_le_iff _ _).2
  intro r hr
  exact le_listMax _ _ (by simp [allRows, hr])

lemma valC_le_phi (s lam : ℚ) (v : Vec3) : G.valC s v ≤ G.phi s lam v := by
  apply (listMax_le_iff _ _).2
  intro r hr
  exact le_listMax _ _ (by simp [allRows, hr])

lemma lam_le_phi (s lam : ℚ) (v : Vec3) : -(lam : ℝ) * (v 0 + v 1 + v 2) ≤ G.phi s lam v := by
  have hmem : rowLam lam ∈ G.allRows s lam := by simp [allRows]
  have hle := le_listMax (fun r => dotRow r v) (G.allRows_ne s lam) hmem
  unfold phi maxRow
  have : -(lam : ℝ) * (v 0 + v 1 + v 2) = dotRow (rowLam lam) v := by
    simp [dotRow, rowLam]; ring
  linarith

/-- Denominator positivity condition for rational scale `s > 0`. -/
def DenomsPos (s : ℚ) : Prop :=
  0 < s ∧
  (∀ h ∈ G.H, 0 < 1 + s * h.c) ∧
  (∀ j ∈ G.J, ∀ h ∈ G.H, 0 < 1 + s * h.c + s * j.c * (1 + h.b))

/-! ### Exact identities for `A`, `W`, `B`, `C` -/

lemma dotRow_rowA (s : ℚ) (f h : Aff2) (v : Vec3) :
    dotRow (rowA s f h) v =
    w v + f.evalLift s (v 1) (v 2) (w v) +
      h.evalLift s (v 2) (f.evalLift s (v 1) (v 2) (w v)) (w v) := by
  simp only [dotRow, rowA, w, Aff2.evalLift, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring

/-- `A(x, y, z) = w + p + H_s(z, p, w)` where `p = F_s(y, z, w)`. -/
theorem valA_eq (s : ℚ) (v : Vec3) :
    G.valA s v =
    w v + G.evalFLift s (v 1) (v 2) (w v) +
      G.evalHLift s (v 2) (G.evalFLift s (v 1) (v 2) (w v)) (w v) := by
  let p := G.evalFLift s (v 1) (v 2) (w v)
  apply le_antisymm
  · apply (listMax_le_iff _ _).2
    intro r hr
    simp only [rowsA, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨f, hf, h, hh, rfl⟩ := hr
    rw [dotRow_rowA]
    have hfp : f.evalLift s (v 1) (v 2) (w v) ≤ p := le_listMax _ G.hF_ne hf
    have hb_pos : 0 < 1 + (h.b : ℝ) := by
      have := (G.hH_slopes h hh).2.1
      have : (-1 : ℝ) < h.b := by exact_mod_cast this
      linarith
    have hH_mono :
        f.evalLift s (v 1) (v 2) (w v) +
          h.evalLift s (v 2) (f.evalLift s (v 1) (v 2) (w v)) (w v) ≤
        p + h.evalLift s (v 2) p (w v) := by
      have hfp' : f.evalLift s (v 1) (v 2) (w v) ≤ p := hfp
      change f.evalLift s (v 1) (v 2) (w v) +
          ((h.a : ℝ) * v 2 + (h.b : ℝ) * f.evalLift s (v 1) (v 2) (w v) + (s : ℝ) * (h.c : ℝ) * w v) ≤
        p + ((h.a : ℝ) * v 2 + (h.b : ℝ) * p + (s : ℝ) * (h.c : ℝ) * w v)
      nlinarith
    have hHp : h.evalLift s (v 2) p (w v) ≤ G.evalHLift s (v 2) p (w v) :=
      le_listMax _ G.hH_ne hh
    linarith
  · obtain ⟨f, hf, hfeq⟩ := exists_eq_listMax (fun f : Aff2 => f.evalLift s (v 1) (v 2) (w v)) G.hF_ne
    obtain ⟨h, hh, hheq⟩ := exists_eq_listMax (fun h : Aff2 => h.evalLift s (v 2) p (w v)) G.hH_ne
    have hmem : rowA s f h ∈ G.rowsA s := by
      simp only [rowsA, List.mem_flatMap, List.mem_map]
      exact ⟨f, hf, h, hh, rfl⟩
    have hle := le_listMax (fun r => dotRow r v) (G.rowsA_ne s) hmem
    rw [dotRow_rowA] at hle
    have hfeq' : f.evalLift s (v 1) (v 2) (w v) = p := hfeq
    rw [hfeq', show h.evalLift s (v 2) p (w v) = G.evalHLift s (v 2) p (w v) from hheq] at hle
    exact hle

/-- The auxiliary function `W_h(t) = (X - (1+e)t - d*z) / (1 + s*c)`. -/
noncomputable def Wrow (s : ℚ) (z X t : ℝ) (h : Aff2) : ℝ :=
  (X - (1 + (h.b : ℝ)) * t - (h.a : ℝ) * z) / (1 + (s : ℝ) * (h.c : ℝ))

/-- `W(t) = min_H W_h(t)`. -/
noncomputable def Wfun (s : ℚ) (z X t : ℝ) : ℝ :=
  listMin (Wrow s z X t) G.H G.hH_ne

lemma Wrow_ge_iff {s : ℚ} (hden : G.DenomsPos s) {h : Aff2} (hh : h ∈ G.H) (z X t u : ℝ) :
    u ≤ Wrow s z X t h ↔ u + t + h.evalLift s z t u ≤ X := by
  have hr : 0 < 1 + (s : ℝ) * (h.c : ℝ) := by exact_mod_cast hden.2.1 h hh
  rw [Wrow, le_div_iff₀ hr]
  simp only [Aff2.evalLift]
  constructor <;> intro H <;> linarith

lemma Wfun_ge_iff {s : ℚ} (hden : G.DenomsPos s) (z X t u : ℝ) :
    u ≤ G.Wfun s z X t ↔ u + t + G.evalHLift s z t u ≤ X := by
  rw [Wfun, le_listMin_iff]
  constructor
  · intro hall
    obtain ⟨h, hh, hheq⟩ := exists_eq_listMax (fun h : Aff2 => h.evalLift s z t u) G.hH_ne
    have := (G.Wrow_ge_iff hden hh z X t u).1 (hall h hh)
    change u + t + G.evalHLift s z t u ≤ X
    unfold evalHLift
    linarith
  · intro hle h hh
    exact (G.Wrow_ge_iff hden hh z X t u).2 (by
      have := le_listMax (fun h : Aff2 => h.evalLift s z t u) G.hH_ne hh
      unfold evalHLift at hle
      linarith)

lemma Wfun_le_iff {s : ℚ} (hden : G.DenomsPos s) (z X t u : ℝ) :
    G.Wfun s z X t ≤ u ↔ X ≤ u + t + G.evalHLift s z t u := by
  rw [Wfun, listMin_le_iff]
  constructor
  · rintro ⟨h, hh, hle⟩
    have hr : 0 < 1 + (s : ℝ) * (h.c : ℝ) := by exact_mod_cast hden.2.1 h hh
    rw [Wrow, div_le_iff₀ hr] at hle
    have hmax : h.evalLift s z t u ≤ G.evalHLift s z t u :=
      le_listMax (fun h : Aff2 => h.evalLift s z t u) G.hH_ne hh
    simp only [Aff2.evalLift] at hmax
    linarith
  · intro hle
    obtain ⟨h, hh, hheq⟩ := exists_eq_listMax (fun h : Aff2 => h.evalLift s z t u) G.hH_ne
    refine ⟨h, hh, ?_⟩
    have hr : 0 < 1 + (s : ℝ) * (h.c : ℝ) := by exact_mod_cast hden.2.1 h hh
    rw [Wrow, div_le_iff₀ hr]
    unfold evalHLift at hle
    rw [← hheq] at hle
    simp only [Aff2.evalLift] at hle
    linarith

lemma Wfun_eq_iff {s : ℚ} (hden : G.DenomsPos s) (z X t u : ℝ) :
    G.Wfun s z X t = u ↔ X = u + t + G.evalHLift s z t u := by
  constructor
  · intro h
    exact le_antisymm ((G.Wfun_le_iff hden z X t u).1 h.le) ((G.Wfun_ge_iff hden z X t u).1 h.ge)
  · intro h
    exact le_antisymm ((G.Wfun_le_iff hden z X t u).2 h.le) ((G.Wfun_ge_iff hden z X t u).2 h.ge)

lemma Wfun_strictAnti {s : ℚ} (hden : G.DenomsPos s) (z X : ℝ) :
    StrictAnti (G.Wfun s z X) := by
  intro t₁ t₂ ht
  obtain ⟨h, hh, hheq⟩ := exists_eq_listMin (Wrow s z X t₁) G.hH_ne
  have h1 : G.Wfun s z X t₁ = Wrow s z X t₁ h := hheq.symm
  have h2 : G.Wfun s z X t₂ ≤ Wrow s z X t₂ h := listMin_le _ G.hH_ne hh
  have hr : 0 < 1 + (s : ℝ) * (h.c : ℝ) := by exact_mod_cast hden.2.1 h hh
  have hb : 0 < 1 + (h.b : ℝ) := by
    have : (-1 : ℝ) < h.b := by exact_mod_cast (G.hH_slopes h hh).2.1
    linarith
  have hstrict : Wrow s z X t₂ h < Wrow s z X t₁ h := by
    unfold Wrow
    apply div_lt_div_of_pos_right _ hr
    nlinarith
  linarith

/-- `C(z, X, t) = X - t - W(t)`. -/
theorem valC_eq {s : ℚ} (hden : G.DenomsPos s) (z X t : ℝ) :
    G.valC s ![z, X, t] = X - t - G.Wfun s z X t := by
  have hrow : ∀ h ∈ G.H, dotRow (rowC s h) ![z, X, t] = X - t - Wrow s z X t h := by
    intro h hh
    have hr : (1 + (s : ℝ) * (h.c : ℝ)) ≠ 0 := ne_of_gt (by exact_mod_cast hden.2.1 h hh)
    simp only [dotRow, rowC, Wrow, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast
    field_simp
    ring
  apply le_antisymm
  · apply (listMax_le_iff _ _).2
    intro r hr
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hr
    rw [hrow h hh]
    unfold Wfun
    linarith [listMin_le (Wrow s z X t) G.hH_ne hh]
  · obtain ⟨h, hh, hheq⟩ := exists_eq_listMin (Wrow s z X t) G.hH_ne
    have hmem : rowC s h ∈ G.rowsC s := List.mem_map.2 ⟨h, hh, rfl⟩
    have hle := le_listMax (fun r => dotRow r ![z, X, t]) (G.rowsC_ne s) hmem
    rw [hrow h hh, hheq] at hle
    exact hle

lemma rowB_le_iff {s : ℚ} (hden : G.DenomsPos s) {j h : Aff2} (hj : j ∈ G.J) (hh : h ∈ G.H)
    (y z X t : ℝ) :
    dotRow (rowB s j h) ![y, z, X] ≤ t ↔ j.evalLift s y z (Wrow s z X t h) ≤ t := by
  have hr : 0 < 1 + (s : ℝ) * (h.c : ℝ) := by exact_mod_cast hden.2.1 h hh
  have hD : 0 < 1 + (s : ℝ) * (h.c : ℝ) + (s : ℝ) * (j.c : ℝ) * (1 + (h.b : ℝ)) := by
    exact_mod_cast hden.2.2 j hj h hh
  have halg : dotRow (rowB s j h) ![y, z, X] ≤ t ↔
      0 ≤ (1 + (s : ℝ) * (h.c : ℝ)) * (t - j.evalLift s y z (Wrow s z X t h)) := by
    simp only [dotRow, rowB, Aff2.evalLift, Wrow, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast
    have h1 : (1 + (s : ℝ) * (h.c : ℝ) + (s : ℝ) * (j.c : ℝ) * (1 + (h.b : ℝ))) ≠ 0 := hD.ne'
    have h2 : (1 + (s : ℝ) * (h.c : ℝ)) ≠ 0 := hr.ne'
    have heq :
        ((1 + (s : ℝ) * (h.c : ℝ)) * (t - ((j.a : ℝ) * y + (j.b : ℝ) * z +
          (s : ℝ) * (j.c : ℝ) * ((X - (1 + (h.b : ℝ)) * t - (h.a : ℝ) * z) / (1 + (s : ℝ) * (h.c : ℝ)))))) =
        (1 + (s : ℝ) * (h.c : ℝ) + (s : ℝ) * (j.c : ℝ) * (1 + (h.b : ℝ))) *
        (t - ((1 + (s : ℝ) * (h.c : ℝ)) * (j.a : ℝ) / (1 + (s : ℝ) * (h.c : ℝ) + (s : ℝ) * (j.c : ℝ) * (1 + (h.b : ℝ))) * y +
              ((1 + (s : ℝ) * (h.c : ℝ)) * (j.b : ℝ) - (s : ℝ) * (j.c : ℝ) * (h.a : ℝ)) / (1 + (s : ℝ) * (h.c : ℝ) + (s : ℝ) * (j.c : ℝ) * (1 + (h.b : ℝ))) * z +
              (s : ℝ) * (j.c : ℝ) / (1 + (s : ℝ) * (h.c : ℝ) + (s : ℝ) * (j.c : ℝ) * (1 + (h.b : ℝ))) * X)) := by
      field_simp
      ring
    rw [heq]
    constructor
    · intro hle; exact mul_nonneg hD.le (by linarith)
    · intro hnn; have := nonneg_of_mul_nonneg_right hnn hD; linarith
  rw [halg]
  constructor
  · intro hnn; linarith [nonneg_of_mul_nonneg_right hnn hr]
  · intro hle; exact mul_nonneg hr.le (by linarith)

lemma le_rowB_iff {s : ℚ} (hden : G.DenomsPos s) {j h : Aff2} (hj : j ∈ G.J) (hh : h ∈ G.H)
    (y z X t : ℝ) :
    t ≤ dotRow (rowB s j h) ![y, z, X] ↔ t ≤ j.evalLift s y z (Wrow s z X t h) := by
  have hr : 0 < 1 + (s : ℝ) * (h.c : ℝ) := by exact_mod_cast hden.2.1 h hh
  have hD : 0 < 1 + (s : ℝ) * (h.c : ℝ) + (s : ℝ) * (j.c : ℝ) * (1 + (h.b : ℝ)) := by
    exact_mod_cast hden.2.2 j hj h hh
  have heq :
      ((1 + (s : ℝ) * (h.c : ℝ)) * (j.evalLift s y z (Wrow s z X t h) - t)) =
      (1 + (s : ℝ) * (h.c : ℝ) + (s : ℝ) * (j.c : ℝ) * (1 + (h.b : ℝ))) *
      (dotRow (rowB s j h) ![y, z, X] - t) := by
    simp only [dotRow, rowB, Aff2.evalLift, Wrow, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast
    have h1 : (1 + (s : ℝ) * (h.c : ℝ) + (s : ℝ) * (j.c : ℝ) * (1 + (h.b : ℝ))) ≠ 0 := hD.ne'
    have h2 : (1 + (s : ℝ) * (h.c : ℝ)) ≠ 0 := hr.ne'
    field_simp
    ring
  constructor
  · intro hle
    have hnn : 0 ≤ (1 + (s : ℝ) * (h.c : ℝ)) * (j.evalLift s y z (Wrow s z X t h) - t) := by
      rw [heq]; exact mul_nonneg hD.le (by linarith)
    linarith [nonneg_of_mul_nonneg_right hnn hr]
  · intro hle
    have hnn : 0 ≤ (1 + (s : ℝ) * (h.c : ℝ) + (s : ℝ) * (j.c : ℝ) * (1 + (h.b : ℝ))) *
        (dotRow (rowB s j h) ![y, z, X] - t) := by
      rw [← heq]; exact mul_nonneg hr.le (by linarith)
    linarith [nonneg_of_mul_nonneg_right hnn hD]

/-- `B(y, z, X) ≤ t ↔ J_s(y, z, W(t)) ≤ t`. -/
theorem valB_le_iff {s : ℚ} (hneg : G.NegIntercepts) (hden : G.DenomsPos s) (y z X t : ℝ) :
    G.valB s ![y, z, X] ≤ t ↔ G.evalJLift s y z (G.Wfun s z X t) ≤ t := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hden.1
  constructor
  · intro hB
    apply (listMax_le_iff _ G.hJ_ne).2
    intro j hj
    obtain ⟨h, hh, hheq⟩ := exists_eq_listMin (Wrow s z X t) G.hH_ne
    have hmem : rowB s j h ∈ G.rowsB s := by
      simp only [rowsB, List.mem_flatMap, List.mem_map]
      exact ⟨j, hj, h, hh, rfl⟩
    have hrow : dotRow (rowB s j h) ![y, z, X] ≤ t :=
      (le_listMax (fun r => dotRow r ![y, z, X]) (G.rowsB_ne s) hmem).trans hB
    have := (G.rowB_le_iff hden hj hh y z X t).1 hrow
    rwa [hheq] at this
  · intro hJ
    apply (listMax_le_iff _ (G.rowsB_ne s)).2
    intro r hr
    simp only [rowsB, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨j, hj, h, hh, rfl⟩ := hr
    apply (G.rowB_le_iff hden hj hh y z X t).2
    have hWle : G.Wfun s z X t ≤ Wrow s z X t h := listMin_le _ G.hH_ne hh
    have hkc : (s : ℝ) * (j.c : ℝ) < 0 := by
      have : (j.c : ℝ) < 0 := by exact_mod_cast hneg.2.1 j hj
      nlinarith
    have hmono : j.evalLift s y z (Wrow s z X t h) ≤ j.evalLift s y z (G.Wfun s z X t) := by
      simp only [Aff2.evalLift]; nlinarith
    exact hmono.trans ((le_listMax _ G.hJ_ne hj).trans hJ)

/-- `t ≤ B(y, z, X) ↔ t ≤ J_s(y, z, W(t))`. -/
theorem le_valB_iff {s : ℚ} (hneg : G.NegIntercepts) (hden : G.DenomsPos s) (y z X t : ℝ) :
    t ≤ G.valB s ![y, z, X] ↔ t ≤ G.evalJLift s y z (G.Wfun s z X t) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hden.1
  constructor
  · intro hB
    obtain ⟨r, hr, hreq⟩ := exists_eq_listMax (fun r => dotRow r ![y, z, X]) (G.rowsB_ne s)
    simp only [rowsB, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨j, hj, h, hh, rfl⟩ := hr
    have hrow : t ≤ dotRow (rowB s j h) ![y, z, X] := by
      unfold valB maxRow at hB; linarith
    have htJ := (G.le_rowB_iff hden hj hh y z X t).1 hrow
    have hWle : G.Wfun s z X t ≤ Wrow s z X t h := listMin_le _ G.hH_ne hh
    have hkc : (s : ℝ) * (j.c : ℝ) < 0 := by
      have : (j.c : ℝ) < 0 := by exact_mod_cast hneg.2.1 j hj
      nlinarith
    have hmono : j.evalLift s y z (Wrow s z X t h) ≤ j.evalLift s y z (G.Wfun s z X t) := by
      simp only [Aff2.evalLift]; nlinarith
    exact (htJ.trans hmono).trans (le_listMax _ G.hJ_ne hj)
  · intro hJ
    obtain ⟨j, hj, hjeq⟩ := exists_eq_listMax (fun j : Aff2 => j.evalLift s y z (G.Wfun s z X t)) G.hJ_ne
    obtain ⟨h, hh, hheq⟩ := exists_eq_listMin (Wrow s z X t) G.hH_ne
    have hmem : rowB s j h ∈ G.rowsB s := by
      simp only [rowsB, List.mem_flatMap, List.mem_map]
      exact ⟨j, hj, h, hh, rfl⟩
    have htrow : t ≤ dotRow (rowB s j h) ![y, z, X] := by
      apply (G.le_rowB_iff hden hj hh y z X t).2
      rw [hheq]
      change t ≤ j.evalLift s y z (G.Wfun s z X t)
      unfold evalJLift at hJ
      linarith
    exact htrow.trans (le_listMax _ (G.rowsB_ne s) hmem)

theorem valB_eq_iff {s : ℚ} (hneg : G.NegIntercepts) (hden : G.DenomsPos s) (y z X t : ℝ) :
    G.valB s ![y, z, X] = t ↔ G.evalJLift s y z (G.Wfun s z X t) = t :=
  ⟨fun h => le_antisymm ((G.valB_le_iff hneg hden y z X t).1 h.le)
                         ((G.le_valB_iff hneg hden y z X t).1 h.ge),
   fun h => le_antisymm ((G.valB_le_iff hneg hden y z X t).2 h.le)
                         ((G.le_valB_iff hneg hden y z X t).2 h.ge)⟩

/-- Three-step monotonicity and equality characterization for `A`-active triples. -/
theorem three_step_mono_and_eq {s lam : ℚ} (hneg : G.NegIntercepts) (hden : G.DenomsPos s)
    (v : Vec3) (hact : G.phi s lam v = G.valA s v) :
    w (R (G.phi s lam) v) ≤ w v ∧
    (w (R (G.phi s lam) v) = w v →
      let X := G.phi s lam v
      let t := G.phi s lam ![v 1, v 2, X]
      let Z := G.phi s lam ![v 2, X, t]
      let p := G.evalFLift s (v 1) (v 2) (w v)
      t = p ∧
      G.evalJLift s (v 1) (v 2) (w v) = p ∧
      Z = G.evalHLift s (v 2) p (w v)) := by
  let X := G.phi s lam v
  let t := G.phi s lam ![v 1, v 2, X]
  let Z := G.phi s lam ![v 2, X, t]
  let p := G.evalFLift s (v 1) (v 2) (w v)
  have hRv : R (G.phi s lam) v = ![X, t, Z] := by
    simp [R, step, X, t, Z, Function.iterate_succ_apply']
  have hX : X = w v + p + G.evalHLift s (v 2) p (w v) := by
    rw [show X = G.valA s v from hact]
    exact G.valA_eq s v
  have hWp : G.Wfun s (v 2) X p = w v :=
    (G.Wfun_eq_iff hden (v 2) X p (w v)).2 hX
  have hp_le_B : p ≤ G.valB s ![v 1, v 2, X] := by
    apply (G.le_valB_iff hneg hden (v 1) (v 2) X p).2
    rw [hWp]
    exact G.evalFLift_le_evalJLift s (v 1) (v 2) (w v)
  have hB_le_t : G.valB s ![v 1, v 2, X] ≤ t := G.valB_le_phi s lam ![v 1, v 2, X]
  have hp_le_t : p ≤ t := hp_le_B.trans hB_le_t
  have hC_le_Z : X - t - G.Wfun s (v 2) X t ≤ Z := by
    rw [← G.valC_eq hden (v 2) X t]
    exact G.valC_le_phi s lam ![v 2, X, t]
  have hwR_le_Wt : w (R (G.phi s lam) v) ≤ G.Wfun s (v 2) X t := by
    rw [hRv]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hWt_le_Wp : G.Wfun s (v 2) X t ≤ G.Wfun s (v 2) X p :=
    (G.Wfun_strictAnti hden (v 2) X).antitone hp_le_t
  refine ⟨by linarith, fun hweq => ?_⟩
  have hWt_eq_Wp : G.Wfun s (v 2) X t = G.Wfun s (v 2) X p := by linarith
  have ht_eq_p : t = p := (G.Wfun_strictAnti hden (v 2) X).injective hWt_eq_Wp
  have hB_eq_p : G.valB s ![v 1, v 2, X] = p := by linarith
  have hJ_eq_p : G.evalJLift s (v 1) (v 2) (w v) = p := by
    have := (G.valB_eq_iff hneg hden (v 1) (v 2) X p).1 hB_eq_p
    rwa [hWp] at this
  have hZ_eq : Z = G.evalHLift s (v 2) p (w v) := by
    have hwRv : X - t - Z = w v := by
      rw [hRv] at hweq
      simpa [w] using hweq
    linarith
  exact ⟨ht_eq_p, hJ_eq_p, hZ_eq⟩

/-! ### Effective rational parameter conditions (`bridge.md` §3) -/

/-- `P' ≥ 1` bounding `|u|, |v|, |p|, |q|` on `D` (from two affine interval evaluations). -/
def boundP' : ℚ :=
  let maxAbsAff (r : Aff2) (R : ℚ) : ℚ := (|r.a| + |r.b|) * R + |r.c|
  let PF := max G.P (G.F.foldr (fun r acc => max (maxAbsAff r G.P) acc) 0)
  max PF (G.H.foldr (fun h acc => max (maxAbsAff h PF) acc) 0)

lemma boundP'_ge_P : G.P ≤ G.boundP' := by
  unfold boundP'
  exact le_trans (le_max_left _ _) (le_max_left _ _)

lemma abs_eval_le_foldr (L : List Aff2) (hL : L ≠ []) (p : ℝ × ℝ) {R : ℚ}
    (h1 : |p.1| ≤ (R : ℝ)) (h2 : |p.2| ≤ (R : ℝ)) :
    |listMax (fun r => r.eval p) L hL| ≤
    (L.foldr (fun r acc => max ((|r.a| + |r.b|) * R + |r.c|) acc) 0 : ℚ) := by
  have hmem_le : ∀ r ∈ L, |r.eval p| ≤
      ((L.foldr (fun r acc => max ((|r.a| + |r.b|) * R + |r.c|) acc) 0 : ℚ) : ℝ) := by
    intro r hr
    have hrow : |r.eval p| ≤ ((|r.a| + |r.b|) * R + |r.c| : ℚ) := by
      simp only [Aff2.eval]; push_cast
      calc |(r.a : ℝ) * p.1 + (r.b : ℝ) * p.2 + (r.c : ℝ)|
          ≤ |(r.a : ℝ) * p.1 + (r.b : ℝ) * p.2| + |(r.c : ℝ)| := abs_add_le _ _
        _ ≤ |(r.a : ℝ) * p.1| + |(r.b : ℝ) * p.2| + |(r.c : ℝ)| := by
            linarith [abs_add_le ((r.a : ℝ) * p.1) ((r.b : ℝ) * p.2)]
        _ = |(r.a : ℝ)| * |p.1| + |(r.b : ℝ)| * |p.2| + |(r.c : ℝ)| := by simp [abs_mul]
        _ ≤ |(r.a : ℝ)| * (R : ℝ) + |(r.b : ℝ)| * (R : ℝ) + |(r.c : ℝ)| := by
            nlinarith [abs_nonneg (r.a : ℝ), abs_nonneg (r.b : ℝ)]
        _ = (|(r.a : ℝ)| + |(r.b : ℝ)|) * (R : ℝ) + |(r.c : ℝ)| := by ring
    have hfold : ∀ (M : List Aff2), r ∈ M →
        (|r.a| + |r.b|) * R + |r.c| ≤
        M.foldr (fun x acc => max ((|x.a| + |x.b|) * R + |x.c|) acc) 0 := by
      intro M hrM
      induction M with
      | nil => nomatch hrM
      | cons a rest ih =>
        rcases List.mem_cons.1 hrM with rfl | hr'
        · exact le_max_left _ _
        · exact (ih hr').trans (le_max_right _ _)
    exact hrow.trans (by exact_mod_cast hfold L hr)
  obtain ⟨r, hr, hreq⟩ := exists_eq_listMax (fun r : Aff2 => r.eval p) hL
  rw [← hreq]
  exact hmem_le r hr

lemma U_abs_le_boundP' {p : ℝ × ℝ} (hD : G.D p) :
    |p.1| ≤ (G.boundP' : ℝ) ∧ |p.2| ≤ (G.boundP' : ℝ) ∧
    |(G.U p).1| ≤ (G.boundP' : ℝ) ∧ |(G.U p).2| ≤ (G.boundP' : ℝ) := by
  obtain ⟨hp1, hp2⟩ := G.hbound p hD
  have hP_le : (G.P : ℝ) ≤ (G.boundP' : ℝ) := by exact_mod_cast G.boundP'_ge_P
  let PF : ℚ := max G.P (G.F.foldr (fun r acc => max ((|r.a| + |r.b|) * G.P + |r.c|) acc) 0)
  have hPF_le : (PF : ℝ) ≤ (G.boundP' : ℝ) := by
    exact_mod_cast (le_max_left PF _ : PF ≤ G.boundP')
  have hF_abs : |G.evalF p| ≤ (PF : ℝ) := by
    have h1 := abs_eval_le_foldr G.F G.hF_ne p hp1 hp2
    have h2 : (G.F.foldr (fun r acc => max ((|r.a| + |r.b|) * G.P + |r.c|) acc) 0 : ℚ) ≤ PF :=
      le_max_right _ _
    exact h1.trans (by exact_mod_cast h2)
  have hp2_PF : |p.2| ≤ (PF : ℝ) := hp2.trans (by exact_mod_cast (le_max_left G.P _ : G.P ≤ PF))
  have hH_abs : |G.evalH (p.2, G.evalF p)| ≤ (G.boundP' : ℝ) := by
    have h1 := abs_eval_le_foldr G.H G.hH_ne (p.2, G.evalF p) hp2_PF hF_abs
    have h2 : (G.H.foldr (fun h acc => max ((|h.a| + |h.b|) * PF + |h.c|) acc) 0 : ℚ) ≤ G.boundP' :=
      le_max_right _ _
    exact h1.trans (by exact_mod_cast h2)
  exact ⟨hp1.trans hP_le, hp2.trans hP_le, hF_abs.trans hPF_le, hH_abs⟩

/-- Strict rational parameters `(η, lam, L₀, s)` matching `bridge.md` §3. -/
structure ValidParams where
  η : ℚ
  lam : ℚ
  L₀ : ℚ
  s : ℚ
  g1 : Row3
  g2 : Row3
  g3 : Row3
  hg1_mem : g1 ∈ G.rowsA 0
  hg2_mem : g2 ∈ G.rowsC 0
  hg3_mem : g3 ∈ G.rowsB 0
  hη_pos : 0 < η
  hη_lt : η < 1 / 4
  hlam_pos : 0 < lam
  h6lam_lt : 6 * lam < η
  hL₀_ge : 1 ≤ L₀
  hlamL₀ : 3 * lam * L₀ < η ^ 2 / 4
  -- Zero-scale slope bounds
  hA0_trail : ∀ r ∈ G.rowsA 0, r 1 ≤ -η ∧ r 2 ≤ -η
  hA0_L1 : ∀ r ∈ G.rowsA 0, rowL1 r ≤ L₀
  hB0_pos : ∀ r ∈ G.rowsB 0, max 0 (r 0) + max 0 (r 1) ≤ 1 - 4 * η
  hB0_L1 : ∀ r ∈ G.rowsB 0, rowL1 r ≤ L₀
  hC0_pos : ∀ r ∈ G.rowsC 0, max 0 (r 0) + max 0 (r 2) ≤ 1 - 4 * η
  hC0_L1 : ∀ r ∈ G.rowsC 0, rowL1 r ≤ L₀
  -- Scale s conditions
  hden : G.DenomsPos s
  hA_dev : ∀ f ∈ G.F, ∀ h ∈ G.H, rowL1 (rowA s f h - rowA 0 f h) < η ^ 2 / 4
  hB_dev : ∀ j ∈ G.J, ∀ h ∈ G.H, rowL1 (rowB s j h - rowB 0 j h) < η ^ 2 / 4
  hC_dev : ∀ h ∈ G.H, rowL1 (rowC s h - rowC 0 h) < η ^ 2 / 4
  -- Forward strict margin conditions at `e₁ = (1,0,0)`, `e₃ = (0,0,1)`, `e₂ = (0,1,0)`
  hfwd_e1 : ∀ l ∈ rowLam lam :: (G.rowsB s ++ G.rowsC s),
    ∀ f ∈ G.F, ∀ h ∈ G.H,
      (rowA s f h - l) 0 > 2 * s * G.boundP' * rowL1 (rowA s f h - l)
  hfwd_e3 : ∀ l ∈ rowLam lam :: (G.rowsA s ++ G.rowsC s),
    ∀ j ∈ G.J, ∀ h ∈ G.H,
      (rowB s j h - l) 2 > 2 * s * G.boundP' * rowL1 (rowB s j h - l)
  hfwd_e2 : ∀ l ∈ rowLam lam :: (G.rowsA s ++ G.rowsB s),
    ∀ h ∈ G.H,
      (rowC s h - l) 1 > 2 * s * G.boundP' * rowL1 (rowC s h - l)

/-- Explicit row ℓ¹ bound `L` for `G.phi s lam`. -/
def boundL (s lam : ℚ) : ℚ :=
  max 1 ((G.allRows s lam).foldr (fun r acc => max (rowL1 r) acc) 0)

lemma boundL_ge_one (s lam : ℚ) : 1 ≤ G.boundL s lam := le_max_left _ _

lemma step_phi_norm_le (s lam : ℚ) (v : Vec3) :
    ‖step (G.phi s lam) v‖ ≤ (G.boundL s lam : ℝ) * ‖v‖ := by
  have hL1 : (1 : ℝ) ≤ (G.boundL s lam : ℝ) := by exact_mod_cast G.boundL_ge_one s lam
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · have h := norm_le_pi_norm v 1; rw [Real.norm_eq_abs] at h
    exact h.trans (by nlinarith [norm_nonneg v])
  · have h := norm_le_pi_norm v 2; rw [Real.norm_eq_abs] at h
    exact h.trans (by nlinarith [norm_nonneg v])
  · obtain ⟨r, hr, hreq⟩ := exists_eq_listMax (fun r => dotRow r v) (G.allRows_ne s lam)
    change |G.phi s lam v| ≤ _
    unfold phi maxRow
    rw [← hreq]
    have hfold : ∀ (M : List Row3), r ∈ M →
        rowL1 r ≤ M.foldr (fun x acc => max (rowL1 x) acc) 0 := by
      intro M hrM
      induction M with
      | nil => nomatch hrM
      | cons a rest ih =>
        rcases List.mem_cons.1 hrM with rfl | hr'
        · exact le_max_left _ _
        · exact (ih hr').trans (le_max_right _ _)
    have hrL : (rowL1 r : ℝ) ≤ (G.boundL s lam : ℝ) := by
      exact_mod_cast (hfold _ hr).trans (le_max_right 1 _)
    exact (abs_dotRow_le_rowL1_mul_norm r v).trans
      (mul_le_mul_of_nonneg_right hrL (norm_nonneg v))

/-- Auxiliary lemma: `c * x ≤ max 0 c + |c| * (3*lam)` for `x ∈ [-3*lam, 1]`. -/
private lemma mul_le_pos_add_abs (c x lam : ℝ) (hlam : 0 < lam)
    (hlo : -3 * lam ≤ x) (hhi : x ≤ 1) :
    c * x ≤ max 0 c + |c| * (3 * lam) := by
  rcases le_or_gt 0 c with hc | hc
  · rw [max_eq_right hc, abs_of_nonneg hc]
    nlinarith
  · rw [max_eq_left hc.le, abs_of_neg hc]
    nlinarith

/-- Auxiliary lemma: `b * y ≤ -η * max 0 y + |b| * (3*lam)` for `b ≤ -η` and `y ∈ [-3*lam, 1]`. -/
private lemma mul_le_neg_eta_posPart (b y η lam : ℝ) (hη : 0 < η) (hlam : 0 < lam)
    (hb : b ≤ -η) (hlo : -3 * lam ≤ y) :
    b * y ≤ -η * max 0 y + |b| * (3 * lam) := by
  have hab : |b| = -b := abs_of_neg (by linarith)
  rcases le_or_gt 0 y with hy | hy
  · rw [max_eq_right hy, hab]
    nlinarith
  · rw [max_eq_left hy.le, hab]
    nlinarith

/-- Auxiliary lemma for forward strict margin at basis vector `e_idx`. -/
private lemma dotRow_strict_of_margin {g l : Row3} {idx : Fin 3} {ε : ℝ} {v : Vec3}
    (hdist : ∀ i : Fin 3, |v i - (if i = idx then (1 : ℝ) else 0)| ≤ ε)
    (hmargin : ε * (rowL1 (g - l) : ℝ) < ((g - l) idx : ℝ)) :
    dotRow l v < dotRow g v := by
  have hdiff : dotRow g v - dotRow l v = dotRow (g - l) v := dotRow_sub g l v
  let e : Vec3 := fun i => if i = idx then 1 else 0
  have he : dotRow (g - l) e = ((g - l) idx : ℝ) := by
    fin_cases idx <;> simp [dotRow, e]
  have hnorm_sub : ‖v - e‖ ≤ ε := by
    have hε_nn : 0 ≤ ε := (abs_nonneg _).trans (hdist 0)
    refine (pi_norm_le_iff_of_nonneg hε_nn).2 ?_
    intro i
    simpa [Real.norm_eq_abs, Pi.sub_apply, e] using hdist i
  have hrem : |dotRow (g - l) (v - e)| ≤ (rowL1 (g - l) : ℝ) * ε :=
    (abs_dotRow_le_rowL1_mul_norm (g - l) (v - e)).trans
      (mul_le_mul_of_nonneg_left hnorm_sub (by exact_mod_cast rowL1_nonneg _))
  have hsplit : dotRow (g - l) v = dotRow (g - l) e + dotRow (g - l) (v - e) := by
    simp [dotRow, Pi.sub_apply]; ring
  have hgt : 0 < dotRow (g - l) v := by
    rw [hsplit, he]
    linarith [(abs_le.1 hrem).1]
  linarith

/-- Build a `CoreSystem (ℝ × ℝ)` from a negatively intercepted `GuardedSystem` and `ValidParams`. -/
noncomputable def toCoreSystem (hneg : G.NegIntercepts) (vp : G.ValidParams) : CoreSystem (ℝ × ℝ) where
  φ := G.phi vp.s vp.lam
  η := vp.η
  lam := vp.lam
  L := G.boundL vp.s vp.lam
  U := G.U
  D := G.D
  active := fun v => G.phi vp.s vp.lam v = G.valA vp.s v
  dec := fun v => (v 1 / ((vp.s : ℝ) * w v), v 2 / ((vp.s : ℝ) * w v))
  enc := fun a => ![1 + (vp.s : ℝ) * (a.1 + a.2), (vp.s : ℝ) * a.1, (vp.s : ℝ) * a.2]
  hη_pos := by exact_mod_cast vp.hη_pos
  hη_lt := by
    have : ((vp.η : ℚ) : ℝ) < ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast vp.hη_lt
    simpa using this
  hlam_pos := by exact_mod_cast vp.hlam_pos
  h6lam_lt := by have := vp.h6lam_lt; exact_mod_cast this
  hL_ge := by exact_mod_cast G.boundL_ge_one vp.s vp.lam
  hcont := maxRow_continuous _ _
  hhom := fun _ ht v => maxRow_smul _ _ ht v
  hbound := fun v => G.step_phi_norm_le vp.s vp.lam v
  hlower := fun v => G.lam_le_phi vp.s vp.lam v
  hpeak := by
    intro v hv hphi
    have hη_pos : (0 : ℝ) < vp.η := by exact_mod_cast vp.hη_pos
    have hη_lt : (vp.η : ℝ) < 1 / 4 := by
      have : ((vp.η : ℚ) : ℝ) < ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast vp.hη_lt
      simpa using this
    have hlam_pos : (0 : ℝ) < vp.lam := by exact_mod_cast vp.hlam_pos
    have h6lam : 6 * (vp.lam : ℝ) < (vp.η : ℝ) := by
      have : ((6 * vp.lam : ℚ) : ℝ) < (vp.η : ℝ) := by exact_mod_cast vp.h6lam_lt
      simpa using this
    have hlamL₀ : 3 * (vp.lam : ℝ) * (vp.L₀ : ℝ) < (vp.η : ℝ) ^ 2 / 4 := by
      have : ((3 * vp.lam * vp.L₀ : ℚ) : ℝ) < ((vp.η ^ 2 / 4 : ℚ) : ℝ) := by exact_mod_cast vp.hlamL₀
      simpa using this
    have hv_norm : ‖v‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hv i).1], (hv i).2⟩
    -- First show B, C, and -λ are all strictly < 1 - 2η on Q
    have hB_lt : ∀ r ∈ G.rowsB vp.s, dotRow r v < 1 - 2 * (vp.η : ℝ) := by
      intro r hr
      simp only [rowsB, List.mem_flatMap, List.mem_map] at hr
      obtain ⟨j, hj, h, hh, rfl⟩ := hr
      have hr0_mem : rowB 0 j h ∈ G.rowsB 0 := by
        simp only [rowsB, List.mem_flatMap, List.mem_map]; exact ⟨j, hj, h, hh, rfl⟩
      have hpos : max 0 (rowB 0 j h 0 : ℝ) + max 0 (rowB 0 j h 1 : ℝ) ≤ 1 - 4 * (vp.η : ℝ) := by
        have : ((max 0 (rowB 0 j h 0) + max 0 (rowB 0 j h 1) : ℚ) : ℝ) ≤ ((1 - 4 * vp.η : ℚ) : ℝ) := by
          exact_mod_cast vp.hB0_pos _ hr0_mem
        simpa using this
      have hL1 : (rowL1 (rowB 0 j h) : ℝ) ≤ (vp.L₀ : ℝ) := by
        exact_mod_cast vp.hB0_L1 _ hr0_mem
      have hdev : (rowL1 (rowB vp.s j h - rowB 0 j h) : ℝ) < (vp.η : ℝ) ^ 2 / 4 := by
        have : ((rowL1 (rowB vp.s j h - rowB 0 j h) : ℚ) : ℝ) < ((vp.η ^ 2 / 4 : ℚ) : ℝ) := by
          exact_mod_cast vp.hB_dev j hj h hh
        simpa using this
      have h0val : dotRow (rowB 0 j h) v ≤ 1 - 4 * (vp.η : ℝ) + 3 * (vp.lam : ℝ) * (vp.L₀ : ℝ) := by
        have hz : rowB 0 j h 2 = 0 := by simp [rowB]
        have hsum : |(rowB 0 j h 0 : ℝ)| + |(rowB 0 j h 1 : ℝ)| = (rowL1 (rowB 0 j h) : ℝ) := by
          simp [rowL1, hz]
        have m0 := mul_le_pos_add_abs (rowB 0 j h 0 : ℝ) (v 0) vp.lam hlam_pos (hv 0).1 (hv 0).2
        have m1 := mul_le_pos_add_abs (rowB 0 j h 1 : ℝ) (v 1) vp.lam hlam_pos (hv 1).1 (hv 1).2
        unfold dotRow; simp only [hz, Rat.cast_zero, zero_mul, add_zero]
        nlinarith
      have hdval : dotRow (rowB vp.s j h) v - dotRow (rowB 0 j h) v < (vp.η : ℝ) ^ 2 / 4 := by
        rw [dotRow_sub]
        have h1 := (abs_le.1 (abs_dotRow_le_rowL1_mul_norm (rowB vp.s j h - rowB 0 j h) v)).2
        have h2 : (0 : ℝ) ≤ (rowL1 (rowB vp.s j h - rowB 0 j h) : ℝ) := by
          exact_mod_cast rowL1_nonneg (rowB vp.s j h - rowB 0 j h)
        nlinarith
      nlinarith
    have hC_lt : ∀ r ∈ G.rowsC vp.s, dotRow r v < 1 - 2 * (vp.η : ℝ) := by
      intro r hr
      obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hr
      have hr0_mem : rowC 0 h ∈ G.rowsC 0 := List.mem_map.2 ⟨h, hh, rfl⟩
      have hpos : max 0 (rowC 0 h 0 : ℝ) + max 0 (rowC 0 h 2 : ℝ) ≤ 1 - 4 * (vp.η : ℝ) := by
        have : ((max 0 (rowC 0 h 0) + max 0 (rowC 0 h 2) : ℚ) : ℝ) ≤ ((1 - 4 * vp.η : ℚ) : ℝ) := by
          exact_mod_cast vp.hC0_pos _ hr0_mem
        simpa using this
      have hL1 : (rowL1 (rowC 0 h) : ℝ) ≤ (vp.L₀ : ℝ) := by
        exact_mod_cast vp.hC0_L1 _ hr0_mem
      have hdev : (rowL1 (rowC vp.s h - rowC 0 h) : ℝ) < (vp.η : ℝ) ^ 2 / 4 := by
        have : ((rowL1 (rowC vp.s h - rowC 0 h) : ℚ) : ℝ) < ((vp.η ^ 2 / 4 : ℚ) : ℝ) := by
          exact_mod_cast vp.hC_dev h hh
        simpa using this
      have h0val : dotRow (rowC 0 h) v ≤ 1 - 4 * (vp.η : ℝ) + 3 * (vp.lam : ℝ) * (vp.L₀ : ℝ) := by
        have hz : rowC 0 h 1 = 0 := by simp [rowC]
        have hsum : |(rowC 0 h 0 : ℝ)| + |(rowC 0 h 2 : ℝ)| = (rowL1 (rowC 0 h) : ℝ) := by
          simp [rowL1, hz]
        have m0 := mul_le_pos_add_abs (rowC 0 h 0 : ℝ) (v 0) vp.lam hlam_pos (hv 0).1 (hv 0).2
        have m2 := mul_le_pos_add_abs (rowC 0 h 2 : ℝ) (v 2) vp.lam hlam_pos (hv 2).1 (hv 2).2
        unfold dotRow; simp only [hz, Rat.cast_zero, zero_mul, add_zero]
        nlinarith
      have hdval : dotRow (rowC vp.s h) v - dotRow (rowC 0 h) v < (vp.η : ℝ) ^ 2 / 4 := by
        rw [dotRow_sub]
        have h1 := (abs_le.1 (abs_dotRow_le_rowL1_mul_norm (rowC vp.s h - rowC 0 h) v)).2
        have h2 : (0 : ℝ) ≤ (rowL1 (rowC vp.s h - rowC 0 h) : ℝ) := by
          exact_mod_cast rowL1_nonneg (rowC vp.s h - rowC 0 h)
        nlinarith
      nlinarith
    have hlam_lt : dotRow (rowLam vp.lam) v < 1 - 2 * (vp.η : ℝ) := by
      simp only [dotRow, rowLam, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have c0 := (hv 0).1; have c1 := (hv 1).1; have c2 := (hv 2).1
      push_cast; nlinarith
    -- Therefore the maximizing row attaining ≥ 1 must come from A
    obtain ⟨r, hr, hreq⟩ := exists_eq_listMax (fun r => dotRow r v) (G.allRows_ne vp.s vp.lam)
    have hr_ge : 1 ≤ dotRow r v := by unfold phi maxRow at hphi; linarith
    simp only [allRows, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | (hrA | hrB) | hrC
    · linarith
    · simp only [rowsA, List.mem_flatMap, List.mem_map] at hrA
      obtain ⟨f, hf, h, hh, rfl⟩ := hrA
      have hr0_mem : rowA 0 f h ∈ G.rowsA 0 := by
        simp only [rowsA, List.mem_flatMap, List.mem_map]; exact ⟨f, hf, h, hh, rfl⟩
      obtain ⟨hb1, hb2⟩ := vp.hA0_trail _ hr0_mem
      have hb1' : (rowA 0 f h 1 : ℝ) ≤ -(vp.η : ℝ) := by exact_mod_cast hb1
      have hb2' : (rowA 0 f h 2 : ℝ) ≤ -(vp.η : ℝ) := by exact_mod_cast hb2
      have hL1 : (rowL1 (rowA 0 f h) : ℝ) ≤ (vp.L₀ : ℝ) := by
        exact_mod_cast vp.hA0_L1 _ hr0_mem
      have hdev : (rowL1 (rowA vp.s f h - rowA 0 f h) : ℝ) < (vp.η : ℝ) ^ 2 / 4 := by
        have : ((rowL1 (rowA vp.s f h - rowA 0 f h) : ℚ) : ℝ) < ((vp.η ^ 2 / 4 : ℚ) : ℝ) := by
          exact_mod_cast vp.hA_dev f hf h hh
        simpa using this
      have h0eq : (rowA 0 f h 0 : ℝ) = 1 := by simp [rowA]
      have hsum_le : |(rowA 0 f h 1 : ℝ)| + |(rowA 0 f h 2 : ℝ)| ≤ (vp.L₀ : ℝ) := by
        have hfull : (rowL1 (rowA 0 f h) : ℝ) =
            |(rowA 0 f h 0 : ℝ)| + |(rowA 0 f h 1 : ℝ)| + |(rowA 0 f h 2 : ℝ)| := by simp [rowL1]
        linarith [abs_nonneg (rowA 0 f h 0 : ℝ)]
      have m1 := mul_le_neg_eta_posPart (rowA 0 f h 1 : ℝ) (v 1) vp.η vp.lam hη_pos hlam_pos hb1' (hv 1).1
      have m2 := mul_le_neg_eta_posPart (rowA 0 f h 2 : ℝ) (v 2) vp.η vp.lam hη_pos hlam_pos hb2' (hv 2).1
      have hdval : dotRow (rowA vp.s f h) v - dotRow (rowA 0 f h) v < (vp.η : ℝ) ^ 2 / 4 := by
        rw [dotRow_sub]
        have h1 := (abs_le.1 (abs_dotRow_le_rowL1_mul_norm (rowA vp.s f h - rowA 0 f h) v)).2
        have h2 : (0 : ℝ) ≤ (rowL1 (rowA vp.s f h - rowA 0 f h) : ℝ) := by
          exact_mod_cast rowL1_nonneg (rowA vp.s f h - rowA 0 f h)
        nlinarith
      have hA0_ub : dotRow (rowA 0 f h) v ≤
          v 0 - (vp.η : ℝ) * (max 0 (v 1) + max 0 (v 2)) + 3 * (vp.lam : ℝ) * (vp.L₀ : ℝ) := by
        unfold dotRow; rw [h0eq]; nlinarith
      have hcore : 1 - v 0 + (vp.η : ℝ) * (max 0 (v 1) + max 0 (v 2)) ≤ (vp.η : ℝ) ^ 2 / 2 := by
        linarith
      have hv0_le : v 0 ≤ 1 := (hv 0).2
      have hpos1 : 0 ≤ max 0 (v 1) := le_max_left _ _
      have hpos2 : 0 ≤ max 0 (v 2) := le_max_left _ _
      have hsum_pos : max 0 (v 1) + max 0 (v 2) ≤ (vp.η : ℝ) / 2 := by nlinarith
      have h1_le : v 1 ≤ max 0 (v 1) := le_max_right _ _
      have h2_le : v 2 ≤ max 0 (v 2) := le_max_right _ _
      unfold w
      nlinarith
    · linarith [hB_lt r hrB]
    · linarith [hC_lt r hrC]
  hactive := by
    intro v hv hphi
    have hη_pos : (0 : ℝ) < vp.η := by exact_mod_cast vp.hη_pos
    have hη_lt : (vp.η : ℝ) < 1 / 4 := by
      have : ((vp.η : ℚ) : ℝ) < ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast vp.hη_lt
      simpa using this
    have hlam_pos : (0 : ℝ) < vp.lam := by exact_mod_cast vp.hlam_pos
    have h6lam : 6 * (vp.lam : ℝ) < (vp.η : ℝ) := by
      have : ((6 * vp.lam : ℚ) : ℝ) < (vp.η : ℝ) := by exact_mod_cast vp.h6lam_lt
      simpa using this
    have hlamL₀ : 3 * (vp.lam : ℝ) * (vp.L₀ : ℝ) < (vp.η : ℝ) ^ 2 / 4 := by
      have : ((3 * vp.lam * vp.L₀ : ℚ) : ℝ) < ((vp.η ^ 2 / 4 : ℚ) : ℝ) := by exact_mod_cast vp.hlamL₀
      simpa using this
    have hv_norm : ‖v‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hv i).1], (hv i).2⟩
    have hB_lt : ∀ r ∈ G.rowsB vp.s, dotRow r v < 1 - 2 * (vp.η : ℝ) := by
      intro r hr
      simp only [rowsB, List.mem_flatMap, List.mem_map] at hr
      obtain ⟨j, hj, h, hh, rfl⟩ := hr
      have hr0_mem : rowB 0 j h ∈ G.rowsB 0 := by
        simp only [rowsB, List.mem_flatMap, List.mem_map]; exact ⟨j, hj, h, hh, rfl⟩
      have hpos : max 0 (rowB 0 j h 0 : ℝ) + max 0 (rowB 0 j h 1 : ℝ) ≤ 1 - 4 * (vp.η : ℝ) := by
        have : ((max 0 (rowB 0 j h 0) + max 0 (rowB 0 j h 1) : ℚ) : ℝ) ≤ ((1 - 4 * vp.η : ℚ) : ℝ) := by
          exact_mod_cast vp.hB0_pos _ hr0_mem
        simpa using this
      have hL1 : (rowL1 (rowB 0 j h) : ℝ) ≤ (vp.L₀ : ℝ) := by
        exact_mod_cast vp.hB0_L1 _ hr0_mem
      have hdev : (rowL1 (rowB vp.s j h - rowB 0 j h) : ℝ) < (vp.η : ℝ) ^ 2 / 4 := by
        have : ((rowL1 (rowB vp.s j h - rowB 0 j h) : ℚ) : ℝ) < ((vp.η ^ 2 / 4 : ℚ) : ℝ) := by
          exact_mod_cast vp.hB_dev j hj h hh
        simpa using this
      have h0val : dotRow (rowB 0 j h) v ≤ 1 - 4 * (vp.η : ℝ) + 3 * (vp.lam : ℝ) * (vp.L₀ : ℝ) := by
        have hz : rowB 0 j h 2 = 0 := by simp [rowB]
        have hsum : |(rowB 0 j h 0 : ℝ)| + |(rowB 0 j h 1 : ℝ)| = (rowL1 (rowB 0 j h) : ℝ) := by
          simp [rowL1, hz]
        have m0 := mul_le_pos_add_abs (rowB 0 j h 0 : ℝ) (v 0) vp.lam hlam_pos (hv 0).1 (hv 0).2
        have m1 := mul_le_pos_add_abs (rowB 0 j h 1 : ℝ) (v 1) vp.lam hlam_pos (hv 1).1 (hv 1).2
        unfold dotRow; simp only [hz, Rat.cast_zero, zero_mul, add_zero]
        nlinarith
      have hdval : dotRow (rowB vp.s j h) v - dotRow (rowB 0 j h) v < (vp.η : ℝ) ^ 2 / 4 := by
        rw [dotRow_sub]
        have h1 := (abs_le.1 (abs_dotRow_le_rowL1_mul_norm (rowB vp.s j h - rowB 0 j h) v)).2
        have h2 : (0 : ℝ) ≤ (rowL1 (rowB vp.s j h - rowB 0 j h) : ℝ) := by
          exact_mod_cast rowL1_nonneg (rowB vp.s j h - rowB 0 j h)
        nlinarith
      nlinarith
    have hC_lt : ∀ r ∈ G.rowsC vp.s, dotRow r v < 1 - 2 * (vp.η : ℝ) := by
      intro r hr
      obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hr
      have hr0_mem : rowC 0 h ∈ G.rowsC 0 := List.mem_map.2 ⟨h, hh, rfl⟩
      have hpos : max 0 (rowC 0 h 0 : ℝ) + max 0 (rowC 0 h 2 : ℝ) ≤ 1 - 4 * (vp.η : ℝ) := by
        have : ((max 0 (rowC 0 h 0) + max 0 (rowC 0 h 2) : ℚ) : ℝ) ≤ ((1 - 4 * vp.η : ℚ) : ℝ) := by
          exact_mod_cast vp.hC0_pos _ hr0_mem
        simpa using this
      have hL1 : (rowL1 (rowC 0 h) : ℝ) ≤ (vp.L₀ : ℝ) := by
        exact_mod_cast vp.hC0_L1 _ hr0_mem
      have hdev : (rowL1 (rowC vp.s h - rowC 0 h) : ℝ) < (vp.η : ℝ) ^ 2 / 4 := by
        have : ((rowL1 (rowC vp.s h - rowC 0 h) : ℚ) : ℝ) < ((vp.η ^ 2 / 4 : ℚ) : ℝ) := by
          exact_mod_cast vp.hC_dev h hh
        simpa using this
      have h0val : dotRow (rowC 0 h) v ≤ 1 - 4 * (vp.η : ℝ) + 3 * (vp.lam : ℝ) * (vp.L₀ : ℝ) := by
        have hz : rowC 0 h 1 = 0 := by simp [rowC]
        have hsum : |(rowC 0 h 0 : ℝ)| + |(rowC 0 h 2 : ℝ)| = (rowL1 (rowC 0 h) : ℝ) := by
          simp [rowL1, hz]
        have m0 := mul_le_pos_add_abs (rowC 0 h 0 : ℝ) (v 0) vp.lam hlam_pos (hv 0).1 (hv 0).2
        have m2 := mul_le_pos_add_abs (rowC 0 h 2 : ℝ) (v 2) vp.lam hlam_pos (hv 2).1 (hv 2).2
        unfold dotRow; simp only [hz, Rat.cast_zero, zero_mul, add_zero]
        nlinarith
      have hdval : dotRow (rowC vp.s h) v - dotRow (rowC 0 h) v < (vp.η : ℝ) ^ 2 / 4 := by
        rw [dotRow_sub]
        have h1 := (abs_le.1 (abs_dotRow_le_rowL1_mul_norm (rowC vp.s h - rowC 0 h) v)).2
        have h2 : (0 : ℝ) ≤ (rowL1 (rowC vp.s h - rowC 0 h) : ℝ) := by
          exact_mod_cast rowL1_nonneg (rowC vp.s h - rowC 0 h)
        nlinarith
      nlinarith
    have hlam_lt : dotRow (rowLam vp.lam) v < 1 - 2 * (vp.η : ℝ) := by
      simp only [dotRow, rowLam, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have c0 := (hv 0).1; have c1 := (hv 1).1; have c2 := (hv 2).1
      push_cast; nlinarith
    apply le_antisymm _ (G.valA_le_phi vp.s vp.lam v)
    obtain ⟨r, hr, hreq⟩ := exists_eq_listMax (fun r => dotRow r v) (G.allRows_ne vp.s vp.lam)
    have hr_ge : 1 - 2 * (vp.η : ℝ) ≤ dotRow r v := by unfold phi maxRow at hphi; linarith
    simp only [allRows, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | (hrA | hrB) | hrC
    · linarith
    · change G.phi vp.s vp.lam v ≤ G.valA vp.s v
      unfold phi maxRow valA
      rw [← hreq]
      exact le_listMax _ (G.rowsA_ne vp.s) hrA
    · linarith [hB_lt r hrB]
    · linarith [hC_lt r hrC]
  hmono := fun v hact => (G.three_step_mono_and_eq hneg vp.hden v hact).1
  heq := by
    intro v hact hweq hwpos
    have hs_pos : 0 < vp.s := vp.hden.1
    have hsw_pos : 0 < (vp.s : ℝ) * w v := by positivity
    obtain ⟨ht, hJ, hZ⟩ := (G.three_step_mono_and_eq hneg vp.hden v hact).2 hweq
    have hFmul := G.evalFLift_eq_mul hs_pos (u := v 1) (v := v 2) hwpos
    have hJmul := G.evalJLift_eq_mul hs_pos (u := v 1) (v := v 2) hwpos
    have hHmul := G.evalHLift_eq_mul hs_pos (u := v 2) (v := G.evalFLift vp.s (v 1) (v 2) (w v)) hwpos
    constructor
    · -- D (dec v)
      unfold D
      have : (vp.s : ℝ) * w v * G.evalJ (v 1 / ((vp.s : ℝ) * w v), v 2 / ((vp.s : ℝ) * w v)) =
             (vp.s : ℝ) * w v * G.evalF (v 1 / ((vp.s : ℝ) * w v), v 2 / ((vp.s : ℝ) * w v)) := by
        linarith
      exact mul_left_cancel₀ hsw_pos.ne' this
    · -- dec (R v) = U (dec v)
      let X := G.phi vp.s vp.lam v
      let t := G.phi vp.s vp.lam ![v 1, v 2, X]
      let Z := G.phi vp.s vp.lam ![v 2, X, t]
      have hRv : R (G.phi vp.s vp.lam) v = ![X, t, Z] := by
        simp [R, step, X, t, Z, Function.iterate_succ_apply']
      have hw_eq : w (R (G.phi vp.s vp.lam) v) = w v := hweq
      simp only [hRv, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [show w ![X, t, Z] = w v by rwa [← hRv]]
      have ht_div : t / ((vp.s : ℝ) * w v) = G.evalF (v 1 / ((vp.s : ℝ) * w v), v 2 / ((vp.s : ℝ) * w v)) := by
        rw [show t = G.evalFLift vp.s (v 1) (v 2) (w v) from ht, hFmul]
        field_simp
      have hZ_div : Z / ((vp.s : ℝ) * w v) =
          G.evalH (v 2 / ((vp.s : ℝ) * w v), G.evalF (v 1 / ((vp.s : ℝ) * w v), v 2 / ((vp.s : ℝ) * w v))) := by
        rw [show Z = G.evalHLift vp.s (v 2) (G.evalFLift vp.s (v 1) (v 2) (w v)) (w v) from hZ,
            hHmul, hFmul]
        have harg : (vp.s : ℝ) * w v * G.evalF (v 1 / ((vp.s : ℝ) * w v), v 2 / ((vp.s : ℝ) * w v)) /
            ((vp.s : ℝ) * w v) = G.evalF (v 1 / ((vp.s : ℝ) * w v), v 2 / ((vp.s : ℝ) * w v)) := by
          field_simp
        rw [harg]
        field_simp
      exact Prod.ext ht_div hZ_div
  hfwd := by
    intro a hD
    obtain ⟨ha1, ha2, hp1, hp2⟩ := G.U_abs_le_boundP' hD
    let p := (G.U a).1
    let q := (G.U a).2
    let s : ℝ := vp.s
    have hs_pos : 0 < s := by change (0 : ℝ) < (vp.s : ℝ); exact_mod_cast vp.hden.1
    have hP'_pos : (0 : ℝ) < G.boundP' := by
      have : (1 : ℝ) ≤ G.P := by exact_mod_cast G.hP_ge
      have : (G.P : ℝ) ≤ G.boundP' := by exact_mod_cast G.boundP'_ge_P
      linarith
    have hmargin_cast : ∀ {g l : Row3} {idx : Fin 3},
        2 * vp.s * G.boundP' * rowL1 (g - l) < (g - l) idx →
        2 * s * (G.boundP' : ℝ) * (rowL1 (g - l) : ℝ) < ((g - l) idx : ℝ) := by
      intro g l idx h
      have : ((2 * vp.s * G.boundP' * rowL1 (g - l) : ℚ) : ℝ) < ((g - l) idx : ℝ) := by
        exact_mod_cast h
      simpa [s] using this
    let v₀ : Vec3 := ![1 + s * (a.1 + a.2), s * a.1, s * a.2]
    let v₁ : Vec3 := ![s * a.1, s * a.2, 1 + s * (p + q)]
    let v₂ : Vec3 := ![s * a.2, 1 + s * (p + q), s * p]
    have hbd_mul : ∀ {x : ℝ}, |x| ≤ (G.boundP' : ℝ) → s * |x| ≤ 2 * s * (G.boundP' : ℝ) := by
      intro x hx
      calc s * |x| ≤ s * (G.boundP' : ℝ) := mul_le_mul_of_nonneg_left hx hs_pos.le
        _ ≤ 2 * s * (G.boundP' : ℝ) := by
            have := mul_nonneg hs_pos.le hP'_pos.le; linarith
    have hbd_add : ∀ {x y : ℝ}, |x| ≤ (G.boundP' : ℝ) → |y| ≤ (G.boundP' : ℝ) →
        s * |x + y| ≤ 2 * s * (G.boundP' : ℝ) := by
      intro x y hx hy
      have hxy : |x + y| ≤ 2 * (G.boundP' : ℝ) := by linarith [abs_add_le x y]
      calc s * |x + y| ≤ s * (2 * (G.boundP' : ℝ)) := mul_le_mul_of_nonneg_left hxy hs_pos.le
        _ = 2 * s * (G.boundP' : ℝ) := by ring
    have hw0 : w v₀ = 1 := by simp [v₀, w]; ring
    -- Step 1: at v₀, A wins and outputs 1 + s*(p+q)
    have hF1 : G.evalFLift vp.s (s * a.1) (s * a.2) 1 = s * p := by
      have h1 := G.evalFLift_eq_mul vp.hden.1 (u := s * a.1) (v := s * a.2) (w := 1) (by norm_num)
      simp only [mul_one] at h1
      rw [h1]
      have harg : (s * a.1 / s, s * a.2 / s) = a :=
        Prod.ext (by field_simp [hs_pos.ne']) (by field_simp [hs_pos.ne'])
      change s * G.evalF (s * a.1 / s, s * a.2 / s) = s * p
      rw [harg]; rfl
    have hH1 : G.evalHLift vp.s (s * a.2) (s * p) 1 = s * q := by
      have h1 := G.evalHLift_eq_mul vp.hden.1 (u := s * a.2) (v := s * p) (w := 1) (by norm_num)
      simp only [mul_one] at h1
      rw [h1]
      have harg : (s * a.2 / s, s * p / s) = (a.2, p) :=
        Prod.ext (by field_simp [hs_pos.ne']) (by field_simp [hs_pos.ne'])
      change s * G.evalH (s * a.2 / s, s * p / s) = s * q
      rw [harg]; rfl
    have hA_v₀ : G.valA vp.s v₀ = 1 + s * (p + q) := by
      rw [G.valA_eq vp.s v₀, hw0]
      change 1 + G.evalFLift vp.s (s * a.1) (s * a.2) 1 +
          G.evalHLift vp.s (s * a.2) (G.evalFLift vp.s (s * a.1) (s * a.2) 1) 1 = 1 + s * (p + q)
      rw [hF1, hH1]; ring
    have hd0 : ∀ i : Fin 3, |v₀ i - (if i = 0 then (1 : ℝ) else 0)| ≤ 2 * s * (G.boundP' : ℝ) := by
      intro i
      fin_cases i
      · change |(1 + s * (a.1 + a.2)) - 1| ≤ _; rw [add_sub_cancel_left, abs_mul, abs_of_pos hs_pos]; exact hbd_add ha1 ha2
      · change |s * a.1 - 0| ≤ _; rw [sub_zero, abs_mul, abs_of_pos hs_pos]; exact hbd_mul ha1
      · change |s * a.2 - 0| ≤ _; rw [sub_zero, abs_mul, abs_of_pos hs_pos]; exact hbd_mul ha2
    have hphi0 : G.phi vp.s vp.lam v₀ = 1 + s * (p + q) := by
      rw [← hA_v₀]
      apply le_antisymm _ (G.valA_le_phi vp.s vp.lam v₀)
      obtain ⟨f, hf, _⟩ := exists_eq_listMax (fun r => dotRow r v₀) (G.rowsA_ne vp.s)
      simp only [rowsA, List.mem_flatMap, List.mem_map] at hf
      obtain ⟨fr, hfr, hr, hhr, rfl⟩ := hf
      have hfmem : rowA vp.s fr hr ∈ G.rowsA vp.s := by
        simp only [rowsA, List.mem_flatMap, List.mem_map]; exact ⟨fr, hfr, hr, hhr, rfl⟩
      apply (listMax_le_iff _ _).2
      intro l hl
      simp only [allRows, List.mem_cons, List.mem_append] at hl
      rcases hl with rfl | (hlA | hlB) | hlC
      · exact (dotRow_strict_of_margin hd0 (hmargin_cast (vp.hfwd_e1 _ (by simp) fr hfr hr hhr))).le.trans
          (le_listMax _ (G.rowsA_ne vp.s) hfmem)
      · exact le_listMax _ (G.rowsA_ne vp.s) hlA
      · exact (dotRow_strict_of_margin hd0 (hmargin_cast (vp.hfwd_e1 _ (by simp [hlB]) fr hfr hr hhr))).le.trans
          (le_listMax _ (G.rowsA_ne vp.s) hfmem)
      · exact (dotRow_strict_of_margin hd0 (hmargin_cast (vp.hfwd_e1 _ (by simp [hlC]) fr hfr hr hhr))).le.trans
          (le_listMax _ (G.rowsA_ne vp.s) hfmem)
    -- Step 2: at v₁, B wins and outputs s*p
    have hW_sp : G.Wfun vp.s (s * a.2) (1 + s * (p + q)) (s * p) = 1 := by
      apply (G.Wfun_eq_iff vp.hden _ _ _ _).2
      rw [hH1]; ring
    have hB_v₁ : G.valB vp.s v₁ = s * p := by
      apply (G.valB_eq_iff hneg vp.hden (s * a.1) (s * a.2) (1 + s * (p + q)) (s * p)).2
      rw [hW_sp]
      have hJ1 : G.evalJLift vp.s (s * a.1) (s * a.2) 1 = s * G.evalJ a := by
        have h1 := G.evalJLift_eq_mul vp.hden.1 (u := s * a.1) (v := s * a.2) (w := 1) (by norm_num)
        simp only [mul_one] at h1
        rw [h1]
        have harg : (s * a.1 / s, s * a.2 / s) = a :=
          Prod.ext (by field_simp [hs_pos.ne']) (by field_simp [hs_pos.ne'])
        change s * G.evalJ (s * a.1 / s, s * a.2 / s) = s * G.evalJ a
        rw [harg]
      rw [hJ1, hD]; rfl
    have hd1 : ∀ i : Fin 3, |v₁ i - (if i = 2 then (1 : ℝ) else 0)| ≤ 2 * s * (G.boundP' : ℝ) := by
      intro i
      fin_cases i
      · change |s * a.1 - 0| ≤ _; rw [sub_zero, abs_mul, abs_of_pos hs_pos]; exact hbd_mul ha1
      · change |s * a.2 - 0| ≤ _; rw [sub_zero, abs_mul, abs_of_pos hs_pos]; exact hbd_mul ha2
      · change |(1 + s * (p + q)) - 1| ≤ _; rw [add_sub_cancel_left, abs_mul, abs_of_pos hs_pos]; exact hbd_add hp1 hp2
    have hphi1 : G.phi vp.s vp.lam v₁ = s * p := by
      rw [← hB_v₁]
      apply le_antisymm _ (G.valB_le_phi vp.s vp.lam v₁)
      obtain ⟨b, hb, _⟩ := exists_eq_listMax (fun r => dotRow r v₁) (G.rowsB_ne vp.s)
      simp only [rowsB, List.mem_flatMap, List.mem_map] at hb
      obtain ⟨jr, hjr, hr, hhr, rfl⟩ := hb
      have hbmem : rowB vp.s jr hr ∈ G.rowsB vp.s := by
        simp only [rowsB, List.mem_flatMap, List.mem_map]; exact ⟨jr, hjr, hr, hhr, rfl⟩
      apply (listMax_le_iff _ _).2
      intro l hl
      simp only [allRows, List.mem_cons, List.mem_append] at hl
      rcases hl with rfl | (hlA | hlB) | hlC
      · exact (dotRow_strict_of_margin hd1 (hmargin_cast (vp.hfwd_e3 _ (by simp) jr hjr hr hhr))).le.trans
          (le_listMax _ (G.rowsB_ne vp.s) hbmem)
      · exact (dotRow_strict_of_margin hd1 (hmargin_cast (vp.hfwd_e3 _ (by simp [hlA]) jr hjr hr hhr))).le.trans
          (le_listMax _ (G.rowsB_ne vp.s) hbmem)
      · exact le_listMax _ (G.rowsB_ne vp.s) hlB
      · exact (dotRow_strict_of_margin hd1 (hmargin_cast (vp.hfwd_e3 _ (by simp [hlC]) jr hjr hr hhr))).le.trans
          (le_listMax _ (G.rowsB_ne vp.s) hbmem)
    -- Step 3: at v₂, C wins and outputs s*q
    have hC_v₂ : G.valC vp.s v₂ = s * q := by
      change G.valC vp.s ![s * a.2, 1 + s * (p + q), s * p] = s * q
      rw [G.valC_eq vp.hden, hW_sp]; ring
    have hd2 : ∀ i : Fin 3, |v₂ i - (if i = 1 then (1 : ℝ) else 0)| ≤ 2 * s * (G.boundP' : ℝ) := by
      intro i
      fin_cases i
      · change |s * a.2 - 0| ≤ _; rw [sub_zero, abs_mul, abs_of_pos hs_pos]; exact hbd_mul ha2
      · change |(1 + s * (p + q)) - 1| ≤ _; rw [add_sub_cancel_left, abs_mul, abs_of_pos hs_pos]; exact hbd_add hp1 hp2
      · change |s * p - 0| ≤ _; rw [sub_zero, abs_mul, abs_of_pos hs_pos]; exact hbd_mul hp1
    have hphi2 : G.phi vp.s vp.lam v₂ = s * q := by
      rw [← hC_v₂]
      apply le_antisymm _ (G.valC_le_phi vp.s vp.lam v₂)
      obtain ⟨c, hc, _⟩ := exists_eq_listMax (fun r => dotRow r v₂) (G.rowsC_ne vp.s)
      obtain ⟨hr, hhr, rfl⟩ := List.mem_map.1 hc
      have hcmem : rowC vp.s hr ∈ G.rowsC vp.s := List.mem_map.2 ⟨hr, hhr, rfl⟩
      apply (listMax_le_iff _ _).2
      intro l hl
      simp only [allRows, List.mem_cons, List.mem_append] at hl
      rcases hl with rfl | (hlA | hlB) | hlC
      · exact (dotRow_strict_of_margin hd2 (hmargin_cast (vp.hfwd_e2 _ (by simp) hr hhr))).le.trans
          (le_listMax _ (G.rowsC_ne vp.s) hcmem)
      · exact (dotRow_strict_of_margin hd2 (hmargin_cast (vp.hfwd_e2 _ (by simp [hlA]) hr hhr))).le.trans
          (le_listMax _ (G.rowsC_ne vp.s) hcmem)
      · exact (dotRow_strict_of_margin hd2 (hmargin_cast (vp.hfwd_e2 _ (by simp [hlB]) hr hhr))).le.trans
          (le_listMax _ (G.rowsC_ne vp.s) hcmem)
      · exact le_listMax _ (G.rowsC_ne vp.s) hlC
    refine ⟨hw0, ?_⟩
    simp only [R, step, Function.iterate_succ_apply', Function.iterate_zero_apply]
    change ![G.phi vp.s vp.lam v₀, G.phi vp.s vp.lam ![v₀ 1, v₀ 2, G.phi vp.s vp.lam v₀],
             G.phi vp.s vp.lam ![v₀ 2, G.phi vp.s vp.lam v₀,
               G.phi vp.s vp.lam ![v₀ 1, v₀ 2, G.phi vp.s vp.lam v₀]]] =
           ![1 + s * (p + q), s * p, s * q]
    rw [hphi0]
    have hv1_eq : ![v₀ 1, v₀ 2, 1 + s * (p + q)] = v₁ := by
      ext i; fin_cases i <;> rfl
    rw [hv1_eq, hphi1]
    have hv2_eq : ![v₀ 2, 1 + s * (p + q), s * p] = v₂ := by
      ext i; fin_cases i <;> rfl
    rw [hv2_eq, hphi2]

/-- Main equivalence for any `GuardedSystem` with negative intercepts and `ValidParams`. -/
theorem isGAS_iff_no_survivor (hneg : G.NegIntercepts) (vp : G.ValidParams) :
    IsGAS (step (G.phi vp.s vp.lam)) ↔ ¬ ∃ a : ℝ × ℝ, ∀ n : ℕ, G.D (G.U^[n] a) :=
  (G.toCoreSystem hneg vp).isGAS_iff_no_survivor

/-! ### Existence of rational `ValidParams` (and effective search `s = 1 / (N + 1)`) -/

private lemma exists_pos_rat_lt_all (L : List ℚ) (hL : ∀ x ∈ L, 0 < x) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ x ∈ L, ε ≤ x := by
  induction L with
  | nil => exact ⟨1, by norm_num, fun _ hx => nomatch hx⟩
  | cons a rest ih =>
    obtain ⟨ε, hε, hrest⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
    refine ⟨min a ε, lt_min (hL a (by simp)) hε, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hrest x hx')

private lemma exists_max_rat_all (L : List ℚ) :
    ∃ M : ℚ, 1 ≤ M ∧ ∀ x ∈ L, x ≤ M := by
  induction L with
  | nil => exact ⟨1, le_rfl, fun _ hx => nomatch hx⟩
  | cons a rest ih =>
    obtain ⟨M, hM, hrest⟩ := ih
    refine ⟨max a M, hM.trans (le_max_right _ _), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact le_max_left _ _
    · exact (hrest x hx').trans (le_max_right _ _)

/-- Continuity of `rowA`, `rowB`, `rowC` at `s = 0` in ℓ¹ norm. -/
private lemma rowA_diff_le (s : ℚ) (hs : 0 ≤ s) (f h : Aff2) :
    rowL1 (rowA s f h - rowA 0 f h) ≤
    3 * s * (|h.c| + (1 + |h.b|) * |f.c|) := by
  have hdiff : rowA s f h 0 - rowA 0 f h 0 = s * (h.c + (1 + h.b) * f.c) := by
    simp [rowA]; ring
  have hdiff1 : rowA s f h 1 - rowA 0 f h 1 = -(s * (h.c + (1 + h.b) * f.c)) := by
    simp [rowA]; ring
  have hdiff2 : rowA s f h 2 - rowA 0 f h 2 = -(s * (h.c + (1 + h.b) * f.c)) := by
    simp [rowA]; ring
  have hb : |h.c + (1 + h.b) * f.c| ≤ |h.c| + (1 + |h.b|) * |f.c| := by
    calc |h.c + (1 + h.b) * f.c|
        ≤ |h.c| + |(1 + h.b) * f.c| := abs_add_le _ _
      _ = |h.c| + |1 + h.b| * |f.c| := by rw [abs_mul]
      _ ≤ |h.c| + (1 + |h.b|) * |f.c| := by
          have : |1 + h.b| ≤ 1 + |h.b| := by simpa using abs_add_le (1 : ℚ) h.b
          nlinarith [abs_nonneg f.c]
  simp only [rowL1, Pi.sub_apply, hdiff, hdiff1, hdiff2, abs_neg, abs_mul, abs_of_nonneg hs]
  nlinarith

private lemma rat_exists_small_pos (c : ℚ) (hc : 0 < c) (K : ℚ) (hK : 0 ≤ K) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ s : ℚ, 0 < s → s ≤ δ → s * K < c := by
  refine ⟨c / (2 * (K + 1)), by positivity, fun s hs hle => ?_⟩
  have hK1 : 0 < K + 1 := by linarith
  have : s * (K + 1) ≤ c / 2 := by
    have := mul_le_mul_of_nonneg_right hle hK1.le
    calc s * (K + 1) ≤ c / (2 * (K + 1)) * (K + 1) := this
      _ = c / 2 := by field_simp
  nlinarith

private lemma hall_ev {α : Type*} (L : List α) (P : α → ℚ → Prop)
    (hP : ∀ x ∈ L, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ → P x s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ → ∀ x ∈ L, P x s := by
  induction L with
  | nil => exact ⟨1, by norm_num, fun _ _ _ _ hx => nomatch hx⟩
  | cons a rest ih =>
    obtain ⟨δ₁, hδ₁, h1⟩ := hP a (by simp)
    obtain ⟨δ₂, hδ₂, h2⟩ := ih (fun x hx => hP x (List.mem_cons_of_mem a hx))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hlt x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact h1 s hs (hlt.trans_le (min_le_left _ _))
    · exact h2 s hs (hlt.trans_le (min_le_right _ _)) x hx'

private lemma hev_pair {P₁ P₂ : ℚ → Prop}
    (h₁ : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ → P₁ s)
    (h₂ : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ → P₂ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ → P₁ s ∧ P₂ s := by
  obtain ⟨δ₁, hδ₁, hh1⟩ := h₁
  obtain ⟨δ₂, hδ₂, hh2⟩ := h₂
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hlt =>
    ⟨hh1 s hs (hlt.trans_le (min_le_left _ _)), hh2 s hs (hlt.trans_le (min_le_right _ _))⟩⟩

/-- For every negatively intercepted `GuardedSystem`, valid rational parameters exist,
    with `s = 1 / (N + 1)` for a natural number `N`. -/
theorem exists_validParams (_hneg : G.NegIntercepts) : ∃ vp : G.ValidParams, ∃ N : ℕ, vp.s = 1 / (N + 1 : ℚ) := by
  -- 1. Choose η ∈ (0, 1/4)
  let ηCands : List ℚ :=
    (1 / 4 : ℚ) ::
    ((G.rowsA 0).flatMap fun r => [-r 1, -r 2]) ++
    ((G.rowsB 0).map fun r => (1 - (max 0 (r 0) + max 0 (r 1))) / 4) ++
    ((G.rowsC 0).map fun r => (1 - (max 0 (r 0) + max 0 (r 2))) / 4)
  have hηCands_pos : ∀ x ∈ ηCands, 0 < x := by
    intro x hx
    simp only [ηCands, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hx
    rcases hx with ((rfl | ⟨r, hr, hrx⟩) | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩
    · norm_num
    · simp only [rowsA, List.mem_flatMap, List.mem_map] at hr
      obtain ⟨f, hf, h, hh, rfl⟩ := hr
      have ⟨hfa, hfb⟩ := G.hF_slopes f hf
      have ⟨hha, hhb1, hhb2⟩ := G.hH_slopes h hh
      simp only [List.not_mem_nil, or_false] at hrx
      rcases hrx with rfl | rfl
      · simp only [rowA, mul_zero, zero_mul, add_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
        have : (1 + h.b) * f.a < 1 := by
          rcases le_or_gt 0 f.a with hpos | hneg'
          · nlinarith
          · nlinarith
        linarith
      · simp only [rowA, mul_zero, zero_mul, add_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        have : (1 + h.b) * f.b < 0 := mul_neg_of_pos_of_neg (by linarith) hfb
        linarith
    · simp only [rowsB, List.mem_flatMap, List.mem_map] at hr
      obtain ⟨j, hj, h, hh, rfl⟩ := hr
      have ⟨hja, hjb⟩ := G.hJ_slopes j hj
      simp only [rowB, zero_mul, add_zero, zero_div, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hdiv1 : j.a / 1 = j.a := div_one _
      have hdiv2 : j.b / 1 = j.b := div_one _
      simp only [div_one, sub_zero, one_mul]
      rw [max_eq_left hjb.le]
      have : max 0 j.a < 1 := max_lt (by norm_num) hja
      linarith
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hr
      have ⟨hha, _, hhb2⟩ := G.hH_slopes h hh
      simp only [rowC, zero_mul, add_zero, div_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, sub_zero]
      rw [max_eq_left hhb2.le]
      have : max 0 h.a < 1 := max_lt (by norm_num) hha
      linarith
  obtain ⟨η₀, hη₀_pos, hη₀_le⟩ := exists_pos_rat_lt_all ηCands hηCands_pos
  let η : ℚ := η₀ / 2
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < 1 / 4 := by
    have := hη₀_le (1 / 4) (by simp [ηCands])
    change η₀ / 2 < 1 / 4
    linarith
  -- 2. Choose L₀ ≥ 1 bounding all zero-scale row ℓ¹ norms
  obtain ⟨L₀, hL₀_ge, hL₀_bound⟩ := exists_max_rat_all
    ((G.rowsA 0 ++ G.rowsB 0 ++ G.rowsC 0).map rowL1)
  -- 3. Choose lam > 0 with 6*lam < η and 3*lam*L₀ < η^2/4
  let lam : ℚ := min (η / 12) (η ^ 2 / (24 * L₀))
  have hlam_pos : 0 < lam := lt_min (by positivity) (div_pos (pow_pos hη_pos 2) (by linarith))
  have h6lam_lt : 6 * lam < η := by
    have := min_le_left (η / 12) (η ^ 2 / (24 * L₀))
    linarith
  have hlamL₀ : 3 * lam * L₀ < η ^ 2 / 4 := by
    have hLpos : 0 < L₀ := by linarith
    have hle : lam ≤ η ^ 2 / (24 * L₀) := min_le_right _ _
    have h1 : 3 * lam * L₀ ≤ 3 * (η ^ 2 / (24 * L₀)) * L₀ := by nlinarith
    have h2 : 3 * (η ^ 2 / (24 * L₀)) * L₀ = η ^ 2 / 8 := by field_simp; ring
    have h3 : 0 < η ^ 2 := by positivity
    linarith
  -- 4. Pick representative rows g1 ∈ A, g2 ∈ C, g3 ∈ B
  obtain ⟨g1, hg1⟩ := List.exists_mem_of_ne_nil (G.rowsA 0) (G.rowsA_ne 0)
  obtain ⟨g2, hg2⟩ := List.exists_mem_of_ne_nil (G.rowsC 0) (G.rowsC_ne 0)
  obtain ⟨g3, hg3⟩ := List.exists_mem_of_ne_nil (G.rowsB 0) (G.rowsB_ne 0)
  -- 5. Use real-variable continuity as s → 0⁺ to find N : ℕ with s = 1/(N+1) passing all finitely many strict rational inequalities!
  -- Helper: from a continuous real function f with f 0 > 0, get δ > 0 so ∀ s ∈ (0, δ), f s > 0
  have hpos_near_zero : ∀ (f : ℝ → ℝ), ContinuousAt f 0 → 0 < f 0 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ → 0 < f (s : ℝ) := by
    intro f hcf hf0
    have hev : ∀ᶠ x in nhds (0 : ℝ), 0 < f x := hcf.eventually (Ioi_mem_nhds hf0)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, h⟩ := hev
    refine ⟨δ, hδ, fun s hs hlt => h ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by exact_mod_cast hs)]
    exact hlt
  let rowAR : ℝ → Aff2 → Aff2 → Fin 3 → ℝ := fun x f h =>
    let q := (1 + x * (h.c : ℝ)) + (1 + (h.b : ℝ)) * x * (f.c : ℝ)
    ![q, -q + (1 + (h.b : ℝ)) * (f.a : ℝ), -q + (1 + (h.b : ℝ)) * (f.b : ℝ) + (h.a : ℝ)]
  let rowBR : ℝ → Aff2 → Aff2 → Fin 3 → ℝ := fun x j h =>
    let r := 1 + x * (h.c : ℝ)
    let D := r + x * (j.c : ℝ) * (1 + (h.b : ℝ))
    ![r * (j.a : ℝ) / D, (r * (j.b : ℝ) - x * (j.c : ℝ) * (h.a : ℝ)) / D, x * (j.c : ℝ) / D]
  let rowCR : ℝ → Aff2 → Fin 3 → ℝ := fun x h =>
    let r := 1 + x * (h.c : ℝ)
    ![(h.a : ℝ) / r, x * (h.c : ℝ) / r, ((h.b : ℝ) - x * (h.c : ℝ)) / r]
  have hcastA : ∀ (s : ℚ) f h i, (rowA s f h i : ℝ) = rowAR s f h i := by
    intro s f h i; fin_cases i <;> simp [rowA, rowAR]
  have hcastB : ∀ (s : ℚ) j h i, (rowB s j h i : ℝ) = rowBR s j h i := by
    intro s j h i; fin_cases i <;> simp [rowB, rowBR]
  have hcastC : ∀ (s : ℚ) h i, (rowC s h i : ℝ) = rowCR s h i := by
    intro s h i; fin_cases i <;> simp [rowC, rowCR]
  have hcontA : ∀ f h i, ContinuousAt (fun x => rowAR x f h i) 0 := by
    intro f h i
    have hq : ContinuousAt (fun x : ℝ => (1 + x * (h.c : ℝ)) + (1 + (h.b : ℝ)) * x * (f.c : ℝ)) 0 :=
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add
        ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)
    fin_cases i
    · exact hq
    · exact hq.neg.add continuousAt_const
    · exact (hq.neg.add continuousAt_const).add continuousAt_const
  have hcontB : ∀ j h i, ContinuousAt (fun x => rowBR x j h i) 0 := by
    intro j h i
    have hr : ContinuousAt (fun x : ℝ => 1 + x * (h.c : ℝ)) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hD : ContinuousAt (fun x : ℝ => (1 + x * (h.c : ℝ)) + x * (j.c : ℝ) * (1 + (h.b : ℝ))) 0 :=
      hr.add ((continuousAt_id.mul continuousAt_const).mul continuousAt_const)
    have hD0 : (1 + (0 : ℝ) * (h.c : ℝ)) + (0 : ℝ) * (j.c : ℝ) * (1 + (h.b : ℝ)) ≠ 0 := by norm_num
    fin_cases i
    · exact (hr.mul continuousAt_const).div hD hD0
    · exact ((hr.mul continuousAt_const).sub ((continuousAt_id.mul continuousAt_const).mul continuousAt_const)).div hD hD0
    · exact (continuousAt_id.mul continuousAt_const).div hD hD0
  have hcontC : ∀ h i, ContinuousAt (fun x => rowCR x h i) 0 := by
    intro h i
    have hr : ContinuousAt (fun x : ℝ => 1 + x * (h.c : ℝ)) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hr0 : (1 + (0 : ℝ) * (h.c : ℝ)) ≠ 0 := by norm_num
    fin_cases i
    · exact continuousAt_const.div hr hr0
    · exact (continuousAt_id.mul continuousAt_const).div hr hr0
    · exact (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div hr hr0
  have hcastL1 : ∀ (r : Row3), (rowL1 r : ℝ) = |(r 0 : ℝ)| + |(r 1 : ℝ)| + |(r 2 : ℝ)| := by
    intro r; simp [rowL1]
  -- (a) Denominators positive
  have hδ_den1 : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ → ∀ h ∈ G.H, 0 < 1 + s * h.c := by
    apply hall_ev
    intro h _
    obtain ⟨δ, hδ, hs⟩ := hpos_near_zero (fun x => 1 + x * (h.c : ℝ))
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by norm_num)
    exact ⟨δ, hδ, fun s hsp hlt => by exact_mod_cast hs s hsp hlt⟩
  have hδ_den2 : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
      ∀ j ∈ G.J, ∀ h ∈ G.H, 0 < 1 + s * h.c + s * j.c * (1 + h.b) := by
    apply hall_ev; intro j _; apply hall_ev; intro h _
    obtain ⟨δ, hδ, hs⟩ := hpos_near_zero (fun x => 1 + x * (h.c : ℝ) + x * (j.c : ℝ) * (1 + (h.b : ℝ)))
      ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add
        ((continuousAt_id.mul continuousAt_const).mul continuousAt_const)) (by norm_num)
    exact ⟨δ, hδ, fun s hsp hlt => by exact_mod_cast hs s hsp hlt⟩
  -- (b) Deviations from s = 0 < η^2 / 4
  have hδ_devA : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
      ∀ f ∈ G.F, ∀ h ∈ G.H, rowL1 (rowA s f h - rowA 0 f h) < η ^ 2 / 4 := by
    apply hall_ev; intro f _; apply hall_ev; intro h _
    let φ : ℝ → ℝ := fun x => ((η ^ 2 / 4 : ℚ) : ℝ) -
      (|rowAR x f h 0 - rowAR 0 f h 0| + |rowAR x f h 1 - rowAR 0 f h 1| + |rowAR x f h 2 - rowAR 0 f h 2|)
    have hcφ : ContinuousAt φ 0 := by
      refine continuousAt_const.sub (((((hcontA f h 0).sub continuousAt_const).abs).add
        (((hcontA f h 1).sub continuousAt_const).abs)).add (((hcontA f h 2).sub continuousAt_const).abs))
    have h0φ : 0 < φ 0 := by
      simp only [φ, sub_self, abs_zero, add_zero, sub_zero]; exact_mod_cast (by positivity : (0 : ℚ) < η ^ 2 / 4)
    obtain ⟨δ, hδ, hs⟩ := hpos_near_zero φ hcφ h0φ
    refine ⟨δ, hδ, fun s hsp hlt => ?_⟩
    have hreal : (rowL1 (rowA s f h - rowA 0 f h) : ℝ) < ((η ^ 2 / 4 : ℚ) : ℝ) := by
      have := hs s hsp hlt
      simp only [φ, sub_pos] at this
      rw [hcastL1]; simpa [Pi.sub_apply, hcastA] using this
    exact_mod_cast hreal
  have hδ_devB : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
      ∀ j ∈ G.J, ∀ h ∈ G.H, rowL1 (rowB s j h - rowB 0 j h) < η ^ 2 / 4 := by
    apply hall_ev; intro j _; apply hall_ev; intro h _
    let φ : ℝ → ℝ := fun x => ((η ^ 2 / 4 : ℚ) : ℝ) -
      (|rowBR x j h 0 - rowBR 0 j h 0| + |rowBR x j h 1 - rowBR 0 j h 1| + |rowBR x j h 2 - rowBR 0 j h 2|)
    have hcφ : ContinuousAt φ 0 := by
      refine continuousAt_const.sub (((((hcontB j h 0).sub continuousAt_const).abs).add
        (((hcontB j h 1).sub continuousAt_const).abs)).add (((hcontB j h 2).sub continuousAt_const).abs))
    have h0φ : 0 < φ 0 := by
      simp only [φ, sub_self, abs_zero, add_zero, sub_zero]; exact_mod_cast (by positivity : (0 : ℚ) < η ^ 2 / 4)
    obtain ⟨δ, hδ, hs⟩ := hpos_near_zero φ hcφ h0φ
    refine ⟨δ, hδ, fun s hsp hlt => ?_⟩
    have hreal : (rowL1 (rowB s j h - rowB 0 j h) : ℝ) < ((η ^ 2 / 4 : ℚ) : ℝ) := by
      have := hs s hsp hlt
      simp only [φ, sub_pos] at this
      rw [hcastL1]; simpa [Pi.sub_apply, hcastB] using this
    exact_mod_cast hreal
  have hδ_devC : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
      ∀ h ∈ G.H, rowL1 (rowC s h - rowC 0 h) < η ^ 2 / 4 := by
    apply hall_ev; intro h _
    let φ : ℝ → ℝ := fun x => ((η ^ 2 / 4 : ℚ) : ℝ) -
      (|rowCR x h 0 - rowCR 0 h 0| + |rowCR x h 1 - rowCR 0 h 1| + |rowCR x h 2 - rowCR 0 h 2|)
    have hcφ : ContinuousAt φ 0 := by
      refine continuousAt_const.sub (((((hcontC h 0).sub continuousAt_const).abs).add
        (((hcontC h 1).sub continuousAt_const).abs)).add (((hcontC h 2).sub continuousAt_const).abs))
    have h0φ : 0 < φ 0 := by
      simp only [φ, sub_self, abs_zero, add_zero, sub_zero]; exact_mod_cast (by positivity : (0 : ℚ) < η ^ 2 / 4)
    obtain ⟨δ, hδ, hs⟩ := hpos_near_zero φ hcφ h0φ
    refine ⟨δ, hδ, fun s hsp hlt => ?_⟩
    have hreal : (rowL1 (rowC s h - rowC 0 h) : ℝ) < ((η ^ 2 / 4 : ℚ) : ℝ) := by
      have := hs s hsp hlt
      simp only [φ, sub_pos] at this
      rw [hcastL1]; simpa [Pi.sub_apply, hcastC] using this
    exact_mod_cast hreal
  -- Helper for forward margin continuity (any pair of real-indexed row families)
  have hmargin_ev : ∀ (gF lF : ℝ → Fin 3 → ℝ) (idx : Fin 3),
      (∀ i, ContinuousAt (fun x => gF x i) 0) →
      (∀ i, ContinuousAt (fun x => lF x i) 0) →
      lF 0 idx < gF 0 idx →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
        2 * (s : ℝ) * (G.boundP' : ℝ) * (|gF s 0 - lF s 0| + |gF s 1 - lF s 1| + |gF s 2 - lF s 2|) <
        gF s idx - lF s idx := by
    intro gF lF idx hcg hcl hgt
    let φ : ℝ → ℝ := fun x => (gF x idx - lF x idx) -
      2 * x * (G.boundP' : ℝ) * (|gF x 0 - lF x 0| + |gF x 1 - lF x 1| + |gF x 2 - lF x 2|)
    have hcφ : ContinuousAt φ 0 := by
      refine ((hcg idx).sub (hcl idx)).sub ?_
      refine ((continuousAt_const.mul continuousAt_id).mul continuousAt_const).mul ?_
      exact (((((hcg 0).sub (hcl 0)).abs).add (((hcg 1).sub (hcl 1)).abs)).add
        (((hcg 2).sub (hcl 2)).abs))
    have h0φ : 0 < φ 0 := by simp only [φ, mul_zero, zero_mul, sub_zero]; linarith
    obtain ⟨δ, hδ, hs⟩ := hpos_near_zero φ hcφ h0φ
    exact ⟨δ, hδ, fun s hsp hlt => sub_pos.1 (hs s hsp hlt)⟩
  have hcast_back : ∀ {s : ℚ} {g l : Row3} {idx : Fin 3} {gR lR : Fin 3 → ℝ},
      (∀ i, (g i : ℝ) = gR i) → (∀ i, (l i : ℝ) = lR i) →
      2 * (s : ℝ) * (G.boundP' : ℝ) * (|gR 0 - lR 0| + |gR 1 - lR 1| + |gR 2 - lR 2|) <
        gR idx - lR idx →
      (g - l) idx > 2 * s * G.boundP' * rowL1 (g - l) := by
    intro s g l idx gR lR hg hl hlt
    have hr : ((2 * s * G.boundP' * rowL1 (g - l) : ℚ) : ℝ) < (((g - l) idx : ℚ) : ℝ) := by
      push_cast
      rw [hcastL1]
      simpa [Pi.sub_apply, hg, hl] using hlt
    exact_mod_cast hr
  have hcastLam : ∀ i : Fin 3, (rowLam lam i : ℝ) = -(lam : ℝ) :=
    fun i => by fin_cases i <;> simp [rowLam]
  -- Tag foreign rows by their formula so continuity in `s` is explicit
  have hδ_e1 : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
      ∀ l ∈ rowLam lam :: (G.rowsB s ++ G.rowsC s),
      ∀ f ∈ G.F, ∀ h ∈ G.H,
        (rowA s f h - l) 0 > 2 * s * G.boundP' * rowL1 (rowA s f h - l) := by
    have hlam_ev : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
        ∀ f ∈ G.F, ∀ h ∈ G.H,
          (rowA s f h - rowLam lam) 0 > 2 * s * G.boundP' * rowL1 (rowA s f h - rowLam lam) := by
      apply hall_ev; intro f _; apply hall_ev; intro h _
      have h0 : -(lam : ℝ) < rowAR 0 f h 0 := by
        simp only [rowAR, Matrix.cons_val_zero, mul_zero, zero_mul, add_zero]
        have : (0 : ℝ) < lam := by exact_mod_cast hlam_pos
        linarith
      obtain ⟨δ, hδ, hs⟩ := hmargin_ev (fun x => rowAR x f h) (fun _ _ => -(lam : ℝ)) 0
        (hcontA f h) (fun _ => continuousAt_const) h0
      exact ⟨δ, hδ, fun s hsp hlt => hcast_back (hcastA s f h) hcastLam (hs s hsp hlt)⟩
    have hB_ev : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
        ∀ j ∈ G.J, ∀ h' ∈ G.H, ∀ f ∈ G.F, ∀ h ∈ G.H,
          (rowA s f h - rowB s j h') 0 > 2 * s * G.boundP' * rowL1 (rowA s f h - rowB s j h') := by
      apply hall_ev; intro j hj; apply hall_ev; intro h' _; apply hall_ev; intro f _; apply hall_ev; intro h _
      have h0 : rowBR 0 j h' 0 < rowAR 0 f h 0 := by
        simp only [rowAR, rowBR, Matrix.cons_val_zero, zero_mul, add_zero, div_one, one_mul, mul_zero]
        exact_mod_cast (G.hJ_slopes j hj).1
      obtain ⟨δ, hδ, hs⟩ := hmargin_ev (fun x => rowAR x f h) (fun x => rowBR x j h') 0
        (hcontA f h) (hcontB j h') h0
      exact ⟨δ, hδ, fun s hsp hlt => hcast_back (hcastA s f h) (hcastB s j h') (hs s hsp hlt)⟩
    have hC_ev : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
        ∀ h' ∈ G.H, ∀ f ∈ G.F, ∀ h ∈ G.H,
          (rowA s f h - rowC s h') 0 > 2 * s * G.boundP' * rowL1 (rowA s f h - rowC s h') := by
      apply hall_ev; intro h' hh'; apply hall_ev; intro f _; apply hall_ev; intro h _
      have h0 : rowCR 0 h' 0 < rowAR 0 f h 0 := by
        simp only [rowAR, rowCR, Matrix.cons_val_zero, zero_mul, add_zero, div_one, mul_zero]
        exact_mod_cast (G.hH_slopes h' hh').1
      obtain ⟨δ, hδ, hs⟩ := hmargin_ev (fun x => rowAR x f h) (fun x => rowCR x h') 0
        (hcontA f h) (hcontC h') h0
      exact ⟨δ, hδ, fun s hsp hlt => hcast_back (hcastA s f h) (hcastC s h') (hs s hsp hlt)⟩
    obtain ⟨δ, hδ, h⟩ := hev_pair hlam_ev (hev_pair hB_ev hC_ev)
    refine ⟨δ, hδ, fun s hsp hlt l hl f hf h' hh' => ?_⟩
    obtain ⟨hl1, hl2, hl3⟩ := h s hsp hlt
    simp only [List.mem_cons, List.mem_append] at hl
    rcases hl with rfl | hlB | hlC
    · exact hl1 f hf h' hh'
    · simp only [rowsB, List.mem_flatMap, List.mem_map] at hlB
      obtain ⟨j, hj, hb, hhb, rfl⟩ := hlB
      exact hl2 j hj hb hhb f hf h' hh'
    · obtain ⟨hc, hhc, rfl⟩ := List.mem_map.1 hlC
      exact hl3 hc hhc f hf h' hh'
  have hδ_e3 : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
      ∀ l ∈ rowLam lam :: (G.rowsA s ++ G.rowsC s),
      ∀ j ∈ G.J, ∀ h ∈ G.H,
        (rowB s j h - l) 2 > 2 * s * G.boundP' * rowL1 (rowB s j h - l) := by
    have hlam_ev : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
        ∀ j ∈ G.J, ∀ h ∈ G.H,
          (rowB s j h - rowLam lam) 2 > 2 * s * G.boundP' * rowL1 (rowB s j h - rowLam lam) := by
      apply hall_ev; intro j _; apply hall_ev; intro h _
      have h0 : -(lam : ℝ) < rowBR 0 j h 2 := by
        simp only [rowBR, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul, zero_div]
        have : (0 : ℝ) < lam := by exact_mod_cast hlam_pos
        linarith
      obtain ⟨δ, hδ, hs⟩ := hmargin_ev (fun x => rowBR x j h) (fun _ _ => -(lam : ℝ)) 2
        (hcontB j h) (fun _ => continuousAt_const) h0
      exact ⟨δ, hδ, fun s hsp hlt => hcast_back (hcastB s j h) hcastLam (hs s hsp hlt)⟩
    have hA_ev : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
        ∀ f ∈ G.F, ∀ h' ∈ G.H, ∀ j ∈ G.J, ∀ h ∈ G.H,
          (rowB s j h - rowA s f h') 2 > 2 * s * G.boundP' * rowL1 (rowB s j h - rowA s f h') := by
      apply hall_ev; intro f hf; apply hall_ev; intro h' hh'; apply hall_ev; intro j _; apply hall_ev; intro h _
      have h0 : rowAR 0 f h' 2 < rowBR 0 j h 2 := by
        simp only [rowAR, rowBR, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero, zero_div, mul_zero]
        have hfb : (f.b : ℝ) < 0 := by exact_mod_cast (G.hF_slopes f hf).2
        have hhb : 0 < 1 + (h'.b : ℝ) := by
          have : (-1 : ℝ) < (h'.b : ℝ) := by exact_mod_cast (G.hH_slopes h' hh').2.1
          linarith
        have hha : (h'.a : ℝ) < 1 := by exact_mod_cast (G.hH_slopes h' hh').1
        nlinarith
      obtain ⟨δ, hδ, hs⟩ := hmargin_ev (fun x => rowBR x j h) (fun x => rowAR x f h') 2
        (hcontB j h) (hcontA f h') h0
      exact ⟨δ, hδ, fun s hsp hlt => hcast_back (hcastB s j h) (hcastA s f h') (hs s hsp hlt)⟩
    have hC_ev : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
        ∀ h' ∈ G.H, ∀ j ∈ G.J, ∀ h ∈ G.H,
          (rowB s j h - rowC s h') 2 > 2 * s * G.boundP' * rowL1 (rowB s j h - rowC s h') := by
      apply hall_ev; intro h' hh'; apply hall_ev; intro j _; apply hall_ev; intro h _
      have h0 : rowCR 0 h' 2 < rowBR 0 j h 2 := by
        simp only [rowBR, rowCR, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul, add_zero, div_one, sub_zero]
        exact_mod_cast (G.hH_slopes h' hh').2.2
      obtain ⟨δ, hδ, hs⟩ := hmargin_ev (fun x => rowBR x j h) (fun x => rowCR x h') 2
        (hcontB j h) (hcontC h') h0
      exact ⟨δ, hδ, fun s hsp hlt => hcast_back (hcastB s j h) (hcastC s h') (hs s hsp hlt)⟩
    obtain ⟨δ, hδ, h⟩ := hev_pair hlam_ev (hev_pair hA_ev hC_ev)
    refine ⟨δ, hδ, fun s hsp hlt l hl j hj h' hh' => ?_⟩
    obtain ⟨hl1, hl2, hl3⟩ := h s hsp hlt
    simp only [List.mem_cons, List.mem_append] at hl
    rcases hl with rfl | hlA | hlC
    · exact hl1 j hj h' hh'
    · simp only [rowsA, List.mem_flatMap, List.mem_map] at hlA
      obtain ⟨f, hf, ha, hha, rfl⟩ := hlA
      exact hl2 f hf ha hha j hj h' hh'
    · obtain ⟨hc, hhc, rfl⟩ := List.mem_map.1 hlC
      exact hl3 hc hhc j hj h' hh'
  have hδ_e2 : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
      ∀ l ∈ rowLam lam :: (G.rowsA s ++ G.rowsB s),
      ∀ h ∈ G.H,
        (rowC s h - l) 1 > 2 * s * G.boundP' * rowL1 (rowC s h - l) := by
    have hlam_ev : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
        ∀ h ∈ G.H,
          (rowC s h - rowLam lam) 1 > 2 * s * G.boundP' * rowL1 (rowC s h - rowLam lam) := by
      apply hall_ev; intro h _
      have h0 : -(lam : ℝ) < rowCR 0 h 1 := by
        simp only [rowCR, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, zero_div]
        have : (0 : ℝ) < lam := by exact_mod_cast hlam_pos
        linarith
      obtain ⟨δ, hδ, hs⟩ := hmargin_ev (fun x => rowCR x h) (fun _ _ => -(lam : ℝ)) 1
        (hcontC h) (fun _ => continuousAt_const) h0
      exact ⟨δ, hδ, fun s hsp hlt => hcast_back (hcastC s h) hcastLam (hs s hsp hlt)⟩
    have hA_ev : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
        ∀ f ∈ G.F, ∀ h' ∈ G.H, ∀ h ∈ G.H,
          (rowC s h - rowA s f h') 1 > 2 * s * G.boundP' * rowL1 (rowC s h - rowA s f h') := by
      apply hall_ev; intro f hf; apply hall_ev; intro h' hh'; apply hall_ev; intro h _
      have h0 : rowAR 0 f h' 1 < rowCR 0 h 1 := by
        simp only [rowAR, rowCR, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, add_zero, zero_div, mul_zero]
        have hfa : (f.a : ℝ) < 1 := by exact_mod_cast (G.hF_slopes f hf).1
        have hhb1 : 0 < 1 + (h'.b : ℝ) := by
          have : (-1 : ℝ) < (h'.b : ℝ) := by exact_mod_cast (G.hH_slopes h' hh').2.1
          linarith
        have hhb2 : (h'.b : ℝ) < 0 := by exact_mod_cast (G.hH_slopes h' hh').2.2
        have hprod : (1 + (h'.b : ℝ)) * (f.a : ℝ) < 1 := by
          rcases le_or_gt 0 (f.a : ℝ) with hp | hn <;> nlinarith
        linarith
      obtain ⟨δ, hδ, hs⟩ := hmargin_ev (fun x => rowCR x h) (fun x => rowAR x f h') 1
        (hcontC h) (hcontA f h') h0
      exact ⟨δ, hδ, fun s hsp hlt => hcast_back (hcastC s h) (hcastA s f h') (hs s hsp hlt)⟩
    have hB_ev : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℚ, 0 < s → (s : ℝ) < δ →
        ∀ j ∈ G.J, ∀ h' ∈ G.H, ∀ h ∈ G.H,
          (rowC s h - rowB s j h') 1 > 2 * s * G.boundP' * rowL1 (rowC s h - rowB s j h') := by
      apply hall_ev; intro j hj; apply hall_ev; intro h' _; apply hall_ev; intro h _
      have h0 : rowBR 0 j h' 1 < rowCR 0 h 1 := by
        simp only [rowBR, rowCR, Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, add_zero, div_one, sub_zero, one_mul]
        exact_mod_cast (G.hJ_slopes j hj).2
      obtain ⟨δ, hδ, hs⟩ := hmargin_ev (fun x => rowCR x h) (fun x => rowBR x j h') 1
        (hcontC h) (hcontB j h') h0
      exact ⟨δ, hδ, fun s hsp hlt => hcast_back (hcastC s h) (hcastB s j h') (hs s hsp hlt)⟩
    obtain ⟨δ, hδ, h⟩ := hev_pair hlam_ev (hev_pair hA_ev hB_ev)
    refine ⟨δ, hδ, fun s hsp hlt l hl h' hh' => ?_⟩
    obtain ⟨hl1, hl2, hl3⟩ := h s hsp hlt
    simp only [List.mem_cons, List.mem_append] at hl
    rcases hl with rfl | hlA | hlB
    · exact hl1 h' hh'
    · simp only [rowsA, List.mem_flatMap, List.mem_map] at hlA
      obtain ⟨f, hf, ha, hha, rfl⟩ := hlA
      exact hl2 f hf ha hha h' hh'
    · simp only [rowsB, List.mem_flatMap, List.mem_map] at hlB
      obtain ⟨j, hj, hb, hhb, rfl⟩ := hlB
      exact hl3 j hj hb hhb h' hh'
  -- Combine all δ conditions and pick N with 1 / (N + 1) < δ
  obtain ⟨δ, hδ, hall⟩ :=
    hev_pair (hev_pair hδ_den1 hδ_den2)
      (hev_pair (hev_pair hδ_devA (hev_pair hδ_devB hδ_devC))
        (hev_pair hδ_e1 (hev_pair hδ_e3 hδ_e2)))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  let s : ℚ := 1 / (N + 1 : ℚ)
  have hs_pos : 0 < s := by positivity
  have hs_lt : (s : ℝ) < δ := by
    have h1 : 1 / δ < (N : ℝ) + 1 := by linarith
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have : 1 / ((N : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ hN1]
      have := (div_lt_iff₀ hδ).1 h1
      linarith
    simpa [s] using this
  obtain ⟨⟨hden1, hden2⟩, ⟨hdevA, hdevB, hdevC⟩, ⟨he1, he3, he2⟩⟩ := hall s hs_pos hs_lt
  refine ⟨{
    η := η
    lam := lam
    L₀ := L₀
    s := s
    g1 := g1
    g2 := g2
    g3 := g3
    hg1_mem := hg1
    hg2_mem := hg2
    hg3_mem := hg3
    hη_pos := hη_pos
    hη_lt := hη_lt
    hlam_pos := hlam_pos
    h6lam_lt := h6lam_lt
    hL₀_ge := hL₀_ge
    hlamL₀ := hlamL₀
    hA0_trail := fun r hr => by
      have h1 := hη₀_le (-r 1) (by simp only [ηCands, List.mem_cons, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inl (Or.inr ⟨r, hr, by simp⟩)))
      have h2 := hη₀_le (-r 2) (by simp only [ηCands, List.mem_cons, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inl (Or.inr ⟨r, hr, by simp⟩)))
      have hηeq : η = η₀ / 2 := rfl
      exact ⟨by linarith, by linarith⟩
    hA0_L1 := fun r hr => hL₀_bound (rowL1 r) (List.mem_map.2 ⟨r, by simp [hr], rfl⟩)
    hB0_pos := fun r hr => by
      have := hη₀_le ((1 - (max 0 (r 0) + max 0 (r 1))) / 4)
        (by simp only [ηCands, List.mem_cons, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨r, hr, rfl⟩))
      have hηeq : η = η₀ / 2 := rfl
      linarith
    hB0_L1 := fun r hr => hL₀_bound (rowL1 r) (List.mem_map.2 ⟨r, by simp [hr], rfl⟩)
    hC0_pos := fun r hr => by
      have := hη₀_le ((1 - (max 0 (r 0) + max 0 (r 2))) / 4)
        (by simp only [ηCands, List.mem_cons, List.mem_append, List.mem_map]; exact Or.inr ⟨r, hr, rfl⟩)
      have hηeq : η = η₀ / 2 := rfl
      linarith
    hC0_L1 := fun r hr => hL₀_bound (rowL1 r) (List.mem_map.2 ⟨r, by simp [hr], rfl⟩)
    hden := ⟨hs_pos, hden1, hden2⟩
    hA_dev := hdevA
    hB_dev := hdevB
    hC_dev := hdevC
    hfwd_e1 := he1
    hfwd_e3 := he3
    hfwd_e2 := he2
  }, N, rfl⟩

end GuardedSystem

end ScalarMpc
