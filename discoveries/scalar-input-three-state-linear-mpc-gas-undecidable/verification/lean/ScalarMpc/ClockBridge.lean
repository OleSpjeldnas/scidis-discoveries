import ScalarMpc.Core
import ScalarMpc.Lift
import ScalarMpc.MPC
import ScalarMpc.ClockCore
import ScalarMpc.ClockGlobal

/-!
# Geometric clock → GuardedSystem → MPC integration (`bridge.md` §8)

This module constructs an actual bounded `GuardedSystem` from a finite phase
specification `PhaseSpec N` (even `N ≥ 10`) using the checkable local row
conditions of `bridge.md` §8, derives the global slope bounds, guard bound `P`,
foreign-phase separation, and box-successor property, proves survival equivalence
with infinite cyclic normalized executions (including arbitrary nonzero starting
phases), and composes `MPC.guardedSystem_to_MPC`.

No global equivalence, undecidability, or trajectory conclusion is assumed.
All first-pass source files and logs are left untouched.
-/

namespace ScalarMpc.ClockBridge

open ScalarMpc ScalarMpc.Clock

private lemma hfin_ev {α : Type*} (L : List α) (P : α → ℚ → Prop)
    (hP : ∀ x ∈ L, ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℚ, 0 < q → (q : ℝ) < δ → P x q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℚ, 0 < q → (q : ℝ) < δ → ∀ x ∈ L, P x q := by
  induction L with
  | nil => exact ⟨1, by norm_num, fun _ _ _ _ h => nomatch h⟩
  | cons a rest ih =>
    obtain ⟨δ₁, hδ₁, h1⟩ := hP a (by simp)
    obtain ⟨δ₂, hδ₂, h2⟩ := ih fun x hx => hP x (List.mem_cons_of_mem a hx)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hlt x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact h1 q hq (hlt.trans_le (min_le_left _ _))
    · exact h2 q hq (hlt.trans_le (min_le_right _ _)) x hx'

/-! ### 1. Finite phase specification with checkable local conditions -/

/-- A single phase's local normalized specification `(β, F-pieces, extra J-pieces)`. -/
structure LocalPhase where
  β : ℚ
  Qlist : List QPiece
  Jextra : List QPiece
  hQ_ne : Qlist ≠ []

/-- Checkable local row admissibility at phase `i` (`bridge.md` §8). -/
def LocalPhase.Admissible (N i : ℕ) (ph : LocalPhase) : Prop :=
  0 < ph.β ∧ ph.β < 1 / 2 ∧
  if i = N then
    ph.β = 1 / 4 ∧ ph.Qlist = [⟨2, 0, 0⟩] ∧ ph.Jextra = []
  else if i = N - 2 ∨ i = N - 1 then
    ph.β = 2 / 5 ∧ ph.Qlist = [⟨1, 0, 0⟩] ∧ ph.Jextra = []
  else
    ∀ p ∈ ph.Qlist ++ ph.Jextra,
      (ph.β = 2 / 5 ∧
        (((-1 / 3 : ℚ) ≤ p.l ∧ p.l ≤ 3 / 2 ∧ p.k = 0) ∨
         (p.l = 1 ∧ |p.k| ≤ 1 / (1000 * (N : ℚ))))) ∨
      (p.l = 1 ∧ p.k = 0)

/-- Finite geometric clock specification across `N + 1` phases (even `N ≥ 10`). -/
structure PhaseSpec (N : ℕ) where
  hN_ge : 10 ≤ N
  hN_even : Even N
  phases : Fin (N + 1) → LocalPhase
  hadm : ∀ i : Fin (N + 1), (phases i).Admissible N i.1

namespace PhaseSpec

variable {N : ℕ} (S : PhaseSpec N)

/-- Cyclic successor phase `(i + 1) mod (N + 1)`. -/
def nextPhase (N : ℕ) (i : Fin (N + 1)) : Fin (N + 1) :=
  ⟨(i.1 + 1) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩

lemma cval_nextPhase (i : Fin (N + 1)) :
    cval N (nextPhase N i).1 = cval N (i.1 + 1) := by
  by_cases hi : i.1 = N
  · have hnext : (nextPhase N i).1 = 0 := by
      simp [nextPhase, hi]
    rw [hnext, hi, cval_zero, cval_N_plus_one]
  · have hnext : (nextPhase N i).1 = i.1 + 1 := by
      simp only [nextPhase]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hnext]

lemma Bval_ne_zero (hN : 10 ≤ N) (heven : Even N) {tau : ℚ} (htau : 0 < tau) (i : ℕ) (hi : i ≤ N + 1) :
    Bval N tau i ≠ 0 := by
  induction i with
  | zero => simp [Bval, htau.ne']
  | succ i ih =>
    rw [Bval]
    refine mul_ne_zero ?_ (ih (by omega))
    by_cases hiN : i = N
    · rw [hiN]; simp [Dval]
    · by_cases hi2 : i = N - 2
      · rw [hi2]
        exact (Dval_N_sub_two_bounds hN heven).2.ne
      · simp only [Dval, hiN, hi2, ↓reduceIte]
        have := (Dord_bounds hN (by omega : i < N)).2
        linarith

lemma Bval_nextPhase (hN : 10 ≤ N) (heven : Even N) {tau : ℚ} (i : Fin (N + 1)) :
    Bval N tau (nextPhase N i).1 = Bval N tau (i.1 + 1) := by
  by_cases hi : i.1 = N
  · have hnext : (nextPhase N i).1 = 0 := by simp [nextPhase, hi]
    rw [hnext, hi, Bval_N_plus_one hN heven tau]
    rfl
  · have hnext : (nextPhase N i).1 = i.1 + 1 := by
      simp only [nextPhase]; exact Nat.mod_eq_of_lt (by omega)
    rw [hnext]

lemma Bval_eq_mul_tau (N : ℕ) (tau : ℚ) (k : ℕ) :
    Bval N tau k = Bval N 1 k * tau := by
  induction k with
  | zero => simp [Bval]
  | succ k ih => simp [Bval, ih]; ring

lemma Bval_pos_iff_one {tau : ℚ} (htau : 0 < tau) (k : ℕ) :
    0 < Bval N tau k ↔ 0 < Bval N 1 k := by
  rw [Bval_eq_mul_tau]
  exact ⟨fun h => (mul_pos_iff_of_pos_right htau).1 h, fun h => mul_pos h htau⟩

/-- Normalized coordinate evaluation of a `QPiece` list. -/
def evalQList (qs : List QPiece) (hqs : qs ≠ []) (qr : ℝ × ℝ) : ℝ :=
  listMax (fun p => (p.l : ℝ) * qr.1 + (p.k : ℝ) * qr.2 + (p.h : ℝ)) qs hqs

/-- Local `F_i` affine piece list at scale `τ`. -/
def Fpieces (tau : ℚ) (i : Fin (N + 1)) : List Aff2 :=
  (S.phases i).Qlist.map (localFPiece N tau i.1 (S.phases i).β)

/-- Local extra `J_i` competitor affine pieces at scale `τ`. -/
def JextraPieces (tau : ℚ) (i : Fin (N + 1)) : List Aff2 :=
  (S.phases i).Jextra.map (localFPiece N tau i.1 (S.phases i).β)

/-- Local `J_i = F_i ++ Jextra_i` affine pieces at scale `τ`. -/
def Jpieces (tau : ℚ) (i : Fin (N + 1)) : List Aff2 :=
  S.Fpieces tau i ++ S.JextraPieces tau i

/-- Local `H_i` affine piece (independent of `τ`). -/
def Hpiece (i : Fin (N + 1)) : Aff2 :=
  localHPiece N 1 i.1 (S.phases i).β

lemma Fpieces_ne (tau : ℚ) (i : Fin (N + 1)) : S.Fpieces tau i ≠ [] := by
  simpa [Fpieces] using (S.phases i).hQ_ne

lemma Jpieces_ne (tau : ℚ) (i : Fin (N + 1)) : S.Jpieces tau i ≠ [] := by
  simp [Jpieces, S.Fpieces_ne tau i]

/-- Global `F` list across all phases. -/
def globalF (tau : ℚ) : List Aff2 :=
  (List.finRange (N + 1)).flatMap (S.Fpieces tau)

/-- Global `H` list across all phases. -/
def globalH : List Aff2 :=
  (List.finRange (N + 1)).map S.Hpiece

/-- All box-test competitors `f + ε(±(v - c_i) - R)` for all `f ∈ F_i`, all phases `i`. -/
def allBoxComps (tau R eps : ℚ) : List Aff2 :=
  (List.finRange (N + 1)).flatMap fun i =>
    (S.Fpieces tau i).flatMap fun f =>
      boxComps4 f (cval N i.1) R eps

/-- Global `J` list: `F ++ all_Jextra ++ all_boxComps` (so `F ⊆ J` by definition). -/
def globalJ (tau R eps : ℚ) : List Aff2 :=
  S.globalF tau ++
  ((List.finRange (N + 1)).flatMap (S.JextraPieces tau)) ++
  S.allBoxComps tau R eps

lemma globalF_ne (tau : ℚ) : S.globalF tau ≠ [] := by
  intro hemp
  let i0 : Fin (N + 1) := ⟨0, Nat.succ_pos N⟩
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil (S.Fpieces tau i0) (S.Fpieces_ne tau i0)
  have hmem : f ∈ S.globalF tau := by
    simp only [globalF, List.mem_flatMap]
    exact ⟨i0, List.mem_finRange i0, hf⟩
  simp [hemp] at hmem

lemma globalJ_ne (tau R eps : ℚ) : S.globalJ tau R eps ≠ [] := by
  intro hemp
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil (S.globalF tau) (S.globalF_ne tau)
  have hmem : f ∈ S.globalJ tau R eps := by simp [globalJ, hf]
  simp [hemp] at hmem

lemma globalH_ne : S.globalH ≠ [] := by
  simp [globalH, List.finRange]

lemma globalF_sub_globalJ (tau R eps : ℚ) :
    ∀ r ∈ S.globalF tau, r ∈ S.globalJ tau R eps := by
  intro r hr; simp [globalJ, hr]

/-! ### 2. Derived slope bounds from `LocalPhase.Admissible` -/

lemma local_slopes (tau : ℚ) (i : Fin (N + 1)) (p : QPiece)
    (hp : p ∈ (S.phases i).Qlist ++ (S.phases i).Jextra) :
    let f := localFPiece N tau i.1 (S.phases i).β p
    f.a < 1 ∧ f.b < 0 ∧
    (i.1 < N ∧ i.1 ≠ N - 2 → |f.a + f.b - Dord N i.1| ≤ uParam N / 10) ∧
    (i.1 = N - 2 → f.a + f.b = Dval N (N - 2)) ∧
    (i.1 = N → f.a + f.b = 1 / 2) := by
  have hadm := S.hadm i
  have htail := localFPiece_slopes_tail S.hN_ge S.hN_even
  have ha_eq : ∀ N' t1 t2 i' β' p',
      (localFPiece N' t1 i' β' p').a = (localFPiece N' t2 i' β' p').a := fun _ _ _ _ _ _ => rfl
  have hb_eq : ∀ N' t1 t2 i' β' p',
      (localFPiece N' t1 i' β' p').b = (localFPiece N' t2 i' β' p').b := fun _ _ _ _ _ _ => rfl
  unfold LocalPhase.Admissible at hadm
  obtain ⟨hβ1, hβ2, hcases⟩ := hadm
  have hN10 := S.hN_ge
  by_cases hiN : i.1 = N
  · simp only [hiN, ↓reduceIte] at hcases
    obtain ⟨hβ, hQ, hJ⟩ := hcases
    rw [hQ, hJ] at hp
    simp only [List.append_nil, List.mem_singleton] at hp
    subst hp
    refine ⟨?_, ?_, fun h => by omega, fun h => by omega, fun _ => ?_⟩
    · rw [ha_eq N tau 1, hiN, hβ]; exact htail.2.2.1
    · rw [hb_eq N tau 1, hiN, hβ]; exact htail.2.2.2.1
    · rw [ha_eq N tau 1, hb_eq N tau 1, hiN, hβ]
      simpa [Dval] using htail.2.2.2.2
  · simp only [hiN, ↓reduceIte] at hcases
    by_cases hi21 : i.1 = N - 2 ∨ i.1 = N - 1
    · simp only [hi21, ↓reduceIte] at hcases
      obtain ⟨hβ, hQ, hJ⟩ := hcases
      rw [hQ, hJ] at hp
      simp only [List.append_nil, List.mem_singleton] at hp
      subst hp
      rcases hi21 with h2 | h1
      · refine ⟨?_, ?_, fun h => by omega, fun _ => ?_, fun h => by omega⟩
        · rw [ha_eq N tau 1, h2, hβ]; exact htail.1.1
        · rw [hb_eq N tau 1, h2, hβ]; exact htail.1.2.1
        · rw [ha_eq N tau 1, hb_eq N tau 1, h2, hβ]; exact htail.1.2.2
      · have hD1 : Dval N (N - 1) = Dord N (N - 1) := by
          simp [Dval, show N - 1 ≠ N by omega, show N - 1 ≠ N - 2 by omega]
        refine ⟨?_, ?_, fun _ => ?_, fun h => by omega, fun h => by omega⟩
        · rw [ha_eq N tau 1, h1, hβ]; exact htail.2.1.1
        · rw [hb_eq N tau 1, h1, hβ]; exact htail.2.1.2.1
        · rw [ha_eq N tau 1, hb_eq N tau 1, h1, hβ, htail.2.1.2.2, hD1, sub_self, abs_zero]
          unfold uParam; positivity
    · simp only [hi21, ↓reduceIte] at hcases
      have hilt : i.1 < N := by omega
      have hne2 : i.1 ≠ N - 2 := fun h => hi21 (Or.inl h)
      rcases hcases p hp with ⟨hβ, hord⟩ | ⟨hl, hk⟩
      · have hres := localFPiece_slopes_ordinary S.hN_ge hilt hne2 p hord
        refine ⟨?_, ?_, fun _ => ?_, fun h => by omega, fun h => by omega⟩
        · rw [ha_eq N tau 1, hβ]; exact hres.1
        · rw [hb_eq N tau 1, hβ]; exact hres.2.1
        · rw [ha_eq N tau 1, hb_eq N tau 1, hβ]; exact hres.2.2
      · have hpeq : p = ⟨1, 0, p.h⟩ := by cases p; simp_all
        have hres := localFPiece_slopes_hold S.hN_ge hilt hne2 hβ1 hβ2
        have hsame_a : (localFPiece N tau i.1 (S.phases i).β p).a =
            (localFPiece N 1 i.1 (S.phases i).β ⟨1, 0, 0⟩).a := by
          simp [localFPiece, hl]
        have hsame_b : (localFPiece N tau i.1 (S.phases i).β p).b =
            (localFPiece N 1 i.1 (S.phases i).β ⟨1, 0, 0⟩).b := by
          simp [localFPiece, hl, hk]
        refine ⟨?_, ?_, fun _ => ?_, fun h => by omega, fun h => by omega⟩
        · rw [hsame_a]; exact hres.1
        · rw [hsame_b]; exact hres.2.1
        · rw [hsame_a, hsame_b]; exact hres.2.2

lemma globalH_slopes : ∀ r ∈ S.globalH, r.a < 1 ∧ -1 < r.b ∧ r.b < 0 := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr
  have hadm := S.hadm i
  unfold LocalPhase.Admissible at hadm
  apply localHPiece_slopes S.hN_ge S.hN_even (by omega) hadm.1 hadm.2.1
  intro hiN
  have := hadm.2.2
  simp only [hiN, ↓reduceIte] at this
  exact this.1

/-- Minimum center spacing `min_{i ≠ j} |c_i - c_j| > 0`. -/
def minSep (N : ℕ) : ℚ :=
  let pairs := (List.finRange (N + 1)).flatMap fun i =>
    ((List.finRange (N + 1)).filter fun j => decide (j ≠ i)).map fun j =>
      |cval N i.1 - cval N j.1|
  pairs.foldr min 1

lemma minSep_pos (hN : 10 ≤ N) : 0 < minSep N := by
  have hc_inj : ∀ i j : Fin (N + 1), i ≠ j → cval N i.1 ≠ cval N j.1 := by
    intro i j hne heq
    have ⟨_, habsi⟩ := cval_sign_abs hN (by omega : i.1 ≤ N)
    have ⟨_, habsj⟩ := cval_sign_abs hN (by omega : j.1 ≤ N)
    have habs_eq : |cval N i.1| = |cval N j.1| := by rw [heq]
    have hlt_imp : ∀ a b : ℕ, a < b → b ≤ N → |cval N a| < |cval N b| := by
      intro a b hab hb
      have hrat := abs_cval_ratio_ge hN hab.le hb
      have ⟨_, ha_pos⟩ := cval_sign_abs hN (by omega : a ≤ N)
      have hpow : (29 / 10 : ℚ) ≤ (29 / 10 : ℚ) ^ (b - a) :=
        calc (29 / 10 : ℚ) = (29 / 10 : ℚ) ^ 1 := by ring
          _ ≤ (29 / 10 : ℚ) ^ (b - a) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · linarith [hlt_imp i.1 j.1 hlt (by omega)]
    · linarith [hlt_imp j.1 i.1 hgt (by omega)]
  have hfold : ∀ L : List ℚ, (∀ x ∈ L, 0 < x) → 0 < L.foldr min 1 := by
    intro L hL
    induction L with
    | nil => norm_num
    | cons a rest ih =>
      exact lt_min (hL a (by simp)) (ih fun x hx => hL x (List.mem_cons_of_mem a hx))
  apply hfold
  intro x hx
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨i, _, j, ⟨_, hne⟩, rfl⟩ := hx
  exact abs_pos.2 (sub_ne_zero.2 (hc_inj i j (Ne.symm hne)))

lemma minSep_le {i j : Fin (N + 1)} (hne : i ≠ j) :
    minSep N ≤ |cval N i.1 - cval N j.1| := by
  have hfold : ∀ (L : List ℚ) (x : ℚ), x ∈ L → L.foldr min 1 ≤ x := by
    intro L x hx
    induction L with
    | nil => nomatch hx
    | cons a rest ih =>
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hx')
  apply hfold
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨i, List.mem_finRange i, j, ⟨List.mem_finRange j, Ne.symm hne⟩, rfl⟩

/-- Explicit rational global bound `P = max 1 (max_i |c_i| + R)`. -/
def globalP (N : ℕ) (R : ℚ) : ℚ :=
  max 1 (((List.finRange (N + 1)).foldr (fun i acc => max |cval N i.1| acc) 0) + R)

lemma globalP_ge_one (R : ℚ) : 1 ≤ globalP N R := le_max_left _ _

lemma abs_cval_add_R_le_globalP (R : ℚ) (i : Fin (N + 1)) :
    |cval N i.1| + R ≤ globalP N R := by
  have hfold : ∀ L : List (Fin (N + 1)), i ∈ L →
      |cval N i.1| ≤ L.foldr (fun j acc => max |cval N j.1| acc) 0 := by
    intro L hiL
    induction L with
    | nil => nomatch hiL
    | cons a rest ih =>
      rcases List.mem_cons.1 hiL with rfl | hi'
      · exact le_max_left _ _
      · exact (ih hi').trans (le_max_right _ _)
  unfold globalP
  exact (add_le_add_left (hfold _ (List.mem_finRange i)) R).trans (le_max_right _ _)

/-! ### 3. Checkable finite global separation conditions (`bridge.md` §8) -/

/-- Checkable global separation conditions for a rational triple `(R, ε, τ)`
    matching items 1–3 of `bridge.md` §8. All box inequalities are affine in `(y, z)`,
    so checking them on the 4 corners suffices for every `(y, z) ∈ box_j`! -/
structure ValidClockParams where
  R : ℚ
  eps : ℚ
  tau : ℚ
  hR_pos : 0 < R
  hR_sep : R < minSep N / 3
  heps_pos : 0 < eps
  htau_pos : 0 < tau
  /-- Box competitors preserve slope conditions `a < 1, b < 0`. -/
  hbox_slopes : ∀ i : Fin (N + 1), ∀ f ∈ S.Fpieces tau i,
    ∀ b ∈ boxComps4 f (cval N i.1) R eps, b.a < 1 ∧ b.b < 0
  /-- Item 1: on every `box_j`, every local `F_j` row strictly exceeds every foreign `J` row
      (covering foreign `F_i`, foreign `Jextra_i`, and foreign `boxComps4`). -/
  hsep_F : ∀ j : Fin (N + 1), ∀ f ∈ S.Fpieces tau j,
    ∀ i : Fin (N + 1), i ≠ j →
    ∀ g ∈ S.Jpieces tau i ++ (S.Fpieces tau i).flatMap (fun fr => boxComps4 fr (cval N i.1) R eps),
    ∀ p : ℝ × ℝ, inBox (cval N j.1 : ℝ) (R : ℝ) p →
      g.eval p < f.eval p
  /-- Item 2: on every `box_j`, for every local `F_j` row `t = f(y, z)`,
      `H_j(z, t)` strictly exceeds every foreign `H_i(z, t)`. -/
  hsep_H : ∀ j : Fin (N + 1), ∀ f ∈ S.Fpieces tau j,
    ∀ i : Fin (N + 1), i ≠ j →
    ∀ p : ℝ × ℝ, inBox (cval N j.1 : ℝ) (R : ℝ) p →
      (S.Hpiece i).eval (p.2, f.eval p) < (S.Hpiece j).eval (p.2, f.eval p)
  /-- Item 3: on every `box_j`, every local `F_j` output `t = f(y, z)` satisfies
      `|t - c_{j+1}| < minSep / 3`. -/
  hnext_box : ∀ j : Fin (N + 1), ∀ f ∈ S.Fpieces tau j,
    ∀ p : ℝ × ℝ, inBox (cval N j.1 : ℝ) (R : ℝ) p →
      |f.eval p - (cval N (j.1 + 1) : ℝ)| < (minSep N : ℝ) / 3

/-- Helper: an affine inequality holding strictly at the 4 corners of `box_j`
    holds strictly on the entire closed square `box_j`. -/
lemma aff2_pos_on_box_of_corners {c R : ℝ} (hR : 0 < R) (f g : Aff2)
    (hcorners : ∀ sy : ℝ, (sy = -1 ∨ sy = 1) → ∀ sz : ℝ, (sz = -1 ∨ sz = 1) →
      g.eval (c + sy * R, c + sz * R) < f.eval (c + sy * R, c + sz * R))
    {p : ℝ × ℝ} (hp : inBox c R p) :
    g.eval p < f.eval p := by
  let t : ℝ := (p.1 - (c - R)) / (2 * R)
  let s : ℝ := (p.2 - (c - R)) / (2 * R)
  have ht0 : 0 ≤ t := div_nonneg (by linarith [(abs_le.1 hp.1).1]) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 (by linarith [(abs_le.1 hp.1).2])
  have hs0 : 0 ≤ s := div_nonneg (by linarith [(abs_le.1 hp.2).1]) (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 (by linarith [(abs_le.1 hp.2).2])
  have h1 : p.1 = (1 - t) * (c + (-1) * R) + t * (c + 1 * R) := by
    simp only [t]; field_simp [show (2 * R) ≠ 0 by linarith]; ring
  have h2 : p.2 = (1 - s) * (c + (-1) * R) + s * (c + 1 * R) := by
    simp only [s]; field_simp [show (2 * R) ≠ 0 by linarith]; ring
  have hlin : f.eval p - g.eval p =
      (1 - t) * (1 - s) * (f.eval (c + (-1) * R, c + (-1) * R) - g.eval (c + (-1) * R, c + (-1) * R)) +
      (1 - t) * s       * (f.eval (c + (-1) * R, c + 1 * R)    - g.eval (c + (-1) * R, c + 1 * R)) +
      t * (1 - s)       * (f.eval (c + 1 * R,    c + (-1) * R) - g.eval (c + 1 * R,    c + (-1) * R)) +
      t * s             * (f.eval (c + 1 * R,    c + 1 * R)    - g.eval (c + 1 * R,    c + 1 * R)) := by
    simp only [Aff2.eval]; rw [h1, h2]; ring
  have h00 : 0 < f.eval (c + (-1) * R, c + (-1) * R) - g.eval (c + (-1) * R, c + (-1) * R) :=
    sub_pos.2 (hcorners (-1) (Or.inl rfl) (-1) (Or.inl rfl))
  have h01 : 0 < f.eval (c + (-1) * R, c + 1 * R) - g.eval (c + (-1) * R, c + 1 * R) :=
    sub_pos.2 (hcorners (-1) (Or.inl rfl) 1 (Or.inr rfl))
  have h10 : 0 < f.eval (c + 1 * R, c + (-1) * R) - g.eval (c + 1 * R, c + (-1) * R) :=
    sub_pos.2 (hcorners 1 (Or.inr rfl) (-1) (Or.inl rfl))
  have h11 : 0 < f.eval (c + 1 * R, c + 1 * R) - g.eval (c + 1 * R, c + 1 * R) :=
    sub_pos.2 (hcorners 1 (Or.inr rfl) 1 (Or.inr rfl))
  have hw00 : 0 ≤ (1 - t) * (1 - s) := by nlinarith
  have hw01 : 0 ≤ (1 - t) * s := by nlinarith
  have hw10 : 0 ≤ t * (1 - s) := by nlinarith
  have hw11 : 0 ≤ t * s := by nlinarith
  have hwsum : (1 - t) * (1 - s) + (1 - t) * s + t * (1 - s) + t * s = 1 := by ring
  have hpos : 0 < f.eval p - g.eval p := by
    rw [hlin]
    by_cases hA : 0 < (1 - t) * (1 - s)
    · nlinarith [mul_pos hA h00]
    · by_cases hB : 0 < (1 - t) * s
      · nlinarith [mul_pos hB h01]
      · by_cases hC : 0 < t * (1 - s)
        · nlinarith [mul_pos hC h10]
        · have hD : 0 < t * s := by linarith
          nlinarith [mul_pos hD h11]
  linarith

/-! ### 4. Constructing the actual bounded `GuardedSystem` (Milestone 1) -/

/-- Build the promised bounded `GuardedSystem` from `PhaseSpec N` and `ValidClockParams`.
    Global guard bound `P = globalP R` is **derived** from `equality_subset_boxes`! -/
def toGuardedSystem (vp : S.ValidClockParams) : GuardedSystem where
  F := S.globalF vp.tau
  J := S.globalJ vp.tau vp.R vp.eps
  H := S.globalH
  P := globalP N vp.R
  hF_ne := S.globalF_ne vp.tau
  hJ_ne := S.globalJ_ne vp.tau vp.R vp.eps
  hH_ne := S.globalH_ne
  hF_sub_J := S.globalF_sub_globalJ vp.tau vp.R vp.eps
  hF_slopes := by
    intro r hr
    simp only [globalF, Fpieces, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨i, _, p, hp, rfl⟩ := hr
    have h := S.local_slopes vp.tau i p (List.mem_append_left _ hp)
    exact ⟨h.1, h.2.1⟩
  hJ_slopes := by
    intro r hr
    simp only [globalJ, List.mem_append] at hr
    rcases hr with (hrF | hrE) | hrB
    · simp only [globalF, Fpieces, List.mem_flatMap, List.mem_map] at hrF
      obtain ⟨i, _, p, hp, rfl⟩ := hrF
      have h := S.local_slopes vp.tau i p (List.mem_append_left _ hp)
      exact ⟨h.1, h.2.1⟩
    · simp only [JextraPieces, List.mem_flatMap, List.mem_map] at hrE
      obtain ⟨i, _, p, hp, rfl⟩ := hrE
      have h := S.local_slopes vp.tau i p (List.mem_append_right _ hp)
      exact ⟨h.1, h.2.1⟩
    · simp only [allBoxComps, List.mem_flatMap] at hrB
      obtain ⟨i, _, f, hf, hb⟩ := hrB
      exact vp.hbox_slopes i f hf r hb
  hH_slopes := S.globalH_slopes
  hP_ge := globalP_ge_one vp.R
  hbound := by
    intro p hp
    have hbox : ∃ i : Fin (N + 1), inBox (cval N i.1 : ℝ) (vp.R : ℝ) p :=
      equality_subset_boxes vp.heps_pos (S.Fpieces vp.tau)
        (S.globalF vp.tau) (S.globalJ vp.tau vp.R vp.eps)
        (S.globalF_ne vp.tau) (S.globalJ_ne vp.tau vp.R vp.eps)
        (fun r hr => by
          simp only [globalF, List.mem_flatMap] at hr
          obtain ⟨i, _, hri⟩ := hr; exact ⟨i, hri⟩)
        (fun i r hr B hB => by
          simp only [globalJ, allBoxComps, List.mem_append, List.mem_flatMap]
          right; exact ⟨i, List.mem_finRange i, r, hr, hB⟩)
        hp
    obtain ⟨i, hi1, hi2⟩ := hbox
    have hP : |cval N i.1| + vp.R ≤ globalP N vp.R := abs_cval_add_R_le_globalP vp.R i
    have hPr : |(cval N i.1 : ℝ)| + (vp.R : ℝ) ≤ (globalP N vp.R : ℝ) := by exact_mod_cast hP
    constructor
    · have := abs_sub_abs_le_abs_sub p.1 (cval N i.1 : ℝ)
      linarith
    · have := abs_sub_abs_le_abs_sub p.2 (cval N i.1 : ℝ)
      linarith

/-! ### 5. Derived box uniqueness, local evaluation, and phase-successor theorem -/

lemma boxes_disjoint (vp : S.ValidClockParams) {i j : Fin (N + 1)} {p : ℝ × ℝ}
    (hi : inBox (cval N i.1 : ℝ) (vp.R : ℝ) p)
    (hj : inBox (cval N j.1 : ℝ) (vp.R : ℝ) p) :
    i = j := by
  by_contra hne
  have hsep : (minSep N : ℝ) ≤ |(cval N i.1 : ℝ) - (cval N j.1 : ℝ)| := by
    exact_mod_cast minSep_le hne
  have hR : (vp.R : ℝ) < (minSep N : ℝ) / 3 := by
    have : ((vp.R : ℚ) : ℝ) < ((minSep N / 3 : ℚ) : ℝ) := by exact_mod_cast vp.hR_sep
    simpa using this
  have hmin_pos : (0 : ℝ) < (minSep N : ℝ) := by exact_mod_cast minSep_pos S.hN_ge
  have htri : |(cval N i.1 : ℝ) - (cval N j.1 : ℝ)| ≤
      |p.1 - (cval N i.1 : ℝ)| + |p.1 - (cval N j.1 : ℝ)| := by
    calc |(cval N i.1 : ℝ) - (cval N j.1 : ℝ)|
        = |((cval N i.1 : ℝ) - p.1) + (p.1 - (cval N j.1 : ℝ))| := by ring_nf
      _ ≤ |(cval N i.1 : ℝ) - p.1| + |p.1 - (cval N j.1 : ℝ)| := abs_add_le _ _
      _ = |p.1 - (cval N i.1 : ℝ)| + |p.1 - (cval N j.1 : ℝ)| := by rw [abs_sub_comm]
  linarith [hi.1, hj.1]

/-- On `box_j`, the global `F` equals the local phase `F_j`. -/
lemma evalF_eq_local (vp : S.ValidClockParams) {j : Fin (N + 1)} {p : ℝ × ℝ}
    (hp : inBox (cval N j.1 : ℝ) (vp.R : ℝ) p) :
    (S.toGuardedSystem vp).evalF p =
    listMax (fun r => r.eval p) (S.Fpieces vp.tau j) (S.Fpieces_ne vp.tau j) := by
  apply le_antisymm
  · apply (listMax_le_iff _ _).2
    intro g hg
    simp only [toGuardedSystem, globalF, List.mem_flatMap] at hg
    obtain ⟨i, _, hgi⟩ := hg
    by_cases hij : i = j
    · subst hij; exact le_listMax _ (S.Fpieces_ne vp.tau i) hgi
    · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil (S.Fpieces vp.tau j) (S.Fpieces_ne vp.tau j)
      have hlt := vp.hsep_F j f hf i hij g (by simp [Jpieces, hgi]) p hp
      exact hlt.le.trans (le_listMax _ (S.Fpieces_ne vp.tau j) hf)
  · apply (listMax_le_iff _ _).2
    intro f hf
    exact le_listMax _ _ (by simp only [toGuardedSystem, globalF, List.mem_flatMap]; exact ⟨j, List.mem_finRange j, hf⟩)

/-- On `box_j`, the global `J` equals the local phase `J_j = F_j ++ Jextra_j`. -/
lemma evalJ_eq_local (vp : S.ValidClockParams) {j : Fin (N + 1)} {p : ℝ × ℝ}
    (hp : inBox (cval N j.1 : ℝ) (vp.R : ℝ) p) :
    (S.toGuardedSystem vp).evalJ p =
    listMax (fun r => r.eval p) (S.Jpieces vp.tau j) (S.Jpieces_ne vp.tau j) := by
  obtain ⟨f0, hf0⟩ := List.exists_mem_of_ne_nil (S.Fpieces vp.tau j) (S.Fpieces_ne vp.tau j)
  apply le_antisymm
  · apply (listMax_le_iff _ _).2
    intro g hg
    simp only [toGuardedSystem, globalJ, List.mem_append] at hg
    rcases hg with (hgF | hgE) | hgB
    · simp only [globalF, List.mem_flatMap] at hgF
      obtain ⟨i, _, hgi⟩ := hgF
      by_cases hij : i = j
      · subst hij; exact le_listMax _ (S.Jpieces_ne vp.tau i) (by simp [Jpieces, hgi])
      · have hlt := vp.hsep_F j f0 hf0 i hij g (by simp [Jpieces, hgi]) p hp
        exact hlt.le.trans (le_listMax _ (S.Jpieces_ne vp.tau j) (by simp [Jpieces, hf0]))
    · simp only [List.mem_flatMap] at hgE
      obtain ⟨i, _, hgi⟩ := hgE
      by_cases hij : i = j
      · subst hij; exact le_listMax _ (S.Jpieces_ne vp.tau i) (by simp [Jpieces, hgi])
      · have hlt := vp.hsep_F j f0 hf0 i hij g (by simp [Jpieces, hgi]) p hp
        exact hlt.le.trans (le_listMax _ (S.Jpieces_ne vp.tau j) (by simp [Jpieces, hf0]))
    · simp only [allBoxComps, List.mem_flatMap] at hgB
      obtain ⟨i, _, fr, hfr, hgb⟩ := hgB
      by_cases hij : i = j
      · subst hij
        have hle := (boxComps4_le_iff vp.heps_pos p).2 hp g hgb
        exact hle.trans (le_listMax _ (S.Jpieces_ne vp.tau i) (by simp [Jpieces, hfr]))
      · have hmem : g ∈ S.Jpieces vp.tau i ++
            (S.Fpieces vp.tau i).flatMap (fun fr => boxComps4 fr (cval N i.1) vp.R vp.eps) := by
          simp only [List.mem_append, List.mem_flatMap]; right; exact ⟨fr, hfr, hgb⟩
        have hlt := vp.hsep_F j f0 hf0 i hij g hmem p hp
        exact hlt.le.trans (le_listMax _ (S.Jpieces_ne vp.tau j) (by simp [Jpieces, hf0]))
  · apply (listMax_le_iff _ _).2
    intro g hg
    simp only [Jpieces, List.mem_append] at hg
    rcases hg with hgF | hgE
    · exact le_listMax _ _ (by
        simp only [toGuardedSystem, globalJ, globalF, List.mem_append, List.mem_flatMap]
        left; left; exact ⟨j, List.mem_finRange j, hgF⟩)
    · exact le_listMax _ _ (by
        simp only [toGuardedSystem, globalJ, List.mem_append, List.mem_flatMap]
        left; right; exact ⟨j, List.mem_finRange j, hgE⟩)

/-- On `box_j`, for `t = evalF p`, global `H(p.2, t)` equals `H_j(p.2, t)`. -/
lemma evalH_eq_local (vp : S.ValidClockParams) {j : Fin (N + 1)} {p : ℝ × ℝ}
    (hp : inBox (cval N j.1 : ℝ) (vp.R : ℝ) p) :
    (S.toGuardedSystem vp).evalH (p.2, (S.toGuardedSystem vp).evalF p) =
    (S.Hpiece j).eval (p.2, (S.toGuardedSystem vp).evalF p) := by
  rw [S.evalF_eq_local vp hp]
  obtain ⟨f, hf, hfeq⟩ := exists_eq_listMax (fun r : Aff2 => r.eval p) (S.Fpieces_ne vp.tau j)
  rw [← hfeq]
  apply le_antisymm
  · apply (listMax_le_iff _ _).2
    intro h hh
    simp only [toGuardedSystem, globalH, List.mem_map] at hh
    obtain ⟨i, _, rfl⟩ := hh
    by_cases hij : i = j
    · subst hij; rfl
    · exact (vp.hsep_H j f hf i hij p hp).le
  · exact le_listMax _ _ (by simp only [toGuardedSystem, globalH, List.mem_map]; exact ⟨j, List.mem_finRange j, rfl⟩)

/-- Every guard-satisfying point lies in a unique phase box. -/
theorem exists_unique_box_of_D (vp : S.ValidClockParams) {p : ℝ × ℝ}
    (hD : (S.toGuardedSystem vp).D p) :
    ∃! j : Fin (N + 1), inBox (cval N j.1 : ℝ) (vp.R : ℝ) p := by
  have hbox : ∃ j : Fin (N + 1), inBox (cval N j.1 : ℝ) (vp.R : ℝ) p :=
    equality_subset_boxes vp.heps_pos (S.Fpieces vp.tau)
      (S.globalF vp.tau) (S.globalJ vp.tau vp.R vp.eps)
      (S.globalF_ne vp.tau) (S.globalJ_ne vp.tau vp.R vp.eps)
      (fun r hr => by
        simp only [globalF, List.mem_flatMap] at hr
        obtain ⟨i, _, hri⟩ := hr; exact ⟨i, hri⟩)
      (fun i r hr B hB => by
        simp only [globalJ, allBoxComps, List.mem_append, List.mem_flatMap]
        right; exact ⟨i, List.mem_finRange i, r, hr, hB⟩)
      hD
  obtain ⟨j, hj⟩ := hbox
  exact ⟨j, hj, fun k hk => S.boxes_disjoint vp hk hj⟩

/-- **Phase-successor theorem**: if `p ∈ box_j` and `U p` satisfies the guard, then
    `U p` lies in `box_{(j + 1) mod (N + 1)}` (forced by first coordinate alone). -/
theorem phase_successor (vp : S.ValidClockParams) {j : Fin (N + 1)} {p : ℝ × ℝ}
    (hp : inBox (cval N j.1 : ℝ) (vp.R : ℝ) p)
    (hDU : (S.toGuardedSystem vp).D ((S.toGuardedSystem vp).U p)) :
    inBox (cval N (nextPhase N j).1 : ℝ) (vp.R : ℝ) ((S.toGuardedSystem vp).U p) := by
  obtain ⟨k, hk, _⟩ := S.exists_unique_box_of_D vp hDU
  have hF_loc := S.evalF_eq_local vp hp
  obtain ⟨f, hf, hfeq⟩ := exists_eq_listMax (fun r : Aff2 => r.eval p) (S.Fpieces_ne vp.tau j)
  have ht : ((S.toGuardedSystem vp).U p).1 = f.eval p := by
    change (S.toGuardedSystem vp).evalF p = f.eval p
    rw [hF_loc, ← hfeq]
  have hnear : |f.eval p - (cval N (j.1 + 1) : ℝ)| < (minSep N : ℝ) / 3 :=
    vp.hnext_box j f hf p hp
  have hR : (vp.R : ℝ) < (minSep N : ℝ) / 3 := by
    have : ((vp.R : ℚ) : ℝ) < ((minSep N / 3 : ℚ) : ℝ) := by exact_mod_cast vp.hR_sep
    simpa using this
  have hkeq : k = nextPhase N j := by
    by_contra hne
    have hsep : (minSep N : ℝ) ≤ |(cval N k.1 : ℝ) - (cval N (nextPhase N j).1 : ℝ)| := by
      exact_mod_cast minSep_le hne
    rw [cval_nextPhase j] at hsep
    have hmin_pos : (0 : ℝ) < (minSep N : ℝ) := by exact_mod_cast minSep_pos S.hN_ge
    have htri : |(cval N k.1 : ℝ) - (cval N (j.1 + 1) : ℝ)| ≤
        |f.eval p - (cval N k.1 : ℝ)| + |f.eval p - (cval N (j.1 + 1) : ℝ)| := by
      calc |(cval N k.1 : ℝ) - (cval N (j.1 + 1) : ℝ)|
          = |((cval N k.1 : ℝ) - f.eval p) + (f.eval p - (cval N (j.1 + 1) : ℝ))| := by ring_nf
        _ ≤ |(cval N k.1 : ℝ) - f.eval p| + |f.eval p - (cval N (j.1 + 1) : ℝ)| := abs_add_le _ _
        _ = |f.eval p - (cval N k.1 : ℝ)| + |f.eval p - (cval N (j.1 + 1) : ℝ)| := by rw [abs_sub_comm]
    have hk1 : |f.eval p - (cval N k.1 : ℝ)| ≤ (vp.R : ℝ) := by
      rw [← ht]; exact hk.1
    linarith
  rwa [← hkeq]

/-! ### 6. Normalized coordinates and exact survival ↔ cyclic execution -/

/-- Map from global planar coordinates `(y, z)` to normalized phase-`i` coordinates `(q, r)`. -/
noncomputable def toNorm (N : ℕ) (tau : ℚ) (i : Fin (N + 1)) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - p.2) / (Bval N tau i.1 : ℝ), (p.2 - (cval N i.1 : ℝ)) / (Bval N tau i.1 : ℝ))

/-- Inverse map from normalized phase-`i` coordinates `(q, r)` to global `(y, z)`. -/
def fromNorm (N : ℕ) (tau : ℚ) (i : Fin (N + 1)) (qr : ℝ × ℝ) : ℝ × ℝ :=
  ((cval N i.1 : ℝ) + (Bval N tau i.1 : ℝ) * (qr.2 + qr.1),
   (cval N i.1 : ℝ) + (Bval N tau i.1 : ℝ) * qr.2)

lemma toNorm_fromNorm (hN : 10 ≤ N) (heven : Even N) {tau : ℚ} (htau : 0 < tau)
    (i : Fin (N + 1)) (qr : ℝ × ℝ) :
    toNorm N tau i (fromNorm N tau i qr) = qr := by
  have hB : (Bval N tau i.1 : ℝ) ≠ 0 := by exact_mod_cast Bval_ne_zero hN heven htau i.1 (by omega)
  simp only [toNorm, fromNorm]
  ext <;> (field_simp [hB]; ring)

lemma fromNorm_toNorm (hN : 10 ≤ N) (heven : Even N) {tau : ℚ} (htau : 0 < tau)
    (i : Fin (N + 1)) (p : ℝ × ℝ) :
    fromNorm N tau i (toNorm N tau i p) = p := by
  have hB : (Bval N tau i.1 : ℝ) ≠ 0 := by exact_mod_cast Bval_ne_zero hN heven htau i.1 (by omega)
  simp only [toNorm, fromNorm]
  ext <;> (field_simp [hB]; ring)

lemma inBox_fromNorm_iff {tau R : ℚ} (i : Fin (N + 1)) (qr : ℝ × ℝ) :
    inBox (cval N i.1 : ℝ) (R : ℝ) (fromNorm N tau i qr) ↔
    |(Bval N tau i.1 : ℝ) * (qr.2 + qr.1)| ≤ (R : ℝ) ∧
    |(Bval N tau i.1 : ℝ) * qr.2| ≤ (R : ℝ) := by
  simp [inBox, fromNorm]

/-- Local normalized `Q_i(q, r)` evaluation with convexity sign matching `B_{i+1}`! -/
noncomputable def evalPhaseF (tau : ℚ) (i : Fin (N + 1)) (qr : ℝ × ℝ) : ℝ :=
  if 0 < Bval N tau (i.1 + 1) then
    listMax (fun p => (p.l : ℝ) * qr.1 + (p.k : ℝ) * qr.2 + (p.h : ℝ))
      (S.phases i).Qlist (S.phases i).hQ_ne
  else
    listMin (fun p => (p.l : ℝ) * qr.1 + (p.k : ℝ) * qr.2 + (p.h : ℝ))
      (S.phases i).Qlist (S.phases i).hQ_ne

/-- Local normalized `J_i(q, r)` evaluation (max over `Qlist ++ Jextra` when `B_{i+1} > 0`,
    min when `B_{i+1} < 0` — matching `clock.md`!). -/
noncomputable def evalPhaseJ (tau : ℚ) (i : Fin (N + 1)) (qr : ℝ × ℝ) : ℝ :=
  let allQ := (S.phases i).Qlist ++ (S.phases i).Jextra
  have hallQ : allQ ≠ [] := by simp [allQ, (S.phases i).hQ_ne]
  if 0 < Bval N tau (i.1 + 1) then
    listMax (fun p => (p.l : ℝ) * qr.1 + (p.k : ℝ) * qr.2 + (p.h : ℝ)) allQ hallQ
  else
    listMin (fun p => (p.l : ℝ) * qr.1 + (p.k : ℝ) * qr.2 + (p.h : ℝ)) allQ hallQ

/-- Exact normalized formula for `max_{localFPiece}` for EITHER sign of `B_{i+1}`! -/
lemma listMax_localFPiece_signed {tau : ℚ} (htau : 0 < tau) (i : Fin (N + 1))
    (qs : List QPiece) (hqs : qs ≠ []) (qr : ℝ × ℝ) :
    listMax (fun r => r.eval (fromNorm N tau i qr))
      (qs.map (localFPiece N tau i.1 (S.phases i).β)) (by simpa using hqs) =
    (cval N (i.1 + 1) : ℝ) + (Bval N tau (i.1 + 1) : ℝ) *
      (qr.2 + (1 - ((S.phases i).β : ℝ)) *
        (if 0 < Bval N tau (i.1 + 1) then
          listMax (fun p => (p.l : ℝ) * qr.1 + (p.k : ℝ) * qr.2 + (p.h : ℝ)) qs hqs
        else
          listMin (fun p => (p.l : ℝ) * qr.1 + (p.k : ℝ) * qr.2 + (p.h : ℝ)) qs hqs)) := by
  have hB1 : (Bval N tau (i.1 + 1) : ℝ) = (Dval N i.1 : ℝ) * (Bval N tau i.1 : ℝ) := by simp [Bval]
  have hpiece : ∀ p : QPiece, (localFPiece N tau i.1 (S.phases i).β p).eval (fromNorm N tau i qr) =
      (cval N (i.1 + 1) : ℝ) + (Bval N tau (i.1 + 1) : ℝ) *
        (qr.2 + (1 - ((S.phases i).β : ℝ)) * ((p.l : ℝ) * qr.1 + (p.k : ℝ) * qr.2 + (p.h : ℝ))) := by
    intro p
    simp only [localFPiece, fromNorm, Aff2.eval]
    push_cast; rw [hB1]; ring
  have h1β : 0 < 1 - ((S.phases i).β : ℝ) := by
    have : (((S.phases i).β : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast (S.hadm i).2.1
    linarith
  have hB1_ne : Bval N tau (i.1 + 1) ≠ 0 := Bval_ne_zero S.hN_ge S.hN_even htau (i.1 + 1) (by omega)
  by_cases hpos : 0 < Bval N tau (i.1 + 1)
  · have hposR : (0 : ℝ) < (Bval N tau (i.1 + 1) : ℝ) := by exact_mod_cast hpos
    simp only [hpos, ↓reduceIte]
    apply le_antisymm
    · apply (listMax_le_iff _ _).2
      intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      rw [hpiece p]
      have hle := le_listMax (fun p : QPiece => (p.l : ℝ) * qr.1 + (p.k : ℝ) * qr.2 + (p.h : ℝ)) hqs hp
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle h1β.le) hposR.le
      linarith
    · obtain ⟨p, hp, hpeq⟩ := exists_eq_listMax
        (fun p : QPiece => (p.l : ℝ) * qr.1 + (p.k : ℝ) * qr.2 + (p.h : ℝ)) hqs
      rw [← hpeq, ← hpiece p]
      exact le_listMax _ _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  · have hnegR : (Bval N tau (i.1 + 1) : ℝ) < 0 := by
      have : Bval N tau (i.1 + 1) < 0 := lt_of_le_of_ne (not_lt.1 hpos) hB1_ne
      exact_mod_cast this
    simp only [hpos, ↓reduceIte]
    apply le_antisymm
    · apply (listMax_le_iff _ _).2
      intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      rw [hpiece p]
      have hle := listMin_le (fun p : QPiece => (p.l : ℝ) * qr.1 + (p.k : ℝ) * qr.2 + (p.h : ℝ)) hqs hp
      have hmul := mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hle h1β.le) hnegR.le
      linarith
    · obtain ⟨p, hp, hpeq⟩ := exists_eq_listMin
        (fun p : QPiece => (p.l : ℝ) * qr.1 + (p.k : ℝ) * qr.2 + (p.h : ℝ)) hqs
      rw [← hpeq, ← hpiece p]
      exact le_listMax _ _ (List.mem_map.2 ⟨p, hp, rfl⟩)

/-- Exact local normalized guard & step equivalence on `box_i`! -/
theorem local_step_on_box (vp : S.ValidClockParams) {i : Fin (N + 1)} {p : ℝ × ℝ}
    (hp : inBox (cval N i.1 : ℝ) (vp.R : ℝ) p) :
    let qr := toNorm N vp.tau i p
    ((S.toGuardedSystem vp).D p ↔ S.evalPhaseJ vp.tau i qr = S.evalPhaseF vp.tau i qr) ∧
    toNorm N vp.tau (nextPhase N i) ((S.toGuardedSystem vp).U p) =
      (S.evalPhaseF vp.tau i qr, qr.2 - ((S.phases i).β : ℝ) * S.evalPhaseF vp.tau i qr) := by
  dsimp only
  let qr := toNorm N vp.tau i p
  have hp_eq : p = fromNorm N vp.tau i qr := (fromNorm_toNorm S.hN_ge S.hN_even vp.htau_pos i p).symm
  have hB1_ne : (Bval N vp.tau (i.1 + 1) : ℝ) ≠ 0 := by
    exact_mod_cast Bval_ne_zero S.hN_ge S.hN_even vp.htau_pos (i.1 + 1) (by omega)
  have h1β : 1 - ((S.phases i).β : ℝ) ≠ 0 := by
    have : (((S.phases i).β : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast (S.hadm i).2.1
    linarith
  have hF_eq : (S.toGuardedSystem vp).evalF p =
      (cval N (i.1 + 1) : ℝ) + (Bval N vp.tau (i.1 + 1) : ℝ) *
        (qr.2 + (1 - ((S.phases i).β : ℝ)) * S.evalPhaseF vp.tau i qr) := by
    rw [S.evalF_eq_local vp hp, hp_eq]
    exact S.listMax_localFPiece_signed vp.htau_pos i (S.phases i).Qlist (S.phases i).hQ_ne qr
  have hJ_eq : (S.toGuardedSystem vp).evalJ p =
      (cval N (i.1 + 1) : ℝ) + (Bval N vp.tau (i.1 + 1) : ℝ) *
        (qr.2 + (1 - ((S.phases i).β : ℝ)) * S.evalPhaseJ vp.tau i qr) := by
    rw [S.evalJ_eq_local vp hp, hp_eq]
    have hmap : S.Jpieces vp.tau i =
        ((S.phases i).Qlist ++ (S.phases i).Jextra).map (localFPiece N vp.tau i.1 (S.phases i).β) := by
      simp [Jpieces, Fpieces, JextraPieces, List.map_append]
    simpa [hmap, evalPhaseJ] using
      S.listMax_localFPiece_signed vp.htau_pos i
        ((S.phases i).Qlist ++ (S.phases i).Jextra) (by simp [(S.phases i).hQ_ne]) qr
  constructor
  · change (S.toGuardedSystem vp).evalJ p = (S.toGuardedSystem vp).evalF p ↔ _
    rw [hJ_eq, hF_eq]
    constructor
    · intro h
      have hmul : (Bval N vp.tau (i.1 + 1) : ℝ) * ((1 - ((S.phases i).β : ℝ)) *
          (S.evalPhaseJ vp.tau i qr - S.evalPhaseF vp.tau i qr)) = 0 := by linarith
      have hzero := (mul_eq_zero.1 hmul).resolve_left hB1_ne
      have hdiff := (mul_eq_zero.1 hzero).resolve_left h1β
      linarith
    · intro h; rw [h]
  · have hH_eq : (S.toGuardedSystem vp).evalH (p.2, (S.toGuardedSystem vp).evalF p) =
        (S.Hpiece i).eval (p.2, (S.toGuardedSystem vp).evalF p) :=
      S.evalH_eq_local vp hp
    have hz_eq : p.2 = (cval N i.1 : ℝ) + (Bval N vp.tau i.1 : ℝ) * qr.2 := by
      have := congrArg Prod.snd hp_eq; simpa [fromNorm] using this
    have hB1 : (Bval N vp.tau (i.1 + 1) : ℝ) = (Dval N i.1 : ℝ) * (Bval N vp.tau i.1 : ℝ) := by
      simp [Bval]
    have hB_next : (Bval N vp.tau (nextPhase N i).1 : ℝ) = (Bval N vp.tau (i.1 + 1) : ℝ) := by
      exact_mod_cast Bval_nextPhase S.hN_ge S.hN_even i
    have hc_next : (cval N (nextPhase N i).1 : ℝ) = (cval N (i.1 + 1) : ℝ) := by
      exact_mod_cast cval_nextPhase i
    have hHval : (S.Hpiece i).eval (p.2, (S.toGuardedSystem vp).evalF p) =
        (cval N (i.1 + 1) : ℝ) + (Bval N vp.tau (i.1 + 1) : ℝ) *
          (qr.2 - ((S.phases i).β : ℝ) * S.evalPhaseF vp.tau i qr) := by
      rw [hF_eq, hz_eq]
      simp only [Hpiece, localHPiece, Aff2.eval]
      push_cast; rw [hB1]
      field_simp [h1β]
      ring
    have hHval' : (S.Hpiece i).eval (p.2, (S.toGuardedSystem vp).evalF p) =
        (cval N (i.1 + 1) : ℝ) + (Bval N vp.tau (i.1 + 1) : ℝ) *
          (qr.2 - ((S.phases i).β : ℝ) * S.evalPhaseF vp.tau i qr) := hHval
    change toNorm N vp.tau (nextPhase N i)
        ((S.toGuardedSystem vp).evalF p, (S.toGuardedSystem vp).evalH (p.2, (S.toGuardedSystem vp).evalF p)) = _
    rw [hH_eq, hHval', hF_eq]
    generalize S.evalPhaseF vp.tau i qr = Qv
    unfold toNorm
    dsimp only
    rw [hB_next, hc_next]
    have hBi_ne : (Bval N vp.tau i.1 : ℝ) ≠ 0 := by
      exact_mod_cast Bval_ne_zero S.hN_ge S.hN_even vp.htau_pos i.1 (by omega)
    ext
    · field_simp [hB1_ne]; ring
    · rw [hz_eq]; field_simp [hB1_ne, hBi_ne]; ring

/-- One normalized cyclic step starting at phase `i`. -/
noncomputable def normStep (tau : ℚ) (i : Fin (N + 1)) (qr : ℝ × ℝ) : ℝ × ℝ :=
  (S.evalPhaseF tau i qr, qr.2 - ((S.phases i).β : ℝ) * S.evalPhaseF tau i qr)

lemma evalPhaseF_eq_one {tau : ℚ} (htau : 0 < tau) (i : Fin (N + 1)) (qr : ℝ × ℝ) :
    S.evalPhaseF tau i qr = S.evalPhaseF 1 i qr := by
  simp only [evalPhaseF, Bval_pos_iff_one htau]

lemma evalPhaseJ_eq_one {tau : ℚ} (htau : 0 < tau) (i : Fin (N + 1)) (qr : ℝ × ℝ) :
    S.evalPhaseJ tau i qr = S.evalPhaseJ 1 i qr := by
  simp only [evalPhaseJ, Bval_pos_iff_one htau]

lemma normStep_eq_one {tau : ℚ} (htau : 0 < tau) (i : Fin (N + 1)) (qr : ℝ × ℝ) :
    S.normStep tau i qr = S.normStep 1 i qr := by
  simp only [normStep, S.evalPhaseF_eq_one htau]

/-- Scale-free (`τ = 1`) normalized cyclic execution starting at phase `0`,
    with no box-fit condition. -/
def HasCyclicRun : Prop :=
  ∃ seq : ℕ → ℝ × ℝ,
    ∀ t : ℕ,
      let i : Fin (N + 1) := ⟨t % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
      S.evalPhaseJ 1 i (seq t) = S.evalPhaseF 1 i (seq t) ∧
      seq (t + 1) = S.normStep 1 i (seq t)

/-- Normalized execution starting at phase `0`, passing every local guard and staying in boxes. -/
def HasBoundedCyclicRun (vp : S.ValidClockParams) : Prop :=
  ∃ seq : ℕ → ℝ × ℝ,
    ∀ t : ℕ,
      let i : Fin (N + 1) := ⟨t % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
      S.evalPhaseJ vp.tau i (seq t) = S.evalPhaseF vp.tau i (seq t) ∧
      seq (t + 1) = S.normStep vp.tau i (seq t) ∧
      |(Bval N vp.tau i.1 : ℝ) * ((seq t).2 + (seq t).1)| ≤ (vp.R : ℝ) ∧
      |(Bval N vp.tau i.1 : ℝ) * (seq t).2| ≤ (vp.R : ℝ)

/-- **Exact survival equivalence** (including arbitrary nonzero starting phase):
    the constructed `GuardedSystem` has an infinite survivor iff there is an infinite
    bounded normalized cyclic execution starting at phase `0`. -/
theorem hasSurvivor_iff_hasBoundedCyclicRun (vp : S.ValidClockParams) :
    (∃ a : ℝ × ℝ, ∀ t : ℕ, (S.toGuardedSystem vp).D ((S.toGuardedSystem vp).U^[t] a)) ↔
    S.HasBoundedCyclicRun vp := by
  let G := S.toGuardedSystem vp
  let ph : ℕ → Fin (N + 1) := fun t => ⟨t % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
  have hph_succ : ∀ t : ℕ, ph (t + 1) = nextPhase N (ph t) := by
    intro t
    ext
    simp [ph, nextPhase]
  constructor
  · rintro ⟨a, ha⟩
    -- Arbitrary starting phase i₀!
    obtain ⟨i₀, hi₀_box, _⟩ := S.exists_unique_box_of_D vp (ha 0)
    -- Advance by s = (N + 1 - i₀) % (N + 1) steps to land at phase 0.
    let s : ℕ := ((N + 1) - i₀.1) % (N + 1)
    have hbox_all : ∀ t : ℕ, inBox (cval N ((i₀.1 + t) % (N + 1)) : ℝ) (vp.R : ℝ) (G.U^[t] a) := by
      intro t
      induction t with
      | zero => simpa [Nat.mod_eq_of_lt i₀.2] using hi₀_box
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        have hstep := S.phase_successor vp (j := ⟨(i₀.1 + t) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩)
          ih (by have := ha (t + 1); rwa [Function.iterate_succ_apply'] at this)
        simpa [nextPhase, Nat.add_assoc] using hstep
    let a₀ := G.U^[s] a
    have ha₀_box : ∀ t : ℕ, inBox (cval N (ph t).1 : ℝ) (vp.R : ℝ) (G.U^[t] a₀) := by
      intro t
      have heq : G.U^[t] a₀ = G.U^[t + s] a := by
        simp only [a₀, ← Function.iterate_add_apply]
      rw [heq]
      have hidx : (i₀.1 + (t + s)) % (N + 1) = (ph t).1 := by
        simp only [ph, s]
        by_cases hi0 : i₀.1 = 0
        · simp [hi0]
        · have hs_eq : (N + 1 - i₀.1) % (N + 1) = N + 1 - i₀.1 :=
            Nat.mod_eq_of_lt (by omega)
          rw [hs_eq, show i₀.1 + (t + (N + 1 - i₀.1)) = t + (N + 1) by omega]
          exact Nat.add_mod_right t (N + 1)
      have := hbox_all (t + s)
      rwa [hidx] at this
    have ha₀_D : ∀ t : ℕ, G.D (G.U^[t] a₀) := by
      intro t
      simp only [a₀, ← Function.iterate_add_apply]
      exact ha (t + s)
    refine ⟨fun t => toNorm N vp.tau (ph t) (G.U^[t] a₀), fun t => ?_⟩
    have hloc := S.local_step_on_box vp (ha₀_box t)
    have hbox_n := (inBox_fromNorm_iff (N := N) (tau := vp.tau) (R := vp.R) (ph t)
      (toNorm N vp.tau (ph t) (G.U^[t] a₀))).1
      (by rw [fromNorm_toNorm S.hN_ge S.hN_even vp.htau_pos]; exact ha₀_box t)
    refine ⟨hloc.1.1 (ha₀_D t), ?_, hbox_n.1, hbox_n.2⟩
    have hsucc_eq : G.U^[t + 1] a₀ = G.U (G.U^[t] a₀) := Function.iterate_succ_apply' G.U t a₀
    dsimp only
    rw [hsucc_eq, hph_succ t]
    exact hloc.2
  · rintro ⟨seq, hseq⟩
    let i0 : Fin (N + 1) := ph 0
    refine ⟨fromNorm N vp.tau i0 (seq 0), ?_⟩
    have hiter : ∀ t : ℕ, G.U^[t] (fromNorm N vp.tau i0 (seq 0)) = fromNorm N vp.tau (ph t) (seq t) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih]
        obtain ⟨_, hnext, hb1, hb2⟩ := hseq t
        have hbox := (inBox_fromNorm_iff (N := N) (tau := vp.tau) (R := vp.R) (ph t) (seq t)).2 ⟨hb1, hb2⟩
        have hloc := S.local_step_on_box vp hbox
        have htn := toNorm_fromNorm S.hN_ge S.hN_even vp.htau_pos (ph t) (seq t)
        have hstep_eq : toNorm N vp.tau (nextPhase N (ph t)) (G.U (fromNorm N vp.tau (ph t) (seq t))) =
            S.normStep vp.tau (ph t) (seq t) := by
          rw [hloc.2, htn]; rfl
        rw [hph_succ t, hnext, ← hstep_eq, fromNorm_toNorm S.hN_ge S.hN_even vp.htau_pos]
    intro t
    rw [hiter t]
    obtain ⟨hguard, _, hb1, hb2⟩ := hseq t
    have hbox := (inBox_fromNorm_iff (N := N) (tau := vp.tau) (R := vp.R) (ph t) (seq t)).2 ⟨hb1, hb2⟩
    have hloc := S.local_step_on_box vp hbox
    rw [toNorm_fromNorm S.hN_ge S.hN_even vp.htau_pos] at hloc
    exact hloc.1.2 hguard

/-! ### 7. Existence of rational `ValidClockParams` from `ClockCore.strict_support` -/

/-- Strengthened existence: for any externally supplied nonnegative real bound `M`,
    all-pairs corner checks on `box_j` plus the finite smallness constraints
    `|B_i| * M ≤ R` give rational `(R, ε, τ)`. -/
theorem exists_validClockParams_with_bound (M : ℝ) (_hM : 0 ≤ M) :
    ∃ vp : S.ValidClockParams,
      ∀ i : Fin (N + 1), |(Bval N vp.tau i.1 : ℝ)| * M ≤ (vp.R : ℝ) := by
  have hmin_pos : 0 < minSep N := minSep_pos S.hN_ge
  -- Step 1: zero-tau separation at centers from `ClockCore.strict_support`
  have hF_sep0 : ∀ j i : Fin (N + 1), i ≠ j →
      ∀ f ∈ S.Fpieces 0 j, ∀ g ∈ S.Jpieces 0 i,
        g.eval ((cval N j.1 : ℝ), (cval N j.1 : ℝ)) < f.eval ((cval N j.1 : ℝ), (cval N j.1 : ℝ)) := by
    intro j i hne f hf g hg
    have hf_val : f.eval ((cval N j.1 : ℝ), (cval N j.1 : ℝ)) = (cval N (j.1 + 1) : ℝ) := by
      simp only [Fpieces, List.mem_map] at hf
      obtain ⟨p, _, rfl⟩ := hf
      have hB0 : ∀ k, Bval N 0 k = 0 := fun k => by induction k with
        | zero => rfl | succ k ih => simp [Bval, ih]
      simp only [localFPiece, Aff2.eval, hB0]; push_cast; ring
    rw [hf_val]
    simp only [Jpieces, Fpieces, JextraPieces, List.mem_append, List.mem_map] at hg
    have hg_mem : ∃ p ∈ (S.phases i).Qlist ++ (S.phases i).Jextra,
        localFPiece N 0 i.1 (S.phases i).β p = g := by
      rcases hg with ⟨p, hp, hpeq⟩ | ⟨p, hp, hpeq⟩
      · exact ⟨p, List.mem_append_left _ hp, hpeq⟩
      · exact ⟨p, List.mem_append_right _ hp, hpeq⟩
    obtain ⟨p, hp, rfl⟩ := hg_mem
    have hlo := S.local_slopes 0 i p hp
    exact localF_foreign_sep_zero_tau S.hN_ge S.hN_even (by omega) (by omega)
      (Fin.val_ne_of_ne hne).symm ⟨hlo.2.2.1, hlo.2.2.2.1, hlo.2.2.2.2⟩
  have hH_sep0 : ∀ j i : Fin (N + 1), i ≠ j →
      (S.Hpiece i).eval ((cval N j.1 : ℝ), (cval N (j.1 + 1) : ℝ)) <
      (S.Hpiece j).eval ((cval N j.1 : ℝ), (cval N (j.1 + 1) : ℝ)) := by
    intro j i hne
    have hHj : (S.Hpiece j).eval ((cval N j.1 : ℝ), (cval N (j.1 + 1) : ℝ)) = (cval N (j.1 + 1) : ℝ) := by
      simp only [Hpiece, localHPiece, Aff2.eval]; push_cast; ring
    rw [hHj]
    exact localH_foreign_sep S.hN_ge S.hN_even (by omega) (by omega)
      (Fin.val_ne_of_ne hne).symm (S.hadm i).2.1
  -- Helper: positive continuous function on ℝ stays positive on (0, δ)
  have hpos_near : ∀ (φ : ℝ → ℝ), ContinuousAt φ 0 → 0 < φ 0 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℚ, 0 < x → (x : ℝ) < δ → 0 < φ x := by
    intro φ hc h0
    have hev := hc.eventually (Ioi_mem_nhds h0)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, h⟩ := hev
    refine ⟨δ, hδ, fun x hx hlt => h ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by exact_mod_cast hx)]; exact hlt
  have hpick_rat : ∀ (δ : ℝ), 0 < δ → ∃ q : ℚ, 0 < q ∧ (q : ℝ) < δ := by
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    refine ⟨1 / (n + 1 : ℚ), by positivity, ?_⟩
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have : 1 / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ hn1]; linarith [(div_lt_iff₀ hδ).1 hn]
    simpa using this
  -- Helper: finite conjunction of `∃ δ > 0` conditions (using top-level `hfin_ev`)
  -- Step 2: choose `R > 0` small enough for items 1, 2, 3 at `τ = 0, ε = 0` on all 4 corners!
  let corners : List (ℚ × ℚ) := [(-1, -1), (-1, 1), (1, -1), (1, 1)]
  have hR_pair : ∀ (δ₁ δ₂ : ℝ), 0 < δ₁ → 0 < δ₂ → 0 < min δ₁ δ₂ := fun _ _ => lt_min
  let allIdx := List.finRange (N + 1)
  have hR_item1 : ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℚ, 0 < R → (R : ℝ) < δ →
      ∀ j : Fin (N + 1), ∀ f ∈ S.Fpieces 0 j,
      ∀ i : Fin (N + 1), i ≠ j → ∀ g ∈ S.Jpieces 0 i,
      ∀ p : ℝ × ℝ, inBox (cval N j.1 : ℝ) (R : ℝ) p → g.eval p < f.eval p := by
    have hev : ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℚ, 0 < R → (R : ℝ) < δ →
        ∀ j ∈ allIdx, ∀ f ∈ S.Fpieces 0 j, ∀ i ∈ allIdx, ∀ g ∈ S.Jpieces 0 i, ∀ sc ∈ corners,
          i ≠ j → g.eval ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ)) <
                  f.eval ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ)) := by
      apply hfin_ev; intro j _
      apply hfin_ev; intro f hf
      apply hfin_ev; intro i _
      apply hfin_ev; intro g hg
      apply hfin_ev; intro sc _
      by_cases hij : i = j
      · exact ⟨1, by norm_num, fun _ _ _ h => absurd hij h⟩
      · let φ : ℝ → ℝ := fun x =>
          f.eval ((cval N j.1 : ℝ) + (sc.1 : ℝ) * x, (cval N j.1 : ℝ) + (sc.2 : ℝ) * x) -
          g.eval ((cval N j.1 : ℝ) + (sc.1 : ℝ) * x, (cval N j.1 : ℝ) + (sc.2 : ℝ) * x)
        have hcφ : ContinuousAt φ 0 := by
          unfold φ Aff2.eval
          refine ((continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).add
            (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))) |>.add continuousAt_const).sub
            ((continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).add
            (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))) |>.add continuousAt_const)
        have h0φ : 0 < φ 0 := by
          simpa [φ] using sub_pos.2 (hF_sep0 j i hij f hf g hg)
        obtain ⟨δ, hδ, hs⟩ := hpos_near φ hcφ h0φ
        exact ⟨δ, hδ, fun R hRp hlt _ => sub_pos.1 (hs R hRp hlt)⟩
    obtain ⟨δ, hδ, h⟩ := hev
    refine ⟨δ, hδ, fun R hRp hlt j f hf i hij g hg p hp => ?_⟩
    apply aff2_pos_on_box_of_corners (by exact_mod_cast hRp) f g _ hp
    intro sy hsy sz hsz
    rcases hsy with rfl | rfl <;> rcases hsz with rfl | rfl
    · simpa using h R hRp hlt j (List.mem_finRange j) f hf i (List.mem_finRange i) g hg (-1, -1) (by simp [corners]) hij
    · simpa using h R hRp hlt j (List.mem_finRange j) f hf i (List.mem_finRange i) g hg (-1, 1) (by simp [corners]) hij
    · simpa using h R hRp hlt j (List.mem_finRange j) f hf i (List.mem_finRange i) g hg (1, -1) (by simp [corners]) hij
    · simpa using h R hRp hlt j (List.mem_finRange j) f hf i (List.mem_finRange i) g hg (1, 1) (by simp [corners]) hij
  have hR_item2 : ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℚ, 0 < R → (R : ℝ) < δ →
      ∀ j : Fin (N + 1), ∀ f ∈ S.Fpieces 0 j,
      ∀ i : Fin (N + 1), i ≠ j →
      ∀ p : ℝ × ℝ, inBox (cval N j.1 : ℝ) (R : ℝ) p →
        (S.Hpiece i).eval (p.2, f.eval p) < (S.Hpiece j).eval (p.2, f.eval p) := by
    have hev : ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℚ, 0 < R → (R : ℝ) < δ →
        ∀ j ∈ allIdx, ∀ f ∈ S.Fpieces 0 j, ∀ i ∈ allIdx, ∀ sc ∈ corners,
          i ≠ j →
            let p : ℝ × ℝ := ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ))
            (S.Hpiece i).eval (p.2, f.eval p) < (S.Hpiece j).eval (p.2, f.eval p) := by
      apply hfin_ev; intro j _
      apply hfin_ev; intro f hf
      apply hfin_ev; intro i _
      apply hfin_ev; intro sc _
      by_cases hij : i = j
      · exact ⟨1, by norm_num, fun _ _ _ h => absurd hij h⟩
      · let pf : ℝ → ℝ × ℝ := fun x => ((cval N j.1 : ℝ) + (sc.1 : ℝ) * x, (cval N j.1 : ℝ) + (sc.2 : ℝ) * x)
        let φ : ℝ → ℝ := fun x =>
          (S.Hpiece j).eval ((pf x).2, f.eval (pf x)) - (S.Hpiece i).eval ((pf x).2, f.eval (pf x))
        have hpf2 : ContinuousAt (fun x => (pf x).2) 0 :=
          continuousAt_const.add (continuousAt_const.mul continuousAt_id)
        have hfpf : ContinuousAt (fun x => f.eval (pf x)) 0 := by
          unfold Aff2.eval
          exact ((continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).add
            (continuousAt_const.mul hpf2)).add continuousAt_const
        have hcφ : ContinuousAt φ 0 :=
          (((continuousAt_const.mul hpf2).add (continuousAt_const.mul hfpf)).add continuousAt_const).sub
          (((continuousAt_const.mul hpf2).add (continuousAt_const.mul hfpf)).add continuousAt_const)
        have hf0 : f.eval ((cval N j.1 : ℝ), (cval N j.1 : ℝ)) = (cval N (j.1 + 1) : ℝ) := by
          simp only [Fpieces, List.mem_map] at hf
          obtain ⟨p, _, rfl⟩ := hf
          have hB0 : ∀ k, Bval N 0 k = 0 := fun k => by induction k with
            | zero => rfl | succ k ih => simp [Bval, ih]
          simp only [localFPiece, Aff2.eval, hB0]; push_cast; ring
        have h0φ : 0 < φ 0 := by
          have := hH_sep0 j i hij
          simpa [φ, pf, hf0] using sub_pos.2 this
        obtain ⟨δ, hδ, hs⟩ := hpos_near φ hcφ h0φ
        exact ⟨δ, hδ, fun R hRp hlt _ => sub_pos.1 (hs R hRp hlt)⟩
    obtain ⟨δ, hδ, h⟩ := hev
    refine ⟨δ, hδ, fun R hRp hlt j f hf i hij p hp => ?_⟩
    -- Note `p ↦ (Hpiece i).eval (p.2, f.eval p)` is affine in `p`!
    let mkH : Fin (N + 1) → Aff2 := fun k =>
      ⟨(S.Hpiece k).b * f.a, (S.Hpiece k).a + (S.Hpiece k).b * f.b,
       (S.Hpiece k).b * f.c + (S.Hpiece k).c⟩
    have hmkH : ∀ k q, (mkH k).eval q = (S.Hpiece k).eval (q.2, f.eval q) := by
      intro k q; simp only [mkH, Aff2.eval]; push_cast; ring
    rw [← hmkH i p, ← hmkH j p]
    apply aff2_pos_on_box_of_corners (by exact_mod_cast hRp) (mkH j) (mkH i) _ hp
    intro sy hsy sz hsz
    rw [hmkH i, hmkH j]
    rcases hsy with rfl | rfl <;> rcases hsz with rfl | rfl
    · simpa using h R hRp hlt j (List.mem_finRange j) f hf i (List.mem_finRange i) (-1, -1) (by simp [corners]) hij
    · simpa using h R hRp hlt j (List.mem_finRange j) f hf i (List.mem_finRange i) (-1, 1) (by simp [corners]) hij
    · simpa using h R hRp hlt j (List.mem_finRange j) f hf i (List.mem_finRange i) (1, -1) (by simp [corners]) hij
    · simpa using h R hRp hlt j (List.mem_finRange j) f hf i (List.mem_finRange i) (1, 1) (by simp [corners]) hij
  have hR_item3 : ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℚ, 0 < R → (R : ℝ) < δ →
      ∀ j : Fin (N + 1), ∀ f ∈ S.Fpieces 0 j,
      ∀ p : ℝ × ℝ, inBox (cval N j.1 : ℝ) (R : ℝ) p →
        |f.eval p - (cval N (j.1 + 1) : ℝ)| < (minSep N : ℝ) / 3 := by
    have hev : ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℚ, 0 < R → (R : ℝ) < δ →
        ∀ j ∈ allIdx, ∀ f ∈ S.Fpieces 0 j, ∀ sc ∈ corners,
          |f.eval ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ)) -
            (cval N (j.1 + 1) : ℝ)| < (minSep N : ℝ) / 3 := by
      apply hfin_ev; intro j _
      apply hfin_ev; intro f hf
      apply hfin_ev; intro sc _
      let φ : ℝ → ℝ := fun x => (minSep N : ℝ) / 3 -
        |f.eval ((cval N j.1 : ℝ) + (sc.1 : ℝ) * x, (cval N j.1 : ℝ) + (sc.2 : ℝ) * x) - (cval N (j.1 + 1) : ℝ)|
      have hcφ : ContinuousAt φ 0 := by
        refine continuousAt_const.sub (ContinuousAt.abs ?_)
        refine (((continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).add
          (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))).add
          continuousAt_const).sub continuousAt_const
      have hf0 : f.eval ((cval N j.1 : ℝ), (cval N j.1 : ℝ)) = (cval N (j.1 + 1) : ℝ) := by
        simp only [Fpieces, List.mem_map] at hf
        obtain ⟨p, _, rfl⟩ := hf
        have hB0 : ∀ k, Bval N 0 k = 0 := fun k => by induction k with
          | zero => rfl | succ k ih => simp [Bval, ih]
        simp only [localFPiece, Aff2.eval, hB0]; push_cast; ring
      have h0φ : 0 < φ 0 := by
        have hm : (0 : ℝ) < (minSep N : ℝ) := by exact_mod_cast hmin_pos
        simpa [φ, hf0] using by linarith
      obtain ⟨δ, hδ, hs⟩ := hpos_near φ hcφ h0φ
      exact ⟨δ, hδ, fun R hRp hlt => sub_pos.1 (hs R hRp hlt)⟩
    obtain ⟨δ, hδ, h⟩ := hev
    refine ⟨δ, hδ, fun R hRp hlt j f hf p hp => ?_⟩
    have hms : (minSep N : ℝ) / 3 = ((minSep N / 3 : ℚ) : ℝ) := by push_cast; ring
    have hlo : (⟨0, 0, cval N (j.1 + 1) - minSep N / 3⟩ : Aff2).eval p < f.eval p := by
      apply aff2_pos_on_box_of_corners (by exact_mod_cast hRp) f _ _ hp
      intro sy hsy sz hsz
      have hcore : ∀ sc ∈ corners, |f.eval ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ),
          (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ)) - (cval N (j.1 + 1) : ℝ)| < (minSep N : ℝ) / 3 :=
        fun sc hsc => h R hRp hlt j (List.mem_finRange j) f hf sc hsc
      rcases hsy with rfl | rfl <;> rcases hsz with rfl | rfl
      · have := (abs_lt.1 (hcore (-1, -1) (by simp [corners]))).1; simp only [Aff2.eval] at *; push_cast at *; linarith
      · have := (abs_lt.1 (hcore (-1, 1) (by simp [corners]))).1; simp only [Aff2.eval] at *; push_cast at *; linarith
      · have := (abs_lt.1 (hcore (1, -1) (by simp [corners]))).1; simp only [Aff2.eval] at *; push_cast at *; linarith
      · have := (abs_lt.1 (hcore (1, 1) (by simp [corners]))).1; simp only [Aff2.eval] at *; push_cast at *; linarith
    have hhi : f.eval p < (⟨0, 0, cval N (j.1 + 1) + minSep N / 3⟩ : Aff2).eval p := by
      apply aff2_pos_on_box_of_corners (by exact_mod_cast hRp) _ f _ hp
      intro sy hsy sz hsz
      have hcore : ∀ sc ∈ corners, |f.eval ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ),
          (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ)) - (cval N (j.1 + 1) : ℝ)| < (minSep N : ℝ) / 3 :=
        fun sc hsc => h R hRp hlt j (List.mem_finRange j) f hf sc hsc
      rcases hsy with rfl | rfl <;> rcases hsz with rfl | rfl
      · have := (abs_lt.1 (hcore (-1, -1) (by simp [corners]))).2; simp only [Aff2.eval] at *; push_cast at *; linarith
      · have := (abs_lt.1 (hcore (-1, 1) (by simp [corners]))).2; simp only [Aff2.eval] at *; push_cast at *; linarith
      · have := (abs_lt.1 (hcore (1, -1) (by simp [corners]))).2; simp only [Aff2.eval] at *; push_cast at *; linarith
      · have := (abs_lt.1 (hcore (1, 1) (by simp [corners]))).2; simp only [Aff2.eval] at *; push_cast at *; linarith
    simp only [Aff2.eval] at hlo hhi ⊢; push_cast at hlo hhi ⊢
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨δ1, hδ1, h1⟩ := hR_item1
  obtain ⟨δ2, hδ2, h2⟩ := hR_item2
  obtain ⟨δ3, hδ3, h3⟩ := hR_item3
  let δR : ℝ := min (min δ1 δ2) (min δ3 ((minSep N : ℝ) / 3))
  have hδR : 0 < δR := by
    have hm : (0 : ℝ) < (minSep N : ℝ) / 3 := by exact_mod_cast div_pos hmin_pos (by norm_num)
    exact lt_min (lt_min hδ1 hδ2) (lt_min hδ3 hm)
  obtain ⟨R, hR_pos, hR_lt⟩ := hpick_rat δR hδR
  have hR_sep : R < minSep N / 3 := by
    have : (R : ℝ) < (minSep N : ℝ) / 3 :=
      hR_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact_mod_cast (by simpa using this : (R : ℝ) < ((minSep N / 3 : ℚ) : ℝ))
  have hR1 := h1 R hR_pos (hR_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hR2 := h2 R hR_pos (hR_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hR3 := h3 R hR_pos (hR_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  -- Step 3: choose `eps > 0` small enough at `τ = 0` and fixed `R`!
  have heps_sl : ∃ δ : ℝ, 0 < δ ∧ ∀ eps : ℚ, 0 < eps → (eps : ℝ) < δ →
      ∀ i : Fin (N + 1), ∀ f ∈ S.Fpieces 0 i, ∀ b ∈ boxComps4 f (cval N i.1) R eps, b.a < 1 ∧ b.b < 0 := by
    have hev : ∃ δ : ℝ, 0 < δ ∧ ∀ eps : ℚ, 0 < eps → (eps : ℝ) < δ →
        ∀ i ∈ allIdx, ∀ f ∈ S.Fpieces 0 i, eps < 1 - f.a ∧ eps < -f.b := by
      apply hfin_ev; intro i _
      apply hfin_ev; intro f hf
      simp only [Fpieces, List.mem_map] at hf
      obtain ⟨p, hp, rfl⟩ := hf
      have hlo := S.local_slopes 0 i p (List.mem_append_left _ hp)
      refine ⟨min ((1 - (localFPiece N 0 i.1 (S.phases i).β p).a : ℚ) : ℝ)
                  ((-(localFPiece N 0 i.1 (S.phases i).β p).b : ℚ) : ℝ),
        lt_min (by have : (localFPiece N 0 i.1 (S.phases i).β p).a < 1 := hlo.1; exact_mod_cast sub_pos.2 this)
               (by have : (localFPiece N 0 i.1 (S.phases i).β p).b < 0 := hlo.2.1; exact_mod_cast neg_pos.2 this),
        fun eps _ hlt => ⟨?_, ?_⟩⟩
      · have : (eps : ℝ) < ((1 - (localFPiece N 0 i.1 (S.phases i).β p).a : ℚ) : ℝ) :=
          hlt.trans_le (min_le_left _ _)
        exact_mod_cast this
      · have : (eps : ℝ) < ((-(localFPiece N 0 i.1 (S.phases i).β p).b : ℚ) : ℝ) :=
          hlt.trans_le (min_le_right _ _)
        exact_mod_cast this
    obtain ⟨δ, hδ, h⟩ := hev
    refine ⟨δ, hδ, fun eps hpos hlt i f hf b hb => ?_⟩
    obtain ⟨ha, hbb⟩ := h eps hpos hlt i (List.mem_finRange i) f hf
    simp only [boxComps4, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> exact boxComp_slopes _ _ hpos ha hbb
  have heps_sep : ∃ δ : ℝ, 0 < δ ∧ ∀ eps : ℚ, 0 < eps → (eps : ℝ) < δ →
      ∀ j : Fin (N + 1), ∀ f ∈ S.Fpieces 0 j, ∀ i : Fin (N + 1), i ≠ j →
      ∀ fr ∈ S.Fpieces 0 i, ∀ useY : Bool, ∀ posSign : Bool,
      ∀ p : ℝ × ℝ, inBox (cval N j.1 : ℝ) (R : ℝ) p →
        (boxComp fr (cval N i.1) R eps useY posSign).eval p < f.eval p := by
    have hev : ∃ δ : ℝ, 0 < δ ∧ ∀ eps : ℚ, 0 < eps → (eps : ℝ) < δ →
        ∀ j ∈ allIdx, ∀ f ∈ S.Fpieces 0 j, ∀ i ∈ allIdx, ∀ fr ∈ S.Fpieces 0 i,
        ∀ b ∈ ([true, false] : List Bool), ∀ sg ∈ ([true, false] : List Bool),
        ∀ sc ∈ corners, i ≠ j →
          let p : ℝ × ℝ := ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ))
          (boxComp fr (cval N i.1) R eps b sg).eval p < f.eval p := by
      apply hfin_ev; intro j _
      apply hfin_ev; intro f hf
      apply hfin_ev; intro i _
      apply hfin_ev; intro fr hfr
      apply hfin_ev; intro b _
      apply hfin_ev; intro sg _
      apply hfin_ev; intro sc _
      by_cases hij : i = j
      · exact ⟨1, by norm_num, fun _ _ _ h => absurd hij h⟩
      · let pv : ℝ × ℝ := ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ))
        let coef : ℝ := (if sg then (1 : ℝ) else -1) *
          ((if b then pv.1 else pv.2) - (cval N i.1 : ℝ)) - (R : ℝ)
        let φ : ℝ → ℝ := fun x => f.eval pv - (fr.eval pv + x * coef)
        have hcφ : ContinuousAt φ 0 :=
          continuousAt_const.sub (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
        have hp_box : inBox (cval N j.1 : ℝ) (R : ℝ) pv := by
          rcases (show sc = (-1, -1) ∨ sc = (-1, 1) ∨ sc = (1, -1) ∨ sc = (1, 1) by
            simpa [corners] using ‹sc ∈ corners›) with rfl | rfl | rfl | rfl <;>
          simp [pv, inBox, abs_of_pos (by exact_mod_cast hR_pos : (0 : ℝ) < R)]
        have h0φ : 0 < φ 0 := by
          have := hR1 j f hf i hij fr (by simp [Jpieces, hfr]) pv hp_box
          simpa [φ] using sub_pos.2 this
        obtain ⟨δ, hδ, hs⟩ := hpos_near φ hcφ h0φ
        exact ⟨δ, hδ, fun eps hpos hlt _ => by
          have := sub_pos.1 (hs eps hpos hlt)
          dsimp only
          rw [eval_boxComp]; exact this⟩
    obtain ⟨δ, hδ, h⟩ := hev
    refine ⟨δ, hδ, fun eps hpos hlt j f hf i hij fr hfr useY posSign p hp => ?_⟩
    apply aff2_pos_on_box_of_corners (by exact_mod_cast hR_pos) f _ _ hp
    intro sy hsy sz hsz
    rcases hsy with rfl | rfl <;> rcases hsz with rfl | rfl
    · simpa using h eps hpos hlt j (List.mem_finRange j) f hf i (List.mem_finRange i) fr hfr
        useY (by cases useY <;> simp) posSign (by cases posSign <;> simp) (-1, -1) (by simp [corners]) hij
    · simpa using h eps hpos hlt j (List.mem_finRange j) f hf i (List.mem_finRange i) fr hfr
        useY (by cases useY <;> simp) posSign (by cases posSign <;> simp) (-1, 1) (by simp [corners]) hij
    · simpa using h eps hpos hlt j (List.mem_finRange j) f hf i (List.mem_finRange i) fr hfr
        useY (by cases useY <;> simp) posSign (by cases posSign <;> simp) (1, -1) (by simp [corners]) hij
    · simpa using h eps hpos hlt j (List.mem_finRange j) f hf i (List.mem_finRange i) fr hfr
        useY (by cases useY <;> simp) posSign (by cases posSign <;> simp) (1, 1) (by simp [corners]) hij
  obtain ⟨δe1, hδe1, he1⟩ := heps_sl
  obtain ⟨δe2, hδe2, he2⟩ := heps_sep
  obtain ⟨eps, heps_pos, heps_lt⟩ := hpick_rat (min δe1 δe2) (lt_min hδe1 hδe2)
  have heps1 := he1 eps heps_pos (heps_lt.trans_le (min_le_left _ _))
  have heps2 := he2 eps heps_pos (heps_lt.trans_le (min_le_right _ _))
  -- Step 4: choose `tau > 0` small enough at fixed `(R, eps)`!
  -- Notice `localFPiece N tau i β p` has constant slopes `a, b` and intercept affine in `tau`!
  have hBval_R : ∀ (k : ℕ) (x : ℝ), ContinuousAt (fun t : ℝ =>
      t * (((List.range k).map (fun j => (Dval N j : ℝ))).prod)) 0 := by
    intro k _; exact continuousAt_id.mul continuousAt_const
  have hBval_cast : ∀ (tau : ℚ) (k : ℕ),
      (Bval N tau k : ℝ) = (tau : ℝ) * ((List.range k).map (fun j => (Dval N j : ℝ))).prod := by
    intro tau k
    induction k with
    | zero => simp [Bval]
    | succ k ih =>
      simp only [Bval, Rat.cast_mul, ih, List.range_succ, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton]
      ring
  let fR : ℝ → Fin (N + 1) → QPiece → ℝ × ℝ → ℝ := fun t i p q =>
    ((localFPiece N 0 i.1 (S.phases i).β p).a : ℝ) * q.1 +
    ((localFPiece N 0 i.1 (S.phases i).β p).b : ℝ) * q.2 +
    ((localFPiece N 0 i.1 (S.phases i).β p).c : ℝ) +
    t * ((List.range (i.1 + 1)).map (fun k => (Dval N k : ℝ))).prod * (1 - ((S.phases i).β : ℝ)) * (p.h : ℝ)
  have hfR_eq : ∀ (tau : ℚ) (i : Fin (N + 1)) (p : QPiece) (q : ℝ × ℝ),
      (localFPiece N tau i.1 (S.phases i).β p).eval q = fR tau i p q := by
    intro tau i p q
    simp only [localFPiece, Aff2.eval, fR]
    have h0 : Bval N 0 (i.1 + 1) = 0 := by
      have : ∀ k, Bval N 0 k = 0 := fun k => by induction k with
        | zero => rfl | succ k ih => simp [Bval, ih]
      exact this (i.1 + 1)
    rw [h0]
    push_cast
    rw [hBval_cast tau (i.1 + 1)]
    ring
  have hfR_cont : ∀ i p q, ContinuousAt (fun t => fR t i p q) 0 := by
    intro i p q
    exact continuousAt_const.add (((continuousAt_id.mul continuousAt_const).mul continuousAt_const).mul continuousAt_const)
  have htau_F : ∃ δ : ℝ, 0 < δ ∧ ∀ tau : ℚ, 0 < tau → (tau : ℝ) < δ →
      ∀ j : Fin (N + 1), ∀ f ∈ S.Fpieces tau j, ∀ i : Fin (N + 1), i ≠ j →
      ∀ g ∈ S.Jpieces tau i ++ (S.Fpieces tau i).flatMap (fun fr => boxComps4 fr (cval N i.1) R eps),
      ∀ p : ℝ × ℝ, inBox (cval N j.1 : ℝ) (R : ℝ) p → g.eval p < f.eval p := by
    have hev1 : ∃ δ : ℝ, 0 < δ ∧ ∀ tau : ℚ, 0 < tau → (tau : ℝ) < δ →
        ∀ j ∈ allIdx, ∀ pf ∈ (S.phases j).Qlist, ∀ i ∈ allIdx,
        ∀ pg ∈ (S.phases i).Qlist ++ (S.phases i).Jextra, ∀ sc ∈ corners, i ≠ j →
          let pv : ℝ × ℝ := ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ))
          (localFPiece N tau i.1 (S.phases i).β pg).eval pv <
          (localFPiece N tau j.1 (S.phases j).β pf).eval pv := by
      apply hfin_ev; intro j _
      apply hfin_ev; intro pf hpf
      apply hfin_ev; intro i _
      apply hfin_ev; intro pg hpg
      apply hfin_ev; intro sc _
      by_cases hij : i = j
      · exact ⟨1, by norm_num, fun _ _ _ h => absurd hij h⟩
      · let pv : ℝ × ℝ := ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ))
        have hp_box : inBox (cval N j.1 : ℝ) (R : ℝ) pv := by
          rcases (show sc = (-1, -1) ∨ sc = (-1, 1) ∨ sc = (1, -1) ∨ sc = (1, 1) by
            simpa [corners] using ‹sc ∈ corners›) with rfl | rfl | rfl | rfl <;>
          simp [pv, inBox, abs_of_pos (by exact_mod_cast hR_pos : (0 : ℝ) < R)]
        have hg0 : localFPiece N 0 i.1 (S.phases i).β pg ∈ S.Jpieces 0 i := by
          simp only [Jpieces, Fpieces, JextraPieces, ← List.map_append]
          exact List.mem_map.2 ⟨pg, hpg, rfl⟩
        have h0 : 0 < fR 0 j pf pv - fR 0 i pg pv := by
          have := hR1 j _ (List.mem_map.2 ⟨pf, hpf, rfl⟩) i hij _ hg0 pv hp_box
          dsimp only [pv] at *; rw [hfR_eq 0, hfR_eq 0] at this; exact sub_pos.2 this
        obtain ⟨δ, hδ, hs⟩ := hpos_near (fun t => fR t j pf pv - fR t i pg pv)
          ((hfR_cont j pf pv).sub (hfR_cont i pg pv)) h0
        exact ⟨δ, hδ, fun tau htp hlt _ => by
          dsimp only; rw [hfR_eq tau, hfR_eq tau]; exact sub_pos.1 (hs tau htp hlt)⟩
    have hev2 : ∃ δ : ℝ, 0 < δ ∧ ∀ tau : ℚ, 0 < tau → (tau : ℝ) < δ →
        ∀ j ∈ allIdx, ∀ pf ∈ (S.phases j).Qlist, ∀ i ∈ allIdx, ∀ pfr ∈ (S.phases i).Qlist,
        ∀ b ∈ ([true, false] : List Bool), ∀ sg ∈ ([true, false] : List Bool),
        ∀ sc ∈ corners, i ≠ j →
          let pv : ℝ × ℝ := ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ))
          (boxComp (localFPiece N tau i.1 (S.phases i).β pfr) (cval N i.1) R eps b sg).eval pv <
          (localFPiece N tau j.1 (S.phases j).β pf).eval pv := by
      apply hfin_ev; intro j _
      apply hfin_ev; intro pf hpf
      apply hfin_ev; intro i _
      apply hfin_ev; intro pfr hpfr
      apply hfin_ev; intro b _
      apply hfin_ev; intro sg _
      apply hfin_ev; intro sc _
      by_cases hij : i = j
      · exact ⟨1, by norm_num, fun _ _ _ h => absurd hij h⟩
      · let pv : ℝ × ℝ := ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ))
        have hp_box : inBox (cval N j.1 : ℝ) (R : ℝ) pv := by
          rcases (show sc = (-1, -1) ∨ sc = (-1, 1) ∨ sc = (1, -1) ∨ sc = (1, 1) by
            simpa [corners] using ‹sc ∈ corners›) with rfl | rfl | rfl | rfl <;>
          simp [pv, inBox, abs_of_pos (by exact_mod_cast hR_pos : (0 : ℝ) < R)]
        let off : ℝ := (eps : ℝ) * ((if sg then (1 : ℝ) else -1) *
          ((if b then pv.1 else pv.2) - (cval N i.1 : ℝ)) - (R : ℝ))
        have h0 : 0 < fR 0 j pf pv - (fR 0 i pfr pv + off) := by
          have := heps2 j _ (List.mem_map.2 ⟨pf, hpf, rfl⟩) i hij _
            (List.mem_map.2 ⟨pfr, hpfr, rfl⟩) b sg pv hp_box
          dsimp only [pv] at *; rw [eval_boxComp, hfR_eq 0, hfR_eq 0] at this; exact sub_pos.2 this
        obtain ⟨δ, hδ, hs⟩ := hpos_near (fun t => fR t j pf pv - (fR t i pfr pv + off))
          ((hfR_cont j pf pv).sub ((hfR_cont i pfr pv).add continuousAt_const)) h0
        exact ⟨δ, hδ, fun tau htp hlt _ => by
          dsimp only; rw [eval_boxComp, hfR_eq tau, hfR_eq tau]; exact sub_pos.1 (hs tau htp hlt)⟩
    obtain ⟨δ1, hδ1, hh1⟩ := hev1
    obtain ⟨δ2, hδ2, hh2⟩ := hev2
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun tau htp hlt j f hf i hij g hg p hp => ?_⟩
    simp only [Fpieces, List.mem_map] at hf
    obtain ⟨pf, hpf, rfl⟩ := hf
    apply aff2_pos_on_box_of_corners (by exact_mod_cast hR_pos) _ g _ hp
    intro sy hsy sz hsz
    have hcheck : ∀ sc ∈ corners,
        g.eval ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ)) <
        (localFPiece N tau j.1 (S.phases j).β pf).eval
          ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ)) := by
      intro sc hsc
      simp only [List.mem_append, Jpieces, Fpieces, JextraPieces, List.mem_flatMap, List.mem_map] at hg
      rcases hg with (⟨pg, hpg, rfl⟩ | ⟨pg, hpg, rfl⟩) | ⟨_, ⟨pfr, hpfr, rfl⟩, hgb⟩
      · exact hh1 tau htp (hlt.trans_le (min_le_left _ _)) j (List.mem_finRange j) pf hpf
          i (List.mem_finRange i) pg (List.mem_append_left _ hpg) sc hsc hij
      · exact hh1 tau htp (hlt.trans_le (min_le_left _ _)) j (List.mem_finRange j) pf hpf
          i (List.mem_finRange i) pg (List.mem_append_right _ hpg) sc hsc hij
      · simp only [boxComps4, List.mem_cons, List.not_mem_nil, or_false] at hgb
        rcases hgb with rfl | rfl | rfl | rfl
        · exact hh2 tau htp (hlt.trans_le (min_le_right _ _)) j (List.mem_finRange j) pf hpf
            i (List.mem_finRange i) pfr hpfr true (by simp) true (by simp) sc hsc hij
        · exact hh2 tau htp (hlt.trans_le (min_le_right _ _)) j (List.mem_finRange j) pf hpf
            i (List.mem_finRange i) pfr hpfr true (by simp) false (by simp) sc hsc hij
        · exact hh2 tau htp (hlt.trans_le (min_le_right _ _)) j (List.mem_finRange j) pf hpf
            i (List.mem_finRange i) pfr hpfr false (by simp) true (by simp) sc hsc hij
        · exact hh2 tau htp (hlt.trans_le (min_le_right _ _)) j (List.mem_finRange j) pf hpf
            i (List.mem_finRange i) pfr hpfr false (by simp) false (by simp) sc hsc hij
    rcases hsy with rfl | rfl <;> rcases hsz with rfl | rfl
    · simpa using hcheck (-1, -1) (by simp [corners])
    · simpa using hcheck (-1, 1) (by simp [corners])
    · simpa using hcheck (1, -1) (by simp [corners])
    · simpa using hcheck (1, 1) (by simp [corners])
  have htau_H : ∃ δ : ℝ, 0 < δ ∧ ∀ tau : ℚ, 0 < tau → (tau : ℝ) < δ →
      ∀ j : Fin (N + 1), ∀ f ∈ S.Fpieces tau j, ∀ i : Fin (N + 1), i ≠ j →
      ∀ p : ℝ × ℝ, inBox (cval N j.1 : ℝ) (R : ℝ) p →
        (S.Hpiece i).eval (p.2, f.eval p) < (S.Hpiece j).eval (p.2, f.eval p) := by
    have hev : ∃ δ : ℝ, 0 < δ ∧ ∀ tau : ℚ, 0 < tau → (tau : ℝ) < δ →
        ∀ j ∈ allIdx, ∀ pf ∈ (S.phases j).Qlist, ∀ i ∈ allIdx, ∀ sc ∈ corners, i ≠ j →
          let pv : ℝ × ℝ := ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ))
          (S.Hpiece i).eval (pv.2, (localFPiece N tau j.1 (S.phases j).β pf).eval pv) <
          (S.Hpiece j).eval (pv.2, (localFPiece N tau j.1 (S.phases j).β pf).eval pv) := by
      apply hfin_ev; intro j _
      apply hfin_ev; intro pf hpf
      apply hfin_ev; intro i _
      apply hfin_ev; intro sc _
      by_cases hij : i = j
      · exact ⟨1, by norm_num, fun _ _ _ h => absurd hij h⟩
      · let pv : ℝ × ℝ := ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ))
        have hp_box : inBox (cval N j.1 : ℝ) (R : ℝ) pv := by
          rcases (show sc = (-1, -1) ∨ sc = (-1, 1) ∨ sc = (1, -1) ∨ sc = (1, 1) by
            simpa [corners] using ‹sc ∈ corners›) with rfl | rfl | rfl | rfl <;>
          simp [pv, inBox, abs_of_pos (by exact_mod_cast hR_pos : (0 : ℝ) < R)]
        let φ : ℝ → ℝ := fun t =>
          (S.Hpiece j).eval (pv.2, fR t j pf pv) - (S.Hpiece i).eval (pv.2, fR t j pf pv)
        have hcφ : ContinuousAt φ 0 :=
          ((continuousAt_const.add (continuousAt_const.mul (hfR_cont j pf pv))).add continuousAt_const).sub
          ((continuousAt_const.add (continuousAt_const.mul (hfR_cont j pf pv))).add continuousAt_const)
        have h0φ : 0 < φ 0 := by
          have := hR2 j _ (List.mem_map.2 ⟨pf, hpf, rfl⟩) i hij pv hp_box
          dsimp only [pv] at *; rw [hfR_eq 0] at this; exact sub_pos.2 this
        obtain ⟨δ, hδ, hs⟩ := hpos_near φ hcφ h0φ
        exact ⟨δ, hδ, fun tau htp hlt _ => by
          dsimp only; rw [hfR_eq tau]; exact sub_pos.1 (hs tau htp hlt)⟩
    obtain ⟨δ, hδ, h⟩ := hev
    refine ⟨δ, hδ, fun tau htp hlt j f hf i hij p hp => ?_⟩
    simp only [Fpieces, List.mem_map] at hf
    obtain ⟨pf, hpf, rfl⟩ := hf
    let f := localFPiece N tau j.1 (S.phases j).β pf
    let mkH : Fin (N + 1) → Aff2 := fun k =>
      ⟨(S.Hpiece k).b * f.a, (S.Hpiece k).a + (S.Hpiece k).b * f.b,
       (S.Hpiece k).b * f.c + (S.Hpiece k).c⟩
    have hmkH : ∀ k q, (mkH k).eval q = (S.Hpiece k).eval (q.2, f.eval q) := by
      intro k q; simp only [mkH, Aff2.eval]; push_cast; ring
    rw [← hmkH i p, ← hmkH j p]
    apply aff2_pos_on_box_of_corners (by exact_mod_cast hR_pos) (mkH j) (mkH i) _ hp
    intro sy hsy sz hsz
    rw [hmkH i, hmkH j]
    rcases hsy with rfl | rfl <;> rcases hsz with rfl | rfl
    · simpa using h tau htp hlt j (List.mem_finRange j) pf hpf i (List.mem_finRange i) (-1, -1) (by simp [corners]) hij
    · simpa using h tau htp hlt j (List.mem_finRange j) pf hpf i (List.mem_finRange i) (-1, 1) (by simp [corners]) hij
    · simpa using h tau htp hlt j (List.mem_finRange j) pf hpf i (List.mem_finRange i) (1, -1) (by simp [corners]) hij
    · simpa using h tau htp hlt j (List.mem_finRange j) pf hpf i (List.mem_finRange i) (1, 1) (by simp [corners]) hij
  have htau_next : ∃ δ : ℝ, 0 < δ ∧ ∀ tau : ℚ, 0 < tau → (tau : ℝ) < δ →
      ∀ j : Fin (N + 1), ∀ f ∈ S.Fpieces tau j,
      ∀ p : ℝ × ℝ, inBox (cval N j.1 : ℝ) (R : ℝ) p →
        |f.eval p - (cval N (j.1 + 1) : ℝ)| < (minSep N : ℝ) / 3 := by
    have hev : ∃ δ : ℝ, 0 < δ ∧ ∀ tau : ℚ, 0 < tau → (tau : ℝ) < δ →
        ∀ j ∈ allIdx, ∀ pf ∈ (S.phases j).Qlist, ∀ sc ∈ corners,
          let pv : ℝ × ℝ := ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ))
          |(localFPiece N tau j.1 (S.phases j).β pf).eval pv - (cval N (j.1 + 1) : ℝ)| < (minSep N : ℝ) / 3 := by
      apply hfin_ev; intro j _
      apply hfin_ev; intro pf hpf
      apply hfin_ev; intro sc _
      let pv : ℝ × ℝ := ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ))
      have hp_box : inBox (cval N j.1 : ℝ) (R : ℝ) pv := by
        rcases (show sc = (-1, -1) ∨ sc = (-1, 1) ∨ sc = (1, -1) ∨ sc = (1, 1) by
          simpa [corners] using ‹sc ∈ corners›) with rfl | rfl | rfl | rfl <;>
        simp [pv, inBox, abs_of_pos (by exact_mod_cast hR_pos : (0 : ℝ) < R)]
      let φ : ℝ → ℝ := fun t => (minSep N : ℝ) / 3 - |fR t j pf pv - (cval N (j.1 + 1) : ℝ)|
      have hcφ : ContinuousAt φ 0 :=
        continuousAt_const.sub (((hfR_cont j pf pv).sub continuousAt_const).abs)
      have h0φ : 0 < φ 0 := by
        have := hR3 j _ (List.mem_map.2 ⟨pf, hpf, rfl⟩) pv hp_box
        dsimp only [pv] at *; rw [hfR_eq 0] at this; exact sub_pos.2 this
      obtain ⟨δ, hδ, hs⟩ := hpos_near φ hcφ h0φ
      exact ⟨δ, hδ, fun tau htp hlt => by dsimp only; rw [hfR_eq tau]; exact sub_pos.1 (hs tau htp hlt)⟩
    obtain ⟨δ, hδ, h⟩ := hev
    refine ⟨δ, hδ, fun tau htp hlt j f hf p hp => ?_⟩
    have hlo : (⟨0, 0, cval N (j.1 + 1) - minSep N / 3⟩ : Aff2).eval p < f.eval p := by
      apply aff2_pos_on_box_of_corners (by exact_mod_cast hR_pos) f _ _ hp
      intro sy hsy sz hsz
      simp only [Fpieces, List.mem_map] at hf; obtain ⟨pf, hpf, rfl⟩ := hf
      have hc : ∀ sc ∈ corners, |(localFPiece N tau j.1 (S.phases j).β pf).eval
          ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ)) -
          (cval N (j.1 + 1) : ℝ)| < (minSep N : ℝ) / 3 :=
        fun sc hsc => h tau htp hlt j (List.mem_finRange j) pf hpf sc hsc
      rcases hsy with rfl | rfl <;> rcases hsz with rfl | rfl
      · have := (abs_lt.1 (hc (-1, -1) (by simp [corners]))).1; simp only [Aff2.eval] at *; push_cast at *; linarith
      · have := (abs_lt.1 (hc (-1, 1) (by simp [corners]))).1; simp only [Aff2.eval] at *; push_cast at *; linarith
      · have := (abs_lt.1 (hc (1, -1) (by simp [corners]))).1; simp only [Aff2.eval] at *; push_cast at *; linarith
      · have := (abs_lt.1 (hc (1, 1) (by simp [corners]))).1; simp only [Aff2.eval] at *; push_cast at *; linarith
    have hhi : f.eval p < (⟨0, 0, cval N (j.1 + 1) + minSep N / 3⟩ : Aff2).eval p := by
      apply aff2_pos_on_box_of_corners (by exact_mod_cast hR_pos) _ f _ hp
      intro sy hsy sz hsz
      simp only [Fpieces, List.mem_map] at hf; obtain ⟨pf, hpf, rfl⟩ := hf
      have hc : ∀ sc ∈ corners, |(localFPiece N tau j.1 (S.phases j).β pf).eval
          ((cval N j.1 : ℝ) + (sc.1 : ℝ) * (R : ℝ), (cval N j.1 : ℝ) + (sc.2 : ℝ) * (R : ℝ)) -
          (cval N (j.1 + 1) : ℝ)| < (minSep N : ℝ) / 3 :=
        fun sc hsc => h tau htp hlt j (List.mem_finRange j) pf hpf sc hsc
      rcases hsy with rfl | rfl <;> rcases hsz with rfl | rfl
      · have := (abs_lt.1 (hc (-1, -1) (by simp [corners]))).2; simp only [Aff2.eval] at *; push_cast at *; linarith
      · have := (abs_lt.1 (hc (-1, 1) (by simp [corners]))).2; simp only [Aff2.eval] at *; push_cast at *; linarith
      · have := (abs_lt.1 (hc (1, -1) (by simp [corners]))).2; simp only [Aff2.eval] at *; push_cast at *; linarith
      · have := (abs_lt.1 (hc (1, 1) (by simp [corners]))).2; simp only [Aff2.eval] at *; push_cast at *; linarith
    simp only [Aff2.eval] at hlo hhi ⊢; push_cast at hlo hhi ⊢
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have htau_bd : ∃ δ : ℝ, 0 < δ ∧ ∀ tau : ℚ, 0 < tau → (tau : ℝ) < δ →
      ∀ i : Fin (N + 1), |(Bval N tau i.1 : ℝ)| * M ≤ (R : ℝ) := by
    have hev : ∃ δ : ℝ, 0 < δ ∧ ∀ tau : ℚ, 0 < tau → (tau : ℝ) < δ →
        ∀ i ∈ allIdx, |(Bval N tau i.1 : ℝ)| * M ≤ (R : ℝ) := by
      apply hfin_ev; intro i _
      have hden : 0 < |(Bval N 1 i.1 : ℝ)| * M + 1 := by positivity
      have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
      refine ⟨(R : ℝ) / (|(Bval N 1 i.1 : ℝ)| * M + 1), div_pos hRpos hden,
        fun tau htp hlt => ?_⟩
      have hB_eq : (Bval N tau i.1 : ℝ) = (Bval N 1 i.1 : ℝ) * (tau : ℝ) := by
        exact_mod_cast Bval_eq_mul_tau N tau i.1
      rw [hB_eq, abs_mul, abs_of_pos (by exact_mod_cast htp : (0 : ℝ) < tau)]
      have htau_mul : (tau : ℝ) * (|(Bval N 1 i.1 : ℝ)| * M + 1) ≤ (R : ℝ) :=
        ((lt_div_iff₀ hden).1 hlt).le
      nlinarith [show (0 : ℝ) < (tau : ℝ) by exact_mod_cast htp]
    obtain ⟨δ, hδ, h⟩ := hev
    exact ⟨δ, hδ, fun tau htp hlt i => h tau htp hlt i (List.mem_finRange i)⟩
  obtain ⟨δt1, hδt1, ht1⟩ := htau_F
  obtain ⟨δt2, hδt2, ht2⟩ := htau_H
  obtain ⟨δt3, hδt3, ht3⟩ := htau_next
  obtain ⟨δt4, hδt4, ht4⟩ := htau_bd
  obtain ⟨tau, htau_pos, htau_lt⟩ :=
    hpick_rat (min (min δt1 δt2) (min δt3 δt4)) (lt_min (lt_min hδt1 hδt2) (lt_min hδt3 hδt4))
  refine ⟨{
    R := R
    eps := eps
    tau := tau
    hR_pos := hR_pos
    hR_sep := hR_sep
    heps_pos := heps_pos
    htau_pos := htau_pos
    hbox_slopes := fun i f hf b hb => by
      simp only [Fpieces, List.mem_map] at hf; obtain ⟨pf, hpf, rfl⟩ := hf
      have hf0 : localFPiece N 0 i.1 (S.phases i).β pf ∈ S.Fpieces 0 i :=
        List.mem_map.2 ⟨pf, hpf, rfl⟩
      have hsame_a : ∀ useY posSign,
          (boxComp (localFPiece N tau i.1 (S.phases i).β pf) (cval N i.1) R eps useY posSign).a =
          (boxComp (localFPiece N 0 i.1 (S.phases i).β pf) (cval N i.1) R eps useY posSign).a := by
        intro u s; cases u <;> cases s <;> rfl
      have hsame_b : ∀ useY posSign,
          (boxComp (localFPiece N tau i.1 (S.phases i).β pf) (cval N i.1) R eps useY posSign).b =
          (boxComp (localFPiece N 0 i.1 (S.phases i).β pf) (cval N i.1) R eps useY posSign).b := by
        intro u s; cases u <;> cases s <;> rfl
      simp only [boxComps4, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · rw [hsame_a, hsame_b]; exact heps1 i _ hf0 _ (by simp [boxComps4])
      · rw [hsame_a, hsame_b]; exact heps1 i _ hf0 _ (by simp [boxComps4])
      · rw [hsame_a, hsame_b]; exact heps1 i _ hf0 _ (by simp [boxComps4])
      · rw [hsame_a, hsame_b]; exact heps1 i _ hf0 _ (by simp [boxComps4])
    hsep_F := ht1 tau htau_pos (htau_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    hsep_H := ht2 tau htau_pos (htau_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    hnext_box := ht3 tau htau_pos (htau_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  }, ht4 tau htau_pos (htau_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩

/-- Helper: all-pairs corner check on `box_j` gives `∃` rational `(R, ε, τ)`. -/
theorem exists_validClockParams : ∃ _ : S.ValidClockParams, True :=
  let ⟨vp, _⟩ := S.exists_validClockParams_with_bound 0 le_rfl
  ⟨vp, trivial⟩

/-! ### 8. Full composition: `PhaseSpec N` → promised scalar `MPCInstance` -/

/-- **Main integration theorem (`bridge.md` §8)**:
    Every admissible finite geometric clock `PhaseSpec N` yields a valid `ValidClockParams`,
    a bounded `GuardedSystem`, and a promised scalar `MPCInstance` (with `h = 0`, `d = -1`,
    `b = e₃`) whose exact Euclidean-norm GAS holds iff there is no infinite bounded
    normalized cyclic execution (accounting for arbitrary nonzero starting phases). -/
theorem clock_to_MPC (vp : S.ValidClockParams) :
    ∃ (I : MPCInstance) (T : Vec3 → Vec3),
      I.Realizes T ∧
      (∀ i, I.h i = 0) ∧
      (∀ i, I.d i = -1) ∧
      I.b = ![0, 0, 1] ∧
      (IsGAS T ↔ ¬ S.HasBoundedCyclicRun vp) := by
  obtain ⟨I, T, hR, hh, hd, hb, hiff⟩ := guardedSystem_to_MPC (S.toGuardedSystem vp)
  refine ⟨I, T, hR, hh, hd, hb, ?_⟩
  rw [hiff]
  exact not_congr (S.hasSurvivor_iff_hasBoundedCyclicRun vp)

/-- Unconditional existence version: for any admissible `PhaseSpec N`, there exist
    rational `(R, ε, τ)` and a promised scalar `MPCInstance` realizing the exact equivalence. -/
theorem exists_clock_to_MPC :
    ∃ (vp : S.ValidClockParams) (I : MPCInstance) (T : Vec3 → Vec3),
      I.Realizes T ∧
      (∀ i, I.h i = 0) ∧
      (∀ i, I.d i = -1) ∧
      I.b = ![0, 0, 1] ∧
      (IsGAS T ↔ ¬ S.HasBoundedCyclicRun vp) := by
  obtain ⟨vp, _⟩ := S.exists_validClockParams
  obtain ⟨I, T, hrest⟩ := S.clock_to_MPC vp
  exact ⟨vp, I, T, hrest⟩

/-- Bounded-trajectory sufficiency (`bridge.md` §8):
    if an unbounded cyclic execution has `|r_t|, |r_t + q_t| ≤ M_reg` for all `t`,
    and `τ` is chosen small enough that `|B_i| * M_reg ≤ R` for all `i`, then it yields
    a `HasBoundedCyclicRun` and hence a non-GAS MPC orbit. -/
theorem hasBoundedCyclicRun_of_uniform_bound (vp : S.ValidClockParams)
    (M_reg : ℝ)
    (hsmall : ∀ i : Fin (N + 1), |(Bval N vp.tau i.1 : ℝ)| * M_reg ≤ (vp.R : ℝ))
    (seq : ℕ → ℝ × ℝ)
    (hrun : ∀ t : ℕ,
      let i : Fin (N + 1) := ⟨t % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
      S.evalPhaseJ vp.tau i (seq t) = S.evalPhaseF vp.tau i (seq t) ∧
      seq (t + 1) = S.normStep vp.tau i (seq t) ∧
      |(seq t).2 + (seq t).1| ≤ M_reg ∧
      |(seq t).2| ≤ M_reg) :
    S.HasBoundedCyclicRun vp := by
  refine ⟨seq, fun t => ?_⟩
  obtain ⟨hg, hst, h1, h2⟩ := hrun t
  let i : Fin (N + 1) := ⟨t % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
  have hB := hsmall i
  refine ⟨hg, hst, ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans hB
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans hB

/-- Under a uniform register bound `M` on all `τ = 1` cyclic executions, any `vp` with
    `∀ i, |B_i| * M ≤ R` equates bounded survival with bare `HasCyclicRun`
    (with no "fits the chosen box" hypothesis). -/
theorem hasBoundedCyclicRun_iff_hasCyclicRun (vp : S.ValidClockParams) (M : ℝ)
    (hsmall : ∀ i : Fin (N + 1), |(Bval N vp.tau i.1 : ℝ)| * M ≤ (vp.R : ℝ))
    (hbound : ∀ seq : ℕ → ℝ × ℝ,
      (∀ t : ℕ,
        let i : Fin (N + 1) := ⟨t % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
        S.evalPhaseJ 1 i (seq t) = S.evalPhaseF 1 i (seq t) ∧
        seq (t + 1) = S.normStep 1 i (seq t)) →
      ∀ t : ℕ, |(seq t).2 + (seq t).1| ≤ M ∧ |(seq t).2| ≤ M) :
    S.HasBoundedCyclicRun vp ↔ S.HasCyclicRun := by
  constructor
  · rintro ⟨seq, hseq⟩
    refine ⟨seq, fun t => ?_⟩
    obtain ⟨hg, hst, _, _⟩ := hseq t
    rw [S.evalPhaseJ_eq_one vp.htau_pos, S.evalPhaseF_eq_one vp.htau_pos] at hg
    rw [S.normStep_eq_one vp.htau_pos] at hst
    exact ⟨hg, hst⟩
  · rintro ⟨seq, hseq⟩
    refine ⟨seq, fun t => ?_⟩
    obtain ⟨hg, hst⟩ := hseq t
    obtain ⟨hb1, hb2⟩ := hbound seq hseq t
    let i : Fin (N + 1) := ⟨t % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
    have hB := hsmall i
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [S.evalPhaseJ_eq_one vp.htau_pos, S.evalPhaseF_eq_one vp.htau_pos]; exact hg
    · rw [S.normStep_eq_one vp.htau_pos]; exact hst
    · rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)).trans hB
    · rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hb2 (abs_nonneg _)).trans hB

/-- **Scale-free integration theorem (`bridge.md` §8)**:
    For every admissible `PhaseSpec N` and every externally supplied nonnegative real bound `M`
    on all `τ = 1` infinite normalized cyclic executions, there exist rational valid clock
    parameters with `∀ i, |B_i| * M ≤ R` and a promised scalar `MPCInstance` (with `h = 0`,
    `d = -1`, `b = e₃`) whose exact Euclidean-norm GAS holds iff there is NO infinite
    normalized cyclic execution (`HasCyclicRun`), with no "fits the chosen box" hypothesis. -/
theorem exists_clock_to_MPC_of_bound (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ seq : ℕ → ℝ × ℝ,
      (∀ t : ℕ,
        let i : Fin (N + 1) := ⟨t % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
        S.evalPhaseJ 1 i (seq t) = S.evalPhaseF 1 i (seq t) ∧
        seq (t + 1) = S.normStep 1 i (seq t)) →
      ∀ t : ℕ, |(seq t).2 + (seq t).1| ≤ M ∧ |(seq t).2| ≤ M) :
    ∃ (vp : S.ValidClockParams) (I : MPCInstance) (T : Vec3 → Vec3),
      (∀ i : Fin (N + 1), |(Bval N vp.tau i.1 : ℝ)| * M ≤ (vp.R : ℝ)) ∧
      I.Realizes T ∧
      (∀ i, I.h i = 0) ∧
      (∀ i, I.d i = -1) ∧
      I.b = ![0, 0, 1] ∧
      (IsGAS T ↔ ¬ S.HasCyclicRun) := by
  obtain ⟨vp, hsmall⟩ := S.exists_validClockParams_with_bound M hM
  obtain ⟨I, T, hR, hh, hd, hb, hiff⟩ := S.clock_to_MPC vp
  rw [S.hasBoundedCyclicRun_iff_hasCyclicRun vp M hsmall hbound] at hiff
  exact ⟨vp, I, T, hsmall, hR, hh, hd, hb, hiff⟩

end PhaseSpec

end ScalarMpc.ClockBridge
