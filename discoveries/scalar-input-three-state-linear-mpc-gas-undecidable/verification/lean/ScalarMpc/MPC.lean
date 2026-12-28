import ScalarMpc.Lift

/-!
# Scalar MPC realization matching `problem.md`

This module formalizes §4 of `bridge.md` and the exact instance and stability
definitions of `problem.md`:
- `MPCInstance`: positive `m`, rational `A ∈ ℚ^{3×3}`, `0 ≠ b ∈ ℚ³`, `C ∈ ℚ^{m×3}`,
  `d, h ∈ ℚ^m` with `h ≥ 0` componentwise, and global feasibility promise on `ℝ³`.
- Unique minimizer `κ(x)` of `‖x‖₂² + u² + ‖Ax + bu‖₂²` over `U(x) = {u ∈ ℝ | Cx + du ≤ h}`.
- Realization of any nonempty max-linear function `φ(x) = max_j (γ_j · x)` with
  `γ₁ = rows.head`, `b = e₃`, `A` rows `(e₂ᵀ, e₃ᵀ, 2γ₁)`, `C_j = γ_j - 2γ₁`,
  `d = -1`, `h = 0`, proving the exact cost-gap identity `cost(u) - cost(l) ≥ 2(u - l)²`.
- End-to-end theorem from any `GuardedSystem` to a promised `MPCInstance` with
  `IsGAS T ↔ ¬ ∃ a, ∀ n, G.D (G.U^[n] a)`.
-/

namespace ScalarMpc

/-- A promised scalar one-step linear MPC instance matching `problem.md`. -/
structure MPCInstance where
  m : ℕ
  hm : 0 < m
  A : Matrix (Fin 3) (Fin 3) ℚ
  b : Fin 3 → ℚ
  hb : b ≠ 0
  C : Matrix (Fin m) (Fin 3) ℚ
  d : Fin m → ℚ
  h : Fin m → ℚ
  hh : ∀ i : Fin m, 0 ≤ h i
  feasible : ∀ x : Vec3, ∃ u : ℝ,
    ∀ i : Fin m, (∑ j : Fin 3, (C i j : ℝ) * x j) + (d i : ℝ) * u ≤ (h i : ℝ)

namespace MPCInstance

variable (I : MPCInstance)

/-- Feasible input set `U(x) = {u ∈ ℝ | Cx + du ≤ h}`. -/
def U (x : Vec3) : Set ℝ :=
  {u : ℝ | ∀ i : Fin I.m, (∑ j : Fin 3, (I.C i j : ℝ) * x j) + (I.d i : ℝ) * u ≤ (I.h i : ℝ)}

/-- Real plant update `Ax + bu`. -/
def plant (x : Vec3) (u : ℝ) : Vec3 :=
  fun i => (∑ j : Fin 3, (I.A i j : ℝ) * x j) + (I.b i : ℝ) * u

/-- One-step quadratic cost `‖x‖₂² + u² + ‖Ax + bu‖₂²`. -/
def cost (x : Vec3) (u : ℝ) : ℝ :=
  euclNormSq x + u ^ 2 + euclNormSq (I.plant x u)

/-- `u₀` is the unique minimizer of `cost x` over `U(x)`. -/
def IsUniqueMinimizer (x : Vec3) (u₀ : ℝ) : Prop :=
  u₀ ∈ I.U x ∧ ∀ u ∈ I.U x, u ≠ u₀ → I.cost x u₀ < I.cost x u

/-- Two unique minimizers for the same state must coincide. -/
lemma unique_minimizer_unique (x : Vec3) {u₁ u₂ : ℝ}
    (h₁ : I.IsUniqueMinimizer x u₁) (h₂ : I.IsUniqueMinimizer x u₂) : u₁ = u₂ := by
  by_contra hne
  have := h₁.2 u₂ h₂.1 (Ne.symm hne)
  have := h₂.2 u₁ h₁.1 hne
  linarith

/-- Preferred explicit closed-loop characterization when `κ` is proven unique minimizer. -/
def Realizes (T : Vec3 → Vec3) : Prop :=
  ∃ κ : Vec3 → ℝ, (∀ x, I.IsUniqueMinimizer x (κ x)) ∧ ∀ x, T x = I.plant x (κ x)

end MPCInstance

/-- Build the promised `MPCInstance` realizing `step (maxRow rows hrows)` with `γ₁ = rows.head`. -/
def mkMPC (rows : List Row3) (hrows : rows ≠ []) : MPCInstance :=
  let γ₁ : Row3 := rows.head hrows
  { m := rows.length
    hm := List.length_pos_iff.2 hrows
    A := fun i j =>
      match i with
      | 0 => if j = 1 then 1 else 0
      | 1 => if j = 2 then 1 else 0
      | 2 => 2 * γ₁ j
    b := ![0, 0, 1]
    hb := by
      intro hb0
      have := congrFun hb0 2
      norm_num at this
    C := fun i j => (rows.get i) j - 2 * γ₁ j
    d := fun _ => -1
    h := fun _ => 0
    hh := fun _ => le_rfl
    feasible := by
      intro x
      let g := dotRow γ₁ x
      let l := maxRow rows hrows x - 2 * g
      refine ⟨l, fun i => ?_⟩
      have hdot : (∑ j : Fin 3, (((rows.get i) j - 2 * γ₁ j : ℚ) : ℝ) * x j) =
          dotRow (rows.get i) x - 2 * g := by
        simp only [Fin.sum_univ_three, dotRow, g]
        push_cast; ring
      have hle : dotRow (rows.get i) x ≤ maxRow rows hrows x :=
        le_listMax (fun r => dotRow r x) hrows (List.get_mem rows i)
      simp only [Rat.cast_neg, Rat.cast_one, Rat.cast_zero]
      rw [hdot]
      linarith }

/-- `mkMPC` has `h = 0`, `d = -1`, `b = e₃`, and plant matrix rows `(e₂ᵀ, e₃ᵀ, 2γ₁)`. -/
theorem mkMPC_realizes (rows : List Row3) (hrows : rows ≠ []) :
    (mkMPC rows hrows).Realizes (step (maxRow rows hrows)) := by
  let I := mkMPC rows hrows
  let γ₁ : Row3 := rows.head hrows
  let κ : Vec3 → ℝ := fun x => maxRow rows hrows x - 2 * dotRow γ₁ x
  refine ⟨κ, ?_, ?_⟩
  · intro x
    let g := dotRow γ₁ x
    let l := κ x
    have hmem_iff : ∀ u : ℝ, u ∈ I.U x ↔ l ≤ u := by
      intro u
      constructor
      · intro hu
        obtain ⟨r, hr, hreq⟩ := exists_eq_listMax (fun r => dotRow r x) hrows
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hr
        have hi := hu i
        have hdot : (∑ j : Fin 3, (((rows.get i) j - 2 * γ₁ j : ℚ) : ℝ) * x j) =
            dotRow (rows.get i) x - 2 * g := by
          simp only [Fin.sum_univ_three, dotRow, g]; push_cast; ring
        simp only [I, mkMPC, Rat.cast_neg, Rat.cast_one, Rat.cast_zero] at hi
        rw [hdot] at hi
        have : maxRow rows hrows x = dotRow (rows.get i) x := hreq.symm
        change maxRow rows hrows x - 2 * g ≤ u
        linarith
      · intro hlu i
        have hdot : (∑ j : Fin 3, (((rows.get i) j - 2 * γ₁ j : ℚ) : ℝ) * x j) =
            dotRow (rows.get i) x - 2 * g := by
          simp only [Fin.sum_univ_three, dotRow, g]; push_cast; ring
        have hle : dotRow (rows.get i) x ≤ maxRow rows hrows x :=
          le_listMax (fun r => dotRow r x) hrows (List.get_mem rows i)
        simp only [I, mkMPC, Rat.cast_neg, Rat.cast_one, Rat.cast_zero]
        rw [hdot]
        change maxRow rows hrows x - 2 * g ≤ u at hlu
        linarith
    have hplant_eq : ∀ u : ℝ, I.plant x u = ![x 1, x 2, 2 * g + u] := by
      intro u
      ext i
      fin_cases i
      · simp [MPCInstance.plant, I, mkMPC, Fin.sum_univ_three]
      · simp [MPCInstance.plant, I, mkMPC, Fin.sum_univ_three]
      · simp [MPCInstance.plant, I, mkMPC, Fin.sum_univ_three, dotRow, g]
        ring
    have hcost_diff : ∀ u : ℝ, I.cost x u - I.cost x l = 2 * (u - l) * (u + l + 2 * g) := by
      intro u
      simp only [MPCInstance.cost, hplant_eq, euclNormSq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hγ₁_mem : γ₁ ∈ rows := List.head_mem hrows
    have hg_le : g ≤ maxRow rows hrows x :=
      le_listMax (fun r => dotRow r x) hrows hγ₁_mem
    have hl_ge : -g ≤ l := by change -g ≤ maxRow rows hrows x - 2 * g; linarith
    refine ⟨(hmem_iff l).2 le_rfl, fun u hu hne => ?_⟩
    have hlu : l ≤ u := (hmem_iff u).1 hu
    have hlt : l < u := lt_of_le_of_ne hlu (Ne.symm hne)
    have hsq : 2 * (u - l) ^ 2 ≤ I.cost x u - I.cost x l := by
      rw [hcost_diff]
      nlinarith
    nlinarith [sq_pos_of_pos (sub_pos.2 hlt)]
  · intro x
    ext i
    fin_cases i
    · simp [step, MPCInstance.plant, mkMPC, Fin.sum_univ_three]
    · simp [step, MPCInstance.plant, mkMPC, Fin.sum_univ_three]
    · simp [step, MPCInstance.plant, mkMPC, Fin.sum_univ_three, dotRow, κ]
      ring

/-- End-to-end realization from any `GuardedSystem` to a promised scalar MPC instance
    with `h = 0`, `d = -1`, `b = e₃`, and `IsGAS T ↔ ¬ ∃ a, ∀ n, G.D (G.U^[n] a)`. -/
theorem guardedSystem_to_MPC (G : GuardedSystem) :
    ∃ (I : MPCInstance) (T : Vec3 → Vec3),
      I.Realizes T ∧
      (∀ i, I.h i = 0) ∧
      (∀ i, I.d i = -1) ∧
      I.b = ![0, 0, 1] ∧
      (IsGAS T ↔ ¬ ∃ a : ℝ × ℝ, ∀ n : ℕ, G.D (G.U^[n] a)) := by
  obtain ⟨M, _, hneg⟩ := G.exists_negIntercepts_translate
  let G' := G.translate M
  obtain ⟨vp, _, _⟩ := G'.exists_validParams hneg
  let rows := G'.allRows vp.s vp.lam
  have hrows : rows ≠ [] := G'.allRows_ne vp.s vp.lam
  let I := mkMPC rows hrows
  refine ⟨I, step (G'.phi vp.s vp.lam), mkMPC_realizes rows hrows,
    fun _ => rfl, fun _ => rfl, rfl, ?_⟩
  rw [G'.isGAS_iff_no_survivor hneg vp]
  exact not_congr (G.translate_hasSurvivor_iff M)

end ScalarMpc
