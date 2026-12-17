import BallaOddReciprocal.BallaDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Matrix BigOperators
open scoped Classical

namespace Balla.SymplecticGQ

section Geometry

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Standard non-degenerate alternating symplectic form on F^4. -/
def symp (u v : Fin 4 → F) : F :=
  u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2

lemma symp_self (u : Fin 4 → F) : symp u u = 0 := by
  unfold symp; ring

lemma symp_skew (u v : Fin 4 → F) : symp v u = -symp u v := by
  unfold symp; ring

lemma symp_add_left (u₁ u₂ v : Fin 4 → F) :
    symp (u₁ + u₂) v = symp u₁ v + symp u₂ v := by
  unfold symp; simp only [Pi.add_apply]; ring

lemma symp_add_right (u v₁ v₂ : Fin 4 → F) :
    symp u (v₁ + v₂) = symp u v₁ + symp u v₂ := by
  unfold symp; simp only [Pi.add_apply]; ring

lemma symp_smul_left (c : F) (u v : Fin 4 → F) :
    symp (c • u) v = c * symp u v := by
  unfold symp; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma symp_smul_right (c : F) (u v : Fin 4 → F) :
    symp u (c • v) = c * symp u v := by
  unfold symp; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Linear functional v -> symp u v. -/
def sympLin (u : Fin 4 → F) : (Fin 4 → F) →ₗ[F] F where
  toFun v := symp u v
  map_add' := symp_add_right u
  map_smul' c v := by simp [symp_smul_right]

lemma symp_nondeg (u : Fin 4 → F) (hu : u ≠ 0) : ∃ v : Fin 4 → F, symp u v ≠ 0 := by
  have hex : ∃ i : Fin 4, u i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hu (funext h)
  rcases hex with ⟨i, hi⟩
  fin_cases i
  · refine ⟨Pi.single 1 1, ?_⟩
    unfold symp
    dsimp at hi
    simp [hi]
  · refine ⟨Pi.single 0 1, ?_⟩
    unfold symp
    dsimp at hi
    simp [hi]
  · refine ⟨Pi.single 3 1, ?_⟩
    unfold symp
    dsimp at hi
    simp [hi]
  · refine ⟨Pi.single 2 1, ?_⟩
    unfold symp
    dsimp at hi
    simp [hi]

lemma sympLin_surjective (u : Fin 4 → F) (hu : u ≠ 0) :
    Function.Surjective (sympLin u) := by
  rcases symp_nondeg u hu with ⟨v, hv⟩
  intro c
  refine ⟨(c * (symp u v)⁻¹) • v, ?_⟩
  change symp u ((c * (symp u v)⁻¹) • v) = c
  rw [symp_smul_right]
  field_simp [hv]

/-- Orthogonal complement of u with respect to symp. -/
def perp (u : Fin 4 → F) : Submodule F (Fin 4 → F) :=
  LinearMap.ker (sympLin u)

lemma mem_perp_iff {u v : Fin 4 → F} : v ∈ perp u ↔ symp u v = 0 := Iff.rfl

lemma self_mem_perp (u : Fin 4 → F) : u ∈ perp u := symp_self u

lemma finrank_perp (u : Fin 4 → F) (hu : u ≠ 0) :
    Module.finrank F (perp u) = 3 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (sympLin u)
  have hrange : LinearMap.range (sympLin u) = ⊤ :=
    LinearMap.range_eq_top.mpr (sympLin_surjective u hu)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
  change 1 + Module.finrank F (perp u) = 4 at h1
  omega

lemma perp_ne_of_not_collinear {u v : Fin 4 → F} (hu : u ≠ 0)
    (hnc : ∀ c : F, v ≠ c • u) : perp u ≠ perp v := by
  intro heq
  rcases symp_nondeg u hu with ⟨w₀, hw₀⟩
  let c : F := symp v w₀ * (symp u w₀)⁻¹
  have hzero : ∀ w : Fin 4 → F, symp (v - c • u) w = 0 := by
    intro w
    let z : Fin 4 → F := w - (symp u w * (symp u w₀)⁻¹) • w₀
    have hz_u : z ∈ perp u := by
      change symp u z = 0
      dsimp only [z]
      rw [sub_eq_add_neg, symp_add_right, ← neg_smul, symp_smul_right]
      field_simp [hw₀]
      ring
    have hz_v : z ∈ perp v := heq ▸ hz_u
    change symp v z = 0 at hz_v
    dsimp only [z] at hz_v
    rw [sub_eq_add_neg, symp_add_right, ← neg_smul, symp_smul_right] at hz_v
    rw [sub_eq_add_neg, symp_add_left, ← neg_smul, symp_smul_left]
    dsimp only [c]
    have hvw : symp v w = symp u w * (symp u w₀)⁻¹ * symp v w₀ := by
      linear_combination hz_v
    rw [hvw]
    ring
  have hvc : v - c • u = 0 := by
    by_contra hne
    rcases symp_nondeg (v - c • u) hne with ⟨w, hw⟩
    exact hw (hzero w)
  exact hnc c (sub_eq_zero.mp hvc)

lemma finrank_perp_inf {u v : Fin 4 → F} (hu : u ≠ 0) (hv : v ≠ 0)
    (hnc : ∀ c : F, v ≠ c • u) :
    Module.finrank F (↥(perp u ⊓ perp v)) = 2 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (perp u) (perp v)
  rw [finrank_perp u hu, finrank_perp v hv] at h1
  have hne : perp u ≠ perp v := perp_ne_of_not_collinear hu hnc
  have hlt : perp u < perp u ⊔ perp v := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro hle
    have hsub : perp v ≤ perp u := le_sup_right.trans hle.symm.le
    have hfeq : Module.finrank F (perp v) = Module.finrank F (perp u) := by
      rw [finrank_perp v hv, finrank_perp u hu]
    exact hne (Submodule.eq_of_le_of_finrank_eq hsub hfeq).symm
  have hgt : 3 < Module.finrank F (↥(perp u ⊔ perp v)) := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_perp u hu] at this
    exact this
  have hle4 : Module.finrank F (↥(perp u ⊔ perp v)) ≤ 4 := by
    have := Submodule.finrank_le (perp u ⊔ perp v)
    rwa [Module.finrank_fin_fun] at this
  omega

/-- Card of a submodule W of Fin 4 -> F is q^(finrank W). -/
lemma card_submodule (W : Submodule F (Fin 4 → F)) [Fintype W] :
    Fintype.card W = (Fintype.card F) ^ (Module.finrank F W) := by
  exact Module.card_eq_pow_finrank (K := F) (V := W)

/-- Points of W(F): 1-dimensional subspaces of F^4. -/
def Point (F : Type*) [Field F] :=
  { p : Submodule F (Fin 4 → F) // Module.finrank F p = 1 }

/-- Lines of W(F): 2-dimensional totally isotropic subspaces of F^4. -/
def Line (F : Type*) [Field F] :=
  { ℓ : Submodule F (Fin 4 → F) // Module.finrank F ℓ = 2 ∧ ∀ u ∈ ℓ, ∀ v ∈ ℓ, symp u v = 0 }

noncomputable instance : Fintype (Point F) := by
  classical
  haveI : Finite (Submodule F (Fin 4 → F)) :=
    Finite.of_injective (fun W : Submodule F (Fin 4 → F) => (W : Set (Fin 4 → F)))
      (fun _ _ h => SetLike.ext' h)
  haveI : Finite (Point F) := Subtype.finite
  exact Fintype.ofFinite _

noncomputable instance : Fintype (Line F) := by
  classical
  haveI : Finite (Submodule F (Fin 4 → F)) :=
    Finite.of_injective (fun W : Submodule F (Fin 4 → F) => (W : Set (Fin 4 → F)))
      (fun _ _ h => SetLike.ext' h)
  haveI : Finite (Line F) := Subtype.finite
  exact Fintype.ofFinite _

lemma exists_ne_zero_of_point (p : Point F) : ∃ u : Fin 4 → F, u ∈ p.1 ∧ u ≠ 0 := by
  have hne : p.1 ≠ ⊥ := by
    intro h
    have := p.2
    rw [h, finrank_bot] at this
    omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

lemma span_eq_of_mem_point {p : Point F} {u : Fin 4 → F} (hu : u ∈ p.1) (hu0 : u ≠ 0) :
    Submodule.span F {u} = p.1 := by
  have hle : Submodule.span F {u} ≤ p.1 := (Submodule.span_singleton_le_iff_mem _ _).mpr hu
  have hdim : Module.finrank F (Submodule.span F {u}) = 1 := finrank_span_singleton hu0
  exact Submodule.eq_of_le_of_finrank_eq hle (hdim.trans p.2.symm)

/-- Count of 1-dim subspaces inside a submodule W of dimension d:
(q - 1) * card { p : Point F | p.1 <= W } = q^d - 1. -/
lemma card_points_le_submodule (W : Submodule F (Fin 4 → F)) :
    (Fintype.card F - 1) *
      (Finset.univ.filter (fun p : Point F => p.1 ≤ W)).card =
      (Fintype.card F) ^ (Module.finrank F W) - 1 := by
  classical
  let S : Finset (Fin 4 → F) := Finset.univ.filter (fun u => u ∈ W ∧ u ≠ 0)
  let P_W : Finset (Point F) := Finset.univ.filter (fun p : Point F => p.1 ≤ W)
  have hS_card : S.card = (Fintype.card F) ^ (Module.finrank F W) - 1 := by
    have hW_all : (Finset.univ.filter (fun u : Fin 4 → F => u ∈ W)).card =
        (Fintype.card F) ^ (Module.finrank F W) := by
      have h1 := Fintype.card_subtype (fun u : Fin 4 → F => u ∈ W)
      have h2 := card_submodule W
      exact h1.symm.trans h2
    have h0 : (0 : Fin 4 → F) ∈ Finset.univ.filter (fun u : Fin 4 → F => u ∈ W) := by
      simp [W.zero_mem]
    have hS_eq : S = (Finset.univ.filter (fun u : Fin 4 → F => u ∈ W)).erase 0 := by
      ext u
      simp [S, and_comm]
    rw [hS_eq, Finset.card_erase_of_mem h0, hW_all]
  let f : (Fin 4 → F) → Point F := fun u =>
    if hu : u ≠ 0 then ⟨Submodule.span F {u}, finrank_span_singleton hu⟩
    else ⟨Submodule.span F {Pi.single 0 1}, finrank_span_singleton (by
      intro h; have := congrFun h 0; simp at this)⟩
  have hf_eq : ∀ u (hu : u ≠ 0), f u = ⟨Submodule.span F {u}, finrank_span_singleton hu⟩ := by
    intro u hu; exact dif_pos hu
  have hmaps : ∀ u ∈ S, f u ∈ P_W := by
    intro u hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [hf_eq u hu.2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Submodule.span_singleton_le_iff_mem _ _).mpr hu.1⟩
  have hfib : ∀ p ∈ P_W, (S.filter (fun u => f u = p)).card = Fintype.card F - 1 := by
    intro p hp
    simp only [P_W, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hfib_eq : S.filter (fun u => f u = p) =
        (Finset.univ.filter (fun u : Fin 4 → F => u ∈ p.1)).erase 0 := by
      ext u
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hu0⟩, hfu⟩
        refine ⟨hu0, ?_⟩
        rw [hf_eq u hu0] at hfu
        have hsp : Submodule.span F {u} = p.1 := congrArg Subtype.val hfu
        rw [← hsp]
        exact Submodule.subset_span (Set.mem_singleton u)
      · rintro ⟨hu0, hup⟩
        refine ⟨⟨hp hup, hu0⟩, ?_⟩
        rw [hf_eq u hu0]
        exact Subtype.ext (span_eq_of_mem_point hup hu0)
    rw [hfib_eq]
    have h0p : (0 : Fin 4 → F) ∈ Finset.univ.filter (fun u : Fin 4 → F => u ∈ p.1) := by
      simp [p.1.zero_mem]
    rw [Finset.card_erase_of_mem h0p]
    have h1 := Fintype.card_subtype (fun u : Fin 4 → F => u ∈ p.1)
    have h2 := card_submodule p.1
    rw [p.2, pow_one] at h2
    rw [← h1, h2]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := P_W) hmaps
  rw [hS_card] at hsum
  have hsum2 : ∑ p ∈ P_W, (S.filter (fun u => f u = p)).card =
      P_W.card * (Fintype.card F - 1) := by
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  rw [hsum, hsum2, mul_comm]

lemma card_F_ge_two : 2 ≤ Fintype.card F := Fintype.one_lt_card

lemma card_point :
    Fintype.card (Point F) = (Fintype.card F + 1) * ((Fintype.card F) ^ 2 + 1) := by
  classical
  have h := card_points_le_submodule (⊤ : Submodule F (Fin 4 → F))
  have htop : (Finset.univ.filter (fun p : Point F => p.1 ≤ ⊤)).card = Fintype.card (Point F) := by
    simp
  rw [htop, finrank_top, Module.finrank_fin_fun] at h
  have hq : 2 ≤ Fintype.card F := card_F_ge_two
  have hpos : 0 < Fintype.card F - 1 := by omega
  have hfac : (Fintype.card F) ^ 4 - 1 =
      (Fintype.card F - 1) * ((Fintype.card F + 1) * ((Fintype.card F) ^ 2 + 1)) := by
    zify [show 1 ≤ Fintype.card F by omega, Nat.one_le_pow 4 (Fintype.card F) (by omega)]
    ring
  rw [hfac] at h
  exact Nat.eq_of_mul_eq_mul_left hpos h

lemma card_points_on_line (ℓ : Line F) :
    (Finset.univ.filter (fun p : Point F => p.1 ≤ ℓ.1)).card = Fintype.card F + 1 := by
  classical
  have h := card_points_le_submodule ℓ.1
  rw [ℓ.2.1] at h
  have hq : 2 ≤ Fintype.card F := card_F_ge_two
  have hpos : 0 < Fintype.card F - 1 := by omega
  have hfac : (Fintype.card F) ^ 2 - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) := by
    zify [show 1 ≤ Fintype.card F by omega, show 1 ≤ (Fintype.card F) ^ 2 by nlinarith]
    ring
  rw [hfac] at h
  exact Nat.eq_of_mul_eq_mul_left hpos h

/-- Symplectic orthogonality between two points. -/
def PointPerp (p₁ p₂ : Point F) : Prop :=
  ∀ u ∈ p₁.1, ∀ v ∈ p₂.1, symp u v = 0

lemma pointPerp_iff_of_mem {p₁ p₂ : Point F} {u₁ u₂ : Fin 4 → F}
    (h1 : u₁ ∈ p₁.1) (h10 : u₁ ≠ 0) (h2 : u₂ ∈ p₂.1) (h20 : u₂ ≠ 0) :
    PointPerp p₁ p₂ ↔ symp u₁ u₂ = 0 := by
  constructor
  · intro h; exact h u₁ h1 u₂ h2
  · intro h0 u hu v hv
    rw [← span_eq_of_mem_point h1 h10] at hu
    rw [← span_eq_of_mem_point h2 h20] at hv
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
    rw [symp_smul_left, symp_smul_right, h0, mul_zero, mul_zero]

lemma pointPerp_self (p : Point F) : PointPerp p p := by
  rcases exists_ne_zero_of_point p with ⟨u, hu, hu0⟩
  rw [pointPerp_iff_of_mem hu hu0 hu hu0]
  exact symp_self u

lemma pointPerp_symm {p₁ p₂ : Point F} (h : PointPerp p₁ p₂) : PointPerp p₂ p₁ := by
  intro u hu v hv
  rw [symp_skew, h v hv u hu, neg_zero]

lemma span_two_is_line {u v : Fin 4 → F} (hu : u ≠ 0) (hv : v ∉ Submodule.span F {u})
    (huv : symp u v = 0) :
    Module.finrank F (Submodule.span F ({u, v} : Set (Fin 4 → F))) = 2 ∧
    ∀ x ∈ Submodule.span F ({u, v} : Set (Fin 4 → F)),
      ∀ y ∈ Submodule.span F ({u, v} : Set (Fin 4 → F)), symp x y = 0 := by
  have hdim : Module.finrank F (Submodule.span F ({u, v} : Set (Fin 4 → F))) = 2 := by
    have hsp : Submodule.span F ({u, v} : Set (Fin 4 → F)) =
        Submodule.span F {u} ⊔ Submodule.span F {v} := by
      rw [Set.insert_eq, Submodule.span_union]
    rw [hsp]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {u}) (Submodule.span F {v})
    have hv0 : v ≠ 0 := fun h => hv (h ▸ Submodule.zero_mem _)
    rw [finrank_span_singleton hu, finrank_span_singleton hv0] at h1
    have hinf : Submodule.span F {u} ⊓ Submodule.span F {v} = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxu, hxv⟩
      rcases Submodule.mem_span_singleton.mp hxv with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        apply hv
        have : v = c⁻¹ • (c • v) := by simp [inv_smul_smul₀ hc]
        rw [this]
        exact Submodule.smul_mem _ _ hxu
    rw [hinf, finrank_bot] at h1
    omega
  refine ⟨hdim, ?_⟩
  intro x hx y hy
  rw [Set.insert_eq, Submodule.span_union, Submodule.mem_sup] at hx hy
  rcases hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hx₁ with ⟨a₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp hx₂ with ⟨a₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy₁ with ⟨b₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy₂ with ⟨b₂, rfl⟩
  rw [symp_add_left, symp_add_right, symp_add_right]
  simp only [symp_smul_left, symp_smul_right, symp_self, huv]
  rw [symp_skew u v, huv]
  ring

lemma card_lines_through_point (p : Point F) :
    (Finset.univ.filter (fun ℓ : Line F => p.1 ≤ ℓ.1)).card = Fintype.card F + 1 := by
  classical
  rcases exists_ne_zero_of_point p with ⟨u, hu, hu0⟩
  have hpu : p.1 = Submodule.span F {u} := (span_eq_of_mem_point hu hu0).symm
  let S : Finset (Fin 4 → F) := Finset.univ.filter (fun v => v ∈ perp u ∧ v ∉ p.1)
  let L_p : Finset (Line F) := Finset.univ.filter (fun ℓ : Line F => p.1 ≤ ℓ.1)
  have hS_card : S.card = (Fintype.card F) ^ 3 - Fintype.card F := by
    have hsub : Finset.univ.filter (fun v : Fin 4 → F => v ∈ p.1) ⊆
        Finset.univ.filter (fun v : Fin 4 → F => v ∈ perp u) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [hpu] at hv
      rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      change symp u (c • u) = 0
      rw [symp_smul_right, symp_self, mul_zero]
    have hS_eq : S = SDiff.sdiff (Finset.univ.filter (fun v : Fin 4 → F => v ∈ perp u))
        (Finset.univ.filter (fun v : Fin 4 → F => v ∈ p.1)) := by
      ext v; simp only [S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hS_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have h1 := (Fintype.card_subtype (fun v : Fin 4 → F => v ∈ perp u)).symm.trans
      (card_submodule (perp u))
    rw [finrank_perp u hu0] at h1
    have h2 := (Fintype.card_subtype (fun v : Fin 4 → F => v ∈ p.1)).symm.trans
      (card_submodule p.1)
    rw [p.2, pow_one] at h2
    rw [h1, h2]
  have hq : 2 ≤ Fintype.card F := card_F_ge_two
  have hS_nonempty : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : S.card = 0 := by simp [hemp]
    rw [hS_card] at h0
    have : Fintype.card F < (Fintype.card F) ^ 3 := by
      have h3 : (Fintype.card F) ^ 3 = Fintype.card F * (Fintype.card F) ^ 2 := by ring
      nlinarith
    omega
  rcases hS_nonempty with ⟨v_def, hv_def⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv_def
  let ℓ_def : Line F := ⟨Submodule.span F {u, v_def},
    span_two_is_line hu0 (hpu ▸ hv_def.2) hv_def.1⟩
  let g : (Fin 4 → F) → Line F := fun v =>
    if hv : v ∈ perp u ∧ v ∉ p.1 then
      ⟨Submodule.span F {u, v}, span_two_is_line hu0 (hpu ▸ hv.2) hv.1⟩
    else ℓ_def
  have hg_eq : ∀ v (hv : v ∈ perp u ∧ v ∉ p.1), g v = ⟨Submodule.span F {u, v}, span_two_is_line hu0 (hpu ▸ hv.2) hv.1⟩ := by
    intro v hv; exact dif_pos hv
  have hmaps : ∀ v ∈ S, g v ∈ L_p := by
    intro v hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [hg_eq v hv]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change p.1 ≤ Submodule.span F ({u, v} : Set (Fin 4 → F))
    rw [hpu]
    exact Submodule.span_mono (by simp)
  have hfib : ∀ ℓ ∈ L_p,
      (S.filter (fun v => g v = ℓ)).card = (Fintype.card F) ^ 2 - Fintype.card F := by
    intro ℓ hℓ
    simp only [L_p, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    have hfib_eq : S.filter (fun v => g v = ℓ) =
        SDiff.sdiff (Finset.univ.filter (fun v : Fin 4 → F => v ∈ ℓ.1))
          (Finset.univ.filter (fun v : Fin 4 → F => v ∈ p.1)) := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · rintro ⟨hv, hgv⟩
        rw [hg_eq v hv] at hgv
        have hsp : Submodule.span F {u, v} = ℓ.1 := congrArg Subtype.val hgv
        refine ⟨?_, hv.2⟩
        rw [← hsp]
        exact Submodule.subset_span (by simp)
      · rintro ⟨hvℓ, hvp⟩
        have hv_perp : v ∈ perp u := ℓ.2.2 u (hℓ hu) v hvℓ
        refine ⟨⟨hv_perp, hvp⟩, ?_⟩
        rw [hg_eq v ⟨hv_perp, hvp⟩]
        apply Subtype.ext
        have hle : Submodule.span F ({u, v} : Set (Fin 4 → F)) ≤ ℓ.1 := by
          rw [Submodule.span_le]
          intro x hx
          rcases hx with rfl | rfl
          · exact hℓ hu
          · exact hvℓ
        have hdim := (span_two_is_line hu0 (hpu ▸ hvp) hv_perp).1
        exact Submodule.eq_of_le_of_finrank_eq hle (hdim.trans ℓ.2.1.symm)
    rw [hfib_eq]
    have hsub : Finset.univ.filter (fun v : Fin 4 → F => v ∈ p.1) ⊆
        Finset.univ.filter (fun v : Fin 4 → F => v ∈ ℓ.1) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hℓ hv
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have h1 := (Fintype.card_subtype (fun v : Fin 4 → F => v ∈ ℓ.1)).symm.trans
      (card_submodule ℓ.1)
    rw [ℓ.2.1] at h1
    have h2 := (Fintype.card_subtype (fun v : Fin 4 → F => v ∈ p.1)).symm.trans
      (card_submodule p.1)
    rw [p.2, pow_one] at h2
    rw [h1, h2]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := S) (t := L_p) hmaps
  rw [hS_card] at hsum
  have hsum2 : ∑ ℓ ∈ L_p, (S.filter (fun v => g v = ℓ)).card =
      L_p.card * ((Fintype.card F) ^ 2 - Fintype.card F) := by
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  rw [hsum2] at hsum
  have hpos : 0 < (Fintype.card F) ^ 2 - Fintype.card F := by
    have : Fintype.card F < (Fintype.card F) ^ 2 := by nlinarith
    omega
  have hfac : (Fintype.card F) ^ 3 - Fintype.card F =
      (Fintype.card F + 1) * ((Fintype.card F) ^ 2 - Fintype.card F) := by
    zify [show Fintype.card F ≤ (Fintype.card F) ^ 2 by nlinarith,
          show Fintype.card F ≤ (Fintype.card F) ^ 3 by
            have h3 : (Fintype.card F) ^ 3 = Fintype.card F * (Fintype.card F) ^ 2 := by ring
            nlinarith]
    ring
  rw [hfac] at hsum
  exact Nat.eq_of_mul_eq_mul_right hpos hsum.symm

lemma card_line :
    Fintype.card (Line F) = (Fintype.card F + 1) * ((Fintype.card F) ^ 2 + 1) := by
  classical
  have hdouble :
      ∑ p : Point F, (Finset.univ.filter (fun ℓ : Line F => p.1 ≤ ℓ.1)).card =
      ∑ ℓ : Line F, (Finset.univ.filter (fun p : Point F => p.1 ≤ ℓ.1)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  simp_rw [card_lines_through_point, card_points_on_line] at hdouble
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hdouble
  have hpos : 0 < Fintype.card F + 1 := Nat.succ_pos _
  have heq : Fintype.card (Point F) = Fintype.card (Line F) :=
    Nat.eq_of_mul_eq_mul_right hpos hdouble
  rw [← heq, card_point]

lemma card_lines_through_two_points {p₁ p₂ : Point F} (hne : p₁ ≠ p₂) :
    (Finset.univ.filter (fun ℓ : Line F => p₁.1 ≤ ℓ.1 ∧ p₂.1 ≤ ℓ.1)).card =
      if PointPerp p₁ p₂ then 1 else 0 := by
  classical
  rcases exists_ne_zero_of_point p₁ with ⟨u₁, hu₁, hu₁0⟩
  rcases exists_ne_zero_of_point p₂ with ⟨u₂, hu₂, hu₂0⟩
  have hp1 : p₁.1 = Submodule.span F {u₁} := (span_eq_of_mem_point hu₁ hu₁0).symm
  have hp2 : p₂.1 = Submodule.span F {u₂} := (span_eq_of_mem_point hu₂ hu₂0).symm
  have hu₂_not : u₂ ∉ Submodule.span F {u₁} := by
    intro hmem
    have hsp : Submodule.span F {u₂} = p₁.1 := span_eq_of_mem_point (hp1 ▸ hmem) hu₂0
    exact hne (Subtype.ext (hp2.trans hsp).symm)
  by_cases hperp : PointPerp p₁ p₂
  · rw [if_pos hperp]
    have huv : symp u₁ u₂ = 0 := hperp u₁ hu₁ u₂ hu₂
    let ℓ₀ : Line F := ⟨Submodule.span F {u₁, u₂}, span_two_is_line hu₁0 hu₂_not huv⟩
    have hset : Finset.univ.filter (fun ℓ : Line F => p₁.1 ≤ ℓ.1 ∧ p₂.1 ≤ ℓ.1) = {ℓ₀} := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        apply Subtype.ext
        have hle : ℓ₀.1 ≤ ℓ.1 := by
          dsimp only [ℓ₀]
          rw [Submodule.span_le]
          intro x hx
          rcases hx with rfl | rfl
          · exact h1 hu₁
          · exact h2 hu₂
        exact (Submodule.eq_of_le_of_finrank_eq hle (ℓ₀.2.1.trans ℓ.2.1.symm)).symm
      · rintro rfl
        refine ⟨?_, ?_⟩
        · rw [hp1]; exact Submodule.span_mono (by simp)
        · rw [hp2]; exact Submodule.span_mono (by simp)
    rw [hset, Finset.card_singleton]
  · rw [if_neg hperp]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ℓ _ ⟨h1, h2⟩
    apply hperp
    rw [pointPerp_iff_of_mem hu₁ hu₁0 hu₂ hu₂0]
    exact ℓ.2.2 u₁ (h1 hu₁) u₂ (h2 hu₂)

/-- Number of points p₃ with PointPerp p₁ p₃ ∧ PointPerp p₂ p₃. -/
lemma card_common_perp (p₁ p₂ : Point F) :
    (Finset.univ.filter (fun p₃ : Point F => PointPerp p₁ p₃ ∧ PointPerp p₂ p₃)).card =
      if p₁ = p₂ then (Fintype.card F) ^ 2 + Fintype.card F + 1 else Fintype.card F + 1 := by
  classical
  rcases exists_ne_zero_of_point p₁ with ⟨u₁, hu₁, hu₁0⟩
  rcases exists_ne_zero_of_point p₂ with ⟨u₂, hu₂, hu₂0⟩
  have hq : 2 ≤ Fintype.card F := card_F_ge_two
  have hpos : 0 < Fintype.card F - 1 := by omega
  by_cases heq : p₁ = p₂
  · subst heq
    rw [if_pos rfl]
    have hfilt : Finset.univ.filter (fun p₃ : Point F => PointPerp p₁ p₃ ∧ PointPerp p₁ p₃) =
        Finset.univ.filter (fun p₃ : Point F => p₃.1 ≤ perp u₁) := by
      ext p₃
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self]
      rcases exists_ne_zero_of_point p₃ with ⟨u₃, hu₃, hu₃0⟩
      rw [pointPerp_iff_of_mem hu₁ hu₁0 hu₃ hu₃0, ← span_eq_of_mem_point hu₃ hu₃0,
          Submodule.span_singleton_le_iff_mem]
      rfl
    rw [hfilt]
    have h := card_points_le_submodule (perp u₁)
    rw [finrank_perp u₁ hu₁0] at h
    have hfac : (Fintype.card F) ^ 3 - 1 =
        (Fintype.card F - 1) * ((Fintype.card F) ^ 2 + Fintype.card F + 1) := by
      zify [show 1 ≤ Fintype.card F by omega, Nat.one_le_pow 3 (Fintype.card F) (by omega)]
      ring
    rw [hfac] at h
    exact Nat.eq_of_mul_eq_mul_left hpos h
  · rw [if_neg heq]
    have hnc : ∀ c : F, u₂ ≠ c • u₁ := by
      intro c hc
      have hmem : u₂ ∈ p₁.1 := hc ▸ Submodule.smul_mem p₁.1 c hu₁
      have hsp : Submodule.span F {u₂} = p₁.1 := span_eq_of_mem_point hmem hu₂0
      have hsp2 : Submodule.span F {u₂} = p₂.1 := span_eq_of_mem_point hu₂ hu₂0
      exact heq (Subtype.ext (hsp.symm.trans hsp2))
    have hfilt : Finset.univ.filter (fun p₃ : Point F => PointPerp p₁ p₃ ∧ PointPerp p₂ p₃) =
        Finset.univ.filter (fun p₃ : Point F => p₃.1 ≤ perp u₁ ⊓ perp u₂) := by
      ext p₃
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_inf_iff]
      rcases exists_ne_zero_of_point p₃ with ⟨u₃, hu₃, hu₃0⟩
      rw [pointPerp_iff_of_mem hu₁ hu₁0 hu₃ hu₃0, pointPerp_iff_of_mem hu₂ hu₂0 hu₃ hu₃0,
          ← span_eq_of_mem_point hu₃ hu₃0, Submodule.span_singleton_le_iff_mem,
          Submodule.span_singleton_le_iff_mem]
      rfl
    rw [hfilt]
    have h := card_points_le_submodule (perp u₁ ⊓ perp u₂)
    rw [finrank_perp_inf hu₁0 hu₂0 hnc] at h
    have hfac : (Fintype.card F) ^ 2 - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) := by
      zify [show 1 ≤ Fintype.card F by omega, Nat.one_le_pow 2 (Fintype.card F) (by omega)]
      ring
    rw [hfac] at h
    exact Nat.eq_of_mul_eq_mul_left hpos h

end Geometry

section Matrices

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Point-line incidence matrix N of W(F). -/
noncomputable def incMat (F : Type*) [Field F] : Matrix (Point F) (Line F) ℝ :=
  Matrix.of (fun p ℓ => by classical exact if p.1 ≤ ℓ.1 then (1 : ℝ) else 0)

/-- Collinearity matrix B = N * N^T. -/
noncomputable def Bmat (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Point F) (Point F) ℝ :=
  incMat F * (incMat F)ᵀ

/-- Orthogonality indicator matrix C (1 if PointPerp p₁ p₂, else 0). -/
noncomputable def Cmat (F : Type*) [Field F] : Matrix (Point F) (Point F) ℝ :=
  Matrix.of (fun p₁ p₂ => by classical exact if PointPerp p₁ p₂ then (1 : ℝ) else 0)

/-- All-ones matrix on a type. -/
def Jmat (α : Type*) : Matrix α α ℝ := Matrix.of (fun _ _ => (1 : ℝ))

lemma Bmat_eq_q_one_add_Cmat :
    Bmat F = (Fintype.card F : ℝ) • (1 : Matrix (Point F) (Point F) ℝ) + Cmat F := by
  classical
  ext p₁ p₂
  unfold Bmat incMat Cmat
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hsum : ∑ ℓ : Line F, (if p₁.1 ≤ ℓ.1 then (1 : ℝ) else 0) *
      (if p₂.1 ≤ ℓ.1 then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun ℓ : Line F => p₁.1 ≤ ℓ.1 ∧ p₂.1 ≤ ℓ.1)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro ℓ _
    by_cases h1 : p₁.1 ≤ ℓ.1 <;> by_cases h2 : p₂.1 ≤ ℓ.1 <;> simp [h1, h2]
  rw [hsum]
  by_cases heq : p₁ = p₂
  · subst heq
    have hfilt : Finset.univ.filter (fun ℓ : Line F => p₁.1 ≤ ℓ.1 ∧ p₁.1 ≤ ℓ.1) =
        Finset.univ.filter (fun ℓ : Line F => p₁.1 ≤ ℓ.1) := by
      ext ℓ; simp
    rw [hfilt, card_lines_through_point, if_pos rfl, if_pos (pointPerp_self p₁)]
    push_cast; ring
  · rw [card_lines_through_two_points heq, if_neg heq]
    by_cases hp : PointPerp p₁ p₂ <;> simp [hp]

lemma Cmat_mul_Cmat :
    Cmat F * Cmat F = ((Fintype.card F : ℝ) ^ 2) • (1 : Matrix (Point F) (Point F) ℝ) +
      ((Fintype.card F : ℝ) + 1) • Jmat (Point F) := by
  classical
  ext p₁ p₂
  unfold Cmat Jmat
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hsum : ∑ p₃ : Point F, (if PointPerp p₁ p₃ then (1 : ℝ) else 0) *
      (if PointPerp p₃ p₂ then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun p₃ : Point F => PointPerp p₁ p₃ ∧ PointPerp p₂ p₃)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p₃ _
    have hsym : PointPerp p₃ p₂ ↔ PointPerp p₂ p₃ := ⟨pointPerp_symm, pointPerp_symm⟩
    by_cases h1 : PointPerp p₁ p₃ <;> by_cases h2 : PointPerp p₂ p₃ <;> simp [h1, h2, hsym]
  rw [hsum, card_common_perp]
  by_cases heq : p₁ = p₂ <;> simp [heq] <;> ring

lemma Bmat_mul_Bmat :
    Bmat F * Bmat F = (2 * (Fintype.card F : ℝ)) • Bmat F +
      ((Fintype.card F : ℝ) + 1) • Jmat (Point F) := by
  have hBC : Cmat F = Bmat F - (Fintype.card F : ℝ) • 1 := by
    rw [Bmat_eq_q_one_add_Cmat]; abel
  have h1 : Bmat F * Bmat F =
      ((Fintype.card F : ℝ) • (1 : Matrix (Point F) (Point F) ℝ) + Cmat F) *
      ((Fintype.card F : ℝ) • (1 : Matrix (Point F) (Point F) ℝ) + Cmat F) := by
    rw [← Bmat_eq_q_one_add_Cmat]
  rw [h1]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, Cmat_mul_Cmat]
  rw [hBC]
  ext p₁ p₂
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

lemma incMat_mulVec_one :
    (incMat F).mulVec (fun _ => (1 : ℝ)) = fun _ => ((Fintype.card F : ℝ) + 1) := by
  classical
  ext p
  simp only [Matrix.mulVec, dotProduct, incMat, Matrix.of_apply, mul_one]
  have h := card_lines_through_point p
  rw [Finset.card_filter] at h
  have hcast : ∑ ℓ : Line F, (if p.1 ≤ ℓ.1 then (1 : ℝ) else 0) =
      ((∑ ℓ : Line F, if p.1 ≤ ℓ.1 then 1 else 0 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro ℓ _
    split_ifs <;> simp
  rw [hcast, h]
  push_cast; rfl

lemma incMat_transpose_mulVec_one :
    (incMat F)ᵀ.mulVec (fun _ => (1 : ℝ)) = fun _ => ((Fintype.card F : ℝ) + 1) := by
  classical
  ext ℓ
  simp only [Matrix.mulVec, dotProduct, incMat, Matrix.transpose_apply, Matrix.of_apply, mul_one]
  have h := card_points_on_line ℓ
  rw [Finset.card_filter] at h
  have hcast : ∑ p : Point F, (if p.1 ≤ ℓ.1 then (1 : ℝ) else 0) =
      ((∑ p : Point F, if p.1 ≤ ℓ.1 then 1 else 0 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp
  rw [hcast, h]
  push_cast; rfl

lemma Bmat_mul_Jmat :
    Bmat F * Jmat (Point F) = (((Fintype.card F : ℝ) + 1) ^ 2) • Jmat (Point F) := by
  ext p₁ p₂
  unfold Bmat Jmat
  rw [Matrix.mul_assoc]
  have h1 : (incMat F)ᵀ * Matrix.of (fun (_ _ : Point F) => (1 : ℝ)) =
      Matrix.of (fun _ _ => ((Fintype.card F : ℝ) + 1)) := by
    ext ℓ p
    have := congrFun (incMat_transpose_mulVec_one (F := F)) ℓ
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  rw [h1]
  have h2 := congrFun (incMat_mulVec_one (F := F)) p₁
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
  simp only [Matrix.mulVec, dotProduct, mul_one] at h2
  calc ∑ ℓ : Line F, incMat F p₁ ℓ * ((Fintype.card F : ℝ) + 1)
      = (∑ ℓ : Line F, incMat F p₁ ℓ) * ((Fintype.card F : ℝ) + 1) := by rw [Finset.sum_mul]
    _ = ((Fintype.card F : ℝ) + 1) * ((Fintype.card F : ℝ) + 1) := by rw [h2]
    _ = ((Fintype.card F : ℝ) + 1) ^ 2 := by ring

lemma Bmat_transpose : (Bmat F)ᵀ = Bmat F := by
  unfold Bmat
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

lemma Jmat_mul_Bmat :
    Jmat (Point F) * Bmat F = (((Fintype.card F : ℝ) + 1) ^ 2) • Jmat (Point F) := by
  have h := congrArg Matrix.transpose (Bmat_mul_Jmat (F := F))
  rw [Matrix.transpose_mul, Bmat_transpose, Matrix.transpose_smul] at h
  have hJT : (Jmat (Point F))ᵀ = Jmat (Point F) := by ext i j; rfl
  rwa [hJT] at h

lemma Jmat_mul_Jmat {α : Type*} [Fintype α] :
    Jmat α * Jmat α = (Fintype.card α : ℝ) • Jmat α := by
  ext i j
  simp [Jmat, Matrix.mul_apply]

/-- Bipartite adjacency matrix A of W(F) on Point F ⊕ Line F. -/
noncomputable def adjMat (F : Type*) [Field F] :
    Matrix (Point F ⊕ Line F) (Point F ⊕ Line F) ℝ :=
  Matrix.fromBlocks 0 (incMat F) (incMat F)ᵀ 0

/-- Shifted matrix M = k I - A + (1/2) J. -/
noncomputable def Mmat (F : Type*) [Field F] (k : ℕ) :
    Matrix (Point F ⊕ Line F) (Point F ⊕ Line F) ℝ :=
  (k : ℝ) • 1 - adjMat F + (1 / 2 : ℝ) • Jmat (Point F ⊕ Line F)

/-- Normalized Gram matrix G = (2 / (2k + 1)) • M. -/
noncomputable def Gmat (F : Type*) [Field F] (k : ℕ) :
    Matrix (Point F ⊕ Line F) (Point F ⊕ Line F) ℝ :=
  (2 / (2 * (k : ℝ) + 1)) • Mmat F k

lemma adjMat_transpose : (adjMat F)ᵀ = adjMat F := by
  unfold adjMat
  rw [Matrix.fromBlocks_transpose]
  simp

lemma Mmat_transpose (k : ℕ) : (Mmat F k)ᵀ = Mmat F k := by
  unfold Mmat
  have hJT : (Jmat (Point F ⊕ Line F))ᵀ = Jmat (Point F ⊕ Line F) := by ext i j; rfl
  simp [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul, adjMat_transpose, hJT]

lemma Gmat_diag (k : ℕ) (x : Point F ⊕ Line F) : Gmat F k x x = 1 := by
  unfold Gmat Mmat adjMat Jmat
  have hden : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  cases x with
  | inl p =>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, Matrix.of_apply, smul_eq_mul]
    field_simp [hden]
    ring
  | inr ℓ =>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply, smul_eq_mul]
    field_simp [hden]
    ring

lemma Gmat_off_diag (k : ℕ) {x y : Point F ⊕ Line F} (hxy : x ≠ y) :
    |Gmat F k x y| = 1 / (2 * (k : ℝ) + 1) := by
  classical
  unfold Gmat Mmat adjMat Jmat incMat
  have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hA01 : (Matrix.fromBlocks (0 : Matrix (Point F) (Point F) ℝ)
      (Matrix.of (fun p ℓ => if p.1 ≤ ℓ.1 then (1 : ℝ) else 0))
      (Matrix.of (fun p ℓ => if p.1 ≤ ℓ.1 then (1 : ℝ) else 0))ᵀ 0) x y = 0 ∨
      (Matrix.fromBlocks (0 : Matrix (Point F) (Point F) ℝ)
      (Matrix.of (fun p ℓ => if p.1 ≤ ℓ.1 then (1 : ℝ) else 0))
      (Matrix.of (fun p ℓ => if p.1 ≤ ℓ.1 then (1 : ℝ) else 0))ᵀ 0) x y = 1 := by
    rcases x with p | ℓ <;> rcases y with p2 | ℓ2
    · simp [Matrix.fromBlocks_apply₁₁]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      by_cases hle : p.1 ≤ ℓ2.1 <;> simp [hle]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.of_apply]
      by_cases hle : p2.1 ≤ ℓ.1 <;> simp [hle]
    · simp [Matrix.fromBlocks_apply₂₂]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_ne hxy,
    Matrix.of_apply, smul_eq_mul, mul_zero, zero_sub]
  rcases hA01 with h0 | h1
  · rw [h0]
    have heq : 2 / (2 * (k : ℝ) + 1) * (-0 + 1 / 2 * 1) = 1 / (2 * (k : ℝ) + 1) := by
      field_simp [ne_of_gt hpos]; ring
    rw [heq, abs_of_pos (one_div_pos.mpr hpos)]
  · rw [h1]
    have heq : 2 / (2 * (k : ℝ) + 1) * (-1 + 1 / 2 * 1) = -(1 / (2 * (k : ℝ) + 1)) := by
      field_simp [ne_of_gt hpos]; ring
    rw [heq, abs_neg, abs_of_pos (one_div_pos.mpr hpos)]

/-- Elementary PSD proof for Mmat F k when k^2 = 2 * |F| (no spectral theorem). -/
lemma Mmat_posSemidef (k : ℕ) (hk2 : k ^ 2 = 2 * Fintype.card F) :
    (Mmat F k).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using Mmat_transpose (F := F) k
  · intro x
    let u : Point F → ℝ := fun p => x (Sum.inl p)
    let w : Line F → ℝ := fun ℓ => x (Sum.inr ℓ)
    let q : ℝ := (Fintype.card F : ℝ)
    let n : ℝ := (Fintype.card (Point F) : ℝ)
    have hn_eq : n = (q + 1) * (q ^ 2 + 1) := by
      dsimp only [n, q]
      rw [card_point]; push_cast; ring
    have hnL_eq : (Fintype.card (Line F) : ℝ) = n := by
      dsimp only [n]; rw [card_point, card_line]
    have hq_ge : (2 : ℝ) ≤ q := by
      dsimp only [q]; exact_mod_cast (card_F_ge_two (F := F))
    have hn_pos : (0 : ℝ) < n := by rw [hn_eq]; positivity
    have hn0 : (Fintype.card (Point F) : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hk2_r : (k : ℝ) ^ 2 = 2 * q := by dsimp only [q]; exact_mod_cast hk2
    let c₁ : ℝ := (∑ p : Point F, u p) / n
    let c₂ : ℝ := (∑ ℓ : Line F, w ℓ) / n
    let u₀ : Point F → ℝ := fun p => u p - c₁
    let w₀ : Line F → ℝ := fun ℓ => w ℓ - c₂
    have hu₀_sum : ∑ p : Point F, u₀ p = 0 := by
      simp only [u₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [c₁, n]
      field_simp [hn0]
      ring
    have hw₀_sum : ∑ ℓ : Line F, w₀ ℓ = 0 := by
      simp only [w₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hnL_eq]
      dsimp only [c₂, n]
      field_simp [hn0]
      ring
    have hu_sq : ∑ p : Point F, u p * u p = n * c₁ ^ 2 + ∑ p : Point F, u₀ p * u₀ p := by
      have h1 : ∀ p : Point F, u p * u p = u₀ p * u₀ p + 2 * c₁ * u₀ p + c₁ ^ 2 := by
        intro p; dsimp only [u₀]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hu₀_sum, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [n]; ring
    have hw_sq : ∑ ℓ : Line F, w ℓ * w ℓ = n * c₂ ^ 2 + ∑ ℓ : Line F, w₀ ℓ * w₀ ℓ := by
      have h1 : ∀ ℓ : Line F, w ℓ * w ℓ = w₀ ℓ * w₀ ℓ + 2 * c₂ * w₀ ℓ + c₂ ^ 2 := by
        intro ℓ; dsimp only [w₀]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hw₀_sum, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hnL_eq]
      ring
    have hNw_const : ∑ p : Point F, u₀ p * ((incMat F).mulVec (fun _ => c₂) p) = 0 := by
      have h1 : ∀ p, (incMat F).mulVec (fun _ => c₂) p = c₂ * (q + 1) := by
        intro p
        have hrow := congrFun (incMat_mulVec_one (F := F)) p
        simp only [Matrix.mulVec, dotProduct, mul_one] at hrow ⊢
        calc ∑ ℓ : Line F, incMat F p ℓ * c₂
            = (∑ ℓ : Line F, incMat F p ℓ) * c₂ := by rw [Finset.sum_mul]
          _ = (q + 1) * c₂ := by rw [hrow]
          _ = c₂ * (q + 1) := by ring
      simp_rw [h1, ← Finset.sum_mul, hu₀_sum, zero_mul]
    have hNu_const : ∑ ℓ : Line F, w₀ ℓ * ((incMat F)ᵀ.mulVec (fun _ => c₁) ℓ) = 0 := by
      have h1 : ∀ ℓ, (incMat F)ᵀ.mulVec (fun _ => c₁) ℓ = c₁ * (q + 1) := by
        intro ℓ
        have hcol := congrFun (incMat_transpose_mulVec_one (F := F)) ℓ
        simp only [Matrix.mulVec, dotProduct, mul_one] at hcol ⊢
        calc ∑ p : Point F, (incMat F)ᵀ ℓ p * c₁
            = (∑ p : Point F, (incMat F)ᵀ ℓ p) * c₁ := by rw [Finset.sum_mul]
          _ = (q + 1) * c₁ := by rw [hcol]
          _ = c₁ * (q + 1) := by ring
      simp_rw [h1, ← Finset.sum_mul, hw₀_sum, zero_mul]
    have huNw : dotProduct u ((incMat F).mulVec w) =
        n * (q + 1) * c₁ * c₂ + dotProduct u₀ ((incMat F).mulVec w₀) := by
      have hu_eq : u = u₀ + fun _ => c₁ := by ext p; simp [u₀]
      have hw_eq : w = w₀ + fun _ => c₂ := by ext ℓ; simp [w₀]
      rw [hu_eq, hw_eq, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
      have hcross1 : dotProduct u₀ ((incMat F).mulVec (fun _ => c₂)) = 0 := hNw_const
      have hcross2 : dotProduct (fun _ => c₁) ((incMat F).mulVec w₀) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        simpa [dotProduct, mul_comm] using hNu_const
      have hconst : dotProduct (fun _ => c₁) ((incMat F).mulVec (fun _ => c₂)) =
          n * (q + 1) * c₁ * c₂ := by
        have h1 : ∀ p, (incMat F).mulVec (fun _ => c₂) p = c₂ * (q + 1) := by
          intro p
          have hrow := congrFun (incMat_mulVec_one (F := F)) p
          simp only [Matrix.mulVec, dotProduct, mul_one] at hrow ⊢
          rw [← Finset.sum_mul, hrow]; ring
        simp only [dotProduct, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [n]; ring
      rw [hcross1, hcross2, hconst]; ring
    have hquad : dotProduct (star x) ((Mmat F k).mulVec x) =
        (n / 2) * (((k : ℝ) - (q + 1) + n) * (c₁ + c₂) ^ 2 +
                   ((k : ℝ) + q + 1) * (c₁ - c₂) ^ 2) +
        ((k : ℝ) * (dotProduct u₀ u₀ + dotProduct w₀ w₀) -
         2 * dotProduct u₀ ((incMat F).mulVec w₀)) := by
      simp only [star_trivial, Mmat, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hx1 : dotProduct x x = dotProduct u u + dotProduct w w := by
        simp [dotProduct, Fintype.sum_sum_type, u, w]
      have hxA : dotProduct x ((adjMat F).mulVec x) = 2 * dotProduct u ((incMat F).mulVec w) := by
        simp only [dotProduct, Fintype.sum_sum_type, Matrix.mulVec, adjMat,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
          zero_add, add_zero, u, w]
        have hsym : ∑ ℓ : Line F, w ℓ * ∑ p : Point F, (incMat F)ᵀ ℓ p * u p =
            ∑ p : Point F, u p * ∑ ℓ : Line F, incMat F p ℓ * w ℓ := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro ℓ _
          simp only [Matrix.transpose_apply]; ring
        rw [hsym]; ring
      have hxJ : dotProduct x ((Jmat (Point F ⊕ Line F)).mulVec x) = n ^ 2 * (c₁ + c₂) ^ 2 := by
        have hsumx : ∑ z : Point F ⊕ Line F, x z = n * (c₁ + c₂) := by
          rw [Fintype.sum_sum_type]
          have h1 : ∑ p : Point F, u p = n * c₁ := by
            dsimp only [c₁]; field_simp [ne_of_gt hn_pos]
          have h2 : ∑ ℓ : Line F, w ℓ = n * c₂ := by
            dsimp only [c₂]; field_simp [ne_of_gt hn_pos]
          change (∑ p : Point F, u p) + (∑ ℓ : Line F, w ℓ) = n * (c₁ + c₂)
          rw [h1, h2]; ring
        have hJmv : ∀ z, (Jmat (Point F ⊕ Line F)).mulVec x z = n * (c₁ + c₂) := by
          intro z
          simp only [Matrix.mulVec, dotProduct, Jmat, Matrix.of_apply, one_mul, hsumx]
        simp only [dotProduct, hJmv, ← Finset.sum_mul, hsumx]; ring
      rw [hx1, hxA, hxJ, huNw]
      have hu_dot : dotProduct u u = n * c₁ ^ 2 + dotProduct u₀ u₀ := hu_sq
      have hw_dot : dotProduct w w = n * c₂ ^ 2 + dotProduct w₀ w₀ := hw_sq
      rw [hu_dot, hw_dot]
      ring
    rw [hquad]
    have hQ1 : 0 ≤ (n / 2) * (((k : ℝ) - (q + 1) + n) * (c₁ + c₂) ^ 2 +
                               ((k : ℝ) + q + 1) * (c₁ - c₂) ^ 2) := by
      have hcoeff1 : 0 ≤ (k : ℝ) - (q + 1) + n := by
        rw [hn_eq]; nlinarith
      have hcoeff2 : 0 ≤ (k : ℝ) + q + 1 := by positivity
      positivity
    have hQ2 : 0 ≤ (k : ℝ) * (dotProduct u₀ u₀ + dotProduct w₀ w₀) -
        2 * dotProduct u₀ ((incMat F).mulVec w₀) := by
      let y : Line F → ℝ := (incMat F)ᵀ.mulVec u₀
      have hJ_u₀ : (Jmat (Point F)).mulVec u₀ = 0 := by
        ext p
        simp [Matrix.mulVec, dotProduct, Jmat, hu₀_sum]
      have hB2_u₀ : (Bmat F).mulVec ((Bmat F).mulVec u₀) = ((k : ℝ) ^ 2) • (Bmat F).mulVec u₀ := by
        rw [Matrix.mulVec_mulVec, Bmat_mul_Bmat, Matrix.add_mulVec, Matrix.smul_mulVec,
            Matrix.smul_mulVec, hJ_u₀, smul_zero, add_zero, hk2_r]
      have hy_sq : dotProduct y y = dotProduct u₀ ((Bmat F).mulVec u₀) := by
        dsimp only [y, Bmat]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        simp [Matrix.vecMul_transpose, dotProduct, mul_comm]
      have hBu_sq : dotProduct ((Bmat F).mulVec u₀) ((Bmat F).mulVec u₀) =
          (k : ℝ) ^ 2 * dotProduct y y := by
        rw [hy_sq]
        calc dotProduct ((Bmat F).mulVec u₀) ((Bmat F).mulVec u₀)
            = dotProduct u₀ ((Bmat F)ᵀ.mulVec ((Bmat F).mulVec u₀)) := by
              rw [Matrix.dotProduct_mulVec u₀ (Bmat F)ᵀ, Matrix.vecMul_transpose]
          _ = dotProduct u₀ ((Bmat F).mulVec ((Bmat F).mulVec u₀)) := by rw [Bmat_transpose]
          _ = dotProduct u₀ (((k : ℝ) ^ 2) • (Bmat F).mulVec u₀) := by rw [hB2_u₀]
          _ = (k : ℝ) ^ 2 * dotProduct u₀ ((Bmat F).mulVec u₀) := by
              rw [dotProduct_smul, smul_eq_mul]
      have hcs1 : (dotProduct y y) ^ 2 ≤ dotProduct u₀ u₀ * ((k : ℝ) ^ 2 * dotProduct y y) := by
        rw [← hBu_sq, hy_sq]
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u₀ ((Bmat F).mulVec u₀)
        simpa [dotProduct, sq] using h
      have hy_nonneg : 0 ≤ dotProduct y y :=
        Finset.sum_nonneg (fun i _ => mul_self_nonneg (y i))
      have hy_le : dotProduct y y ≤ (k : ℝ) ^ 2 * dotProduct u₀ u₀ := by
        rcases eq_or_lt_of_le hy_nonneg with h0 | hpos
        · rw [← h0]
          have : 0 ≤ dotProduct u₀ u₀ := Finset.sum_nonneg (fun i _ => mul_self_nonneg (u₀ i))
          positivity
        · nlinarith
      have hdot_yw : dotProduct u₀ ((incMat F).mulVec w₀) = dotProduct y w₀ := by
        dsimp only [y]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hcs2 : (dotProduct y w₀) ^ 2 ≤ dotProduct y y * dotProduct w₀ w₀ := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y w₀
        simpa [dotProduct, sq] using h
      have hw0_nonneg : 0 ≤ dotProduct w₀ w₀ :=
        Finset.sum_nonneg (fun i _ => mul_self_nonneg (w₀ i))
      have hu0_nonneg : 0 ≤ dotProduct u₀ u₀ :=
        Finset.sum_nonneg (fun i _ => mul_self_nonneg (u₀ i))
      have hsq_bound : (2 * dotProduct y w₀) ^ 2 ≤
          ((k : ℝ) * (dotProduct u₀ u₀ + dotProduct w₀ w₀)) ^ 2 := by
        have h1 : (dotProduct y w₀) ^ 2 ≤ (k : ℝ) ^ 2 * dotProduct u₀ u₀ * dotProduct w₀ w₀ :=
          hcs2.trans (mul_le_mul_of_nonneg_right hy_le hw0_nonneg)
        nlinarith [sq_nonneg (dotProduct u₀ u₀ - dotProduct w₀ w₀)]
      have hrhs_nonneg : 0 ≤ (k : ℝ) * (dotProduct u₀ u₀ + dotProduct w₀ w₀) := by positivity
      rw [hdot_yw]
      nlinarith only [hsq_bound, hrhs_nonneg]
    linarith

lemma Gmat_posSemidef (k : ℕ) (hk2 : k ^ 2 = 2 * Fintype.card F) :
    (Gmat F k).PosSemidef := by
  have hM := Matrix.posSemidef_iff_dotProduct_mulVec.mp (Mmat_posSemidef (F := F) k hk2)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · have htr : (Gmat F k)ᵀ = Gmat F k := by
      unfold Gmat; rw [Matrix.transpose_smul, Mmat_transpose]
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using htr
  · intro x
    unfold Gmat
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (by positivity) (hM.2 x)

/-- For an idempotent real matrix P (P * P = P), its trace equals the finrank of range P.mulVecLin. -/
lemma trace_eq_finrank_range_of_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hidem : P * P = P) :
    P.trace = (Module.finrank ℝ (LinearMap.range P.mulVecLin) : ℝ) := by
  let T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := P.mulVecLin
  have hTT : ∀ v, T (T v) = T v := by
    intro v
    change P.mulVec (P.mulVec v) = P.mulVec v
    rw [Matrix.mulVec_mulVec, hidem]
  have hcompl : IsCompl (LinearMap.range T) (LinearMap.ker T) := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro v ⟨⟨u, rfl⟩, hv⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker] at hv
      have : T u = 0 := by rw [← hTT u]; exact hv
      simpa using this
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨T v, ⟨v, rfl⟩, v - T v, ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, hTT v, sub_self]
  let bR := Module.finBasis ℝ (LinearMap.range T)
  let bK := Module.finBasis ℝ (LinearMap.ker T)
  let b := bR.prod bK
  let e : (LinearMap.range T × LinearMap.ker T) ≃ₗ[ℝ] (ι → ℝ) :=
    Submodule.prodEquivOfIsCompl (LinearMap.range T) (LinearMap.ker T) hcompl
  let B := b.map e
  have htr1 : P.trace = LinearMap.trace ℝ (ι → ℝ) T := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι) T]
    congr 1
    ext i j
    simp [T, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [htr1, LinearMap.trace_eq_matrix_trace ℝ B T, Matrix.trace]
  rw [Fintype.sum_sum_type]
  have hsumR : ∑ i : Fin (Module.finrank ℝ (LinearMap.range T)),
      LinearMap.toMatrix B B T (Sum.inl i) (Sum.inl i) =
      (Module.finrank ℝ (LinearMap.range T) : ℝ) := by
    have hdiag : ∀ i, LinearMap.toMatrix B B T (Sum.inl i) (Sum.inl i) = 1 := by
      intro i
      rw [LinearMap.toMatrix_apply]
      have hTB : T (B (Sum.inl i)) = B (Sum.inl i) := by
        dsimp only [B, b, e]
        simp only [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
          Function.comp_apply, LinearMap.inl_apply]
        change T ((bR i : ι → ℝ) + 0) = (bR i : ι → ℝ) + 0
        rw [add_zero]
        rcases (bR i).2 with ⟨u, hu⟩
        rw [← hu, hTT u]
      rw [hTB, B.repr_self, Finsupp.single_eq_same]
    simp [hdiag]
  have hsumK : ∑ j : Fin (Module.finrank ℝ (LinearMap.ker T)),
      LinearMap.toMatrix B B T (Sum.inr j) (Sum.inr j) = 0 := by
    have hdiag : ∀ j, LinearMap.toMatrix B B T (Sum.inr j) (Sum.inr j) = 0 := by
      intro j
      rw [LinearMap.toMatrix_apply]
      have hTB : T (B (Sum.inr j)) = 0 := by
        dsimp only [B, b, e]
        simp only [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr,
          Function.comp_apply, LinearMap.inr_apply]
        change T (0 + (bK j : ι → ℝ)) = 0
        rw [zero_add]
        exact (bK j).2
      rw [hTB, map_zero, Finsupp.zero_apply]
    simp [hdiag]
  simp only [Matrix.diag_apply]
  rw [hsumR, hsumK, add_zero]

/-- Rank bound: Gmat F k has rank <= v - f where v = 2(q+1)(q^2+1) and f = q(q+1)^2 / 2. -/
lemma Gmat_rank_le (k : ℕ) (hk2 : k ^ 2 = 2 * Fintype.card F)
    (h2dvd : 2 ∣ Fintype.card F * (Fintype.card F + 1) ^ 2) :
    (Gmat F k).rank ≤
      2 * (Fintype.card F + 1) * ((Fintype.card F) ^ 2 + 1) -
      Fintype.card F * (Fintype.card F + 1) ^ 2 / 2 := by
  let q : ℝ := (Fintype.card F : ℝ)
  let n : ℝ := (Fintype.card (Point F) : ℝ)
  have hn_eq : n = (q + 1) * (q ^ 2 + 1) := by
    dsimp only [n, q]; rw [card_point]; push_cast; ring
  have hq_ge : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast (card_F_ge_two (F := F))
  have hn_pos : (0 : ℝ) < n := by rw [hn_eq]; positivity
  have hk2_r : (k : ℝ) ^ 2 = 2 * q := by dsimp only [q]; exact_mod_cast hk2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k ^ 2 := by rw [hk2]; have := card_F_ge_two (F := F); omega
    have : 0 < k := by nlinarith
    exact_mod_cast this
  let c : ℝ := (q + 1) ^ 2 / n
  let P₁ : Matrix (Point F) (Point F) ℝ := (1 / (k : ℝ) ^ 2) • (Bmat F - c • Jmat (Point F))
  have hJP : Jmat (Point F) * P₁ = 0 := by
    dsimp only [P₁]
    rw [Matrix.mul_smul, mul_sub, Jmat_mul_Bmat, Matrix.mul_smul, Jmat_mul_Jmat, smul_smul]
    have hcn : c * n = (q + 1) ^ 2 := by dsimp only [c]; field_simp [ne_of_gt hn_pos]
    change (1 / (k : ℝ) ^ 2) • (((q + 1) ^ 2) • Jmat (Point F) - (c * n) • Jmat (Point F)) = 0
    rw [hcn, sub_self, smul_zero]
  have hP₁_idem : P₁ * P₁ = P₁ := by
    dsimp only [P₁]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hsq : (Bmat F - c • Jmat (Point F)) * (Bmat F - c • Jmat (Point F)) =
        ((k : ℝ) ^ 2) • (Bmat F - c • Jmat (Point F)) := by
      rw [sub_mul, mul_sub, mul_sub, Bmat_mul_Bmat, Matrix.mul_smul, Bmat_mul_Jmat,
          Matrix.smul_mul, Jmat_mul_Bmat, Matrix.smul_mul, Matrix.mul_smul, Jmat_mul_Jmat]
      have hcoeff : (q + 1) - c * (q + 1) ^ 2 - c * (q + 1) ^ 2 + c * (c * n) = -((k : ℝ) ^ 2 * c) := by
        dsimp only [c]
        rw [hn_eq, hk2_r]
        have h1 : (q + 1) ≠ 0 := by linarith
        have h2 : (q ^ 2 + 1) ≠ 0 := by positivity
        field_simp [h1, h2]
        ring
      ext p₁ p₂
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hk2_r] at hcoeff ⊢
      linear_combination (Jmat (Point F) p₁ p₂) * hcoeff
    rw [hsq, smul_smul]
    have hcancel : 1 / (k : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) * (k : ℝ) ^ 2 = 1 / (k : ℝ) ^ 2 := by
      field_simp [ne_of_gt hk_pos]
    rw [hcancel]
  have hP₁_trace : P₁.trace = ((Fintype.card F * (Fintype.card F + 1) ^ 2 / 2 : ℕ) : ℝ) := by
    have h2f : ((Fintype.card F * (Fintype.card F + 1) ^ 2 / 2 : ℕ) : ℝ) =
        q * (q + 1) ^ 2 / 2 := by
      have hnat : 2 * (Fintype.card F * (Fintype.card F + 1) ^ 2 / 2) =
          Fintype.card F * (Fintype.card F + 1) ^ 2 := Nat.mul_div_cancel' h2dvd
      have hcast : (2 : ℝ) * ((Fintype.card F * (Fintype.card F + 1) ^ 2 / 2 : ℕ) : ℝ) =
          q * (q + 1) ^ 2 := by dsimp only [q]; exact_mod_cast hnat
      linarith
    rw [h2f]
    dsimp only [P₁]
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul]
    have htrB : (Bmat F).trace = n * (q + 1) := by
      rw [Bmat_eq_q_one_add_Cmat, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
      have htrC : (Cmat F).trace = n := by
        unfold Matrix.trace Cmat
        simp only [Matrix.diag_apply, Matrix.of_apply, pointPerp_self, ite_true,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, n]
      rw [htrC]
      dsimp only [n, q]; ring
    have htrJ : (Jmat (Point F)).trace = n := by
      unfold Matrix.trace Jmat
      simp [Matrix.diag_apply, n]
    rw [htrB, htrJ]
    dsimp only [c]
    rw [hn_eq, hk2_r]
    have h1 : (q + 1) ≠ 0 := by linarith
    have h2 : (q ^ 2 + 1) ≠ 0 := by positivity
    have hq0 : q ≠ 0 := by linarith
    simp only [smul_eq_mul]
    field_simp [h1, h2, hq0]
    ring
  have hfinrank_P₁ : Module.finrank ℝ (LinearMap.range P₁.mulVecLin) =
      Fintype.card F * (Fintype.card F + 1) ^ 2 / 2 := by
    have h1 := trace_eq_finrank_range_of_idempotent P₁ hP₁_idem
    rw [hP₁_trace] at h1
    exact_mod_cast h1.symm
  let φ : (Point F → ℝ) →ₗ[ℝ] (Point F ⊕ Line F → ℝ) :=
    { toFun := fun u => Sum.elim ((k : ℝ) • u) ((incMat F)ᵀ.mulVec u)
      map_add' := by
        intro u₁ u₂; ext x; cases x <;> simp [Matrix.mulVec_add]
      map_smul' := by
        intro r u; ext x
        cases x with
        | inl p => simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
        | inr ℓ => simp [Matrix.mulVec_smul] }
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ h
    ext p
    have hp := congrFun h (Sum.inl p)
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.smul_apply, smul_eq_mul] at hp
    exact mul_left_cancel₀ (ne_of_gt hk_pos) hp
  have hφ_maps : Submodule.map φ (LinearMap.range P₁.mulVecLin) ≤
      LinearMap.ker (Mmat F k).mulVecLin := by
    rintro _ ⟨u, ⟨v, rfl⟩, rfl⟩
    rw [LinearMap.mem_ker]
    change (Mmat F k).mulVec (φ (P₁.mulVec v)) = 0
    let w : Point F → ℝ := P₁.mulVec v
    have hJw : (Jmat (Point F)).mulVec w = 0 := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, hJP, Matrix.zero_mulVec]
    have hw_sum : ∑ p : Point F, w p = 0 := by
      have hp0 : Nonempty (Point F) := by
        rw [← Fintype.card_pos_iff, card_point]; positivity
      rcases hp0 with ⟨p₀⟩
      have h0 := congrFun hJw p₀
      simpa [Matrix.mulVec, dotProduct, Jmat] using h0
    have hPw : P₁.mulVec w = w := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, hP₁_idem]
    have hBw : (Bmat F).mulVec w = ((k : ℝ) ^ 2) • w := by
      have hdef : P₁.mulVec w = (1 / (k : ℝ) ^ 2) • ((Bmat F).mulVec w - c • (Jmat (Point F)).mulVec w) := by
        dsimp only [P₁]
        rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [hJw, smul_zero, sub_zero] at hdef
      rw [hPw] at hdef
      have hmul := congrArg (fun z => ((k : ℝ) ^ 2) • z) hdef
      rw [smul_smul] at hmul
      have h1 : (k : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) = 1 := by field_simp [ne_of_gt hk_pos]
      rw [h1, one_smul] at hmul
      exact hmul.symm
    have hNTw_sum : ∑ ℓ : Line F, (incMat F)ᵀ.mulVec w ℓ = 0 := by
      calc ∑ ℓ : Line F, (incMat F)ᵀ.mulVec w ℓ
          = dotProduct (fun _ => (1 : ℝ)) ((incMat F)ᵀ.mulVec w) := by simp [dotProduct]
        _ = dotProduct ((incMat F).mulVec (fun _ => (1 : ℝ))) w := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = ((Fintype.card F : ℝ) + 1) * ∑ p : Point F, w p := by
            rw [incMat_mulVec_one]; simp [dotProduct, Finset.mul_sum]
        _ = 0 := by rw [hw_sum, mul_zero]
    have hJ_φ : (Jmat (Point F ⊕ Line F)).mulVec (φ w) = 0 := by
      ext z
      change ∑ y : Point F ⊕ Line F, (1 : ℝ) * φ w y = 0
      simp only [one_mul, Fintype.sum_sum_type, φ, LinearMap.coe_mk, AddHom.coe_mk,
        Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        hw_sum, hNTw_sum, mul_zero, add_zero]
    have hA_φ : (adjMat F).mulVec (φ w) = (k : ℝ) • φ w := by
      ext z
      cases z with
      | inl p =>
        change ∑ y : Point F ⊕ Line F, adjMat F (Sum.inl p) y * φ w y = (k : ℝ) * φ w (Sum.inl p)
        simp only [Fintype.sum_sum_type, adjMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, φ, LinearMap.coe_mk,
          AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        have h1 : ∑ ℓ : Line F, incMat F p ℓ * (incMat F)ᵀ.mulVec w ℓ = (Bmat F).mulVec w p := by
          unfold Bmat; rw [← Matrix.mulVec_mulVec]; rfl
        rw [h1, hBw, Pi.smul_apply, smul_eq_mul]; ring
      | inr ℓ =>
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMat,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, φ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
          Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        have h1 : ∑ p : Point F, (incMat F)ᵀ ℓ p * ((k : ℝ) * w p) =
            (k : ℝ) * (incMat F)ᵀ.mulVec w ℓ := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p _; ring
        rw [h1]; rfl
    change (Mmat F k).mulVec (φ w) = 0
    unfold Mmat
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, hA_φ, hJ_φ, sub_self, smul_zero, add_zero]
  have hker_ge : Fintype.card F * (Fintype.card F + 1) ^ 2 / 2 ≤
      Module.finrank ℝ (LinearMap.ker (Mmat F k).mulVecLin) := by
    calc Fintype.card F * (Fintype.card F + 1) ^ 2 / 2
        = Module.finrank ℝ (LinearMap.range P₁.mulVecLin) := hfinrank_P₁.symm
      _ = Module.finrank ℝ (Submodule.map φ (LinearMap.range P₁.mulVecLin)) :=
          (Submodule.equivMapOfInjective φ hφ_inj (LinearMap.range P₁.mulVecLin)).finrank_eq
      _ ≤ Module.finrank ℝ (LinearMap.ker (Mmat F k).mulVecLin) :=
          Submodule.finrank_mono hφ_maps
  have hrn := LinearMap.finrank_range_add_finrank_ker (Mmat F k).mulVecLin
  have hdim : Module.finrank ℝ (Point F ⊕ Line F → ℝ) =
      2 * (Fintype.card F + 1) * ((Fintype.card F) ^ 2 + 1) := by
    rw [Module.finrank_pi, Fintype.card_sum, card_point, card_line]; ring
  rw [hdim] at hrn
  have hM_rank : (Mmat F k).rank = Module.finrank ℝ (LinearMap.range (Mmat F k).mulVecLin) := rfl
  have hG_rank : (Gmat F k).rank = (Mmat F k).rank := by
    unfold Gmat
    have hc0 : (2 / (2 * (k : ℝ) + 1)) ≠ 0 := by positivity
    have hrange : LinearMap.range (((2 / (2 * (k : ℝ) + 1)) • Mmat F k).mulVecLin) =
        LinearMap.range (Mmat F k).mulVecLin := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨(2 / (2 * (k : ℝ) + 1)) • x, ?_⟩
        simp [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.mulVec_smul]
      · rintro ⟨x, rfl⟩
        refine ⟨(2 / (2 * (k : ℝ) + 1))⁻¹ • x, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.mulVec_smul,
          smul_smul, mul_inv_cancel₀ hc0, one_smul]
    change Module.finrank ℝ (LinearMap.range ((2 / (2 * (k : ℝ) + 1)) • Mmat F k).mulVecLin) =
      Module.finrank ℝ (LinearMap.range (Mmat F k).mulVecLin)
    rw [hrange]
  rw [hG_rank, hM_rank]
  omega

/-- Main bridge theorem for W(F): produces HasEquiangularLines for any finite field F with k^2 = 2*|F|. -/
theorem hasEquiangularLines_of_symplecticGQ (k : ℕ)
    (hk2 : k ^ 2 = 2 * Fintype.card F)
    (h2dvd : 2 ∣ Fintype.card F * (Fintype.card F + 1) ^ 2) :
    HasEquiangularLines
      (2 * (Fintype.card F + 1) * ((Fintype.card F) ^ 2 + 1) -
        Fintype.card F * (Fintype.card F + 1) ^ 2 / 2)
      (1 / (2 * (k : ℝ) + 1))
      (2 * (Fintype.card F + 1) * ((Fintype.card F) ^ 2 + 1)) := by
  classical
  have hcard : Fintype.card (Point F ⊕ Line F) =
      2 * (Fintype.card F + 1) * ((Fintype.card F) ^ 2 + 1) := by
    rw [Fintype.card_sum, card_point, card_line]; ring
  exact hasEquiangularLines_of_psd_rank (Gmat F k) hcard
    (Gmat_posSemidef (F := F) k hk2)
    (Gmat_diag (F := F) k)
    (fun i j hij => Gmat_off_diag (F := F) k hij)
    (Gmat_rank_le (F := F) k hk2 h2dvd)

end Matrices

end Balla.SymplecticGQ
