import MRGridH2Square.Construction
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Nat.Log

/-!
# Main Theorem: Single-Exponential Field Size for `MR(n, n, 1, 1, 2)` Grid Codes

We combine:
1. `gammaLabel_good`: explicit `GoodLabeling` on `K_{2^{k+1}, 2^{k+1}}` valued in the
   `𝔽₂`-vector space `GammaSpace k` of dimension `gammaDim k ≤ 16 * 2^{k+1}`.
2. A `ZMod 2`-linear equivalence `GammaSpace k ≃ₗ[ZMod 2] GaloisField 2 (gammaDim k)`.
3. Restriction from `N = 2^{k+1}` to any `2 ≤ n ≤ N` with `N < 2 * n`.
4. `goodLabeling_implies_isMRGridCode`: Gabidulin global parities `(γ e, (γ e)^2)` over
   `GaloisField 2 (gammaDim k)` yield an `MR(n, n, 1, 1, 2)` grid code of field size
   `2 ^ (gammaDim k) ≤ (2 ^ 32) ^ n`.
-/

namespace MrGridH2

/-- Lift a bipartite edge from `Fin n × Fin n` to `Fin N × Fin N` when `n ≤ N`. -/
def liftEdge {n N : ℕ} (h : n ≤ N) (e : BipartiteEdge n) : BipartiteEdge N :=
  (Fin.castLE h e.1, Fin.castLE h e.2)

lemma liftEdge_injective {n N : ℕ} (h : n ≤ N) : Function.Injective (liftEdge h) := by
  intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ heq
  simp only [liftEdge, Prod.mk.injEq] at heq
  exact Prod.ext (Fin.castLE_injective h heq.1) (Fin.castLE_injective h heq.2)

/-- Lift a bipartite vertex from `Fin n ⊕ Fin n` to `Fin N ⊕ Fin N` when `n ≤ N`. -/
def liftVertex {n N : ℕ} (h : n ≤ N) : BipartiteVertex n → BipartiteVertex N
  | Sum.inl r => Sum.inl (Fin.castLE h r)
  | Sum.inr c => Sum.inr (Fin.castLE h c)

lemma liftVertex_injective {n N : ℕ} (h : n ≤ N) : Function.Injective (liftVertex h) := by
  intro v₁ v₂ heq
  cases v₁ <;> cases v₂ <;> simp only [liftVertex, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at heq
  · exact congrArg Sum.inl (Fin.castLE_injective h heq)
  · exact congrArg Sum.inr (Fin.castLE_injective h heq)

/-- Lift a simple cycle on `K_{n,n}` to a simple cycle on `K_{N,N}` when `n ≤ N`. -/
def liftCycle {n N : ℕ} (h : n ≤ N) (C : SimpleCycle n) : SimpleCycle N where
  len := C.len
  hlen := C.hlen
  rows := fun i => Fin.castLE h (C.rows i)
  cols := fun i => Fin.castLE h (C.cols i)
  rows_inj := (Fin.castLE_injective h).comp C.rows_inj
  cols_inj := (Fin.castLE_injective h).comp C.cols_inj

lemma liftCycle_edges {n N : ℕ} (h : n ≤ N) (C : SimpleCycle n) :
    (liftCycle h C).edges = C.edges.image (liftEdge h) := by
  ext e
  simp only [SimpleCycle.mem_edges_iff, liftCycle, liftEdge, SimpleCycle.nextIdx, Finset.mem_image]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(C.rows i, C.cols i), Or.inl ⟨i, rfl⟩, rfl⟩
    · exact ⟨(C.rows (C.nextIdx i), C.cols i), Or.inr ⟨i, rfl⟩, rfl⟩
  · rintro ⟨e', (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩

lemma liftCycle_vertices {n N : ℕ} (h : n ≤ N) (C : SimpleCycle n) :
    (liftCycle h C).vertices = C.vertices.image (liftVertex h) := by
  ext v
  simp only [SimpleCycle.vertices, SimpleCycle.rowVertices, SimpleCycle.colVertices,
    liftCycle, Finset.mem_image, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨_, ⟨i, _, rfl⟩, rfl⟩ | ⟨_, ⟨i, _, rfl⟩, rfl⟩)
    · exact ⟨Sum.inl (C.rows i), Or.inl ⟨C.rows i, ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨Sum.inr (C.cols i), Or.inr ⟨C.cols i, ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨u, (⟨_, ⟨i, _, rfl⟩, rfl⟩ | ⟨_, ⟨i, _, rfl⟩, rfl⟩), rfl⟩
    · exact Or.inl ⟨Fin.castLE h (C.rows i), ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩
    · exact Or.inr ⟨Fin.castLE h (C.cols i), ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩

/-- Restricting a `GoodLabeling` from `K_{N,N}` to `K_{n,n}` (`n ≤ N`) preserves `GoodLabeling`. -/
lemma GoodLabeling.restrict {n N : ℕ} {A : Type*} [AddCommMonoid A]
    {γ : BipartiteEdge N → A} (h : n ≤ N) (hγ : GoodLabeling N A γ) :
    GoodLabeling n A (fun e => γ (liftEdge h e)) := by
  constructor
  · intro C
    have hsum : ∑ e ∈ C.edges, γ (liftEdge h e) = ∑ e ∈ (liftCycle h C).edges, γ e := by
      rw [liftCycle_edges, Finset.sum_image (fun x _ y _ hxy => liftEdge_injective h hxy)]
    rw [hsum]
    exact hγ.1 (liftCycle h C)
  · intro C₁ C₂ hdisj hV
    have hsum1 : ∑ e ∈ C₁.edges, γ (liftEdge h e) = ∑ e ∈ (liftCycle h C₁).edges, γ e := by
      rw [liftCycle_edges, Finset.sum_image (fun x _ y _ hxy => liftEdge_injective h hxy)]
    have hsum2 : ∑ e ∈ C₂.edges, γ (liftEdge h e) = ∑ e ∈ (liftCycle h C₂).edges, γ e := by
      rw [liftCycle_edges, Finset.sum_image (fun x _ y _ hxy => liftEdge_injective h hxy)]
    rw [hsum1, hsum2]
    refine hγ.2 (liftCycle h C₁) (liftCycle h C₂) ?_ ?_
    · rw [liftCycle_edges, liftCycle_edges, Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨e₂, he₂, heq⟩
      have := liftEdge_injective h heq
      subst this
      exact Finset.disjoint_left.mp hdisj he₁ he₂
    · rw [liftCycle_vertices, liftCycle_vertices]
      have hinter :
          C₁.vertices.image (liftVertex h) ∩ C₂.vertices.image (liftVertex h) =
          (C₁.vertices ∩ C₂.vertices).image (liftVertex h) := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, heq⟩⟩
          have heq' := liftVertex_injective h heq
          subst heq'
          exact ⟨u₂, ⟨hu₁, hu₂⟩, rfl⟩
        · rintro ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
          exact ⟨⟨u, hu₁, rfl⟩, ⟨u, hu₂, rfl⟩⟩
      rw [hinter, Finset.card_image_of_injective _ (liftVertex_injective h)]
      exact hV

/-- Transporting a `GoodLabeling` along an injective additive monoid homomorphism. -/
lemma GoodLabeling.map_injective {n : ℕ} {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (f : A →+ B) (hf : Function.Injective f) {γ : BipartiteEdge n → A}
    (hγ : GoodLabeling n A γ) :
    GoodLabeling n B (fun e => f (γ e)) := by
  constructor
  · intro C hzero
    rw [← map_sum] at hzero
    exact hγ.1 C (hf (by rw [hzero, map_zero]))
  · intro C₁ C₂ hdisj hV hzero
    rw [← map_sum, ← map_sum, ← map_add] at hzero
    exact hγ.2 C₁ C₂ hdisj hV (hf (by rw [hzero, map_zero]))

/-- `GammaSpace k` is `ZMod 2`-linearly equivalent to `GaloisField 2 (gammaDim k)`. -/
noncomputable def gammaEquivGalois (k : ℕ) :
    GammaSpace k ≃ₗ[ZMod 2] GaloisField 2 (gammaDim k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 (gammaDim k)) := Fintype.ofFinite _
  have hpos : gammaDim k ≠ 0 := Nat.ne_of_gt (gammaDim_pos k)
  have hcard1 : Fintype.card (GammaSpace k) = 2 ^ Module.finrank (ZMod 2) (GammaSpace k) := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := GammaSpace k)
  have hcard2 : Fintype.card (GaloisField 2 (gammaDim k)) =
      2 ^ Module.finrank (ZMod 2) (GaloisField 2 (gammaDim k)) := by
    simpa [ZMod.card] using
      Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 (gammaDim k))
  have hfin1 : Module.finrank (ZMod 2) (GammaSpace k) = gammaDim k := by
    have hpow : 2 ^ Module.finrank (ZMod 2) (GammaSpace k) = 2 ^ gammaDim k := by
      rw [← hcard1, card_gammaSpace]
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow
  have hfin2 : Module.finrank (ZMod 2) (GaloisField 2 (gammaDim k)) = gammaDim k := by
    have hpow : 2 ^ Module.finrank (ZMod 2) (GaloisField 2 (gammaDim k)) = 2 ^ gammaDim k := by
      rw [← hcard2, ← Nat.card_eq_fintype_card, GaloisField.card 2 (gammaDim k) hpos]
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow
  exact LinearEquiv.ofFinrankEq (GammaSpace k) (GaloisField 2 (gammaDim k)) (hfin1.trans hfin2.symm)

/-- Explicit single-exponential bound: for every `n ≥ 2`, there exists an `MR(n, n, 1, 1, 2)`
grid code over a finite field `F` of characteristic `2` with `|F| ≤ (2 ^ 32) ^ n`. -/
theorem mr_grid_h2_explicit_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F ≤ (2 ^ 32) ^ n ∧
      ∃ g : Fin 2 → Fin n × Fin n → F,
        IsMRGridCode n 2 F g := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Choose `k = Nat.clog 2 n - 1` so `n ≤ 2^(k+1) < 2 * n`.
  let m := Nat.clog 2 n
  have hm_ge1 : 1 ≤ m := by
    have : 1 < n := by omega
    exact Nat.clog_pos (by decide : 1 < 2) this
  let k := m - 1
  have hk1 : k + 1 = m := Nat.sub_add_cancel hm_ge1
  have hn_le : n ≤ 2 ^ (k + 1) := by
    rw [hk1]
    exact Nat.le_pow_clog (by decide : 1 < 2) n
  have hpow_lt : 2 ^ (k + 1) < 2 * n := by
    have hk_lt : 2 ^ k < n := by
      have hnot : ¬ (n ≤ 2 ^ k) := by
        intro hle
        have hclog : m ≤ k := Nat.clog_le_of_le_pow hle
        omega
      omega
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  -- Instantiate `F = GaloisField 2 (gammaDim k)`
  let F := GaloisField 2 (gammaDim k)
  let _ : Fintype F := Fintype.ofFinite _
  let e : GammaSpace k ≃ₗ[ZMod 2] F := gammaEquivGalois k
  have hgood_N : GoodLabeling (2 ^ (k + 1)) F (fun edge => e (gammaLabel k edge)) :=
    (gammaLabel_good k).map_injective e.toAddMonoidHom e.injective
  have hgood_n : GoodLabeling n F (fun edge => e (gammaLabel k (liftEdge hn_le edge))) :=
    hgood_N.restrict hn_le
  have hmr : IsMRGridCode n 2 F
      (fun t edge =>
        let val := e (gammaLabel k (liftEdge hn_le edge))
        if t = 0 then val else val ^ 2) :=
    goodLabeling_implies_isMRGridCode hgood_n
  have hpos : gammaDim k ≠ 0 := Nat.ne_of_gt (gammaDim_pos k)
  have hcard : Fintype.card F ≤ (2 ^ 32) ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (gammaDim k) hpos, ← pow_mul]
    refine Nat.pow_le_pow_right (by decide : 0 < 2) ?_
    have hdim := gammaDim_le k
    omega
  exact ⟨F, inferInstance, inferInstance, hcard, _, hmr⟩

/-- Headline Theorem: There exists a universal constant `C > 1` (explicitly `C = 2 ^ 32`)
such that for every integer `n ≥ 2`, there exists an `MR(n, n, a=1, b=1, h=2)` maximally
recoverable grid code over a finite field `F` of size `|F| ≤ C ^ n`. -/
theorem mr_grid_h2_exponential_threshold :
    ∃ C : ℕ, 1 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ (F : Type) (_ : Field F) (_ : Fintype F),
          Fintype.card F ≤ C ^ n ∧
          ∃ g : Fin 2 → Fin n × Fin n → F,
            IsMRGridCode n 2 F g :=
  ⟨2 ^ 32, by decide, mr_grid_h2_explicit_bound⟩

end MrGridH2
