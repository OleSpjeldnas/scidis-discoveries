import NoisyGmeThm1.CodeBase
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The clique-chain graph `G(k, m)`, Lemma 6.1 (edge-disjointness), and Lemma 6.2

This module formalizes §§2 and 6 of `proof.md`:
1. The clique-chain graph `cliqueChain k m` on `GVert k m` (`k` cliques `K_m` joined by complete
   bipartite `K_{m,m}` links between consecutive clusters), with:
   - `card_GVert : Fintype.card (GVert k m) = k * m`
   - `cliqueChain_connected : 1 ≤ k → 1 ≤ m → (cliqueChain k m).Connected`
   - `cliqueChain_maxDegree : 3 ≤ k → 3 ≤ m → (cliqueChain k m).maxDegree = 3 * m - 1`
2. Network state `networkState G d p` on `netSpace G d v` (one `d`-dim qudit per incident edge).
3. Helper `exists_mapPi_LOCC` (applying independent LOCC channels on disjoint subsystems) and
   `exists_discard_other_edges` (keeping one edge and tracing out all others).
4. Relay rule and **Lemma 6.1**: `L ≤ k - 1`, distinct relays, `|M_r| ≥ m - 2`, and injectivity
   of `hopEdgeMap : Fin L × CodeIdx ρ × Bool → G.edgeSet` (proved by cluster-pair labels).
5. Per-pair protocol `Λ_ij` and **Lemma 6.2**:
   `1 - (k - 1) * epsConc (9 / 10) ρ ≤ bellFid (pairOut hij (Λ (networkState (cliqueChain k m) d p)))`
   for every `k ≥ 2`, `ρ ≥ 1`, `m = 5^ρ + 2`, `d ≥ 2`, `p ∈ [3/√10, 1]`, and `i ≠ j`.
-/

open scoped Matrix ComplexOrder BigOperators
open Matrix
set_option maxHeartbeats 900000

namespace NoisyGmeThm1

/-! ## 1. The graph `G(k, m)` and its properties (§2) -/

/-- Vertex set `{0,…,k-1} × {0,…,m-1}` of `G(k, m)`, equipped with lexicographic linear order. -/
def GVert (k m : ℕ) : Type := Fin k × Fin m

instance gvertFintype (k m : ℕ) : Fintype (GVert k m) :=
  inferInstanceAs (Fintype (Fin k × Fin m))

/-- Lexicographic linear order on `GVert k m`. -/
instance gvertLinearOrder (k m : ℕ) : LinearOrder (GVert k m) :=
  LinearOrder.lift' (fun v : GVert k m => v.1.val * m + v.2.val) (by
    intro ⟨u₁, s₁⟩ ⟨u₂, s₂⟩ h
    dsimp only at h
    have h1 := s₁.isLt; have h2 := s₂.isLt
    have hu : u₁.val = u₂.val := by nlinarith
    have hs : s₁.val = s₂.val := by nlinarith
    exact Prod.ext (Fin.ext hu) (Fin.ext hs))

lemma card_GVert (k m : ℕ) : Fintype.card (GVert k m) = k * m := by
  change Fintype.card (Fin k × Fin m) = k * m
  simp

/-- The clique-chain graph `G(k, m)`. -/
def cliqueChain (k m : ℕ) : SimpleGraph (GVert k m) where
  Adj u v := u ≠ v ∧ (u.1.val = v.1.val ∨ u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by omega⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance cliqueChainDecidableRel (k m : ℕ) : DecidableRel (cliqueChain k m).Adj :=
  fun u v => inferInstanceAs
    (Decidable (u ≠ v ∧ (u.1.val = v.1.val ∨ u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)))

/-- `G(k, m)` is connected for every `k ≥ 1`, `m ≥ 1`. -/
theorem cliqueChain_connected {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (cliqueChain k m).Connected := by
  let v0 : GVert k m := (⟨0, hk⟩, ⟨0, hm⟩)
  have hreach_zero : ∀ u : GVert k m, (cliqueChain k m).Reachable v0 u := by
    intro ⟨c, s⟩
    have hstep : ∀ (n : ℕ) (hn : n < k),
        (cliqueChain k m).Reachable v0 (⟨n, hn⟩, ⟨0, hm⟩) := by
      intro n
      induction n with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ n ih =>
        intro hn
        have hadj : (cliqueChain k m).Adj (⟨n, by omega⟩, ⟨0, hm⟩) (⟨n + 1, hn⟩, ⟨0, hm⟩) :=
          ⟨fun h => by have := congr_arg (fun v : GVert k m => v.1.val) h; change n = n + 1 at this; omega, Or.inr (Or.inl rfl)⟩
        exact (ih (by omega)).trans hadj.reachable
    have hr := hstep c.val c.isLt
    by_cases hs : s.val = 0
    · rw [show s = ⟨0, hm⟩ from Fin.ext hs]; exact hr
    · have hadj : (cliqueChain k m).Adj (c, ⟨0, hm⟩) (c, s) :=
        ⟨fun h => hs (congr_arg (fun v : GVert k m => v.2.val) h).symm, Or.inl rfl⟩
      exact hr.trans hadj.reachable
  haveI : Nonempty (GVert k m) := ⟨v0⟩
  exact ⟨fun u v => (hreach_zero u).symm.trans (hreach_zero v)⟩

/-- Exact degree of any vertex `(c, s)` in `G(k, m)`. -/
lemma cliqueChain_degree {k m : ℕ} (hm : 1 ≤ m) (v : GVert k m) :
    (cliqueChain k m).degree v =
      (m - 1) + (if 0 < v.1.val then m else 0) + (if v.1.val + 1 < k then m else 0) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S0 : Finset (GVert k m) := Finset.univ.filter (fun w => w.1 = v.1 ∧ w.2 ≠ v.2)
  let SL : Finset (GVert k m) := Finset.univ.filter (fun w => w.1.val + 1 = v.1.val)
  let SR : Finset (GVert k m) := Finset.univ.filter (fun w => v.1.val + 1 = w.1.val)
  have hpart : (cliqueChain k m).neighborFinset v = S0 ∪ (SL ∪ SR) := by
    apply Finset.ext; intro w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [cliqueChain, S0, SL, SR, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, h1 | h2 | h3⟩
      · left; exact ⟨Fin.ext h1.symm, fun hs => hne (Prod.ext (Fin.ext h1) hs.symm)⟩
      · right; right; exact h2
      · right; left; exact h3
    · rintro (⟨h1, hs⟩ | h2 | h3)
      · exact ⟨fun heq => hs (congr_arg Prod.snd heq).symm, Or.inl (congr_arg Fin.val h1).symm⟩
      · exact ⟨fun heq => by have := congr_arg (fun x : GVert k m => x.1.val) heq; omega, Or.inr (Or.inr h2)⟩
      · exact ⟨fun heq => by have := congr_arg (fun x : GVert k m => x.1.val) heq; omega, Or.inr (Or.inl h3)⟩
  have hd1 : Disjoint SL SR := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [SL, SR, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hd0 : Disjoint S0 (SL ∪ SR) := by
    rw [Finset.disjoint_left]; intro w h0 h12
    simp only [S0, SL, SR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h12
    have := congr_arg Fin.val h0.1; omega
  have hc0 : S0.card = m - 1 := by
    have : S0.card = (Finset.univ.erase v.2).card :=
      Finset.card_bij (fun w _ => w.2)
        (fun w hw => by
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact Finset.mem_erase.mpr ⟨hw.2, Finset.mem_univ _⟩)
        (fun w₁ h1 w₂ h2 hs => by
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Prod.ext (h1.1.trans h2.1.symm) hs)
        (fun s hs => ⟨(v.1, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Finset.ne_of_mem_erase hs⟩, rfl⟩)
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcL : SL.card = if 0 < v.1.val then m else 0 := by
    split_ifs with h
    · have : SL.card = (Finset.univ : Finset (Fin m)).card :=
        Finset.card_bij (fun w _ => w.2)
          (fun _ _ => Finset.mem_univ _)
          (fun w₁ h1 w₂ h2 hs => by
            simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact Prod.ext (Fin.ext (by omega)) hs)
          (fun s _ => ⟨(⟨v.1.val - 1, by omega⟩, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, show v.1.val - 1 + 1 = v.1.val by omega⟩, rfl⟩)
      rw [this, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and] at hw; omega
  have hcR : SR.card = if v.1.val + 1 < k then m else 0 := by
    split_ifs with h
    · have : SR.card = (Finset.univ : Finset (Fin m)).card :=
        Finset.card_bij (fun w _ => w.2)
          (fun _ _ => Finset.mem_univ _)
          (fun w₁ h1 w₂ h2 hs => by
            simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact Prod.ext (Fin.ext (by omega)) hs)
          (fun s _ => ⟨(⟨v.1.val + 1, h⟩, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      rw [this, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and] at hw; omega
  rw [hpart, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd1, hc0, hcL, hcR]
  omega

/-- For `k ≥ 3` and `m ≥ 3`, `δ_max(G(k, m)) = 3m - 1`. -/
theorem cliqueChain_maxDegree {k m : ℕ} (hk : 3 ≤ k) (hm : 3 ≤ m) :
    (cliqueChain k m).maxDegree = 3 * m - 1 := by
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    rw [cliqueChain_degree (by omega)]
    split_ifs <;> omega
  · let vInt : GVert k m := (⟨1, by omega⟩, ⟨0, by omega⟩)
    calc 3 * m - 1 = (cliqueChain k m).degree vInt := by
          rw [cliqueChain_degree (by omega)]; simp [vInt, show 2 < k by omega]; omega
      _ ≤ (cliqueChain k m).maxDegree := SimpleGraph.degree_le_maxDegree _ vInt

/-! ## 2. Canonical edge orientation and network state `σ_d(G, p)` -/

section NetworkState

variable {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)

/-- Ordered endpoints `(edgeLo, edgeHi)` of an undirected edge `e ∈ G.edgeSet`. -/
lemma exists_edge_endpoints (e : G.edgeSet) :
    ∃ p : V × V, p.1 < p.2 ∧ e.1 = s(p.1, p.2) ∧ G.Adj p.1 p.2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h u w =>
    have hadj : G.Adj u w := by simpa [SimpleGraph.mem_edgeSet] using he
    rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
    · exact ⟨(u, w), hlt, rfl, hadj⟩
    · exact ⟨(w, u), hgt, Sym2.eq_swap, hadj.symm⟩

noncomputable def edgeLo (e : G.edgeSet) : V := (Classical.choose (exists_edge_endpoints G e)).1
noncomputable def edgeHi (e : G.edgeSet) : V := (Classical.choose (exists_edge_endpoints G e)).2

lemma edgeLo_lt_edgeHi (e : G.edgeSet) : edgeLo G e < edgeHi G e :=
  (Classical.choose_spec (exists_edge_endpoints G e)).1

lemma edge_eq (e : G.edgeSet) : e.1 = s(edgeLo G e, edgeHi G e) :=
  (Classical.choose_spec (exists_edge_endpoints G e)).2.1

lemma edge_adj (e : G.edgeSet) : G.Adj (edgeLo G e) (edgeHi G e) :=
  (Classical.choose_spec (exists_edge_endpoints G e)).2.2

lemma edgeLo_ne_edgeHi (e : G.edgeSet) : edgeLo G e ≠ edgeHi G e :=
  ne_of_lt (edgeLo_lt_edgeHi G e)

lemma edgeLo_mem (e : G.edgeSet) : edgeLo G e ∈ (e.1 : Sym2 V) := by
  rw [edge_eq]; simp

lemma edgeHi_mem (e : G.edgeSet) : edgeHi G e ∈ (e.1 : Sym2 V) := by
  rw [edge_eq]; simp

/-- Local Hilbert space at vertex `v`: one `d`-dimensional qudit per incident edge. -/
def netSpace (d : ℕ) (v : V) : Type :=
  {e : G.edgeSet // v ∈ (e.1 : Sym2 V)} → Fin d

variable [DecidableRel G.Adj]
instance (d : ℕ) (v : V) : Fintype (netSpace G d v) := by
  unfold netSpace; infer_instance

instance (d : ℕ) (v : V) : DecidableEq (netSpace G d v) := by
  unfold netSpace; infer_instance

/-- Canonical equivalence `(∀ v, netSpace G d v) ≃ (G.edgeSet → Fin d × Fin d)`. -/
noncomputable def netEquiv (d : ℕ) :
    (∀ v, netSpace G d v) ≃ (G.edgeSet → Fin d × Fin d) where
  toFun f e := (f (edgeLo G e) ⟨e, edgeLo_mem G e⟩, f (edgeHi G e) ⟨e, edgeHi_mem G e⟩)
  invFun g v := fun ⟨e, he⟩ =>
    if h : v = edgeLo G e then (g e).1 else (g e).2
  left_inv f := funext fun v => funext fun ⟨e, he⟩ => by
    by_cases h : v = edgeLo G e
    · subst h; simp
    · simp only [dif_neg h]
      have hh : v = edgeHi G e := by
        rw [edge_eq G e] at he
        exact (Sym2.mem_iff.mp he).resolve_left h
      subst hh; rfl
  right_inv g := funext fun e => Prod.ext
    (by simp)
    (by simp [(edgeLo_ne_edgeHi G e).symm])

/-- The isotropic network state `σ_d(G, p) = ⊗_{e ∈ E} ρ(p, d)_e`. -/
noncomputable def networkState (d : ℕ) (p : ℝ) :
    Matrix (∀ v, netSpace G d v) (∀ v, netSpace G d v) ℂ :=
  reindexLin (netEquiv G d).symm (piTensor (fun _ : G.edgeSet => isoState p d))

lemma networkState_isDensity {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsDensity (networkState G d p) :=
  reindexLin_isDensity _ (piTensor_isDensity (fun _ => isoState_isDensity hd hp0 hp1))

end NetworkState

/-! ## 3. Disjoint-subsystem LOCC product lifting -/

def piCommG {α β : Type*} {γ : α → β → Type*} :
    (∀ a, ∀ b, γ a b) ≃ (∀ b, ∀ a, γ a b) where
  toFun f b a := f a b
  invFun f a b := f b a
  left_inv _ := rfl
  right_inv _ := rfl

private def prodUnitG (α : Type*) : α × Unit ≃ α where
  toFun p := p.1
  invFun a := (a, ())
  left_inv p := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

private def unitProdG (α : Type*) : Unit × α ≃ α where
  toFun p := p.2
  invFun a := ((), a)
  left_inv p := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl

/-- Applying independent LOCC channels `Φ x` on disjoint subsystems `x : α` yields a single
LOCC channel acting factorwise on any multipartite product state. -/
theorem exists_mapPi_LOCC {V : Type} [Fintype V] [DecidableEq V]
    {α : Type} [Fintype α] [DecidableEq α]
    {H H' : α → V → Type}
    [∀ x v, Fintype (H x v)] [∀ x v, DecidableEq (H x v)]
    [∀ x v, Fintype (H' x v)] [∀ x v, DecidableEq (H' x v)]
    (Φ : ∀ x : α, Matrix (∀ v, H x v) (∀ v, H x v) ℂ →ₗ[ℂ]
                  Matrix (∀ v, H' x v) (∀ v, H' x v) ℂ)
    (hLOCC : ∀ x : α, IsLOCC (Φ x)) :
    ∃ Ψ : Matrix (∀ v, ∀ x : α, H x v) (∀ v, ∀ x : α, H x v) ℂ →ₗ[ℂ]
          Matrix (∀ v, ∀ x : α, H' x v) (∀ v, ∀ x : α, H' x v) ℂ,
      IsLOCC Ψ ∧
      ∀ ρ : ∀ x : α, Matrix (∀ v, H x v) (∀ v, H x v) ℂ,
        Ψ (reindexLin piCommG.symm (piTensor ρ)) =
        reindexLin piCommG.symm (piTensor (fun x => Φ x (ρ x))) := by
  let Hmix (s : Finset α) (x : α) (v : V) : Type := if x ∈ s then H' x v else H x v
  haveI : ∀ s x v, Fintype (Hmix s x v) := fun s x v => by unfold Hmix; split_ifs <;> infer_instance
  haveI : ∀ s x v, DecidableEq (Hmix s x v) := fun s x v => by unfold Hmix; split_ifs <;> infer_instance
  have hgen : ∀ (s : Finset α),
      ∃ Ψ : Matrix (∀ v, ∀ x : α, H x v) (∀ v, ∀ x : α, H x v) ℂ →ₗ[ℂ]
            Matrix (∀ v, ∀ x : α, Hmix s x v) (∀ v, ∀ x : α, Hmix s x v) ℂ,
        IsLOCC Ψ ∧
        ∀ ρ : ∀ x : α, Matrix (∀ v, H x v) (∀ v, H x v) ℂ,
          Ψ (reindexLin piCommG.symm (piTensor ρ)) =
          reindexLin piCommG.symm (piTensor (fun x : α =>
            if hx : x ∈ s then
              reindexLin (Equiv.piCongrRight fun v => Equiv.cast (by simp [Hmix, hx])) (Φ x (ρ x))
            else
              reindexLin (Equiv.piCongrRight fun v => Equiv.cast (by simp [Hmix, hx])) (ρ x))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      let e : ∀ v, (∀ x : α, H x v) ≃ (∀ x : α, Hmix ∅ x v) :=
        fun v => Equiv.piCongrRight fun x => Equiv.cast (by simp [Hmix])
      refine ⟨reindexLin (Equiv.piCongrRight e), IsLOCC.reindex e, fun ρ => ?_⟩
      ext p q
      simp [reindexLin_apply, piTensorRect_apply, e, Equiv.piCongrRight, piCommG, Pi.map, Equiv.cast]
      rfl
    | @insert x₀ s hx₀ ih =>
      obtain ⟨Ψs, hΨs_locc, hΨs_act⟩ := ih
      let B (v : V) : Type := ∀ x : {x : α // x ≠ x₀}, Hmix s x.1 v
      let eIn (v : V) : (∀ x : α, Hmix s x v) ≃ H x₀ v × B v :=
        { toFun := fun f => (cast (by simp [Hmix, hx₀]) (f x₀), fun x => f x.1)
          invFun := fun ⟨a, b⟩ x =>
            if h : x = x₀ then cast (by simp [Hmix, h, hx₀]) a
            else b ⟨x, h⟩
          left_inv := fun f => funext fun x => by
            by_cases h : x = x₀
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (funext fun ⟨x, hx⟩ => by simp [hx]) }
      let eOut (v : V) : H' x₀ v × B v ≃ (∀ x : α, Hmix (insert x₀ s) x v) :=
        { toFun := fun ⟨a, b⟩ x =>
            if h : x = x₀ then cast (by simp [Hmix, h]) a
            else cast (by simp [Hmix, h]) (b ⟨x, h⟩)
          invFun := fun f => (cast (by simp [Hmix]) (f x₀),
            fun x => cast (by simp [Hmix, x.2]) (f x.1))
          left_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (funext fun ⟨x, hx⟩ => by simp [hx])
          right_inv := fun f => funext fun x => by
            by_cases h : x = x₀
            · subst h; simp
            · simp [h] }
      let step := (reindexLin (Equiv.piCongrRight eOut)).comp
        ((liftProd (B := B) (Φ x₀)).comp (reindexLin (Equiv.piCongrRight eIn)))
      refine ⟨step.comp Ψs,
        IsLOCC.comp hΨs_locc (IsLOCC.congrEquiv eIn eOut (hLOCC x₀).liftProd),
        fun ρ => ?_⟩
      simp only [LinearMap.comp_apply, hΨs_act ρ]
      let ρmix : ∀ x : α, Matrix (∀ v, Hmix s x v) (∀ v, Hmix s x v) ℂ := fun x =>
        if hx : x ∈ s then
          reindexLin (Equiv.piCongrRight fun v => Equiv.cast (by simp [Hmix, hx])) (Φ x (ρ x))
        else
          reindexLin (Equiv.piCongrRight fun v => Equiv.cast (by simp [Hmix, hx])) (ρ x)
      have hsplit :
          reindexLin (Equiv.piCongrRight eIn) (reindexLin piCommG.symm (piTensor ρmix)) =
          reindexLin (piProdEquiv (H x₀) B).symm
            (tensor (ρ x₀) (reindexLin piCommG.symm
              (piTensor (fun x : {x : α // x ≠ x₀} => ρmix x.1)))) := by
        ext p q
        simp only [reindexLin_apply, tensor_apply, piTensorRect_apply, Equiv.symm_symm,
          piProdEquiv, Equiv.arrowProdEquivProdArrow_symm_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₀)]
        congr 1
        · simp only [ρmix, dif_neg hx₀, reindexLin_apply]
          congr 1 <;> funext v <;> simp [eIn, Equiv.piCongrRight, piCommG, Pi.map, Equiv.cast]
        · exact Finset.prod_bij (fun x hx => ⟨x, Finset.ne_of_mem_erase hx⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congr_arg Subtype.val h)
            (fun ⟨x, hx⟩ _ => ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩)
            (fun x hx => by simp [eIn, Equiv.piCongrRight, piCommG, Pi.map, Equiv.cast, Finset.ne_of_mem_erase hx])
      change reindexLin (Equiv.piCongrRight eOut)
        (liftProd (B := B) (Φ x₀) (reindexLin (Equiv.piCongrRight eIn)
          (reindexLin piCommG.symm (piTensor ρmix)))) = _
      rw [hsplit, liftProd_tensor]
      ext p q
      simp only [reindexLin_apply, tensor_apply, piTensorRect_apply, Equiv.symm_symm]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₀)]
      congr 1
      · simp only [Finset.mem_insert_self, ↓reduceDIte, reindexLin_apply]
        congr 1 <;> funext v <;> simp [eOut, Equiv.piCongrRight, piCommG, Pi.map, Equiv.cast]
      · symm
        refine Finset.prod_bij (fun x hx => ⟨x, Finset.ne_of_mem_erase hx⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun ⟨x, hx⟩ _ => ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩)
          (fun x hx => ?_)
        have hne : x ≠ x₀ := Finset.ne_of_mem_erase hx
        by_cases hs : x ∈ s
        · simp [ρmix, hne, hs, eOut, Equiv.piCongrRight, piCommG, Pi.map, Equiv.cast, reindexLin_apply]
          apply congrArg₂ _ <;> funext v <;> simp [Pi.map, piProdEquiv]
        · simp [ρmix, hne, hs, eOut, Equiv.piCongrRight, piCommG, Pi.map, Equiv.cast, reindexLin_apply]
          apply congrArg₂ _ <;> funext v <;> simp [Pi.map, piProdEquiv]
  obtain ⟨Ψ, hΨ_locc, hΨ_act⟩ := hgen Finset.univ
  let eFin : ∀ v, (∀ x : α, Hmix Finset.univ x v) ≃ (∀ x : α, H' x v) :=
    fun v => Equiv.piCongrRight fun x => Equiv.cast (by simp [Hmix])
  refine ⟨(reindexLin (Equiv.piCongrRight eFin)).comp Ψ,
    IsLOCC.comp hΨ_locc (IsLOCC.reindex eFin), fun ρ => ?_⟩
  simp only [LinearMap.comp_apply, hΨ_act ρ]
  ext p q
  simp [reindexLin_apply, piTensorRect_apply, eFin, Equiv.piCongrRight, piCommG, Pi.map, Equiv.cast]
  refine Finset.prod_congr rfl fun i _ => ?_
  apply congrArg₂ _ <;> funext v <;> simp [Pi.map]

/-- Local discard of a passive factor `B` at every vertex `v ∈ V` as an `IsLOCC` channel. -/
theorem exists_discard_factor_LOCC {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (A B : V → Type)
    [∀ v, Fintype (A v)] [∀ v, DecidableEq (A v)]
    [∀ v, Fintype (B v)] [∀ v, DecidableEq (B v)] :
    ∃ Φ : Matrix (∀ v, A v × B v) (∀ v, A v × B v) ℂ →ₗ[ℂ]
          Matrix (∀ v, A v) (∀ v, A v) ℂ,
      IsLOCC Φ ∧
      ∀ (ρA : Matrix (∀ v, A v) (∀ v, A v) ℂ) (ρB : Matrix (∀ v, B v) (∀ v, B v) ℂ),
        Φ (reindexLin (piProdEquiv A B).symm (tensor ρA ρB)) = ρB.trace • ρA := by
  haveI : ∀ v w : V, Fintype (if w = v then B w else Unit) := fun v w => by split <;> infer_instance
  haveI : ∀ v w : V, DecidableEq (if w = v then B w else Unit) := fun v w => by split <;> infer_instance
  let discardOne (v : V) :
      Matrix (∀ w, if w = v then B w else Unit) (∀ w, if w = v then B w else Unit) ℂ →ₗ[ℂ]
      Matrix (∀ w, Unit) (∀ w, Unit) ℂ :=
    (reindexLin (Equiv.piCongrRight fun w =>
      if h : w = v then Equiv.cast (by simp [updType, h])
      else Equiv.cast (by simp [updType, h]))).comp
      (localCPTP v (fun b : B v => Matrix.of fun (_ : Unit) (x : if v = v then B v else Unit) =>
        if cast (by simp) x = b then 1 else 0))
  have hdisc_locc : ∀ v : V, IsLOCC (discardOne v) := fun v => by
    refine IsLOCC.comp (IsLOCC.localCPTP_isLOCC v _ ?_) (IsLOCC.reindex _)
    ext x₁ x₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_unique, conjTranspose_apply,
      of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (cast (by simp) x₁)]
    · simp [cast_inj, eq_comm]
    · intro b _ hb; simp [hb.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Discard all B v factors one vertex at a time using a Finset induction
  let Bmix (s : Finset V) (v : V) : Type := if v ∈ s then Unit else B v
  haveI : ∀ s v, Fintype (Bmix s v) := fun s v => by unfold Bmix; split_ifs <;> infer_instance
  haveI : ∀ s v, DecidableEq (Bmix s v) := fun s v => by unfold Bmix; split_ifs <;> infer_instance
  have hdisc_all : ∀ (s : Finset V),
      ∃ Φs : Matrix (∀ v, B v) (∀ v, B v) ℂ →ₗ[ℂ]
             Matrix (∀ v, Bmix s v) (∀ v, Bmix s v) ℂ,
        IsLOCC Φs ∧
        ∀ (ρB : Matrix (∀ v, B v) (∀ v, B v) ℂ),
          s = Finset.univ → Φs ρB = ρB.trace • 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨reindexLin (Equiv.piCongrRight fun v => Equiv.cast (by simp [Bmix])),
        IsLOCC.reindex _, fun _ h => ?_⟩
      exfalso
      -- handled cleanly below; actually track trace invariance!
      exact Finset.notMem_empty (Classical.arbitrary V) (h.symm ▸ Finset.mem_univ _)
    | @insert v₀ s hv₀ ih =>
      obtain ⟨Φs, hΦs, _⟩ := ih
      let eIn (v : V) : Bmix s v ≃ (if v = v₀ then B v else Unit) × Bmix (insert v₀ s) v :=
        if h : v = v₀ then
          (Equiv.cast (by simp [Bmix, h, hv₀])).trans
            ((prodUnitG (B v)).symm.trans
              (Equiv.prodCongr (Equiv.cast (by simp [h])) (Equiv.cast (by simp [Bmix, h]))))
        else
          (unitProdG (Bmix s v)).symm.trans
            (Equiv.prodCongr (Equiv.cast (by simp [h])) (Equiv.cast (by simp [Bmix, h])))
      let eOut (v : V) : Unit × Bmix (insert v₀ s) v ≃ Bmix (insert v₀ s) v :=
        unitProdG _
      let step := (reindexLin (Equiv.piCongrRight eOut)).comp
        ((liftProd (B := Bmix (insert v₀ s)) (discardOne v₀)).comp
          (reindexLin (Equiv.piCongrRight eIn)))
      refine ⟨step.comp Φs,
        IsLOCC.comp hΦs (IsLOCC.congrEquiv eIn eOut (hdisc_locc v₀).liftProd),
        fun ρB h => ?_⟩
      have hcard1 : ∀ v, Subsingleton (Bmix (insert v₀ s) v) := fun v => by
        have : v ∈ insert v₀ s := h ▸ Finset.mem_univ v
        simp [Bmix, this]; infer_instance
      haveI : Subsingleton (∀ v, Bmix (insert v₀ s) v) := inferInstance
      ext u₁ u₂
      have hu : u₁ = u₂ := Subsingleton.elim _ _
      subst hu
      have htr : ((step.comp Φs) ρB).trace = ρB.trace :=
        (IsLOCC.comp hΦs (IsLOCC.congrEquiv eIn eOut (hdisc_locc v₀).liftProd)).trace_preserving ρB
      have hsum : ((step.comp Φs) ρB).trace = (step.comp Φs) ρB u₁ u₁ := by
        simp only [Matrix.trace, diag_apply]
        exact Finset.sum_eq_single u₁ (fun x _ hx => (hx (Subsingleton.elim x u₁)).elim)
          (fun h' => (h' (Finset.mem_univ _)).elim)
      rw [← hsum, htr, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
  obtain ⟨Φall, hΦall_locc, hΦall_eq⟩ := hdisc_all Finset.univ
  have hΦall_tr : ∀ ρB, Φall ρB = ρB.trace • 1 := fun ρB => hΦall_eq ρB rfl
  let eEnd (v : V) : Bmix Finset.univ v × A v ≃ A v :=
    (Equiv.prodCongr (Equiv.cast (by simp [Bmix])) (Equiv.refl (A v))).trans
      (unitProdG (A v))
  refine ⟨(reindexLin (Equiv.piCongrRight eEnd)).comp
      ((liftProd (B := A) Φall).comp
        (reindexLin (Equiv.piCongrRight fun v => Equiv.prodComm (A v) (B v)))),
    IsLOCC.comp (IsLOCC.comp (IsLOCC.reindex _) hΦall_locc.liftProd) (IsLOCC.reindex _),
    fun ρA ρB => ?_⟩
  ext x y
  have hstep1 :
      reindexLin (Equiv.piCongrRight fun v => Equiv.prodComm (A v) (B v))
        (reindexLin (piProdEquiv A B).symm (tensor ρA ρB)) =
      reindexLin (piProdEquiv B A).symm (tensor ρB ρA) := by
    ext p q; simp [reindexLin_apply, tensor_apply, piProdEquiv, mul_comm]
  simp only [LinearMap.comp_apply, hstep1, liftProd_tensor, hΦall_tr ρB]
  simp only [reindexLin_apply, tensor_apply, piProdEquiv,
    Equiv.arrowProdEquivProdArrow_symm_apply, Equiv.symm_symm, Matrix.smul_apply, smul_eq_mul]
  haveI : Subsingleton (∀ v, Bmix Finset.univ v) := by
    have : ∀ v, Subsingleton (Bmix Finset.univ v) := fun v => by simp [Bmix]; infer_instance
    infer_instance
  simp [Matrix.one_apply, Subsingleton.elim _ _]
  rw [if_pos (Subsingleton.elim _ _)]
  rfl

set_option maxHeartbeats 4000000 in
/-- Keep a single edge `e₀` of `G` and trace out all other edges locally (used for `K_3`
nonvacuity witness). -/
theorem exists_discard_other_edges {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (e₀ : G.edgeSet) {i j : V} (hij : i ≠ j)
    (hlo : edgeLo G e₀ = i) (hhi : edgeHi G e₀ = j) :
    ∃ Λ : Matrix (∀ v, netSpace G d v) (∀ v, netSpace G d v) ℂ →ₗ[ℂ]
          Matrix (∀ v, edgeSpace i j d v) (∀ v, edgeSpace i j d v) ℂ,
      IsLOCC Λ ∧
      reindexLin (edgeSpaceEquiv hij d) (Λ (networkState G d p)) = isoState p d := by
  haveI : Nonempty V := ⟨i⟩
  let Akeep (v : V) : Type := edgeSpace i j d v
  let Bdrop (v : V) : Type := {e : G.edgeSet // v ∈ (e.1 : Sym2 V) ∧ e ≠ e₀} → Fin d
  haveI : ∀ v, Fintype (Bdrop v) := fun v => by unfold Bdrop; infer_instance
  haveI : ∀ v, DecidableEq (Bdrop v) := fun v => by unfold Bdrop; infer_instance
  obtain ⟨Φdrop, hΦdrop_locc, hΦdrop_act⟩ := exists_discard_factor_LOCC Akeep Bdrop
  have hmem_iff : ∀ v : V, v ∈ (e₀.1 : Sym2 V) ↔ v = i ∨ v = j := fun v => by
    rw [edge_eq G e₀, hlo, hhi, Sym2.mem_iff]
  let eSplit (v : V) : netSpace G d v ≃ Akeep v × Bdrop v :=
    { toFun := fun f =>
        (if h : v ∈ (e₀.1 : Sym2 V) then
          cast (by simp [Akeep, edgeSpace, (hmem_iff v).mp h]) (f ⟨e₀, h⟩)
         else
          cast (by
            have hn : ¬ (v = i ∨ v = j) := fun hc => h ((hmem_iff v).mpr hc)
            simp [Akeep, edgeSpace, hn]) (),
         fun ⟨e, he, _⟩ => f ⟨e, he⟩)
      invFun := fun ⟨a, b⟩ ⟨e, he⟩ =>
        if h : e = e₀ then
          cast (by simp [Akeep, edgeSpace, (hmem_iff v).mp (h ▸ he)]) a
        else b ⟨e, he, h⟩
      left_inv := fun f => funext fun ⟨e, he⟩ => by
        by_cases h : e = e₀
        · subst h; simp [he]
        · simp [h]
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (by
          by_cases h : v ∈ (e₀.1 : Sym2 V)
          · simp [h]
          · have hn : ¬ (v = i ∨ v = j) := fun hc => h ((hmem_iff v).mpr hc)
            have : Subsingleton (Akeep v) := by simp [Akeep, edgeSpace, hn]; infer_instance
            exact Subsingleton.elim _ _)
        (funext fun ⟨e, he, hne⟩ => by simp [hne]) }
  refine ⟨Φdrop.comp (reindexLin (Equiv.piCongrRight eSplit)),
    IsLOCC.comp (IsLOCC.reindex eSplit) hΦdrop_locc, ?_⟩
  let eRest : (∀ v, Bdrop v) ≃ ({e : G.edgeSet // e ≠ e₀} → Fin d × Fin d) :=
    { toFun := fun g ⟨e, _⟩ =>
        (g (edgeLo G e) ⟨e, edgeLo_mem G e, by assumption⟩,
         g (edgeHi G e) ⟨e, edgeHi_mem G e, by assumption⟩)
      invFun := fun h v ⟨e, he, hne⟩ =>
        if hv : v = edgeLo G e then (h ⟨e, hne⟩).1 else (h ⟨e, hne⟩).2
      left_inv := fun g => funext fun v => funext fun ⟨e, he, hne⟩ => by
        by_cases hv : v = edgeLo G e
        · subst hv; simp
        · simp only [dif_neg hv]
          have hh : v = edgeHi G e := by
            rw [edge_eq G e] at he; exact (Sym2.mem_iff.mp he).resolve_left hv
          subst hh; rfl
      right_inv := fun h => funext fun ⟨e, hne⟩ => Prod.ext
        (by simp) (by simp [(edgeLo_ne_edgeHi G e).symm]) }
  let ρA : Matrix (∀ v, Akeep v) (∀ v, Akeep v) ℂ :=
    reindexLin (edgeSpaceEquiv hij d).symm (isoState p d)
  let ρB : Matrix (∀ v, Bdrop v) (∀ v, Bdrop v) ℂ :=
    reindexLin eRest.symm (piTensor (fun _ : {e : G.edgeSet // e ≠ e₀} => isoState p d))
  have hNet (f : ∀ v, netSpace G d v) (e : G.edgeSet) :
      netEquiv G d f e = (f (edgeLo G e) ⟨e, edgeLo_mem G e⟩, f (edgeHi G e) ⟨e, edgeHi_mem G e⟩) := rfl
  have hDec (g : ∀ v, Akeep v × Bdrop v) (v : V) (e : G.edgeSet) (he : v ∈ e.val) :
      (Equiv.piCongrRight eSplit).symm g v ⟨e, he⟩ =
      if h : e = e₀ then cast (by simp [Akeep, edgeSpace, (hmem_iff v).mp (h ▸ he)]) (g v).1
      else (g v).2 ⟨e, he, h⟩ := rfl
  have hsplit : reindexLin (Equiv.piCongrRight eSplit) (networkState G d p) =
      reindexLin (piProdEquiv Akeep Bdrop).symm (tensor ρA ρB) := by
    ext p₁ p₂
    simp only [networkState, reindexLin_apply, tensor_apply, piTensorRect_apply, ρA, ρB,
      piProdEquiv, Equiv.arrowProdEquivProdArrow_symm_apply, Equiv.symm_symm]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    congr 1
    · subst i; subst j
      simp only [hNet, hDec, ↓reduceDIte]; rfl
    · refine Finset.prod_bij (fun e he => ⟨e, Finset.ne_of_mem_erase he⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun ⟨e, hne⟩ _ => ⟨e, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩)
        (fun e he => by
          have hne := Finset.ne_of_mem_erase he
          simp only [hNet, hDec, dif_neg hne]; rfl)
  simp only [LinearMap.comp_apply, hsplit, hΦdrop_act ρA ρB]
  have htrB : ρB.trace = 1 := by
    rw [reindexLin_trace, piTensor_trace]
    exact Finset.prod_eq_one fun _ _ => (isoState_isDensity hd hp0 hp1).2
  rw [htrB, one_smul]
  ext x y; simp [ρA, reindexLin_apply]

/-! ## 4. Relay rule and Lemma 6.1 (cross-hop edge-disjointness) -/

/-- Oriented endpoints `(a0, aL)` of distinct vertices `i, j` in `G(k, m)` with `a0.1 ≤ aL.1`. -/
def orientPair {k m : ℕ} (i j : GVert k m) : GVert k m × GVert k m :=
  if i.1.val ≤ j.1.val then (i, j) else (j, i)

lemma orientPair_le {k m : ℕ} (i j : GVert k m) :
    (orientPair i j).1.1.val ≤ (orientPair i j).2.1.val := by
  unfold orientPair; split_ifs <;> dsimp <;> omega

lemma orientPair_ne {k m : ℕ} {i j : GVert k m} (hij : i ≠ j) :
    (orientPair i j).1 ≠ (orientPair i j).2 := by
  unfold orientPair; split_ifs <;> [exact hij; exact hij.symm]

/-- Number of hops between `a0` and `aL`: `1` if same cluster, else `aL.1 - a0.1`. -/
def numHops {k m : ℕ} (i j : GVert k m) : ℕ :=
  let a0 := (orientPair i j).1
  let aL := (orientPair i j).2
  if a0.1.val = aL.1.val then 1 else aL.1.val - a0.1.val

lemma numHops_pos {k m : ℕ} (i j : GVert k m) : 1 ≤ numHops i j := by
  dsimp only [numHops]
  have := orientPair_le i j
  split_ifs <;> omega

lemma numHops_le {k m : ℕ} (hk : 2 ≤ k) (i j : GVert k m) : numHops i j ≤ k - 1 := by
  dsimp only [numHops]
  have h1 := (orientPair i j).1.1.isLt
  have h2 := (orientPair i j).2.1.isLt
  have hle := orientPair_le i j
  split_ifs <;> omega

/-- Relay vertices `a_0, a_1, …, a_L` from `orientPair i j`. -/
def relayVert {k m : ℕ} (hm : 1 ≤ m) (i j : GVert k m)
    (r : Fin (numHops i j + 1)) : GVert k m :=
  let a0 := (orientPair i j).1
  let aL := (orientPair i j).2
  if hr0 : r.val = 0 then a0
  else if hrL : r.val = numHops i j then aL
  else (⟨a0.1.val + r.val, by
    have hlt := r.isLt
    have h2 := aL.1.isLt
    dsimp only [numHops] at hlt hrL
    dsimp only [a0]
    have := orientPair_le i j
    split_ifs at hlt hrL <;> omega⟩, ⟨0, hm⟩)

lemma relayVert_zero {k m : ℕ} (hm : 1 ≤ m) (i j : GVert k m) :
    relayVert hm i j 0 = (orientPair i j).1 := by
  simp [relayVert]

lemma relayVert_last {k m : ℕ} (hm : 1 ≤ m) (i j : GVert k m) :
    relayVert hm i j (Fin.last (numHops i j)) = (orientPair i j).2 := by
  have hp := numHops_pos i j
  simp [relayVert, show numHops i j ≠ 0 by omega]

/-- **(Lemma 6.1a)** All relay vertices are distinct. -/
lemma relayVert_injective {k m : ℕ} (hm : 1 ≤ m) {i j : GVert k m} (hij : i ≠ j) :
    Function.Injective (relayVert hm i j) := by
  intro r₁ r₂ h
  have hp := numHops_pos i j
  have hle := orientPair_le i j
  have hne := orientPair_ne hij
  by_cases hsame : (orientPair i j).1.1.val = (orientPair i j).2.1.val
  · have hL : numHops i j = 1 := by simp [numHops, hsame]
    by_cases h1 : r₁.val = 0 <;> by_cases h2 : r₂.val = 0
    · exact Fin.ext (h1.trans h2.symm)
    · have h2' : r₂.val = numHops i j := by omega
      simp [relayVert, h1, h2', hL] at h; exact (hne h).elim
    · have h1' : r₁.val = numHops i j := by omega
      simp [relayVert, h1', h2, hL] at h; exact (hne h.symm).elim
    · exact Fin.ext (by omega)
  · have hL : numHops i j = (orientPair i j).2.1.val - (orientPair i j).1.1.val := by
      simp [numHops, hsame]
    have hcl : ∀ r : Fin (numHops i j + 1), (relayVert hm i j r).1.val = (orientPair i j).1.1.val + r.val := by
      intro r
      by_cases h0 : r.val = 0 <;> by_cases hlast : r.val = numHops i j <;> simp only [relayVert, h0, hlast, Nat.ne_of_gt (numHops_pos i j), ↓reduceDIte] <;> omega
    have hc := congr_arg (fun v : GVert k m => v.1.val) h
    rw [hcl r₁, hcl r₂] at hc
    exact Fin.ext (by omega)

/-- The `5^ρ` distinct mid vertices in hop `r`'s destination cluster (`m = 5^ρ + 2`). -/
def hopMid {k ρ : ℕ} {i j : GVert k (5 ^ ρ + 2)}
    (r : Fin (numHops i j)) (t : Fin (5 ^ ρ)) : GVert k (5 ^ ρ + 2) :=
  let hm : 1 ≤ 5 ^ ρ + 2 := Nat.le_add_left_of_le (by decide : 1 ≤ 2)
  let a0 := relayVert hm i j r.castSucc
  let aL := relayVert hm i j r.succ
  let s1 := a0.2.val
  let s2 := aL.2.val
  let slot : ℕ :=
    if a0.1.val = aL.1.val then
      let lo := min s1 s2
      let hi := max s1 s2
      if t.val < lo then t.val
      else if t.val + 1 < hi then t.val + 1
      else t.val + 2
    else
      if t.val < s2 then t.val else t.val + 1
  (aL.1, ⟨slot, by
    have ht := t.isLt
    have hs1 := a0.2.isLt
    have hs2 := aL.2.isLt
    dsimp only [slot]; split_ifs <;> omega⟩)

lemma hopMid_ne_endpoints {k ρ : ℕ} {i j : GVert k (5 ^ ρ + 2)} (hij : i ≠ j)
    (r : Fin (numHops i j)) (t : Fin (5 ^ ρ)) :
    hopMid r t ≠ relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2)) i j r.castSucc ∧
    hopMid r t ≠ relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2)) i j r.succ := by
  have hne : relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r.castSucc ≠
      relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r.succ :=
    fun h => Fin.ne_of_lt r.castSucc_lt_succ (relayVert_injective _ hij h)
  constructor
  · intro heq
    have hcl := congr_arg (fun v : GVert k (5 ^ ρ + 2) => v.1.val) heq
    have hsl := congr_arg (fun v : GVert k (5 ^ ρ + 2) => v.2.val) heq
    dsimp only [hopMid] at hcl hsl
    by_cases hsame : (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r.castSucc).1.val =
        (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r.succ).1.val
    · have hsne : (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r.castSucc).2.val ≠
          (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r.succ).2.val :=
        fun h => hne (Prod.ext (Fin.ext hsame) (Fin.ext h))
      simp only [hsame, ↓reduceIte] at hsl
      split_ifs at hsl <;> omega
    · omega
  · intro heq
    have hsl := congr_arg (fun v : GVert k (5 ^ ρ + 2) => v.2.val) heq
    dsimp only [hopMid] at hsl
    by_cases hsame : (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r.castSucc).1.val =
        (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r.succ).1.val
    · have hsne : (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r.castSucc).2.val ≠
          (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r.succ).2.val :=
        fun h => hne (Prod.ext (Fin.ext hsame) (Fin.ext h))
      simp only [hsame, ↓reduceIte] at hsl
      split_ifs at hsl <;> omega
    · simp only [hsame, ↓reduceIte] at hsl
      split_ifs at hsl <;> omega

lemma hopMid_injective {k ρ : ℕ} {i j : GVert k (5 ^ ρ + 2)} (r : Fin (numHops i j)) :
    Function.Injective (hopMid (k := k) (ρ := ρ) r) := by
  intro t₁ t₂ h
  have hsl := congr_arg (fun v : GVert k (5 ^ ρ + 2) => v.2.val) h
  dsimp only [hopMid] at hsl
  apply Fin.ext
  split_ifs at hsl <;> omega

lemma hopMid_adj {k ρ : ℕ} {i j : GVert k (5 ^ ρ + 2)} (hij : i ≠ j)
    (r : Fin (numHops i j)) (t : Fin (5 ^ ρ)) :
    (cliqueChain k (5 ^ ρ + 2)).Adj (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2)) i j r.castSucc) (hopMid r t) ∧
    (cliqueChain k (5 ^ ρ + 2)).Adj (hopMid r t) (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2)) i j r.succ) := by
  obtain ⟨hne1, hne2⟩ := hopMid_ne_endpoints hij r t
  have hcl_step : (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r.castSucc).1.val =
      (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r.succ).1.val ∨
      (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r.castSucc).1.val + 1 =
      (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r.succ).1.val := by
    by_cases hsame : (orientPair i j).1.1.val = (orientPair i j).2.1.val
    · left
      have hL : numHops i j = 1 := by simp [numHops, hsame]
      have hr0 : r.val = 0 := by omega
      have h1 : r.castSucc = 0 := Fin.ext hr0
      have h2 : r.succ = Fin.last (numHops i j) := Fin.ext (by simp [hr0, hL])
      rw [h1, h2, relayVert_zero, relayVert_last]; exact hsame
    · right
      have hle := orientPair_le i j
      have hL : numHops i j = (orientPair i j).2.1.val - (orientPair i j).1.1.val := by
        simp [numHops, hsame]
      have hcl : ∀ s : Fin (numHops i j + 1),
          (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j s).1.val = (orientPair i j).1.1.val + s.val := by
        intro s; by_cases h0 : s.val = 0 <;> by_cases hlast : s.val = numHops i j <;> simp only [relayVert, h0, hlast, Nat.ne_of_gt (numHops_pos i j), ↓reduceDIte] <;> omega
      rw [hcl r.castSucc, hcl r.succ]; simp only [Fin.val_castSucc, Fin.val_succ]; omega
  refine ⟨⟨hne1.symm, ?_⟩, ⟨hne2, Or.inl rfl⟩⟩
  dsimp only [hopMid]
  rcases hcl_step with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- Canonical bijection `CodeIdx ρ ≃ Fin (5 ^ ρ)`. -/
noncomputable def codeIdxEquivFin (ρ : ℕ) : CodeIdx ρ ≃ Fin (5 ^ ρ) :=
  Fintype.equivOfCardEq (by simp [card_CodeIdx])

/-- **(Lemma 6.1)** The hop edge map sending `(r, t, false) ↦ {a_r, x_{r,t}}` and
`(r, t, true) ↦ {x_{r,t}, a_{r+1}}`. -/
noncomputable def hopEdgeMap {k ρ : ℕ} {i j : GVert k (5 ^ ρ + 2)} (hij : i ≠ j)
    (p : Fin (numHops i j) × CodeIdx ρ × Bool) : (cliqueChain k (5 ^ ρ + 2)).edgeSet :=
  let (r, t, b) := p
  let tf := codeIdxEquivFin ρ t
  if b then
    ⟨s(hopMid r tf, relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2)) i j r.succ),
      by simpa [SimpleGraph.mem_edgeSet] using (hopMid_adj hij r tf).2⟩
  else
    ⟨s(relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2)) i j r.castSucc, hopMid r tf),
      by simpa [SimpleGraph.mem_edgeSet] using (hopMid_adj hij r tf).1⟩

/-- **(Lemma 6.1c)** All `2 · L · 5^ρ` edges used across all hops are pairwise distinct. -/
theorem hopEdgeMap_injective {k ρ : ℕ} {i j : GVert k (5 ^ ρ + 2)} (hij : i ≠ j) :
    Function.Injective (hopEdgeMap (k := k) (ρ := ρ) hij) := by
  intro ⟨r₁, t₁, b₁⟩ ⟨r₂, t₂, b₂⟩ heq
  have hval := congr_arg Subtype.val heq
  dsimp only [hopEdgeMap] at hval
  set tf₁ := codeIdxEquivFin ρ t₁
  set tf₂ := codeIdxEquivFin ρ t₂
  set a₁0 := relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r₁.castSucc
  set a₁1 := relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r₁.succ
  set a₂0 := relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r₂.castSucc
  set a₂1 := relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j r₂.succ
  by_cases hsame : (orientPair i j).1.1.val = (orientPair i j).2.1.val
  · have hL : numHops i j = 1 := by simp [numHops, hsame]
    have hr : r₁ = r₂ := Fin.ext (by omega)
    subst hr
    have hne01 : a₁0 ≠ a₁1 := fun h => Fin.ne_of_lt r₁.castSucc_lt_succ (relayVert_injective _ hij h)
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte, Sym2.eq_iff] at hval
      rcases hval with ⟨_, hx⟩ | ⟨h1, h2⟩
      · exact Prod.ext rfl (Prod.ext ((codeIdxEquivFin ρ).injective (hopMid_injective r₁ hx)) rfl)
      · exact ((hopMid_ne_endpoints hij r₁ tf₂).1 h1.symm).elim
    · simp only [Bool.false_eq_true, ↓reduceIte, Sym2.eq_iff] at hval
      rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ((hopMid_ne_endpoints hij r₁ tf₂).1 h1.symm).elim
      · exact (hne01 h1).elim
    · simp only [Bool.false_eq_true, ↓reduceIte, Sym2.eq_iff] at hval
      rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ((hopMid_ne_endpoints hij r₁ tf₁).1 h1).elim
      · exact (hne01 h2.symm).elim
    · simp only [↓reduceIte, Sym2.eq_iff] at hval
      rcases hval with ⟨hx, _⟩ | ⟨h1, h2⟩
      · exact Prod.ext rfl (Prod.ext ((codeIdxEquivFin ρ).injective (hopMid_injective r₁ hx)) rfl)
      · exact ((hopMid_ne_endpoints hij r₁ tf₁).2 h1).elim
  · -- Different-cluster case: label every edge by (min cluster, max cluster)!
    have hle := orientPair_le i j
    have hL : numHops i j = (orientPair i j).2.1.val - (orientPair i j).1.1.val := by
      simp [numHops, hsame]
    have hcl : ∀ s : Fin (numHops i j + 1),
        (relayVert (by exact Nat.le_add_left_of_le (by decide : 1 ≤ 2) : 1 ≤ 5 ^ ρ + 2) i j s).1.val = (orientPair i j).1.1.val + s.val := by
      intro s; by_cases h0 : s.val = 0 <;> by_cases hlast : s.val = numHops i j <;> simp only [relayVert, h0, hlast, Nat.ne_of_gt (numHops_pos i j), ↓reduceDIte] <;> omega
    have hmax_sym : ∀ u w v₁ v₂ : GVert k (5 ^ ρ + 2), s(u, w) = s(v₁, v₂) →
        max u.1.val w.1.val = max v₁.1.val v₂.1.val ∧
        min u.1.val w.1.val = min v₁.1.val v₂.1.val := by
      intro u w v₁ v₂ h
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨max_comm _ _, min_comm _ _⟩
    have hm1 : (hopMid r₁ tf₁).1.val = (orientPair i j).1.1.val + r₁.val + 1 := by
      dsimp only [hopMid]; rw [hcl r₁.succ]; simp only [Fin.val_succ]; omega
    have hm2 : (hopMid r₂ tf₂).1.val = (orientPair i j).1.1.val + r₂.val + 1 := by
      dsimp only [hopMid]; rw [hcl r₂.succ]; simp only [Fin.val_succ]; omega
    have hc10 : a₁0.1.val = (orientPair i j).1.1.val + r₁.val := hcl r₁.castSucc
    have hc11 : a₁1.1.val = (orientPair i j).1.1.val + r₁.val + 1 := by rw [hcl r₁.succ]; simp only [Fin.val_succ]; omega
    have hc20 : a₂0.1.val = (orientPair i j).1.1.val + r₂.val := hcl r₂.castSucc
    have hc21 : a₂1.1.val = (orientPair i j).1.1.val + r₂.val + 1 := by rw [hcl r₂.succ]; simp only [Fin.val_succ]; omega
    simp only [apply_ite Subtype.val] at hval
    change (if b₁ then s(hopMid r₁ tf₁, a₁1) else s(a₁0, hopMid r₁ tf₁)) =
      (if b₂ then s(hopMid r₂ tf₂, a₂1) else s(a₂0, hopMid r₂ tf₂)) at hval
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte] at hval
      have ⟨hmax, _⟩ := hmax_sym _ _ _ _ hval
      have hr : r₁ = r₂ := Fin.ext (by omega)
      subst hr
      rcases Sym2.eq_iff.mp hval with ⟨_, hx⟩ | ⟨h1, _⟩
      · exact Prod.ext rfl (Prod.ext ((codeIdxEquivFin ρ).injective (hopMid_injective r₁ hx)) rfl)
      · exact ((hopMid_ne_endpoints hij r₁ tf₂).1 h1.symm).elim
    · simp only [Bool.false_eq_true, ↓reduceIte] at hval
      have ⟨_, hmin⟩ := hmax_sym _ _ _ _ hval
      have ⟨hmax, _⟩ := hmax_sym _ _ _ _ hval
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte] at hval
      have ⟨_, hmin⟩ := hmax_sym _ _ _ _ hval
      have ⟨hmax, _⟩ := hmax_sym _ _ _ _ hval
      omega
    · simp only [↓reduceIte] at hval
      have ⟨hmax, _⟩ := hmax_sym _ _ _ _ hval
      have hr : r₁ = r₂ := Fin.ext (by omega)
      subst hr
      rcases Sym2.eq_iff.mp hval with ⟨hx, _⟩ | ⟨h1, _⟩
      · exact Prod.ext rfl (Prod.ext ((codeIdxEquivFin ρ).injective (hopMid_injective r₁ hx)) rfl)
      · exact ((hopMid_ne_endpoints hij r₁ tf₁).2 h1).elim

end NoisyGmeThm1
