import Mathlib

/-!
# Finite and lattice Fortuin–Kasteleyn (FK) random-cluster model definitions

This file defines:
- Finite graphs (allowing parallel edges and loops) `FinGraph V E`
- Boundary/vertex identifications `ξ : Setoid V`
- Finite-volume FK measure `φ^ξ_{G,p,q}(ω) = (Z^ξ_{G,p,q})^{-1} p^{o(ω)} (1-p)^{c(ω)} q^{k^ξ(ω)}`
- Domain Markov property, conditional single-edge probabilities, Holley/FKG inequality,
  monotonicity in parameter `p` and identification partition `ξ`
- Derivative formula for expectations and log-probabilities (`\eqref{der}`)
- The integer lattice `ℤ^d`, boxes `B_n`, inner boundaries `∂B_n`, 2D slabs `S(L, N)`
- Verbatim definitions of `θ(p, q)`, `p_c(q, d)`, and `p̂_c(q, d)` matching `question.md`.
-/

namespace FkSlab

open scoped BigOperators
open Finset

/-! ## Finite graphs and FK measures -/

/-- A finite multigraph (allowing parallel edges and loops) on vertex type `V` and edge type `E`. -/
structure FinGraph (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] where
  src : E → V
  dst : E → V

namespace FinGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- An edge configuration assigns each edge open (`true`) or closed (`false`). -/
abbrev Config (E : Type*) := E → Bool

/-- Number of open edges in configuration `ω`. -/
def openCount (ω : Config E) : ℕ :=
  (Finset.univ.filter (fun e => ω e = true)).card

/-- Number of closed edges in configuration `ω`. -/
def closedCount (ω : Config E) : ℕ :=
  (Finset.univ.filter (fun e => ω e = false)).card

lemma openCount_add_closedCount (ω : Config E) :
    openCount ω + closedCount ω = Fintype.card E := by
  classical
  unfold openCount closedCount
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun e => ω e = true)
  rw [Finset.card_univ] at this
  have hconv : (Finset.univ.filter (fun e => ¬ω e = true)) = Finset.univ.filter (fun e => ω e = false) := by
    ext e; simp
  rwa [hconv] at this

/-- Elementary adjacency relation induced by identifications `ξ` and open edges of `ω`. -/
def adjRel (G : FinGraph V E) (ξ : Setoid V) (ω : Config E) (u v : V) : Prop :=
  ξ.r u v ∨ ∃ e : E, ω e = true ∧ ((G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u))

/-- Connectedness relation (equivalence closure of `adjRel`) under identifications `ξ` and `ω`. -/
def connRel (G : FinGraph V E) (ξ : Setoid V) (ω : Config E) : V → V → Prop :=
  Relation.EqvGen (G.adjRel ξ ω)

/-- The setoid of connected components under identifications `ξ` and open edges `ω`. -/
def connSetoid (G : FinGraph V E) (ξ : Setoid V) (ω : Config E) : Setoid V where
  r := G.connRel ξ ω
  iseqv := Relation.EqvGen.is_equivalence _

/-- Decidability of `connRel` via classical logic (for noncomputable real-valued sums). -/
noncomputable local instance decConnSetoid (G : FinGraph V E) (ξ : Setoid V) (ω : Config E) :
    DecidableRel (G.connSetoid ξ ω).r := Classical.decRel _

/-- Number of connected components `k^ξ_G(ω)` after identification `ξ`, including isolated vertices. -/
noncomputable def compCount (G : FinGraph V E) (ξ : Setoid V) (ω : Config E) : ℕ :=
  Fintype.card (Quotient (G.connSetoid ξ ω))

/-- Unnormalized FK weight `p^{o(ω)} (1-p)^{c(ω)} q^{k^ξ_G(ω)}`. -/
noncomputable def fkWeight (G : FinGraph V E) (ξ : Setoid V) (p q : ℝ) (ω : Config E) : ℝ :=
  p ^ openCount ω * (1 - p) ^ closedCount ω * q ^ G.compCount ξ ω

/-- FK partition function `Z^ξ_{G,p,q}`. -/
noncomputable def fkZ (G : FinGraph V E) (ξ : Setoid V) (p q : ℝ) : ℝ :=
  ∑ ω : Config E, G.fkWeight ξ p q ω

/-- Finite-volume FK probability mass function `φ^ξ_{G,p,q}(ω)`. -/
noncomputable def fkProb (G : FinGraph V E) (ξ : Setoid V) (p q : ℝ) (ω : Config E) : ℝ :=
  G.fkWeight ξ p q ω / G.fkZ ξ p q

/-- Expectation of an observable `f` under `φ^ξ_{G,p,q}`. -/
noncomputable def fkExpect (G : FinGraph V E) (ξ : Setoid V) (p q : ℝ) (f : Config E → ℝ) : ℝ :=
  ∑ ω : Config E, G.fkProb ξ p q ω * f ω

/-- Probability of an event `A` under `φ^ξ_{G,p,q}`. -/
noncomputable def fkEventProb (G : FinGraph V E) (ξ : Setoid V) (p q : ℝ) (A : Config E → Prop) : ℝ :=
  by
    classical
    exact ∑ ω : Config E, if A ω then G.fkProb ξ p q ω else 0

/-- Covariance of two observables under `φ^ξ_{G,p,q}`. -/
noncomputable def fkCov (G : FinGraph V E) (ξ : Setoid V) (p q : ℝ)
    (f g : Config E → ℝ) : ℝ :=
  G.fkExpect ξ p q (fun ω => f ω * g ω) - G.fkExpect ξ p q f * G.fkExpect ξ p q g

/-- Variance of an observable under `φ^ξ_{G,p,q}`. -/
noncomputable def fkVar (G : FinGraph V E) (ξ : Setoid V) (p q : ℝ) (f : Config E → ℝ) : ℝ :=
  G.fkCov ξ p q f f

/-! ### Component count under single-edge flips -/

/-- Set edge `e` to boolean value `b` in configuration `ω`. -/
def flipTo (ω : Config E) (e : E) (b : Bool) : Config E :=
  Function.update ω e b

lemma connRel_mono_of_le (G : FinGraph V E) {ξ₁ ξ₂ : Setoid V} {ω₁ ω₂ : Config E}
    (hξ : ξ₁ ≤ ξ₂) (hω : ∀ e, ω₁ e = true → ω₂ e = true) {u v : V}
    (h : G.connRel ξ₁ ω₁ u v) : G.connRel ξ₂ ω₂ u v := by
  induction h with
  | rel x y hxy =>
    apply Relation.EqvGen.rel
    rcases hxy with h1 | ⟨e, he, hend⟩
    · exact Or.inl (hξ h1)
    · exact Or.inr ⟨e, hω e he, hend⟩
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm x y ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans x y z ih1 ih2

/-- Closing edge `e` does not change connectedness if `src e` and `dst e` remain connected. -/
lemma connRel_flip_false_iff_of_conn (G : FinGraph V E) (ξ : Setoid V) (ω : Config E) (e : E)
    (hconn : G.connRel ξ (flipTo ω e false) (G.src e) (G.dst e)) (u v : V) :
    G.connRel ξ (flipTo ω e true) u v ↔ G.connRel ξ (flipTo ω e false) u v := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      rcases hxy with hξ | ⟨e', he', hend⟩
      · exact Relation.EqvGen.rel x y (Or.inl hξ)
      · by_cases hee : e' = e
        · subst hee
          rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hconn
          · exact Relation.EqvGen.symm _ _ hconn
        · apply Relation.EqvGen.rel
          refine Or.inr ⟨e', ?_, hend⟩
          simpa [flipTo, hee] using he'
    | refl x => exact Relation.EqvGen.refl x
    | symm x y _ ih => exact Relation.EqvGen.symm x y ih
    | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans x y z ih1 ih2
  · apply G.connRel_mono_of_le le_rfl
    intro e' he'
    by_cases hee : e' = e
    · subst hee; simp [flipTo] at he'
    · simpa [flipTo, hee] using he'

/-- Component count change under opening an edge `e`:
either `0` (if `src e` and `dst e` are already connected with `e` closed) or `-1` (otherwise). -/
lemma compCount_flip_true (G : FinGraph V E) (ξ : Setoid V) (ω : Config E) (e : E) :
    letI : Decidable (G.connRel ξ (flipTo ω e false) (G.src e) (G.dst e)) := Classical.dec _
    G.compCount ξ (flipTo ω e true) =
      if G.connRel ξ (flipTo ω e false) (G.src e) (G.dst e)
      then G.compCount ξ (flipTo ω e false)
      else G.compCount ξ (flipTo ω e false) - 1 := by
  classical
  set ω₀ := flipTo ω e false
  set ω₁ := flipTo ω e true
  set s₀ := G.connSetoid ξ ω₀
  set s₁ := G.connSetoid ξ ω₁
  set a := G.src e
  set b := G.dst e
  by_cases hconn : G.connRel ξ ω₀ a b
  · rw [if_pos hconn]
    unfold compCount
    have heq : G.connSetoid ξ ω₁ = G.connSetoid ξ ω₀ := by
      ext u v
      exact G.connRel_flip_false_iff_of_conn ξ ω e hconn u v
    exact Fintype.card_congr (Equiv.cast (congrArg Quotient heq))
  · rw [if_neg hconn]
    -- The quotient by s₁ is obtained from the quotient by s₀ by identifying [[a]] and [[b]].
    let qa : Quotient s₀ := Quotient.mk s₀ a
    let qb : Quotient s₀ := Quotient.mk s₀ b
    have hneq : qa ≠ qb := by
      intro h
      exact hconn (Quotient.exact h)
    -- Show every relation in s₁ is equivalent to (s₀ u v) ∨ (u ≈ a ∧ v ≈ b) ∨ (u ≈ b ∧ v ≈ a).
    let r : V → V → Prop := fun u v =>
      G.connRel ξ ω₀ u v ∨
      (G.connRel ξ ω₀ u a ∧ G.connRel ξ ω₀ v b) ∨
      (G.connRel ξ ω₀ u b ∧ G.connRel ξ ω₀ v a)
    have hr_equiv : Equivalence r := by
      refine ⟨?_, ?_, ?_⟩
      · intro x; exact Or.inl (Relation.EqvGen.refl x)
      · intro x y h
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Relation.EqvGen.symm _ _ h)
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · intro x y z hxy hyz
        rcases hxy with h1 | ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩ <;>
        rcases hyz with h2 | ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1 h2a, h2b⟩)
        · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1 h2b, h2a⟩)
        · exact Or.inr (Or.inl ⟨h1a, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h1b⟩)
        · exact absurd (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2a) h1b)
            (fun hc : G.connRel ξ ω₀ a b => hconn hc)
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1a (Relation.EqvGen.symm _ _ h2a))
        · exact Or.inr (Or.inr ⟨h1b, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h1a⟩)
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1b (Relation.EqvGen.symm _ _ h2b))
        · exact absurd (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2b) h1a)
            (fun hc : G.connRel ξ ω₀ b a => hconn (Relation.EqvGen.symm _ _ hc))
    have hrel_iff : ∀ u v, G.connRel ξ ω₁ u v ↔ r u v := by
      intro u v
      constructor
      · intro h
        induction h with
        | rel x y hxy =>
          rcases hxy with hξ | ⟨e', he', hend⟩
          · exact Or.inl (Relation.EqvGen.rel x y (Or.inl hξ))
          · by_cases hee : e' = e
            · subst hee
              rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
              · exact Or.inr (Or.inr ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
            · exact Or.inl (Relation.EqvGen.rel x y (Or.inr ⟨e', by simpa [ω₀, ω₁, flipTo, hee] using he', hend⟩))
        | refl x => exact hr_equiv.refl x
        | symm x y _ ih => exact hr_equiv.symm ih
        | trans x y z _ _ ih1 ih2 => exact hr_equiv.trans ih1 ih2
      · intro h
        have hstep : G.connRel ξ ω₁ a b :=
          Relation.EqvGen.rel a b (Or.inr ⟨e, by simp [ω₁, flipTo], Or.inl ⟨rfl, rfl⟩⟩)
        have hmono : ∀ {x y}, G.connRel ξ ω₀ x y → G.connRel ξ ω₁ x y :=
          G.connRel_mono_of_le le_rfl (fun e' he' => by
            by_cases hee : e' = e
            · subst hee; simp [ω₀, flipTo] at he'
            · simpa [ω₀, ω₁, flipTo, hee] using he')
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hmono h
        · exact Relation.EqvGen.trans _ _ _ (hmono h1)
            (Relation.EqvGen.trans _ _ _ hstep (Relation.EqvGen.symm _ _ (hmono h2)))
        · exact Relation.EqvGen.trans _ _ _ (hmono h1)
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hstep) (Relation.EqvGen.symm _ _ (hmono h2)))
    -- Bijection between Quotient s₁ and {q : Quotient s₀ // q ≠ qb}.
    unfold compCount
    let f : Quotient s₁ → {q : Quotient s₀ // q ≠ qb} :=
      Quotient.lift (fun u =>
        if hu : Quotient.mk s₀ u = qb then ⟨qa, hneq⟩ else ⟨Quotient.mk s₀ u, hu⟩) (by
          intro u v huv
          have hrv := (hrel_iff u v).mp huv
          apply Subtype.ext
          rcases hrv with h0 | ⟨ha, hb⟩ | ⟨hb, ha⟩
          · have hq : Quotient.mk s₀ u = Quotient.mk s₀ v := Quotient.sound h0
            simp only [hq]
          · have hu : Quotient.mk s₀ u = qa := Quotient.sound ha
            have hv : Quotient.mk s₀ v = qb := Quotient.sound hb
            simp [hu, hv, hneq]
          · have hu : Quotient.mk s₀ u = qb := Quotient.sound hb
            have hv : Quotient.mk s₀ v = qa := Quotient.sound ha
            simp [hu, hv, hneq])
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        induction x using Quotient.ind with
        | _ u =>
          induction y using Quotient.ind with
          | _ v =>
            have hval := congrArg Subtype.val hxy
            dsimp [f] at hval
            apply Quotient.sound
            apply (hrel_iff u v).mpr
            by_cases hu : Quotient.mk s₀ u = qb <;> by_cases hv : Quotient.mk s₀ v = qb
            · simp [hu, hv] at hval
              exact Or.inl (Quotient.exact (hu.trans hv.symm))
            · simp [hu, hv] at hval
              exact Or.inr (Or.inr ⟨Quotient.exact hu, Quotient.exact hval.symm⟩)
            · simp [hu, hv] at hval
              exact Or.inr (Or.inl ⟨Quotient.exact hval, Quotient.exact hv⟩)
            · simp [hu, hv] at hval
              exact Or.inl (Quotient.exact hval)
      · intro ⟨q, hq⟩
        induction q using Quotient.ind with
        | _ u =>
          refine ⟨Quotient.mk s₁ u, ?_⟩
          apply Subtype.ext
          dsimp [f]
          simp [hq]
    rw [Fintype.card_of_bijective hbij]
    have : Fintype.card {q : Quotient s₀ // q ≠ qb} = Fintype.card (Quotient s₀) - 1 := by
      rw [Fintype.card_subtype_compl]
      simp
    exact this

/-- Component count changes by at most `1` when adding an elementary identification `(u, v)`. -/
lemma compCount_join_eq (G : FinGraph V E) (ξ : Setoid V) (ω : Config E) (u v : V) :
    letI : Decidable (G.connRel ξ ω u v) := Classical.dec _
    let ξ' : Setoid V :=
      { r := Relation.EqvGen (fun x y => ξ.r x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
        iseqv := Relation.EqvGen.is_equivalence _ }
    G.compCount ξ' ω =
      if G.connRel ξ ω u v then G.compCount ξ ω else G.compCount ξ ω - 1 := by
  classical
  -- Add a dummy open edge between u and v!
  let G' : FinGraph V (Option E) :=
    { src := fun oe => match oe with | none => u | some e => G.src e
      dst := fun oe => match oe with | none => v | some e => G.dst e }
  let ω₀ : Config (Option E) := fun oe => match oe with | none => false | some e => ω e
  have h0 : G'.compCount ξ ω₀ = G.compCount ξ ω := by
    unfold compCount
    have hset : G'.connSetoid ξ ω₀ = G.connSetoid ξ ω := by
      ext x y
      constructor
      · intro h
        induction h with
        | rel a b hab =>
          rcases hab with hξ | ⟨oe, hoe, hend⟩
          · exact Relation.EqvGen.rel a b (Or.inl hξ)
          · cases oe with
            | none => simp [ω₀] at hoe
            | some e => exact Relation.EqvGen.rel a b (Or.inr ⟨e, hoe, hend⟩)
        | refl a => exact Relation.EqvGen.refl a
        | symm a b _ ih => exact Relation.EqvGen.symm a b ih
        | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans a b c ih1 ih2
      · intro h
        induction h with
        | rel a b hab =>
          rcases hab with hξ | ⟨e, he, hend⟩
          · exact Relation.EqvGen.rel a b (Or.inl hξ)
          · exact Relation.EqvGen.rel a b (Or.inr ⟨some e, he, hend⟩)
        | refl a => exact Relation.EqvGen.refl a
        | symm a b _ ih => exact Relation.EqvGen.symm a b ih
        | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans a b c ih1 ih2
    exact Fintype.card_congr (Equiv.cast (congrArg Quotient hset))
  let ξ' : Setoid V :=
    { r := Relation.EqvGen (fun x y => ξ.r x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
      iseqv := Relation.EqvGen.is_equivalence _ }
  have h1 : G'.compCount ξ (flipTo ω₀ none true) = G.compCount ξ' ω := by
    unfold compCount
    have hset : G'.connSetoid ξ (flipTo ω₀ none true) = G.connSetoid ξ' ω := by
      ext x y
      constructor
      · intro h
        induction h with
        | rel a b hab =>
          rcases hab with hξ | ⟨oe, hoe, hend⟩
          · exact Relation.EqvGen.rel a b (Or.inl (Relation.EqvGen.rel a b (Or.inl hξ)))
          · cases oe with
            | none =>
              rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))))
              · exact Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩))))
            | some e =>
              exact Relation.EqvGen.rel a b (Or.inr ⟨e, by simpa [ω₀, flipTo] using hoe, hend⟩)
        | refl a => exact Relation.EqvGen.refl a
        | symm a b _ ih => exact Relation.EqvGen.symm a b ih
        | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans a b c ih1 ih2
      · intro h
        induction h with
        | rel a b hab =>
          rcases hab with hξ' | ⟨e, he, hend⟩
          · induction hξ' with
            | rel c d hcd =>
              rcases hcd with hξ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Relation.EqvGen.rel c d (Or.inl hξ)
              · exact Relation.EqvGen.rel _ _ (Or.inr ⟨none, by simp [flipTo], Or.inl ⟨rfl, rfl⟩⟩)
              · exact Relation.EqvGen.rel _ _ (Or.inr ⟨none, by simp [flipTo], Or.inr ⟨rfl, rfl⟩⟩)
            | refl c => exact Relation.EqvGen.refl c
            | symm c d _ ih => exact Relation.EqvGen.symm c d ih
            | trans c d e _ _ ih1 ih2 => exact Relation.EqvGen.trans c d e ih1 ih2
          · exact Relation.EqvGen.rel a b (Or.inr ⟨some e, by simpa [ω₀, flipTo] using he, hend⟩)
        | refl a => exact Relation.EqvGen.refl a
        | symm a b _ ih => exact Relation.EqvGen.symm a b ih
        | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans a b c ih1 ih2
    exact Fintype.card_congr (Equiv.cast (congrArg Quotient hset))
  have hflip := G'.compCount_flip_true ξ ω₀ none
  have hω0_eq : flipTo ω₀ none false = ω₀ := by
    ext oe; cases oe <;> simp [ω₀, flipTo]
  have hconn_iff : G'.connRel ξ ω₀ u v ↔ G.connRel ξ ω u v := by
    have hset : G'.connSetoid ξ ω₀ = G.connSetoid ξ ω := by
      ext x y
      constructor
      · intro h
        induction h with
        | rel a b hab =>
          rcases hab with hξ | ⟨oe, hoe, hend⟩
          · exact Relation.EqvGen.rel a b (Or.inl hξ)
          · cases oe with
            | none => simp [ω₀] at hoe
            | some e => exact Relation.EqvGen.rel a b (Or.inr ⟨e, hoe, hend⟩)
        | refl a => exact Relation.EqvGen.refl a
        | symm a b _ ih => exact Relation.EqvGen.symm a b ih
        | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans a b c ih1 ih2
      · intro h
        induction h with
        | rel a b hab =>
          rcases hab with hξ | ⟨e, he, hend⟩
          · exact Relation.EqvGen.rel a b (Or.inl hξ)
          · exact Relation.EqvGen.rel a b (Or.inr ⟨some e, he, hend⟩)
        | refl a => exact Relation.EqvGen.refl a
        | symm a b _ ih => exact Relation.EqvGen.symm a b ih
        | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans a b c ih1 ih2
    exact iff_of_eq (congrArg (fun s : Setoid V => s.r u v) hset)
  rw [hω0_eq] at hflip
  dsimp [G'] at hflip
  rw [h1, h0] at hflip
  have hiff : ∀ {P1 P2 : Prop} [Decidable P1] [Decidable P2] (h : P1 ↔ P2) (a b : ℕ),
      (if P1 then a else b) = (if P2 then a else b) := by
    intro P1 P2 _ _ h a b
    by_cases hp : P1
    · rw [if_pos hp, if_pos (h.mp hp)]
    · rw [if_neg hp, if_neg (fun hb => hp (h.mpr hb))]
  exact hflip.trans (hiff hconn_iff _ _)

/-! ### Positivity and basic properties -/

lemma fkWeight_nonneg (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (ω : Config E) :
    0 ≤ G.fkWeight ξ p q ω := by
  unfold fkWeight
  have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

lemma fkWeight_pos (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (ω : Config E) :
    0 < G.fkWeight ξ p q ω := by
  unfold fkWeight
  have : 0 < 1 - p := sub_pos.mpr hp1
  positivity

lemma fkZ_pos (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) :
    0 < G.fkZ ξ p q := by
  unfold fkZ
  have hne : (Finset.univ : Finset (Config E)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun ω _ => G.fkWeight_pos ξ hp0 hp1 hq ω) hne

lemma fkZ_pos_of_Icc (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) :
    0 < G.fkZ ξ p q := by
  unfold fkZ
  by_cases h0 : p = 0
  · subst h0
    let ω₀ : Config E := fun _ => false
    have hpos : 0 < G.fkWeight ξ 0 q ω₀ := by
      unfold fkWeight
      have ho : openCount ω₀ = 0 := by simp [openCount, ω₀]
      simp [ho]
      positivity
    exact lt_of_lt_of_le hpos (Finset.single_le_sum
      (fun ω _ => G.fkWeight_nonneg ξ le_rfl (by norm_num) hq.le ω) (Finset.mem_univ ω₀))
  · by_cases h1 : p = 1
    · subst h1
      let ω₁ : Config E := fun _ => true
      have hpos : 0 < G.fkWeight ξ 1 q ω₁ := by
        unfold fkWeight
        have hc : closedCount ω₁ = 0 := by simp [closedCount, ω₁]
        simp [hc]
        positivity
      exact lt_of_lt_of_le hpos (Finset.single_le_sum
        (fun ω _ => G.fkWeight_nonneg ξ (by norm_num) le_rfl hq.le ω) (Finset.mem_univ ω₁))
    · exact G.fkZ_pos ξ (lt_of_le_of_ne hp0 (Ne.symm h0)) (lt_of_le_of_ne hp1 h1) hq

lemma fkProb_nonneg (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) (ω : Config E) :
    0 ≤ G.fkProb ξ p q ω :=
  div_nonneg (G.fkWeight_nonneg ξ hp0 hp1 hq.le ω) (G.fkZ_pos_of_Icc ξ hp0 hp1 hq).le

lemma fkProb_pos (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (ω : Config E) :
    0 < G.fkProb ξ p q ω :=
  div_pos (G.fkWeight_pos ξ hp0 hp1 hq ω) (G.fkZ_pos ξ hp0 hp1 hq)

lemma sum_fkProb_eq_one (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) :
    ∑ ω : Config E, G.fkProb ξ p q ω = 1 := by
  unfold fkProb
  rw [← Finset.sum_div]
  exact div_self (G.fkZ_pos_of_Icc ξ hp0 hp1 hq).ne'

lemma fkEventProb_nonneg (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) (A : Config E → Prop) :
    0 ≤ G.fkEventProb ξ p q A := by
  classical
  unfold fkEventProb
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact G.fkProb_nonneg ξ hp0 hp1 hq ω
  · exact le_rfl

lemma fkEventProb_le_one (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) (A : Config E → Prop) :
    G.fkEventProb ξ p q A ≤ 1 := by
  classical
  rw [← G.sum_fkProb_eq_one ξ hp0 hp1 hq]
  unfold fkEventProb
  apply Finset.sum_le_sum
  intro ω _
  split_ifs
  · exact le_rfl
  · exact G.fkProb_nonneg ξ hp0 hp1 hq ω

lemma fkEventProb_compl (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) (A : Config E → Prop) :
    G.fkEventProb ξ p q (fun ω => ¬ A ω) = 1 - G.fkEventProb ξ p q A := by
  classical
  have hsum : G.fkEventProb ξ p q A + G.fkEventProb ξ p q (fun ω => ¬ A ω) = 1 := by
    rw [← G.sum_fkProb_eq_one ξ hp0 hp1 hq]
    unfold fkEventProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    by_cases h : A ω <;> simp [h]
  linarith

lemma fkEventProb_mono (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) {A B : Config E → Prop}
    (hAB : ∀ ω, A ω → B ω) :
    G.fkEventProb ξ p q A ≤ G.fkEventProb ξ p q B := by
  classical
  unfold fkEventProb
  apply Finset.sum_le_sum
  intro ω _
  by_cases hA : A ω
  · simp [hA, hAB ω hA]
  · simp only [hA, ↓reduceIte]
    split_ifs
    · exact G.fkProb_nonneg ξ hp0 hp1 hq ω
    · exact le_rfl

/-! ### Conditional single-edge open probability -/

lemma openCount_flip_true (ω : Config E) (e : E) :
    openCount (flipTo ω e true) = openCount (flipTo ω e false) + 1 := by
  classical
  unfold openCount
  have hsub : Finset.univ.filter (fun e' => flipTo ω e false e' = true) ⊆
      Finset.univ.filter (fun e' => flipTo ω e true e' = true) := by
    intro e' he'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
    by_cases hee : e' = e
    · subst hee; simp [flipTo] at he'
    · simpa [flipTo, hee] using he'
  have hins : Finset.univ.filter (fun e' => flipTo ω e true e' = true) =
      insert e (Finset.univ.filter (fun e' => flipTo ω e false e' = true)) := by
    ext e'
    unfold flipTo
    by_cases hee : e' = e
    · subst hee
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or,
                 Function.update_self]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hee, false_or,
                 Function.update_of_ne hee]
  have hnotmem : e ∉ Finset.univ.filter (fun e' => flipTo ω e false e' = true) := by
    unfold flipTo
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self,
               Bool.false_eq_true, not_false_eq_true]
  rw [hins, Finset.card_insert_of_notMem hnotmem]

lemma closedCount_flip_false (ω : Config E) (e : E) :
    closedCount (flipTo ω e false) = closedCount (flipTo ω e true) + 1 := by
  have h1 := openCount_add_closedCount (flipTo ω e true)
  have h2 := openCount_add_closedCount (flipTo ω e false)
  have h3 := openCount_flip_true ω e
  omega

/-- Ratio of FK weights for edge `e` open vs closed given all other edges. -/
lemma fkWeight_ratio_flip (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (ω : Config E) (e : E) :
    letI : Decidable (G.connRel ξ (flipTo ω e false) (G.src e) (G.dst e)) := Classical.dec _
    G.fkWeight ξ p q (flipTo ω e true) / G.fkWeight ξ p q (flipTo ω e false) =
      if G.connRel ξ (flipTo ω e false) (G.src e) (G.dst e)
      then p / (1 - p)
      else p / (q * (1 - p)) := by
  classical
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hq0 : q ≠ 0 := hq.ne'
  have hcc := G.compCount_flip_true ξ ω e
  have ho := openCount_flip_true ω e
  have hc := closedCount_flip_false ω e
  unfold fkWeight
  rw [ho, hc, pow_succ, pow_succ]
  by_cases hconn : G.connRel ξ (flipTo ω e false) (G.src e) (G.dst e)
  · simp only [if_pos hconn] at hcc ⊢
    rw [hcc]
    have hpow_ne : p ^ openCount (flipTo ω e false) * (1 - p) ^ closedCount (flipTo ω e true) *
        q ^ G.compCount ξ (flipTo ω e false) ≠ 0 := by
      have : 0 < 1 - p := sub_pos.mpr hp1
      positivity
    field_simp
  · rw [ite_eq_right hconn] at hcc ⊢
    rw [hcc]
    have hcomp_pos : 1 ≤ G.compCount ξ (flipTo ω e false) := by
      unfold compCount
      have : Nonempty (Quotient (G.connSetoid ξ (flipTo ω e false))) :=
        ⟨Quotient.mk _ (G.src e)⟩
      exact Fintype.card_pos
    have hqpow : q ^ G.compCount ξ (flipTo ω e false) =
        q ^ (G.compCount ξ (flipTo ω e false) - 1) * q := by
      conv_lhs => rw [← Nat.sub_add_cancel hcomp_pos, pow_succ]
    rw [hqpow]
    have hpow_ne : p ^ openCount (flipTo ω e false) * (1 - p) ^ closedCount (flipTo ω e true) *
        q ^ (G.compCount ξ (flipTo ω e false) - 1) ≠ 0 := by
      have : 0 < 1 - p := sub_pos.mpr hp1
      positivity
    field_simp

/-- Conditional open probability of edge `e` given all other edges:
`p` if `src e` and `dst e` are already connected, and `p / (p + q * (1 - p))` otherwise. -/
lemma fkProb_cond_open (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (ω : Config E) (e : E) :
    letI : Decidable (G.connRel ξ (flipTo ω e false) (G.src e) (G.dst e)) := Classical.dec _
    G.fkWeight ξ p q (flipTo ω e true) /
      (G.fkWeight ξ p q (flipTo ω e true) + G.fkWeight ξ p q (flipTo ω e false)) =
      if G.connRel ξ (flipTo ω e false) (G.src e) (G.dst e)
      then p
      else p / (p + q * (1 - p)) := by
  classical
  have hr := G.fkWeight_ratio_flip ξ hp0 hp1 hq ω e
  have hw0 : G.fkWeight ξ p q (flipTo ω e false) ≠ 0 := (G.fkWeight_pos ξ hp0 hp1 hq _).ne'
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hq0 : q ≠ 0 := hq.ne'
  have hden : p + q * (1 - p) ≠ 0 := by
    have : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  have hrew : G.fkWeight ξ p q (flipTo ω e true) /
      (G.fkWeight ξ p q (flipTo ω e true) + G.fkWeight ξ p q (flipTo ω e false)) =
      (G.fkWeight ξ p q (flipTo ω e true) / G.fkWeight ξ p q (flipTo ω e false)) /
      (G.fkWeight ξ p q (flipTo ω e true) / G.fkWeight ξ p q (flipTo ω e false) + 1) := by
    field_simp
  rw [hrew, hr]
  by_cases hconn : G.connRel ξ (flipTo ω e false) (G.src e) (G.dst e)
  · simp only [hconn, ↓reduceIte]; field_simp; ring
  · simp only [hconn, ↓reduceIte]; field_simp

/-! ### Holley's inequality and FKG positive association -/

/-- A function `f : Config E → ℝ` is increasing (monotone) w.r.t. the pointwise order. -/
def IsIncreasing (f : Config E → ℝ) : Prop :=
  ∀ ω₁ ω₂ : Config E, (∀ e, ω₁ e = true → ω₂ e = true) → f ω₁ ≤ f ω₂

/-- An event `A : Config E → Prop` is increasing. -/
def IsIncEvent (A : Config E → Prop) : Prop :=
  ∀ ω₁ ω₂ : Config E, (∀ e, ω₁ e = true → ω₂ e = true) → A ω₁ → A ω₂

/-- Coordinatewise `∨` and `∧` on edge configurations. -/
def cfgMax (ω₁ ω₂ : Config E) : Config E := fun e => ω₁ e || ω₂ e
def cfgMin (ω₁ ω₂ : Config E) : Config E := fun e => ω₁ e && ω₂ e

/-- Submodularity of component count: `k(ω₁) + k(ω₂) ≤ k(ω₁ ∨ ω₂) + k(ω₁ ∧ ω₂)`. -/
lemma compCount_supermodular (G : FinGraph V E) (ξ : Setoid V) (ω₁ ω₂ : Config E) :
    G.compCount ξ ω₁ + G.compCount ξ ω₂ ≤
      G.compCount ξ (cfgMax ω₁ ω₂) + G.compCount ξ (cfgMin ω₁ ω₂) := by
  classical
  set D : Finset E := Finset.univ.filter (fun e => ω₁ e = true ∧ ω₂ e = false)
  suffices hstep : ∀ (T : Finset E) (α : Config E),
      (∀ e, α e = true ∧ ω₂ e = false → e ∈ T) →
      G.compCount ξ α + G.compCount ξ ω₂ ≤
        G.compCount ξ (cfgMax α ω₂) + G.compCount ξ (cfgMin α ω₂) by
    exact hstep D ω₁ (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro α hα
    have hle : ∀ e, α e = true → ω₂ e = true := fun e he => by
      cases h2 : ω₂ e
      · exact (Finset.notMem_empty e (hα e ⟨he, h2⟩)).elim
      · rfl
    have hmax : cfgMax α ω₂ = ω₂ := by
      funext e; simp only [cfgMax]; cases h1 : α e <;> cases h2 : ω₂ e <;> simp_all
    have hmin : cfgMin α ω₂ = α := by
      funext e; simp only [cfgMin]; cases h1 : α e <;> cases h2 : ω₂ e <;> simp_all
    rw [hmax, hmin]; omega
  | @insert e T heT ih =>
    intro α hα
    by_cases hcond : α e = true ∧ ω₂ e = false
    · rcases hcond with ⟨h1e, h2e⟩
      set α' := flipTo α e false
      have hα' : ∀ e', α' e' = true ∧ ω₂ e' = false → e' ∈ T := fun e' ⟨he1, he2⟩ => by
        have hne : e' ≠ e := fun h => by subst h; simp [α', flipTo] at he1
        exact (Finset.mem_insert.mp (hα e' ⟨by simpa [α', flipTo, Function.update_of_ne hne] using he1, he2⟩)).resolve_left hne
      have hih := ih α' hα'
      have hmax_eq : cfgMax α ω₂ = flipTo (cfgMax α' ω₂) e true := by
        funext e'; by_cases hee : e' = e
        · subst hee; simp [cfgMax, α', flipTo, h1e, h2e]
        · simp [cfgMax, α', flipTo, Function.update_of_ne hee]
      have hmax_f : flipTo (cfgMax α' ω₂) e false = cfgMax α' ω₂ := by
        funext e'; by_cases hee : e' = e
        · subst hee; simp [cfgMax, α', flipTo, h2e]
        · simp [cfgMax, α', flipTo, Function.update_of_ne hee]
      have hmin_eq : cfgMin α ω₂ = cfgMin α' ω₂ := by
        funext e'; by_cases hee : e' = e
        · subst hee; simp [cfgMin, α', flipTo, h2e]
        · simp [cfgMin, α', flipTo, Function.update_of_ne hee]
      have hα_eq : α = flipTo α' e true := by
        funext e'; by_cases hee : e' = e
        · subst hee; simp [α', flipTo, h1e]
        · simp [α', flipTo, Function.update_of_ne hee]
      have hα_f : flipTo α' e false = α' := by
        funext e'; by_cases hee : e' = e
        · subst hee; simp [α', flipTo]
        · simp [α', flipTo, Function.update_of_ne hee]
      have hc1 := G.compCount_flip_true ξ α' e
      have hc2 := G.compCount_flip_true ξ (cfgMax α' ω₂) e
      rw [hα_f] at hc1; rw [hmax_f] at hc2; rw [hmax_eq, hmin_eq, hα_eq]
      by_cases hconn1 : G.connRel ξ α' (G.src e) (G.dst e)
      · have hconn2 : G.connRel ξ (cfgMax α' ω₂) (G.src e) (G.dst e) :=
          G.connRel_mono_of_le le_rfl (fun e' he' => by simp only [cfgMax, Bool.or_eq_true]; exact Or.inl he') hconn1
        simp only [if_pos hconn1] at hc1; simp only [if_pos hconn2] at hc2
        rw [hc1, hc2]; exact hih
      · simp only [if_neg hconn1] at hc1
        by_cases hconn2 : G.connRel ξ (cfgMax α' ω₂) (G.src e) (G.dst e)
        · simp only [if_pos hconn2] at hc2; rw [hc1, hc2]; omega
        · simp only [if_neg hconn2] at hc2; rw [hc1, hc2]
          have hpos1 : 1 ≤ G.compCount ξ α' := by
            unfold compCount; have : Nonempty (Quotient (G.connSetoid ξ α')) := ⟨Quotient.mk _ (G.src e)⟩; exact Fintype.card_pos
          have hpos2 : 1 ≤ G.compCount ξ (cfgMax α' ω₂) := by
            unfold compCount; have : Nonempty (Quotient (G.connSetoid ξ (cfgMax α' ω₂))) := ⟨Quotient.mk _ (G.src e)⟩; exact Fintype.card_pos
          omega
    · exact ih α (fun e' he' => (Finset.mem_insert.mp (hα e' he')).resolve_left (fun h => hcond (h ▸ he')))

lemma openCount_max_add_min (ω₁ ω₂ : Config E) :
    openCount (cfgMax ω₁ ω₂) + openCount (cfgMin ω₁ ω₂) = openCount ω₁ + openCount ω₂ := by
  classical
  unfold openCount cfgMax cfgMin
  have := Finset.card_union_add_card_inter
    (Finset.univ.filter (fun e => ω₁ e = true))
    (Finset.univ.filter (fun e => ω₂ e = true))
  have hu : Finset.univ.filter (fun e => (ω₁ e || ω₂ e) = true) =
      Finset.univ.filter (fun e => ω₁ e = true) ∪ Finset.univ.filter (fun e => ω₂ e = true) := by
    ext e; simp [Bool.or_eq_true]
  have hi : Finset.univ.filter (fun e => (ω₁ e && ω₂ e) = true) =
      Finset.univ.filter (fun e => ω₁ e = true) ∩ Finset.univ.filter (fun e => ω₂ e = true) := by
    ext e; simp [Bool.and_eq_true]
  rwa [hu, hi]

lemma closedCount_max_add_min (ω₁ ω₂ : Config E) :
    closedCount (cfgMax ω₁ ω₂) + closedCount (cfgMin ω₁ ω₂) = closedCount ω₁ + closedCount ω₂ := by
  have h1 := openCount_add_closedCount (cfgMax ω₁ ω₂)
  have h2 := openCount_add_closedCount (cfgMin ω₁ ω₂)
  have h3 := openCount_add_closedCount ω₁
  have h4 := openCount_add_closedCount ω₂
  have h5 := openCount_max_add_min ω₁ ω₂
  omega

/-- The FK lattice condition (Holley condition) for two measures `μ ≤ ν`:
here stated for any pair of FK measures with `ξ₁ ≤ ξ₂`, `p₁ ≤ p₂`, and `q ≥ 1`. -/
lemma fkWeight_holley (G : FinGraph V E) {ξ₁ ξ₂ : Setoid V} {p₁ p₂ q : ℝ}
    (hξ : ξ₁ ≤ ξ₂) (hp0 : 0 < p₁) (hp : p₁ ≤ p₂) (hp1 : p₂ < 1) (hq : 1 ≤ q)
    (ω₁ ω₂ : Config E) :
    G.fkWeight ξ₁ p₁ q ω₁ * G.fkWeight ξ₂ p₂ q ω₂ ≤
      G.fkWeight ξ₂ p₂ q (cfgMax ω₁ ω₂) * G.fkWeight ξ₁ p₁ q (cfgMin ω₁ ω₂) := by
  unfold fkWeight
  have hp2_0 : 0 < p₂ := lt_of_lt_of_le hp0 hp
  have h1p1 : 0 < 1 - p₁ := sub_pos.mpr (lt_of_le_of_lt hp hp1)
  have h1p2 : 0 < 1 - p₂ := sub_pos.mpr hp1
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- Edge factor: p₁^{o1} p₂^{o2} (1-p₁)^{c1} (1-p₂)^{c2} ≤ p₂^{o_max} p₁^{o_min} (1-p₂)^{c_max} (1-p₁)^{c_min}
  have ho_diff : openCount ω₁ ≤ openCount (cfgMax ω₁ ω₂) := by
    apply Finset.card_le_card; intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cfgMax, Bool.or_eq_true] at he ⊢
    exact Or.inl he
  have ho_sum := openCount_max_add_min ω₁ ω₂
  have hc_sum := closedCount_max_add_min ω₁ ω₂
  have ho_min : openCount (cfgMin ω₁ ω₂) ≤ openCount ω₁ := by
    apply Finset.card_le_card; intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cfgMin, Bool.and_eq_true] at he ⊢
    exact he.1
  set d := openCount ω₁ - openCount (cfgMin ω₁ ω₂)
  have h1 : openCount (cfgMax ω₁ ω₂) = openCount ω₂ + d := by omega
  have h2 : openCount ω₁ = openCount (cfgMin ω₁ ω₂) + d := by omega
  have h3 : closedCount (cfgMin ω₁ ω₂) = closedCount ω₁ + d := by
    have := openCount_add_closedCount ω₁
    have := openCount_add_closedCount (cfgMin ω₁ ω₂)
    omega
  have h4 : closedCount ω₂ = closedCount (cfgMax ω₁ ω₂) + d := by omega
  have hedge : p₁ ^ openCount ω₁ * (1 - p₁) ^ closedCount ω₁ *
      (p₂ ^ openCount ω₂ * (1 - p₂) ^ closedCount ω₂) ≤
      p₂ ^ openCount (cfgMax ω₁ ω₂) * (1 - p₂) ^ closedCount (cfgMax ω₁ ω₂) *
      (p₁ ^ openCount (cfgMin ω₁ ω₂) * (1 - p₁) ^ closedCount (cfgMin ω₁ ω₂)) := by
    rw [h1, h2, h3, h4, pow_add, pow_add, pow_add, pow_add]
    have hfactor : p₁ ^ d * (1 - p₂) ^ d ≤ p₂ ^ d * (1 - p₁) ^ d := by
      rw [← mul_pow, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith
    have hrest : 0 ≤ p₁ ^ openCount (cfgMin ω₁ ω₂) * (1 - p₁) ^ closedCount ω₁ *
        p₂ ^ openCount ω₂ * (1 - p₂) ^ closedCount (cfgMax ω₁ ω₂) := by positivity
    calc p₁ ^ openCount (cfgMin ω₁ ω₂) * p₁ ^ d * (1 - p₁) ^ closedCount ω₁ *
          (p₂ ^ openCount ω₂ * ((1 - p₂) ^ closedCount (cfgMax ω₁ ω₂) * (1 - p₂) ^ d))
        = (p₁ ^ openCount (cfgMin ω₁ ω₂) * (1 - p₁) ^ closedCount ω₁ *
          p₂ ^ openCount ω₂ * (1 - p₂) ^ closedCount (cfgMax ω₁ ω₂)) *
          (p₁ ^ d * (1 - p₂) ^ d) := by ring
      _ ≤ (p₁ ^ openCount (cfgMin ω₁ ω₂) * (1 - p₁) ^ closedCount ω₁ *
          p₂ ^ openCount ω₂ * (1 - p₂) ^ closedCount (cfgMax ω₁ ω₂)) *
          (p₂ ^ d * (1 - p₁) ^ d) := by exact mul_le_mul_of_nonneg_left hfactor hrest
      _ = p₂ ^ openCount ω₂ * p₂ ^ d * (1 - p₂) ^ closedCount (cfgMax ω₁ ω₂) *
          (p₁ ^ openCount (cfgMin ω₁ ω₂) * ((1 - p₁) ^ closedCount ω₁ * (1 - p₁) ^ d)) := by ring
  -- Component factor: q^{k₁(ω₁)} q^{k₂(ω₂)} ≤ q^{k₂(ω₁∨ω₂)} q^{k₁(ω₁∧ω₂)}.
  -- By induction on the edges where ω₁ is true and ω₂ is false.
  have hcomp_ineq : G.compCount ξ₁ ω₁ + G.compCount ξ₂ ω₂ ≤
      G.compCount ξ₂ (cfgMax ω₁ ω₂) + G.compCount ξ₁ (cfgMin ω₁ ω₂) := by
    classical
    set D : Finset E := Finset.univ.filter (fun e => ω₁ e = true ∧ ω₂ e = false)
    suffices hstep : ∀ (T : Finset E) (α : Config E),
        (∀ e, α e = true ∧ ω₂ e = false → e ∈ T) →
        G.compCount ξ₁ α + G.compCount ξ₂ ω₂ ≤
          G.compCount ξ₂ (cfgMax α ω₂) + G.compCount ξ₁ (cfgMin α ω₂) by
      exact hstep D ω₁ (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro α hα
      have hle : ∀ e, α e = true → ω₂ e = true := by
        intro e he
        cases h2 : ω₂ e
        · exact (Finset.notMem_empty e (hα e ⟨he, h2⟩)).elim
        · rfl
      have hmax : cfgMax α ω₂ = ω₂ := by
        ext e; simp only [cfgMax]
        cases h1 : α e <;> cases h2 : ω₂ e <;> simp_all
      have hmin : cfgMin α ω₂ = α := by
        ext e; simp only [cfgMin]
        cases h1 : α e <;> cases h2 : ω₂ e <;> simp_all
      rw [hmax, hmin]
      omega
    | @insert e T heT ih =>
      intro α hα
      by_cases hcond : α e = true ∧ ω₂ e = false
      · rcases hcond with ⟨h1e, h2e⟩
        set α' := flipTo α e false
        have hα' : ∀ e', α' e' = true ∧ ω₂ e' = false → e' ∈ T := by
          intro e' ⟨he1, he2⟩
          have hne : e' ≠ e := by intro h; subst h; simp [α', flipTo] at he1
          exact (Finset.mem_insert.mp (hα e' ⟨by simpa [α', flipTo, hne] using he1, he2⟩)).resolve_left hne
        have hih := ih α' hα'
        have hmax_eq : cfgMax α ω₂ = flipTo (cfgMax α' ω₂) e true := by
          funext e'
          by_cases hee : e' = e
          · subst hee; simp [cfgMax, α', flipTo, h1e, h2e]
          · simp [cfgMax, α', flipTo, Function.update_of_ne hee]
        have hmax_f : flipTo (cfgMax α' ω₂) e false = cfgMax α' ω₂ := by
          funext e'
          by_cases hee : e' = e
          · subst hee; simp [cfgMax, α', flipTo, h2e]
          · simp [cfgMax, α', flipTo, Function.update_of_ne hee]
        have hmin_eq : cfgMin α ω₂ = cfgMin α' ω₂ := by
          funext e'; simp only [cfgMin, α', flipTo]
          by_cases hee : e' = e
          · subst hee; simp [Function.update_self, h2e]
          · simp [Function.update_of_ne hee]
        have hα_eq : α = flipTo α' e true := by
          funext e'; simp only [α', flipTo]
          by_cases hee : e' = e
          · subst hee; simp [Function.update_self, h1e]
          · simp [Function.update_of_ne hee]
        have hα_f : flipTo α' e false = α' := by
          funext e'; simp only [α', flipTo]
          by_cases hee : e' = e
          · subst hee; simp [Function.update_self]
          · simp [Function.update_of_ne hee]
        have hc1 := G.compCount_flip_true ξ₁ α' e
        have hc2 := G.compCount_flip_true ξ₂ (cfgMax α' ω₂) e
        rw [hα_f] at hc1
        rw [hmax_f] at hc2
        rw [hmax_eq, hmin_eq, hα_eq]
        by_cases hconn1 : G.connRel ξ₁ α' (G.src e) (G.dst e)
        · have hconn2 : G.connRel ξ₂ (cfgMax α' ω₂) (G.src e) (G.dst e) :=
            G.connRel_mono_of_le hξ (fun e' he' => by
              simp only [cfgMax, Bool.or_eq_true]; exact Or.inl he') hconn1
          simp only [if_pos hconn1] at hc1
          simp only [if_pos hconn2] at hc2
          rw [hc1, hc2]
          exact hih
        · simp only [if_neg hconn1] at hc1
          by_cases hconn2 : G.connRel ξ₂ (cfgMax α' ω₂) (G.src e) (G.dst e)
          · simp only [if_pos hconn2] at hc2
            rw [hc1, hc2]
            omega
          · simp only [if_neg hconn2] at hc2
            rw [hc1, hc2]
            have hpos1 : 1 ≤ G.compCount ξ₁ α' := by
              unfold compCount
              have : Nonempty (Quotient (G.connSetoid ξ₁ α')) := ⟨Quotient.mk _ (G.src e)⟩
              exact Fintype.card_pos
            have hpos2 : 1 ≤ G.compCount ξ₂ (cfgMax α' ω₂) := by
              unfold compCount
              have : Nonempty (Quotient (G.connSetoid ξ₂ (cfgMax α' ω₂))) :=
                ⟨Quotient.mk _ (G.src e)⟩
              exact Fintype.card_pos
            omega
      · apply ih α
        intro e' he'
        have hne : e' ≠ e := by intro h; subst h; exact hcond he'
        exact (Finset.mem_insert.mp (hα e' he')).resolve_left hne
  have hcomp : q ^ G.compCount ξ₁ ω₁ * q ^ G.compCount ξ₂ ω₂ ≤
      q ^ G.compCount ξ₂ (cfgMax ω₁ ω₂) * q ^ G.compCount ξ₁ (cfgMin ω₁ ω₂) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hq hcomp_ineq
  have hedge_nn : 0 ≤ p₁ ^ openCount ω₁ * (1 - p₁) ^ closedCount ω₁ *
      (p₂ ^ openCount ω₂ * (1 - p₂) ^ closedCount ω₂) := by positivity
  have hcomp_nn : 0 ≤ q ^ G.compCount ξ₂ (cfgMax ω₁ ω₂) * q ^ G.compCount ξ₁ (cfgMin ω₁ ω₂) := by
    positivity
  calc p₁ ^ openCount ω₁ * (1 - p₁) ^ closedCount ω₁ * q ^ G.compCount ξ₁ ω₁ *
        (p₂ ^ openCount ω₂ * (1 - p₂) ^ closedCount ω₂ * q ^ G.compCount ξ₂ ω₂)
      = (p₁ ^ openCount ω₁ * (1 - p₁) ^ closedCount ω₁ *
        (p₂ ^ openCount ω₂ * (1 - p₂) ^ closedCount ω₂)) *
        (q ^ G.compCount ξ₁ ω₁ * q ^ G.compCount ξ₂ ω₂) := by ring
    _ ≤ (p₁ ^ openCount ω₁ * (1 - p₁) ^ closedCount ω₁ *
        (p₂ ^ openCount ω₂ * (1 - p₂) ^ closedCount ω₂)) *
        (q ^ G.compCount ξ₂ (cfgMax ω₁ ω₂) * q ^ G.compCount ξ₁ (cfgMin ω₁ ω₂)) :=
        mul_le_mul_of_nonneg_left hcomp hedge_nn
    _ ≤ (p₂ ^ openCount (cfgMax ω₁ ω₂) * (1 - p₂) ^ closedCount (cfgMax ω₁ ω₂) *
        (p₁ ^ openCount (cfgMin ω₁ ω₂) * (1 - p₁) ^ closedCount (cfgMin ω₁ ω₂))) *
        (q ^ G.compCount ξ₂ (cfgMax ω₁ ω₂) * q ^ G.compCount ξ₁ (cfgMin ω₁ ω₂)) :=
        mul_le_mul_of_nonneg_right hedge hcomp_nn
    _ = p₂ ^ openCount (cfgMax ω₁ ω₂) * (1 - p₂) ^ closedCount (cfgMax ω₁ ω₂) *
        q ^ G.compCount ξ₂ (cfgMax ω₁ ω₂) *
        (p₁ ^ openCount (cfgMin ω₁ ω₂) * (1 - p₁) ^ closedCount (cfgMin ω₁ ω₂) *
        q ^ G.compCount ξ₁ (cfgMin ω₁ ω₂)) := by ring

/-! ### Holley's inequality on a finite Boolean cube -/

/-- Two-function Holley inequality on `E → Bool`:
if `μ, ν` are probability mass functions satisfying
`μ(ω₁) * ν(ω₂) ≤ ν(ω₁ ∨ ω₂) * μ(ω₁ ∧ ω₂)` for all `ω₁, ω₂`,
and `f ω₁ ≤ g ω₂` whenever `ω₁ ≤ ω₂`, then `∑ ω, μ ω * f ω ≤ ∑ ω, ν ω * g ω`. -/
lemma holley_inequality_two {μ ν : Config E → ℝ}
    (hμ_nonneg : ∀ ω, 0 ≤ μ ω) (hν_nonneg : ∀ ω, 0 ≤ ν ω)
    (hμ_sum : ∑ ω, μ ω = 1) (hν_sum : ∑ ω, ν ω = 1)
    (hcond : ∀ ω₁ ω₂, μ ω₁ * ν ω₂ ≤ ν (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂))
    {f g : Config E → ℝ}
    (hfg : ∀ ω₁ ω₂ : Config E, (∀ e, ω₁ e = true → ω₂ e = true) → f ω₁ ≤ g ω₂) :
    ∑ ω, μ ω * f ω ≤ ∑ ω, ν ω * g ω := by
  classical
  generalize hn : Fintype.card E = n
  induction n generalizing E with
  | zero =>
    haveI : IsEmpty E := Fintype.card_eq_zero_iff.mp hn
    have hcard : Fintype.card (Config E) = 1 := by
      rw [Fintype.card_fun, hn]; simp
    haveI : Unique (Config E) := (Fintype.card_eq_one_iff_nonempty_unique.mp hcard).some
    simp only [Fintype.sum_unique] at hμ_sum hν_sum ⊢
    rw [hμ_sum, hν_sum, one_mul, one_mul]
    exact hfg _ _ (fun e => isEmptyElim e)
  | succ n ih =>
    have hne : Nonempty E := Fintype.card_pos_iff.mp (by rw [hn]; exact Nat.succ_pos n)
    obtain ⟨e₀⟩ := hne
    let E' := {e : E // e ≠ e₀}
    have hcard' : Fintype.card E' = n := by
      have := Fintype.card_subtype_compl (fun e : E => e = e₀)
      simp only [Fintype.card_unique] at this
      rw [hn] at this
      exact this
    let mkCfg (b : Bool) (η : Config E') : Config E :=
      fun e => if h : e = e₀ then b else η ⟨e, h⟩
    let splitEquiv : (Bool × Config E') ≃ Config E :=
      { toFun := fun ⟨b, η⟩ => mkCfg b η
        invFun := fun ω => (ω e₀, fun e' => ω e'.1)
        left_inv := fun ⟨b, η⟩ => by
          ext
          · simp [mkCfg]
          · rename_i e'; simp [mkCfg, e'.2]
        right_inv := fun ω => by
          ext e; by_cases h : e = e₀ <;> simp [mkCfg, h] }
    have hsum_split : ∀ h : Config E → ℝ,
        ∑ ω : Config E, h ω = (∑ η : Config E', h (mkCfg true η)) + (∑ η : Config E', h (mkCfg false η)) := by
      intro h
      rw [← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type, Fintype.sum_bool]
      simp [splitEquiv]
    let μ' : Config E' → ℝ := fun η => μ (mkCfg true η) + μ (mkCfg false η)
    let ν' : Config E' → ℝ := fun η => ν (mkCfg true η) + ν (mkCfg false η)
    have hμ'_nn : ∀ η, 0 ≤ μ' η := fun η => add_nonneg (hμ_nonneg _) (hμ_nonneg _)
    have hν'_nn : ∀ η, 0 ≤ ν' η := fun η => add_nonneg (hν_nonneg _) (hν_nonneg _)
    have hμ'_sum : ∑ η, μ' η = 1 := by
      rw [← hμ_sum, hsum_split μ, ← Finset.sum_add_distrib]
    have hν'_sum : ∑ η, ν' η = 1 := by
      rw [← hν_sum, hsum_split ν, ← Finset.sum_add_distrib]
    have hmax_mk : ∀ (η₁ η₂ : Config E') b₁ b₂,
        cfgMax (mkCfg b₁ η₁) (mkCfg b₂ η₂) = mkCfg (b₁ || b₂) (cfgMax η₁ η₂) := by
      intro η₁ η₂ b₁ b₂; ext e; by_cases h : e = e₀ <;> simp [mkCfg, cfgMax, h]
    have hmin_mk : ∀ (η₁ η₂ : Config E') b₁ b₂,
        cfgMin (mkCfg b₁ η₁) (mkCfg b₂ η₂) = mkCfg (b₁ && b₂) (cfgMin η₁ η₂) := by
      intro η₁ η₂ b₁ b₂; ext e; by_cases h : e = e₀ <;> simp [mkCfg, cfgMin, h]
    have hcond' : ∀ η₁ η₂ : Config E', μ' η₁ * ν' η₂ ≤ ν' (cfgMax η₁ η₂) * μ' (cfgMin η₁ η₂) := by
      intro η₁ η₂
      have hTT := hcond (mkCfg true η₁) (mkCfg true η₂)
      have hTF := hcond (mkCfg true η₁) (mkCfg false η₂)
      have hFT := hcond (mkCfg false η₁) (mkCfg true η₂)
      have hFF := hcond (mkCfg false η₁) (mkCfg false η₂)
      rw [hmax_mk, hmin_mk] at hTT hTF hFT hFF
      simp only [Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or,
                 Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and] at hTT hTF hFT hFF
      dsimp only [μ', ν']
      set a := μ (mkCfg true η₁)
      set b := μ (mkCfg false η₁)
      set c := ν (mkCfg true η₂)
      set d := ν (mkCfg false η₂)
      set x := ν (mkCfg true (cfgMax η₁ η₂))
      set y := ν (mkCfg false (cfgMax η₁ η₂))
      set z := μ (mkCfg true (cfgMin η₁ η₂))
      set w := μ (mkCfg false (cfgMin η₁ η₂))
      have ha : 0 ≤ a := hμ_nonneg _
      have hb : 0 ≤ b := hμ_nonneg _
      have hc : 0 ≤ c := hν_nonneg _
      have hd : 0 ≤ d := hν_nonneg _
      have hx : 0 ≤ x := hν_nonneg _
      have hy : 0 ≤ y := hν_nonneg _
      have hz : 0 ≤ z := hμ_nonneg _
      have hw : 0 ≤ w := hμ_nonneg _
      by_cases hx0 : x = 0
      · have hac : a * c = 0 := le_antisymm (by simpa [hx0] using hTT) (mul_nonneg ha hc)
        have had : a * d = 0 := le_antisymm (by simpa [hx0] using hTF) (mul_nonneg ha hd)
        have hbc : b * c = 0 := le_antisymm (by simpa [hx0] using hFT) (mul_nonneg hb hc)
        nlinarith
      · by_cases hw0 : w = 0
        · have had : a * d = 0 := le_antisymm (by simpa [hw0] using hTF) (mul_nonneg ha hd)
          have hbc : b * c = 0 := le_antisymm (by simpa [hw0] using hFT) (mul_nonneg hb hc)
          have hbd : b * d = 0 := le_antisymm (by simpa [hw0] using hFF) (mul_nonneg hb hd)
          nlinarith
        · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
          have hw_pos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
          have hprod : 0 ≤ (x * w - a * d) * (x * w - b * c) :=
            mul_nonneg (sub_nonneg.mpr hTF) (sub_nonneg.mpr hFT)
          have hmul : (a + b) * (c + d) * (x * w) ≤ (x + y) * (z + w) * (x * w) := by
            have h2 : (x * w + b * d) * (a * c + x * w) ≤ (x * w + y * w) * (x * z + x * w) := by
              apply mul_le_mul
              · linarith [hFF]
              · linarith [hTT]
              · positivity
              · positivity
            nlinarith
          exact le_of_mul_le_mul_right hmul (mul_pos hx_pos hw_pos)
    let qμ : Config E' → ℝ := fun η => if μ' η = 0 then 0 else μ (mkCfg true η) / μ' η
    let qν : Config E' → ℝ := fun η => if ν' η = 0 then 1 else ν (mkCfg true η) / ν' η
    let f' : Config E' → ℝ := fun η => (1 - qμ η) * f (mkCfg false η) + qμ η * f (mkCfg true η)
    let g' : Config E' → ℝ := fun η => (1 - qν η) * g (mkCfg false η) + qν η * g (mkCfg true η)
    have hqμ_nn : ∀ η, 0 ≤ qμ η := by
      intro η; dsimp only [qμ]; split_ifs
      · exact le_rfl
      · exact div_nonneg (hμ_nonneg _) (hμ'_nn η)
    have hqν_le : ∀ η, qν η ≤ 1 := by
      intro η; dsimp only [qν]; split_ifs with h0
      · exact le_rfl
      · have hp : 0 < ν' η := lt_of_le_of_ne (hν'_nn η) (Ne.symm h0)
        rw [div_le_one hp]; dsimp only [ν']; linarith [hν_nonneg (mkCfg false η)]
    have hfg' : ∀ η₁ η₂ : Config E', (∀ e, η₁ e = true → η₂ e = true) → f' η₁ ≤ g' η₂ := by
      intro η₁ η₂ hle
      have hqle : qμ η₁ ≤ qν η₂ := by
        dsimp only [qμ, qν]
        by_cases h1 : μ' η₁ = 0
        · simp only [if_pos h1]
          split_ifs
          · norm_num
          · exact div_nonneg (hν_nonneg _) (hν'_nn η₂)
        · by_cases h2 : ν' η₂ = 0
          · simp only [if_neg h1, if_pos h2]
            have hp : 0 < μ' η₁ := lt_of_le_of_ne (hμ'_nn η₁) (Ne.symm h1)
            rw [div_le_one hp]; dsimp only [μ']; linarith [hμ_nonneg (mkCfg false η₁)]
          · simp only [if_neg h1, if_neg h2]
            have hp1 : 0 < μ' η₁ := lt_of_le_of_ne (hμ'_nn η₁) (Ne.symm h1)
            have hp2 : 0 < ν' η₂ := lt_of_le_of_ne (hν'_nn η₂) (Ne.symm h2)
            have hTF := hcond (mkCfg true η₁) (mkCfg false η₂)
            rw [hmax_mk, hmin_mk] at hTF
            have hmax_eq : cfgMax η₁ η₂ = η₂ := by
              ext e; simp only [cfgMax]
              cases ha : η₁ e <;> cases hb : η₂ e
              · rfl
              · rfl
              · exact (Bool.false_ne_true (hb.symm.trans (hle e ha))).elim
              · rfl
            have hmin_eq : cfgMin η₁ η₂ = η₁ := by
              ext e; simp only [cfgMin]
              cases ha : η₁ e <;> cases hb : η₂ e
              · rfl
              · rfl
              · exact (Bool.false_ne_true (hb.symm.trans (hle e ha))).elim
              · rfl
            rw [hmax_eq, hmin_eq] at hTF
            simp only [Bool.or_false, Bool.and_false] at hTF
            rw [div_le_div_iff₀ hp1 hp2]
            dsimp only [μ', ν']
            linarith
      have h00 : f (mkCfg false η₁) ≤ g (mkCfg false η₂) := by
        apply hfg; intro e he; by_cases h : e = e₀
        · subst h; simp [mkCfg] at he
        · simpa [mkCfg, h] using hle ⟨e, h⟩ (by simpa [mkCfg, h] using he)
      have h11 : f (mkCfg true η₁) ≤ g (mkCfg true η₂) := by
        apply hfg; intro e he; by_cases h : e = e₀
        · subst h; simp [mkCfg]
        · simpa [mkCfg, h] using hle ⟨e, h⟩ (by simpa [mkCfg, h] using he)
      have h01 : f (mkCfg false η₁) ≤ g (mkCfg true η₂) := by
        apply hfg; intro e he; by_cases h : e = e₀
        · subst h; simp [mkCfg]
        · simpa [mkCfg, h] using hle ⟨e, h⟩ (by simpa [mkCfg, h] using he)
      dsimp only [f', g']
      have h1 : 0 ≤ (1 - qν η₂) * (g (mkCfg false η₂) - f (mkCfg false η₁)) :=
        mul_nonneg (sub_nonneg.mpr (hqν_le η₂)) (sub_nonneg.mpr h00)
      have h2 : 0 ≤ qμ η₁ * (g (mkCfg true η₂) - f (mkCfg true η₁)) :=
        mul_nonneg (hqμ_nn η₁) (sub_nonneg.mpr h11)
      have h3 : 0 ≤ (qν η₂ - qμ η₁) * (g (mkCfg true η₂) - f (mkCfg false η₁)) :=
        mul_nonneg (sub_nonneg.mpr hqle) (sub_nonneg.mpr h01)
      linarith
    have hstep := ih hμ'_nn hν'_nn hμ'_sum hν'_sum hcond' hfg' hcard'
    have hLHS : ∑ ω, μ ω * f ω = ∑ η, μ' η * f' η := by
      rw [hsum_split, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun η _ => ?_)
      dsimp only [f', qμ]
      by_cases h0 : μ' η = 0
      · have h1 : μ (mkCfg true η) = 0 :=
          le_antisymm (by dsimp only [μ'] at h0; linarith [hμ_nonneg (mkCfg false η)]) (hμ_nonneg _)
        have h2 : μ (mkCfg false η) = 0 :=
          le_antisymm (by dsimp only [μ'] at h0; linarith [hμ_nonneg (mkCfg true η)]) (hμ_nonneg _)
        simp [h0, h1, h2]
      · simp only [if_neg h0]
        field_simp
        dsimp only [μ']
        ring
    have hRHS : ∑ ω, ν ω * g ω = ∑ η, ν' η * g' η := by
      rw [hsum_split, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun η _ => ?_)
      dsimp only [g', qν]
      by_cases h0 : ν' η = 0
      · have h1 : ν (mkCfg true η) = 0 :=
          le_antisymm (by dsimp only [ν'] at h0; linarith [hν_nonneg (mkCfg false η)]) (hν_nonneg _)
        have h2 : ν (mkCfg false η) = 0 :=
          le_antisymm (by dsimp only [ν'] at h0; linarith [hν_nonneg (mkCfg true η)]) (hν_nonneg _)
        simp [h0, h1, h2]
      · simp only [if_neg h0]
        field_simp
        dsimp only [ν']
        ring
    rw [hLHS, hRHS]
    exact hstep

/-- Holley's inequality (single-function form). -/
lemma holley_inequality {μ ν : Config E → ℝ}
    (hμ_nonneg : ∀ ω, 0 ≤ μ ω) (hν_nonneg : ∀ ω, 0 ≤ ν ω)
    (hμ_sum : ∑ ω, μ ω = 1) (hν_sum : ∑ ω, ν ω = 1)
    (hcond : ∀ ω₁ ω₂, μ ω₁ * ν ω₂ ≤ ν (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂))
    {f : Config E → ℝ} (hf : IsIncreasing f) :
    ∑ ω, μ ω * f ω ≤ ∑ ω, ν ω * f ω :=
  holley_inequality_two hμ_nonneg hν_nonneg hμ_sum hν_sum hcond hf

/-- Stochastic monotonicity of finite FK laws in wiring `ξ` and parameter `p` (for `q ≥ 1`). -/
theorem fk_mono (G : FinGraph V E) {ξ₁ ξ₂ : Setoid V} {p₁ p₂ q : ℝ}
    (hξ : ξ₁ ≤ ξ₂) (hp0 : 0 ≤ p₁) (hp : p₁ ≤ p₂) (hp1 : p₂ ≤ 1) (hq : 1 ≤ q)
    {f : Config E → ℝ} (hf : IsIncreasing f) :
    G.fkExpect ξ₁ p₁ q f ≤ G.fkExpect ξ₂ p₂ q f := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  by_cases h0 : p₁ = 0
  · subst h0
    -- At p₁ = 0, fkProb concentrates on the all-false configuration, which is the minimum.
    let ω₀ : Config E := fun _ => false
    have hLHS : G.fkExpect ξ₁ 0 q f = f ω₀ := by
      unfold fkExpect fkProb fkZ
      have hw : ∀ ω : Config E, G.fkWeight ξ₁ 0 q ω = if ω = ω₀ then q ^ G.compCount ξ₁ ω₀ else 0 := by
        intro ω; unfold fkWeight
        by_cases h : ω = ω₀
        · subst h; simp [openCount, ω₀]
        · have hex : ∃ e, ω e = true := by
            by_contra hall; push_neg at hall
            apply h; ext e; cases hω : ω e <;> simp_all [ω₀]
          obtain ⟨e, he⟩ := hex
          have hpos : 0 < openCount ω := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
          simp [h, zero_pow hpos.ne']
      simp only [hw, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hqne : q ^ G.compCount ξ₁ ω₀ ≠ 0 := by positivity
      calc ∑ ω : Config E, (if ω = ω₀ then q ^ G.compCount ξ₁ ω₀ else 0) / q ^ G.compCount ξ₁ ω₀ * f ω
          = ∑ ω : Config E, if ω = ω₀ then f ω else 0 := by
            refine Finset.sum_congr rfl (fun ω _ => ?_); split_ifs <;> simp [hqne]
        _ = f ω₀ := by simp
    rw [hLHS]
    unfold fkExpect
    have hsum := G.sum_fkProb_eq_one ξ₂ hp hp1 hq0
    calc f ω₀ = ∑ ω, G.fkProb ξ₂ p₂ q ω * f ω₀ := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ ω, G.fkProb ξ₂ p₂ q ω * f ω :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
            (hf ω₀ ω (fun e he => by simp [ω₀] at he))
            (G.fkProb_nonneg ξ₂ hp hp1 hq0 ω))
  · by_cases h1 : p₂ = 1
    · subst h1
      let ω₁ : Config E := fun _ => true
      have hRHS : G.fkExpect ξ₂ 1 q f = f ω₁ := by
        unfold fkExpect fkProb fkZ
        have hw : ∀ ω : Config E, G.fkWeight ξ₂ 1 q ω = if ω = ω₁ then q ^ G.compCount ξ₂ ω₁ else 0 := by
          intro ω; unfold fkWeight
          by_cases h : ω = ω₁
          · subst h; simp [closedCount, ω₁]
          · have hex : ∃ e, ω e = false := by
              by_contra hall; push_neg at hall
              apply h; ext e; cases hω : ω e <;> simp_all [ω₁]
            obtain ⟨e, he⟩ := hex
            have hpos : 0 < closedCount ω := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
            simp [h, zero_pow hpos.ne']
        simp only [hw, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hqne : q ^ G.compCount ξ₂ ω₁ ≠ 0 := by positivity
        calc ∑ ω : Config E, (if ω = ω₁ then q ^ G.compCount ξ₂ ω₁ else 0) / q ^ G.compCount ξ₂ ω₁ * f ω
            = ∑ ω : Config E, if ω = ω₁ then f ω else 0 := by
              refine Finset.sum_congr rfl (fun ω _ => ?_); split_ifs <;> simp [hqne]
          _ = f ω₁ := by simp
      rw [hRHS]
      unfold fkExpect
      have hsum := G.sum_fkProb_eq_one ξ₁ hp0 (hp.trans le_rfl) hq0
      calc ∑ ω, G.fkProb ξ₁ p₁ q ω * f ω
          ≤ ∑ ω, G.fkProb ξ₁ p₁ q ω * f ω₁ :=
            Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
              (hf ω ω₁ (fun _ _ => rfl))
              (G.fkProb_nonneg ξ₁ hp0 (hp.trans le_rfl) hq0 ω))
        _ = f ω₁ := by rw [← Finset.sum_mul, hsum, one_mul]
    · have hp1_pos : 0 < p₁ := lt_of_le_of_ne hp0 (Ne.symm h0)
      have hp2_lt : p₂ < 1 := lt_of_le_of_ne hp1 h1
      have hZ1 : 0 < G.fkZ ξ₁ p₁ q := G.fkZ_pos ξ₁ hp1_pos (lt_of_le_of_lt hp hp2_lt) hq0
      have hZ2 : 0 < G.fkZ ξ₂ p₂ q := G.fkZ_pos ξ₂ (lt_of_lt_of_le hp1_pos hp) hp2_lt hq0
      apply holley_inequality
        (G.fkProb_nonneg ξ₁ hp0 (hp.trans hp1) hq0)
        (G.fkProb_nonneg ξ₂ (hp0.trans hp) hp1 hq0)
        (G.sum_fkProb_eq_one ξ₁ hp0 (hp.trans hp1) hq0)
        (G.sum_fkProb_eq_one ξ₂ (hp0.trans hp) hp1 hq0)
        _ hf
      intro ω₁ ω₂
      unfold fkProb
      rw [div_mul_div_comm, div_mul_div_comm, mul_comm (G.fkZ ξ₂ p₂ q)]
      exact div_le_div_of_nonneg_right (G.fkWeight_holley hξ hp1_pos hp hp2_lt hq ω₁ ω₂)
        (mul_pos hZ1 hZ2).le

/-- FKG positive association for finite FK measures with `q ≥ 1` and `p ∈ [0, 1]`. -/
theorem fk_fkg (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q)
    {f g : Config E → ℝ} (hf : IsIncreasing f) (hg : IsIncreasing g) :
    0 ≤ G.fkCov ξ p q f g := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- Shift g by a constant so that g' ω > 0 everywhere.
  set m := Finset.univ.inf' ⟨fun _ => false, Finset.mem_univ _⟩ g
  set c := 1 - m
  let g' : Config E → ℝ := fun ω => g ω + c
  have hg'_pos : ∀ ω, 0 < g' ω := fun ω => by
    have : m ≤ g ω := Finset.inf'_le g (Finset.mem_univ ω)
    dsimp [g', c]; linarith
  have hg'_inc : IsIncreasing g' := fun ω₁ ω₂ hle => by
    dsimp [g']; linarith [hg ω₁ ω₂ hle]
  have hEg'_pos : 0 < G.fkExpect ξ p q g' := by
    unfold fkExpect
    have hsum := G.sum_fkProb_eq_one ξ hp0 hp1 hq0
    have hge : ∀ ω, G.fkProb ξ p q ω * 1 ≤ G.fkProb ξ p q ω * g' ω := by
      intro ω
      have hm : m ≤ g ω := Finset.inf'_le g (Finset.mem_univ ω)
      exact mul_le_mul_of_nonneg_left (by dsimp [g', c]; linarith) (G.fkProb_nonneg ξ hp0 hp1 hq0 ω)
    have : (1 : ℝ) ≤ ∑ ω, G.fkProb ξ p q ω * g' ω := by
      calc (1 : ℝ) = ∑ ω, G.fkProb ξ p q ω * 1 := by simp [hsum]
        _ ≤ ∑ ω, G.fkProb ξ p q ω * g' ω := Finset.sum_le_sum (fun ω _ => hge ω)
    linarith
  -- Apply Holley to μ = fkProb and ν ω = fkProb ω * g' ω / E[g'].
  let μ := G.fkProb ξ p q
  let ν : Config E → ℝ := fun ω => μ ω * g' ω / G.fkExpect ξ p q g'
  have hμ_nn : ∀ ω, 0 ≤ μ ω := G.fkProb_nonneg ξ hp0 hp1 hq0
  have hν_nn : ∀ ω, 0 ≤ ν ω := fun ω => div_nonneg (mul_nonneg (hμ_nn ω) (hg'_pos ω).le) hEg'_pos.le
  have hμ_sum : ∑ ω, μ ω = 1 := G.sum_fkProb_eq_one ξ hp0 hp1 hq0
  have hν_sum : ∑ ω, ν ω = 1 := by
    dsimp [ν]; rw [← Finset.sum_div]; exact div_self hEg'_pos.ne'
  have hholley_μ : ∀ ω₁ ω₂, μ ω₁ * μ ω₂ ≤ μ (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂) := by
    intro ω₁ ω₂
    by_cases h0 : p = 0
    · subst h0
      have hw : ∀ ω, G.fkWeight ξ 0 q ω = if ω = (fun _ => false) then q ^ G.compCount ξ (fun _ => false) else 0 := by
        intro ω; unfold fkWeight
        by_cases h : ω = (fun _ => false)
        · subst h; simp [openCount]
        · have hex : ∃ e, ω e = true := by
            by_contra hall; push_neg at hall; apply h; ext e; cases hω : ω e <;> simp_all
          obtain ⟨e, he⟩ := hex
          have hpos : 0 < openCount ω := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
          simp [h, zero_pow hpos.ne']
      dsimp [μ, fkProb]
      by_cases h1 : ω₁ = (fun _ => false) <;> by_cases h2 : ω₂ = (fun _ => false)
      · subst h1; subst h2
        have hm1 : cfgMax (fun _ : E => false) (fun _ : E => false) = (fun _ => false) := by
          funext; simp [cfgMax]
        have hm2 : cfgMin (fun _ : E => false) (fun _ : E => false) = (fun _ => false) := by
          funext; simp [cfgMin]
        rw [hm1, hm2]
      · simp only [hw, if_pos h1, if_neg h2, zero_div, mul_zero]
        exact mul_nonneg (div_nonneg (by split_ifs <;> positivity) (G.fkZ_pos_of_Icc ξ hp0 hp1 hq0).le)
          (div_nonneg (by split_ifs <;> positivity) (G.fkZ_pos_of_Icc ξ hp0 hp1 hq0).le)
      · simp only [hw, if_neg h1, if_pos h2, zero_div, zero_mul]
        exact mul_nonneg (div_nonneg (by split_ifs <;> positivity) (G.fkZ_pos_of_Icc ξ hp0 hp1 hq0).le)
          (div_nonneg (by split_ifs <;> positivity) (G.fkZ_pos_of_Icc ξ hp0 hp1 hq0).le)
      · simp only [hw, if_neg h1, if_neg h2, zero_div, zero_mul]
        exact mul_nonneg (div_nonneg (by split_ifs <;> positivity) (G.fkZ_pos_of_Icc ξ hp0 hp1 hq0).le)
          (div_nonneg (by split_ifs <;> positivity) (G.fkZ_pos_of_Icc ξ hp0 hp1 hq0).le)
    · by_cases h1 : p = 1
      · subst h1
        have hw : ∀ ω, G.fkWeight ξ 1 q ω = if ω = (fun _ => true) then q ^ G.compCount ξ (fun _ => true) else 0 := by
          intro ω; unfold fkWeight
          by_cases h : ω = (fun _ => true)
          · subst h; simp [closedCount]
          · have hex : ∃ e, ω e = false := by
              by_contra hall; push_neg at hall; apply h; ext e; cases hω : ω e <;> simp_all
            obtain ⟨e, he⟩ := hex
            have hpos : 0 < closedCount ω := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
            simp [h, zero_pow hpos.ne']
        dsimp [μ, fkProb]
        by_cases ha : ω₁ = (fun _ => true) <;> by_cases hb : ω₂ = (fun _ => true)
        · subst ha; subst hb
          have hm1 : cfgMax (fun _ : E => true) (fun _ : E => true) = (fun _ => true) := by
            funext; simp [cfgMax]
          have hm2 : cfgMin (fun _ : E => true) (fun _ : E => true) = (fun _ => true) := by
            funext; simp [cfgMin]
          rw [hm1, hm2]
        · simp only [hw, if_pos ha, if_neg hb, zero_div, mul_zero]
          exact mul_nonneg (div_nonneg (by split_ifs <;> positivity) (G.fkZ_pos_of_Icc ξ hp0 hp1 hq0).le)
            (div_nonneg (by split_ifs <;> positivity) (G.fkZ_pos_of_Icc ξ hp0 hp1 hq0).le)
        · simp only [hw, if_neg ha, if_pos hb, zero_div, zero_mul]
          exact mul_nonneg (div_nonneg (by split_ifs <;> positivity) (G.fkZ_pos_of_Icc ξ hp0 hp1 hq0).le)
            (div_nonneg (by split_ifs <;> positivity) (G.fkZ_pos_of_Icc ξ hp0 hp1 hq0).le)
        · simp only [hw, if_neg ha, if_neg hb, zero_div, zero_mul]
          exact mul_nonneg (div_nonneg (by split_ifs <;> positivity) (G.fkZ_pos_of_Icc ξ hp0 hp1 hq0).le)
            (div_nonneg (by split_ifs <;> positivity) (G.fkZ_pos_of_Icc ξ hp0 hp1 hq0).le)
      · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
        have hp_lt : p < 1 := lt_of_le_of_ne hp1 h1
        have hZ := G.fkZ_pos ξ hp_pos hp_lt hq0
        dsimp [μ, fkProb]
        rw [div_mul_div_comm, div_mul_div_comm]
        exact div_le_div_of_nonneg_right (G.fkWeight_holley le_rfl hp_pos le_rfl hp_lt hq ω₁ ω₂)
          (mul_pos hZ hZ).le
  have hcond : ∀ ω₁ ω₂, μ ω₁ * ν ω₂ ≤ ν (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂) := by
    intro ω₁ ω₂
    dsimp [ν]
    rw [mul_div_assoc', div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hEg'_pos.le
    calc μ ω₁ * (μ ω₂ * g' ω₂)
        = (μ ω₁ * μ ω₂) * g' ω₂ := by ring
      _ ≤ (μ (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂)) * g' ω₂ :=
          mul_le_mul_of_nonneg_right (hholley_μ ω₁ ω₂) (hg'_pos ω₂).le
      _ ≤ (μ (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂)) * g' (cfgMax ω₁ ω₂) :=
          mul_le_mul_of_nonneg_left (hg'_inc ω₂ (cfgMax ω₁ ω₂) (fun e he => by
            simp only [cfgMax, Bool.or_eq_true]; exact Or.inr he))
            (mul_nonneg (hμ_nn _) (hμ_nn _))
      _ = μ (cfgMax ω₁ ω₂) * g' (cfgMax ω₁ ω₂) * μ (cfgMin ω₁ ω₂) := by ring
  have hineq := holley_inequality hμ_nn hν_nn hμ_sum hν_sum hcond hf
  -- Rearrange ∑ μ f ≤ (∑ μ f g') / E[g'] into Cov(f, g) ≥ 0.
  have hcov_eq : G.fkCov ξ p q f g = G.fkCov ξ p q f g' := by
    unfold fkCov fkExpect
    have : ∑ ω, G.fkProb ξ p q ω * (f ω * (g ω + c)) =
        ∑ ω, G.fkProb ξ p q ω * (f ω * g ω) + c * ∑ ω, G.fkProb ξ p q ω * f ω := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ω _ => by ring)
    have h2 : ∑ ω, G.fkProb ξ p q ω * (g ω + c) = ∑ ω, G.fkProb ξ p q ω * g ω + c := by
      have hsub : ∑ ω, G.fkProb ξ p q ω * (g ω + c) =
          ∑ ω, G.fkProb ξ p q ω * g ω + c * ∑ ω, G.fkProb ξ p q ω := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun ω _ => by ring)
      rw [hsub, hμ_sum, mul_one]
    dsimp [g']; rw [this, h2]; ring
  rw [hcov_eq]
  unfold fkCov
  have hmul : G.fkExpect ξ p q f * G.fkExpect ξ p q g' ≤ G.fkExpect ξ p q (fun ω => f ω * g' ω) := by
    have hrhs : ∑ ω, ν ω * f ω = G.fkExpect ξ p q (fun ω => f ω * g' ω) / G.fkExpect ξ p q g' := by
      unfold fkExpect; rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      dsimp [ν, μ]
      rw [div_mul_eq_mul_div, show G.fkExpect ξ p q g' = ∑ ω', G.fkProb ξ p q ω' * g' ω' from rfl]; ring
    rw [hrhs] at hineq
    exact (le_div_iff₀ hEg'_pos).mp hineq
  linarith

/-- FKG inequality for two increasing events. -/
theorem fk_fkg_events (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q)
    {A B : Config E → Prop} (hA : IsIncEvent A) (hB : IsIncEvent B) :
    G.fkEventProb ξ p q A * G.fkEventProb ξ p q B ≤
      G.fkEventProb ξ p q (fun ω => A ω ∧ B ω) := by
  classical
  let f : Config E → ℝ := fun ω => if A ω then 1 else 0
  let g : Config E → ℝ := fun ω => if B ω then 1 else 0
  have hf : IsIncreasing f := by
    intro ω₁ ω₂ hle; dsimp [f]; split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (hA ω₁ ω₂ hle h1)).elim
    · norm_num
    · exact le_rfl
  have hg : IsIncreasing g := by
    intro ω₁ ω₂ hle; dsimp [g]; split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (hB ω₁ ω₂ hle h1)).elim
    · norm_num
    · exact le_rfl
  have hcov := G.fk_fkg ξ hp0 hp1 hq hf hg
  unfold fkCov fkExpect at hcov
  have hEf : ∑ ω, G.fkProb ξ p q ω * f ω = G.fkEventProb ξ p q A := by
    unfold fkEventProb; refine Finset.sum_congr rfl (fun ω _ => by dsimp [f]; split_ifs <;> ring)
  have hEg : ∑ ω, G.fkProb ξ p q ω * g ω = G.fkEventProb ξ p q B := by
    unfold fkEventProb; refine Finset.sum_congr rfl (fun ω _ => by dsimp [g]; split_ifs <;> ring)
  have hEfg : ∑ ω, G.fkProb ξ p q ω * (f ω * g ω) = G.fkEventProb ξ p q (fun ω => A ω ∧ B ω) := by
    unfold fkEventProb
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    dsimp [f, g]
    by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha, hb]
  rw [hEf, hEg, hEfg] at hcov
  linarith

/-- Event monotonicity in wiring `ξ` and parameter `p`. -/
theorem fkEventProb_mono_param (G : FinGraph V E) {ξ₁ ξ₂ : Setoid V} {p₁ p₂ q : ℝ}
    (hξ : ξ₁ ≤ ξ₂) (hp0 : 0 ≤ p₁) (hp : p₁ ≤ p₂) (hp1 : p₂ ≤ 1) (hq : 1 ≤ q)
    {A : Config E → Prop} (hA : IsIncEvent A) :
    G.fkEventProb ξ₁ p₁ q A ≤ G.fkEventProb ξ₂ p₂ q A := by
  classical
  let f : Config E → ℝ := fun ω => if A ω then 1 else 0
  have hf : IsIncreasing f := by
    intro ω₁ ω₂ hle; dsimp [f]; split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (hA ω₁ ω₂ hle h1)).elim
    · norm_num
    · exact le_rfl
  have hm := G.fk_mono hξ hp0 hp hp1 hq hf
  unfold fkExpect at hm
  have h1 : ∑ ω, G.fkProb ξ₁ p₁ q ω * f ω = G.fkEventProb ξ₁ p₁ q A := by
    unfold fkEventProb; refine Finset.sum_congr rfl (fun ω _ => by dsimp [f]; split_ifs <;> ring)
  have h2 : ∑ ω, G.fkProb ξ₂ p₂ q ω * f ω = G.fkEventProb ξ₂ p₂ q A := by
    unfold fkEventProb; refine Finset.sum_congr rfl (fun ω _ => by dsimp [f]; split_ifs <;> ring)
  rwa [h1, h2] at hm

/-! ### Derivative formulas (`\eqref{der}`) and partition function bounds -/

/-- Derivative of unnormalized FK weight with respect to `p`. -/
lemma hasDerivAt_fkWeight (G : FinGraph V E) (ξ : Setoid V) (q : ℝ) (ω : Config E)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun t => G.fkWeight ξ t q ω)
      (G.fkWeight ξ p q ω * (((openCount ω : ℝ) - p * (Fintype.card E : ℝ)) / (p * (1 - p)))) p := by
  unfold fkWeight
  have h1 : HasDerivAt (fun t : ℝ => t ^ openCount ω) ((openCount ω : ℝ) * p ^ (openCount ω - 1)) p :=
    hasDerivAt_pow (openCount ω) p
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ closedCount ω)
      (-((closedCount ω : ℝ) * (1 - p) ^ (closedCount ω - 1))) p := by
    have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) p := by
      have hsub := (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
      rwa [zero_sub] at hsub
    have hc := (hasDerivAt_pow (closedCount ω) (1 - p)).comp p hs
    rw [show (fun x : ℝ => x ^ closedCount ω) ∘ (fun t : ℝ => 1 - t) = (fun t : ℝ => (1 - t) ^ closedCount ω) from rfl] at hc
    convert hc using 1
    ring
  have hprod := (h1.mul h2).mul_const (q ^ G.compCount ξ ω)
  convert hprod using 1
  have htot : (openCount ω : ℝ) + (closedCount ω : ℝ) = (Fintype.card E : ℝ) := by
    exact_mod_cast openCount_add_closedCount ω
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hp0' : p ≠ 0 := hp0.ne'
  have h1 := openCount ω
  revert htot
  generalize openCount ω = o
  generalize closedCount ω = c
  intro htot
  cases o with
  | zero =>
    cases c with
    | zero =>
      simp only [Nat.cast_zero, zero_add] at htot
      simp [← htot]
    | succ c =>
      simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, zero_mul,
                 zero_sub, zero_add, pow_zero, one_mul] at htot ⊢
      rw [pow_succ (a := 1 - p), ← htot]
      field_simp
  | succ o =>
    cases c with
    | zero =>
      simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, zero_mul,
                 add_zero, pow_zero, mul_one] at htot ⊢
      rw [pow_succ (a := p), ← htot]
      field_simp; ring
    | succ c =>
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at htot ⊢
      rw [pow_succ (a := p), pow_succ (a := 1 - p), ← htot]
      field_simp; ring

/-- Derivative of the FK partition function `Z^ξ_{G,p,q}`. -/
lemma hasDerivAt_fkZ (G : FinGraph V E) (ξ : Setoid V) {q : ℝ} (hq : 0 < q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun t => G.fkZ ξ t q)
      (G.fkZ ξ p q * (G.fkExpect ξ p q (fun ω => (openCount ω : ℝ)) - p * (Fintype.card E : ℝ)) /
        (p * (1 - p))) p := by
  unfold fkZ
  have hd : HasDerivAt (fun t => ∑ ω : Config E, G.fkWeight ξ t q ω)
      (∑ ω : Config E, G.fkWeight ξ p q ω *
        (((openCount ω : ℝ) - p * (Fintype.card E : ℝ)) / (p * (1 - p)))) p :=
    HasDerivAt.fun_sum (fun ω _ => G.hasDerivAt_fkWeight ξ q ω hp0 hp1)
  convert hd using 1
  have hZ : G.fkZ ξ p q ≠ 0 := (G.fkZ_pos ξ hp0 hp1 hq).ne'
  unfold fkExpect fkProb fkZ
  have hsum_w : ∑ ω : Config E, G.fkWeight ξ p q ω * (p * (Fintype.card E : ℝ)) =
      (∑ ω : Config E, G.fkWeight ξ p q ω) * (p * (Fintype.card E : ℝ)) := by
    rw [← Finset.sum_mul]
  have hsum_div : ∑ ω : Config E, G.fkWeight ξ p q ω *
      (((openCount ω : ℝ) - p * (Fintype.card E : ℝ)) / (p * (1 - p))) =
      ((∑ ω : Config E, G.fkWeight ξ p q ω * (openCount ω : ℝ)) -
       (∑ ω : Config E, G.fkWeight ξ p q ω) * (p * (Fintype.card E : ℝ))) / (p * (1 - p)) := by
    rw [← hsum_w, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun ω _ => by ring)
  rw [hsum_div]
  have hZ_ne : ∑ ω : Config E, G.fkWeight ξ p q ω ≠ 0 := hZ
  have hE : ∑ ω : Config E, G.fkWeight ξ p q ω / (∑ ω', G.fkWeight ξ p q ω') * (openCount ω : ℝ) =
      (∑ ω : Config E, G.fkWeight ξ p q ω * (openCount ω : ℝ)) / (∑ ω', G.fkWeight ξ p q ω') := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun ω _ => by ring)
  rw [hE]
  field_simp

/-- Russo-type derivative formula for expectations under a finite FK measure:
`d/dp E_p[f] = ∑_e Cov_p(f, ω_e) / (p * (1 - p))`. -/
theorem hasDerivAt_fkExpect (G : FinGraph V E) (ξ : Setoid V) {q : ℝ} (hq : 0 < q)
    (f : Config E → ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun t => G.fkExpect ξ t q f)
      ((∑ e : E, G.fkCov ξ p q f (fun ω => if ω e then 1 else 0)) / (p * (1 - p))) p := by
  have hZ_pos : 0 < G.fkZ ξ p q := G.fkZ_pos ξ hp0 hp1 hq
  have hZ_ne : G.fkZ ξ p q ≠ 0 := hZ_pos.ne'
  have hnum : HasDerivAt (fun t => ∑ ω : Config E, G.fkWeight ξ t q ω * f ω)
      (∑ ω : Config E, G.fkWeight ξ p q ω *
        (((openCount ω : ℝ) - p * (Fintype.card E : ℝ)) / (p * (1 - p))) * f ω) p :=
    HasDerivAt.fun_sum (fun ω _ => (G.hasDerivAt_fkWeight ξ q ω hp0 hp1).mul_const (f ω))
  have hden := G.hasDerivAt_fkZ ξ hq hp0 hp1
  have hquot := hnum.div hden hZ_ne
  have heq_fn : (fun t => G.fkExpect ξ t q f) =
      (fun t => (∑ ω : Config E, G.fkWeight ξ t q ω * f ω) / G.fkZ ξ t q) := by
    ext t; unfold fkExpect fkProb; rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun ω _ => by ring)
  rw [heq_fn]
  convert hquot using 1
  -- Show ∑_e Cov(f, ω_e) = Cov(f, openCount).
  have hopen_eq : ∀ ω : Config E,
      (openCount ω : ℝ) = ∑ e : E, (if ω e = true then (1 : ℝ) else 0) := by
    intro ω; unfold openCount
    simp [Finset.sum_boole]
  have hcov_sum : ∑ e : E, G.fkCov ξ p q f (fun ω => if ω e then 1 else 0) =
      G.fkCov ξ p q f (fun ω => (openCount ω : ℝ)) := by
    unfold fkCov fkExpect
    have h1 : ∑ e : E, ∑ ω : Config E, G.fkProb ξ p q ω * (f ω * if ω e then 1 else 0) =
        ∑ ω : Config E, G.fkProb ξ p q ω * (f ω * (openCount ω : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← hopen_eq ω]
    have h2 : ∑ e : E, ∑ ω : Config E, G.fkProb ξ p q ω * (if ω e then 1 else 0) =
        ∑ ω : Config E, G.fkProb ξ p q ω * (openCount ω : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      rw [← Finset.mul_sum, ← hopen_eq ω]
    rw [Finset.sum_sub_distrib, h1, ← Finset.mul_sum, h2]
  rw [hcov_sum]
  unfold fkCov fkExpect fkProb
  have hsum_num : ∑ ω : Config E, G.fkWeight ξ p q ω *
      (((openCount ω : ℝ) - p * (Fintype.card E : ℝ)) / (p * (1 - p))) * f ω =
      ((∑ ω : Config E, G.fkWeight ξ p q ω * (f ω * (openCount ω : ℝ))) -
       p * (Fintype.card E : ℝ) * (∑ ω : Config E, G.fkWeight ξ p q ω * f ω)) / (p * (1 - p)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun ω _ => by ring)
  rw [hsum_num]
  have hE1 : ∑ ω : Config E, G.fkWeight ξ p q ω / G.fkZ ξ p q * (f ω * (openCount ω : ℝ)) =
      (∑ ω : Config E, G.fkWeight ξ p q ω * (f ω * (openCount ω : ℝ))) / G.fkZ ξ p q := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun ω _ => by ring)
  have hE2 : ∑ ω : Config E, G.fkWeight ξ p q ω / G.fkZ ξ p q * f ω =
      (∑ ω : Config E, G.fkWeight ξ p q ω * f ω) / G.fkZ ξ p q := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun ω _ => by ring)
  have hE3 : ∑ ω : Config E, G.fkWeight ξ p q ω / G.fkZ ξ p q * (openCount ω : ℝ) =
      (∑ ω : Config E, G.fkWeight ξ p q ω * (openCount ω : ℝ)) / G.fkZ ξ p q := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun ω _ => by ring)
  rw [hE1, hE2, hE3]
  have hp1_ne : p * (1 - p) ≠ 0 := (mul_pos hp0 (sub_pos.mpr hp1)).ne'
  field_simp
  ring

/-- Derivative of `log(Z^ξ_{G,p,q})`. -/
lemma hasDerivAt_log_fkZ (G : FinGraph V E) (ξ : Setoid V) {q : ℝ} (hq : 0 < q)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun t => Real.log (G.fkZ ξ t q))
      ((G.fkExpect ξ p q (fun ω => (openCount ω : ℝ)) - p * (Fintype.card E : ℝ)) /
        (p * (1 - p))) p := by
  have hZ : G.fkZ ξ p q ≠ 0 := (G.fkZ_pos ξ hp0 hp1 hq).ne'
  convert (G.hasDerivAt_fkZ ξ hq hp0 hp1).log hZ using 1
  field_simp

/-- Differential formula `\eqref{der}` for the probability of an event `A` of positive probability:
`-d/dp log φ_p(A) = (∑_e (E_p[ω_e] - E_p[ω_e | A])) / (p * (1 - p))`. -/
theorem hasDerivAt_neg_log_fkEventProb (G : FinGraph V E) (ξ : Setoid V) {q : ℝ} (hq : 0 < q)
    (A : Config E → Prop) [DecidablePred A] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hA_pos : 0 < G.fkEventProb ξ p q A) :
    HasDerivAt (fun t => -Real.log (G.fkEventProb ξ t q A))
      ((∑ e : E, (G.fkExpect ξ p q (fun ω => if ω e then 1 else 0) -
        G.fkExpect ξ p q (fun ω => if A ω then (if ω e then 1 else 0) else 0) /
          G.fkEventProb ξ p q A)) / (p * (1 - p))) p := by
  let f : Config E → ℝ := fun ω => if A ω then 1 else 0
  have heq : ∀ t, G.fkEventProb ξ t q A = G.fkExpect ξ t q f := by
    intro t; unfold fkEventProb fkExpect
    refine Finset.sum_congr rfl (fun ω _ => by dsimp [f]; split_ifs <;> ring)
  rw [heq p] at hA_pos
  have heq_fn : (fun t => G.fkEventProb ξ t q A) = (fun t => G.fkExpect ξ t q f) := funext heq
  have hd := (G.hasDerivAt_fkExpect ξ hq f hp0 hp1).log hA_pos.ne'
  have hd_neg := hd.neg
  have hcomp_eq : -(fun t => Real.log (G.fkExpect ξ t q f)) = (fun t => -Real.log (G.fkExpect ξ t q f)) := rfl
  change HasDerivAt (fun t => -Real.log (G.fkEventProb ξ t q A)) _ p
  have hfn : (fun t => -Real.log (G.fkEventProb ξ t q A)) = (fun t => -Real.log (G.fkExpect ξ t q f)) := by
    funext t; rw [heq t]
  rw [hfn]
  convert hd_neg using 1
  have hcov : ∀ e : E, G.fkCov ξ p q f (fun ω => if ω e then 1 else 0) =
      G.fkExpect ξ p q f *
        (G.fkExpect ξ p q (fun ω => if A ω then (if ω e then 1 else 0) else 0) /
          G.fkEventProb ξ p q A -
         G.fkExpect ξ p q (fun ω => if ω e then 1 else 0)) := by
    intro e
    unfold fkCov
    have hmul : G.fkExpect ξ p q (fun ω => f ω * if ω e then 1 else 0) =
        G.fkExpect ξ p q (fun ω => if A ω then (if ω e then 1 else 0) else 0) := by
      unfold fkExpect; refine Finset.sum_congr rfl (fun ω _ => by dsimp [f]; split_ifs <;> ring)
    have hPA : G.fkEventProb ξ p q A = G.fkExpect ξ p q f := heq p
    rw [hmul, hPA]
    have hne : G.fkExpect ξ p q f ≠ 0 := hA_pos.ne'
    field_simp
  simp_rw [hcov]
  rw [← Finset.mul_sum]
  have hne : G.fkExpect ξ p q f ≠ 0 := hA_pos.ne'
  have hPA : G.fkEventProb ξ p q A = G.fkExpect ξ p q f := heq p
  rw [hPA]
  field_simp
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun e _ => by ring)

end FinGraph

/-! ## The integer lattice `ℤ^d`, boxes, slabs, and verbatim thresholds -/

/-- A site in `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Oriented nearest-neighbor edge `(x, i)` representing `{x, x + e_i}`. -/
abbrev LatticeEdge (d : ℕ) := Site d × Fin d

/-- Step from `x` in positive coordinate direction `i`. -/
def stepPos {d : ℕ} (x : Site d) (i : Fin d) : Site d :=
  Function.update x i (x i + 1)

/-- Nearest-neighbor adjacency in `ℤ^d`. -/
def isNeighbor {d : ℕ} (x y : Site d) : Prop :=
  ∃ i : Fin d, (∀ j ≠ i, x j = y j) ∧ Int.natAbs (x i - y i) = 1

/-- Sup-norm distance on `ℤ^d`. -/
def supDist {d : ℕ} (x y : Site d) : ℕ :=
  Finset.univ.sup (fun i : Fin d => Int.natAbs (x i - y i))

/-- Finite box `B_n = [-n, n]^d ∩ ℤ^d`. -/
def Box (d n : ℕ) : Finset (Site d) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(n : ℤ)) (n : ℤ)))

lemma mem_Box_iff {d n : ℕ} {x : Site d} :
    x ∈ Box d n ↔ ∀ i : Fin d, -(n : ℤ) ≤ x i ∧ x i ≤ (n : ℤ) := by
  simp [Box, Fintype.mem_piFinset]

lemma zero_mem_Box (d n : ℕ) : (0 : Site d) ∈ Box d n := by
  rw [mem_Box_iff]; intro i; simp

/-- Inner vertex boundary `∂Λ = {x ∈ Λ : ∃ y ∉ Λ, x ~ y}`. -/
def innerBoundary {d : ℕ} (Λ : Finset (Site d)) : Finset (Site d) :=
  Λ.filter (fun x => ∃ i : Fin d, stepPos x i ∉ Λ ∨ Function.update x i (x i - 1) ∉ Λ)

/-- Induced edge set of a finite region `Λ ⊆ ℤ^d`. -/
def inducedEdges {d : ℕ} (Λ : Finset (Site d)) : Finset (LatticeEdge d) :=
  (Λ.product Finset.univ).filter (fun e => stepPos e.1 e.2 ∈ Λ)

/-- The finite graph induced by a finite region `Λ ⊆ ℤ^d`. -/
def regionGraph {d : ℕ} (Λ : Finset (Site d)) :
    FinGraph {x : Site d // x ∈ Λ} {e : LatticeEdge d // e ∈ inducedEdges Λ} where
  src e := ⟨e.1.1, by
    have he := e.2; unfold inducedEdges at he
    exact (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1⟩
  dst e := ⟨stepPos e.1.1 e.1.2, by
    have he := e.2; unfold inducedEdges at he
    exact (Finset.mem_filter.mp he).2⟩

/-- Free boundary condition `0` (no vertex identifications). -/
def freePartition {V : Type*} : Setoid V := ⊥

/-- Wired boundary condition `1` on `Λ` (all vertices in `∂Λ` identified). -/
def wiredPartition {d : ℕ} (Λ : Finset (Site d)) : Setoid {x : Site d // x ∈ Λ} where
  r x y := x = y ∨ (x.1 ∈ innerBoundary Λ ∧ y.1 ∈ innerBoundary Λ)
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun he => Or.inl he.symm) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩),
    fun h1 h2 => by
      rcases h1 with rfl | ⟨hx, _⟩ <;> rcases h2 with rfl | ⟨_, hz⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨‹_›, hz⟩
      · exact Or.inr ⟨hx, ‹_›⟩
      · exact Or.inr ⟨hx, hz⟩⟩

/-- Two-dimensional slab `S(L, N) = {-L, ..., L}^{d-2} × {-N, ..., N}^2`. -/
def Slab (d L N : ℕ) : Finset (Site d) :=
  Fintype.piFinset (fun i : Fin d =>
    if i.val < d - 2 then Finset.Icc (-(L : ℤ)) (L : ℤ)
    else Finset.Icc (-(N : ℤ)) (N : ℤ))

lemma mem_Slab_iff {d L N : ℕ} {x : Site d} :
    x ∈ Slab d L N ↔
      (∀ i : Fin d, i.val < d - 2 → -(L : ℤ) ≤ x i ∧ x i ≤ (L : ℤ)) ∧
      (∀ i : Fin d, d - 2 ≤ i.val → -(N : ℤ) ≤ x i ∧ x i ≤ (N : ℤ)) := by
  simp only [Slab, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun i hi => by simpa [hi] using h i, fun i hi => ?_⟩
    have : ¬ i.val < d - 2 := not_lt.mpr hi
    simpa [this] using h i
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i.val < d - 2
    · simpa [hi] using h1 i hi
    · simpa [hi] using h2 i (not_lt.mp hi)

lemma zero_mem_Slab (d L N : ℕ) : (0 : Site d) ∈ Slab d L N := by
  rw [mem_Slab_iff]
  exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩

/-- Probability of `0 ↔ ∂B_n` in wired `B_n` under `φ^1_{B_n, p, q}`. -/
noncomputable def wiredArmProb (d n : ℕ) (p q : ℝ) : ℝ :=
  (regionGraph (Box d n)).fkEventProb (wiredPartition (Box d n)) p q
    (fun ω => ∃ y : {x : Site d // x ∈ Box d n}, y.1 ∈ innerBoundary (Box d n) ∧
      (regionGraph (Box d n)).connRel freePartition ω ⟨0, zero_mem_Box d n⟩ y)

/-- Percolation probability `θ(p) = φ^1_{p,q}(0 ↔ ∞)` as the decreasing limit of wired arm probabilities. -/
noncomputable def theta (d : ℕ) (p q : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ n : ℕ, r = wiredArmProb d n p q}

/-- Wired bulk critical threshold `p_c(q, d) := inf {p ∈ [0, 1] : φ^1_{p,q}(0 ↔ ∞) > 0}`. -/
noncomputable def pc (d : ℕ) (q : ℝ) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < theta d p q}

/-- Free two-point connection probability `φ^0_{S(L,N), p, q}(0 ↔ x)`. -/
noncomputable def slabFreeConnProb (d L N : ℕ) (p q : ℝ) (x : Site d) : ℝ :=
  if hx : x ∈ Slab d L N then
    (regionGraph (Slab d L N)).fkEventProb freePartition p q
      (fun ω => (regionGraph (Slab d L N)).connRel freePartition ω ⟨0, zero_mem_Slab d L N⟩ ⟨x, hx⟩)
  else 0

/-- Free two-dimensional slab critical threshold:
`p̂_c(q, d) := inf {p ∈ [0, 1] : ∃ L ≥ 0, inf_{N ≥ 1} inf_{x ∈ S(L,N)} φ^0_{S(L,N),p,q}(0 ↔ x) > 0}`. -/
noncomputable def phat_c (d : ℕ) (q : ℝ) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ L : ℕ, 0 < sInf {r : ℝ | ∃ N : ℕ, 1 ≤ N ∧ ∃ x ∈ Slab d L N,
      r = slabFreeConnProb d L N p q x}}

end FkSlab
