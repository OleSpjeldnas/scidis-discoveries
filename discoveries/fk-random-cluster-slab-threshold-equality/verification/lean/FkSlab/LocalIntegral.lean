import FkSlab.TorusCompare

/-!
# Integrated Two-Arm Bound (`LocalIntegral.lean`)

Formalizes the first part of §2 Lemma `local` of `notes/proof.tex`:
- `subEdgeGraph_ext_fkExpect_eq` / `subEdgeGraph_ext_fkCov_eq`: conditioning `G` outside an
  embedded subgraph `H` yields `H.fkExpect ζ_η` (and `H.fkCov ζ_η`) for the induced boundary
  partition `ζ_η` on `V_H`.
- `torus_eventU`: two-arm event `U(k, n)` on `torusGraph d M` (`n ≤ M`).
- `fk_torus_integrated_U_bound`:
    `∫ t in p_a..p_b, φ_{𝕋_M, t, q}(torus_eventU k n) ≤ C_U * k^(3*d^2) / n`
  uniformly in `1 ≤ k ≤ n < M`.
- `fk_box_integrated_U_bound`:
    `∫ t in p_a..p_b, φ^ξ_{Λ, t, q}(eventU 0 k n) ≤ C_U * k^(3*d^2) / n + C_d * n^d / S`
  for any `Λ ⊇ B_{n+S}` (`S ≥ 3`, `ξ` avoiding `int(B_{n+S})`).
-/

namespace FkSlab

open scoped BigOperators
open FinGraph

/-! ### 1. Factoring Exterior-Conditioned Subgraph Expectations -/

/-- Conditioning a finite FK graph `G` outside an embedded subgraph `H` (edges `E₀ ≃ E_H`,
injective vertex embedding `vEmb : V_H ↪ V`) yields the FK measure on `H` with the induced
partition `ζ := Setoid.comap vEmb (extPartition G ξ E₀ η)`. -/
lemma subEdgeGraph_ext_fkExpect_eq {V E V_H E_H : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V_H] [DecidableEq V_H] [Fintype E_H] [DecidableEq E_H]
    (G : FinGraph V E) (ξ : Setoid V) (H : FinGraph V_H E_H)
    (E₀ : Finset E) (vEmb : V_H → V) (hv_inj : Function.Injective vEmb)
    (eMap : {e : E // e ∈ E₀} ≃ E_H)
    (hend : ∀ e : {e : E // e ∈ E₀},
      (G.src e.1 = vEmb (H.src (eMap e)) ∧ G.dst e.1 = vEmb (H.dst (eMap e))) ∨
      (G.src e.1 = vEmb (H.dst (eMap e)) ∧ G.dst e.1 = vEmb (H.src (eMap e))))
    (η : Config E) {p q : ℝ} (hq0 : 0 < q) (f : Config E_H → ℝ) :
    let ξ_ext := extPartition G ξ E₀ η
    let ζ : Setoid V_H := Setoid.comap vEmb ξ_ext
    (subEdgeGraph G E₀).fkExpect ξ_ext p q (fun ω₀ => f (fun e => ω₀ (eMap.symm e))) =
      H.fkExpect ζ p q f := by
  classical
  intro ξ_ext ζ
  let G₀ := subEdgeGraph G E₀
  let imgV : Finset V := Finset.univ.image vEmb
  let iso_ext : Finset (Quotient ξ_ext) :=
    Finset.univ.filter fun c => ¬ ∃ u : V_H, Quotient.mk ξ_ext (vEmb u) = c
  let C : ℕ := iso_ext.card
  -- On `G₀`, no edge touches any vertex outside `imgV`.
  have hconn_iff : ∀ (ω₀ : Config {e : E // e ∈ E₀}) (u v : V_H),
      G₀.connRel ξ_ext ω₀ (vEmb u) (vEmb v) ↔
      H.connRel ζ (fun e => ω₀ (eMap.symm e)) u v := by
    intro ω₀ u v; constructor
    · intro hr
      -- Track `ζ`-equivalences along paths: any walk leaving `imgV` only uses `ξ_ext`.
      let P (a b : V) : Prop :=
        ∀ x y : V_H, ξ_ext.r (vEmb x) a → ξ_ext.r (vEmb y) b →
          H.connRel ζ (fun e => ω₀ (eMap.symm e)) x y
      have hP : ∀ a b, G₀.connRel ξ_ext ω₀ a b → P a b := by
        intro a b h; induction h with
        | rel a b hab =>
          rcases hab with hξ | ⟨e, he, hends⟩
          · intro x y hx hy
            have hxy : ζ.r x y := ξ_ext.trans hx (ξ_ext.trans hξ (ξ_ext.symm hy))
            exact Relation.EqvGen.rel x y (Or.inl hxy)
          · intro x y hx hy
            have hfe : (fun e' => ω₀ (eMap.symm e')) (eMap e) = true := by simpa using he
            rcases hend e with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hxs : ζ.r x (H.src (eMap e)) := by
                change ξ_ext.r (vEmb x) (vEmb (H.src (eMap e))); rwa [← hs]
              have hys : ζ.r (H.dst (eMap e)) y := by
                change ξ_ext.r (vEmb (H.dst (eMap e))) (vEmb y); rw [← hd]; exact ξ_ext.symm hy
              exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hxs))
                (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨eMap e, hfe, Or.inl ⟨rfl, rfl⟩⟩))
                  (Relation.EqvGen.rel _ _ (Or.inl hys)))
            · have hxs : ζ.r x (H.dst (eMap e)) := by
                change ξ_ext.r (vEmb x) (vEmb (H.dst (eMap e))); rwa [← hd]
              have hys : ζ.r (H.src (eMap e)) y := by
                change ξ_ext.r (vEmb (H.src (eMap e))) (vEmb y); rw [← hs]; exact ξ_ext.symm hy
              exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hxs))
                (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨eMap e, hfe, Or.inr ⟨rfl, rfl⟩⟩))
                  (Relation.EqvGen.rel _ _ (Or.inl hys)))
            · have hxs : ζ.r x (H.dst (eMap e)) := by
                change ξ_ext.r (vEmb x) (vEmb (H.dst (eMap e))); rwa [← hs]
              have hys : ζ.r (H.src (eMap e)) y := by
                change ξ_ext.r (vEmb (H.src (eMap e))) (vEmb y); rw [← hd]; exact ξ_ext.symm hy
              exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hxs))
                (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨eMap e, hfe, Or.inr ⟨rfl, rfl⟩⟩))
                  (Relation.EqvGen.rel _ _ (Or.inl hys)))
            · have hxs : ζ.r x (H.src (eMap e)) := by
                change ξ_ext.r (vEmb x) (vEmb (H.src (eMap e))); rwa [← hd]
              have hys : ζ.r (H.dst (eMap e)) y := by
                change ξ_ext.r (vEmb (H.dst (eMap e))) (vEmb y); rw [← hs]; exact ξ_ext.symm hy
              exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hxs))
                (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨eMap e, hfe, Or.inl ⟨rfl, rfl⟩⟩))
                  (Relation.EqvGen.rel _ _ (Or.inl hys)))
        | refl _ =>
          intro x y hx hy
          exact Relation.EqvGen.rel x y (Or.inl (ξ_ext.trans hx (ξ_ext.symm hy)))
        | symm _ _ _ ih =>
          intro x y hx hy; exact Relation.EqvGen.symm _ _ (ih y x hy hx)
        | trans a b c h1 h2 ih1 ih2 =>
          intro x y hx hy
          -- If `b` is `ξ_ext`-equivalent to some `vEmb z`, split there; otherwise `b` is in an
          -- isolated `ξ_ext`-class, so `a` and `c` must also be in that class (impossible since `vEmb x ~ a`).
          by_cases hb : ∃ z : V_H, ξ_ext.r (vEmb z) b
          · obtain ⟨z, hz⟩ := hb
            exact Relation.EqvGen.trans _ _ _ (ih1 x z hx hz) (ih2 z y hz hy)
          · exfalso
            have hiso : ∀ p q : V, G₀.connRel ξ_ext ω₀ p q →
                ((∃ z : V_H, ξ_ext.r (vEmb z) p) ↔ (∃ z : V_H, ξ_ext.r (vEmb z) q)) := by
              intro p q hpq; induction hpq with
              | rel p q hpq =>
                rcases hpq with hξ | ⟨e, _, hends⟩
                · exact ⟨fun ⟨z, hz⟩ => ⟨z, ξ_ext.trans hz hξ⟩,
                         fun ⟨z, hz⟩ => ⟨z, ξ_ext.trans hz (ξ_ext.symm hξ)⟩⟩
                · rcases hend e with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨fun _ => ⟨H.dst (eMap e), hd ▸ ξ_ext.refl _⟩, fun _ => ⟨H.src (eMap e), hs ▸ ξ_ext.refl _⟩⟩
                  · exact ⟨fun _ => ⟨H.src (eMap e), hs ▸ ξ_ext.refl _⟩, fun _ => ⟨H.dst (eMap e), hd ▸ ξ_ext.refl _⟩⟩
                  · exact ⟨fun _ => ⟨H.src (eMap e), hd ▸ ξ_ext.refl _⟩, fun _ => ⟨H.dst (eMap e), hs ▸ ξ_ext.refl _⟩⟩
                  · exact ⟨fun _ => ⟨H.dst (eMap e), hs ▸ ξ_ext.refl _⟩, fun _ => ⟨H.src (eMap e), hd ▸ ξ_ext.refl _⟩⟩
              | refl _ => exact Iff.rfl
              | symm _ _ _ ih => exact ih.symm
              | trans _ _ _ _ _ ih1' ih2' => exact ih1'.trans ih2'
            exact hb ((hiso a b h1).mp ⟨x, hx⟩)
      exact hP _ _ hr u v (ξ_ext.refl _) (ξ_ext.refl _)
    · intro hr; induction hr with
      | rel x y hxy =>
        rcases hxy with hζ | ⟨e, he, hends⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl hζ)
        · have he0 : ω₀ (eMap.symm e) = true := he
          have hse := hend (eMap.symm e); rw [eMap.apply_symm_apply] at hse
          rcases hse with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e, he0, Or.inl ⟨hs, hd⟩⟩)
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e, he0, Or.inr ⟨hs, hd⟩⟩)
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e, he0, Or.inr ⟨hs, hd⟩⟩)
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e, he0, Or.inl ⟨hs, hd⟩⟩)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hcomp_eq : ∀ ω₀ : Config {e : E // e ∈ E₀},
      G₀.compCount ξ_ext ω₀ = H.compCount ζ (fun e => ω₀ (eMap.symm e)) + C := by
    intro ω₀
    let cG := G₀.connSetoid ξ_ext ω₀
    let cH := H.connSetoid ζ (fun e => ω₀ (eMap.symm e))
    have hiso_conn : ∀ a b : V, (¬ ∃ u : V_H, ξ_ext.r (vEmb u) a) →
        (G₀.connRel ξ_ext ω₀ a b ↔ ξ_ext.r a b) := by
      intro a b ha; constructor
      · intro hr
        let P (p q : V) : Prop :=
          ((¬ ∃ u : V_H, ξ_ext.r (vEmb u) p) → ξ_ext.r p q) ∧
          ((¬ ∃ u : V_H, ξ_ext.r (vEmb u) q) → ξ_ext.r p q)
        have hP : ∀ p q, G₀.connRel ξ_ext ω₀ p q → P p q := by
          intro p q h; induction h with
          | rel p q hpq =>
            rcases hpq with hξ | ⟨e, _, hends⟩
            · exact ⟨fun _ => hξ, fun _ => hξ⟩
            · rcases hend e with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨fun h => (h ⟨H.src (eMap e), hs ▸ ξ_ext.refl _⟩).elim, fun h => (h ⟨H.dst (eMap e), hd ▸ ξ_ext.refl _⟩).elim⟩
              · exact ⟨fun h => (h ⟨H.dst (eMap e), hd ▸ ξ_ext.refl _⟩).elim, fun h => (h ⟨H.src (eMap e), hs ▸ ξ_ext.refl _⟩).elim⟩
              · exact ⟨fun h => (h ⟨H.dst (eMap e), hs ▸ ξ_ext.refl _⟩).elim, fun h => (h ⟨H.src (eMap e), hd ▸ ξ_ext.refl _⟩).elim⟩
              · exact ⟨fun h => (h ⟨H.src (eMap e), hd ▸ ξ_ext.refl _⟩).elim, fun h => (h ⟨H.dst (eMap e), hs ▸ ξ_ext.refl _⟩).elim⟩
          | refl _ => exact ⟨fun _ => ξ_ext.refl _, fun _ => ξ_ext.refl _⟩
          | symm _ _ _ ih => exact ⟨fun h => ξ_ext.symm (ih.2 h), fun h => ξ_ext.symm (ih.1 h)⟩
          | trans p q r _ _ ih1 ih2 =>
            exact ⟨fun hp =>
              let hpq := ih1.1 hp
              have hq : ¬ ∃ u, ξ_ext.r (vEmb u) q := fun ⟨u, hu⟩ => hp ⟨u, ξ_ext.trans hu (ξ_ext.symm hpq)⟩
              ξ_ext.trans hpq (ih2.1 hq),
              fun hr =>
              let hqr := ih2.2 hr
              have hq : ¬ ∃ u, ξ_ext.r (vEmb u) q := fun ⟨u, hu⟩ => hr ⟨u, ξ_ext.trans hu hqr⟩
              ξ_ext.trans (ih1.2 hq) hqr⟩
        exact (hP a b hr).1 ha
      · intro h; exact Relation.EqvGen.rel a b (Or.inl h)
    let fBij : Quotient cH ⊕ {c : Quotient ξ_ext // c ∈ iso_ext} → Quotient cG :=
      Sum.elim
        (Quotient.lift (fun u => Quotient.mk cG (vEmb u))
          (fun a b h => Quotient.sound ((hconn_iff ω₀ a b).mpr h)))
        (fun c => Quotient.mk cG c.1.out)
    have hbij : Function.Bijective fBij := by
      constructor
      · rintro (a | c₁) (b | c₂) hab
        · congr 1
          refine Quotient.inductionOn₂ a b (fun u v huv => ?_) hab
          exact Quotient.sound ((hconn_iff ω₀ u v).mp (Quotient.exact huv))
        · exfalso
          have hc_iso : ¬ ∃ u : V_H, Quotient.mk ξ_ext (vEmb u) = c₂.1 :=
            (Finset.mem_filter.mp c₂.2).2
          have hnot : ¬ ∃ u : V_H, ξ_ext.r (vEmb u) c₂.1.out := fun ⟨u, hu⟩ =>
            hc_iso ⟨u, (Quotient.sound hu).trans (Quotient.out_eq c₂.1)⟩
          have : ∃ u : V_H, ξ_ext.r (vEmb u) c₂.1.out := Quotient.inductionOn a (fun u h =>
            ⟨u, ξ_ext.symm ((hiso_conn c₂.1.out (vEmb u) hnot).mp (Relation.EqvGen.symm _ _ (Quotient.exact h)))⟩) hab
          exact hnot this
        · exfalso
          have hc_iso : ¬ ∃ u : V_H, Quotient.mk ξ_ext (vEmb u) = c₁.1 :=
            (Finset.mem_filter.mp c₁.2).2
          have hnot : ¬ ∃ u : V_H, ξ_ext.r (vEmb u) c₁.1.out := fun ⟨u, hu⟩ =>
            hc_iso ⟨u, (Quotient.sound hu).trans (Quotient.out_eq c₁.1)⟩
          have : ∃ u : V_H, ξ_ext.r (vEmb u) c₁.1.out := Quotient.inductionOn b (fun v h =>
            ⟨v, ξ_ext.symm ((hiso_conn c₁.1.out (vEmb v) hnot).mp (Quotient.exact h))⟩) hab
          exact hnot this
        · congr 1; apply Subtype.ext
          have hc_iso : ¬ ∃ u : V_H, Quotient.mk ξ_ext (vEmb u) = c₁.1 :=
            (Finset.mem_filter.mp c₁.2).2
          have hnot : ¬ ∃ u : V_H, ξ_ext.r (vEmb u) c₁.1.out := fun ⟨u, hu⟩ =>
            hc_iso ⟨u, (Quotient.sound hu).trans (Quotient.out_eq c₁.1)⟩
          have hξ := (hiso_conn c₁.1.out c₂.1.out hnot).mp (Quotient.exact hab)
          exact (Quotient.out_eq c₁.1).symm.trans ((Quotient.sound hξ).trans (Quotient.out_eq c₂.1))
      · intro qv; refine Quotient.inductionOn qv fun v => ?_
        by_cases hv : ∃ u : V_H, Quotient.mk ξ_ext (vEmb u) = Quotient.mk ξ_ext v
        · obtain ⟨u, hu⟩ := hv
          refine ⟨Sum.inl (Quotient.mk cH u), Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ?_))⟩
          exact Quotient.exact hu
        · let c : {c : Quotient ξ_ext // c ∈ iso_ext} :=
            ⟨Quotient.mk ξ_ext v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
          refine ⟨Sum.inr c, Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ?_))⟩
          exact Quotient.exact (Quotient.out_eq c.1)
    unfold compCount
    letI : Fintype {c : Quotient ξ_ext // c ∈ iso_ext} := Finset.Subtype.fintype iso_ext
    convert
      (show Fintype.card (Quotient cG) = Fintype.card (Quotient cH) + C from by
        calc Fintype.card (Quotient cG)
            = Fintype.card (Quotient cH ⊕ {c : Quotient ξ_ext // c ∈ iso_ext}) :=
              Fintype.card_congr (Equiv.ofBijective fBij hbij).symm
          _ = Fintype.card (Quotient cH) + Fintype.card {c : Quotient ξ_ext // c ∈ iso_ext} :=
              Fintype.card_sum
          _ = Fintype.card (Quotient cH) + C := by
              congr 1; exact Fintype.card_coe iso_ext)
  have hwt : ∀ ω₀ : Config {e : E // e ∈ E₀},
      G₀.fkWeight ξ_ext p q ω₀ = q ^ C * H.fkWeight ζ p q (fun e => ω₀ (eMap.symm e)) := by
    intro ω₀
    have ho : openCount ω₀ = openCount (fun e => ω₀ (eMap.symm e)) := by
      unfold openCount
      refine Finset.card_bij (fun e _ => eMap e)
        (fun e he => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; simpa using he)
        (fun _ _ _ _ h => eMap.injective h)
        (fun e he => ⟨eMap.symm e, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he,
          eMap.apply_symm_apply e⟩)
    have hc : closedCount ω₀ = closedCount (fun e => ω₀ (eMap.symm e)) := by
      have h1 := openCount_add_closedCount ω₀
      have h2 := openCount_add_closedCount (fun e => ω₀ (eMap.symm e))
      have hcard : Fintype.card {e : E // e ∈ E₀} = Fintype.card E_H := Fintype.card_congr eMap
      omega
    unfold fkWeight; rw [hcomp_eq ω₀, ho, hc, pow_add]; ring
  have hZ : G₀.fkZ ξ_ext p q = q ^ C * H.fkZ ζ p q := by
    unfold fkZ; rw [Finset.mul_sum]
    refine Finset.sum_bij (fun ω₀ _ => fun e => ω₀ (eMap.symm e))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => by funext e; simpa using congrFun h (eMap e))
      (fun ω₁ _ => ⟨fun e => ω₁ (eMap e), Finset.mem_univ _, by funext e; simp⟩)
      (fun ω₀ _ => hwt ω₀)
  have hqC_ne : q ^ C ≠ 0 := by positivity
  unfold fkExpect fkProb; rw [hZ]
  refine Finset.sum_bij (fun ω₀ _ => fun e => ω₀ (eMap.symm e))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => by funext e; simpa using congrFun h (eMap e))
    (fun ω₁ _ => ⟨fun e => ω₁ (eMap e), Finset.mem_univ _, by funext e; simp⟩)
    (fun ω₀ _ => by rw [hwt ω₀, mul_div_mul_left _ _ hqC_ne])

/-- Corollary for covariances under `subEdgeGraph G E₀` with exterior `η`. -/
lemma subEdgeGraph_ext_fkCov_eq {V E V_H E_H : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V_H] [DecidableEq V_H] [Fintype E_H] [DecidableEq E_H]
    (G : FinGraph V E) (ξ : Setoid V) (H : FinGraph V_H E_H)
    (E₀ : Finset E) (vEmb : V_H → V) (hv_inj : Function.Injective vEmb)
    (eMap : {e : E // e ∈ E₀} ≃ E_H)
    (hend : ∀ e : {e : E // e ∈ E₀},
      (G.src e.1 = vEmb (H.src (eMap e)) ∧ G.dst e.1 = vEmb (H.dst (eMap e))) ∨
      (G.src e.1 = vEmb (H.dst (eMap e)) ∧ G.dst e.1 = vEmb (H.src (eMap e))))
    (η : Config E) {p q : ℝ} (hq0 : 0 < q) (f g : Config E_H → ℝ) :
    let ξ_ext := extPartition G ξ E₀ η
    let ζ : Setoid V_H := Setoid.comap vEmb ξ_ext
    (subEdgeGraph G E₀).fkCov ξ_ext p q
      (fun ω₀ => f (fun e => ω₀ (eMap.symm e)))
      (fun ω₀ => g (fun e => ω₀ (eMap.symm e))) =
    H.fkCov ζ p q f g := by
  intro ξ_ext ζ
  unfold fkCov
  have hfg := subEdgeGraph_ext_fkExpect_eq G ξ H E₀ vEmb hv_inj eMap hend η (p := p) hq0 (fun ω => f ω * g ω)
  have hf := subEdgeGraph_ext_fkExpect_eq G ξ H E₀ vEmb hv_inj eMap hend η (p := p) hq0 f
  have hg := subEdgeGraph_ext_fkExpect_eq G ξ H E₀ vEmb hv_inj eMap hend η (p := p) hq0 g
  rw [hfg, hf, hg]

/-! ### 2. Two-Arm Event on `torusGraph d M` -/

/-- Pullback of a torus configuration `ω` to `inducedEdges (Box d R)` (`R ≤ M`). -/
def torusRestrictBox {d R M : ℕ} (hM : R ≤ M) (ω : Config (TorusSite d M × Fin d)) :
    Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R)} :=
  fun e => ω (edgeToTorus hM e)

/-- Two-arm event `U(k, n)` centered at `0` on the periodic torus `𝕋_M` (`n ≤ M`). -/
def torus_eventU {d k n M : ℕ} (hM : n ≤ M) (ω : Config (TorusSite d M × Fin d)) : Prop :=
  eventU (0 : Site d) k n (by intro w hw; rw [mem_translateRegion_iff] at hw; simpa using hw)
    (torusRestrictBox hM ω)

/-- Shifted two-arm event `U(k, n)` centered at `z ∈ TorusSite d M` on `𝕋_M`. -/
def torus_eventU_at {d k n M : ℕ} (hM : n ≤ M) (z : TorusSite d M)
    (ω : Config (TorusSite d M × Fin d)) : Prop :=
  torus_eventU (k := k) hM ((torusShiftIso d M z).pushCfg ω)

/-- Translation invariance of `torus_eventU_at` on `𝕋_M`. -/
lemma torus_eventU_at_prob_eq {d k n M : ℕ} (hM : n ≤ M) (z : TorusSite d M) (p q : ℝ) :
    (torusGraph d M).fkEventProb freePartition p q (torus_eventU_at (k := k) hM z) =
    (torusGraph d M).fkEventProb freePartition p q (torus_eventU (k := k) hM) :=
  ((torusShiftIso d M z).fkEventProb_eq p q (torus_eventU (k := k) hM)).symm

set_option maxHeartbeats 800000 in
/-- For `Q = B_{Q_rad}`, `z ∈ B_{Q_rad / 2}`, `R ≤ Q_rad / 2`, `Q_rad ≤ M`, and `x, y ∈ z + B_R`:
in `torusGraph d M` at any `p ∈ (0, 1)`, `q ≥ 1`,
`φ^0_{z+B_R}(x ↔ y) * φ_{𝕋_M}(Dev_Q(x, y)) ≤ ∑_{e ∈ E(z+B_R)} cov_{𝕋_M}(f_Q, ω_e)`. -/
lemma fk_torus_negBdyComp_cov_ge {d Q_rad R M : ℕ} (hQM : Q_rad ≤ M)
    (z : Site d) (hH_sub : translateRegion z (Box d R) ⊆ Box d Q_rad)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (x y : {w : Site d // w ∈ Box d Q_rad})
    (hxH : x.1 ∈ translateRegion z (Box d R)) (hyH : y.1 ∈ translateRegion z (Box d R)) :
    let Q := Box d Q_rad
    let H := translateRegion z (Box d R)
    let G := torusGraph d M
    let fQ : Config (TorusSite d M × Fin d) → ℝ := fun ω => negBdyComp Q (torusRestrictBox hQM ω)
    let DevQ : Config (TorusSite d M × Fin d) → Prop := fun ω =>
      (∃ b₁ : {w : Site d // w ∈ Q}, b₁.1 ∈ innerBoundary Q ∧
        (regionGraph Q).connRel freePartition (torusRestrictBox hQM ω) x b₁) ∧
      (∃ b₂ : {w : Site d // w ∈ Q}, b₂.1 ∈ innerBoundary Q ∧
        (regionGraph Q).connRel freePartition (torusRestrictBox hQM ω) y b₂) ∧
      ¬ (regionGraph Q).connRel freePartition (torusRestrictBox hQM ω) x y
    let connH : ℝ := (regionGraph H).fkEventProb freePartition p q (fun ω =>
      (regionGraph H).connRel freePartition ω ⟨x.1, hxH⟩ ⟨y.1, hyH⟩)
    let E_H : Finset (TorusSite d M × Fin d) :=
      Finset.univ.filter fun f => ∃ e : {e : LatticeEdge d // e ∈ inducedEdges H},
        edgeToTorus hQM ⟨e.1, by
          rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hH_sub h1, h2⟩, hH_sub hd'⟩⟩ = f
    connH * G.fkEventProb freePartition p q DevQ ≤
      ∑ f ∈ E_H, G.fkCov freePartition p q fQ (fun ω => if ω f = true then 1 else 0) := by
  classical
  intro Q H G fQ DevQ connH E_H
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let E_Q := torusBoxEdges (d := d) hQM
  let eMapQ := torusBoxEdgeEquiv (d := d) hQM
  let G_Q := subEdgeGraph G E_Q
  let E_HQ : Finset {e : LatticeEdge d // e ∈ inducedEdges Q} :=
    Finset.univ.filter fun e => e.1 ∈ inducedEdges H
  -- Step 1: Tower law for covariance on `E_Q`.
  have hfQ_inc : IsIncreasing fQ := fun ω₁ ω₂ hle =>
    negBdyComp_increasing Q (torusRestrictBox hQM ω₁) (torusRestrictBox hQM ω₂)
      (fun e he => hle (edgeToTorus hQM e) he)
  have hcov_Q : ∀ f ∈ E_H,
      G.fkExpect freePartition p q (fun η =>
        G_Q.fkCov (extPartition G freePartition E_Q η) p q
          (fun ω₀ => fQ (spliceCfg E_Q ω₀ η))
          (fun ω₀ => if spliceCfg E_Q ω₀ η f = true then 1 else 0)) ≤
      G.fkCov freePartition p q fQ (fun ω => if ω f = true then 1 else 0) := by
    intro f _
    exact fkCov_tower_le_inc G freePartition E_Q hp0 hp1 hq fQ (fun ω => if ω f = true then 1 else 0) hfQ_inc
      (fun ω₁ ω₂ hle => by
        dsimp only
        by_cases h1 : ω₁ f = true
        · rw [ite_eq_left h1, ite_eq_left (hle f h1)]
        · rw [ite_eq_right h1]; by_cases h2 : ω₂ f = true
          · rw [ite_eq_left h2]; norm_num
          · rw [ite_eq_right h2])
  have hsum1_G := G.sum_fkProb_eq_one freePartition hp0.le hp1.le hq0
  -- Rewrite `DevQ` probability via tower law on `E_Q`.
  have hDev_tower : G.fkEventProb freePartition p q DevQ =
      G.fkExpect freePartition p q (fun η =>
        (regionGraph Q).fkEventProb (Setoid.comap (boxToTorus hQM) (extPartition G freePartition E_Q η)) p q
          (fun ωQ =>
            (∃ b₁ : {w : Site d // w ∈ Q}, b₁.1 ∈ innerBoundary Q ∧
              (regionGraph Q).connRel freePartition ωQ x b₁) ∧
            (∃ b₂ : {w : Site d // w ∈ Q}, b₂.1 ∈ innerBoundary Q ∧
              (regionGraph Q).connRel freePartition ωQ y b₂) ∧
            ¬ (regionGraph Q).connRel freePartition ωQ x y)) := by
    let DevQ_reg : Config {e : LatticeEdge d // e ∈ inducedEdges Q} → Prop := fun ωQ =>
      (∃ b₁ : {w : Site d // w ∈ Q}, b₁.1 ∈ innerBoundary Q ∧
        (regionGraph Q).connRel freePartition ωQ x b₁) ∧
      (∃ b₂ : {w : Site d // w ∈ Q}, b₂.1 ∈ innerBoundary Q ∧
        (regionGraph Q).connRel freePartition ωQ y b₂) ∧
      ¬ (regionGraph Q).connRel freePartition ωQ x y
    have hprob_eq : G.fkEventProb freePartition p q DevQ =
        G.fkExpect freePartition p q (fun ω => if DevQ ω then 1 else 0) := by
      unfold fkEventProb fkExpect; exact Finset.sum_congr rfl fun ω _ => by
        by_cases h : DevQ ω <;> simp [h]
    rw [hprob_eq, fkExpect_tower_exterior G freePartition E_Q hp0 hp1 hq0]
    refine Finset.sum_congr rfl fun η _ => congrArg (G.fkProb freePartition p q η * ·) ?_
    dsimp only
    have hsp : (fun ω₀ => if DevQ (spliceCfg E_Q ω₀ η) then (1 : ℝ) else 0) =
        (fun ω₀ => (fun ωQ => if DevQ_reg ωQ then (1 : ℝ) else 0) (fun e => ω₀ (eMapQ.symm e))) :=
      funext fun ω₀ => by
        have hres : torusRestrictBox hQM (spliceCfg E_Q ω₀ η) = fun e => ω₀ (eMapQ.symm e) :=
          funext fun e => by
            have hmem : edgeToTorus hQM e ∈ E_Q := (eMapQ.symm e).2
            dsimp only [torusRestrictBox, spliceCfg]
            rw [dite_eq_left hmem]; rfl
        dsimp only [DevQ, DevQ_reg]; rw [hres]
    rw [hsp]
    have hfac := subEdgeGraph_ext_fkExpect_eq G freePartition (regionGraph Q) E_Q
      (boxToTorus hQM) (boxToTorus_injective hQM) eMapQ
      (fun e => Or.inl (by
        have he := edgeToTorus_endpoints hQM (eMapQ e)
        have hinv : edgeToTorus hQM (eMapQ e) = e.1 := congrArg Subtype.val (eMapQ.symm_apply_apply e)
        rwa [hinv] at he))
      η (p := p) hq0 (fun ωQ => if DevQ_reg ωQ then 1 else 0)
    rw [hfac]
    unfold fkExpect fkEventProb; exact Finset.sum_congr rfl fun ωQ _ => by
      dsimp only; by_cases h : DevQ_reg ωQ
      · rw [ite_eq_left h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_left h, mul_one]
      · rw [ite_eq_right h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_right h, mul_zero]
  -- Step 2: For each exterior `η` on `G`, bound on `regionGraph Q` under `ζ_η` using `fk_cov_bdyComp_ge`.
  have hper_η : ∀ η : Config (TorusSite d M × Fin d),
      let ζ_η := Setoid.comap (boxToTorus hQM) (extPartition G freePartition E_Q η)
      connH * (regionGraph Q).fkEventProb ζ_η p q (fun ωQ =>
        (∃ b₁ : {w : Site d // w ∈ Q}, b₁.1 ∈ innerBoundary Q ∧
          (regionGraph Q).connRel freePartition ωQ x b₁) ∧
        (∃ b₂ : {w : Site d // w ∈ Q}, b₂.1 ∈ innerBoundary Q ∧
          (regionGraph Q).connRel freePartition ωQ y b₂) ∧
        ¬ (regionGraph Q).connRel freePartition ωQ x y) ≤
      ∑ e ∈ E_HQ, (regionGraph Q).fkCov ζ_η p q (negBdyComp Q)
        (fun ωQ => if ωQ e = true then 1 else 0) := by
    intro η ζ_η
    let G_HQ := subEdgeGraph (regionGraph Q) E_HQ
    let DevQ_reg : Config {e : LatticeEdge d // e ∈ inducedEdges Q} → Prop := fun ωQ =>
      (∃ b₁ : {w : Site d // w ∈ Q}, b₁.1 ∈ innerBoundary Q ∧
        (regionGraph Q).connRel freePartition ωQ x b₁) ∧
      (∃ b₂ : {w : Site d // w ∈ Q}, b₂.1 ∈ innerBoundary Q ∧
        (regionGraph Q).connRel freePartition ωQ y b₂) ∧
      ¬ (regionGraph Q).connRel freePartition ωQ x y
    have hsum1_Q := (regionGraph Q).sum_fkProb_eq_one ζ_η hp0.le hp1.le hq0
    -- Tower law for `DevQ_reg` on `E_HQ`.
    have hDev_Q_tower : (regionGraph Q).fkEventProb ζ_η p q DevQ_reg =
        ∑ ηQ, (regionGraph Q).fkProb ζ_η p q ηQ *
          G_HQ.fkEventProb (extPartition (regionGraph Q) ζ_η E_HQ ηQ) p q
            (fun ω₀ => DevQ_reg (spliceCfg E_HQ ω₀ ηQ)) := by
      have hp : (regionGraph Q).fkEventProb ζ_η p q DevQ_reg =
          (regionGraph Q).fkExpect ζ_η p q (fun ωQ => if DevQ_reg ωQ then 1 else 0) := by
        unfold fkEventProb fkExpect; exact Finset.sum_congr rfl fun ωQ _ => by
          by_cases h : DevQ_reg ωQ <;> simp [h]
      rw [hp, fkExpect_tower_exterior (regionGraph Q) ζ_η E_HQ hp0 hp1 hq0]
      refine Finset.sum_congr rfl fun ηQ _ => congrArg ((regionGraph Q).fkProb ζ_η p q ηQ * ·) ?_
      dsimp only
      unfold fkExpect fkEventProb; exact Finset.sum_congr rfl fun ω₀ _ => by
        dsimp only
        by_cases h : DevQ_reg (spliceCfg E_HQ ω₀ ηQ)
        · rw [ite_eq_left h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_left h, mul_one]
        · rw [ite_eq_right h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_right h, mul_zero]
    -- Free lower bound on `Eev` for each `ηQ`.
    let eMapH : {e : {e : LatticeEdge d // e ∈ inducedEdges Q} // e ∈ E_HQ} ≃
        {e : LatticeEdge d // e ∈ inducedEdges H} :=
      { toFun := fun e => ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩
        invFun := fun e => ⟨⟨e.1, by
          rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hH_sub h1, h2⟩, hH_sub hd'⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
        left_inv := fun _ => by apply Subtype.ext; apply Subtype.ext; rfl
        right_inv := fun _ => by apply Subtype.ext; rfl }
    have hEev_ge : ∀ ηQ,
        connH ≤ G_HQ.fkEventProb (extPartition (regionGraph Q) ζ_η E_HQ ηQ) p q
          (fun ω₀ => G_HQ.connRel freePartition ω₀ x y) := by
      intro ηQ
      let Eev_H : Config {e : LatticeEdge d // e ∈ inducedEdges H} → Prop := fun ωH =>
        (regionGraph H).connRel freePartition ωH ⟨x.1, hxH⟩ ⟨y.1, hyH⟩
      have hconn_inc : IsIncreasing (fun ω₀ : Config {e : {e : LatticeEdge d // e ∈ inducedEdges Q} // e ∈ E_HQ} =>
          if G_HQ.connRel freePartition ω₀ x y then (1 : ℝ) else 0) := fun ω₁ ω₂ hle => by
        dsimp only
        by_cases h1 : G_HQ.connRel freePartition ω₁ x y
        · rw [ite_eq_left h1, ite_eq_left (connRel_mono_cfg G_HQ freePartition hle h1)]
        · rw [ite_eq_right h1]; split_ifs <;> norm_num
      have hmono := G_HQ.fk_mono (bot_le : freePartition ≤ extPartition (regionGraph Q) ζ_η E_HQ ηQ)
        hp0.le le_rfl hp1.le hq hconn_inc
      have hfree_eq : G_HQ.fkExpect freePartition p q
          (fun ω₀ => if G_HQ.connRel freePartition ω₀ x y then (1 : ℝ) else 0) = connH := by
        have heq_f : ∀ ω₀, G_HQ.connRel freePartition ω₀ x y ↔
            Eev_H (fun e => ω₀ (eMapH.symm e)) := by
          intro ω₀; constructor
          · intro hr
            let P (a b : {w : Site d // w ∈ Q}) : Prop :=
              ∀ (ha : a.1 ∈ H) (hb : b.1 ∈ H),
                (regionGraph H).connRel freePartition (fun e => ω₀ (eMapH.symm e)) ⟨a.1, ha⟩ ⟨b.1, hb⟩
            have hP : ∀ a b, G_HQ.connRel freePartition ω₀ a b → P a b := by
              intro a b h; induction h with
              | rel u v huv =>
                rcases huv with rfl | ⟨e, he, hend⟩
                · intro ha hb; exact Relation.EqvGen.refl _
                · intro ha hb
                  have hfe : (fun e' => ω₀ (eMapH.symm e')) (eMapH e) = true := by simpa using he
                  rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMapH e, hfe, Or.inl
                      ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Q} => z.1) h1),
                       Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Q} => z.1) h2)⟩⟩)
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMapH e, hfe, Or.inr
                      ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Q} => z.1) h1),
                       Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Q} => z.1) h2)⟩⟩)
              | refl _ => intro _ _; exact Relation.EqvGen.refl _
              | symm _ _ _ ih => intro ha hb; exact Relation.EqvGen.symm _ _ (ih hb ha)
              | trans a b c h1 h2 ih1 ih2 =>
                intro ha hc
                by_cases hb : b.1 ∈ H
                · exact Relation.EqvGen.trans _ _ _ (ih1 ha hb) (ih2 hb hc)
                · exfalso
                  have hno : ∀ p q : {w : Site d // w ∈ Q}, G_HQ.connRel freePartition ω₀ p q →
                      (p.1 ∈ H ↔ q.1 ∈ H) := by
                    intro p q hpq; induction hpq with
                    | rel u v huv =>
                      rcases huv with rfl | ⟨e, _, hend⟩
                      · exact Iff.rfl
                      · have hsH : ((regionGraph Q).src e.1).1 ∈ H :=
                          (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).2).1).1
                        have hdH : ((regionGraph Q).dst e.1).1 ∈ H :=
                          (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).2).2
                        rcases hend with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                        · rw [← h1', ← h2']; exact ⟨fun _ => hdH, fun _ => hsH⟩
                        · rw [← h1', ← h2']; exact ⟨fun _ => hsH, fun _ => hdH⟩
                    | refl _ => exact Iff.rfl
                    | symm _ _ _ ih => exact ih.symm
                    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
                  exact hb ((hno a b h1).mp ha)
            exact hP x y hr hxH hyH
          · intro hr
            have hlift_H : ∀ (a b : {w : Site d // w ∈ H}),
                (regionGraph H).connRel freePartition (fun e => ω₀ (eMapH.symm e)) a b →
                G_HQ.connRel freePartition ω₀ ⟨a.1, hH_sub a.2⟩ ⟨b.1, hH_sub b.2⟩ := by
              intro a b hab; induction hab with
              | rel u v huv =>
                rcases huv with rfl | ⟨e, he, hend⟩
                · exact Relation.EqvGen.refl _
                · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMapH.symm e, he, Or.inl
                      ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ H} => z.1) h1),
                       Subtype.ext (congrArg (fun z : {w : Site d // w ∈ H} => z.1) h2)⟩⟩)
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eMapH.symm e, he, Or.inr
                      ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ H} => z.1) h1),
                       Subtype.ext (congrArg (fun z : {w : Site d // w ∈ H} => z.1) h2)⟩⟩)
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
            exact hlift_H ⟨x.1, hxH⟩ ⟨y.1, hyH⟩ hr
        have hcongr : (fun ω₀ => if G_HQ.connRel freePartition ω₀ x y then (1 : ℝ) else 0) =
            (fun ω₀ => (fun ωH => if Eev_H ωH then (1 : ℝ) else 0) (fun e => ω₀ (eMapH.symm e))) :=
          funext fun ω₀ => by by_cases h : Eev_H (fun e => ω₀ (eMapH.symm e)) <;> simp [heq_f, h]
        rw [hcongr]
        -- Use `subEdgeGraph_ext_fkExpect_eq` with `ξ = ⊥` and `η = fun _ => false`.
        have hfac := subEdgeGraph_ext_fkExpect_eq (regionGraph Q) freePartition (regionGraph H) E_HQ
          (fun w => ⟨w.1, hH_sub w.2⟩) (fun _ _ hw => Subtype.ext (congrArg (fun z => z.1) hw))
          eMapH (fun e => Or.inl ⟨Subtype.ext rfl, Subtype.ext rfl⟩)
          (fun _ => false) (p := p) hq0 (fun ωH => if Eev_H ωH then 1 else 0)
        have hbot_ext : extPartition (regionGraph Q) freePartition E_HQ (fun _ => false) = freePartition := by
          ext a b; constructor
          · intro h; change (regionGraph Q).connRel freePartition (fun e => if e ∈ E_HQ then false else false) a b at h
            induction h with
            | rel u v huv => rcases huv with rfl | ⟨_, hf, _⟩; rfl; simp at hf
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
          · rintro rfl; exact Relation.EqvGen.refl _
        have hbot_comap : Setoid.comap (fun w : {w : Site d // w ∈ H} => (⟨w.1, hH_sub w.2⟩ : {w : Site d // w ∈ Q}))
            freePartition = freePartition := by
          ext a b; exact ⟨fun h => Subtype.ext (congrArg (fun z => z.1) h), fun h => by rw [h]⟩
        dsimp only at hfac
        rw [hbot_ext, hbot_comap] at hfac
        rw [hfac]
        dsimp only [connH]
        unfold fkExpect fkEventProb; exact Finset.sum_congr rfl fun ωH _ => by
          dsimp only; by_cases h : Eev_H ωH
          · rw [ite_eq_left h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_left h, mul_one]
          · rw [ite_eq_right h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_right h, mul_zero]
      have hprob_eq : G_HQ.fkEventProb (extPartition (regionGraph Q) ζ_η E_HQ ηQ) p q
          (fun ω₀ => G_HQ.connRel freePartition ω₀ x y) =
          G_HQ.fkExpect (extPartition (regionGraph Q) ζ_η E_HQ ηQ) p q
            (fun ω₀ => if G_HQ.connRel freePartition ω₀ x y then 1 else 0) := by
        unfold fkEventProb fkExpect; exact Finset.sum_congr rfl fun ω₀ _ => by
          by_cases h : G_HQ.connRel freePartition ω₀ x y <;> simp [h]
      rw [hprob_eq, ← hfree_eq]; exact hmono
    rw [hDev_Q_tower, Finset.mul_sum]
    calc ∑ ηQ, connH * ((regionGraph Q).fkProb ζ_η p q ηQ *
            G_HQ.fkEventProb (extPartition (regionGraph Q) ζ_η E_HQ ηQ) p q
              (fun ω₀ => DevQ_reg (spliceCfg E_HQ ω₀ ηQ)))
        ≤ ∑ ηQ, (regionGraph Q).fkProb ζ_η p q ηQ *
            ∑ e ∈ E_HQ, G_HQ.fkCov (extPartition (regionGraph Q) ζ_η E_HQ ηQ) p q
              (fun ω₀ => negBdyComp Q (spliceCfg E_HQ ω₀ ηQ))
              (fun ω₀ => if spliceCfg E_HQ ω₀ ηQ e = true then 1 else 0) := by
          refine Finset.sum_le_sum fun ηQ _ => ?_
          rw [← mul_assoc, mul_comm connH, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ ((regionGraph Q).fkProb_nonneg ζ_η hp0.le hp1.le hq0 ηQ)
          have h1 := mul_le_mul_of_nonneg_right (hEev_ge ηQ)
            (G_HQ.fkEventProb_nonneg (extPartition (regionGraph Q) ζ_η E_HQ ηQ) hp0.le hp1.le hq0
              (fun ω₀ => DevQ_reg (spliceCfg E_HQ ω₀ ηQ)))
          have h2 := fk_cov_bdyComp_ge hH_sub ζ_η hp0 hp1 hq x y hxH hyH ηQ
          dsimp only [DevQ_reg] at h1 ⊢
          calc connH * G_HQ.fkEventProb (extPartition (regionGraph Q) ζ_η E_HQ ηQ) p q
                  (fun ω₀ => (∃ b₁ : {w : Site d // w ∈ Q}, b₁.1 ∈ innerBoundary Q ∧
                      (regionGraph Q).connRel freePartition (spliceCfg E_HQ ω₀ ηQ) x b₁) ∧
                    (∃ b₂ : {w : Site d // w ∈ Q}, b₂.1 ∈ innerBoundary Q ∧
                      (regionGraph Q).connRel freePartition (spliceCfg E_HQ ω₀ ηQ) y b₂) ∧
                    ¬ (regionGraph Q).connRel freePartition (spliceCfg E_HQ ω₀ ηQ) x y)
              ≤ G_HQ.fkEventProb (extPartition (regionGraph Q) ζ_η E_HQ ηQ) p q
                  (fun ω₀ => G_HQ.connRel freePartition ω₀ x y) *
                G_HQ.fkEventProb (extPartition (regionGraph Q) ζ_η E_HQ ηQ) p q
                  (fun ω₀ => (∃ b₁ : {w : Site d // w ∈ Q}, b₁.1 ∈ innerBoundary Q ∧
                      (regionGraph Q).connRel freePartition (spliceCfg E_HQ ω₀ ηQ) x b₁) ∧
                    (∃ b₂ : {w : Site d // w ∈ Q}, b₂.1 ∈ innerBoundary Q ∧
                      (regionGraph Q).connRel freePartition (spliceCfg E_HQ ω₀ ηQ) y b₂) ∧
                    ¬ (regionGraph Q).connRel freePartition (spliceCfg E_HQ ω₀ ηQ) x y) := h1
            _ ≤ ∑ e : {e // e ∈ E_HQ}, G_HQ.fkCov (extPartition (regionGraph Q) ζ_η E_HQ ηQ) p q
                  (fun ω₀ => negBdyComp Q (spliceCfg E_HQ ω₀ ηQ))
                  (fun ω₀ => if ω₀ e = true then 1 else 0) := h2
            _ = ∑ e ∈ E_HQ, G_HQ.fkCov (extPartition (regionGraph Q) ζ_η E_HQ ηQ) p q
                  (fun ω₀ => negBdyComp Q (spliceCfg E_HQ ω₀ ηQ))
                  (fun ω₀ => if spliceCfg E_HQ ω₀ ηQ e = true then 1 else 0) := by
                rw [← Finset.sum_coe_sort E_HQ]
                refine Finset.sum_congr rfl fun e _ => ?_
                have hval : (fun ω₀ => if ω₀ e = true then (1 : ℝ) else 0) =
                    (fun ω₀ => if spliceCfg E_HQ ω₀ ηQ e.1 = true then 1 else 0) :=
                  funext fun ω₀ => by
                    have h : spliceCfg E_HQ ω₀ ηQ e.1 = ω₀ e := by
                      dsimp only [spliceCfg]; rw [dite_eq_left e.2]
                    exact congrArg (fun b : Bool => if b = true then (1 : ℝ) else 0) h.symm
                rw [hval]
      _ = ∑ e ∈ E_HQ, (regionGraph Q).fkExpect ζ_η p q (fun ηQ =>
            G_HQ.fkCov (extPartition (regionGraph Q) ζ_η E_HQ ηQ) p q
              (fun ω₀ => negBdyComp Q (spliceCfg E_HQ ω₀ ηQ))
              (fun ω₀ => if spliceCfg E_HQ ω₀ ηQ e = true then 1 else 0)) := by
          unfold fkExpect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ e ∈ E_HQ, (regionGraph Q).fkCov ζ_η p q (negBdyComp Q)
            (fun ωQ => if ωQ e = true then 1 else 0) :=
          Finset.sum_le_sum fun e _ =>
            fkCov_tower_le_inc (regionGraph Q) ζ_η E_HQ hp0 hp1 hq (negBdyComp Q)
              (fun ωQ => if ωQ e = true then 1 else 0) (negBdyComp_increasing Q)
              (fun ω₁ ω₂ hle => by
                dsimp only; by_cases h1 : ω₁ e = true
                · rw [ite_eq_left h1, ite_eq_left (hle e h1)]
                · rw [ite_eq_right h1]; by_cases h2 : ω₂ e = true
                  · rw [ite_eq_left h2]; norm_num
                  · rw [ite_eq_right h2])
  -- Step 3: Average over `η` on `torusGraph d M`.
  rw [hDev_tower]; unfold fkExpect; rw [Finset.mul_sum]
  calc ∑ η, connH * (G.fkProb freePartition p q η * _)
      ≤ ∑ η, G.fkProb freePartition p q η *
          ∑ e ∈ E_HQ, (regionGraph Q).fkCov
            (Setoid.comap (boxToTorus hQM) (extPartition G freePartition E_Q η)) p q
            (negBdyComp Q) (fun ωQ => if ωQ e = true then 1 else 0) := by
        refine Finset.sum_le_sum fun η _ => ?_
        rw [← mul_assoc, mul_comm connH, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hper_η η) (G.fkProb_nonneg freePartition hp0.le hp1.le hq0 η)
    _ = ∑ e ∈ E_HQ, G.fkExpect freePartition p q (fun η =>
          G_Q.fkCov (extPartition G freePartition E_Q η) p q
            (fun ω₀ => fQ (spliceCfg E_Q ω₀ η))
            (fun ω₀ => if spliceCfg E_Q ω₀ η (edgeToTorus hQM e) = true then 1 else 0)) := by
        unfold fkExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun η _ => ?_
        congr 1
        have hfac := subEdgeGraph_ext_fkCov_eq G freePartition (regionGraph Q) E_Q
          (boxToTorus hQM) (boxToTorus_injective hQM) eMapQ
          (fun e' => Or.inl (by
            have he' := edgeToTorus_endpoints hQM (eMapQ e')
            have hinv : edgeToTorus hQM (eMapQ e') = e'.1 :=
              congrArg Subtype.val (eMapQ.symm_apply_apply e')
            rwa [hinv] at he'))
          η (p := p) hq0 (negBdyComp Q) (fun ωQ => if ωQ e = true then 1 else 0)
        dsimp only at hfac
        rw [← hfac]
        congr 1
        · funext ω₀; dsimp only [fQ, torusRestrictBox]
          congr 1; funext e'
          have hm : edgeToTorus hQM e' ∈ E_Q := (eMapQ.symm e').2
          have hv : spliceCfg E_Q ω₀ η (edgeToTorus hQM e') = ω₀ (eMapQ.symm e') := by
            dsimp only [spliceCfg]; rw [dite_eq_left hm]; rfl
          exact hv.symm
        · funext ω₀
          have hm : edgeToTorus hQM e ∈ E_Q := (eMapQ.symm e).2
          have hv : spliceCfg E_Q ω₀ η (edgeToTorus hQM e) = ω₀ (eMapQ.symm e) := by
            dsimp only [spliceCfg]; rw [dite_eq_left hm]; rfl
          exact congrArg (fun b : Bool => if b = true then (1 : ℝ) else 0) hv.symm
    _ ≤ ∑ e ∈ E_HQ, G.fkCov freePartition p q fQ (fun ω => if ω (edgeToTorus hQM e) = true then 1 else 0) := by
        refine Finset.sum_le_sum fun e he => hcov_Q (edgeToTorus hQM e) ?_
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨e.1, (Finset.mem_filter.mp he).2⟩, rfl⟩⟩
    _ = ∑ f ∈ E_H, G.fkCov freePartition p q fQ (fun ω => if ω f = true then 1 else 0) := by
        refine Finset.sum_bij (fun e _ => edgeToTorus hQM e)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨e.1, (Finset.mem_filter.mp he).2⟩, rfl⟩⟩)
          (fun _ _ _ _ h => edgeToTorus_injective hQM h)
          (fun f hf => by
            obtain ⟨e, he⟩ := (Finset.mem_filter.mp hf).2
            have heQ : e.1 ∈ inducedEdges Q := by
              rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
              rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hH_sub h1, h2⟩, hH_sub hd'⟩
            exact ⟨⟨e.1, heQ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, he⟩)
          (fun _ _ => rfl)

/-! ### 3. Integrated Two-Arm Bound on `torusGraph d M` and Buffered Boxes -/

set_option maxHeartbeats 800000 in
/-- **§2 Lemma `local` (integrated two-arm bound on the torus)**:
On any compact `[p_a, p_b] ⊂ (pc d q, 1)` (`d ≥ 1`, `q ≥ 1`), there exists `C_U > 0` such that
for ALL `1 ≤ k ≤ n < M`,
  `∫ t in p_a..p_b, φ_{𝕋_M, t, q}(U(k, n)) ≤ C_U * k^(3 * d^2) / n`. -/
theorem fk_torus_integrated_U_bound {d : ℕ} (hd : 0 < d) {q p_a p_b : ℝ}
    (hq : 1 ≤ q) (hpc_lt : pc d q < p_a) (hpab : p_a ≤ p_b) (hpb1 : p_b < 1) :
    ∃ C_U : ℝ, 0 < C_U ∧ ∀ (k n M : ℕ), 1 ≤ k → k ≤ n → ∀ (hnM : n < M),
      (∫ t in p_a..p_b, (torusGraph d M).fkEventProb freePartition t q
        (torus_eventU (k := k) (le_of_lt hnM))) ≤
      C_U * ((k : ℝ) ^ (3 * d ^ 2)) / (n : ℝ) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hpa0 : 0 < p_a := lt_of_le_of_lt (show 0 ≤ pc d q from Real.sInf_nonneg fun _ hp => hp.1.1) hpc_lt
  obtain ⟨C_R, hCR, c_conn, hc_pos, hconn_lb⟩ := free_box_conn_lower hd hq hpc_lt hpab hpb1
  let C_U : ℝ := max ((p_b - p_a + 1) * (12 * (C_R : ℝ) + 12))
    (((3 : ℝ) ^ (2 * d) * (3 * (C_R : ℝ)) ^ d * (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1))) /
      (4 * c_conn) * (6 : ℝ))
  refine ⟨C_U, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro k n M hk hkn hnM
  have hM : n ≤ M := le_of_lt hnM
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hk hkn)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_le_3d2 : d ≤ 3 * d ^ 2 := by nlinarith
  have hk_pow_le : (k : ℝ) ^ d ≤ (k : ℝ) ^ (3 * d ^ 2) :=
    pow_le_pow_right₀ hk_ge1 hd_le_3d2
  let R : ℕ := C_R * k ^ d
  have hR_ge1 : 1 ≤ R := Nat.mul_pos hCR (Nat.pow_pos hk)
  have hsub_Ioo : Set.uIcc p_a p_b ⊆ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hpab]
    exact fun t ht => ⟨lt_of_lt_of_le hpa0 ht.1, lt_of_le_of_lt ht.2 hpb1⟩
  have hU_cont : ContinuousOn (fun t => (torusGraph d M).fkEventProb freePartition t q
      (torus_eventU (k := k) hM)) (Set.uIcc p_a p_b) := by
    have heq : (fun t => (torusGraph d M).fkEventProb freePartition t q (torus_eventU (k := k) hM)) =
        (fun t => (torusGraph d M).fkExpect freePartition t q
          (fun ω => if torus_eventU (k := k) hM ω then 1 else 0)) := by
      funext t; unfold fkEventProb fkExpect
      exact Finset.sum_congr rfl fun ω _ => by
        by_cases h : torus_eventU (k := k) hM ω <;> simp [h]
    rw [heq]; exact ((torusGraph d M).continuousOn_fkExpect freePartition hq0 _).mono hsub_Ioo
  by_cases hsmall : n < 12 * R + 12
  · -- Trivial regime `n < 12R + 12`.
    have hint_le : (∫ t in p_a..p_b, (torusGraph d M).fkEventProb freePartition t q
        (torus_eventU (k := k) hM)) ≤ p_b - p_a := by
      calc _ ≤ ∫ _t in p_a..p_b, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hpab hU_cont.intervalIntegrable intervalIntegrable_const
              fun t ht => (torusGraph d M).fkEventProb_le_one freePartition
                (hpa0.le.trans ht.1) (ht.2.trans hpb1.le) hq0 _
        _ = p_b - p_a := by simp
    have hn_le : (n : ℝ) ≤ (12 * (C_R : ℝ) + 12) * (k : ℝ) ^ d := by
      have h1 : (n : ℝ) ≤ 12 * ((C_R : ℝ) * (k : ℝ) ^ d) + 12 := by exact_mod_cast hsmall.le
      have h2 : (1 : ℝ) ≤ (k : ℝ) ^ d := one_le_pow₀ hk_ge1
      nlinarith
    calc _ ≤ p_b - p_a := hint_le
      _ ≤ (p_b - p_a + 1) * ((12 * (C_R : ℝ) + 12) * (k : ℝ) ^ d) / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos]; nlinarith
      _ = ((p_b - p_a + 1) * (12 * (C_R : ℝ) + 12)) * (k : ℝ) ^ d / (n : ℝ) := by ring
      _ ≤ C_U * (k : ℝ) ^ (3 * d ^ 2) / (n : ℝ) := by
          gcongr
          exact le_max_left _ _
  · -- Main regime `12R + 12 ≤ n`.
    push Not at hsmall
    let Q_rad : ℕ := n / 3
    have hQ_ge : 4 * R + 4 ≤ Q_rad := by omega
    have hQM : Q_rad ≤ M := by omega
    have hQ_pos : 1 ≤ Q_rad := by omega
    let Q := Box d Q_rad
    let Z_set := Box d (Q_rad / 2)
    have h2R_le_Q : Q_rad / 2 + R ≤ Q_rad := by omega
    have hk_le_R : k ≤ R :=
      (Nat.le_self_pow (Nat.ne_of_gt hd) k).trans (Nat.le_mul_of_pos_left _ hCR)
    -- Pointwise covariance inequality for every `t ∈ [p_a, p_b]`.
    have hpt_bound : ∀ t ∈ Set.Icc p_a p_b,
        (Z_set.card : ℝ) * (c_conn / (k : ℝ) ^ (2 * d * (d - 1))) *
          (torusGraph d M).fkEventProb freePartition t q (torus_eventU (k := k) hM) ≤
        ((Box d k).card : ℝ) ^ 2 * ((Box d R).card : ℝ) *
          ∑ f : TorusSite d M × Fin d,
            (torusGraph d M).fkCov freePartition t q (fun ω => negBdyComp Q (torusRestrictBox hQM ω))
              (fun ω => if ω f = true then 1 else 0) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hpa0 ht.1
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hpb1
      let G := torusGraph d M
      let fQ : Config (TorusSite d M × Fin d) → ℝ := fun ω => negBdyComp Q (torusRestrictBox hQM ω)
      let inHz (z : Site d) (f : TorusSite d M × Fin d) : Prop :=
        ∃ e : {e : LatticeEdge d // e ∈ inducedEdges Q},
          e.1 ∈ inducedEdges (translateRegion z (Box d R)) ∧ edgeToTorus hQM e = f
      -- For each `z ∈ Z_set`, translate `torus_eventU` to `z`, union-bound over `x, y ∈ z + B_k`.
      have hper_z : ∀ z ∈ Z_set,
          (c_conn / (k : ℝ) ^ (2 * d * (d - 1))) *
            G.fkEventProb freePartition t q (torus_eventU (k := k) hM) ≤
          ((Box d k).card : ℝ) ^ 2 *
            ∑ f ∈ Finset.univ.filter (inHz z),
              G.fkCov freePartition t q fQ (fun ω => if ω f = true then 1 else 0) := by
        intro z hz
        have hH_sub : translateRegion z (Box d R) ⊆ Q := fun w hw => by
          rw [mem_translateRegion_iff] at hw; refine mem_Box_iff.mpr fun j => ?_
          have hjz := mem_Box_iff.mp hz j
          have hjw := mem_Box_iff.mp hw j
          simp only [Pi.sub_apply] at hjw
          omega
        -- Define `DevQ x y` on `G`.
        let DevQ (x y : {w : Site d // w ∈ Q}) (ω : Config (TorusSite d M × Fin d)) : Prop :=
          (∃ b₁ : {w : Site d // w ∈ Q}, b₁.1 ∈ innerBoundary Q ∧
            (regionGraph Q).connRel freePartition (torusRestrictBox hQM ω) x b₁) ∧
          (∃ b₂ : {w : Site d // w ∈ Q}, b₂.1 ∈ innerBoundary Q ∧
            (regionGraph Q).connRel freePartition (torusRestrictBox hQM ω) y b₂) ∧
          ¬ (regionGraph Q).connRel freePartition (torusRestrictBox hQM ω) x y
        have hz_neg : -z ∈ Z_set := mem_Box_iff.mpr fun j => by
          have := mem_Box_iff.mp hz j; simp only [Pi.neg_apply]; omega
        let Bkz := translateRegion z (Box d k)
        have hBkz_sub : Bkz ⊆ Q := fun w hw => hH_sub (by
          rw [mem_translateRegion_iff] at hw ⊢; exact Box_subset_Box_lat hk_le_R hw)
        let zT_sh : TorusSite d M := fun j =>
          ⟨((-z j + (2 * M + 1 : ℤ)) % (2 * M + 1 : ℤ)).toNat, by
            have := Int.emod_lt_of_pos (-z j + (2 * M + 1 : ℤ)) (by omega : (0 : ℤ) < 2 * M + 1)
            have := Int.emod_nonneg (-z j + (2 * M + 1 : ℤ)) (by omega : (2 * M + 1 : ℤ) ≠ 0)
            omega⟩
        have hk_le_Q2 : k ≤ Q_rad / 2 := by omega
        -- Verify `torus_eventU_at hM zT_sh ω → ∃ x ∈ Bkz, ∃ y ∈ Bkz, DevQ x y ω`.
        have hU_imp_Dev : ∀ ω, torus_eventU_at (k := k) hM zT_sh ω →
            ∃ x : {w : Site d // w ∈ Q}, x.1 ∈ Bkz ∧
              ∃ y : {w : Site d // w ∈ Q}, y.1 ∈ Bkz ∧ DevQ x y ω := by
          intro ω hU
          obtain ⟨x0, y0, hx0k, hy0k, ⟨b₁, hb₁, hcb₁⟩, ⟨b₂, hb₂, hcb₂⟩, hneq⟩ := hU
          have hx0_in : x0.1 ∈ Box d (Q_rad / 2) := by
            rw [mem_translateRegion_iff] at hx0k; exact Box_subset_Box_lat hk_le_Q2 (by simpa using hx0k)
          have hy0_in : y0.1 ∈ Box d (Q_rad / 2) := by
            rw [mem_translateRegion_iff] at hy0k; exact Box_subset_Box_lat hk_le_Q2 (by simpa using hy0k)
          let Qz_sub := translateRegion (-z) Q
          have hQz_in_Bn : Qz_sub ⊆ Box d n := fun w hw => by
            rw [mem_translateRegion_iff] at hw; refine mem_Box_iff.mpr fun j => ?_
            have hjz := mem_Box_iff.mp hz j
            have hjw := mem_Box_iff.mp hw j
            simp only [Pi.sub_apply, Pi.neg_apply] at hjw; omega
          have hQ2_in_Qz : Box d (Q_rad / 2) ⊆ Qz_sub := fun w hw => by
            rw [mem_translateRegion_iff]; refine mem_Box_iff.mpr fun j => ?_
            have hjz := mem_Box_iff.mp hz j
            have hjw := mem_Box_iff.mp hw j
            simp only [Pi.sub_apply, Pi.neg_apply]; omega
          have hbd_Qz : ∀ w : Site d, w ∈ Qz_sub → w ∈ innerBoundary (Box d n) → w ∈ innerBoundary Qz_sub := by
            intro w hw hwb
            exfalso
            rw [mem_innerBoundary_Box_iff] at hwb
            rw [mem_translateRegion_iff] at hw
            obtain ⟨_, j, hj | hj⟩ := hwb
            · have hjz := mem_Box_iff.mp hz j
              have hjw := mem_Box_iff.mp hw j
              simp only [Pi.sub_apply, Pi.neg_apply] at hjw; omega
            · have hjz := mem_Box_iff.mp hz j
              have hjw := mem_Box_iff.mp hw j
              simp only [Pi.sub_apply, Pi.neg_apply] at hjw; omega
          -- Restrict arms to `Qz_sub`.
          have hsub_tr : translateRegion (0 : Site d) (Box d n) = Box d n := by
            ext w; simp [mem_translateRegion_iff]
          let resBn : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d n)} :=
            torusRestrictBox hM ((torusShiftIso d M zT_sh).pushCfg ω)
          let resQz : Config {e : LatticeEdge d // e ∈ inducedEdges Qz_sub} := fun e =>
            resBn ⟨e.1, by
              rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
              rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hQz_in_Bn h1, h2⟩, hQz_in_Bn hd'⟩⟩
          -- Use `arm_restrict_to_subbox` on `Qz_sub ⊆ Box d n`.
          have hmem_tr : ∀ {w : Site d}, w ∈ translateRegion (0 : Site d) (Box d n) → w ∈ Box d n :=
            fun hw => by rw [← hsub_tr]; exact hw
          have hcb₁_Bn : (regionGraph (Box d n)).connRel freePartition resBn
              ⟨x0.1, hQz_in_Bn (hQ2_in_Qz hx0_in)⟩ ⟨b₁.1, hmem_tr b₁.2⟩ := by
            have : ∀ u v, (regionGraph (translateRegion (0 : Site d) (Box d n))).connRel freePartition
                (fun e => resBn ⟨e.1, by simpa [hsub_tr] using e.2⟩) u v →
                (regionGraph (Box d n)).connRel freePartition resBn
                  ⟨u.1, hmem_tr u.2⟩ ⟨v.1, hmem_tr v.2⟩ := by
              intro u v hr; induction hr with
              | rel a b hab =>
                rcases hab with rfl | ⟨e, he, hend⟩
                · exact Relation.EqvGen.refl _
                · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, by simpa [hsub_tr] using e.2⟩, he,
                      Or.inl ⟨Subtype.ext (congrArg (fun z => z.1) h1), Subtype.ext (congrArg (fun z => z.1) h2)⟩⟩)
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, by simpa [hsub_tr] using e.2⟩, he,
                      Or.inr ⟨Subtype.ext (congrArg (fun z => z.1) h1), Subtype.ext (congrArg (fun z => z.1) h2)⟩⟩)
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
            exact this x0 b₁ hcb₁
          have hcb₂_Bn : (regionGraph (Box d n)).connRel freePartition resBn
              ⟨y0.1, hQz_in_Bn (hQ2_in_Qz hy0_in)⟩ ⟨b₂.1, hmem_tr b₂.2⟩ := by
            have : ∀ u v, (regionGraph (translateRegion (0 : Site d) (Box d n))).connRel freePartition
                (fun e => resBn ⟨e.1, by simpa [hsub_tr] using e.2⟩) u v →
                (regionGraph (Box d n)).connRel freePartition resBn
                  ⟨u.1, hmem_tr u.2⟩ ⟨v.1, hmem_tr v.2⟩ := by
              intro u v hr; induction hr with
              | rel a b hab =>
                rcases hab with rfl | ⟨e, he, hend⟩
                · exact Relation.EqvGen.refl _
                · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, by simpa [hsub_tr] using e.2⟩, he,
                      Or.inl ⟨Subtype.ext (congrArg (fun z => z.1) h1), Subtype.ext (congrArg (fun z => z.1) h2)⟩⟩)
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, by simpa [hsub_tr] using e.2⟩, he,
                      Or.inr ⟨Subtype.ext (congrArg (fun z => z.1) h1), Subtype.ext (congrArg (fun z => z.1) h2)⟩⟩)
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
            exact this y0 b₂ hcb₂
          have hneq_Qz : ¬ (regionGraph Qz_sub).connRel freePartition resQz
              ⟨x0.1, hQ2_in_Qz hx0_in⟩ ⟨y0.1, hQ2_in_Qz hy0_in⟩ := by
            intro hcr
            have hl := connRel_lift_region hQz_in_Bn resBn hcr
            have : ∀ u v, (regionGraph (Box d n)).connRel freePartition resBn u v →
                (regionGraph (translateRegion (0 : Site d) (Box d n))).connRel freePartition
                  (fun e => resBn ⟨e.1, by simpa [hsub_tr] using e.2⟩)
                  ⟨u.1, by rw [hsub_tr]; exact u.2⟩ ⟨v.1, by rw [hsub_tr]; exact v.2⟩ := by
              intro u v hr; induction hr with
              | rel a b hab =>
                rcases hab with rfl | ⟨e, he, hend⟩
                · exact Relation.EqvGen.refl _
                · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, by simpa [hsub_tr] using e.2⟩, he,
                      Or.inl ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d n} => z.1) h1),
                              Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d n} => z.1) h2)⟩⟩)
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, by simpa [hsub_tr] using e.2⟩, he,
                      Or.inr ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d n} => z.1) h1),
                              Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d n} => z.1) h2)⟩⟩)
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
            exact hneq (this _ _ hl)
          have h_arm1 := arm_restrict_to_subbox hQz_in_Bn (hQ2_in_Qz hx0_in) hbd_Qz resBn
            ⟨⟨b₁.1, hmem_tr b₁.2⟩, by have h := hb₁; rw [innerBoundary_translateRegion, mem_translateRegion_iff] at h; simpa using h, hcb₁_Bn⟩
          have h_arm2 := arm_restrict_to_subbox hQz_in_Bn (hQ2_in_Qz hy0_in) hbd_Qz resBn
            ⟨⟨b₂.1, hmem_tr b₂.2⟩, by have h := hb₂; rw [innerBoundary_translateRegion, mem_translateRegion_iff] at h; simpa using h, hcb₂_Bn⟩
          -- Now translate `Qz_sub = translateRegion (-z) Q` by `+z` to `Q`!
          have hshift_edge : ∀ e : {e : LatticeEdge d // e ∈ inducedEdges Qz_sub},
              resQz e = torusRestrictBox hQM ω ⟨(e.1.1 + z, e.1.2), by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
                rw [mem_translateRegion_iff] at h1 hd'
                refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simpa using h1, h2⟩, ?_⟩
                have hst : stepPos (e.1.1 + z) e.1.2 = stepPos e.1.1 e.1.2 + z := by
                  funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2
                  · subst hj; simp; ring
                  · simp [Function.update_of_ne hj]
                rw [hst]; simpa using hd'⟩ := by
            intro e
            have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1
            rw [mem_translateRegion_iff] at h1
            have hmemQ : e.1.1 + z ∈ Q := by simpa using h1
            have hmemBn : e.1.1 ∈ Box d n := hQz_in_Bn (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1
            dsimp only [resQz, resBn, torusRestrictBox, FinGraphIso.pushCfg]
            congr 1; apply Prod.ext
            · funext j; apply Fin.ext
              have hj1 := mem_Box_iff.mp hmemBn j
              have hjz := mem_Box_iff.mp hz j
              have hjQ := mem_Box_iff.mp hmemQ j
              simp only [Pi.add_apply] at hjQ ⊢
              change ((e.1.1 j + (M : ℤ)).toNat +
                (2 * M + 1 - ((-z j + (2 * M + 1 : ℤ)) % (2 * M + 1 : ℤ)).toNat)) % (2 * M + 1) =
                (e.1.1 j + z j + (M : ℤ)).toNat
              have hmod_z : ((-z j + (2 * M + 1 : ℤ)) % (2 * M + 1 : ℤ)).toNat =
                  if 0 < -z j then (-z j).toNat else if z j = 0 then 0 else (2 * M + 1 - (z j).toNat) := by
                split_ifs with h1 h2
                · rw [show -z j + (2 * M + 1 : ℤ) = (-z j) + (2 * M + 1) * 1 by ring,
                    Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
                · rw [h2]; simp
                · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
              rw [hmod_z]
              split_ifs with h1 h2
              · have hle : (-z j).toNat ≤ (e.1.1 j + (M : ℤ)).toNat := by omega
                have heq : (e.1.1 j + (M : ℤ)).toNat + (2 * M + 1 - (-z j).toNat) =
                    (e.1.1 j + z j + (M : ℤ)).toNat + (2 * M + 1) := by omega
                rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · rw [h2]; simp only [add_zero, tsub_zero, Nat.add_mod_right]
                rw [Nat.mod_eq_of_lt (by omega)]
              · have heq : (e.1.1 j + (M : ℤ)).toNat + (2 * M + 1 - (2 * M + 1 - (z j).toNat)) =
                    (e.1.1 j + z j + (M : ℤ)).toNat := by omega
                rw [heq, Nat.mod_eq_of_lt (by omega)]
            · rfl
          have htr_rel : ∀ (u v : {w : Site d // w ∈ Qz_sub}),
              (regionGraph Qz_sub).connRel freePartition resQz u v ↔
              (regionGraph Q).connRel freePartition (torusRestrictBox hQM ω)
                ⟨u.1 + z, by have := u.2; rw [mem_translateRegion_iff] at this; simpa using this⟩
                ⟨v.1 + z, by have := v.2; rw [mem_translateRegion_iff] at this; simpa using this⟩ := by
            intro u v; constructor
            · intro hr; induction hr with
              | rel a b hab =>
                rcases hab with rfl | ⟨e, he, hend⟩
                · exact Relation.EqvGen.refl _
                · have hfe : torusRestrictBox hQM ω ⟨(e.1.1 + z, e.1.2), by
                    rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                    rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
                    rw [mem_translateRegion_iff] at h1 hd'
                    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simpa using h1, h2⟩, ?_⟩
                    have hst : stepPos (e.1.1 + z) e.1.2 = stepPos e.1.1 e.1.2 + z := by
                      funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2
                      · subst hj; simp; ring
                      · simp [Function.update_of_ne hj]
                    rw [hst]; simpa using hd'⟩ = true := by rwa [← hshift_edge e]
                  rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 + z, e.1.2), _⟩, hfe, Or.inl ⟨?_, ?_⟩⟩)
                    · exact Subtype.ext (by
                        have := congrArg (fun w : {w : Site d // w ∈ Qz_sub} => w.1) h1
                        change e.1.1 = a.1 at this; change e.1.1 + z = a.1 + z; rw [this])
                    · exact Subtype.ext (by
                        change stepPos (e.1.1 + z) e.1.2 = b.1 + z
                        have := congrArg (fun w : {w : Site d // w ∈ Qz_sub} => w.1) h2
                        change stepPos e.1.1 e.1.2 = b.1 at this
                        rw [← this]; funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2
                        · subst hj; simp; ring
                        · simp [Function.update_of_ne hj])
                  · refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 + z, e.1.2), _⟩, hfe, Or.inr ⟨?_, ?_⟩⟩)
                    · exact Subtype.ext (by
                        have := congrArg (fun w : {w : Site d // w ∈ Qz_sub} => w.1) h1
                        change e.1.1 = b.1 at this; change e.1.1 + z = b.1 + z; rw [this])
                    · exact Subtype.ext (by
                        change stepPos (e.1.1 + z) e.1.2 = a.1 + z
                        have := congrArg (fun w : {w : Site d // w ∈ Qz_sub} => w.1) h2
                        change stepPos e.1.1 e.1.2 = a.1 at this
                        rw [← this]; funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2
                        · subst hj; simp; ring
                        · simp [Function.update_of_ne hj])
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
            · intro hr
              let P (a b : {w : Site d // w ∈ Q}) : Prop :=
                (regionGraph Qz_sub).connRel freePartition resQz
                  ⟨a.1 - z, by rw [mem_translateRegion_iff]; simpa using a.2⟩
                  ⟨b.1 - z, by rw [mem_translateRegion_iff]; simpa using b.2⟩
              have hP : ∀ a b, (regionGraph Q).connRel freePartition (torusRestrictBox hQM ω) a b → P a b := by
                intro a b h; induction h with
                | rel a b hab =>
                  rcases hab with rfl | ⟨e, he, hend⟩
                  · exact Relation.EqvGen.refl _
                  · have heQz : ((e.1.1 - z, e.1.2) : LatticeEdge d) ∈ inducedEdges Qz_sub := by
                      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                      rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
                      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                        ⟨by rw [mem_translateRegion_iff]; simpa using h1, h2⟩, ?_⟩
                      rw [mem_translateRegion_iff]
                      have hst : stepPos (e.1.1 - z) e.1.2 - (-z) = stepPos e.1.1 e.1.2 := by
                        funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2
                        · subst hj; simp; ring
                        · simp [Function.update_of_ne hj]
                      rw [hst]; exact hd'
                    have hfe : resQz ⟨(e.1.1 - z, e.1.2), heQz⟩ = true := by
                      rw [hshift_edge ⟨(e.1.1 - z, e.1.2), heQz⟩]
                      convert he using 2; exact Subtype.ext (Prod.ext (by simp) rfl)
                    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 - z, e.1.2), heQz⟩, hfe, Or.inl ⟨?_, ?_⟩⟩)
                      · exact Subtype.ext (by
                          have := congrArg (fun w : {w : Site d // w ∈ Q} => w.1) h1
                          change e.1.1 = a.1 at this; change e.1.1 - z = a.1 - z; rw [this])
                      · exact Subtype.ext (by
                          change stepPos (e.1.1 - z) e.1.2 = b.1 - z
                          have := congrArg (fun w : {w : Site d // w ∈ Q} => w.1) h2
                          change stepPos e.1.1 e.1.2 = b.1 at this
                          rw [← this]; funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2
                          · subst hj; simp; ring
                          · simp [Function.update_of_ne hj])
                    · refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 - z, e.1.2), heQz⟩, hfe, Or.inr ⟨?_, ?_⟩⟩)
                      · exact Subtype.ext (by
                          have := congrArg (fun w : {w : Site d // w ∈ Q} => w.1) h1
                          change e.1.1 = b.1 at this; change e.1.1 - z = b.1 - z; rw [this])
                      · exact Subtype.ext (by
                          change stepPos (e.1.1 - z) e.1.2 = a.1 - z
                          have := congrArg (fun w : {w : Site d // w ∈ Q} => w.1) h2
                          change stepPos e.1.1 e.1.2 = a.1 at this
                          rw [← this]; funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2
                          · subst hj; simp; ring
                          · simp [Function.update_of_ne hj])
                | refl _ => exact Relation.EqvGen.refl _
                | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
              have := hP _ _ hr
              convert this using 1 <;> exact Subtype.ext (by simp)
          obtain ⟨q₁, hq₁b, hq₁c⟩ := h_arm1
          obtain ⟨q₂, hq₂b, hq₂c⟩ := h_arm2
          have hmem_x : x0.1 + z ∈ Bkz := by
            rw [mem_translateRegion_iff] at hx0k ⊢; simpa using hx0k
          have hmem_y : y0.1 + z ∈ Bkz := by
            rw [mem_translateRegion_iff] at hy0k ⊢; simpa using hy0k
          refine ⟨⟨x0.1 + z, hBkz_sub hmem_x⟩, hmem_x, ⟨y0.1 + z, hBkz_sub hmem_y⟩, hmem_y,
            ⟨⟨q₁.1 + z, by have := q₁.2; rw [mem_translateRegion_iff] at this; simpa using this⟩,
              by rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hq₁b; simpa using hq₁b,
              (htr_rel _ q₁).mp hq₁c⟩,
            ⟨⟨q₂.1 + z, by have := q₂.2; rw [mem_translateRegion_iff] at this; simpa using this⟩,
              by rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hq₂b; simpa using hq₂b,
              (htr_rel _ q₂).mp hq₂c⟩,
            fun hcr => hneq_Qz ((htr_rel _ _).mpr hcr)⟩
        -- Union bound over `x, y ∈ Bkz`.
        have hBkz_card : Bkz.card = (Box d k).card := by
          unfold Bkz translateRegion
          exact Finset.card_image_of_injective _ (fun a b h => by simpa using h)
        have hunion : G.fkEventProb freePartition t q (torus_eventU_at (k := k) hM zT_sh) ≤
            ∑ x ∈ Bkz.attach, ∑ y ∈ Bkz.attach,
              G.fkEventProb freePartition t q (DevQ ⟨x.1, hBkz_sub x.2⟩ ⟨y.1, hBkz_sub y.2⟩) := by
          have hsub : ∀ ω, torus_eventU_at (k := k) hM zT_sh ω →
              ∃ x ∈ Bkz.attach, ∃ y ∈ Bkz.attach, DevQ ⟨x.1, hBkz_sub x.2⟩ ⟨y.1, hBkz_sub y.2⟩ ω := by
            intro ω hU; obtain ⟨x, hx, y, hy, hD⟩ := hU_imp_Dev ω hU
            exact ⟨⟨x.1, hx⟩, Finset.mem_attach _ _, ⟨y.1, hy⟩, Finset.mem_attach _ _, hD⟩
          unfold fkEventProb
          calc ∑ ω, @ite ℝ (torus_eventU_at (k := k) hM zT_sh ω) (Classical.propDecidable _) (G.fkProb freePartition t q ω) 0
              ≤ ∑ ω, ∑ x ∈ Bkz.attach, ∑ y ∈ Bkz.attach,
                  @ite ℝ (DevQ ⟨x.1, hBkz_sub x.2⟩ ⟨y.1, hBkz_sub y.2⟩ ω) (Classical.propDecidable _)
                    (G.fkProb freePartition t q ω) 0 := by
                refine Finset.sum_le_sum fun ω _ => ?_
                have hp_nn : 0 ≤ G.fkProb freePartition t q ω := G.fkProb_nonneg freePartition ht0.le ht1.le hq0 ω
                have hite_nn : ∀ P : Prop, 0 ≤ @ite ℝ P (Classical.propDecidable _) (G.fkProb freePartition t q ω) 0 :=
                  fun P => by
                    by_cases hP : P
                    · rw [ite_eq_left hP]; exact hp_nn
                    · rw [ite_eq_right hP]
                by_cases hU : torus_eventU_at (k := k) hM zT_sh ω
                · rw [ite_eq_left hU]
                  obtain ⟨x₀, hx₀, y₀, hy₀, hD₀⟩ := hsub ω hU
                  calc G.fkProb freePartition t q ω
                      = @ite ℝ (DevQ ⟨x₀.1, hBkz_sub x₀.2⟩ ⟨y₀.1, hBkz_sub y₀.2⟩ ω) (Classical.propDecidable _)
                          (G.fkProb freePartition t q ω) 0 := (ite_eq_left hD₀).symm
                    _ ≤ ∑ y ∈ Bkz.attach, @ite ℝ (DevQ ⟨x₀.1, hBkz_sub x₀.2⟩ ⟨y.1, hBkz_sub y.2⟩ ω)
                          (Classical.propDecidable _) (G.fkProb freePartition t q ω) 0 :=
                        Finset.single_le_sum (fun _ _ => hite_nn _) hy₀
                    _ ≤ _ := Finset.single_le_sum
                        (fun _ _ => Finset.sum_nonneg fun _ _ => hite_nn _) hx₀
                · rw [ite_eq_right hU]
                  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hite_nn _
            _ = ∑ x ∈ Bkz.attach, ∑ y ∈ Bkz.attach, ∑ ω,
                  @ite ℝ (DevQ ⟨x.1, hBkz_sub x.2⟩ ⟨y.1, hBkz_sub y.2⟩ ω) (Classical.propDecidable _)
                    (G.fkProb freePartition t q ω) 0 := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        -- Translate `free_box_conn_lower` to `translateRegion z (Box d R)`.
        have hconn_z : ∀ (x y : {w : Site d // w ∈ Bkz}),
            c_conn / (k : ℝ) ^ (2 * d * (d - 1)) ≤
            (regionGraph (translateRegion z (Box d R))).fkEventProb freePartition t q
              (fun ω => (regionGraph (translateRegion z (Box d R))).connRel freePartition ω
                ⟨x.1, by rw [mem_translateRegion_iff]; exact Box_subset_Box_lat hk_le_R (by have := x.2; rw [mem_translateRegion_iff] at this; exact this)⟩
                ⟨y.1, by rw [mem_translateRegion_iff]; exact Box_subset_Box_lat hk_le_R (by have := y.2; rw [mem_translateRegion_iff] at this; exact this)⟩) := by
          intro x y
          have hxb : x.1 - z ∈ Box d k := (mem_translateRegion_iff.mp x.2)
          have hyb : y.1 - z ∈ Box d k := (mem_translateRegion_iff.mp y.2)
          have hlb := hconn_lb k hk t ht (x.1 - z) (y.1 - z) hxb hyb
          refine hlb.trans_eq ?_
          let isoT := regionTranslateIso z (Box d R) false
          have hiso : (regionGraph (translateRegion z (Box d R))).fkEventProb freePartition t q
              (fun ω => (regionGraph (translateRegion z (Box d R))).connRel freePartition ω
                ⟨x.1, by rw [mem_translateRegion_iff]; exact Box_subset_Box_lat hk_le_R hxb⟩
                ⟨y.1, by rw [mem_translateRegion_iff]; exact Box_subset_Box_lat hk_le_R hyb⟩) =
              (regionGraph (Box d R)).fkEventProb freePartition t q
              (fun ω => (regionGraph (translateRegion z (Box d R))).connRel freePartition (isoT.pushCfg ω)
                ⟨x.1, by rw [mem_translateRegion_iff]; exact Box_subset_Box_lat hk_le_R hxb⟩
                ⟨y.1, by rw [mem_translateRegion_iff]; exact Box_subset_Box_lat hk_le_R hyb⟩) :=
            isoT.fkEventProb_eq t q _
          rw [hiso]
          congr 1; funext ω; apply propext; constructor
          · intro hr
            have hfwd : ∀ u v, (regionGraph (Box d R)).connRel freePartition ω u v →
                (regionGraph (translateRegion z (Box d R))).connRel freePartition (isoT.pushCfg ω)
                  (isoT.vertEquiv u) (isoT.vertEquiv v) := by
              intro u v h; induction h with
              | rel a b hab =>
                rcases hab with rfl | ⟨e, he, hend⟩
                · exact Relation.EqvGen.refl _
                · have hfe : isoT.pushCfg ω (isoT.edgeEquiv e) = true := by
                    change ω (isoT.edgeEquiv.symm (isoT.edgeEquiv e)) = true
                    simpa using he
                  rcases isoT.endpoints e with ⟨hs, hd'⟩ | ⟨hs, hd'⟩ <;> rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨isoT.edgeEquiv e, hfe, Or.inl ⟨by rw [hs, h1], by rw [hd', h2]⟩⟩)
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨isoT.edgeEquiv e, hfe, Or.inr ⟨by rw [hs, h1], by rw [hd', h2]⟩⟩)
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨isoT.edgeEquiv e, hfe, Or.inr ⟨by rw [hs, h2], by rw [hd', h1]⟩⟩)
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨isoT.edgeEquiv e, hfe, Or.inl ⟨by rw [hs, h2], by rw [hd', h1]⟩⟩)
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
            have := hfwd _ _ hr
            convert this using 1 <;> exact Subtype.ext (by simp [isoT, regionTranslateIso])
          · intro hr
            have hback : ∀ u v, (regionGraph (translateRegion z (Box d R))).connRel freePartition
                (isoT.pushCfg ω) u v →
                (regionGraph (Box d R)).connRel freePartition ω
                  (isoT.vertEquiv.symm u) (isoT.vertEquiv.symm v) := by
              intro u v h; induction h with
              | rel a b hab =>
                rcases hab with rfl | ⟨e', he', hend⟩
                · exact Relation.EqvGen.refl _
                · have he : ω (isoT.edgeEquiv.symm e') = true := he'
                  have hep := isoT.endpoints (isoT.edgeEquiv.symm e')
                  rw [isoT.edgeEquiv.apply_symm_apply] at hep
                  rcases hep with ⟨hs, hd'⟩ | ⟨hs, hd'⟩ <;> rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨isoT.edgeEquiv.symm e', he, Or.inl
                      ⟨(isoT.vertEquiv.symm_apply_eq.mpr (h1.symm.trans hs)).symm,
                       (isoT.vertEquiv.symm_apply_eq.mpr (h2.symm.trans hd')).symm⟩⟩)
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨isoT.edgeEquiv.symm e', he, Or.inr
                      ⟨(isoT.vertEquiv.symm_apply_eq.mpr (h1.symm.trans hs)).symm,
                       (isoT.vertEquiv.symm_apply_eq.mpr (h2.symm.trans hd')).symm⟩⟩)
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨isoT.edgeEquiv.symm e', he, Or.inr
                      ⟨(isoT.vertEquiv.symm_apply_eq.mpr (h2.symm.trans hd')).symm,
                       (isoT.vertEquiv.symm_apply_eq.mpr (h1.symm.trans hs)).symm⟩⟩)
                  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨isoT.edgeEquiv.symm e', he, Or.inl
                      ⟨(isoT.vertEquiv.symm_apply_eq.mpr (h2.symm.trans hd')).symm,
                       (isoT.vertEquiv.symm_apply_eq.mpr (h1.symm.trans hs)).symm⟩⟩)
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
            exact hback _ _ hr
        rw [← torus_eventU_at_prob_eq hM zT_sh t q]
        calc (c_conn / (k : ℝ) ^ (2 * d * (d - 1))) *
                G.fkEventProb freePartition t q (torus_eventU_at (k := k) hM zT_sh)
            ≤ (c_conn / (k : ℝ) ^ (2 * d * (d - 1))) *
                ∑ x ∈ Bkz.attach, ∑ y ∈ Bkz.attach,
                  G.fkEventProb freePartition t q (DevQ ⟨x.1, hBkz_sub x.2⟩ ⟨y.1, hBkz_sub y.2⟩) :=
              mul_le_mul_of_nonneg_left hunion (by positivity)
          _ = ∑ x ∈ Bkz.attach, ∑ y ∈ Bkz.attach,
                (c_conn / (k : ℝ) ^ (2 * d * (d - 1))) *
                  G.fkEventProb freePartition t q (DevQ ⟨x.1, hBkz_sub x.2⟩ ⟨y.1, hBkz_sub y.2⟩) := by
              simp_rw [Finset.mul_sum]
          _ ≤ ∑ _x ∈ Bkz.attach, ∑ _y ∈ Bkz.attach,
                ∑ f ∈ Finset.univ.filter (inHz z),
                  G.fkCov freePartition t q fQ (fun ω => if ω f = true then 1 else 0) := by
              refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
              have hxH : x.1 ∈ translateRegion z (Box d R) := by
                rw [mem_translateRegion_iff]; exact Box_subset_Box_lat hk_le_R (mem_translateRegion_iff.mp x.2)
              have hyH : y.1 ∈ translateRegion z (Box d R) := by
                rw [mem_translateRegion_iff]; exact Box_subset_Box_lat hk_le_R (mem_translateRegion_iff.mp y.2)
              have h1 := mul_le_mul_of_nonneg_right (hconn_z x y)
                (G.fkEventProb_nonneg freePartition ht0.le ht1.le hq0 (DevQ ⟨x.1, hBkz_sub x.2⟩ ⟨y.1, hBkz_sub y.2⟩))
              refine h1.trans ((fk_torus_negBdyComp_cov_ge hQM z hH_sub ht0 ht1 hq
                ⟨x.1, hBkz_sub x.2⟩ ⟨y.1, hBkz_sub y.2⟩ hxH hyH).trans_eq ?_)
              congr 1; ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, inHz]
              constructor
              · rintro ⟨e, rfl⟩
                have heQ : e.1 ∈ inducedEdges Q := by
                  rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                  rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hH_sub h1', h2'⟩, hH_sub hd'⟩
                exact ⟨⟨e.1, heQ⟩, e.2, rfl⟩
              · rintro ⟨e, heH, rfl⟩; exact ⟨⟨e.1, heH⟩, rfl⟩
          _ = ((Box d k).card : ℝ) ^ 2 * _ := by
              simp [Finset.card_attach, hBkz_card, sq, mul_assoc]
      -- Sum over `z ∈ Z_set` and bound edge overlap by `|Box d R|`.
      have hcov_nn : ∀ f : TorusSite d M × Fin d,
          0 ≤ G.fkCov freePartition t q fQ (fun ω => if ω f = true then 1 else 0) := fun f =>
        G.fk_fkg freePartition ht0.le ht1.le hq
          (fun ω₁ ω₂ hle => negBdyComp_increasing Q (torusRestrictBox hQM ω₁) (torusRestrictBox hQM ω₂)
            (fun e he => hle (edgeToTorus hQM e) he))
          (fun ω₁ ω₂ hle => by
            by_cases h1 : ω₁ f = true
            · rw [ite_eq_left h1, ite_eq_left (hle f h1)]
            · rw [ite_eq_right h1]; split_ifs <;> norm_num)
      calc (Z_set.card : ℝ) * (c_conn / (k : ℝ) ^ (2 * d * (d - 1))) *
              G.fkEventProb freePartition t q (torus_eventU (k := k) hM)
          = ∑ _z ∈ Z_set, (c_conn / (k : ℝ) ^ (2 * d * (d - 1))) *
              G.fkEventProb freePartition t q (torus_eventU (k := k) hM) := by simp [mul_assoc]
        _ ≤ ∑ z ∈ Z_set, ((Box d k).card : ℝ) ^ 2 *
              ∑ f ∈ Finset.univ.filter (inHz z),
                G.fkCov freePartition t q fQ (fun ω => if ω f = true then 1 else 0) :=
            Finset.sum_le_sum hper_z
        _ = ((Box d k).card : ℝ) ^ 2 * ∑ f : TorusSite d M × Fin d,
              ((Z_set.filter fun z => inHz z f).card : ℝ) *
              G.fkCov freePartition t q fQ (fun ω => if ω f = true then 1 else 0) := by
            rw [← Finset.mul_sum]; congr 1
            have : ∀ z ∈ Z_set,
                (∑ f ∈ Finset.univ.filter (inHz z),
                  G.fkCov freePartition t q fQ (fun ω => if ω f = true then 1 else 0)) =
                ∑ f : TorusSite d M × Fin d,
                  (if inHz z f
                   then G.fkCov freePartition t q fQ (fun ω => if ω f = true then 1 else 0) else 0) := by
              intro z _; rw [Finset.sum_filter]
            rw [Finset.sum_congr rfl fun z hz => this z hz]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ => by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Box d k).card : ℝ) ^ 2 * ((Box d R).card : ℝ) *
              ∑ f : TorusSite d M × Fin d,
                G.fkCov freePartition t q fQ (fun ω => if ω f = true then 1 else 0) := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun f _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (hcov_nn f)
            by_cases hne : (Z_set.filter fun z => inHz z f).Nonempty
            · obtain ⟨z₀, hz₀⟩ := hne
              obtain ⟨e₀, _, he₀⟩ := (Finset.mem_filter.mp hz₀).2
              have hcard_le : (Z_set.filter fun z => inHz z f).card ≤ (Box d R).card := by
                refine Finset.card_le_card_of_injOn (fun z => e₀.1.1 - z) ?_ ?_
                · intro z hz
                  obtain ⟨e, heH, he⟩ := (Finset.mem_filter.mp hz).2
                  have heq := edgeToTorus_injective hQM (he.trans he₀.symm)
                  have hs_eq : e.1.1 = e₀.1.1 := congrArg (fun x => x.1.1) heq
                  have hm := (Finset.mem_product.mp (Finset.mem_filter.mp heH).1).1
                  rw [hs_eq] at hm; exact mem_translateRegion_iff.mp hm
                · intro a _ b _ hab; funext j; have := congrFun hab j; simp only [Pi.sub_apply] at this; omega
              exact_mod_cast hcard_le
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; simp
    -- Integrate over `[p_a, p_b]` and invoke `Links.fk_russo_integrated`.
    have hfQ_inc : IsIncreasing (fun ω => negBdyComp Q (torusRestrictBox hQM ω)) := fun ω₁ ω₂ hle =>
      negBdyComp_increasing Q (torusRestrictBox hQM ω₁) (torusRestrictBox hQM ω₂)
        (fun e he => hle (edgeToTorus hQM e) he)
    have hcov_cont : ContinuousOn (fun t => ∑ f : TorusSite d M × Fin d,
        (torusGraph d M).fkCov freePartition t q (fun ω => negBdyComp Q (torusRestrictBox hQM ω))
          (fun ω => if ω f = true then 1 else 0)) (Set.uIcc p_a p_b) := by
      have hsum : ∀ u : Finset (TorusSite d M × Fin d), ContinuousOn (fun t => ∑ f ∈ u,
          (torusGraph d M).fkCov freePartition t q (fun ω => negBdyComp Q (torusRestrictBox hQM ω))
            (fun ω => if ω f = true then 1 else 0)) (Set.uIcc p_a p_b) := by
        intro u; induction u using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | @insert f u hf ih =>
          simp_rw [Finset.sum_insert hf]
          exact ((((torusGraph d M).continuousOn_fkExpect freePartition hq0 _).mono hsub_Ioo).sub
            ((((torusGraph d M).continuousOn_fkExpect freePartition hq0 _).mono hsub_Ioo).mul
              (((torusGraph d M).continuousOn_fkExpect freePartition hq0 _).mono hsub_Ioo))).add ih
      exact hsum Finset.univ
    have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hpab
      (hU_cont.intervalIntegrable.const_mul _)
      (hcov_cont.intervalIntegrable.const_mul _)
      hpt_bound
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    have hrusso := (torusGraph d M).fk_russo_integrated freePartition hpa0 hpab hpb1 hq hfQ_inc
    have hrange : (torusGraph d M).fkExpect freePartition p_b q (fun ω => negBdyComp Q (torusRestrictBox hQM ω)) -
        (torusGraph d M).fkExpect freePartition p_a q (fun ω => negBdyComp Q (torusRestrictBox hQM ω)) ≤
        ((innerBoundary Q).card : ℝ) := by
      have hle0 : (torusGraph d M).fkExpect freePartition p_b q (fun ω => negBdyComp Q (torusRestrictBox hQM ω)) ≤ 0 := by
        have h1 := (torusGraph d M).sum_fkProb_eq_one freePartition (hpa0.le.trans hpab) hpb1.le hq0
        calc _ ≤ ∑ ω, (torusGraph d M).fkProb freePartition p_b q ω * 0 :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
                (by dsimp only [negBdyComp]; linarith [Nat.cast_nonneg (α := ℝ) (bdyCompCount Q (torusRestrictBox hQM ω))])
                ((torusGraph d M).fkProb_nonneg freePartition (hpa0.le.trans hpab) hpb1.le hq0 ω)
          _ = 0 := by simp
      have hge : -((innerBoundary Q).card : ℝ) ≤
          (torusGraph d M).fkExpect freePartition p_a q (fun ω => negBdyComp Q (torusRestrictBox hQM ω)) := by
        have h1 := (torusGraph d M).sum_fkProb_eq_one freePartition hpa0.le (hpab.trans hpb1.le) hq0
        calc -((innerBoundary Q).card : ℝ)
            = ∑ ω, (torusGraph d M).fkProb freePartition p_a q ω * -((innerBoundary Q).card : ℝ) := by
              rw [← Finset.sum_mul, h1, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
              (by
                dsimp only [negBdyComp]
                have hb : (bdyCompCount Q (torusRestrictBox hQM ω) : ℝ) ≤ ((innerBoundary Q).card : ℝ) := by
                  exact_mod_cast bdyCompCount_le_card_bdy Q (torusRestrictBox hQM ω)
                linarith)
              ((torusGraph d M).fkProb_nonneg freePartition hpa0.le (hpab.trans hpb1.le) hq0 ω)
      linarith
    -- Algebraic simplification of `((Box d k).card)^2 * (Box d R).card * (innerBoundary Q).card / (Z_set.card * c_conn / k^{2d(d-1)})`.
    have hZ_card : (Q_rad : ℝ) ^ d ≤ (Z_set.card : ℝ) := by
      have h1 : Q_rad ^ d ≤ Z_set.card := by
        rw [card_Box]; exact Nat.pow_le_pow_left (by omega : Q_rad ≤ 2 * (Q_rad / 2) + 1) d
      exact_mod_cast h1
    have hBk_card : ((Box d k).card : ℝ) ≤ (3 * (k : ℝ)) ^ d := by
      have h1 : (Box d k).card ≤ (3 * k) ^ d := by
        rw [card_Box]; exact Nat.pow_le_pow_left (by omega : 2 * k + 1 ≤ 3 * k) d
      exact_mod_cast h1
    have hBR_card : ((Box d R).card : ℝ) ≤ (3 * (C_R : ℝ) * (k : ℝ) ^ d) ^ d := by
      have h1 : (Box d R).card ≤ (3 * R) ^ d := by
        rw [card_Box]; exact Nat.pow_le_pow_left (by omega : 2 * R + 1 ≤ 3 * R) d
      calc ((Box d R).card : ℝ) ≤ ((3 * R : ℕ) : ℝ) ^ d := by exact_mod_cast h1
        _ = (3 * (C_R : ℝ) * (k : ℝ) ^ d) ^ d := by push_cast [R]; ring
    have hbdQ_card : ((innerBoundary Q).card : ℝ) ≤ 2 * (d : ℝ) * (3 * (Q_rad : ℝ)) ^ (d - 1) := by
      have h1 : (innerBoundary Q).card ≤ 2 * d * (3 * Q_rad) ^ (d - 1) :=
        (card_innerBoundary_Box_le d Q_rad).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 * Q_rad + 1 ≤ 3 * Q_rad) _))
      exact_mod_cast h1
    have hQ_rad_ge_n : (n : ℝ) / 6 ≤ (Q_rad : ℝ) := by
      have : n ≤ 6 * Q_rad := by omega
      have : (n : ℝ) ≤ 6 * (Q_rad : ℝ) := by exact_mod_cast this
      linarith
    have hden_pos : 0 < (Z_set.card : ℝ) * (c_conn / (k : ℝ) ^ (2 * d * (d - 1))) := by
      have hQp : (0 : ℝ) < (Q_rad : ℝ) := by exact_mod_cast hQ_pos
      have hZp : (0 : ℝ) < (Z_set.card : ℝ) := lt_of_lt_of_le (pow_pos hQp d) hZ_card
      positivity
    have hcomb : (∫ t in p_a..p_b, (torusGraph d M).fkEventProb freePartition t q
        (torus_eventU (k := k) hM)) ≤
        ((Box d k).card : ℝ) ^ 2 * ((Box d R).card : ℝ) * (1 / 4 * ((innerBoundary Q).card : ℝ)) /
          ((Z_set.card : ℝ) * (c_conn / (k : ℝ) ^ (2 * d * (d - 1)))) := by
      rw [le_div_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_left (hrusso.trans (mul_le_mul_of_nonneg_left hrange (by norm_num)))
        (show 0 ≤ ((Box d k).card : ℝ) ^ 2 * ((Box d R).card : ℝ) by positivity)
      linarith
    refine hcomb.trans ?_
    have hpow_k : (k : ℝ) ^ (2 * d * (d - 1)) * (k : ℝ) ^ (2 * d) * ((k : ℝ) ^ d) ^ d =
        (k : ℝ) ^ (3 * d ^ 2) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1; nlinarith [Nat.sub_add_cancel hd]
    have hQ_pow : (Q_rad : ℝ) ^ (d - 1) / (Q_rad : ℝ) ^ d = 1 / (Q_rad : ℝ) := by
      have hQp : (0 : ℝ) < (Q_rad : ℝ) := by exact_mod_cast hQ_pos
      have : (Q_rad : ℝ) ^ d = (Q_rad : ℝ) ^ (d - 1) * (Q_rad : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hd]
      rw [this]; field_simp
    calc ((Box d k).card : ℝ) ^ 2 * ((Box d R).card : ℝ) * (1 / 4 * ((innerBoundary Q).card : ℝ)) /
            ((Z_set.card : ℝ) * (c_conn / (k : ℝ) ^ (2 * d * (d - 1))))
        = ((Box d k).card : ℝ) ^ 2 * ((Box d R).card : ℝ) * ((innerBoundary Q).card : ℝ) *
            (k : ℝ) ^ (2 * d * (d - 1)) / (4 * c_conn * (Z_set.card : ℝ)) := by
          field_simp
      _ ≤ ((3 * (k : ℝ)) ^ d) ^ 2 * (3 * (C_R : ℝ) * (k : ℝ) ^ d) ^ d *
            (2 * (d : ℝ) * (3 * (Q_rad : ℝ)) ^ (d - 1)) * (k : ℝ) ^ (2 * d * (d - 1)) /
            (4 * c_conn * (Q_rad : ℝ) ^ d) := by
          gcongr
      _ = ((3 : ℝ) ^ (2 * d) * (3 * (C_R : ℝ)) ^ d * (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1))) /
            (4 * c_conn) *
            ((k : ℝ) ^ (2 * d * (d - 1)) * (k : ℝ) ^ (2 * d) * ((k : ℝ) ^ d) ^ d) *
            ((Q_rad : ℝ) ^ (d - 1) / (Q_rad : ℝ) ^ d) := by
          rw [mul_pow, mul_pow, show ((3 : ℝ) ^ d) ^ 2 = (3 : ℝ) ^ (2 * d) by rw [← pow_mul]; ring,
              show ((k : ℝ) ^ d) ^ 2 = (k : ℝ) ^ (2 * d) by rw [← pow_mul]; ring, mul_pow]
          ring
      _ = ((3 : ℝ) ^ (2 * d) * (3 * (C_R : ℝ)) ^ d * (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1))) /
            (4 * c_conn) * (k : ℝ) ^ (3 * d ^ 2) / (Q_rad : ℝ) := by
          rw [hpow_k, hQ_pow]; ring
      _ ≤ ((3 : ℝ) ^ (2 * d) * (3 * (C_R : ℝ)) ^ d * (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1))) /
            (4 * c_conn) * (k : ℝ) ^ (3 * d ^ 2) / ((n : ℝ) / 6) := by
          gcongr
      _ = (((3 : ℝ) ^ (2 * d) * (3 * (C_R : ℝ)) ^ d * (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1))) /
            (4 * c_conn) * (6 : ℝ)) * (k : ℝ) ^ (3 * d ^ 2) / (n : ℝ) := by
          field_simp
      _ ≤ C_U * (k : ℝ) ^ (3 * d ^ 2) / (n : ℝ) := by
          gcongr; exact le_max_right _ _

/-- **Integrated two-arm bound on any buffered finite box `Λ ⊇ B_{n+S}`** (`S ≥ 3`,
`ξ` avoiding `int(B_{n+S})`), obtained by combining `fk_torus_integrated_U_bound` with
`torus_any_event_diff_free_auto`, `fk_region_any_event_diff_free`, and `fk_integrated_disc_bound`. -/
theorem fk_box_integrated_U_bound {d : ℕ} (hd : 0 < d) {q p_a p_b : ℝ}
    (hq : 1 ≤ q) (hpc_lt : pc d q < p_a) (hpab : p_a ≤ p_b) (hpb1 : p_b < 1) :
    ∃ C_U : ℝ, 0 < C_U ∧ ∀ (k n S : ℕ), 1 ≤ k → k ≤ n → ∀ (hS : 3 ≤ S),
      ∀ {Λ : Finset (Site d)} (hsub : Box d (n + S) ⊆ Λ)
        (ξ : Setoid {x : Site d // x ∈ Λ})
        (hξ_avoid : ∀ u v : {x : Site d // x ∈ Λ}, ξ.r u v →
          u = v ∨ (u.1 ∉ Box d (n + S) ∧ v.1 ∉ Box d (n + S)) ∨
          (u.1 ∈ innerBoundary (Box d (n + S)) ∧ v.1 ∈ innerBoundary (Box d (n + S))) ∨
          (u.1 ∈ innerBoundary (Box d (n + S)) ∧ v.1 ∉ Box d (n + S)) ∨
          (u.1 ∉ Box d (n + S) ∧ v.1 ∈ innerBoundary (Box d (n + S)))),
      (∫ t in p_a..p_b, (regionGraph Λ).fkEventProb ξ t q
        (eventU (0 : Site d) k n (by intro w hw; rw [mem_translateRegion_iff] at hw; exact hsub (Box_subset_Box_lat (Nat.le_add_right n S) (by simpa using hw))))) ≤
      C_U * ((k : ℝ) ^ (3 * d ^ 2)) / (n : ℝ) +
      2 * ((inducedEdges (Box d n)).card : ℝ) *
        (((d : ℝ) * (d : ℝ) * ((2 * S + 1 : ℝ) ^ (d - 1)) * Real.log q) /
          (2 * ((2 * ((S / 3 : ℕ) : ℝ) + 1) ^ d))) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hpa0 : 0 < p_a := lt_of_le_of_lt (show 0 ≤ pc d q from Real.sInf_nonneg fun _ hp => hp.1.1) hpc_lt
  obtain ⟨C_U, hCU, htor⟩ := fk_torus_integrated_U_bound hd hq hpc_lt hpab hpb1
  refine ⟨C_U, hCU, ?_⟩
  intro k n S hk hkn hS Λ hsub ξ hξ_avoid
  let M : ℕ := n + S + 1
  have hnM : n < M := by omega
  have hnSM : n + S ≤ M := by omega
  let A_loc : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d n)} → Prop :=
    eventU (0 : Site d) k n (by intro w hw; rw [mem_translateRegion_iff] at hw; simpa using hw)
  have hpt : ∀ t ∈ Set.Icc p_a p_b,
      (regionGraph Λ).fkEventProb ξ t q
        (eventU (0 : Site d) k n (by intro w hw; rw [mem_translateRegion_iff] at hw; exact hsub (Box_subset_Box_lat (Nat.le_add_right n S) (by simpa using hw)))) ≤
      (torusGraph d M).fkEventProb freePartition t q (torus_eventU (k := k) (le_of_lt hnM)) +
      2 * ((inducedEdges (Box d n)).card : ℝ) * disc hd S t q := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hpa0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hpb1
    have h1 := fk_region_any_event_diff_free hd (by omega : 1 ≤ S) hsub ξ hξ_avoid ht0 ht1 hq A_loc
    have h2 := torus_any_event_diff_free_auto hd (by omega : 1 ≤ S) hnSM ht0 ht1 hq A_loc
    have heq1 : (regionGraph Λ).fkEventProb ξ t q
          (eventU (0 : Site d) k n (by intro w hw; rw [mem_translateRegion_iff] at hw; exact hsub (Box_subset_Box_lat (Nat.le_add_right n S) (by simpa using hw)))) =
        (regionGraph Λ).fkEventProb ξ t q (fun ω => A_loc (fun e => ω ⟨e.1, by
          rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub (Box_subset_Box_lat (Nat.le_add_right n S) h1'), h2'⟩,
            hsub (Box_subset_Box_lat (Nat.le_add_right n S) hd')⟩⟩)) := rfl
    have heq2 : (torusGraph d M).fkEventProb freePartition t q (torus_eventU (k := k) (le_of_lt hnM)) =
        (torusGraph d M).fkEventProb freePartition t q (fun ω => A_loc (fun e => ω ((torusBoxEdgeEquiv hnSM).symm ⟨e.1, by
          rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1', h2'⟩,
            Box_subset_Box_lat (by omega) hd'⟩⟩).1)) := rfl
    rw [heq1, heq2]
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
  have hsub_Ioo : Set.uIcc p_a p_b ⊆ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hpab]
    exact fun t ht => ⟨lt_of_lt_of_le hpa0 ht.1, lt_of_le_of_lt ht.2 hpb1⟩
  have hcont_L : ContinuousOn (fun t => (regionGraph Λ).fkEventProb ξ t q
      (eventU (0 : Site d) k n (by intro w hw; rw [mem_translateRegion_iff] at hw; exact hsub (Box_subset_Box_lat (Nat.le_add_right n S) (by simpa using hw)))))
      (Set.uIcc p_a p_b) := by
    have heq : (fun t => (regionGraph Λ).fkEventProb ξ t q
        (eventU (0 : Site d) k n (by intro w hw; rw [mem_translateRegion_iff] at hw; exact hsub (Box_subset_Box_lat (Nat.le_add_right n S) (by simpa using hw))))) =
        (fun t => (regionGraph Λ).fkExpect ξ t q
          (fun ω => if eventU (0 : Site d) k n (by intro w hw; rw [mem_translateRegion_iff] at hw; exact hsub (Box_subset_Box_lat (Nat.le_add_right n S) (by simpa using hw))) ω then 1 else 0)) := by
      funext t; unfold fkEventProb fkExpect
      exact Finset.sum_congr rfl fun ω _ => by
        dsimp only; by_cases h : eventU (0 : Site d) k n (by intro w hw; rw [mem_translateRegion_iff] at hw; exact hsub (Box_subset_Box_lat (Nat.le_add_right n S) (by simpa using hw))) ω
        · rw [ite_eq_left h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_left h, mul_one]
        · rw [ite_eq_right h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_right h, mul_zero]
    rw [heq]; exact ((regionGraph Λ).continuousOn_fkExpect ξ hq0 _).mono hsub_Ioo
  have hcont_T : ContinuousOn (fun t => (torusGraph d M).fkEventProb freePartition t q
      (torus_eventU (k := k) (le_of_lt hnM))) (Set.uIcc p_a p_b) := by
    have heq : (fun t => (torusGraph d M).fkEventProb freePartition t q (torus_eventU (k := k) (le_of_lt hnM))) =
        (fun t => (torusGraph d M).fkExpect freePartition t q
          (fun ω => if torus_eventU (k := k) (le_of_lt hnM) ω then 1 else 0)) := by
      funext t; unfold fkEventProb fkExpect
      exact Finset.sum_congr rfl fun ω _ => by
        dsimp only; by_cases h : torus_eventU (k := k) (le_of_lt hnM) ω
        · rw [ite_eq_left h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_left h, mul_one]
        · rw [ite_eq_right h, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from ite_eq_right h, mul_zero]
    rw [heq]; exact ((torusGraph d M).continuousOn_fkExpect freePartition hq0 _).mono hsub_Ioo
  have hcont_d : ContinuousOn (fun t => disc hd S t q) (Set.uIcc p_a p_b) := by
    unfold disc
    have hcont_c : ∀ i : Fin d, ContinuousOn (fun t => centralDisc hd S t q i) (Set.uIcc p_a p_b) := by
      intro i; unfold centralDisc; simp only [show 1 ≤ S by omega, ↓reduceDIte]
      exact (((regionGraph (Box d S)).continuousOn_fkExpect (wiredPartition (Box d S)) hq0 _).mono hsub_Ioo).sub
        (((regionGraph (Box d S)).continuousOn_fkExpect freePartition hq0 _).mono hsub_Ioo)
    have hsup_cont : ∀ (u : Finset (Fin d)) (hu : u.Nonempty),
        ContinuousOn (fun t => u.sup' hu (fun i => centralDisc hd S t q i)) (Set.uIcc p_a p_b) := by
      intro u hu; induction hu using Finset.Nonempty.cons_induction with
      | singleton i => simpa using hcont_c i
      | cons i s hi hs ih =>
        have heq : (fun t => (s.cons i hi).sup' (Finset.cons_nonempty hi) (fun j => centralDisc hd S t q j)) =
            (fun t => max (centralDisc hd S t q i) (s.sup' hs (fun j => centralDisc hd S t q j))) :=
          funext fun t => Finset.sup'_cons hs _
        rw [heq]; exact (hcont_c i).sup ih
    exact hsup_cont Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hpab
    hcont_L.intervalIntegrable
    (hcont_T.intervalIntegrable.add (hcont_d.intervalIntegrable.const_mul _)) hpt
  rw [intervalIntegral.integral_add (μ := MeasureTheory.volume) hcont_T.intervalIntegrable
      (hcont_d.intervalIntegrable.const_mul _),
      intervalIntegral.integral_const_mul] at hint
  refine hint.trans ?_
  have h1 := htor k n M hk hkn hnM
  have h2 := fk_integrated_disc_bound hd hS hq hpa0 hpab hpb1
  have hmul2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * ((inducedEdges (Box d n)).card : ℝ) by positivity)
  linarith

end FkSlab
