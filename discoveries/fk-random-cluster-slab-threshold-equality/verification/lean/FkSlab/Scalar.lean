import FkSlab.Defs

/-!
# Appendix A: Scalar proof of the finite connection inequality (Jiang–Lang–Sun)

We prove that on any finite free FK multigraph `G` with `p ∈ [0, 1]` and `q ≥ 1`,
for any single vertex `x` and nonempty vertex sets `A, Y`:
```
  φ(x ↔ Y) ≥ φ(x ↔ A) · min_{a ∈ A} φ(a ↔ Y).
```
This follows Appendix A of `proof.tex` using signed vertex weights `w`,
the deletion coupling `Ψ(K) = -E^K Z`, and the contractive Markov operator `𝒯`.
-/

namespace FkSlab.FinGraph

open scoped BigOperators
open Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### Clusters and vertex-deletion FK laws -/

/-- Whether edge `e` is incident to a vertex in `K`. -/
def isIncident (G : FinGraph V E) (K : Finset V) (e : E) : Prop :=
  G.src e ∈ K ∨ G.dst e ∈ K

instance decIsIncident (G : FinGraph V E) (K : Finset V) (e : E) :
    Decidable (G.isIncident K e) := by
  unfold isIncident; infer_instance

lemma isIncident_union (G : FinGraph V E) (K S : Finset V) (e : E) :
    G.isIncident (K ∪ S) e ↔ G.isIncident K e ∨ G.isIncident S e := by
  unfold isIncident; simp only [Finset.mem_union]; tauto

lemma isIncident_empty (G : FinGraph V E) (e : E) : ¬ G.isIncident ∅ e := by
  unfold isIncident; simp

/-- Whether edge `e` crosses between `S` and `Sᶜ`. -/
def isCrossing (G : FinGraph V E) (S : Finset V) (e : E) : Prop :=
  (G.src e ∈ S ∧ G.dst e ∉ S) ∨ (G.src e ∉ S ∧ G.dst e ∈ S)

instance decIsCrossing (G : FinGraph V E) (S : Finset V) (e : E) :
    Decidable (G.isCrossing S e) := by
  unfold isCrossing; infer_instance

/-- Configuration satisfies deletion of vertex set `K` if every edge incident to `K` is closed. -/
def respectsDel (G : FinGraph V E) (K : Finset V) (ω : Config E) : Prop :=
  ∀ e : E, G.isIncident K e → ω e = false

/-- Unnormalized weight of the free FK law with all edges incident to `K` forced closed. -/
noncomputable def delWeight (G : FinGraph V E) (p q : ℝ) (K : Finset V) (ω : Config E) : ℝ :=
  if ∀ e : E, G.isIncident K e → ω e = false then G.fkWeight freePartition p q ω else 0

/-- Partition function of the vertex-deletion FK law `φ^K`. -/
noncomputable def delZ (G : FinGraph V E) (p q : ℝ) (K : Finset V) : ℝ :=
  ∑ ω : Config E, G.delWeight p q K ω

/-- Probability mass function of the vertex-deletion FK law `φ^K`. -/
noncomputable def delProb (G : FinGraph V E) (p q : ℝ) (K : Finset V) (ω : Config E) : ℝ :=
  G.delWeight p q K ω / G.delZ p q K

/-- Expectation under the vertex-deletion FK law `φ^K`. -/
noncomputable def delExpect (G : FinGraph V E) (p q : ℝ) (K : Finset V) (f : Config E → ℝ) : ℝ :=
  ∑ ω : Config E, G.delProb p q K ω * f ω

/-- The connected component (cluster) of vertex `v` in `ω` under free boundary conditions. -/
noncomputable def cluster (G : FinGraph V E) (ω : Config E) (v : V) : Finset V :=
  by
    classical
    exact Finset.univ.filter (fun u => G.connRel freePartition ω v u)

/-- The union of clusters of vertices in `U` in `ω` under free boundary conditions. -/
noncomputable def clusterUnion (G : FinGraph V E) (ω : Config E) (U : Finset V) : Finset V :=
  by
    classical
    exact Finset.univ.filter (fun u => ∃ v ∈ U, G.connRel freePartition ω v u)

/-- Whether vertex `v` is connected to some vertex in `S` under free boundary conditions. -/
def connToSet (G : FinGraph V E) (ω : Config E) (v : V) (S : Finset V) : Prop :=
  ∃ s ∈ S, G.connRel freePartition ω v s

/-- Whether a real-valued function on vertex subsets is increasing (monotone w.r.t. `⊆`). -/
def IsIncSetFn (F : Finset V → ℝ) : Prop :=
  ∀ S T : Finset V, S ⊆ T → F S ≤ F T

lemma mem_cluster_iff (G : FinGraph V E) (ω : Config E) (v u : V) :
    u ∈ G.cluster ω v ↔ G.connRel freePartition ω v u := by
  classical simp [cluster]

lemma mem_clusterUnion_iff (G : FinGraph V E) (ω : Config E) (U : Finset V) (u : V) :
    u ∈ G.clusterUnion ω U ↔ ∃ v ∈ U, G.connRel freePartition ω v u := by
  classical simp [clusterUnion]

lemma subset_clusterUnion (G : FinGraph V E) (ω : Config E) (U : Finset V) :
    U ⊆ G.clusterUnion ω U := fun u hu =>
  (G.mem_clusterUnion_iff ω U u).mpr ⟨u, hu, Relation.EqvGen.refl u⟩

lemma mem_cluster_self (G : FinGraph V E) (ω : Config E) (v : V) :
    v ∈ G.cluster ω v := (G.mem_cluster_iff ω v v).mpr (Relation.EqvGen.refl v)

lemma cluster_eq_of_conn (G : FinGraph V E) (ω : Config E) {u v : V}
    (h : G.connRel freePartition ω u v) : G.cluster ω u = G.cluster ω v := by
  ext w; rw [mem_cluster_iff, mem_cluster_iff]
  exact ⟨fun hu => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hu,
         fun hv => Relation.EqvGen.trans _ _ _ h hv⟩

lemma cluster_mono (G : FinGraph V E) {ω₁ ω₂ : Config E}
    (hle : ∀ e, ω₁ e = true → ω₂ e = true) (v : V) :
    G.cluster ω₁ v ⊆ G.cluster ω₂ v := fun u hu => by
  rw [mem_cluster_iff] at hu ⊢; exact G.connRel_mono_of_le le_rfl hle hu

lemma clusterUnion_mono (G : FinGraph V E) {ω₁ ω₂ : Config E}
    (hle : ∀ e, ω₁ e = true → ω₂ e = true) (U : Finset V) :
    G.clusterUnion ω₁ U ⊆ G.clusterUnion ω₂ U := fun u hu => by
  rw [mem_clusterUnion_iff] at hu ⊢
  rcases hu with ⟨v, hv, hc⟩; exact ⟨v, hv, G.connRel_mono_of_le le_rfl hle hc⟩

lemma connRel_all_false_iff (G : FinGraph V E) (u v : V) :
    G.connRel freePartition (fun _ => false) u v ↔ u = v := by
  constructor
  · intro hc; induction hc with
    | rel a b hab =>
      rcases hab with hbot | ⟨_, he, _⟩
      · exact hbot
      · simp at he
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · rintro rfl; exact Relation.EqvGen.refl u

lemma clusterUnion_all_false (G : FinGraph V E) (U : Finset V) :
    G.clusterUnion (fun _ => false) U = U := by
  ext u; rw [mem_clusterUnion_iff]
  simp_rw [G.connRel_all_false_iff]; simp

lemma cluster_all_false (G : FinGraph V E) (v : V) :
    G.cluster (fun _ => false) v = {v} := by
  ext u; rw [mem_cluster_iff, Finset.mem_singleton, G.connRel_all_false_iff]; exact eq_comm

lemma cluster_eq_singleton_of_mem_del (G : FinGraph V E) {K : Finset V} {ω : Config E}
    (hdel : G.respectsDel K ω) {v : V} (hv : v ∈ K) :
    G.cluster ω v = {v} := by
  have hmem : ∀ {a b : V}, G.connRel freePartition ω a b → (a ∈ K → a = b) ∧ (b ∈ K → a = b) := by
    intro a b hab; induction hab with
    | rel x y hxy =>
      rcases hxy with hbot | ⟨e, he, hend⟩
      · exact ⟨fun _ => hbot, fun _ => hbot⟩
      · constructor
        · intro hx; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have := hdel e (Or.inl hx); simp [this] at he
          · have := hdel e (Or.inr hx); simp [this] at he
        · intro hy; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have := hdel e (Or.inr hy); simp [this] at he
          · have := hdel e (Or.inl hy); simp [this] at he
    | refl _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | symm _ _ _ ih => exact ⟨fun h => (ih.2 h).symm, fun h => (ih.1 h).symm⟩
    | trans x y z _ _ ih1 ih2 =>
      exact ⟨fun hx => by have h1 := ih1.1 hx; exact h1.trans (ih2.1 (h1 ▸ hx)),
             fun hz => by have h2 := ih2.2 hz; exact (ih1.2 (h2.symm ▸ hz)).trans h2⟩
  ext u; rw [mem_cluster_iff, Finset.mem_singleton]
  exact ⟨fun h => ((hmem h).1 hv).symm, fun h => h ▸ Relation.EqvGen.refl v⟩

lemma connRel_crossing_false (G : FinGraph V E) {S : Finset V} {ω : Config E}
    (hcr : ∀ e : E, G.isCrossing S e → ω e = false) {u v : V}
    (h : G.connRel freePartition ω u v) : u ∈ S ↔ v ∈ S := by
  induction h with
  | rel a b hab =>
    rcases hab with hbot | ⟨e, he, hend⟩
    · rw [hbot]
    · by_contra hdiff
      have hcross : G.isCrossing S e := by
        unfold isCrossing; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      have := hcr e hcross; simp [this] at he
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma delZ_pos (G : FinGraph V E) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hq : 0 < q)
    (K : Finset V) : 0 < G.delZ p q K := by
  unfold delZ
  let ω₀ : Config E := fun _ => false
  have h0_pos : 0 < G.delWeight p q K ω₀ := by
    unfold delWeight fkWeight
    rw [if_pos (fun _ _ => rfl)]
    have ho : openCount ω₀ = 0 := by simp [openCount, ω₀]
    simp only [ho, pow_zero, one_mul]
    have : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  exact lt_of_lt_of_le h0_pos (Finset.single_le_sum (fun ω _ => by
    unfold delWeight; split_ifs
    · exact G.fkWeight_nonneg freePartition hp0 hp1.le hq.le ω
    · exact le_rfl) (Finset.mem_univ ω₀))

lemma delProb_nonneg (G : FinGraph V E) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hq : 0 < q)
    (K : Finset V) (ω : Config E) : 0 ≤ G.delProb p q K ω := by
  unfold delProb; apply div_nonneg _ (G.delZ_pos hp0 hp1 hq K).le
  unfold delWeight; split_ifs
  · exact G.fkWeight_nonneg freePartition hp0 hp1.le hq.le ω
  · exact le_rfl

lemma sum_delProb_eq_one (G : FinGraph V E) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hq : 0 < q)
    (K : Finset V) : ∑ ω : Config E, G.delProb p q K ω = 1 := by
  unfold delProb; rw [← Finset.sum_div]; exact div_self (G.delZ_pos hp0 hp1 hq K).ne'

lemma delProb_empty (G : FinGraph V E) (p q : ℝ) (ω : Config E) :
    G.delProb p q ∅ ω = G.fkProb freePartition p q ω := by
  unfold delProb delZ delWeight fkProb fkZ
  have h : ∀ η : Config E, (∀ e : E, G.isIncident ∅ e → η e = false) := fun _ _ he => by
    simp [isIncident] at he
  simp_rw [if_pos (h _)]

lemma delExpect_empty (G : FinGraph V E) (p q : ℝ) (f : Config E → ℝ) :
    G.delExpect p q ∅ f = G.fkExpect freePartition p q f := by
  unfold delExpect fkExpect; simp_rw [G.delProb_empty]

lemma compCount_le_card_V (G : FinGraph V E) (ξ : Setoid V) (ω : Config E) :
    G.compCount ξ ω ≤ Fintype.card V := by
  classical
  change Fintype.card (Quotient (G.connSetoid ξ ω)) ≤ Fintype.card V
  exact Fintype.card_le_of_surjective (Quotient.mk _) Quotient.mk_surjective

lemma compCount_all_false_free (G : FinGraph V E) :
    G.compCount freePartition (fun _ => false) = Fintype.card V := by
  classical
  change Fintype.card (Quotient (G.connSetoid freePartition (fun _ => false))) = Fintype.card V
  have hbij : Function.Bijective (Quotient.mk (G.connSetoid freePartition (fun _ => false))) :=
    ⟨fun _ _ h => (G.connRel_all_false_iff _ _).mp (Quotient.exact h), Quotient.mk_surjective⟩
  exact (Fintype.card_of_bijective hbij).symm

/-- Uniform positive lower bound on the probability of the all-closed configuration under `φ^K`. -/
lemma delProb_all_false_ge (G : FinGraph V E) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq : 1 ≤ q) (K : Finset V) :
    (1 / ((2 * max 1 (p / (1 - p))) ^ Fintype.card E)) ≤ G.delProb p q K (fun _ => false) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  set ω₀ : Config E := fun _ => false
  set M : ℝ := max 1 (p / (1 - p))
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hw0 : G.delWeight p q K ω₀ = (1 - p) ^ Fintype.card E * q ^ Fintype.card V := by
    unfold delWeight fkWeight; rw [if_pos (fun _ _ => rfl)]
    have ho : openCount ω₀ = 0 := by simp [openCount, ω₀]
    have hc : closedCount ω₀ = Fintype.card E := by have := openCount_add_closedCount ω₀; omega
    rw [ho, hc, G.compCount_all_false_free, pow_zero, one_mul]
  have hw0_pos : 0 < G.delWeight p q K ω₀ := by rw [hw0]; positivity
  have hbound : ∀ ω : Config E, G.delWeight p q K ω ≤ M ^ Fintype.card E * G.delWeight p q K ω₀ := by
    intro ω; rw [hw0]; unfold delWeight; split_ifs
    · unfold fkWeight
      have htot := openCount_add_closedCount ω
      have hp_le : p ≤ M * (1 - p) := (div_le_iff₀ h1p).mp (le_max_right _ _)
      have h1p_le : 1 - p ≤ M * (1 - p) := le_mul_of_one_le_left h1p.le hM_ge1
      have hedge : p ^ openCount ω * (1 - p) ^ closedCount ω ≤
          M ^ Fintype.card E * (1 - p) ^ Fintype.card E := by
        rw [← mul_pow, ← htot, pow_add]
        exact mul_le_mul (pow_le_pow_left₀ hp0 hp_le _) (pow_le_pow_left₀ h1p.le h1p_le _)
          (by positivity) (by positivity)
      have hcomp : q ^ G.compCount freePartition ω ≤ q ^ Fintype.card V :=
        pow_le_pow_right₀ hq (G.compCount_le_card_V freePartition ω)
      calc p ^ openCount ω * (1 - p) ^ closedCount ω * q ^ G.compCount freePartition ω
          ≤ (M ^ Fintype.card E * (1 - p) ^ Fintype.card E) * q ^ Fintype.card V :=
            mul_le_mul hedge hcomp (by positivity) (by positivity)
        _ = M ^ Fintype.card E * ((1 - p) ^ Fintype.card E * q ^ Fintype.card V) := by ring
    · positivity
  have hZ_le : G.delZ p q K ≤ (2 * M) ^ Fintype.card E * G.delWeight p q K ω₀ := by
    unfold delZ
    calc ∑ ω : Config E, G.delWeight p q K ω
        ≤ ∑ _ω : Config E, M ^ Fintype.card E * G.delWeight p q K ω₀ :=
          Finset.sum_le_sum (fun ω _ => hbound ω)
      _ = (Fintype.card (Config E) : ℝ) * (M ^ Fintype.card E * G.delWeight p q K ω₀) := by simp
      _ = (2 * M) ^ Fintype.card E * G.delWeight p q K ω₀ := by
          rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, mul_pow]; ring
  have hZ_pos := G.delZ_pos hp0 hp1 hq0 K
  unfold delProb
  rw [div_le_div_iff₀ (by positivity) hZ_pos]; linarith

/-- Monotonicity of vertex-deletion expectations: deleting fewer vertices increases `E^K[f]`. -/
theorem delExpect_mono_set (G : FinGraph V E) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {K L : Finset V} (hKL : K ⊆ L)
    {f : Config E → ℝ} (hf : IsIncreasing f) :
    G.delExpect p q L f ≤ G.delExpect p q K f := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hZL := G.delZ_pos hp0.le hp1 hq0 L
  have hZK := G.delZ_pos hp0.le hp1 hq0 K
  apply holley_inequality
    (G.delProb_nonneg hp0.le hp1 hq0 L) (G.delProb_nonneg hp0.le hp1 hq0 K)
    (G.sum_delProb_eq_one hp0.le hp1 hq0 L) (G.sum_delProb_eq_one hp0.le hp1 hq0 K) _ hf
  intro ω₁ ω₂; unfold delProb
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (G.delZ p q K)]
  apply div_le_div_of_nonneg_right _ (mul_pos hZL hZK).le
  unfold delWeight
  by_cases h1 : ∀ e, G.isIncident L e → ω₁ e = false
  · by_cases h2 : ∀ e, G.isIncident K e → ω₂ e = false
    · have hmax : ∀ e, G.isIncident K e → cfgMax ω₁ ω₂ e = false := fun e he => by
        simp [cfgMax, h1 e (he.imp (fun h => hKL h) (fun h => hKL h)), h2 e he]
      have hmin : ∀ e, G.isIncident L e → cfgMin ω₁ ω₂ e = false := fun e he => by
        simp [cfgMin, h1 e he]
      simp only [if_pos h1, if_pos h2, if_pos hmax, if_pos hmin]
      exact G.fkWeight_holley le_rfl hp0 le_rfl hp1 hq ω₁ ω₂
    · simp only [if_pos h1, if_neg h2, mul_zero]
      exact mul_nonneg (by split_ifs; exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _; exact le_rfl)
        (by split_ifs; exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _; exact le_rfl)
  · simp only [if_neg h1, zero_mul]
    exact mul_nonneg (by split_ifs; exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _; exact le_rfl)
      (by split_ifs; exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _; exact le_rfl)

/-! ### Graph splitting and domain Markov property for cluster explorations -/

/-- Induced subgraph on vertex set `S`. -/
def inGraph (G : FinGraph V E) (S : Finset V) :
    FinGraph {x : V // x ∈ S} {e : E // G.src e ∈ S ∧ G.dst e ∈ S} where
  src e := ⟨G.src e.1, e.2.1⟩
  dst e := ⟨G.dst e.1, e.2.2⟩

/-- Induced subgraph on vertex set `Sᶜ`. -/
def outGraph (G : FinGraph V E) (S : Finset V) :
    FinGraph {x : V // x ∉ S} {e : E // G.src e ∉ S ∧ G.dst e ∉ S} where
  src e := ⟨G.src e.1, e.2.1⟩
  dst e := ⟨G.dst e.1, e.2.2⟩

/-- When all crossing edges of `S` are closed, `compCount` splits additively. -/
lemma compCount_split_of_no_cross (G : FinGraph V E) (S : Finset V) (ω : Config E)
    (hcr : ∀ e : E, G.isCrossing S e → ω e = false) :
    G.compCount freePartition ω =
      (G.inGraph S).compCount freePartition (fun e => ω e.1) +
      (G.outGraph S).compCount freePartition (fun e => ω e.1) := by
  classical
  have hnc := fun {u v : V} => G.connRel_crossing_false hcr (u := u) (v := v)
  let ωi : Config {e : E // G.src e ∈ S ∧ G.dst e ∈ S} := fun e => ω e.1
  let ωo : Config {e : E // G.src e ∉ S ∧ G.dst e ∉ S} := fun e => ω e.1
  have hin_iff : ∀ u v : {x : V // x ∈ S},
      (G.inGraph S).connRel freePartition ωi u v ↔ G.connRel freePartition ω u.1 v.1 := by
    intro u v; constructor
    · intro h; induction h with
      | rel a b hab =>
        rcases hab with hbot | ⟨e, he, hend⟩
        · exact Relation.EqvGen.rel a.1 b.1 (Or.inl (congrArg Subtype.val hbot))
        · exact Relation.EqvGen.rel a.1 b.1 (Or.inr ⟨e.1, he,
            by rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
               · exact Or.inl ⟨rfl, rfl⟩
               · exact Or.inr ⟨rfl, rfl⟩⟩)
      | refl a => exact Relation.EqvGen.refl a.1
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    · intro h
      suffices hs : ∀ {a b : V}, G.connRel freePartition ω a b →
          ∀ (ha : a ∈ S) (hb : b ∈ S),
          (G.inGraph S).connRel freePartition ωi ⟨a, ha⟩ ⟨b, hb⟩ from hs h u.2 v.2
      intro a b hab; induction hab with
      | rel x y hxy =>
        intro hx hy; rcases hxy with hbot | ⟨e, he, hend⟩
        · subst hbot; exact Relation.EqvGen.refl _
        · rcases hend with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · have he_in : G.src e ∈ S ∧ G.dst e ∈ S := ⟨hs.symm ▸ hx, hd.symm ▸ hy⟩
            exact Relation.EqvGen.rel _ _
              (Or.inr ⟨⟨e, he_in⟩, he, Or.inl ⟨Subtype.ext hs, Subtype.ext hd⟩⟩)
          · have he_in : G.src e ∈ S ∧ G.dst e ∈ S := ⟨hs.symm ▸ hy, hd.symm ▸ hx⟩
            exact Relation.EqvGen.rel _ _
              (Or.inr ⟨⟨e, he_in⟩, he, Or.inr ⟨Subtype.ext hs, Subtype.ext hd⟩⟩)
      | refl _ => intro _ _; exact Relation.EqvGen.refl _
      | symm _ _ _ ih => intro hx hy; exact Relation.EqvGen.symm _ _ (ih hy hx)
      | trans x y z hxy _ ih1 ih2 =>
        intro hx hz; have hy : y ∈ S := (hnc hxy).mp hx
        exact Relation.EqvGen.trans _ _ _ (ih1 hx hy) (ih2 hy hz)
  have hout_iff : ∀ u v : {x : V // x ∉ S},
      (G.outGraph S).connRel freePartition ωo u v ↔ G.connRel freePartition ω u.1 v.1 := by
    intro u v; constructor
    · intro h; induction h with
      | rel a b hab =>
        rcases hab with hbot | ⟨e, he, hend⟩
        · exact Relation.EqvGen.rel a.1 b.1 (Or.inl (congrArg Subtype.val hbot))
        · exact Relation.EqvGen.rel a.1 b.1 (Or.inr ⟨e.1, he,
            by rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
               · exact Or.inl ⟨rfl, rfl⟩
               · exact Or.inr ⟨rfl, rfl⟩⟩)
      | refl a => exact Relation.EqvGen.refl a.1
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    · intro h
      suffices hs : ∀ {a b : V}, G.connRel freePartition ω a b →
          ∀ (ha : a ∉ S) (hb : b ∉ S),
          (G.outGraph S).connRel freePartition ωo ⟨a, ha⟩ ⟨b, hb⟩ from hs h u.2 v.2
      intro a b hab; induction hab with
      | rel x y hxy =>
        intro hx hy; rcases hxy with hbot | ⟨e, he, hend⟩
        · subst hbot; exact Relation.EqvGen.refl _
        · rcases hend with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · have he_out : G.src e ∉ S ∧ G.dst e ∉ S := ⟨hs.symm ▸ hx, hd.symm ▸ hy⟩
            exact Relation.EqvGen.rel _ _
              (Or.inr ⟨⟨e, he_out⟩, he, Or.inl ⟨Subtype.ext hs, Subtype.ext hd⟩⟩)
          · have he_out : G.src e ∉ S ∧ G.dst e ∉ S := ⟨hs.symm ▸ hy, hd.symm ▸ hx⟩
            exact Relation.EqvGen.rel _ _
              (Or.inr ⟨⟨e, he_out⟩, he, Or.inr ⟨Subtype.ext hs, Subtype.ext hd⟩⟩)
      | refl _ => intro _ _; exact Relation.EqvGen.refl _
      | symm _ _ _ ih => intro hx hy; exact Relation.EqvGen.symm _ _ (ih hy hx)
      | trans x y z hxy _ ih1 ih2 =>
        intro hx hz; have hy : y ∉ S := fun hy => hx ((hnc hxy).mpr hy)
        exact Relation.EqvGen.trans _ _ _ (ih1 hx hy) (ih2 hy hz)
  unfold compCount
  let toSum : Quotient (G.connSetoid freePartition ω) →
      Quotient ((G.inGraph S).connSetoid freePartition ωi) ⊕
      Quotient ((G.outGraph S).connSetoid freePartition ωo) :=
    Quotient.lift (fun u =>
      if hu : u ∈ S then Sum.inl (Quotient.mk _ ⟨u, hu⟩)
      else Sum.inr (Quotient.mk _ ⟨u, hu⟩)) (fun u v huv => by
        by_cases hu : u ∈ S
        · have hv : v ∈ S := (hnc huv).mp hu
          simp only [dif_pos hu, dif_pos hv, Sum.inl.injEq]
          exact Quotient.sound ((hin_iff ⟨u, hu⟩ ⟨v, hv⟩).mpr huv)
        · have hv : v ∉ S := fun hv => hu ((hnc huv).mpr hv)
          simp only [dif_neg hu, dif_neg hv, Sum.inr.injEq]
          exact Quotient.sound ((hout_iff ⟨u, hu⟩ ⟨v, hv⟩).mpr huv))
  let fromSum : Quotient ((G.inGraph S).connSetoid freePartition ωi) ⊕
      Quotient ((G.outGraph S).connSetoid freePartition ωo) →
      Quotient (G.connSetoid freePartition ω) := fun s =>
    match s with
    | Sum.inl q => Quotient.lift (fun u => Quotient.mk _ u.1)
        (fun u v huv => Quotient.sound ((hin_iff u v).mp huv)) q
    | Sum.inr q => Quotient.lift (fun u => Quotient.mk _ u.1)
        (fun u v huv => Quotient.sound ((hout_iff u v).mp huv)) q
  let e : Quotient (G.connSetoid freePartition ω) ≃
      Quotient ((G.inGraph S).connSetoid freePartition ωi) ⊕
      Quotient ((G.outGraph S).connSetoid freePartition ωo) :=
    { toFun := toSum
      invFun := fromSum
      left_inv := fun q => by
        induction q using Quotient.ind with
        | _ u => by_cases hu : u ∈ S <;> simp [toSum, fromSum, hu]
      right_inv := fun s => by
        cases s with
        | inl q => induction q using Quotient.ind with | _ u => simp [toSum, fromSum, u.2]
        | inr q => induction q using Quotient.ind with | _ u => simp [toSum, fromSum, u.2] }
  rw [Fintype.card_congr e, Fintype.card_sum]

/-- When all crossing edges of `S` are closed, `fkWeight` splits multiplicatively. -/
lemma fkWeight_split_of_no_cross (G : FinGraph V E) (S : Finset V) (p q : ℝ) (ω : Config E)
    (hcr : ∀ e : E, G.isCrossing S e → ω e = false) :
    G.fkWeight freePartition p q ω =
      (G.inGraph S).fkWeight freePartition p q (fun e => ω e.1) *
      (1 - p) ^ (Finset.univ.filter (fun e : E => G.isCrossing S e)).card *
      (G.outGraph S).fkWeight freePartition p q (fun e => ω e.1) := by
  classical
  have ho : openCount ω =
      openCount (fun e : {e : E // G.src e ∈ S ∧ G.dst e ∈ S} => ω e.1) +
      openCount (fun e : {e : E // G.src e ∉ S ∧ G.dst e ∉ S} => ω e.1) := by
    unfold openCount
    let A := Finset.univ.filter (fun e : E => ω e = true ∧ G.src e ∈ S ∧ G.dst e ∈ S)
    let B := Finset.univ.filter (fun e : E => ω e = true ∧ G.src e ∉ S ∧ G.dst e ∉ S)
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr (fun _ _ ⟨_, h1, _⟩ ⟨_, h2, _⟩ => h2 h1)
    have hu : Finset.univ.filter (fun e : E => ω e = true) = A ∪ B := by
      ext e; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro he; by_cases hs : G.src e ∈ S
        · by_cases hd : G.dst e ∈ S
          · exact Or.inl ⟨he, hs, hd⟩
          · have := hcr e (Or.inl ⟨hs, hd⟩); simp [this] at he
        · by_cases hd : G.dst e ∈ S
          · have := hcr e (Or.inr ⟨hs, hd⟩); simp [this] at he
          · exact Or.inr ⟨he, hs, hd⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hcA : A.card = (Finset.univ.filter (fun e : {e : E // G.src e ∈ S ∧ G.dst e ∈ S} => ω e.1 = true)).card := by
      apply Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2.2⟩)
      · intro e he; simp [(Finset.mem_filter.mp he).2.1]
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨e, he⟩ hmem; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2, he⟩, rfl⟩
    have hcB : B.card = (Finset.univ.filter (fun e : {e : E // G.src e ∉ S ∧ G.dst e ∉ S} => ω e.1 = true)).card := by
      apply Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2.2⟩)
      · intro e he; simp [(Finset.mem_filter.mp he).2.1]
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨e, he⟩ hmem; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2, he⟩, rfl⟩
    rw [hu, Finset.card_union_of_disjoint hdisj, hcA, hcB]
  have hE : Fintype.card E =
      Fintype.card {e : E // G.src e ∈ S ∧ G.dst e ∈ S} +
      (Finset.univ.filter (fun e : E => G.isCrossing S e)).card +
      Fintype.card {e : E // G.src e ∉ S ∧ G.dst e ∉ S} := by
    let P1 := Finset.univ.filter (fun e : E => G.src e ∈ S ∧ G.dst e ∈ S)
    let P2 := Finset.univ.filter (fun e : E => G.isCrossing S e)
    let P3 := Finset.univ.filter (fun e : E => G.src e ∉ S ∧ G.dst e ∉ S)
    have hd12 : Disjoint P1 P2 := Finset.disjoint_filter.mpr (fun _ _ ⟨h1, h2⟩ hc => by
      unfold isCrossing at hc; tauto)
    have hd13 : Disjoint P1 P3 := Finset.disjoint_filter.mpr (fun _ _ ⟨h1, _⟩ ⟨h2, _⟩ => h2 h1)
    have hd23 : Disjoint P2 P3 := Finset.disjoint_filter.mpr (fun _ _ hc ⟨h1, h2⟩ => by
      unfold isCrossing at hc; tauto)
    have huniv : (Finset.univ : Finset E) = (P1 ∪ P2) ∪ P3 := by
      ext e; simp only [P1, P2, P3, isCrossing, Finset.mem_univ, Finset.mem_union,
                        Finset.mem_filter, true_and, true_iff]
      by_cases hs : G.src e ∈ S <;> by_cases hd : G.dst e ∈ S
      · left; left; exact ⟨hs, hd⟩
      · left; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨hs, hd⟩⟩
      · left; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨hs, hd⟩⟩
      · right; exact ⟨hs, hd⟩
    have hcard : Fintype.card E = P1.card + P2.card + P3.card := by
      have hd123 : Disjoint (P1 ∪ P2) P3 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
      rw [← Finset.card_univ, huniv, Finset.card_union_of_disjoint hd123,
          Finset.card_union_of_disjoint hd12]
    rw [hcard, Fintype.card_subtype, Fintype.card_subtype]
  have hc : closedCount ω =
      closedCount (fun e : {e : E // G.src e ∈ S ∧ G.dst e ∈ S} => ω e.1) +
      (Finset.univ.filter (fun e : E => G.isCrossing S e)).card +
      closedCount (fun e : {e : E // G.src e ∉ S ∧ G.dst e ∉ S} => ω e.1) := by
    have h1 := openCount_add_closedCount ω
    have h2 := openCount_add_closedCount (fun e : {e : E // G.src e ∈ S ∧ G.dst e ∈ S} => ω e.1)
    have h3 := openCount_add_closedCount (fun e : {e : E // G.src e ∉ S ∧ G.dst e ∉ S} => ω e.1)
    omega
  unfold fkWeight
  rw [ho, hc, G.compCount_split_of_no_cross S ω hcr, pow_add, pow_add, pow_add, pow_add]
  ring

/-- Canonical equivalence splitting `Config E` into `(inEdges, crossing, outEdges)`. -/
def edgeSplitEquiv (G : FinGraph V E) (S : Finset V) :
    (Config {e : E // G.src e ∈ S ∧ G.dst e ∈ S} ×
     Config {e : E // G.isCrossing S e} ×
     Config {e : E // G.src e ∉ S ∧ G.dst e ∉ S}) ≃ Config E where
  toFun := fun ⟨ωi, ωc, ωo⟩ e =>
    if hi : G.src e ∈ S ∧ G.dst e ∈ S then ωi ⟨e, hi⟩
    else if hc : G.isCrossing S e then ωc ⟨e, hc⟩
    else ωo ⟨e, by unfold isCrossing at hc; tauto⟩
  invFun ω := (fun e => ω e.1, fun e => ω e.1, fun e => ω e.1)
  left_inv := fun ⟨ωi, ωc, ωo⟩ => by
    refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_) (funext fun e => ?_))
    · simp [e.2]
    · have hni : ¬ (G.src e.1 ∈ S ∧ G.dst e.1 ∈ S) := by
        have := e.2; unfold isCrossing at this; tauto
      simp [hni, e.2]
    · have hni : ¬ (G.src e.1 ∈ S ∧ G.dst e.1 ∈ S) := by have := e.2; tauto
      have hnc : ¬ G.isCrossing S e.1 := by unfold isCrossing; have := e.2; tauto
      simp [hni, hnc]
  right_inv ω := by
    funext e
    by_cases hi : G.src e ∈ S ∧ G.dst e ∈ S
    · simp [hi]
    · by_cases hc : G.isCrossing S e
      · simp [hi, hc]
      · simp [hi, hc]

lemma edgeSplitEquiv_in (G : FinGraph V E) (S : Finset V)
    (ωi : Config {e : E // G.src e ∈ S ∧ G.dst e ∈ S})
    (ωc : Config {e : E // G.isCrossing S e})
    (ωo : Config {e : E // G.src e ∉ S ∧ G.dst e ∉ S})
    (e : E) (he : G.src e ∈ S ∧ G.dst e ∈ S) :
    G.edgeSplitEquiv S (ωi, ωc, ωo) e = ωi ⟨e, he⟩ := by
  simp [edgeSplitEquiv, he]

lemma edgeSplitEquiv_cross (G : FinGraph V E) (S : Finset V)
    (ωi : Config {e : E // G.src e ∈ S ∧ G.dst e ∈ S})
    (ωc : Config {e : E // G.isCrossing S e})
    (ωo : Config {e : E // G.src e ∉ S ∧ G.dst e ∉ S})
    (e : E) (he : G.isCrossing S e) :
    G.edgeSplitEquiv S (ωi, ωc, ωo) e = ωc ⟨e, he⟩ := by
  have hni : ¬ (G.src e ∈ S ∧ G.dst e ∈ S) := by
    unfold isCrossing at he; by_cases hs : G.src e ∈ S <;> by_cases hd : G.dst e ∈ S <;> tauto
  simp [edgeSplitEquiv, hni, he]

lemma edgeSplitEquiv_out (G : FinGraph V E) (S : Finset V)
    (ωi : Config {e : E // G.src e ∈ S ∧ G.dst e ∈ S})
    (ωc : Config {e : E // G.isCrossing S e})
    (ωo : Config {e : E // G.src e ∉ S ∧ G.dst e ∉ S})
    (e : E) (he : G.src e ∉ S ∧ G.dst e ∉ S) :
    G.edgeSplitEquiv S (ωi, ωc, ωo) e = ωo ⟨e, he⟩ := by
  have hni : ¬ (G.src e ∈ S ∧ G.dst e ∈ S) := fun ⟨h, _⟩ => he.1 h
  have hnc : ¬ G.isCrossing S e := by unfold isCrossing; tauto
  simp [edgeSplitEquiv, hni, hnc]

/-- Domain Markov property for `clusterUnion`:
conditioning on `C_U = S` under `φ^K` leaves `ω|_{E(V \ S)}` distributed as `φ^{K ∪ S}`. -/
theorem delExpect_clusterUnion_eq (G : FinGraph V E) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq : 0 < q)
    (K U S : Finset V) (H : Config E → ℝ)
    (hH_out : ∀ ω₁ ω₂ : Config E, (∀ e : E, ¬ G.isIncident S e → ω₁ e = ω₂ e) → H ω₁ = H ω₂) :
    G.delExpect p q K (fun ω => if G.clusterUnion ω U = S then H ω else 0) =
      G.delExpect p q K (fun ω => if G.clusterUnion ω U = S then 1 else 0) *
      G.delExpect p q (K ∪ S) H := by
  classical
  let Ein := {e : E // G.src e ∈ S ∧ G.dst e ∈ S}
  let Ec := {e : E // G.isCrossing S e}
  let Eout := {e : E // G.src e ∉ S ∧ G.dst e ∉ S}
  let comb := G.edgeSplitEquiv S
  let extOut (ωo : Config Eout) : Config E := comb (fun _ => false, fun _ => false, ωo)
  have hH_eq : ∀ ωi ωc ωo, H (comb (ωi, ωc, ωo)) = H (extOut ωo) := fun ωi ωc ωo => by
    apply hH_out; intro e hni
    have h1 : ¬ (G.src e ∈ S ∧ G.dst e ∈ S) := fun ⟨hs, _⟩ => hni (Or.inl hs)
    have h2 : ¬ G.isCrossing S e := fun hc => by unfold isCrossing at hc; unfold isIncident at hni; tauto
    simp [comb, extOut, edgeSplitEquiv, h1, h2]
  by_cases hUS : U ⊆ S
  · let P_in (ωi : Config Ein) : Prop :=
      (∀ e : Ein, G.isIncident K e.1 → ωi e = false) ∧
      G.clusterUnion (comb (ωi, fun _ => false, fun _ => false)) U = S
    let P_out (ωo : Config Eout) : Prop :=
      ∀ e : Eout, G.isIncident K e.1 → ωo e = false
    have hvalid : ∀ ωi ωc ωo,
        (G.clusterUnion (comb (ωi, ωc, ωo)) U = S ∧ ∀ e : E, G.isIncident K e → comb (ωi, ωc, ωo) e = false) ↔
        P_in ωi ∧ ωc = (fun _ => false) ∧ P_out ωo := by
      intro ωi ωc ωo; constructor
      · rintro ⟨hcu, hdel⟩
        have hωc : ωc = (fun _ => false) := by
          funext ⟨e, hce⟩; by_contra hne
          have htrue : ωc ⟨e, hce⟩ = true := by cases h : ωc ⟨e, hce⟩ <;> simp_all
          have hni : ¬ (G.src e ∈ S ∧ G.dst e ∈ S) := by unfold isCrossing at hce; tauto
          have he_true : comb (ωi, ωc, ωo) e = true := by simp [comb, edgeSplitEquiv, hni, hce, htrue]
          rcases hce with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · rw [← hcu, mem_clusterUnion_iff] at hs
            rcases hs with ⟨v, hv, hvs⟩
            have hd_in : G.dst e ∈ S := by
              rw [← hcu, mem_clusterUnion_iff]
              exact ⟨v, hv, Relation.EqvGen.trans _ _ _ hvs (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he_true, Or.inl ⟨rfl, rfl⟩⟩))⟩
            exact hd hd_in
          · rw [← hcu, mem_clusterUnion_iff] at hd
            rcases hd with ⟨v, hv, hvd⟩
            have hs_in : G.src e ∈ S := by
              rw [← hcu, mem_clusterUnion_iff]
              exact ⟨v, hv, Relation.EqvGen.trans _ _ _ hvd (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he_true, Or.inr ⟨rfl, rfl⟩⟩))⟩
            exact hs hs_in
        subst hωc
        refine ⟨⟨fun e he => by simpa [comb, edgeSplitEquiv, e.2] using hdel e.1 he, ?_⟩, rfl,
          fun e he => by
            have hni : ¬ (G.src e.1 ∈ S ∧ G.dst e.1 ∈ S) := fun ⟨h, _⟩ => e.2.1 h
            have hnc : ¬ G.isCrossing S e.1 := fun hc => by rcases hc with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact e.2.1 h; exact e.2.2 h]
            simpa [comb, edgeSplitEquiv, hni, hnc] using hdel e.1 he⟩
        -- Same `clusterUnion` invariance under `ωo`!
        have heq_cu : G.clusterUnion (comb (ωi, fun _ => false, fun _ => false)) U =
            G.clusterUnion (comb (ωi, fun _ => false, ωo)) U := by
          ext u; rw [mem_clusterUnion_iff, mem_clusterUnion_iff]
          have hcr1 : ∀ e : E, G.isCrossing S e → comb (ωi, fun _ => false, ωo) e = false := fun e hc =>
            G.edgeSplitEquiv_cross S ωi (fun _ => false) ωo e hc
          constructor
          · rintro ⟨v, hv, hc⟩; refine ⟨v, hv, G.connRel_mono_of_le le_rfl (fun e he => ?_) hc⟩
            by_cases hi : G.src e ∈ S ∧ G.dst e ∈ S
            · rw [G.edgeSplitEquiv_in S ωi (fun _ => false) (fun _ => false) e hi] at he
              rw [G.edgeSplitEquiv_in S ωi (fun _ => false) ωo e hi]; exact he
            · by_cases hcr : G.isCrossing S e
              · rw [G.edgeSplitEquiv_cross S _ _ _ e hcr] at he; simp at he
              · have ho : G.src e ∉ S ∧ G.dst e ∉ S := by unfold isCrossing at hcr; tauto
                rw [G.edgeSplitEquiv_out S _ _ _ e ho] at he; simp at he
          · rintro ⟨v, hv, hc⟩; refine ⟨v, hv, ?_⟩
            suffices hs : ∀ {a b : V}, G.connRel freePartition (comb (ωi, fun _ => false, ωo)) a b →
                a ∈ S → G.connRel freePartition (comb (ωi, fun _ => false, fun _ => false)) a b from hs hc (hUS hv)
            intro a b hab; induction hab with
            | rel x y hxy =>
              intro hx; rcases hxy with hbot | ⟨e, he, hend⟩
              · subst hbot; exact Relation.EqvGen.refl _
              · have hy : y ∈ S := (G.connRel_crossing_false hcr1 (Relation.EqvGen.rel x y (Or.inr ⟨e, he, hend⟩))).mp hx
                have hi : G.src e ∈ S ∧ G.dst e ∈ S := by
                  rcases hend with ⟨hs, hd⟩ | ⟨hs, hd⟩
                  · exact ⟨hs.symm ▸ hx, hd.symm ▸ hy⟩
                  · exact ⟨hs.symm ▸ hy, hd.symm ▸ hx⟩
                exact Relation.EqvGen.rel x y (Or.inr ⟨e, by
                  rw [G.edgeSplitEquiv_in S _ _ _ e hi]
                  rwa [G.edgeSplitEquiv_in S _ _ _ e hi] at he, hend⟩)
            | refl _ => intro _; exact Relation.EqvGen.refl _
            | symm x y hxy ih =>
              intro hy; exact Relation.EqvGen.symm _ _ (ih ((G.connRel_crossing_false hcr1 hxy).mpr hy))
            | trans x y z hxy _ ih1 ih2 =>
              intro hx; exact Relation.EqvGen.trans _ _ _ (ih1 hx) (ih2 ((G.connRel_crossing_false hcr1 hxy).mp hx))
        exact heq_cu.trans hcu
      · rintro ⟨⟨hdi, hcui⟩, rfl, hdo⟩
        refine ⟨?_, fun e he => ?_⟩
        · have heq_cu : G.clusterUnion (comb (ωi, fun _ => false, ωo)) U =
              G.clusterUnion (comb (ωi, fun _ => false, fun _ => false)) U := by
            ext u; rw [mem_clusterUnion_iff, mem_clusterUnion_iff]
            have hcr1 : ∀ e : E, G.isCrossing S e → comb (ωi, fun _ => false, ωo) e = false := fun e hc =>
              G.edgeSplitEquiv_cross S ωi (fun _ => false) ωo e hc
            constructor
            · rintro ⟨v, hv, hc⟩; refine ⟨v, hv, ?_⟩
              suffices hs : ∀ {a b : V}, G.connRel freePartition (comb (ωi, fun _ => false, ωo)) a b →
                  a ∈ S → G.connRel freePartition (comb (ωi, fun _ => false, fun _ => false)) a b from hs hc (hUS hv)
              intro a b hab; induction hab with
              | rel x y hxy =>
                intro hx; rcases hxy with hbot | ⟨e, he, hend⟩
                · subst hbot; exact Relation.EqvGen.refl _
                · have hy : y ∈ S := (G.connRel_crossing_false hcr1 (Relation.EqvGen.rel x y (Or.inr ⟨e, he, hend⟩))).mp hx
                  have hi : G.src e ∈ S ∧ G.dst e ∈ S := by
                    rcases hend with ⟨hs, hd⟩ | ⟨hs, hd⟩
                    · exact ⟨hs.symm ▸ hx, hd.symm ▸ hy⟩
                    · exact ⟨hs.symm ▸ hy, hd.symm ▸ hx⟩
                  exact Relation.EqvGen.rel x y (Or.inr ⟨e, by
                    rw [G.edgeSplitEquiv_in S _ _ _ e hi]
                    rwa [G.edgeSplitEquiv_in S _ _ _ e hi] at he, hend⟩)
              | refl _ => intro _; exact Relation.EqvGen.refl _
              | symm x y hxy ih =>
                intro hy; exact Relation.EqvGen.symm _ _ (ih ((G.connRel_crossing_false hcr1 hxy).mpr hy))
              | trans x y z hxy _ ih1 ih2 =>
                intro hx; exact Relation.EqvGen.trans _ _ _ (ih1 hx) (ih2 ((G.connRel_crossing_false hcr1 hxy).mp hx))
            · rintro ⟨v, hv, hc⟩; refine ⟨v, hv, G.connRel_mono_of_le le_rfl (fun e he => ?_) hc⟩
              by_cases hi : G.src e ∈ S ∧ G.dst e ∈ S
              · rw [G.edgeSplitEquiv_in S _ _ _ e hi] at he ⊢; exact he
              · by_cases hcr : G.isCrossing S e
                · rw [G.edgeSplitEquiv_cross S _ _ _ e hcr] at he; simp at he
                · have ho : G.src e ∉ S ∧ G.dst e ∉ S := by unfold isCrossing at hcr; tauto
                  rw [G.edgeSplitEquiv_out S _ _ _ e ho] at he; simp at he
          exact heq_cu.trans hcui
        · by_cases hi : G.src e ∈ S ∧ G.dst e ∈ S
          · simpa [comb, edgeSplitEquiv, hi] using hdi ⟨e, hi⟩ he
          · by_cases hcr : G.isCrossing S e
            · simp [comb, edgeSplitEquiv, hi, hcr]
            · have ho : G.src e ∉ S ∧ G.dst e ∉ S := by unfold isCrossing at hcr; tauto
              simpa [comb, edgeSplitEquiv, hi, hcr] using hdo ⟨e, ho⟩ he
    -- Factor numerator, event prob, and delExpect (K ∪ S) via `edgeSplitEquiv`!
    let wIn (ωi : Config Ein) : ℝ :=
      if P_in ωi then (G.inGraph S).fkWeight freePartition p q ωi * (1 - p) ^ (Finset.univ : Finset Ec).card else 0
    let wOut (ωo : Config Eout) : ℝ :=
      if P_out ωo then (G.outGraph S).fkWeight freePartition p q ωo else 0
    have hZout_pos : 0 < ∑ ωo : Config Eout, wOut ωo := by
      have h0 : 0 < wOut (fun _ => false) := by
        dsimp [wOut]; rw [if_pos (fun _ _ => rfl)]; unfold fkWeight
        have ho : openCount (fun _ : Eout => false) = 0 := by simp [openCount]
        simp only [ho, pow_zero, one_mul]; have : 0 < 1 - p := sub_pos.mpr hp1; positivity
      exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun ωo _ => by
        dsimp [wOut]; split_ifs
        · exact (G.outGraph S).fkWeight_nonneg freePartition hp0 hp1.le hq.le ωo
        · exact le_rfl) (Finset.mem_univ _))
    have hsum_num : ∀ g : Config Eout → ℝ,
        ∑ ω : Config E, G.delProb p q K ω * (if G.clusterUnion ω U = S then g (fun e => ω e.1) else 0) =
        ((∑ ωi : Config Ein, wIn ωi) / G.delZ p q K) * (∑ ωo : Config Eout, wOut ωo * g ωo) := by
      intro g
      rw [← Equiv.sum_comp comb, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hterm : ∀ ωi : Config Ein,
          ∑ ωc : Config Ec, ∑ ωo : Config Eout,
            G.delProb p q K (comb (ωi, ωc, ωo)) *
              (if G.clusterUnion (comb (ωi, ωc, ωo)) U = S then g ωo else 0) =
          wIn ωi / G.delZ p q K * ∑ ωo : Config Eout, wOut ωo * g ωo := by
        intro ωi
        have hstep : ∀ ωc : Config Ec,
            ∑ ωo : Config Eout,
              G.delProb p q K (comb (ωi, ωc, ωo)) *
                (if G.clusterUnion (comb (ωi, ωc, ωo)) U = S then g ωo else 0) =
            if ωc = (fun _ => false) then wIn ωi / G.delZ p q K * ∑ ωo : Config Eout, wOut ωo * g ωo else 0 := by
          intro ωc
          by_cases hωc : ωc = (fun _ => false)
          · subst hωc; rw [if_pos rfl, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun ωo _ => ?_)
            unfold delProb delWeight
            have hcr : ∀ e : E, G.isCrossing S e → comb (ωi, fun _ => false, ωo) e = false := fun e hc => by
              have hni : ¬ (G.src e ∈ S ∧ G.dst e ∈ S) := by unfold isCrossing at hc; tauto
              simp [comb, edgeSplitEquiv, hni, hc]
            have hsp := G.fkWeight_split_of_no_cross S p q (comb (ωi, fun _ => false, ωo)) hcr
            have hrest_i : (fun e : Ein => comb (ωi, fun _ => false, ωo) e.1) = ωi := by
              funext e; simp [comb, edgeSplitEquiv, e.2]
            have hrest_o : (fun e : Eout => comb (ωi, fun _ => false, ωo) e.1) = ωo :=
              funext fun e => G.edgeSplitEquiv_out S ωi (fun _ => false) ωo e.1 e.2
            rw [hrest_i, hrest_o] at hsp
            by_cases hpi : P_in ωi <;> by_cases hpo : P_out ωo
            · have hv := (hvalid ωi (fun _ => false) ωo).mpr ⟨hpi, rfl, hpo⟩
              rw [if_pos hv.2, if_pos hv.1, hsp]; dsimp [wIn, wOut]
              rw [if_pos hpi, if_pos hpo]
              have hEc_card : ∀ (inst : DecidablePred (G.isCrossing S)),
                  (@Finset.filter E (G.isCrossing S) inst Finset.univ).card = (Finset.univ : Finset Ec).card := by
                intro inst; rw [Finset.card_univ]
                exact (Fintype.card_subtype (G.isCrossing S)).symm
              rw [hEc_card _, Finset.card_univ]
              ring
            · have hnv : ¬ (G.clusterUnion (comb (ωi, fun _ => false, ωo)) U = S ∧
                  ∀ e : E, G.isIncident K e → comb (ωi, fun _ => false, ωo) e = false) := fun h =>
                hpo ((hvalid ωi (fun _ => false) ωo).mp h).2.2
              dsimp [wOut]; rw [if_neg hpo, zero_mul, mul_zero]
              by_cases hcu : G.clusterUnion (comb (ωi, fun _ => false, ωo)) U = S
              · have hnd : ¬ ∀ e : E, G.isIncident K e → comb (ωi, fun _ => false, ωo) e = false := fun hd => hnv ⟨hcu, hd⟩
                rw [if_neg hnd, zero_div, zero_mul]
              · rw [if_neg hcu, mul_zero]
            · have hnv : ¬ (G.clusterUnion (comb (ωi, fun _ => false, ωo)) U = S ∧
                  ∀ e : E, G.isIncident K e → comb (ωi, fun _ => false, ωo) e = false) := fun h =>
                hpi ((hvalid ωi (fun _ => false) ωo).mp h).1
              dsimp [wIn]; rw [if_neg hpi, zero_div, zero_mul]
              by_cases hcu : G.clusterUnion (comb (ωi, fun _ => false, ωo)) U = S
              · have hnd : ¬ ∀ e : E, G.isIncident K e → comb (ωi, fun _ => false, ωo) e = false := fun hd => hnv ⟨hcu, hd⟩
                rw [if_neg hnd, zero_div, zero_mul]
              · rw [if_neg hcu, mul_zero]
            · have hnv : ¬ (G.clusterUnion (comb (ωi, fun _ => false, ωo)) U = S ∧
                  ∀ e : E, G.isIncident K e → comb (ωi, fun _ => false, ωo) e = false) := fun h =>
                hpi ((hvalid ωi (fun _ => false) ωo).mp h).1
              dsimp [wIn]; rw [if_neg hpi, zero_div, zero_mul]
              by_cases hcu : G.clusterUnion (comb (ωi, fun _ => false, ωo)) U = S
              · have hnd : ¬ ∀ e : E, G.isIncident K e → comb (ωi, fun _ => false, ωo) e = false := fun hd => hnv ⟨hcu, hd⟩
                rw [if_neg hnd, zero_div, zero_mul]
              · rw [if_neg hcu, mul_zero]
          · rw [if_neg hωc]; apply Finset.sum_eq_zero; intro ωo _
            unfold delProb delWeight
            by_cases hcu : G.clusterUnion (comb (ωi, ωc, ωo)) U = S
            · have hnd : ¬ ∀ e : E, G.isIncident K e → comb (ωi, ωc, ωo) e = false := fun hd =>
                hωc ((hvalid ωi ωc ωo).mp ⟨hcu, hd⟩).2.1
              rw [if_neg hnd, zero_div, zero_mul]
            · rw [if_neg hcu, mul_zero]
        have hsum_c : ∑ ωc : Config Ec,
            (if ωc = (fun _ => false) then wIn ωi / G.delZ p q K * ∑ ωo : Config Eout, wOut ωo * g ωo else 0) =
            wIn ωi / G.delZ p q K * ∑ ωo : Config Eout, wOut ωo * g ωo := by simp
        simp_rw [hstep]; exact hsum_c
      have hLHS_r : ∑ ωi : Config Ein, ∑ ωc : Config Ec, ∑ ωo : Config Eout,
          G.delProb p q K (comb (ωi, ωc, ωo)) *
            (if G.clusterUnion (comb (ωi, ωc, ωo)) U = S then g (fun e => comb (ωi, ωc, ωo) e.1) else 0) =
          ∑ ωi : Config Ein, ∑ ωc : Config Ec, ∑ ωo : Config Eout,
            G.delProb p q K (comb (ωi, ωc, ωo)) *
              (if G.clusterUnion (comb (ωi, ωc, ωo)) U = S then g ωo else 0) := by
        refine Finset.sum_congr rfl fun ωi _ => Finset.sum_congr rfl fun ωc _ => Finset.sum_congr rfl fun ωo _ => ?_
        have hrest_o : (fun e : Eout => comb (ωi, ωc, ωo) e.1) = ωo := by
          funext e
          have hni : ¬ (G.src e.1 ∈ S ∧ G.dst e.1 ∈ S) := fun ⟨h, _⟩ => e.2.1 h
          have hnc : ¬ G.isCrossing S e.1 := fun hc => by rcases hc with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact e.2.1 h; exact e.2.2 h]
          exact G.edgeSplitEquiv_out _ _ _ _ _ e.2
        rw [hrest_o]
      rw [hLHS_r]
      simp_rw [hterm]
      rw [← Finset.sum_mul, ← Finset.sum_div]
    have hH_eq_out : ∀ ω : Config E, H ω = H (extOut (fun e => ω e.1)) := fun ω => by
      apply hH_out; intro e hni
      have h1 : ¬ (G.src e ∈ S ∧ G.dst e ∈ S) := fun ⟨hs, _⟩ => hni (Or.inl hs)
      have h2 : ¬ G.isCrossing S e := fun hc => by unfold isCrossing at hc; unfold isIncident at hni; tauto
      simp [comb, extOut, edgeSplitEquiv, h1, h2]
    have hKS_expect : G.delExpect p q (K ∪ S) H =
        (∑ ωo : Config Eout, wOut ωo * H (extOut ωo)) / (∑ ωo : Config Eout, wOut ωo) := by
      have hwt_KS : ∀ ωi ωc ωo,
          G.delWeight p q (K ∪ S) (comb (ωi, ωc, ωo)) =
          if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then
            (G.inGraph S).fkWeight freePartition p q (fun _ => false) *
              (1 - p) ^ (Finset.univ : Finset Ec).card * wOut ωo
          else 0 := by
        intro ωi ωc ωo; unfold delWeight
        have hdel_iff : (∀ e : E, G.isIncident (K ∪ S) e → comb (ωi, ωc, ωo) e = false) ↔
            ωi = (fun _ => false) ∧ ωc = (fun _ => false) ∧ P_out ωo := by
          constructor
          · intro h; refine ⟨funext fun e => by
                have := h e.1 ((G.isIncident_union K S e.1).mpr (Or.inr (Or.inl e.2.1)))
                rwa [G.edgeSplitEquiv_in S ωi ωc ωo e.1 e.2] at this,
              funext fun e => by
                have hincS : G.isIncident S e.1 := by
                  rcases e.2 with ⟨hs, _⟩ | ⟨_, hd⟩ <;> [exact Or.inl hs; exact Or.inr hd]
                have := h e.1 ((G.isIncident_union K S e.1).mpr (Or.inr hincS))
                rwa [G.edgeSplitEquiv_cross S ωi ωc ωo e.1 e.2] at this,
              fun e he => by
                have := h e.1 ((G.isIncident_union K S e.1).mpr (Or.inl he))
                rwa [G.edgeSplitEquiv_out S ωi ωc ωo e.1 e.2] at this⟩
          · rintro ⟨rfl, rfl, hpo⟩ e hinc
            by_cases hi : G.src e ∈ S ∧ G.dst e ∈ S
            · exact G.edgeSplitEquiv_in S _ _ _ e hi
            · by_cases hc : G.isCrossing S e
              · exact G.edgeSplitEquiv_cross S _ _ _ e hc
              · have ho : G.src e ∉ S ∧ G.dst e ∉ S := by unfold isCrossing at hc; tauto
                have hincK : G.isIncident K e :=
                  ((G.isIncident_union K S e).mp hinc).resolve_right (by unfold isIncident; tauto)
                rw [G.edgeSplitEquiv_out S _ _ _ e ho]; exact hpo ⟨e, ho⟩ hincK
        by_cases hcond : ωi = (fun _ => false) ∧ ωc = (fun _ => false)
        · rcases hcond with ⟨rfl, rfl⟩
          rw [if_pos (And.intro rfl rfl)]
          have hcr : ∀ e : E, G.isCrossing S e → comb (fun _ => false, fun _ => false, ωo) e = false := fun e hc => by
            have hni : ¬ (G.src e ∈ S ∧ G.dst e ∈ S) := by unfold isCrossing at hc; tauto
            simp [comb, edgeSplitEquiv, hni, hc]
          have hsp := G.fkWeight_split_of_no_cross S p q (comb (fun _ => false, fun _ => false, ωo)) hcr
          have hri : (fun e : Ein => comb (fun _ => false, fun _ => false, ωo) e.1) = (fun _ => false) := by
            funext e; simp [comb, edgeSplitEquiv, e.2]
          have hro : (fun e : Eout => comb (fun _ => false, fun _ => false, ωo) e.1) = ωo := by
            funext e
            have hni : ¬ (G.src e.1 ∈ S ∧ G.dst e.1 ∈ S) := fun ⟨h, _⟩ => e.2.1 h
            have hnc : ¬ G.isCrossing S e.1 := fun hc => by rcases hc with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact e.2.1 h; exact e.2.2 h]
            exact G.edgeSplitEquiv_out _ _ _ _ _ e.2
          rw [hri, hro] at hsp
          by_cases hpo : P_out ωo
          · rw [if_pos (hdel_iff.mpr ⟨rfl, rfl, hpo⟩), hsp]; dsimp [wOut]; rw [if_pos hpo]
            have hEc_card : ∀ (inst : DecidablePred (G.isCrossing S)),
                (@Finset.filter E (G.isCrossing S) inst Finset.univ).card = (Finset.univ : Finset Ec).card := by
              intro inst; rw [Finset.card_univ]
              exact (Fintype.card_subtype (G.isCrossing S)).symm
            rw [hEc_card _, Finset.card_univ]
          · rw [if_neg (fun h => hpo (hdel_iff.mp h).2.2)]; dsimp [wOut]; rw [if_neg hpo, mul_zero]
        · rw [if_neg hcond, if_neg (fun h => hcond ⟨(hdel_iff.mp h).1, (hdel_iff.mp h).2.1⟩)]
      set C := (G.inGraph S).fkWeight freePartition p q (fun _ => false) * (1 - p) ^ (Finset.univ : Finset Ec).card
      have hC_pos : 0 < C := by
        dsimp [C]; unfold fkWeight
        have ho : openCount (fun _ : Ein => false) = 0 := by simp [openCount]
        have h1p : 0 < 1 - p := sub_pos.mpr hp1
        rw [ho, pow_zero, one_mul]
        exact mul_pos (mul_pos (pow_pos h1p _) (pow_pos hq _)) (pow_pos h1p _)
      have hZ_eq : G.delZ p q (K ∪ S) = C * ∑ ωo : Config Eout, wOut ωo := by
        unfold delZ; rw [← Equiv.sum_comp comb, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, hwt_KS]
        have : ∀ (ωi : Config Ein) (ωc : Config Ec), ∑ ωo : Config Eout, (if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * wOut ωo else 0) =
            if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * ∑ ωo : Config Eout, wOut ωo else 0 := by
          intro ωi ωc
          by_cases hc : ωi = (fun _ => false) ∧ ωc = (fun _ => false)
          · simp only [hc.1, hc.2, and_self, ↓reduceIte]; exact (Finset.mul_sum _ _ _).symm
          · simp [hc]
        rw [show (∑ ωi : Config Ein, ∑ ωc : Config Ec, ∑ ωo : Config Eout,
              if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * wOut ωo else 0) =
            ∑ ωi : Config Ein, ∑ ωc : Config Ec,
              if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * ∑ ωo : Config Eout, wOut ωo else 0 from
          Finset.sum_congr rfl fun ωi _ => Finset.sum_congr rfl fun ωc _ => this ωi ωc]
        rw [show (∑ ωi : Config Ein, ∑ ωc : Config Ec,
            if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * ∑ ωo : Config Eout, wOut ωo else 0) =
            C * ∑ ωo : Config Eout, wOut ωo by
          rw [Finset.sum_eq_single (fun _ => false)
            (fun ωi _ hne => Finset.sum_eq_zero fun ωc _ => by simp [hne]) (by simp)]
          rw [Finset.sum_eq_single (fun _ => false) (fun ωc _ hne => by simp [hne]) (by simp)]
          simp]
      unfold delExpect delProb
      have hnum_eq : ∑ ω : Config E, G.delWeight p q (K ∪ S) ω / G.delZ p q (K ∪ S) * H ω =
          (∑ ω : Config E, G.delWeight p q (K ∪ S) ω * H ω) / G.delZ p q (K ∪ S) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hnum_eq, ← Equiv.sum_comp comb, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hwt_KS, hH_eq]
      have : ∀ (ωi : Config Ein) (ωc : Config Ec), ∑ ωo : Config Eout,
          (if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * wOut ωo else 0) * H (extOut ωo) =
          if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * ∑ ωo : Config Eout, wOut ωo * H (extOut ωo) else 0 := by
        intro ωi ωc
        by_cases hc : ωi = (fun _ => false) ∧ ωc = (fun _ => false)
        · simp only [hc.1, hc.2, and_self, ↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        · simp [hc]
      rw [show (∑ ωi : Config Ein, ∑ ωc : Config Ec, ∑ ωo : Config Eout,
            (if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * wOut ωo else 0) * H (extOut ωo)) =
          ∑ ωi : Config Ein, ∑ ωc : Config Ec,
            if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * ∑ ωo : Config Eout, wOut ωo * H (extOut ωo) else 0 from
        Finset.sum_congr rfl fun ωi _ => Finset.sum_congr rfl fun ωc _ => this ωi ωc]
      rw [show (∑ ωi : Config Ein, ∑ ωc : Config Ec,
          if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * ∑ ωo : Config Eout, wOut ωo * H (extOut ωo) else 0) =
          C * ∑ ωo : Config Eout, wOut ωo * H (extOut ωo) by
        rw [Finset.sum_eq_single (fun _ => false)
          (fun ωi _ hne => Finset.sum_eq_zero fun ωc _ => by simp [hne]) (by simp)]
        rw [Finset.sum_eq_single (fun _ => false) (fun ωc _ hne => by simp [hne]) (by simp)]
        simp]
      rw [hZ_eq, mul_div_mul_left _ _ hC_pos.ne']
    have hL := hsum_num (fun ωo => H (extOut ωo))
    have hP := hsum_num (fun _ => (1 : ℝ))
    simp_rw [← hH_eq_out] at hL
    rw [hKS_expect]; unfold delExpect
    rw [hL, hP]
    simp only [mul_one]
    have hZout_ne : ∑ ωo : Config Eout, wOut ωo ≠ 0 := hZout_pos.ne'
    field_simp
  · -- If ¬(U ⊆ S), then clusterUnion ω U = S is impossible (since U ⊆ clusterUnion ω U).
    have himp : ∀ ω : Config E, G.clusterUnion ω U ≠ S := fun ω h =>
      hUS (h ▸ G.subset_clusterUnion ω U)
    unfold delExpect; simp [himp]

/-! ### Conditional FK laws given partial edge configurations -/

/-- Unnormalized weight of `φ^K` conditioned on `ω|_Q = σ|_Q`. -/
noncomputable def condDelWeight (G : FinGraph V E) (p q : ℝ) (K : Finset V)
    (Q : Finset E) (σ : Config E) (ω : Config E) : ℝ :=
  if ∀ e ∈ Q, ω e = σ e then G.delWeight p q K ω else 0

/-- Partition function of `φ^K` conditioned on `ω|_Q = σ|_Q`. -/
noncomputable def condDelZ (G : FinGraph V E) (p q : ℝ) (K : Finset V)
    (Q : Finset E) (σ : Config E) : ℝ :=
  ∑ ω : Config E, G.condDelWeight p q K Q σ ω

/-- Probability mass function of `φ^K` conditioned on `ω|_Q = σ|_Q`. -/
noncomputable def condDelProb (G : FinGraph V E) (p q : ℝ) (K : Finset V)
    (Q : Finset E) (σ : Config E) (ω : Config E) : ℝ :=
  G.condDelWeight p q K Q σ ω / G.condDelZ p q K Q σ

/-- Expectation under `φ^K` conditioned on `ω|_Q = σ|_Q`. -/
noncomputable def condDelExpect (G : FinGraph V E) (p q : ℝ) (K : Finset V)
    (Q : Finset E) (σ : Config E) (f : Config E → ℝ) : ℝ :=
  ∑ ω : Config E, G.condDelProb p q K Q σ ω * f ω

/-- Conditional open probability of edge `e` under `φ^K` given `ω|_Q = σ|_Q`. -/
noncomputable def condEdgeProb (G : FinGraph V E) (p q : ℝ) (K : Finset V)
    (Q : Finset E) (σ : Config E) (e : E) : ℝ :=
  G.condDelExpect p q K Q σ (fun ω => if ω e then 1 else 0)

/-- Consistency of partial configuration `σ` on `Q` with deletion of `K`. -/
def isConsistent (G : FinGraph V E) (K : Finset V) (Q : Finset E) (σ : Config E) : Prop :=
  ∀ e ∈ Q, G.isIncident K e → σ e = false

lemma condDelZ_pos (G : FinGraph V E) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    {K : Finset V} {Q : Finset E} {σ : Config E} (hcons : G.isConsistent K Q σ) :
    0 < G.condDelZ p q K Q σ := by
  let ω₀ : Config E := fun e => if e ∈ Q then σ e else false
  have hmatch : ∀ e ∈ Q, ω₀ e = σ e := fun e he => by simp [ω₀, he]
  have hdel : ∀ e : E, G.isIncident K e → ω₀ e = false := fun e he => by
    by_cases hQ : e ∈ Q
    · simpa [ω₀, hQ] using hcons e hQ he
    · simp [ω₀, hQ]
  have hpos : 0 < G.condDelWeight p q K Q σ ω₀ := by
    unfold condDelWeight delWeight; rw [if_pos hmatch, if_pos hdel]
    exact G.fkWeight_pos freePartition hp0 hp1 hq ω₀
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun ω _ => by
    unfold condDelWeight delWeight; split_ifs
    · exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq.le ω
    · exact le_rfl
    · exact le_rfl) (Finset.mem_univ ω₀))

lemma condDelProb_nonneg (G : FinGraph V E) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    {K : Finset V} {Q : Finset E} {σ : Config E} (hcons : G.isConsistent K Q σ) (ω : Config E) :
    0 ≤ G.condDelProb p q K Q σ ω := by
  unfold condDelProb; apply div_nonneg _ (G.condDelZ_pos hp0 hp1 hq hcons).le
  unfold condDelWeight delWeight; split_ifs
  · exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq.le ω
  · exact le_rfl
  · exact le_rfl

lemma sum_condDelProb_eq_one (G : FinGraph V E) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    {K : Finset V} {Q : Finset E} {σ : Config E} (hcons : G.isConsistent K Q σ) :
    ∑ ω : Config E, G.condDelProb p q K Q σ ω = 1 := by
  unfold condDelProb; rw [← Finset.sum_div]; exact div_self (G.condDelZ_pos hp0 hp1 hq hcons).ne'

lemma condDelExpect_empty_Q (G : FinGraph V E) (p q : ℝ) (K : Finset V) (σ : Config E)
    (f : Config E → ℝ) : G.condDelExpect p q K ∅ σ f = G.delExpect p q K f := by
  unfold condDelExpect condDelProb condDelZ condDelWeight delExpect delProb delZ; simp

lemma condDelExpect_univ_Q (G : FinGraph V E) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    {K : Finset V} {σ : Config E} (hcons : G.isConsistent K Finset.univ σ) (f : Config E → ℝ) :
    G.condDelExpect p q K Finset.univ σ f = f σ := by
  have hmatch : ∀ ω : Config E, (∀ e ∈ (Finset.univ : Finset E), ω e = σ e) ↔ ω = σ := by
    intro ω; simp [funext_iff]
  have hdel : ∀ e : E, G.isIncident K e → σ e = false := fun e he => hcons e (Finset.mem_univ e) he
  have hpos : 0 < G.fkWeight freePartition p q σ := G.fkWeight_pos freePartition hp0 hp1 hq σ
  unfold condDelExpect condDelProb condDelZ condDelWeight delWeight
  simp_rw [hmatch]
  have hw : ∀ ω : Config E,
      (if ω = σ then if ∀ e : E, G.isIncident K e → ω e = false then G.fkWeight freePartition p q ω else 0 else 0) =
      if ω = σ then G.fkWeight freePartition p q σ else 0 := fun ω => by
    by_cases h : ω = σ
    · subst h; rw [if_pos rfl, if_pos rfl, if_pos hdel]
    · rw [if_neg h, if_neg h]
  simp_rw [hw]
  rw [Finset.sum_ite_eq' Finset.univ σ]
  simp only [Finset.mem_univ, ↓reduceIte]
  calc ∑ ω : Config E, (if ω = σ then G.fkWeight freePartition p q σ else 0) / G.fkWeight freePartition p q σ * f ω
      = ∑ ω : Config E, if ω = σ then f ω else 0 :=
        Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp [hpos.ne']
    _ = f σ := by simp

lemma condEdgeProb_mem_Icc (G : FinGraph V E) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    {K : Finset V} {Q : Finset E} {σ : Config E} (hcons : G.isConsistent K Q σ) (e : E) :
    0 ≤ G.condEdgeProb p q K Q σ e ∧ G.condEdgeProb p q K Q σ e ≤ 1 := by
  unfold condEdgeProb condDelExpect
  constructor
  · exact Finset.sum_nonneg fun ω _ =>
      mul_nonneg (G.condDelProb_nonneg hp0 hp1 hq hcons ω) (by dsimp only; split_ifs <;> norm_num)
  · calc ∑ ω, G.condDelProb p q K Q σ ω * (if ω e then 1 else 0)
        ≤ ∑ ω, G.condDelProb p q K Q σ ω * 1 :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
            (G.condDelProb_nonneg hp0 hp1 hq hcons ω)
      _ = 1 := by simp [G.sum_condDelProb_eq_one hp0 hp1 hq hcons]

lemma condEdgeProb_eq_zero_of_incident (G : FinGraph V E) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) {K : Finset V} {Q : Finset E} {σ : Config E} (hcons : G.isConsistent K Q σ)
    {e : E} (he : G.isIncident K e) : G.condEdgeProb p q K Q σ e = 0 := by
  unfold condEdgeProb condDelExpect condDelProb condDelWeight delWeight
  apply Finset.sum_eq_zero; intro ω _
  by_cases hω : ω e = true
  · have hnd : ¬ ∀ e' : E, G.isIncident K e' → ω e' = false := fun h => by
      have := h e he; simp [this] at hω
    simp [hω, hnd]
  · simp [hω]

lemma isConsistent_insert_false (G : FinGraph V E) {K : Finset V} {Q : Finset E} {σ : Config E}
    (hcons : G.isConsistent K Q σ) (e : E) :
    G.isConsistent K (insert e Q) (flipTo σ e false) := fun e' he' hinc => by
  rcases Finset.mem_insert.mp he' with rfl | hmem
  · simp [flipTo]
  · by_cases hee : e' = e
    · subst hee; simp [flipTo]
    · simp only [flipTo, Function.update_of_ne hee]; exact hcons e' hmem hinc

lemma isConsistent_insert_true (G : FinGraph V E) {K : Finset V} {Q : Finset E} {σ : Config E}
    (hcons : G.isConsistent K Q σ) {e : E} (he : ¬ G.isIncident K e) :
    G.isConsistent K (insert e Q) (flipTo σ e true) := fun e' he' hinc => by
  rcases Finset.mem_insert.mp he' with rfl | hmem
  · exact (he hinc).elim
  · have hne : e' ≠ e := fun h => he (h ▸ hinc)
    simp only [flipTo, Function.update_of_ne hne]; exact hcons e' hmem hinc

/-- Law of total expectation when querying one unqueried edge `e ∉ Q`. -/
lemma condDelExpect_query (G : FinGraph V E) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    {K : Finset V} {Q : Finset E} {σ : Config E} (hcons : G.isConsistent K Q σ)
    {e : E} (he : e ∉ Q) (f : Config E → ℝ) :
    G.condDelExpect p q K Q σ f =
      G.condEdgeProb p q K Q σ e *
        G.condDelExpect p q K (insert e Q) (flipTo σ e true) f +
      (1 - G.condEdgeProb p q K Q σ e) *
        G.condDelExpect p q K (insert e Q) (flipTo σ e false) f := by
  have hmatch_b : ∀ (b : Bool) (ω : Config E), (∀ e' ∈ insert e Q, ω e' = flipTo σ e b e') ↔
      (∀ e' ∈ Q, ω e' = σ e') ∧ ω e = b := fun b ω => by
    constructor
    · intro h
      refine ⟨fun e' he' => ?_, by simpa [flipTo] using h e (Finset.mem_insert_self e Q)⟩
      have hne : e' ≠ e := fun h' => he (h' ▸ he')
      simpa [flipTo, Function.update_of_ne hne] using h e' (Finset.mem_insert_of_mem he')
    · rintro ⟨hQ, hbe⟩ e' he'
      rcases Finset.mem_insert.mp he' with rfl | hmem
      · simpa [flipTo] using hbe
      · have hne : e' ≠ e := fun h' => he (h' ▸ hmem)
        simpa [flipTo, Function.update_of_ne hne] using hQ e' hmem
  set Z := G.condDelZ p q K Q σ
  set Zt := G.condDelZ p q K (insert e Q) (flipTo σ e true)
  set Zf := G.condDelZ p q K (insert e Q) (flipTo σ e false)
  have hZ_pos : 0 < Z := G.condDelZ_pos hp0 hp1 hq hcons
  have hpe_eq : G.condEdgeProb p q K Q σ e = Zt / Z := by
    unfold condEdgeProb condDelExpect condDelProb
    have : ∑ ω : Config E, G.condDelWeight p q K Q σ ω / G.condDelZ p q K Q σ * (if ω e then 1 else 0) =
        (∑ ω : Config E, G.condDelWeight p q K Q σ ω * (if ω e then 1 else 0)) / Z := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by dsimp [Z]; ring
    rw [this]; congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    unfold condDelWeight; rw [if_congr (hmatch_b true ω) rfl rfl]
    cases hωe : ω e <;> by_cases hQ : ∀ e' ∈ Q, ω e' = σ e' <;> simp [hωe, hQ]
  have hsumZ : Zt + Zf = Z := by
    have : Zt + Zf = ∑ ω : Config E, (G.condDelWeight p q K (insert e Q) (flipTo σ e true) ω +
        G.condDelWeight p q K (insert e Q) (flipTo σ e false) ω) := (Finset.sum_add_distrib).symm
    rw [this]
    refine Finset.sum_congr rfl fun ω _ => ?_
    unfold condDelWeight
    rw [if_congr (hmatch_b true ω) rfl rfl, if_congr (hmatch_b false ω) rfl rfl]
    cases hωe : ω e <;> by_cases hQ : ∀ e' ∈ Q, ω e' = σ e' <;> simp [hωe, hQ]
  have h1pe_eq : 1 - G.condEdgeProb p q K Q σ e = Zf / Z := by
    rw [hpe_eq]; have := hZ_pos.ne'; field_simp; linarith
  have hterm : ∀ b : Bool,
      (G.condDelZ p q K (insert e Q) (flipTo σ e b) / Z) *
        G.condDelExpect p q K (insert e Q) (flipTo σ e b) f =
      (∑ ω : Config E, G.condDelWeight p q K (insert e Q) (flipTo σ e b) ω * f ω) / Z := by
    intro b; unfold condDelExpect condDelProb
    by_cases hZb : G.condDelZ p q K (insert e Q) (flipTo σ e b) = 0
    · have hw0 : ∀ ω, G.condDelWeight p q K (insert e Q) (flipTo σ e b) ω = 0 := fun ω =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ => by
          unfold condDelWeight delWeight; split_ifs
          · exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq.le ω'
          · exact le_rfl
          · exact le_rfl)).mp hZb ω (Finset.mem_univ ω)
      simp [hZb, hw0]
    · have : ∑ ω, G.condDelWeight p q K (insert e Q) (flipTo σ e b) ω /
          G.condDelZ p q K (insert e Q) (flipTo σ e b) * f ω =
          (∑ ω, G.condDelWeight p q K (insert e Q) (flipTo σ e b) ω * f ω) /
          G.condDelZ p q K (insert e Q) (flipTo σ e b) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω _ => by ring
      rw [this]; field_simp
  rw [h1pe_eq, hpe_eq]; dsimp only [Zt, Zf]; rw [hterm true, hterm false, ← add_div]
  unfold condDelExpect condDelProb
  have hL : ∑ ω, G.condDelWeight p q K Q σ ω / Z * f ω =
      (∑ ω, G.condDelWeight p q K Q σ ω * f ω) / Z := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hL]; congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold condDelWeight; simp only [hmatch_b true ω, hmatch_b false ω]
  cases hωe : ω e <;> by_cases hQ : ∀ e' ∈ Q, ω e' = σ e' <;> simp [hωe, hQ]

/-- Monotonicity of conditional FK expectations in deletion set `K` and partial configuration `σ` on `Q`. -/
lemma condDelExpect_mono (G : FinGraph V E) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {K L : Finset V} (hKL : K ⊆ L)
    {Q : Finset E} {σL σK : Config E}
    (hconsL : G.isConsistent L Q σL) (hconsK : G.isConsistent K Q σK)
    (hσ : ∀ e ∈ Q, σL e = true → σK e = true)
    {f : Config E → ℝ} (hf : IsIncreasing f) :
    G.condDelExpect p q L Q σL f ≤ G.condDelExpect p q K Q σK f := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hZL := G.condDelZ_pos hp0 hp1 hq0 hconsL
  have hZK := G.condDelZ_pos hp0 hp1 hq0 hconsK
  apply holley_inequality
    (G.condDelProb_nonneg hp0 hp1 hq0 hconsL) (G.condDelProb_nonneg hp0 hp1 hq0 hconsK)
    (G.sum_condDelProb_eq_one hp0 hp1 hq0 hconsL) (G.sum_condDelProb_eq_one hp0 hp1 hq0 hconsK) _ hf
  intro ω₁ ω₂; unfold condDelProb
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (G.condDelZ p q K Q σK)]
  apply div_le_div_of_nonneg_right _ (mul_pos hZL hZK).le
  unfold condDelWeight delWeight
  by_cases hm1 : ∀ e ∈ Q, ω₁ e = σL e
  · by_cases hm2 : ∀ e ∈ Q, ω₂ e = σK e
    · by_cases hd1 : ∀ e, G.isIncident L e → ω₁ e = false
      · by_cases hd2 : ∀ e, G.isIncident K e → ω₂ e = false
        · have hmmax : ∀ e ∈ Q, cfgMax ω₁ ω₂ e = σK e := fun e he => by
            simp only [cfgMax, hm1 e he, hm2 e he]
            cases h1 : σL e <;> cases h2 : σK e
            · rfl
            · rfl
            · exact (Bool.false_ne_true (h2.symm.trans (hσ e he h1))).elim
            · rfl
          have hmmin : ∀ e ∈ Q, cfgMin ω₁ ω₂ e = σL e := fun e he => by
            simp only [cfgMin, hm1 e he, hm2 e he]
            cases h1 : σL e <;> cases h2 : σK e
            · rfl
            · rfl
            · exact (Bool.false_ne_true (h2.symm.trans (hσ e he h1))).elim
            · rfl
          have hdmax : ∀ e, G.isIncident K e → cfgMax ω₁ ω₂ e = false := fun e he => by
            simp [cfgMax, hd1 e (he.imp (fun h => hKL h) (fun h => hKL h)), hd2 e he]
          have hdmin : ∀ e, G.isIncident L e → cfgMin ω₁ ω₂ e = false := fun e he => by
            simp [cfgMin, hd1 e he]
          simp only [if_pos hm1, if_pos hm2, if_pos hd1, if_pos hd2,
                     if_pos hmmax, if_pos hmmin, if_pos hdmax, if_pos hdmin]
          exact G.fkWeight_holley le_rfl hp0 le_rfl hp1 hq ω₁ ω₂
        · simp only [if_pos hm1, if_pos hm2, if_pos hd1, if_neg hd2, mul_zero]; exact mul_nonneg (by split_ifs <;> first | exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _ | exact le_rfl) (by split_ifs <;> first | exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _ | exact le_rfl)
      · simp only [if_pos hm1, if_pos hm2, if_neg hd1, zero_mul]; exact mul_nonneg (by split_ifs <;> first | exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _ | exact le_rfl) (by split_ifs <;> first | exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _ | exact le_rfl)
    · simp only [if_pos hm1, if_neg hm2, mul_zero]; exact mul_nonneg (by split_ifs <;> first | exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _ | exact le_rfl) (by split_ifs <;> first | exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _ | exact le_rfl)
  · simp only [if_neg hm1, zero_mul]; exact mul_nonneg (by split_ifs <;> first | exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _ | exact le_rfl) (by split_ifs <;> first | exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _ | exact le_rfl)

lemma condEdgeProb_mono (G : FinGraph V E) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {K L : Finset V} (hKL : K ⊆ L)
    {Q : Finset E} {σL σK : Config E}
    (hconsL : G.isConsistent L Q σL) (hconsK : G.isConsistent K Q σK)
    (hσ : ∀ e ∈ Q, σL e = true → σK e = true) (e : E) :
    G.condEdgeProb p q L Q σL e ≤ G.condEdgeProb p q K Q σK e :=
  G.condDelExpect_mono hp0 hp1 hq hKL hconsL hconsK hσ fun _ _ hle => by
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (hle e h1)).elim
    · norm_num
    · exact le_rfl

set_option maxHeartbeats 400000 in
/-- Comparing `condDelExpect` when `S_L` is separated from `V \ S_L` in `σ_L`. -/
lemma condDelExpect_le_aux (G : FinGraph V E) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {L S_L : Finset V} {Q : Finset E} {σL σaux : Config E}
    (hconsL : G.isConsistent L Q σL) (hconsA : G.isConsistent S_L Q σaux)
    (hsep : ∀ e : E, G.isCrossing S_L e → e ∈ Q ∧ σL e = false)
    (hσ : ∀ e ∈ Q, ¬ G.isIncident S_L e → σL e = true → σaux e = true)
    {f : Config E → ℝ} (hf : IsIncreasing f)
    (hf_out : ∀ ω₁ ω₂ : Config E, (∀ e : E, ¬ G.isIncident S_L e → ω₁ e = ω₂ e) → f ω₁ = f ω₂) :
    G.condDelExpect p q L Q σL f ≤ G.condDelExpect p q S_L Q σaux f := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let Qout : Finset E := Q.filter (fun e => ¬ G.isIncident S_L e)
  have hconsL' : G.isConsistent (L ∪ S_L) Qout σL := fun e he hinc => by
    have ⟨heQ, hni⟩ := Finset.mem_filter.mp he
    exact hconsL e heQ (((G.isIncident_union L S_L e).mp hinc).resolve_right hni)
  have hconsA' : G.isConsistent S_L Qout σaux := fun e he hinc =>
    hconsA e (Finset.mem_filter.mp he).1 hinc
  have hσ' : ∀ e ∈ Qout, σL e = true → σaux e = true := fun e he =>
    hσ e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
  have hRHS_eq : G.condDelExpect p q S_L Q σaux f = G.condDelExpect p q S_L Qout σaux f := by
    have hwt : ∀ ω, G.condDelWeight p q S_L Q σaux ω = G.condDelWeight p q S_L Qout σaux ω := by
      intro ω; unfold condDelWeight delWeight
      by_cases hdel : ∀ e, G.isIncident S_L e → ω e = false
      · have hiff : (∀ e ∈ Q, ω e = σaux e) ↔ (∀ e ∈ Qout, ω e = σaux e) :=
          ⟨fun h e he => h e (Finset.mem_filter.mp he).1,
           fun h e he => if hinc : G.isIncident S_L e then by rw [hdel e hinc, hconsA e he hinc]
                         else h e (Finset.mem_filter.mpr ⟨he, hinc⟩)⟩
        simp [hdel, hiff]
      · simp [hdel]
    unfold condDelExpect condDelProb condDelZ; simp_rw [hwt]
  -- Factor LHS over `inEdges, crossing, outEdges` to replace `(L, Q, σL)` by `(L ∪ S_L, Qout, σL)`.
  have hLHS_eq : G.condDelExpect p q L Q σL f = G.condDelExpect p q (L ∪ S_L) Qout σL f := by
    let Ein := {e : E // G.src e ∈ S_L ∧ G.dst e ∈ S_L}
    let Ec := {e : E // G.isCrossing S_L e}
    let Eout := {e : E // G.src e ∉ S_L ∧ G.dst e ∉ S_L}
    let comb := G.edgeSplitEquiv S_L
    let extOut (ωo : Config Eout) : Config E := comb (fun _ => false, fun _ => false, ωo)
    have hf_eq : ∀ ωi ωc ωo, f (comb (ωi, ωc, ωo)) = f (extOut ωo) := fun ωi ωc ωo => by
      apply hf_out; intro e hni
      have h1 : ¬ (G.src e ∈ S_L ∧ G.dst e ∈ S_L) := fun ⟨hs, _⟩ => hni (Or.inl hs)
      have h2 : ¬ G.isCrossing S_L e := fun hc => by unfold isCrossing at hc; unfold isIncident at hni; tauto
      simp [comb, extOut, edgeSplitEquiv, h1, h2]
    let wIn (ωi : Config Ein) : ℝ :=
      if (∀ e : Ein, e.1 ∈ Q → ωi e = σL e.1) ∧ (∀ e : Ein, G.isIncident L e.1 → ωi e = false)
      then (G.inGraph S_L).fkWeight freePartition p q ωi * (1 - p) ^ (Finset.univ : Finset Ec).card else 0
    let wOut (ωo : Config Eout) : ℝ :=
      if (∀ e : Eout, e.1 ∈ Q → ωo e = σL e.1) ∧ (∀ e : Eout, G.isIncident L e.1 → ωo e = false)
      then (G.outGraph S_L).fkWeight freePartition p q ωo else 0
    have hZin_pos : 0 < ∑ ωi : Config Ein, wIn ωi := by
      let ωi0 : Config Ein := fun e => if e.1 ∈ Q then σL e.1 else false
      have h0 : 0 < wIn ωi0 := by
        dsimp [wIn]; rw [if_pos ⟨fun e he => by simp [ωi0, he],
          fun e he => by by_cases hQ : e.1 ∈ Q
                         · simpa [ωi0, hQ] using hconsL e.1 hQ he
                         · simp [ωi0, hQ]⟩]
        have := (G.inGraph S_L).fkWeight_pos freePartition hp0 hp1 hq0 ωi0
        have : 0 < 1 - p := sub_pos.mpr hp1; positivity
      exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun ωi _ => by
        dsimp [wIn]; split_ifs
        · have := (G.inGraph S_L).fkWeight_nonneg freePartition hp0.le hp1.le hq0.le ωi
          have : 0 ≤ 1 - p := (sub_pos.mpr hp1).le; positivity
        · exact le_rfl) (Finset.mem_univ ωi0))
    have hZout_pos : 0 < ∑ ωo : Config Eout, wOut ωo := by
      let ωo0 : Config Eout := fun e => if e.1 ∈ Q then σL e.1 else false
      have h0 : 0 < wOut ωo0 := by
        dsimp [wOut]; rw [if_pos ⟨fun e he => by simp [ωo0, he],
          fun e he => by by_cases hQ : e.1 ∈ Q
                         · simpa [ωo0, hQ] using hconsL e.1 hQ he
                         · simp [ωo0, hQ]⟩]
        exact (G.outGraph S_L).fkWeight_pos freePartition hp0 hp1 hq0 ωo0
      exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun ωo _ => by
        dsimp [wOut]; split_ifs
        · exact (G.outGraph S_L).fkWeight_nonneg freePartition hp0.le hp1.le hq0.le ωo
        · exact le_rfl) (Finset.mem_univ ωo0))
    have hwt_L : ∀ ωi ωc ωo,
        G.condDelWeight p q L Q σL (comb (ωi, ωc, ωo)) =
        if ωc = (fun _ => false) then wIn ωi * wOut ωo else 0 := by
      intro ωi ωc ωo; unfold condDelWeight delWeight
      by_cases hωc : ωc = (fun _ => false)
      · subst hωc; rw [if_pos rfl]
        have hcr : ∀ e : E, G.isCrossing S_L e → comb (ωi, fun _ => false, ωo) e = false := fun e hc =>
          G.edgeSplitEquiv_cross S_L ωi (fun _ => false) ωo e hc
        have hsp := G.fkWeight_split_of_no_cross S_L p q (comb (ωi, fun _ => false, ωo)) hcr
        have hri : (fun e : Ein => comb (ωi, fun _ => false, ωo) e.1) = ωi :=
          funext fun e => G.edgeSplitEquiv_in S_L ωi (fun _ => false) ωo e.1 e.2
        have hro : (fun e : Eout => comb (ωi, fun _ => false, ωo) e.1) = ωo :=
          funext fun e => G.edgeSplitEquiv_out S_L ωi (fun _ => false) ωo e.1 e.2
        rw [hri, hro] at hsp
        have hEc_card : (Finset.univ.filter (fun e : E => G.isCrossing S_L e)).card = (Finset.univ : Finset Ec).card := by
          rw [Finset.card_univ]
          exact (Fintype.card_subtype (fun e : E => G.isCrossing S_L e)).symm.trans (by congr 1)
        rw [hEc_card] at hsp
        have hiff : ((∀ e ∈ Q, comb (ωi, fun _ => false, ωo) e = σL e) ∧
            (∀ e : E, G.isIncident L e → comb (ωi, fun _ => false, ωo) e = false)) ↔
            ((∀ e : Ein, e.1 ∈ Q → ωi e = σL e.1) ∧ (∀ e : Ein, G.isIncident L e.1 → ωi e = false)) ∧
            ((∀ e : Eout, e.1 ∈ Q → ωo e = σL e.1) ∧ (∀ e : Eout, G.isIncident L e.1 → ωo e = false)) := by
          constructor
          · rintro ⟨hm, hd⟩
            refine ⟨⟨fun e he => by rw [← G.edgeSplitEquiv_in S_L ωi (fun _ => false) ωo e.1 e.2]; exact hm e.1 he,
                     fun e he => by rw [← G.edgeSplitEquiv_in S_L ωi (fun _ => false) ωo e.1 e.2]; exact hd e.1 he⟩,
                    ⟨fun e he => by rw [← G.edgeSplitEquiv_out S_L ωi (fun _ => false) ωo e.1 e.2]; exact hm e.1 he,
                     fun e he => by rw [← G.edgeSplitEquiv_out S_L ωi (fun _ => false) ωo e.1 e.2]; exact hd e.1 he⟩⟩
          · rintro ⟨⟨hmi, hdi⟩, ⟨hmo, hdo⟩⟩
            refine ⟨fun e he => ?_, fun e he => ?_⟩
            · by_cases hi : G.src e ∈ S_L ∧ G.dst e ∈ S_L
              · rw [G.edgeSplitEquiv_in S_L ωi (fun _ => false) ωo e hi]; exact hmi ⟨e, hi⟩ he
              · by_cases hc : G.isCrossing S_L e
                · rw [G.edgeSplitEquiv_cross S_L ωi (fun _ => false) ωo e hc]; exact (hsep e hc).2.symm
                · have ho : G.src e ∉ S_L ∧ G.dst e ∉ S_L := by unfold isCrossing at hc; tauto
                  rw [G.edgeSplitEquiv_out S_L ωi (fun _ => false) ωo e ho]; exact hmo ⟨e, ho⟩ he
            · by_cases hi : G.src e ∈ S_L ∧ G.dst e ∈ S_L
              · rw [G.edgeSplitEquiv_in S_L ωi (fun _ => false) ωo e hi]; exact hdi ⟨e, hi⟩ he
              · by_cases hc : G.isCrossing S_L e
                · exact G.edgeSplitEquiv_cross S_L ωi (fun _ => false) ωo e hc
                · have ho : G.src e ∉ S_L ∧ G.dst e ∉ S_L := by unfold isCrossing at hc; tauto
                  rw [G.edgeSplitEquiv_out S_L ωi (fun _ => false) ωo e ho]; exact hdo ⟨e, ho⟩ he
        dsimp [wIn, wOut]
        by_cases h1 : (∀ e : Ein, e.1 ∈ Q → ωi e = σL e.1) ∧ (∀ e : Ein, G.isIncident L e.1 → ωi e = false) <;>
        by_cases h2 : (∀ e : Eout, e.1 ∈ Q → ωo e = σL e.1) ∧ (∀ e : Eout, G.isIncident L e.1 → ωo e = false)
        · have hm := hiff.mpr ⟨h1, h2⟩; rw [if_pos hm.1, if_pos hm.2, if_pos h1, if_pos h2, hsp]; simp only [Finset.card_univ]
        · rw [if_pos h1, if_neg h2, mul_zero]
          by_cases hm : ∀ e ∈ Q, comb (ωi, fun _ => false, ωo) e = σL e
          · rw [if_pos hm, if_neg (fun hd => h2 (hiff.mp ⟨hm, hd⟩).2)]
          · rw [if_neg hm]
        · rw [if_neg h1, zero_mul]
          by_cases hm : ∀ e ∈ Q, comb (ωi, fun _ => false, ωo) e = σL e
          · rw [if_pos hm, if_neg (fun hd => h1 (hiff.mp ⟨hm, hd⟩).1)]
          · rw [if_neg hm]
        · rw [if_neg h1, zero_mul]
          by_cases hm : ∀ e ∈ Q, comb (ωi, fun _ => false, ωo) e = σL e
          · rw [if_pos hm, if_neg (fun hd => h1 (hiff.mp ⟨hm, hd⟩).1)]
          · rw [if_neg hm]
      · rw [if_neg hωc]
        by_cases hm : ∀ e ∈ Q, comb (ωi, ωc, ωo) e = σL e
        · exfalso; apply hωc; funext ⟨e, hce⟩
          have ⟨hQ, hf⟩ := hsep e hce
          have h := hm e hQ
          rwa [G.edgeSplitEquiv_cross S_L ωi ωc ωo e hce, hf] at h
        · rw [if_neg hm]
    set C := (G.inGraph S_L).fkWeight freePartition p q (fun _ => false) * (1 - p) ^ (Finset.univ : Finset Ec).card
    have hC_pos : 0 < C := by
      have := (G.inGraph S_L).fkWeight_pos freePartition hp0 hp1 hq0 (fun _ => false)
      have : 0 < 1 - p := sub_pos.mpr hp1; positivity
    have hwt_L' : ∀ ωi ωc ωo,
        G.condDelWeight p q (L ∪ S_L) Qout σL (comb (ωi, ωc, ωo)) =
        if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * wOut ωo else 0 := by
      intro ωi ωc ωo; unfold condDelWeight delWeight
      have hiff : ((∀ e ∈ Qout, comb (ωi, ωc, ωo) e = σL e) ∧
          (∀ e : E, G.isIncident (L ∪ S_L) e → comb (ωi, ωc, ωo) e = false)) ↔
          ωi = (fun _ => false) ∧ ωc = (fun _ => false) ∧
          ((∀ e : Eout, e.1 ∈ Q → ωo e = σL e.1) ∧ (∀ e : Eout, G.isIncident L e.1 → ωo e = false)) := by
        constructor
        · rintro ⟨hm, hd⟩
          refine ⟨funext fun e => by
              have h := hd e.1 ((G.isIncident_union L S_L e.1).mpr (Or.inr (Or.inl e.2.1)))
              rwa [G.edgeSplitEquiv_in S_L ωi ωc ωo e.1 e.2] at h,
            funext fun e => by
              have hincS : G.isIncident S_L e.1 := by
                rcases e.2 with ⟨hs, _⟩ | ⟨_, hdt⟩ <;> [exact Or.inl hs; exact Or.inr hdt]
              have h := hd e.1 ((G.isIncident_union L S_L e.1).mpr (Or.inr hincS))
              rwa [G.edgeSplitEquiv_cross S_L ωi ωc ωo e.1 e.2] at h,
            ⟨fun e he => by
              have hninc : ¬ G.isIncident S_L e.1 := by
                unfold isIncident; exact fun h => h.elim e.2.1 e.2.2
              have h := hm e.1 (Finset.mem_filter.mpr ⟨he, hninc⟩)
              rwa [G.edgeSplitEquiv_out S_L ωi ωc ωo e.1 e.2] at h,
             fun e he => by
              have h := hd e.1 ((G.isIncident_union L S_L e.1).mpr (Or.inl he))
              rwa [G.edgeSplitEquiv_out S_L ωi ωc ωo e.1 e.2] at h⟩⟩
        · rintro ⟨rfl, rfl, ⟨hmo, hdo⟩⟩
          refine ⟨fun e he => ?_, fun e he => ?_⟩
          · have ⟨heQ, hninc⟩ := Finset.mem_filter.mp he
            have ho : G.src e ∉ S_L ∧ G.dst e ∉ S_L := by
              unfold isIncident at hninc; push_neg at hninc; exact hninc
            rw [G.edgeSplitEquiv_out S_L (fun _ => false) (fun _ => false) ωo e ho]
            exact hmo ⟨e, ho⟩ heQ
          · by_cases hi : G.src e ∈ S_L ∧ G.dst e ∈ S_L
            · exact G.edgeSplitEquiv_in S_L (fun _ => false) (fun _ => false) ωo e hi
            · by_cases hc : G.isCrossing S_L e
              · exact G.edgeSplitEquiv_cross S_L (fun _ => false) (fun _ => false) ωo e hc
              · have ho : G.src e ∉ S_L ∧ G.dst e ∉ S_L := by unfold isCrossing at hc; tauto
                have hincL : G.isIncident L e :=
                  ((G.isIncident_union L S_L e).mp he).resolve_right (by unfold isIncident; tauto)
                rw [G.edgeSplitEquiv_out S_L (fun _ => false) (fun _ => false) ωo e ho]
                exact hdo ⟨e, ho⟩ hincL
      by_cases hcond : ωi = (fun _ => false) ∧ ωc = (fun _ => false)
      · rcases hcond with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
        have hcr : ∀ e : E, G.isCrossing S_L e → comb (fun _ => false, fun _ => false, ωo) e = false := fun e hc =>
          G.edgeSplitEquiv_cross S_L (fun _ => false) (fun _ => false) ωo e hc
        have hsp := G.fkWeight_split_of_no_cross S_L p q (comb (fun _ => false, fun _ => false, ωo)) hcr
        have hri : (fun e : Ein => comb (fun _ => false, fun _ => false, ωo) e.1) = (fun _ => false) :=
          funext fun e => G.edgeSplitEquiv_in S_L (fun _ => false) (fun _ => false) ωo e.1 e.2
        have hro : (fun e : Eout => comb (fun _ => false, fun _ => false, ωo) e.1) = ωo :=
          funext fun e => G.edgeSplitEquiv_out S_L (fun _ => false) (fun _ => false) ωo e.1 e.2
        have hEc_card : ∀ (inst : DecidablePred (G.isCrossing S_L)),
            (@Finset.filter E (G.isCrossing S_L) inst Finset.univ).card = (Finset.univ : Finset Ec).card := by
          intro inst; rw [Finset.card_univ]
          exact (Fintype.card_subtype (G.isCrossing S_L)).symm
        rw [hri, hro, hEc_card _] at hsp
        dsimp [wOut]
        by_cases h2 : (∀ e : Eout, e.1 ∈ Q → ωo e = σL e.1) ∧ (∀ e : Eout, G.isIncident L e.1 → ωo e = false)
        · have hm := hiff.mpr ⟨rfl, rfl, h2⟩; rw [if_pos hm.2, if_pos hm.1, if_pos h2, hsp]
        · rw [if_neg h2, mul_zero]
          by_cases hd : ∀ e : E, G.isIncident (L ∪ S_L) e → comb (fun _ => false, fun _ => false, ωo) e = false
          · rw [if_pos hd, if_neg (fun hm => h2 (hiff.mp ⟨hm, hd⟩).2.2)]
          · simp [hd]
      · rw [if_neg hcond]
        by_cases hm : ∀ e ∈ Qout, comb (ωi, ωc, ωo) e = σL e
        · rw [if_pos hm, if_neg (fun hd => hcond ⟨(hiff.mp ⟨hm, hd⟩).1, (hiff.mp ⟨hm, hd⟩).2.1⟩)]
        · rw [if_neg hm]
    have hL_eval : G.condDelExpect p q L Q σL f =
        (∑ ωo : Config Eout, wOut ωo * f (extOut ωo)) / (∑ ωo : Config Eout, wOut ωo) := by
      have hZ : G.condDelZ p q L Q σL = (∑ ωi : Config Ein, wIn ωi) * (∑ ωo : Config Eout, wOut ωo) := by
        unfold condDelZ; rw [← Equiv.sum_comp comb, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, hwt_L]
        have : ∀ ωi, ∑ ωc : Config Ec, ∑ ωo : Config Eout,
            (if ωc = (fun _ => false) then wIn ωi * wOut ωo else 0) =
            wIn ωi * ∑ ωo : Config Eout, wOut ωo := by
          intro ωi
          have hs : ∀ ωc : Config Ec, ∑ ωo : Config Eout,
              (if ωc = (fun _ => false) then wIn ωi * wOut ωo else 0) =
              if ωc = (fun _ => false) then wIn ωi * ∑ ωo : Config Eout, wOut ωo else 0 := by
            intro ωc
            by_cases hωc : ωc = (fun _ => false)
            · simp only [hωc, ↓reduceIte]; exact (Finset.mul_sum _ _ _).symm
            · simp [hωc]
          simp_rw [hs]
          rw [Finset.sum_eq_single (fun _ => false) (fun ωc _ hne => by simp [hne]) (by simp)]
          rw [if_pos rfl]
        exact (Finset.sum_congr rfl fun ωi _ => by
          have hs : ∀ ωc : Config Ec, ∑ ωo : Config Eout,
              (if ωc = (fun _ => false) then wIn ωi * wOut ωo else 0) =
              if ωc = (fun _ => false) then wIn ωi * ∑ ωo : Config Eout, wOut ωo else 0 := by
            intro ωc
            by_cases hωc : ωc = (fun _ => false)
            · simp only [hωc, ↓reduceIte]; exact (Finset.mul_sum _ _ _).symm
            · simp [hωc]
          rw [show (∑ ωc : Config Ec, ∑ ωo : Config Eout,
                if ωc = (fun _ => false) then wIn ωi * wOut ωo else 0) =
              ∑ ωc : Config Ec, if ωc = (fun _ => false) then wIn ωi * ∑ ωo : Config Eout, wOut ωo else 0 from
            Finset.sum_congr rfl fun ωc _ => hs ωc]
          rw [Finset.sum_eq_single (fun _ => false) (fun ωc _ hne => by simp [hne]) (by simp)]
          rw [if_pos rfl]).trans (Finset.sum_mul _ _ _).symm
      unfold condDelExpect condDelProb
      have hdivL : ∑ ω : Config E, G.condDelWeight p q L Q σL ω / G.condDelZ p q L Q σL * f ω =
          (∑ ω : Config E, G.condDelWeight p q L Q σL ω * f ω) / G.condDelZ p q L Q σL := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hdivL, ← Equiv.sum_comp comb, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hwt_L, hf_eq]
      have : ∀ ωi, ∑ ωc : Config Ec, ∑ ωo : Config Eout,
          (if ωc = (fun _ => false) then wIn ωi * wOut ωo else 0) * f (extOut ωo) =
          wIn ωi * ∑ ωo : Config Eout, wOut ωo * f (extOut ωo) := by
        intro ωi
        have hs : ∀ ωc : Config Ec, ∑ ωo : Config Eout,
            (if ωc = (fun _ => false) then wIn ωi * wOut ωo else 0) * f (extOut ωo) =
            if ωc = (fun _ => false) then wIn ωi * ∑ ωo : Config Eout, wOut ωo * f (extOut ωo) else 0 := by
          intro ωc
          by_cases hωc : ωc = (fun _ => false)
          · simp only [hωc, ↓reduceIte, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          · simp [hωc]
        simp_rw [hs]
        rw [Finset.sum_eq_single (fun _ => false) (fun ωc _ hne => by simp [hne]) (by simp)]
        rw [if_pos rfl]
      rw [show (∑ ωi : Config Ein, ∑ ωc : Config Ec, ∑ ωo : Config Eout,
            (if ωc = (fun _ => false) then wIn ωi * wOut ωo else 0) * f (extOut ωo)) =
          ∑ ωi : Config Ein, wIn ωi * ∑ ωo : Config Eout, wOut ωo * f (extOut ωo) from
        Finset.sum_congr rfl fun ωi _ => this ωi, ← Finset.sum_mul]
      rw [hZ]; have := hZin_pos.ne'; field_simp
    have hR_eval : G.condDelExpect p q (L ∪ S_L) Qout σL f =
        (∑ ωo : Config Eout, wOut ωo * f (extOut ωo)) / (∑ ωo : Config Eout, wOut ωo) := by
      have hZ : G.condDelZ p q (L ∪ S_L) Qout σL = C * (∑ ωo : Config Eout, wOut ωo) := by
        unfold condDelZ; rw [← Equiv.sum_comp comb, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, hwt_L']
        have : ∀ (ωi : Config Ein) (ωc : Config Ec), ∑ ωo : Config Eout,
            (if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * wOut ωo else 0) =
            if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * ∑ ωo : Config Eout, wOut ωo else 0 := by
          intro ωi ωc
          by_cases hc : ωi = (fun _ => false) ∧ ωc = (fun _ => false)
          · simp only [hc.1, hc.2, and_self, ↓reduceIte]; exact (Finset.mul_sum _ _ _).symm
          · simp [hc]
        rw [show (∑ ωi : Config Ein, ∑ ωc : Config Ec, ∑ ωo : Config Eout,
              if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * wOut ωo else 0) =
            ∑ ωi : Config Ein, ∑ ωc : Config Ec,
              if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * ∑ ωo : Config Eout, wOut ωo else 0 from
          Finset.sum_congr rfl fun ωi _ => Finset.sum_congr rfl fun ωc _ => this ωi ωc]
        rw [Finset.sum_eq_single (fun _ => false)
          (fun ωi _ hne => Finset.sum_eq_zero fun ωc _ => by simp [hne]) (by simp)]
        rw [Finset.sum_eq_single (fun _ => false) (fun ωc _ hne => by simp [hne]) (by simp)]
        simp
      unfold condDelExpect condDelProb
      have hdivR : ∑ ω : Config E, G.condDelWeight p q (L ∪ S_L) Qout σL ω / G.condDelZ p q (L ∪ S_L) Qout σL * f ω =
          (∑ ω : Config E, G.condDelWeight p q (L ∪ S_L) Qout σL ω * f ω) / G.condDelZ p q (L ∪ S_L) Qout σL := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hdivR, ← Equiv.sum_comp comb, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hwt_L', hf_eq]
      have : ∀ (ωi : Config Ein) (ωc : Config Ec), ∑ ωo : Config Eout,
          (if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * wOut ωo else 0) * f (extOut ωo) =
          if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * ∑ ωo : Config Eout, wOut ωo * f (extOut ωo) else 0 := by
        intro ωi ωc
        by_cases hc : ωi = (fun _ => false) ∧ ωc = (fun _ => false)
        · simp only [hc.1, hc.2, and_self, ↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        · simp [hc]
      rw [show (∑ ωi : Config Ein, ∑ ωc : Config Ec, ∑ ωo : Config Eout,
            (if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * wOut ωo else 0) * f (extOut ωo)) =
          ∑ ωi : Config Ein, ∑ ωc : Config Ec,
            if ωi = (fun _ => false) ∧ ωc = (fun _ => false) then C * ∑ ωo : Config Eout, wOut ωo * f (extOut ωo) else 0 from
        Finset.sum_congr rfl fun ωi _ => Finset.sum_congr rfl fun ωc _ => this ωi ωc]
      rw [Finset.sum_eq_single (fun _ => false)
        (fun ωi _ hne => Finset.sum_eq_zero fun ωc _ => by simp [hne]) (by simp)]
      rw [Finset.sum_eq_single (fun _ => false) (fun ωc _ hne => by simp [hne]) (by simp)]
      simp only [and_self, ↓reduceIte, hZ]; exact mul_div_mul_left _ _ hC_pos.ne'
    rw [hL_eval, hR_eval]
  rw [hLHS_eq, hRHS_eq]
  exact G.condDelExpect_mono hp0 hp1 hq Finset.subset_union_right hconsL' hconsA' hσ' hf

/-- After Stage 2 (every edge in `Q` is incident to `S_K`, and `S_L ⊆ S_K`),
the auxiliary sample dominates `φ^{S_K}` on increasing observables. -/
lemma delExpect_le_condDelExpect_aux (G : FinGraph V E) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {S_L S_K : Finset V} (hLK : S_L ⊆ S_K)
    {Q : Finset E} (hQ_inc : ∀ e ∈ Q, G.isIncident S_K e)
    {σaux : Config E} (hconsA : G.isConsistent S_L Q σaux)
    {f : Config E → ℝ} (hf : IsIncreasing f) :
    G.delExpect p q S_K f ≤ G.condDelExpect p q S_L Q σaux f := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- Condition further on ALL edges incident to S_K in `condDelExpect S_L Q σaux`!
  -- For any fixed `τ` on `inc(S_K)` consistent with `(S_L, Q, σaux)`,
  -- the remaining law on `E(V \ S_K)` dominates `φ^{S_K}` by `fkWeight_holley`!
  let Qinc := Finset.univ.filter (fun e : E => G.isIncident S_K e)
  suffices hstep : ∀ (R : Finset E), Q ⊆ R → R ⊆ Qinc →
      ∀ τ : Config E, G.isConsistent S_L R τ →
      (∀ e ∈ Q, τ e = σaux e) →
      G.delExpect p q S_K f ≤ G.condDelExpect p q S_L R τ f by
    exact hstep Q (Finset.Subset.refl Q)
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ_inc e he⟩)
      σaux hconsA (fun _ _ => rfl)
  intro R hQR hRsub τ hconsτ hτ
  -- Induct on `(Qinc \ R).card`.
  generalize hk : (Qinc \ R).card = k
  induction k generalizing R τ with
  | zero =>
    have hReq : R = Qinc := by
      have hempty := Finset.card_eq_zero.mp hk
      exact Finset.Subset.antisymm hRsub (Finset.sdiff_eq_empty_iff_subset.mp hempty)
    subst hReq
    -- Every edge incident to S_K is fixed to τ e; every edge in E(V \ S_K) is free!
    -- Compare directly using `holley_inequality`!
    have hZ1 := G.delZ_pos hp0.le hp1 hq0 S_K
    have hZ2 := G.condDelZ_pos hp0 hp1 hq0 hconsτ
    apply holley_inequality
      (G.delProb_nonneg hp0.le hp1 hq0 S_K) (G.condDelProb_nonneg hp0 hp1 hq0 hconsτ)
      (G.sum_delProb_eq_one hp0.le hp1 hq0 S_K) (G.sum_condDelProb_eq_one hp0 hp1 hq0 hconsτ) _ hf
    intro ω₁ ω₂
    unfold delProb condDelProb
    rw [div_mul_div_comm, div_mul_div_comm, mul_comm (G.condDelZ p q S_L Qinc τ)]
    apply div_le_div_of_nonneg_right _ (mul_pos hZ1 hZ2).le
    unfold condDelWeight delWeight
    by_cases hd1 : ∀ e, G.isIncident S_K e → ω₁ e = false
    · by_cases hm2 : ∀ e ∈ Qinc, ω₂ e = τ e
      · by_cases hd2 : ∀ e, G.isIncident S_L e → ω₂ e = false
        · have hmmax : ∀ e ∈ Qinc, cfgMax ω₁ ω₂ e = τ e := fun e he => by
            simp [cfgMax, hd1 e (Finset.mem_filter.mp he).2, hm2 e he]
          have hdmax : ∀ e, G.isIncident S_L e → cfgMax ω₁ ω₂ e = false := fun e he => by
            simp [cfgMax, hd1 e (he.imp (fun h => hLK h) (fun h => hLK h)), hd2 e he]
          have hdmin : ∀ e, G.isIncident S_K e → cfgMin ω₁ ω₂ e = false := fun e he => by
            simp [cfgMin, hd1 e he]
          simp only [if_pos hd1, if_pos hm2, if_pos hd2, if_pos hmmax, if_pos hdmax, if_pos hdmin]
          exact G.fkWeight_holley le_rfl hp0 le_rfl hp1 hq ω₁ ω₂
        · simp only [if_pos hd1, if_pos hm2, if_neg hd2, mul_zero]; exact mul_nonneg (by split_ifs <;> first | exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _ | exact le_rfl) (by split_ifs <;> first | exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _ | exact le_rfl)
      · simp only [if_pos hd1, if_neg hm2, mul_zero]; exact mul_nonneg (by split_ifs <;> first | exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _ | exact le_rfl) (by split_ifs <;> first | exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _ | exact le_rfl)
    · simp only [if_neg hd1, zero_mul]; exact mul_nonneg (by split_ifs <;> first | exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _ | exact le_rfl) (by split_ifs <;> first | exact G.fkWeight_nonneg freePartition hp0.le hp1.le hq0.le _ | exact le_rfl)
  | succ k ih =>
    have hne : (Qinc \ R).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    have ⟨heQinc, heR⟩ := Finset.mem_sdiff.mp he
    rw [G.condDelExpect_query hp0 hp1 hq0 hconsτ heR f]
    have hpe := G.condEdgeProb_mem_Icc hp0 hp1 hq0 hconsτ e
    have hcard_ins : (Qinc \ insert e R).card = k := by
      have : Qinc \ insert e R = (Qinc \ R).erase e := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
      rw [this, Finset.card_erase_of_mem he, hk]; simp
    have hsub_ins : insert e R ⊆ Qinc := Finset.insert_subset heQinc hRsub
    have hQR_ins : Q ⊆ insert e R := hQR.trans (Finset.subset_insert e R)
    have hF : G.delExpect p q S_K f ≤ G.condDelExpect p q S_L (insert e R) (flipTo τ e false) f :=
      ih (insert e R) hQR_ins hsub_ins (flipTo τ e false) (G.isConsistent_insert_false hconsτ e)
        (fun e' he' => by
          have hne' : e' ≠ e := fun h => heR (h ▸ hQR he')
          simp [flipTo, Function.update_of_ne hne', hτ e' he']) hcard_ins
    by_cases hinc : G.isIncident S_L e
    · have h0 := G.condEdgeProb_eq_zero_of_incident hp0 hp1 hq0 hconsτ hinc
      rw [h0, zero_mul, sub_zero, one_mul, zero_add]; exact hF
    · have hT : G.delExpect p q S_K f ≤ G.condDelExpect p q S_L (insert e R) (flipTo τ e true) f :=
        ih (insert e R) hQR_ins hsub_ins (flipTo τ e true) (G.isConsistent_insert_true hconsτ hinc)
          (fun e' he' => by
            have hne' : e' ≠ e := fun h => heR (h ▸ hQR he')
            simp [flipTo, Function.update_of_ne hne', hτ e' he']) hcard_ins
      nlinarith [hpe.1, hpe.2]

/-! ### Exact finite 3-coupling proving `Ψ(K) ≤ Ψ(L)` for `K ⊆ L` -/

/-- Helper: when every crossing edge of `S = disc Q σ` is in `Q` and closed in `σ`,
`clusterUnion ω U = S` for every configuration `ω` matching `σ` on `Q`. -/
lemma clusterUnion_eq_of_disc_closed (G : FinGraph V E) (U : Finset V) (Q : Finset E) (σ : Config E)
    (hclosed : ∀ e : E, G.isCrossing (G.clusterUnion (fun e' => if e' ∈ Q then σ e' else false) U) e →
      e ∈ Q ∧ σ e = false)
    {ω : Config E} (hmatch : ∀ e ∈ Q, ω e = σ e) :
    G.clusterUnion ω U = G.clusterUnion (fun e' => if e' ∈ Q then σ e' else false) U := by
  set S := G.clusterUnion (fun e' => if e' ∈ Q then σ e' else false) U
  set σQ : Config E := fun e' => if e' ∈ Q then σ e' else false
  have hle : ∀ e, σQ e = true → ω e = true := fun e he => by
    by_cases hQ : e ∈ Q
    · simp only [σQ, if_pos hQ] at he; rwa [hmatch e hQ]
    · simp [σQ, hQ] at he
  have hcr : ∀ e : E, G.isCrossing S e → ω e = false := fun e hc => by
    have ⟨hQ, hf⟩ := hclosed e hc; rw [hmatch e hQ, hf]
  ext u; constructor
  · intro hu; rw [mem_clusterUnion_iff] at hu
    rcases hu with ⟨v, hv, hvu⟩
    have hvS : v ∈ S := G.subset_clusterUnion σQ U hv
    exact (G.connRel_crossing_false hcr hvu).mp hvS
  · exact fun hu => G.clusterUnion_mono hle U hu

/-- Helper: `condDelExpect` of `f` equals `f`'s evaluation when `f` is constant on the support. -/
lemma condDelExpect_congr_support (G : FinGraph V E) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    {K : Finset V} {Q : Finset E} {σ : Config E} (hcons : G.isConsistent K Q σ)
    {f g : Config E → ℝ}
    (hfg : ∀ ω : Config E, (∀ e ∈ Q, ω e = σ e) → (∀ e : E, G.isIncident K e → ω e = false) → f ω = g ω) :
    G.condDelExpect p q K Q σ f = G.condDelExpect p q K Q σ g := by
  unfold condDelExpect condDelProb condDelWeight delWeight
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hm : ∀ e ∈ Q, ω e = σ e
  · by_cases hd : ∀ e : E, G.isIncident K e → ω e = false
    · rw [hfg ω hm hd]
    · simp [hm, hd]
  · simp [hm]

/-- Helper: `connRel freePartition` for `b ∉ S` depends only on edges not incident to `S`
when all crossing edges of `S` are closed. -/
lemma cluster_eq_of_out_agree (G : FinGraph V E) {S : Finset V} {b : V} (hb : b ∉ S)
    {ω₁ ω₂ : Config E}
    (hcr1 : ∀ e : E, G.isCrossing S e → ω₁ e = false)
    (hcr2 : ∀ e : E, G.isCrossing S e → ω₂ e = false)
    (hag : ∀ e : E, ¬ G.isIncident S e → ω₁ e = ω₂ e) :
    G.cluster ω₁ b = G.cluster ω₂ b := by
  ext u; rw [mem_cluster_iff, mem_cluster_iff]
  have hstep : ∀ {α β : Config E},
      (∀ e : E, G.isCrossing S e → α e = false) →
      (∀ e : E, ¬ G.isIncident S e → α e = β e) →
      ∀ {x y : V}, G.connRel freePartition α x y → x ∉ S → G.connRel freePartition β x y := by
    intro α β hcr hagree x y hxy
    induction hxy with
    | rel a c hac =>
      intro ha; rcases hac with hbot | ⟨e, he, hend⟩
      · subst hbot; exact Relation.EqvGen.refl _
      · have hc : c ∉ S := fun hc => ha ((G.connRel_crossing_false hcr (Relation.EqvGen.rel a c (Or.inr ⟨e, he, hend⟩))).mpr hc)
        have hni : ¬ G.isIncident S e := by
          unfold isIncident; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
        exact Relation.EqvGen.rel a c (Or.inr ⟨e, by rwa [← hagree e hni], hend⟩)
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm a c hac ih =>
      intro hc; exact Relation.EqvGen.symm _ _ (ih fun ha => hc ((G.connRel_crossing_false hcr hac).mp ha))
    | trans a c d hac _ ih1 ih2 =>
      intro ha; exact Relation.EqvGen.trans _ _ _ (ih1 ha) (ih2 fun hc => ha ((G.connRel_crossing_false hcr hac).mpr hc))
  exact ⟨fun h => hstep hcr1 hag h hb, fun h => hstep hcr2 (fun e he => (hag e he).symm) h hb⟩

/-- Monotonicity of `Ψ(K) = -E^K Z` via the exact finite 3-stage adaptive edge-query coupling
from Appendix A. -/
theorem psi_mono (G : FinGraph V E) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (U : Finset V) (b : V) (hbU : b ∉ U)
    {F : Finset V → ℝ} (hF_inc : IsIncSetFn F)
    {K L : Finset V} (hKL : K ⊆ L) :
    let g := fun S : Finset V => G.delExpect p q S (fun ω => F (G.cluster ω b))
    let Z := fun ω : Config E =>
      if b ∉ G.clusterUnion ω U then F (G.cluster ω b) - g (G.clusterUnion ω U) else 0;
    -G.delExpect p q K Z ≤ -G.delExpect p q L Z := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  dsimp only
  set g : Finset V → ℝ := fun S => G.delExpect p q S (fun ω => F (G.cluster ω b))
  have hF_cfg_inc : IsIncreasing (fun ω => F (G.cluster ω b)) := fun ω₁ ω₂ hle =>
    hF_inc _ _ (G.cluster_mono hle b)
  let disc (Q : Finset E) (σ : Config E) : Finset V :=
    G.clusterUnion (fun e => if e ∈ Q then σ e else false) U
  have hdisc_mono : ∀ (Q : Finset E) (σ₁ σ₂ : Config E),
      (∀ e ∈ Q, σ₁ e = true → σ₂ e = true) → disc Q σ₁ ⊆ disc Q σ₂ := fun Q σ₁ σ₂ h =>
    G.clusterUnion_mono (fun e he => by
      by_cases hQ : e ∈ Q
      · simp only [if_pos hQ] at he ⊢; exact h e hQ he
      · simp [hQ] at he) U
  have hdisc_insert_mono : ∀ (Q : Finset E) (σ : Config E) (e : E) (bv : Bool),
      e ∉ Q → disc Q σ ⊆ disc (insert e Q) (flipTo σ e bv) := fun Q σ e bv he =>
    G.clusterUnion_mono (fun e' he' => by
      by_cases hQ : e' ∈ Q
      · have hne : e' ≠ e := fun h => he (h ▸ hQ)
        simp only [if_pos hQ] at he'
        simp [Finset.mem_insert_of_mem hQ, flipTo, Function.update_of_ne hne, he']
      · simp [hQ] at he') U
  -- Clean exact Stage 2 theorem (Stage 3 is just 2 lines using `condDelExpect_le_aux` + `delExpect_le_condDelExpect_aux`!):
  have hstage2 : ∀ (S_L : Finset V) (hbSL : b ∉ S_L) (Q₁ : Finset E)
      (hQ1_sep : ∀ e : E, G.isCrossing S_L e → e ∈ Q₁)
      (σL1 : Config E)
      (hQ1_sep_f : ∀ e : E, G.isCrossing S_L e → σL1 e = false)
      (r : ℕ) (Q : Finset E) (hr : (Finset.univ \ Q).card = r) (hQ1Q : Q₁ ⊆ Q)
      (σL σK σaux : Config E)
      (hconsL : G.isConsistent L Q σL)
      (hconsK : G.isConsistent K Q σK)
      (hconsA : G.isConsistent S_L Q σaux)
      (hσL_eq : ∀ e ∈ Q₁, σL e = σL1 e)
      (hσLK : ∀ e ∈ Q, σL e = true → σK e = true)
      (hσLA : ∀ e ∈ Q, ¬ G.isIncident S_L e → σL e = true → σaux e = true)
      (hSL_sub : S_L ⊆ disc Q σK)
      (hQ_inc : ∀ e ∈ Q, G.isIncident (disc Q σK) e),
      G.condDelExpect p q K Q σK (fun ω =>
        if b ∉ G.clusterUnion ω U then g (G.clusterUnion ω U) - F (G.cluster ω b) else 0) ≤
      G.condDelExpect p q S_L Q σaux (fun ω => F (G.cluster ω b)) -
      G.condDelExpect p q L Q σL (fun ω => F (G.cluster ω b)) := by
    intro S_L hbSL Q₁ hQ1_sep σL1 hQ1_sep_f r
    induction r with
    | zero =>
      intro Q hr hQ1Q σL σK σaux hconsL hconsK hconsA hσL_eq hσLK hσLA hSL_sub hQ_inc
      have hQu : Q = Finset.univ :=
        Finset.Subset.antisymm (Finset.subset_univ Q) (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hr))
      subst hQu
      have hclosed : ∀ e : E, G.isCrossing (disc Finset.univ σK) e → e ∈ Finset.univ ∧ σK e = false := by
        intro e hc; refine ⟨Finset.mem_univ e, ?_⟩
        by_contra hne; have ht : σK e = true := by cases h : σK e <;> simp_all
        simp only [disc] at hc
        rcases hc with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [mem_clusterUnion_iff] at hs; rcases hs with ⟨v, hv, hvs⟩
          exact hd ((mem_clusterUnion_iff _ _ _ _).mpr ⟨v, hv, Relation.EqvGen.trans _ _ _ hvs
            (Relation.EqvGen.rel _ _ (Or.inr ⟨e, by simp [ht], Or.inl ⟨rfl, rfl⟩⟩))⟩)
        · rw [mem_clusterUnion_iff] at hd; rcases hd with ⟨v, hv, hvd⟩
          exact hs ((mem_clusterUnion_iff _ _ _ _).mpr ⟨v, hv, Relation.EqvGen.trans _ _ _ hvd
            (Relation.EqvGen.rel _ _ (Or.inr ⟨e, by simp [ht], Or.inr ⟨rfl, rfl⟩⟩))⟩)
      have hsepL : ∀ e : E, G.isCrossing S_L e → e ∈ Finset.univ ∧ σL e = false := fun e hc =>
        ⟨Finset.mem_univ e, by rw [hσL_eq e (hQ1_sep e hc), hQ1_sep_f e hc]⟩
      set S_K := disc Finset.univ σK
      have hK_eq : G.condDelExpect p q K Finset.univ σK (fun ω =>
          if b ∉ G.clusterUnion ω U then g (G.clusterUnion ω U) - F (G.cluster ω b) else 0) =
          if b ∉ S_K then g S_K - G.condDelExpect p q K Finset.univ σK (fun ω => F (G.cluster ω b)) else 0 := by
        rw [G.condDelExpect_univ_Q hp0 hp1 hq0 hconsK, G.condDelExpect_univ_Q hp0 hp1 hq0 hconsK]
        have hcuK := G.clusterUnion_eq_of_disc_closed U Finset.univ σK hclosed (fun _ _ => rfl)
        change (if b ∉ G.clusterUnion σK U then g (G.clusterUnion σK U) - F (G.cluster σK b) else 0) = _
        rw [hcuK]
      rw [hK_eq]
      by_cases hbK : b ∉ S_K
      · rw [if_pos hbK]
        have h1 : g S_K ≤ G.condDelExpect p q S_L Finset.univ σaux (fun ω => F (G.cluster ω b)) :=
          G.delExpect_le_condDelExpect_aux hp0 hp1 hq hSL_sub hQ_inc hconsA hF_cfg_inc
        have h2 : G.condDelExpect p q L Finset.univ σL (fun ω => F (G.cluster ω b)) ≤
            G.condDelExpect p q K Finset.univ σK (fun ω => F (G.cluster ω b)) :=
          G.condDelExpect_mono hp0 hp1 hq hKL hconsL hconsK hσLK hF_cfg_inc
        linarith
      · rw [if_neg hbK]
        have haux_L : G.condDelExpect p q L Finset.univ σL (fun ω => F (G.cluster ω b)) ≤
            G.condDelExpect p q S_L Finset.univ σaux (fun ω => F (G.cluster ω b)) := by
          rw [G.condDelExpect_univ_Q hp0 hp1 hq0 hconsL, G.condDelExpect_univ_Q hp0 hp1 hq0 hconsA]
          -- On `¬ isIncident S_L`, `σL ≤ σaux`! Compare via `cluster_eq_of_out_agree` + `cluster_mono`.
          let σL_out : Config E := fun e => if G.isIncident S_L e then false else σL e
          have heq_out : G.cluster σL b = G.cluster σL_out b :=
            G.cluster_eq_of_out_agree hbSL (fun e hc => (hsepL e hc).2)
              (fun e hc => by
                have hinc : G.isIncident S_L e := by unfold isCrossing at hc; unfold isIncident; tauto
                simp [σL_out, hinc])
              (fun e hni => by simp [σL_out, hni])
          rw [heq_out]
          exact hF_inc _ _ (G.cluster_mono (fun e he => by
            by_cases hni : G.isIncident S_L e
            · simp [σL_out, hni] at he
            · simp only [σL_out, if_neg hni] at he
              exact hσLA e (Finset.mem_univ e) hni he) b)
        linarith
    | succ r ih =>
      intro Q hr hQ1Q σL σK σaux hconsL hconsK hconsA hσL_eq hσLK hσLA hSL_sub hQ_inc
      have hsepL : ∀ e : E, G.isCrossing S_L e → e ∈ Q ∧ σL e = false := fun e hc =>
        ⟨hQ1Q (hQ1_sep e hc), by rw [hσL_eq e (hQ1_sep e hc), hQ1_sep_f e hc]⟩
      by_cases hex : ∃ e : E, e ∉ Q ∧ G.isIncident (disc Q σK) e
      · obtain ⟨e, heQ, heInc⟩ := hex
        set pL := G.condEdgeProb p q L Q σL e
        set pK := G.condEdgeProb p q K Q σK e
        set pA := G.condEdgeProb p q S_L Q σaux e
        have hpL_m := G.condEdgeProb_mem_Icc hp0 hp1 hq0 hconsL e
        have hpK_m := G.condEdgeProb_mem_Icc hp0 hp1 hq0 hconsK e
        have hpA_m := G.condEdgeProb_mem_Icc hp0 hp1 hq0 hconsA e
        have hpLK : pL ≤ pK := G.condEdgeProb_mono hp0 hp1 hq hKL hconsL hconsK hσLK e
        have hcard' : (Finset.univ \ insert e Q).card = r := by
          have : Finset.univ \ insert e Q = (Finset.univ \ Q).erase e := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ, true_and]; tauto
          rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heQ⟩), hr]; exact Nat.add_sub_cancel r 1
        -- Expand all 3 expectations by querying `e`.
        let lhsF (bK : Bool) := G.condDelExpect p q K (insert e Q) (flipTo σK e bK) (fun ω =>
          if b ∉ G.clusterUnion ω U then g (G.clusterUnion ω U) - F (G.cluster ω b) else 0)
        let auxF (bA : Bool) := G.condDelExpect p q S_L (insert e Q) (flipTo σaux e bA) (fun ω => F (G.cluster ω b))
        let lF (bL : Bool) := G.condDelExpect p q L (insert e Q) (flipTo σL e bL) (fun ω => F (G.cluster ω b))
        rw [G.condDelExpect_query hp0 hp1 hq0 hconsK heQ,
            G.condDelExpect_query hp0 hp1 hq0 hconsA heQ,
            G.condDelExpect_query hp0 hp1 hq0 hconsL heQ]
        have hstep : ∀ (bL bK bA : Bool),
            (bL = true → bK = true) →
            (¬ G.isIncident S_L e → bL = true → bA = true) →
            (bL = true → ¬ G.isIncident L e) →
            (bK = true → ¬ G.isIncident K e) →
            (bA = true → ¬ G.isIncident S_L e) →
            lhsF bK ≤ auxF bA - lF bL := fun bL bK bA hLK' hLA' hcL' hcK' hcA' => by
          apply ih (insert e Q) hcard' (hQ1Q.trans (Finset.subset_insert e Q))
            (flipTo σL e bL) (flipTo σK e bK) (flipTo σaux e bA)
          · cases bL
            · exact G.isConsistent_insert_false hconsL e
            · exact G.isConsistent_insert_true hconsL (hcL' rfl)
          · cases bK
            · exact G.isConsistent_insert_false hconsK e
            · exact G.isConsistent_insert_true hconsK (hcK' rfl)
          · cases bA
            · exact G.isConsistent_insert_false hconsA e
            · exact G.isConsistent_insert_true hconsA (hcA' rfl)
          · intro e' he'
            have hne : e' ≠ e := fun h => heQ (h ▸ hQ1Q he')
            simp [flipTo, Function.update_of_ne hne, hσL_eq e' he']
          · intro e' he' ht
            rcases Finset.mem_insert.mp he' with rfl | hmem
            · simp only [flipTo, Function.update_self] at ht ⊢; exact hLK' ht
            · have hne : e' ≠ e := fun h => heQ (h ▸ hmem)
              simp only [flipTo, Function.update_of_ne hne] at ht ⊢; exact hσLK e' hmem ht
          · intro e' he' hni ht
            rcases Finset.mem_insert.mp he' with rfl | hmem
            · simp only [flipTo, Function.update_self] at ht ⊢; exact hLA' hni ht
            · have hne : e' ≠ e := fun h => heQ (h ▸ hmem)
              simp only [flipTo, Function.update_of_ne hne] at ht ⊢; exact hσLA e' hmem hni ht
          · exact hSL_sub.trans (hdisc_insert_mono Q σK e bK heQ)
          · intro e' he'
            rcases Finset.mem_insert.mp he' with heq | hmem
            · subst heq; exact heInc.imp (fun h => hdisc_insert_mono Q σK e' bK heQ h)
                (fun h => hdisc_insert_mono Q σK e' bK heQ h)
            · exact (hQ_inc e' hmem).imp (fun h => hdisc_insert_mono Q σK e bK heQ h)
                (fun h => hdisc_insert_mono Q σK e bK heQ h)
        -- Split on whether `e` is incident to `S_L`:
        by_cases hincSL : G.isIncident S_L e
        · have hpA0 : pA = 0 := G.condEdgeProb_eq_zero_of_incident hp0 hp1 hq0 hconsA hincSL
          have hcL_if : 0 < pL → ¬ G.isIncident L e := fun hp hi =>
            hp.ne' (G.condEdgeProb_eq_zero_of_incident hp0 hp1 hq0 hconsL hi)
          have hcK_if : 0 < pK → ¬ G.isIncident K e := fun hp hi =>
            hp.ne' (G.condEdgeProb_eq_zero_of_incident hp0 hp1 hq0 hconsK hi)
          change pK * lhsF true + (1 - pK) * lhsF false ≤
            (pA * auxF true + (1 - pA) * auxF false) - (pL * lF true + (1 - pL) * lF false)
          rw [hpA0, zero_mul, sub_zero, one_mul]
          by_cases hL0 : pL = 0
          · rw [hL0, zero_mul, sub_zero, one_mul]
            by_cases hK0 : pK = 0
            · rw [hK0, zero_mul, sub_zero, one_mul, zero_add]
              have hFF := hstep false false false (fun h => Bool.noConfusion h) (fun _ h => Bool.noConfusion h)
                (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
              linarith
            · have hKpos : 0 < pK := lt_of_le_of_ne hpK_m.1 (Ne.symm hK0)
              have hT := hstep false true false (fun h => by cases h) (fun _ h => by cases h) (fun h => by cases h) (fun _ => hcK_if hKpos) (fun h => by cases h)
              have hF := hstep false false false (fun h => by cases h) (fun _ h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
              nlinarith [hpK_m.1, hpK_m.2]
          · have hLpos : 0 < pL := lt_of_le_of_ne hpL_m.1 (Ne.symm hL0)
            have hKpos : 0 < pK := lt_of_lt_of_le hLpos hpLK
            have hTT := hstep true true false (fun _ => rfl) (fun h _ => (h hincSL).elim)
              (fun _ => hcL_if hLpos) (fun _ => hcK_if hKpos) (fun h => by cases h)
            have hFT := hstep false true false (by simp) (by simp) (by simp) (fun _ => hcK_if hKpos) (fun h => by cases h)
            have hFF := hstep false false false (by simp) (by simp) (by simp) (by simp) (fun h => by cases h)
            nlinarith [hpL_m.1, hpLK, hpK_m.2]
        · -- `¬ G.isIncident S_L e`: so `pL ≤ pA` as well! 4-way coupling!
          have hpLA : pL ≤ pA :=
            G.condDelExpect_le_aux hp0 hp1 hq hconsL hconsA hsepL hσLA
              (fun ω₁ ω₂ hle => by
                by_cases h1 : ω₁ e = true
                · simp [h1, hle e h1]
                · have h1f : ω₁ e = false := by cases h : ω₁ e <;> simp_all
                  simp [h1f]; split_ifs <;> norm_num)
              (fun ω₁ ω₂ hag => by simp [hag e hincSL])
          have hcL_if : 0 < pL → ¬ G.isIncident L e := fun hp hi =>
            hp.ne' (G.condEdgeProb_eq_zero_of_incident hp0 hp1 hq0 hconsL hi)
          have hcK_if : 0 < pK → ¬ G.isIncident K e := fun hp hi =>
            hp.ne' (G.condEdgeProb_eq_zero_of_incident hp0 hp1 hq0 hconsK hi)
          have hcA_if : 0 < pA → ¬ G.isIncident S_L e := fun _ => hincSL
          by_cases hKA : pK ≤ pA
          · -- Order: 0 ≤ pL ≤ pK ≤ pA ≤ 1. Weights: pL, pK-pL, pA-pK, 1-pA on (T,T,T), (F,T,T), (F,F,T), (F,F,F).
            have h1 : pL * lhsF true ≤ pL * (auxF true - lF true) := by
              by_cases h0 : pL = 0; · simp [h0]
              · have hp := lt_of_le_of_ne hpL_m.1 (Ne.symm h0)
                exact mul_le_mul_of_nonneg_left (hstep true true true (fun _ => rfl) (fun _ _ => rfl)
                  (fun _ => hcL_if hp) (fun _ => hcK_if (lt_of_lt_of_le hp hpLK)) (fun _ => hincSL)) hpL_m.1
            have h2 : (pK - pL) * lhsF true ≤ (pK - pL) * (auxF true - lF false) := by
              by_cases h0 : pK - pL = 0; · simp [h0]
              · have hd := lt_of_le_of_ne (sub_nonneg.mpr hpLK) (Ne.symm h0)
                have hKp : 0 < pK := by linarith
                exact mul_le_mul_of_nonneg_left (hstep false true true (by simp) (by simp) (by simp)
                  (fun _ => hcK_if hKp) (fun _ => hincSL)) hd.le
            have h3 : (pA - pK) * lhsF false ≤ (pA - pK) * (auxF true - lF false) := by
              exact mul_le_mul_of_nonneg_left (hstep false false true (by simp) (by simp) (by simp)
                (by simp) (fun _ => hincSL)) (sub_nonneg.mpr hKA)
            have h4 : (1 - pA) * lhsF false ≤ (1 - pA) * (auxF false - lF false) := by
              exact mul_le_mul_of_nonneg_left (hstep false false false (by simp) (by simp) (by simp)
                (by simp) (by simp)) (sub_nonneg.mpr hpA_m.2)
            linarith
          · -- Order: 0 ≤ pL ≤ pA < pK ≤ 1. Weights: pL, pA-pL, pK-pA, 1-pK on (T,T,T), (F,T,T), (F,T,F), (F,F,F).
            have hAK : pA ≤ pK := le_of_not_ge hKA
            have h1 : pL * lhsF true ≤ pL * (auxF true - lF true) := by
              by_cases h0 : pL = 0; · simp [h0]
              · have hp := lt_of_le_of_ne hpL_m.1 (Ne.symm h0)
                exact mul_le_mul_of_nonneg_left (hstep true true true (fun _ => rfl) (fun _ _ => rfl)
                  (fun _ => hcL_if hp) (fun _ => hcK_if (lt_of_lt_of_le hp hpLK)) (fun _ => hincSL)) hpL_m.1
            have h2 : (pA - pL) * lhsF true ≤ (pA - pL) * (auxF true - lF false) := by
              by_cases h0 : pA - pL = 0; · simp [h0]
              · have hd := lt_of_le_of_ne (sub_nonneg.mpr hpLA) (Ne.symm h0)
                have hKp : 0 < pK := by linarith
                exact mul_le_mul_of_nonneg_left (hstep false true true (by simp) (by simp) (by simp)
                  (fun _ => hcK_if hKp) (fun _ => hincSL)) hd.le
            have h3 : (pK - pA) * lhsF true ≤ (pK - pA) * (auxF false - lF false) := by
              by_cases h0 : pK - pA = 0; · simp [h0]
              · have hd := lt_of_le_of_ne (sub_nonneg.mpr hAK) (Ne.symm h0)
                have hKp : 0 < pK := by linarith
                exact mul_le_mul_of_nonneg_left (hstep false true false (by simp) (by simp) (by simp)
                  (fun _ => hcK_if hKp) (by simp)) hd.le
            have h4 : (1 - pK) * lhsF false ≤ (1 - pK) * (auxF false - lF false) := by
              exact mul_le_mul_of_nonneg_left (hstep false false false (by simp) (by simp) (by simp)
                (by simp) (by simp)) (sub_nonneg.mpr hpK_m.2)
            linarith
      · -- Stage 2 is COMPLETE! No unqueried edge is incident to `S_K = disc Q σK`.
        set S_K := disc Q σK
        have hclosed : ∀ e : E, G.isCrossing S_K e → e ∈ Q ∧ σK e = false := by
          intro e hc
          have hinc : G.isIncident S_K e := by unfold isCrossing at hc; unfold isIncident; tauto
          have heQ : e ∈ Q := by by_contra h; exact hex ⟨e, h, hinc⟩
          refine ⟨heQ, ?_⟩
          by_contra hne; have ht : σK e = true := by cases h : σK e <;> simp_all
          rcases hc with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · rw [mem_clusterUnion_iff] at hs; rcases hs with ⟨v, hv, hvs⟩
            exact hd ((mem_clusterUnion_iff _ _ _ _).mpr ⟨v, hv, Relation.EqvGen.trans _ _ _ hvs
              (Relation.EqvGen.rel _ _ (Or.inr ⟨e, by simp [heQ, ht], Or.inl ⟨rfl, rfl⟩⟩))⟩)
          · rw [mem_clusterUnion_iff] at hd; rcases hd with ⟨v, hv, hvd⟩
            exact hs ((mem_clusterUnion_iff _ _ _ _).mpr ⟨v, hv, Relation.EqvGen.trans _ _ _ hvd
              (Relation.EqvGen.rel _ _ (Or.inr ⟨e, by simp [heQ, ht], Or.inr ⟨rfl, rfl⟩⟩))⟩)
        have hK_eq : G.condDelExpect p q K Q σK (fun ω =>
            if b ∉ G.clusterUnion ω U then g (G.clusterUnion ω U) - F (G.cluster ω b) else 0) =
            if b ∉ S_K then g S_K - G.condDelExpect p q K Q σK (fun ω => F (G.cluster ω b)) else 0 := by
          rw [G.condDelExpect_congr_support hp0 hp1 hq0 hconsK (g := fun ω =>
            if b ∉ S_K then g S_K - F (G.cluster ω b) else 0) (fun ω hm _ => by
              rw [G.clusterUnion_eq_of_disc_closed U Q σK hclosed hm])]
          by_cases hbK : b ∉ S_K
          · simp only [hbK, ↓reduceIte, not_false_eq_true]
            unfold condDelExpect
            have : ∑ ω, G.condDelProb p q K Q σK ω * (g S_K - F (G.cluster ω b)) =
                (∑ ω, G.condDelProb p q K Q σK ω) * g S_K -
                ∑ ω, G.condDelProb p q K Q σK ω * F (G.cluster ω b) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
            simpa only [not_false_eq_true, ↓reduceIte, this, G.sum_condDelProb_eq_one hp0 hp1 hq0 hconsK, one_mul] using rfl
          · simp only [hbK, ↓reduceIte]; unfold condDelExpect; simp
        rw [hK_eq]
        by_cases hbK : b ∉ S_K
        · rw [if_pos hbK]
          have h1 : g S_K ≤ G.condDelExpect p q S_L Q σaux (fun ω => F (G.cluster ω b)) :=
            G.delExpect_le_condDelExpect_aux hp0 hp1 hq hSL_sub hQ_inc hconsA hF_cfg_inc
          have h2 : G.condDelExpect p q L Q σL (fun ω => F (G.cluster ω b)) ≤
              G.condDelExpect p q K Q σK (fun ω => F (G.cluster ω b)) :=
            G.condDelExpect_mono hp0 hp1 hq hKL hconsL hconsK hσLK hF_cfg_inc
          linarith
        · rw [if_neg hbK]
          have haux_L : G.condDelExpect p q L Q σL (fun ω => F (G.cluster ω b)) ≤
              G.condDelExpect p q S_L Q σaux (fun ω => F (G.cluster ω b)) := by
            let f_out : Config E → ℝ := fun ω => F (G.cluster (fun e => if G.isIncident S_L e then false else ω e) b)
            have hf_out_inc : IsIncreasing f_out := fun ω₁ ω₂ hle =>
              hF_inc _ _ (G.cluster_mono (fun e he => by
                by_cases hi : G.isIncident S_L e
                · simp [hi] at he
                · simp only [if_neg hi] at he ⊢; exact hle e he) b)
            have hf_out_dep : ∀ ω₁ ω₂ : Config E, (∀ e, ¬ G.isIncident S_L e → ω₁ e = ω₂ e) → f_out ω₁ = f_out ω₂ := by
              intro ω₁ ω₂ hag; dsimp [f_out]; congr 2; funext e
              by_cases hi : G.isIncident S_L e <;> simp [hi, hag]
            have hL_eq : G.condDelExpect p q L Q σL (fun ω => F (G.cluster ω b)) =
                G.condDelExpect p q L Q σL f_out :=
              G.condDelExpect_congr_support hp0 hp1 hq0 hconsL fun ω hm _ => by
                dsimp [f_out]; congr 1
                exact G.cluster_eq_of_out_agree hbSL
                  (fun e hc => by rw [hm e (hsepL e hc).1, (hsepL e hc).2])
                  (fun e hc => by
                    have hi : G.isIncident S_L e := by unfold isCrossing at hc; unfold isIncident; tauto
                    simp [hi])
                  (fun e hni => by simp [hni])
            have hA_eq : G.condDelExpect p q S_L Q σaux (fun ω => F (G.cluster ω b)) =
                G.condDelExpect p q S_L Q σaux f_out :=
              G.condDelExpect_congr_support hp0 hp1 hq0 hconsA fun ω _ hd => by
                dsimp [f_out]; congr 2; funext e
                by_cases hi : G.isIncident S_L e
                · simp [hi, hd e hi]
                · simp [hi]
            rw [hL_eq, hA_eq]
            exact G.condDelExpect_le_aux hp0 hp1 hq hconsL hconsA hsepL hσLA hf_out_inc hf_out_dep
          linarith
  -- Now run Stage 1 (explore S_L = C_U^L) by recursion on `(univ \ Q).card`!
  have hstage1 : ∀ (r : ℕ) (Q : Finset E) (hr : (Finset.univ \ Q).card = r)
      (σL σK : Config E)
      (hconsL : G.isConsistent L Q σL) (hconsK : G.isConsistent K Q σK)
      (hσLK : ∀ e ∈ Q, σL e = true → σK e = true)
      (hQ_inc : ∀ e ∈ Q, G.isIncident (disc Q σL) e),
      G.condDelExpect p q K Q σK (fun ω =>
        if b ∉ G.clusterUnion ω U then g (G.clusterUnion ω U) - F (G.cluster ω b) else 0) ≤
      G.condDelExpect p q L Q σL (fun ω =>
        if b ∉ G.clusterUnion ω U then g (G.clusterUnion ω U) - F (G.cluster ω b) else 0) := by
    intro r; induction r with
    | zero =>
    · -- `r = 0`: `Q = Finset.univ`, so no unqueried edges remain; reuse the exact same Stage 2 launch!
      intro Q hr σL σK hconsL hconsK hσLK hQ_inc
      have hQu : Q = Finset.univ :=
        Finset.Subset.antisymm (Finset.subset_univ Q) (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hr))
      subst hQu
      set S_L := disc Finset.univ σL
      have hclosedL : ∀ e : E, G.isCrossing S_L e → e ∈ Finset.univ ∧ σL e = false := by
        intro e hc; refine ⟨Finset.mem_univ e, ?_⟩
        by_contra hne
        have ht : σL e = true := Bool.eq_true_of_ne_false hne
        rcases hc with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [mem_clusterUnion_iff] at hs; rcases hs with ⟨v, hv, hvs⟩
          exact hd ((mem_clusterUnion_iff _ _ _ _).mpr ⟨v, hv, Relation.EqvGen.trans _ _ _ hvs
            (Relation.EqvGen.rel _ _ (Or.inr ⟨e, by simp [ht], Or.inl ⟨rfl, rfl⟩⟩))⟩)
        · rw [mem_clusterUnion_iff] at hd; rcases hd with ⟨v, hv, hvd⟩
          exact hs ((mem_clusterUnion_iff _ _ _ _).mpr ⟨v, hv, Relation.EqvGen.trans _ _ _ hvd
            (Relation.EqvGen.rel _ _ (Or.inr ⟨e, by simp [ht], Or.inr ⟨rfl, rfl⟩⟩))⟩)
      have hL_eq : G.condDelExpect p q L Finset.univ σL (fun ω =>
          if b ∉ G.clusterUnion ω U then g (G.clusterUnion ω U) - F (G.cluster ω b) else 0) =
          if b ∉ S_L then g S_L - G.condDelExpect p q L Finset.univ σL (fun ω => F (G.cluster ω b)) else 0 := by
        rw [G.condDelExpect_univ_Q hp0 hp1 hq0 hconsL, G.condDelExpect_univ_Q hp0 hp1 hq0 hconsL]
        rw [G.clusterUnion_eq_of_disc_closed U Finset.univ σL hclosedL (fun _ _ => rfl)]
      rw [hL_eq]
      by_cases hbSL : b ∉ S_L
      · rw [if_pos hbSL]
        have hg_eq : g S_L = G.condDelExpect p q S_L Finset.univ (fun _ => false) (fun ω => F (G.cluster ω b)) := by
          dsimp [g]; unfold delExpect condDelExpect delProb condDelProb delZ condDelZ
          have hwt : ∀ ω, G.condDelWeight p q S_L Finset.univ (fun _ => false) ω = G.delWeight p q S_L ω := by
            intro ω; unfold condDelWeight delWeight
            by_cases hd : ∀ e, G.isIncident S_L e → ω e = false
            · -- WAIT: if Q = Finset.univ, we might have edges NOT incident to S_L — impossible by hQ_inc!
              simp [hd, fun e he => hd e (hQ_inc e he)]
            · simp [hd]
          simp_rw [hwt]
        rw [hg_eq]
        exact hstage2 S_L hbSL Finset.univ (fun e hc => (hclosedL e hc).1) σL (fun e hc => (hclosedL e hc).2)
          0 Finset.univ (by simp) (Finset.Subset.refl _) σL σK (fun _ => false)
          hconsL hconsK (fun _ _ _ => rfl) (fun _ _ => rfl) hσLK
          (fun e he hni _ => (hni (hQ_inc e he)).elim)
          (hdisc_mono Finset.univ σL σK hσLK)
          (fun e he => (hQ_inc e he).imp (fun h => hdisc_mono Finset.univ σL σK hσLK h)
            (fun h => hdisc_mono Finset.univ σL σK hσLK h))
      · rw [if_neg hbSL, G.condDelExpect_univ_Q hp0 hp1 hq0 hconsK]
        have hbK : b ∈ G.clusterUnion σK U := by
          have hbL : b ∈ G.clusterUnion σL U := by
            rw [G.clusterUnion_eq_of_disc_closed U Finset.univ σL hclosedL (fun _ _ => rfl)]; tauto
          exact G.clusterUnion_mono (fun e he => hσLK e (Finset.mem_univ e) he) U hbL
        simp [hbK]
    | succ r ih =>
      intro Q hr σL σK hconsL hconsK hσLK hQ_inc
      by_cases hex : ∃ e : E, e ∉ Q ∧ G.isIncident (disc Q σL) e
      · obtain ⟨e, heQ, heInc⟩ := hex
        set pL := G.condEdgeProb p q L Q σL e
        set pK := G.condEdgeProb p q K Q σK e
        have hpL_m := G.condEdgeProb_mem_Icc hp0 hp1 hq0 hconsL e
        have hpK_m := G.condEdgeProb_mem_Icc hp0 hp1 hq0 hconsK e
        have hpLK : pL ≤ pK := G.condEdgeProb_mono hp0 hp1 hq hKL hconsL hconsK hσLK e
        have hcard' : (Finset.univ \ insert e Q).card = r := by
          have : Finset.univ \ insert e Q = (Finset.univ \ Q).erase e := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ, true_and]; tauto
          rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heQ⟩), hr]; exact Nat.add_sub_cancel r 1
        have hcL_if : 0 < pL → ¬ G.isIncident L e := fun hp hi =>
          hp.ne' (G.condEdgeProb_eq_zero_of_incident hp0 hp1 hq0 hconsL hi)
        have hcK_if : 0 < pK → ¬ G.isIncident K e := fun hp hi =>
          hp.ne' (G.condEdgeProb_eq_zero_of_incident hp0 hp1 hq0 hconsK hi)
        let fZ := fun ω => if b ∉ G.clusterUnion ω U then g (G.clusterUnion ω U) - F (G.cluster ω b) else 0
        let lhsF (bK : Bool) := G.condDelExpect p q K (insert e Q) (flipTo σK e bK) fZ
        let rhsF (bL : Bool) := G.condDelExpect p q L (insert e Q) (flipTo σL e bL) fZ
        rw [G.condDelExpect_query hp0 hp1 hq0 hconsK heQ, G.condDelExpect_query hp0 hp1 hq0 hconsL heQ]
        have hstep : ∀ (bL bK : Bool), (bL = true → bK = true) →
            (bL = true → ¬ G.isIncident L e) → (bK = true → ¬ G.isIncident K e) →
            lhsF bK ≤ rhsF bL := fun bL bK hLK' hcL' hcK' => by
          dsimp only [lhsF, rhsF, fZ]
          apply ih (insert e Q) hcard' (flipTo σL e bL) (flipTo σK e bK)
          · cases bL; exact G.isConsistent_insert_false hconsL e; exact G.isConsistent_insert_true hconsL (hcL' rfl)
          · cases bK; exact G.isConsistent_insert_false hconsK e; exact G.isConsistent_insert_true hconsK (hcK' rfl)
          · intro e' he' ht; rcases Finset.mem_insert.mp he' with rfl | hmem
            · simp only [flipTo, Function.update_self] at ht ⊢; exact hLK' ht
            · have hne : e' ≠ e := fun h => heQ (h ▸ hmem)
              simp only [flipTo, Function.update_of_ne hne] at ht ⊢; exact hσLK e' hmem ht
          · intro e' he'; rcases Finset.mem_insert.mp he' with heq | hmem
            · subst heq; exact heInc.imp (fun h => hdisc_insert_mono Q σL e' bL heQ h)
                (fun h => hdisc_insert_mono Q σL e' bL heQ h)
            · exact (hQ_inc e' hmem).imp (fun h => hdisc_insert_mono Q σL e bL heQ h)
                (fun h => hdisc_insert_mono Q σL e bL heQ h)
        have h1 : pL * lhsF true ≤ pL * rhsF true := by
          by_cases h0 : pL = 0; · simp [h0]
          · have hp := lt_of_le_of_ne hpL_m.1 (Ne.symm h0)
            exact mul_le_mul_of_nonneg_left (hstep true true (fun _ => rfl) (fun _ => hcL_if hp)
              (fun _ => hcK_if (lt_of_lt_of_le hp hpLK))) hpL_m.1
        have h2 : (pK - pL) * lhsF true ≤ (pK - pL) * rhsF false := by
          by_cases h0 : pK - pL = 0; · simp [h0]
          · have hd := lt_of_le_of_ne (sub_nonneg.mpr hpLK) (Ne.symm h0)
            have hKp : 0 < pK := by linarith
            exact mul_le_mul_of_nonneg_left (hstep false true (by simp) (by simp) (fun _ => hcK_if hKp)) hd.le
        have h3 : (1 - pK) * lhsF false ≤ (1 - pK) * rhsF false :=
          mul_le_mul_of_nonneg_left (hstep false false (by simp) (by simp) (by simp)) (sub_nonneg.mpr hpK_m.2)
        linarith
      · -- Stage 1 is COMPLETE! Launch Stage 2 with `S_L = disc Q σL`, `Q₁ = Q`, `σaux = fun _ => false`!
        set S_L := disc Q σL
        have hclosedL : ∀ e : E, G.isCrossing S_L e → e ∈ Q ∧ σL e = false := by
          intro e hc
          have hinc : G.isIncident S_L e := by unfold isCrossing at hc; unfold isIncident; tauto
          have heQ : e ∈ Q := by by_contra h; exact hex ⟨e, h, hinc⟩
          refine ⟨heQ, ?_⟩
          by_contra hne
          have ht : σL e = true := Bool.eq_true_of_ne_false hne
          rcases hc with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · rw [mem_clusterUnion_iff] at hs; rcases hs with ⟨v, hv, hvs⟩
            exact hd ((mem_clusterUnion_iff _ _ _ _).mpr ⟨v, hv, Relation.EqvGen.trans _ _ _ hvs
              (Relation.EqvGen.rel _ _ (Or.inr ⟨e, by simp [heQ, ht], Or.inl ⟨rfl, rfl⟩⟩))⟩)
          · rw [mem_clusterUnion_iff] at hd; rcases hd with ⟨v, hv, hvd⟩
            exact hs ((mem_clusterUnion_iff _ _ _ _).mpr ⟨v, hv, Relation.EqvGen.trans _ _ _ hvd
              (Relation.EqvGen.rel _ _ (Or.inr ⟨e, by simp [heQ, ht], Or.inr ⟨rfl, rfl⟩⟩))⟩)
        have hL_eq : G.condDelExpect p q L Q σL (fun ω =>
            if b ∉ G.clusterUnion ω U then g (G.clusterUnion ω U) - F (G.cluster ω b) else 0) =
            if b ∉ S_L then g S_L - G.condDelExpect p q L Q σL (fun ω => F (G.cluster ω b)) else 0 := by
          rw [G.condDelExpect_congr_support hp0 hp1 hq0 hconsL (g := fun ω =>
            if b ∉ S_L then g S_L - F (G.cluster ω b) else 0) (fun ω hm _ => by
              rw [G.clusterUnion_eq_of_disc_closed U Q σL hclosedL hm])]
          by_cases hbSL : b ∉ S_L
          · simp only [hbSL, ↓reduceIte]; unfold condDelExpect
            have : ∑ ω, G.condDelProb p q L Q σL ω * (g S_L - F (G.cluster ω b)) =
                (∑ ω, G.condDelProb p q L Q σL ω) * g S_L -
                ∑ ω, G.condDelProb p q L Q σL ω * F (G.cluster ω b) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
            simp only [not_false_eq_true, ↓reduceIte]
            rw [this, G.sum_condDelProb_eq_one hp0 hp1 hq0 hconsL, one_mul]
          · simp only [hbSL, ↓reduceIte]; unfold condDelExpect; simp
        rw [hL_eq]
        by_cases hbSL : b ∉ S_L
        · rw [if_pos hbSL]
          -- Note `g S_L = condDelExpect S_L Q (fun _ => false) (F(C_b))` since every e ∈ Q is incident to S_L!
          have hg_eq : g S_L = G.condDelExpect p q S_L Q (fun _ => false) (fun ω => F (G.cluster ω b)) := by
            dsimp [g]; unfold delExpect condDelExpect delProb condDelProb delZ condDelZ
            have hwt : ∀ ω, G.condDelWeight p q S_L Q (fun _ => false) ω = G.delWeight p q S_L ω := by
              intro ω; unfold condDelWeight delWeight
              by_cases hd : ∀ e, G.isIncident S_L e → ω e = false
              · rw [if_pos hd, if_pos (fun e he => hd e (hQ_inc e he))]
              · simp [hd]
            simp_rw [hwt]
          rw [hg_eq]
          exact hstage2 S_L hbSL Q (fun e hc => (hclosedL e hc).1) σL (fun e hc => (hclosedL e hc).2)
            (Finset.univ \ Q).card Q rfl (Finset.Subset.refl Q) σL σK (fun _ => false)
            hconsL hconsK (fun _ _ _ => rfl) (fun _ _ => rfl) hσLK
            (fun e he hni _ => (hni (hQ_inc e he)).elim)
            (hdisc_mono Q σL σK hσLK)
            (fun e he => (hQ_inc e he).imp (fun h => hdisc_mono Q σL σK hσLK h)
              (fun h => hdisc_mono Q σL σK hσLK h))
        · rw [if_neg hbSL]
          have hK0 : G.condDelExpect p q K Q σK (fun ω =>
              if b ∉ G.clusterUnion ω U then g (G.clusterUnion ω U) - F (G.cluster ω b) else 0) = 0 := by
            unfold condDelExpect; apply Finset.sum_eq_zero; intro ω _
            by_cases hm : ∀ e ∈ Q, ω e = σK e
            · have hbK : b ∈ G.clusterUnion ω U := by
                have hbSL' : b ∈ S_L := not_not.mp hbSL
                have hsub : S_L ⊆ G.clusterUnion ω U := G.clusterUnion_mono (fun e he => by
                  by_cases hQ : e ∈ Q
                  · simp only [if_pos hQ] at he; rw [hm e hQ]; exact hσLK e hQ he
                  · simp [hQ] at he) U
                exact hsub hbSL'
              simp [hbK]
            · unfold condDelProb condDelWeight; simp [hm]
          rw [hK0]
  -- Apply `hstage1` at `Q = ∅`!
  have h := hstage1 (Finset.univ \ ∅).card ∅ rfl (fun _ => false) (fun _ => false)
    (fun _ he => by simp at he) (fun _ he => by simp at he) (fun _ he => by simp at he) (fun _ he => by simp at he)
  rw [G.condDelExpect_empty_Q, G.condDelExpect_empty_Q] at h
  have hneg : ∀ (M : Finset V), -G.delExpect p q M (fun ω =>
      if b ∉ G.clusterUnion ω U then F (G.cluster ω b) - g (G.clusterUnion ω U) else 0) =
      G.delExpect p q M (fun ω =>
        if b ∉ G.clusterUnion ω U then g (G.clusterUnion ω U) - F (G.cluster ω b) else 0) := by
    intro M; unfold delExpect; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ω _ => by
      dsimp only
      by_cases hb : b ∈ G.clusterUnion ω U
      · simp [hb]
      · simp [hb]; ring
  rw [hneg K, hneg L]
  exact h

/-! ### Main theorem: Jiang–Lang–Sun connection inequality (`\eqref{J}`) -/

set_option maxHeartbeats 800000 in
/-- Exact statement of `\eqref{J}` in Appendix A:
on any finite free FK graph with `p ∈ [0, 1]`, `q ≥ 1`, a single vertex `x`,
and nonempty sets `A, Y`,
`φ(x ↔ Y) ≥ φ(x ↔ A) · min_{a ∈ A} φ(a ↔ Y)`. -/
theorem jls_connection_ineq (G : FinGraph V E) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q)
    (x : V) {A Y : Finset V} (hA : A.Nonempty) (hY : Y.Nonempty) :
    G.fkEventProb freePartition p q (fun ω => G.connToSet ω x A) *
      A.inf' hA (fun a => G.fkEventProb freePartition p q (fun ω => G.connToSet ω a Y)) ≤
    G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Y) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- Helper: evaluate `fkEventProb` at `p = 0` and `p = 1`.
  have hprob_zero : ∀ (P : Config E → Prop),
      G.fkEventProb freePartition 0 q P = if P (fun _ => false) then 1 else 0 := by
    intro P; unfold fkEventProb fkProb fkZ
    have hw : ∀ ω : Config E, G.fkWeight freePartition 0 q ω =
        if ω = (fun _ => false) then q ^ G.compCount freePartition (fun _ => false) else 0 := by
      intro ω; unfold fkWeight
      by_cases h : ω = (fun _ => false)
      · subst h; simp [openCount, closedCount]
      · have hex : ∃ e, ω e = true := by
          by_contra hall; push_neg at hall; apply h; funext e; cases hω : ω e <;> simp_all
        obtain ⟨e, he⟩ := hex
        have hpos : 0 < openCount ω := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
        simp [h, zero_pow hpos.ne']
    simp_rw [hw]
    have hqne : q ^ G.compCount freePartition (fun _ => false) ≠ 0 := by positivity
    rw [Finset.sum_eq_single (fun _ => false) (fun ω _ hne => by simp [hne]) (by simp)]
    rw [Finset.sum_eq_single (fun _ => false) (fun ω _ hne => by simp [hne]) (by simp)]
    by_cases hP : P (fun _ => false) <;> simp [hP, hqne]
  have hprob_one : ∀ (P : Config E → Prop),
      G.fkEventProb freePartition 1 q P = if P (fun _ => true) then 1 else 0 := by
    intro P; unfold fkEventProb fkProb fkZ
    have hw : ∀ ω : Config E, G.fkWeight freePartition 1 q ω =
        if ω = (fun _ => true) then q ^ G.compCount freePartition (fun _ => true) else 0 := by
      intro ω; unfold fkWeight
      by_cases h : ω = (fun _ => true)
      · subst h; simp [openCount, closedCount]
      · have hex : ∃ e, ω e = false := by
          by_contra hall; push_neg at hall; apply h; funext e; cases hω : ω e <;> simp_all
        obtain ⟨e, he⟩ := hex
        have hpos : 0 < closedCount ω := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
        simp [h, zero_pow hpos.ne']
    simp_rw [hw]
    have hqne : q ^ G.compCount freePartition (fun _ => true) ≠ 0 := by positivity
    rw [Finset.sum_eq_single (fun _ => true) (fun ω _ hne => by simp [hne]) (by simp)]
    rw [Finset.sum_eq_single (fun _ => true) (fun ω _ hne => by simp [hne]) (by simp)]
    by_cases hP : P (fun _ => true) <;> simp [hP, hqne]
  by_cases h0 : p = 0
  · subst h0; simp_rw [hprob_zero]
    by_cases hxA : G.connToSet (fun _ => false) x A
    · rcases hxA with ⟨a, ha, hxa⟩
      have heq : x = a := (G.connRel_all_false_iff x a).mp hxa
      subst heq
      rw [if_pos ⟨x, ha, Relation.EqvGen.refl x⟩, one_mul]
      exact Finset.inf'_le (fun a => if G.connToSet (fun _ => false) a Y then (1 : ℝ) else 0) ha
    · rw [if_neg hxA, zero_mul]; split_ifs <;> norm_num
  by_cases h1 : p = 1
  · subst h1; simp_rw [hprob_one]
    by_cases hxA : G.connToSet (fun _ => true) x A
    · rw [if_pos hxA, one_mul]
      by_cases hall : ∀ a ∈ A, G.connToSet (fun _ => true) a Y
      · rcases hxA with ⟨a, ha, hxa⟩
        rcases hall a ha with ⟨y, hy, hay⟩
        rw [if_pos ⟨y, hy, Relation.EqvGen.trans _ _ _ hxa hay⟩]
        exact le_trans (Finset.inf'_le _ ha) (by simp [hall a ha])
      · push_neg at hall; rcases hall with ⟨a, ha, hna⟩
        have hinf : A.inf' hA (fun a => if G.connToSet (fun _ => true) a Y then (1 : ℝ) else 0) ≤ 0 :=
          le_trans (Finset.inf'_le _ ha) (by simp [hna])
        exact le_trans hinf (by split_ifs <;> norm_num)
    · rw [if_neg hxA, zero_mul]; split_ifs <;> norm_num
  by_cases hxA : x ∈ A
  · have hP1 : G.fkEventProb freePartition p q (fun ω => G.connToSet ω x A) = 1 := by
      have hall : ∀ ω, G.connToSet ω x A := fun ω => ⟨x, hxA, Relation.EqvGen.refl x⟩
      unfold fkEventProb; simp only [hall, ↓reduceIte]
      exact G.sum_fkProb_eq_one freePartition hp0 hp1 hq0
    rw [hP1, one_mul]
    exact Finset.inf'_le _ hxA
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have hp_lt : p < 1 := lt_of_le_of_ne hp1 h1
  let lA : List V := A.toList
  have hlA_nd : lA.Nodup := Finset.nodup_toList A
  have hx_not_lA : x ∉ lA := fun h => hxA (Finset.mem_toList.mp h)
  let vs : List V := lA ++ [x]
  have hvs_nd : vs.Nodup := List.nodup_append.mpr ⟨hlA_nd, List.nodup_singleton x,
    fun a ha b hb heq => hx_not_lA (by rw [← List.mem_singleton.mp hb, ← heq]; exact ha)⟩
  let n : ℕ := vs.length
  have hn_pos : 0 < n := by dsimp [n, vs]; simp
  let v : Fin n → V := fun i => vs.get i
  have hv_inj : Function.Injective v := List.nodup_iff_injective_get.mp hvs_nd
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩
  have hv_last : v last = x := by dsimp [v, last, n, vs]; simp [List.get_eq_getElem]
  have hv_lt_mem : ∀ j : Fin n, j.val < n - 1 ↔ v j ∈ A := fun j => by
    constructor
    · intro hj
      have hj' : j.val < lA.length := by dsimp [n, vs] at hj; simp at hj; omega
      have hget : v j = lA[j.val] := by dsimp [v, vs]; exact List.getElem_append_left hj'
      rw [hget]; exact Finset.mem_toList.mp (List.getElem_mem hj')
    · intro hj; by_contra hge
      have heq : j = last := Fin.ext (by dsimp [last]; have := j.isLt; omega)
      subst heq; exact hxA (hv_last ▸ hj)
  let Uset (j : Fin n) : Finset V := Finset.univ.filter (fun u => ∃ i : Fin n, i < j ∧ v i = u)
  let Dev (j : Fin n) (ω : Config E) : Prop := ¬ G.connToSet ω (v j) (Uset j)
  have hP_Dev_pos : ∀ j : Fin n, 0 < G.fkEventProb freePartition p q (Dev j) := fun j => by
    have h0_in : Dev j (fun _ => false) := by
      rintro ⟨u, hu, hconn⟩
      have heq : v j = u := (G.connRel_all_false_iff _ _).mp hconn
      have ⟨i, hij, hvi⟩ := (Finset.mem_filter.mp hu).2
      exact lt_irrefl j ((hv_inj (hvi.trans heq.symm)) ▸ hij)
    have hle : G.fkProb freePartition p q (fun _ => false) ≤ G.fkEventProb freePartition p q (Dev j) := by
      unfold fkEventProb
      have hs := Finset.single_le_sum (f := fun ω => if Dev j ω then G.fkProb freePartition p q ω else 0)
        (fun ω _ => by by_cases hD : Dev j ω <;> simp [hD, G.fkProb_nonneg freePartition hp0 hp1 hq0 ω])
        (Finset.mem_univ (fun _ => false))
      rw [if_pos h0_in] at hs
      refine hs.trans (le_of_eq (Finset.sum_congr rfl fun ω _ => by by_cases hD : Dev j ω <;> simp [hD]))
    exact lt_of_lt_of_le (G.fkProb_pos freePartition hp_pos hp_lt hq0 (fun _ => false)) hle
  have hP_Dev_pos' : ∀ j : Fin n,
      0 < G.fkExpect freePartition p q (fun ω => if Dev j ω then (1 : ℝ) else 0) := fun j => by
    have heq : G.fkExpect freePartition p q (fun ω => if Dev j ω then (1 : ℝ) else 0) =
        G.fkEventProb freePartition p q (Dev j) := by
      unfold fkExpect fkEventProb
      exact Finset.sum_congr rfl fun ω _ => by by_cases hD : Dev j ω <;> simp [hD]
    rw [heq]; exact hP_Dev_pos j
  let w : Fin n → ℝ := WellFounded.fix (InvImage.wf (fun j : Fin n => n - 1 - j.val) wellFounded_lt)
    (fun j ih =>
      if hlast : j.val = n - 1 then 1
      else -(∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i) |>.attach,
        ih i.1 (by change n - 1 - i.1.val < n - 1 - j.val; have := (Finset.mem_filter.mp i.2).2; have := i.1.isLt; have := j.isLt; omega) *
        G.fkExpect freePartition p q (fun ω =>
          if Dev j ω ∧ v i.1 ∈ G.cluster ω (v j) then (1 : ℝ) else 0)) /
        G.fkExpect freePartition p q (fun ω => if Dev j ω then (1 : ℝ) else 0))
  have hw_last : w last = 1 := by
    dsimp [w]; rw [WellFounded.fix_eq]; exact if_pos (rfl : last.val = n - 1)
  have hw_lt : ∀ j : Fin n, j.val < n - 1 →
      w j = -(∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
        w i * G.fkExpect freePartition p q (fun ω =>
          if Dev j ω ∧ v i ∈ G.cluster ω (v j) then (1 : ℝ) else 0)) /
        G.fkExpect freePartition p q (fun ω => if Dev j ω then (1 : ℝ) else 0) := by
    intro j hj; dsimp [w]; rw [WellFounded.fix_eq]; rw [if_neg (by omega : j.val ≠ n - 1)]
    exact congrArg (fun s => -s / G.fkExpect freePartition p q (fun ω => if Dev j ω then (1 : ℝ) else 0))
      (Finset.sum_attach (Finset.univ.filter (fun i : Fin n => j < i))
        (fun i => w i * G.fkExpect freePartition p q (fun ω =>
          if Dev j ω ∧ v i ∈ G.cluster ω (v j) then (1 : ℝ) else 0)))
  let wv (u : V) : ℝ := if h : ∃ i : Fin n, v i = u then w h.choose else 0
  have hwv_v : ∀ i : Fin n, wv (v i) = w i := fun i => by
    have hex : ∃ k : Fin n, v k = v i := ⟨i, rfl⟩
    dsimp [wv]; rw [dif_pos hex]; exact congrArg w (hv_inj hex.choose_spec)
  let W (S : Finset V) : ℝ := ∑ u ∈ S, wv u
  have hW_split : ∀ (j : Fin n) (ω : Config E), Dev j ω →
      W (G.cluster ω (v j)) = w j + ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
        w i * (if v i ∈ G.cluster ω (v j) then 1 else 0) := by
    intro j ω hDj; dsimp [W]
    have h1 : ∑ u ∈ G.cluster ω (v j), wv u =
        ∑ u ∈ Finset.univ, if u ∈ G.cluster ω (v j) then wv u else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hsub : ∑ u ∈ G.cluster ω (v j), wv u =
        ∑ i : Fin n, w i * (if v i ∈ G.cluster ω (v j) then 1 else 0) := by
      rw [h1]
      have h2 : ∑ i : Fin n, w i * (if v i ∈ G.cluster ω (v j) then 1 else 0) =
          ∑ u ∈ Finset.univ.image v, if u ∈ G.cluster ω (v j) then wv u else 0 := by
        rw [Finset.sum_image (fun a _ b _ h => hv_inj h)]
        exact Finset.sum_congr rfl fun i _ => by rw [hwv_v i]; split_ifs <;> ring
      rw [h2]; symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ hnu
      have h0 : wv u = 0 := by
        dsimp [wv]; rw [dif_neg (fun ⟨i, hi⟩ => hnu (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩))]
      simp [h0]
    rw [hsub]
    have hno_lt : ∀ i : Fin n, i < j → v i ∉ G.cluster ω (v j) := fun i hij hmem =>
      hDj ⟨v i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hij, rfl⟩, (G.mem_cluster_iff _ _ _).mp hmem⟩
    have hpart : (Finset.univ : Finset (Fin n)) =
        insert j (Finset.univ.filter (fun i : Fin n => j < i) ∪ Finset.univ.filter (fun i : Fin n => i < j)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with h1 | h2 | h3
      · exact Or.inr (Or.inr h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inl h3)
    nth_rw 1 [hpart]
    rw [Finset.sum_insert (by simp),
        Finset.sum_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => lt_asymm h1 h2))]
    have h0_lt : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j), w i * (if v i ∈ G.cluster ω (v j) then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hno_lt i (Finset.mem_filter.mp hi).2]
    rw [h0_lt, add_zero, if_pos (G.mem_cluster_self ω (v j)), mul_one]
  have hmean_zero : ∀ j : Fin n, j.val < n - 1 →
      G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω (v j)) else 0) = 0 := by
    intro j hj
    have heq : G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω (v j)) else 0) =
        w j * G.fkExpect freePartition p q (fun ω => if Dev j ω then 1 else 0) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
          w i * G.fkExpect freePartition p q (fun ω => if Dev j ω ∧ v i ∈ G.cluster ω (v j) then 1 else 0) := by
      unfold fkExpect
      have hterm : ∀ ω, G.fkProb freePartition p q ω * (if Dev j ω then W (G.cluster ω (v j)) else 0) =
          w j * (G.fkProb freePartition p q ω * (if Dev j ω then 1 else 0)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
            w i * (G.fkProb freePartition p q ω * (if Dev j ω ∧ v i ∈ G.cluster ω (v j) then 1 else 0)) := by
        intro ω; by_cases hD : Dev j ω
        · rw [if_pos hD, hW_split j ω hD, mul_add, Finset.mul_sum, if_pos hD, mul_one]
          congr 1; · ring
          · exact Finset.sum_congr rfl fun i _ => by simp only [hD, true_and]; split_ifs <;> ring
        · simp [hD]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm]; congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    rw [heq, hw_lt j hj]; have := (hP_Dev_pos' j).ne'; field_simp; ring
  have hW_last : ∀ ω, Dev last ω → W (G.cluster ω (v last)) = 1 := fun ω hD => by
    rw [hW_split last ω hD, hw_last]
    have hempty : Finset.univ.filter (fun i : Fin n => last < i) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact not_lt.mpr (by change i.val ≤ n - 1; omega)
    rw [hempty, Finset.sum_empty, add_zero]
  have hfirst_decomp : ∀ (j : Fin n) (ω : Config E) (h : Finset V → ℝ),
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => j ≤ i),
        (if Dev i ω then W (G.cluster ω (v i)) * h (G.cluster ω (v i)) else 0) =
      ∑ u ∈ Finset.univ \ G.clusterUnion ω (Uset j), wv u * h (G.cluster ω u) := by
    intro j ω h
    have hRHS : ∑ u ∈ Finset.univ \ G.clusterUnion ω (Uset j), wv u * h (G.cluster ω u) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => v k ∉ G.clusterUnion ω (Uset j)),
          w k * h (G.cluster ω (v k)) := by
      have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => v k ∉ G.clusterUnion ω (Uset j)),
            w k * h (G.cluster ω (v k)) =
          ∑ u ∈ (Finset.univ.filter (fun k : Fin n => v k ∉ G.clusterUnion ω (Uset j))).image v,
            wv u * h (G.cluster ω u) := by
        rw [Finset.sum_image (fun a _ b _ heq => hv_inj heq)]
        exact Finset.sum_congr rfl fun k _ => by rw [hwv_v k]
      rw [h1]; symm; apply Finset.sum_subset
      · intro u hu; rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
      · intro u hu hnu
        have h0 : wv u = 0 := by
          dsimp [wv]; rw [dif_neg]
          rintro ⟨k, rfl⟩; apply hnu
          exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_sdiff.mp hu).2⟩, rfl⟩
        simp [h0]
    rw [hRHS]
    have hLHS : ∑ i ∈ Finset.univ.filter (fun i : Fin n => j ≤ i),
          (if Dev i ω then W (G.cluster ω (v i)) * h (G.cluster ω (v i)) else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => j ≤ i),
          ∑ k : Fin n, if Dev i ω ∧ v k ∈ G.cluster ω (v i) then w k * h (G.cluster ω (v k)) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hD : Dev i ω
      · rw [if_pos hD]; dsimp [W]
        have hWc : (∑ u ∈ G.cluster ω (v i), wv u) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => v k ∈ G.cluster ω (v i)), w k := by
          symm
          have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => v k ∈ G.cluster ω (v i)), w k =
              ∑ u ∈ (Finset.univ.filter (fun k : Fin n => v k ∈ G.cluster ω (v i))).image v, wv u := by
            rw [Finset.sum_image (fun a _ b _ heq => hv_inj heq)]
            exact Finset.sum_congr rfl fun k _ => (hwv_v k).symm
          rw [h1]; apply Finset.sum_subset
          · intro u hu; rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp hk).2
          · intro u hu hnu; dsimp [wv]; rw [dif_neg]
            rintro ⟨k, rfl⟩; exact hnu (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hu⟩, rfl⟩)
        rw [hWc, Finset.sum_mul, ← Finset.sum_filter]
        have hf_eq : Finset.univ.filter (fun k : Fin n => Dev i ω ∧ v k ∈ G.cluster ω (v i)) =
            Finset.univ.filter (fun k : Fin n => v k ∈ G.cluster ω (v i)) := by ext k; simp [hD]
        rw [hf_eq]
        exact Finset.sum_congr rfl fun k hk => by
          rw [G.cluster_eq_of_conn ω ((G.mem_cluster_iff ω (v i) (v k)).mp (Finset.mem_filter.mp hk).2)]
      · simp [hD]
    rw [hLHS, Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : v k ∉ G.clusterUnion ω (Uset j)
    · rw [if_pos hk]
      let S := Finset.univ.filter (fun m : Fin n => v m ∈ G.cluster ω (v k))
      have hSne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, G.mem_cluster_self ω (v k)⟩⟩
      let i₀ : Fin n := S.min' hSne
      have hi₀_conn : G.connRel freePartition ω (v i₀) (v k) :=
        Relation.EqvGen.symm _ _ ((G.mem_cluster_iff _ _ _).mp (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2)
      have hki₀ : v k ∈ G.cluster ω (v i₀) := (G.mem_cluster_iff _ _ _).mpr hi₀_conn
      have hi₀_ge : j ≤ i₀ := by
        by_contra hlt; push_neg at hlt
        exact hk ((mem_clusterUnion_iff _ _ _ _).mpr ⟨v i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₀, hlt, rfl⟩, hi₀_conn⟩)
      have hDi₀ : Dev i₀ ω := by
        rintro ⟨u, hu, hc⟩; rcases (Finset.mem_filter.mp hu).2 with ⟨m, hm, hvm⟩; subst hvm
        have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m,
          (G.mem_cluster_iff _ _ _).mpr (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hi₀_conn) hc)⟩
        exact not_lt.mpr (Finset.min'_le S m hmS) hm
      have huniq : ∀ i : Fin n, j ≤ i → Dev i ω ∧ v k ∈ G.cluster ω (v i) → i = i₀ := fun i _ ⟨hDi, hki⟩ => by
        have hconn_i := (G.mem_cluster_iff _ _ _).mp hki
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          (G.mem_cluster_iff _ _ _).mpr (Relation.EqvGen.symm _ _ hconn_i)⟩
        have hle1 : i₀ ≤ i := Finset.min'_le S i hiS
        have hle2 : i ≤ i₀ := by
          by_contra hgt; push_neg at hgt
          exact hDi ⟨v i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₀, hgt, rfl⟩,
            Relation.EqvGen.trans _ _ _ hconn_i (Relation.EqvGen.symm _ _ hi₀_conn)⟩
        exact le_antisymm hle2 hle1
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => j ≤ i),
            (if Dev i ω ∧ v k ∈ G.cluster ω (v i) then w k * h (G.cluster ω (v k)) else 0)
          = ∑ i ∈ Finset.univ.filter (fun i : Fin n => j ≤ i),
            (if i = i₀ then w k * h (G.cluster ω (v k)) else 0) :=
            Finset.sum_congr rfl fun i hi => by
              by_cases heq : i = i₀
              · subst heq; simp [hDi₀, hki₀]
              · simp only [heq, ↓reduceIte]
                rw [if_neg (fun h' => heq (huniq i (Finset.mem_filter.mp hi).2 h'))]
        _ = w k * h (G.cluster ω (v k)) := by
            simp [Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_ge⟩]
    · rw [if_neg hk]; apply Finset.sum_eq_zero; intro i hi
      rw [if_neg]; rintro ⟨hDi, hki⟩
      rcases (mem_clusterUnion_iff _ _ _ _).mp (not_not.mp hk) with ⟨u, hu, hc⟩
      rcases (Finset.mem_filter.mp hu).2 with ⟨m, hm, hvm⟩; subst hvm
      exact hDi ⟨v m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, lt_of_lt_of_le hm (Finset.mem_filter.mp hi).2, rfl⟩,
        Relation.EqvGen.trans _ _ _ ((G.mem_cluster_iff _ _ _).mp hki) (Relation.EqvGen.symm _ _ hc)⟩
  -- Core claim \eqref{signed} by strong descending induction on `n - 1 - j.val`.
  have hsigned : ∀ (k : ℕ) (j : Fin n), n - 1 - j.val = k →
      ∀ (F : Finset V → ℝ), (∀ S, 0 ≤ F S) → IsIncSetFn F →
      0 ≤ G.fkExpect freePartition p q (fun ω =>
        if Dev j ω then W (G.cluster ω (v j)) * F (G.cluster ω (v j)) else 0) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j hjk F hF_nn hF_inc
      by_cases hk0 : k = 0
      · have hj : j = last := Fin.ext (by change j.val = n - 1; have := j.isLt; omega)
        subst hj; unfold fkExpect; apply Finset.sum_nonneg; intro ω _
        by_cases hD : Dev last ω
        · simp only [hD, ↓reduceIte, hW_last ω hD, one_mul]
          exact mul_nonneg (G.fkProb_nonneg freePartition hp0 hp1 hq0 ω) (hF_nn _)
        · simp [hD]
      · have hj_lt : j.val < n - 1 := by omega
        set U := Uset j
        set b := v j
        have hbU : b ∉ U := fun h => by
          have ⟨i, hij, hvi⟩ := (Finset.mem_filter.mp h).2; exact lt_irrefl j ((hv_inj hvi) ▸ hij)
        have hDev_iff : ∀ ω, Dev j ω ↔ b ∉ G.clusterUnion ω U := fun ω =>
          ⟨fun hD hm => by rcases (mem_clusterUnion_iff _ _ _ _).mp hm with ⟨u, hu, hc⟩; exact hD ⟨u, hu, Relation.EqvGen.symm _ _ hc⟩,
           fun hn ⟨u, hu, hc⟩ => hn ((mem_clusterUnion_iff _ _ _ _).mpr ⟨u, hu, Relation.EqvGen.symm _ _ hc⟩)⟩
        let mop (H : Finset V → ℝ) (S : Finset V) : ℝ :=
          G.delExpect p q S (fun ω => G.delExpect p q (G.clusterUnion ω U) (fun ω' => H (G.cluster ω' b)))
        -- For every nonnegative increasing H, mop H is nonnegative increasing and E[1_{D_j} W(C_j) mop H(C_j)] ≤ E[1_{D_j} W(C_j) H(C_j)].
        have hmop : ∀ (H : Finset V → ℝ), (∀ S, 0 ≤ H S) → IsIncSetFn H →
            (∀ S, 0 ≤ mop H S) ∧ IsIncSetFn (mop H) ∧
            G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω b) * mop H (G.cluster ω b) else 0) ≤
            G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω b) * H (G.cluster ω b) else 0) := by
          intro H hH_nn hH_inc
          let g : Finset V → ℝ := fun S => G.delExpect p q S (fun ω => H (G.cluster ω b))
          let Z : Config E → ℝ := fun ω => if b ∉ G.clusterUnion ω U then H (G.cluster ω b) - g (G.clusterUnion ω U) else 0
          let Ψ : Finset V → ℝ := fun K => -G.delExpect p q K Z
          have hg_nn : ∀ S, 0 ≤ g S := fun S => Finset.sum_nonneg fun ω _ =>
            mul_nonneg (G.delProb_nonneg hp0 hp_lt hq0 S ω) (hH_nn _)
          have hg_anti : ∀ S T : Finset V, S ⊆ T → g T ≤ g S := fun S T hST =>
            G.delExpect_mono_set hp_pos hp_lt hq hST (fun _ _ hle => hH_inc _ _ (G.cluster_mono hle b))
          have hmop_nn : ∀ S, 0 ≤ mop H S := fun S => Finset.sum_nonneg fun ω _ =>
            mul_nonneg (G.delProb_nonneg hp0 hp_lt hq0 S ω) (hg_nn _)
          have hmop_inc : IsIncSetFn (mop H) := fun S T hST => by
            have hneg := G.delExpect_mono_set hp_pos hp_lt hq hST (f := fun ω => -g (G.clusterUnion ω U))
              (fun _ _ hle => neg_le_neg (hg_anti _ _ (G.clusterUnion_mono hle U)))
            have heq : ∀ M, G.delExpect p q M (fun ω => -g (G.clusterUnion ω U)) = -mop H M := fun M => by
              dsimp [mop, g]; unfold delExpect; rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
            rw [heq T, heq S] at hneg; linarith
          -- E[Z | C_U = S] = 0 for every S!
          have hcondZ_zero : ∀ S : Finset V,
              G.delExpect p q ∅ (fun ω => if G.clusterUnion ω U = S then Z ω else 0) = 0 := by
            intro S; by_cases hbS : b ∉ S
            · let hout : Config E → ℝ := fun ω => H (G.cluster (fun e => if G.isIncident S e then false else ω e) b) - g S
              have heq_in : ∀ ω, (if G.clusterUnion ω U = S then Z ω else 0) =
                  (if G.clusterUnion ω U = S then hout ω else 0) := fun ω => by
                by_cases hS : G.clusterUnion ω U = S
                · rw [if_pos hS, if_pos hS]; dsimp [Z, hout]; rw [hS, if_pos hbS]; congr 2
                  exact G.cluster_eq_of_out_agree hbS
                    (fun e hc => by
                      by_contra hne; have ht : ω e = true := by cases h : ω e <;> simp_all
                      rcases hc with ⟨hs, hd⟩ | ⟨hs, hd⟩
                      · rw [← hS, mem_clusterUnion_iff] at hs; rcases hs with ⟨v', hv', hvs⟩
                        exact hd (hS ▸ (mem_clusterUnion_iff _ _ _ _).mpr ⟨v', hv', Relation.EqvGen.trans _ _ _ hvs
                          (Relation.EqvGen.rel _ _ (Or.inr ⟨e, ht, Or.inl ⟨rfl, rfl⟩⟩))⟩)
                      · rw [← hS, mem_clusterUnion_iff] at hd; rcases hd with ⟨v', hv', hvd⟩
                        exact hs (hS ▸ (mem_clusterUnion_iff _ _ _ _).mpr ⟨v', hv', Relation.EqvGen.trans _ _ _ hvd
                          (Relation.EqvGen.rel _ _ (Or.inr ⟨e, ht, Or.inr ⟨rfl, rfl⟩⟩))⟩))
                    (fun e hc => by
                      have hi : G.isIncident S e := by unfold isCrossing at hc; unfold isIncident; tauto
                      simp [hi])
                    (fun e hni => by simp [hni])
                · simp [hS]
              simp_rw [heq_in]
              rw [G.delExpect_clusterUnion_eq hp0 hp_lt hq0 ∅ U S hout (fun ω₁ ω₂ hag => by
                dsimp [hout]; congr 3; funext e; by_cases hi : G.isIncident S e <;> simp [hi, hag])]
              rw [Finset.empty_union]
              have hS_out : G.delExpect p q S hout = 0 := by
                have heqS : G.delExpect p q S hout = G.delExpect p q S (fun ω => H (G.cluster ω b) - g S) := by
                  unfold delExpect delProb delWeight; refine Finset.sum_congr rfl fun ω _ => ?_
                  by_cases hd : ∀ e, G.isIncident S e → ω e = false
                  · have heq_ω : (fun e => if G.isIncident S e then false else ω e) = ω := by
                      funext e; by_cases hi : G.isIncident S e
                      · simp [hi, hd e hi]
                      · simp [hi]
                    dsimp only [hout]; rw [heq_ω]
                  · simp [hd]
                rw [heqS]; dsimp [g]; unfold delExpect
                have : ∑ ω, G.delProb p q S ω * (H (G.cluster ω b) - ∑ ω', G.delProb p q S ω' * H (G.cluster ω' b)) =
                    (∑ ω, G.delProb p q S ω * H (G.cluster ω b)) -
                    (∑ ω, G.delProb p q S ω) * (∑ ω', G.delProb p q S ω' * H (G.cluster ω' b)) := by
                  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun _ _ => by ring
                rw [this, G.sum_delProb_eq_one hp0 hp_lt hq0 S, one_mul, sub_self]
              rw [hS_out, mul_zero]
            · unfold delExpect; apply Finset.sum_eq_zero; intro ω _
              by_cases hS : G.clusterUnion ω U = S
              · dsimp [Z]; simp [hS, hbS]
              · simp [hS]
          have hEZ_zero : G.fkExpect freePartition p q Z = 0 := by
            rw [← G.delExpect_empty]
            have hsumS : G.delExpect p q ∅ Z =
                ∑ S : Finset V, G.delExpect p q ∅ (fun ω => if G.clusterUnion ω U = S then Z ω else 0) := by
              unfold delExpect; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun ω _ => by simp
            rw [hsumS]; exact Finset.sum_eq_zero fun S _ => hcondZ_zero S
          have hPsi_nn : ∀ K, 0 ≤ Ψ K := fun K => by
            have := G.psi_mono hp_pos hp_lt hq U b hbU hH_inc (Finset.empty_subset K)
            dsimp [Ψ, Z, g] at this ⊢; rw [G.delExpect_empty] at this; linarith [hEZ_zero]
          have hPsi_inc : IsIncSetFn Ψ := fun K L hKL => G.psi_mono hp_pos hp_lt hq U b hbU hH_inc hKL
          -- E[1_{D_j} W(C_j) Z] = -∑_{i>j} E[1_{D_i} W(C_i) Z] = ∑_{i>j} E[1_{D_i} W(C_i) Ψ(C_i)] ≥ 0!
          have hsum_all : G.fkExpect freePartition p q (fun ω =>
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => j ≤ i),
                (if Dev i ω then W (G.cluster ω (v i)) * Z ω else 0)) = 0 := by
            have heq : ∀ ω, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j ≤ i),
                  (if Dev i ω then W (G.cluster ω (v i)) * Z ω else 0) =
                (∑ u ∈ Finset.univ \ G.clusterUnion ω U, wv u) * Z ω := fun ω => by
              have := hfirst_decomp j ω (fun _ => 1); simp only [mul_one] at this
              rw [← this, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
            simp_rw [heq]; rw [← G.delExpect_empty]
            have hsumS : G.delExpect p q ∅ (fun ω => (∑ u ∈ Finset.univ \ G.clusterUnion ω U, wv u) * Z ω) =
                ∑ S : Finset V, (∑ u ∈ Finset.univ \ S, wv u) *
                  G.delExpect p q ∅ (fun ω => if G.clusterUnion ω U = S then Z ω else 0) := by
              unfold delExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ω _ => ?_
              have : ∑ S : Finset V, (∑ u ∈ Finset.univ \ S, wv u) *
                  (G.delProb p q ∅ ω * if G.clusterUnion ω U = S then Z ω else 0) =
                  G.delProb p q ∅ ω * ((∑ u ∈ Finset.univ \ G.clusterUnion ω U, wv u) * Z ω) := by
                simp; ring
              exact this.symm
            rw [hsumS]; exact Finset.sum_eq_zero fun S _ => by rw [hcondZ_zero S, mul_zero]
          have hterm_i : ∀ i : Fin n, j < i →
              G.fkExpect freePartition p q (fun ω => if Dev i ω then W (G.cluster ω (v i)) * (-Z ω) else 0) =
              G.fkExpect freePartition p q (fun ω => if Dev i ω then W (G.cluster ω (v i)) * Ψ (G.cluster ω (v i)) else 0) := by
            intro i hij
            have hsplit : ∀ (f : Config E → ℝ), G.fkExpect freePartition p q f =
                ∑ S : Finset V, G.delExpect p q ∅ (fun ω => if G.clusterUnion ω {v i} = S then f ω else 0) := by
              intro f; rw [← G.delExpect_empty]; unfold delExpect; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun ω _ => by simp
            rw [hsplit, hsplit]; refine Finset.sum_congr rfl fun S _ => ?_
            have hcu_s : ∀ ω, G.clusterUnion ω {v i} = G.cluster ω (v i) := fun ω => by
              ext u; simp [mem_clusterUnion_iff, mem_cluster_iff]
            simp_rw [hcu_s]
            by_cases havoid : (∀ u ∈ U, u ∉ S) ∧ b ∉ S
            · -- On `C_i = S`, `D_i` is measurable w.r.t. `S`, and `-Z` depends only on `out(S)`!
              have hDi_iff : ∀ ω, G.cluster ω (v i) = S → (Dev i ω ↔ ∀ m : Fin n, m < i → v m ∉ S) := fun ω hS => by
                dsimp [Dev, connToSet, Uset]; constructor
                · intro h m hm hmS; exact h ⟨v m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, hm, rfl⟩,
                    (G.mem_cluster_iff _ _ _).mp (hS ▸ hmS)⟩
                · rintro h ⟨u, hu, hc⟩; rcases (Finset.mem_filter.mp hu).2 with ⟨m, hm, hvm⟩; subst hvm
                  exact h m hm (hS ▸ (G.mem_cluster_iff _ _ _).mpr hc)
              by_cases hDS : ∀ m : Fin n, m < i → v m ∉ S
              · let Zout : Config E → ℝ := fun ω => -Z (fun e => if G.isIncident S e then false else ω e)
                have hZout_dep : ∀ ω₁ ω₂ : Config E, (∀ e, ¬ G.isIncident S e → ω₁ e = ω₂ e) → Zout ω₁ = Zout ω₂ := by
                  intro ω₁ ω₂ hag; dsimp [Zout]; congr 2; funext e; by_cases hi : G.isIncident S e <;> simp [hi, hag]
                have hZ_eq_out : ∀ ω, G.cluster ω (v i) = S → -Z ω = Zout ω := fun ω hS => by
                  dsimp [Zout, Z]
                  have hcr : ∀ e : E, G.isCrossing S e → ω e = false := fun e hc => by
                    by_contra hne
                    have ht : ω e = true := Bool.eq_true_of_ne_false hne
                    rcases hc with ⟨hs, hd⟩ | ⟨hs, hd⟩
                    · exact hd (hS ▸ (G.mem_cluster_iff _ _ _).mpr (Relation.EqvGen.trans _ _ _
                        ((G.mem_cluster_iff _ _ _).mp (hS ▸ hs))
                        (Relation.EqvGen.rel _ _ (Or.inr ⟨e, ht, Or.inl ⟨rfl, rfl⟩⟩))))
                    · exact hs (hS ▸ (G.mem_cluster_iff _ _ _).mpr (Relation.EqvGen.trans _ _ _
                        ((G.mem_cluster_iff _ _ _).mp (hS ▸ hd))
                        (Relation.EqvGen.rel _ _ (Or.inr ⟨e, ht, Or.inr ⟨rfl, rfl⟩⟩))))
                  have hcr0 : ∀ e : E, G.isCrossing S e → (if G.isIncident S e then false else ω e) = false := fun e hc => by
                    have hi : G.isIncident S e := by unfold isCrossing at hc; unfold isIncident; tauto
                    simp [hi]
                  have hcu_eq : G.clusterUnion ω U = G.clusterUnion (fun e => if G.isIncident S e then false else ω e) U := by
                    ext u; rw [mem_clusterUnion_iff, mem_clusterUnion_iff]
                    constructor
                    · rintro ⟨w', hw', hc⟩; refine ⟨w', hw', ?_⟩
                      have hwS : w' ∉ S := havoid.1 w' hw'
                      suffices hs : ∀ {a c}, G.connRel freePartition ω a c → a ∉ S →
                          G.connRel freePartition (fun e => if G.isIncident S e then false else ω e) a c from hs hc hwS
                      intro a c hab; induction hab with
                      | rel x y hxy =>
                        intro hx; rcases hxy with hbot | ⟨e, he, hend⟩
                        · subst hbot; exact Relation.EqvGen.refl _
                        · have hy : y ∉ S := fun hy => hx ((G.connRel_crossing_false hcr (Relation.EqvGen.rel x y (Or.inr ⟨e, he, hend⟩))).mpr hy)
                          have hni : ¬ G.isIncident S e := by unfold isIncident; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
                          exact Relation.EqvGen.rel x y (Or.inr ⟨e, by simp [hni, he], hend⟩)
                      | refl _ => intro _; exact Relation.EqvGen.refl _
                      | symm x y hxy ih => intro hy; exact Relation.EqvGen.symm _ _ (ih fun hx => hy ((G.connRel_crossing_false hcr hxy).mp hx))
                      | trans x y z hxy _ ih1 ih2 => intro hx; exact Relation.EqvGen.trans _ _ _ (ih1 hx) (ih2 fun hy => hx ((G.connRel_crossing_false hcr hxy).mpr hy))
                    · rintro ⟨w', hw', hc⟩; exact ⟨w', hw', G.connRel_mono_of_le le_rfl (fun e he => by
                        by_cases hi : G.isIncident S e
                        · simp only [hi, ↓reduceIte] at he; cases he
                        · rwa [if_neg hi] at he) hc⟩
                  rw [hcu_eq]
                  have hcb_eq := G.cluster_eq_of_out_agree havoid.2 hcr hcr0 (fun e hni => by simp [hni])
                  rw [hcb_eq]
                have hL_r : G.delExpect p q ∅ (fun ω => if G.cluster ω (v i) = S then if Dev i ω then W (G.cluster ω (v i)) * (-Z ω) else 0 else 0) =
                    W S * G.delExpect p q ∅ (fun ω => if G.clusterUnion ω {v i} = S then Zout ω else 0) := by
                  unfold delExpect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_
                  dsimp only; rw [hcu_s ω]; by_cases hS : G.cluster ω (v i) = S
                  · rw [if_pos hS, if_pos ((hDi_iff ω hS).mpr hDS), if_pos hS, hS, hZ_eq_out ω hS]; ring
                  · simp [hS]
                have hR_r : G.delExpect p q ∅ (fun ω => if G.cluster ω (v i) = S then if Dev i ω then W (G.cluster ω (v i)) * Ψ (G.cluster ω (v i)) else 0 else 0) =
                    W S * Ψ S * G.delExpect p q ∅ (fun ω => if G.clusterUnion ω {v i} = S then 1 else 0) := by
                  unfold delExpect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_
                  dsimp only; rw [hcu_s ω]; by_cases hS : G.cluster ω (v i) = S
                  · rw [if_pos hS, if_pos ((hDi_iff ω hS).mpr hDS), if_pos hS, hS]; ring
                  · simp [hS]
                rw [hL_r, hR_r, G.delExpect_clusterUnion_eq hp0 hp_lt hq0 ∅ {v i} S Zout hZout_dep, Finset.empty_union]
                have hPsi_eq : G.delExpect p q S Zout = Ψ S := by
                  dsimp [Ψ, Zout]; unfold delExpect; rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun ω _ => ?_
                  dsimp only; unfold delProb delWeight; by_cases hd : ∀ e, G.isIncident S e → ω e = false
                  · have heq_ω : (fun e => if G.isIncident S e then false else ω e) = ω := by
                      funext e; by_cases hi : G.isIncident S e
                      · simp [hi, hd e hi]
                      · simp [hi]
                    rw [heq_ω]; ring
                  · simp [hd]
                rw [hPsi_eq]; ring
              · unfold delExpect
                have h0 : ∀ ω, (if G.cluster ω (v i) = S then if Dev i ω then W (G.cluster ω (v i)) * (-Z ω) else 0 else 0) = 0 := fun ω => by
                  by_cases hS : G.cluster ω (v i) = S
                  · simp only [hS, ↓reduceIte]; exact if_neg (fun h => hDS ((hDi_iff ω hS).mp h))
                  · simp [hS]
                have h1' : ∀ ω, (if G.cluster ω (v i) = S then if Dev i ω then W (G.cluster ω (v i)) * Ψ (G.cluster ω (v i)) else 0 else 0) = 0 := fun ω => by
                  by_cases hS : G.cluster ω (v i) = S
                  · simp only [hS, ↓reduceIte]; exact if_neg (fun h => hDS ((hDi_iff ω hS).mp h))
                  · simp [hS]
                refine Finset.sum_congr rfl fun ω _ => by dsimp only; rw [h0 ω, h1' ω]
            · -- If S intersects U ∪ {b}, then Dev i fails on {C_i = S}!
              have hnotD : ∀ ω, G.cluster ω (v i) = S → ¬ Dev i ω := fun ω hS hDi => by
                apply havoid; refine ⟨fun u hu huS => ?_, fun hbS => ?_⟩
                · rcases (Finset.mem_filter.mp hu).2 with ⟨m, hm, rfl⟩
                  exact hDi ⟨v m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, lt_trans hm hij, rfl⟩,
                    (G.mem_cluster_iff _ _ _).mp (hS ▸ huS)⟩
                · exact hDi ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hij, rfl⟩,
                    (G.mem_cluster_iff _ _ _).mp (hS ▸ hbS)⟩
              unfold delExpect
              refine Finset.sum_congr rfl fun ω _ => ?_
              by_cases hS : G.cluster ω (v i) = S
              · simp [hS, hnotD ω hS]
              · simp [hS]
          have hdiff_nn : 0 ≤ G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω b) * Z ω else 0) := by
            have hpart : Finset.univ.filter (fun i : Fin n => j ≤ i) = insert j (Finset.univ.filter (fun i : Fin n => j < i)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
            have hsplit : G.fkExpect freePartition p q (fun ω =>
                  ∑ i ∈ Finset.univ.filter (fun i : Fin n => j ≤ i),
                    (if Dev i ω then W (G.cluster ω (v i)) * Z ω else 0)) =
                G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω b) * Z ω else 0) -
                ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
                  G.fkExpect freePartition p q (fun ω => if Dev i ω then W (G.cluster ω (v i)) * (-Z ω) else 0) := by
              rw [hpart]; unfold fkExpect
              simp_rw [Finset.sum_insert (by simp : j ∉ Finset.univ.filter (fun i : Fin n => j < i)),
                       mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              rw [Finset.sum_comm]; rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
              congr 1; exact Finset.sum_congr rfl fun i _ => by
                rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
            rw [hsplit] at hsum_all
            have hge0 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
                G.fkExpect freePartition p q (fun ω => if Dev i ω then W (G.cluster ω (v i)) * (-Z ω) else 0) :=
              Finset.sum_nonneg fun i hi => by
                have hij : j < i := (Finset.mem_filter.mp hi).2
                rw [hterm_i i hij]
                exact ih (n - 1 - i.val) (by have := i.isLt; have := j.isLt; omega) i rfl Ψ hPsi_nn hPsi_inc
            linarith
          refine ⟨hmop_nn, hmop_inc, ?_⟩
          -- Show E[1_{D_j} W(C_j) (H(C_j) - mop H(C_j))] = E[1_{D_j} W(C_j) Z] ≥ 0!
          have hsub_eq : G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω b) * mop H (G.cluster ω b) else 0) =
              G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω b) * g (G.clusterUnion ω U) else 0) := by
            have hsplit : ∀ (f : Config E → ℝ), G.fkExpect freePartition p q f =
                ∑ S : Finset V, G.delExpect p q ∅ (fun ω => if G.clusterUnion ω {b} = S then f ω else 0) := by
              intro f; rw [← G.delExpect_empty]; unfold delExpect; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun ω _ => by simp
            rw [hsplit, hsplit]; refine Finset.sum_congr rfl fun S _ => ?_
            have hcu_s : ∀ ω, G.clusterUnion ω {b} = G.cluster ω b := fun ω => by
              ext u; simp [mem_clusterUnion_iff, mem_cluster_iff]
            simp_rw [hcu_s]
            by_cases hU_disj : ∀ u ∈ U, u ∉ S
            · let gout : Config E → ℝ := fun ω => g (G.clusterUnion (fun e => if G.isIncident S e then false else ω e) U)
              have hgout_dep : ∀ ω₁ ω₂ : Config E, (∀ e, ¬ G.isIncident S e → ω₁ e = ω₂ e) → gout ω₁ = gout ω₂ := by
                intro ω₁ ω₂ hag; dsimp [gout]; congr 2; funext e; by_cases hi : G.isIncident S e <;> simp [hi, hag]
              have hL_r : G.delExpect p q ∅ (fun ω => if G.cluster ω b = S then if Dev j ω then W (G.cluster ω b) * mop H (G.cluster ω b) else 0 else 0) =
                  W S * mop H S * G.delExpect p q ∅ (fun ω => if G.clusterUnion ω {b} = S then 1 else 0) := by
                unfold delExpect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_
                dsimp only; rw [hcu_s ω]; by_cases hS : G.cluster ω b = S
                · have hD : Dev j ω := fun ⟨u, hu, hc⟩ => hU_disj u hu (hS ▸ (G.mem_cluster_iff _ _ _).mpr hc)
                  rw [if_pos hS, if_pos hD, if_pos hS, hS]; ring
                · simp [hS]
              have hR_r : G.delExpect p q ∅ (fun ω => if G.cluster ω b = S then if Dev j ω then W (G.cluster ω b) * g (G.clusterUnion ω U) else 0 else 0) =
                  W S * G.delExpect p q ∅ (fun ω => if G.clusterUnion ω {b} = S then gout ω else 0) := by
                unfold delExpect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_
                dsimp only; rw [hcu_s ω]; by_cases hS : G.cluster ω b = S
                · have hD : Dev j ω := fun ⟨u, hu, hc⟩ => hU_disj u hu (hS ▸ (G.mem_cluster_iff _ _ _).mpr hc)
                  have hcr : ∀ e : E, G.isCrossing S e → ω e = false := fun e hc => by
                    by_contra hne
                    have ht : ω e = true := Bool.eq_true_of_ne_false hne
                    rcases hc with ⟨hs, hd⟩ | ⟨hs, hd⟩
                    · exact hd (hS ▸ (G.mem_cluster_iff _ _ _).mpr (Relation.EqvGen.trans _ _ _
                        ((G.mem_cluster_iff _ _ _).mp (hS ▸ hs)) (Relation.EqvGen.rel _ _ (Or.inr ⟨e, ht, Or.inl ⟨rfl, rfl⟩⟩))))
                    · exact hs (hS ▸ (G.mem_cluster_iff _ _ _).mpr (Relation.EqvGen.trans _ _ _
                        ((G.mem_cluster_iff _ _ _).mp (hS ▸ hd)) (Relation.EqvGen.rel _ _ (Or.inr ⟨e, ht, Or.inr ⟨rfl, rfl⟩⟩))))
                  have hcu_eq : G.clusterUnion ω U = G.clusterUnion (fun e => if G.isIncident S e then false else ω e) U := by
                    ext u; rw [mem_clusterUnion_iff, mem_clusterUnion_iff]
                    constructor
                    · rintro ⟨w', hw', hc⟩; refine ⟨w', hw', ?_⟩
                      suffices hs : ∀ {a c}, G.connRel freePartition ω a c → a ∉ S →
                          G.connRel freePartition (fun e => if G.isIncident S e then false else ω e) a c from hs hc (hU_disj w' hw')
                      intro a c hab; induction hab with
                      | rel x y hxy =>
                        intro hx; rcases hxy with hbot | ⟨e, he, hend⟩
                        · subst hbot; exact Relation.EqvGen.refl _
                        · have hy : y ∉ S := fun hy => hx ((G.connRel_crossing_false hcr (Relation.EqvGen.rel x y (Or.inr ⟨e, he, hend⟩))).mpr hy)
                          have hni : ¬ G.isIncident S e := by unfold isIncident; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
                          exact Relation.EqvGen.rel x y (Or.inr ⟨e, by simp [hni, he], hend⟩)
                      | refl _ => intro _; exact Relation.EqvGen.refl _
                      | symm x y hxy ih => intro hy; exact Relation.EqvGen.symm _ _ (ih fun hx => hy ((G.connRel_crossing_false hcr hxy).mp hx))
                      | trans x y z hxy _ ih1 ih2 => intro hx; exact Relation.EqvGen.trans _ _ _ (ih1 hx) (ih2 fun hy => hx ((G.connRel_crossing_false hcr hxy).mpr hy))
                    · rintro ⟨w', hw', hc⟩; exact ⟨w', hw', G.connRel_mono_of_le le_rfl (fun e he => by
                        by_cases hi : G.isIncident S e
                        · simp only [hi, ↓reduceIte] at he; cases he
                        · rwa [if_neg hi] at he) hc⟩
                  rw [if_pos hS, if_pos hD, if_pos hS, hS]; dsimp [gout]; rw [hcu_eq]; ring
                · simp [hS]
              rw [hL_r, hR_r, G.delExpect_clusterUnion_eq hp0 hp_lt hq0 ∅ {b} S gout hgout_dep, Finset.empty_union]
              have hmop_eq : G.delExpect p q S gout = mop H S := by
                dsimp [mop, gout, g]; unfold delExpect delProb delWeight; refine Finset.sum_congr rfl fun ω _ => ?_
                dsimp only; by_cases hd : ∀ e, G.isIncident S e → ω e = false
                · have heq_ω : (fun e => if G.isIncident S e then false else ω e) = ω := by
                    funext e; by_cases hi : G.isIncident S e
                    · simp [hi, hd e hi]
                    · simp [hi]
                  rw [heq_ω]
                · simp [hd]
              rw [hmop_eq]; ring
            · push_neg at hU_disj; rcases hU_disj with ⟨u, hu, huS⟩
              have hnotD : ∀ ω, G.cluster ω b = S → ¬ Dev j ω := fun ω hS hD =>
                hD ⟨u, hu, (G.mem_cluster_iff _ _ _).mp (hS ▸ huS)⟩
              unfold delExpect; refine Finset.sum_congr rfl fun ω _ => ?_
              by_cases hS : G.cluster ω b = S
              · simp [hS, hnotD ω hS]
              · simp [hS]
          have hsub_Z : G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω b) * H (G.cluster ω b) else 0) -
              G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω b) * g (G.clusterUnion ω U) else 0) =
              G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω b) * Z ω else 0) := by
            unfold fkExpect; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun ω _ => by
              by_cases hD : Dev j ω
              · have hbU' : b ∉ G.clusterUnion ω U := (hDev_iff ω).mp hD
                dsimp [Z]; rw [if_pos hD, if_pos hD, if_pos hD, if_pos hbU']; ring
              · simp [hD]
          linarith
        -- Contraction of `mop`!
        set α : ℝ := 1 / ((2 * max 1 (p / (1 - p))) ^ Fintype.card E)
        have hα_pos : 0 < α := by dsimp [α]; positivity
        have hα_le1 : α ≤ 1 := by
          dsimp [α]; rw [div_le_one (by positivity)]
          exact one_le_pow₀ (by linarith [le_max_left (1 : ℝ) (p / (1 - p))])
        have hosc_step : ∀ (H : Finset V → ℝ) (m M : ℝ),
            (∀ S, m ≤ H S ∧ H S ≤ M) →
            ∃ m' M' : ℝ, (∀ S, m' ≤ mop H S ∧ mop H S ≤ M') ∧ M' - m' ≤ (1 - α * α) * (M - m) := by
          intro H m M hH
          refine ⟨α * α * H {b} + (1 - α * α) * m, α * α * H {b} + (1 - α * α) * M, ?_, by nlinarith⟩
          intro S
          have hprob_sum := G.sum_delProb_eq_one hp0 hp_lt hq0 S
          have hαS := G.delProb_all_false_ge hp0 hp_lt hq S
          have hg_bd : ∀ T, m ≤ G.delExpect p q T (fun ω => H (G.cluster ω b)) ∧
              G.delExpect p q T (fun ω => H (G.cluster ω b)) ≤ M := fun T => by
            unfold delExpect; constructor
            · calc m = ∑ ω, G.delProb p q T ω * m := by rw [← Finset.sum_mul, G.sum_delProb_eq_one hp0 hp_lt hq0 T, one_mul]
                _ ≤ ∑ ω, G.delProb p q T ω * H (G.cluster ω b) :=
                    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hH _).1 (G.delProb_nonneg hp0 hp_lt hq0 T ω)
            · calc ∑ ω, G.delProb p q T ω * H (G.cluster ω b)
                  ≤ ∑ ω, G.delProb p q T ω * M :=
                    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hH _).2 (G.delProb_nonneg hp0 hp_lt hq0 T ω)
                _ = M := by rw [← Finset.sum_mul, G.sum_delProb_eq_one hp0 hp_lt hq0 T, one_mul]
          have hαU := G.delProb_all_false_ge hp0 hp_lt hq U
          have hgU_lo : α * H {b} + (1 - α) * m ≤ G.delExpect p q U (fun ω => H (G.cluster ω b)) := by
            unfold delExpect
            have hrem : (1 - G.delProb p q U (fun _ => false)) * m ≤
                ∑ ω ∈ Finset.univ.erase (fun _ => false), G.delProb p q U ω * H (G.cluster ω b) := by
              have hs : ∑ ω ∈ Finset.univ.erase (fun _ => false), G.delProb p q U ω = 1 - G.delProb p q U (fun _ => false) := by
                have := Finset.add_sum_erase Finset.univ (G.delProb p q U) (Finset.mem_univ (fun _ => false))
                linarith [G.sum_delProb_eq_one hp0 hp_lt hq0 U]
              rw [← hs, Finset.sum_mul]
              exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hH _).1 (G.delProb_nonneg hp0 hp_lt hq0 U ω)
            have hsp := (Finset.add_sum_erase Finset.univ (fun ω => G.delProb p q U ω * H (G.cluster ω b))
              (Finset.mem_univ (fun _ => false))).symm
            rw [hsp, G.cluster_all_false]
            have := (hH {b}).1; nlinarith
          have hgU_hi : G.delExpect p q U (fun ω => H (G.cluster ω b)) ≤ α * H {b} + (1 - α) * M := by
            unfold delExpect
            have hrem : ∑ ω ∈ Finset.univ.erase (fun _ => false), G.delProb p q U ω * H (G.cluster ω b) ≤
                (1 - G.delProb p q U (fun _ => false)) * M := by
              have hs : ∑ ω ∈ Finset.univ.erase (fun _ => false), G.delProb p q U ω = 1 - G.delProb p q U (fun _ => false) := by
                have := Finset.add_sum_erase Finset.univ (G.delProb p q U) (Finset.mem_univ (fun _ => false))
                linarith [G.sum_delProb_eq_one hp0 hp_lt hq0 U]
              rw [← hs, Finset.sum_mul]
              exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hH _).2 (G.delProb_nonneg hp0 hp_lt hq0 U ω)
            have hsp := (Finset.add_sum_erase Finset.univ (fun ω => G.delProb p q U ω * H (G.cluster ω b))
              (Finset.mem_univ (fun _ => false))).symm
            rw [hsp, G.cluster_all_false]
            have := (hH {b}).2; nlinarith
          dsimp [mop]; unfold delExpect
          have hsS : ∑ ω ∈ Finset.univ.erase (fun _ => false), G.delProb p q S ω = 1 - G.delProb p q S (fun _ => false) := by
            have := Finset.add_sum_erase Finset.univ (G.delProb p q S) (Finset.mem_univ (fun _ => false))
            linarith [hprob_sum]
          have hspS : (∑ ω : Config E, G.delProb p q S ω *
              G.delExpect p q (G.clusterUnion ω U) (fun ω' => H (G.cluster ω' b))) =
              G.delProb p q S (fun _ => false) *
                G.delExpect p q (G.clusterUnion (fun _ => false) U) (fun ω' => H (G.cluster ω' b)) +
              ∑ ω ∈ Finset.univ.erase (fun _ => false), G.delProb p q S ω *
                G.delExpect p q (G.clusterUnion ω U) (fun ω' => H (G.cluster ω' b)) :=
            (Finset.add_sum_erase Finset.univ (fun ω => G.delProb p q S ω *
              G.delExpect p q (G.clusterUnion ω U) (fun ω' => H (G.cluster ω' b)))
              (Finset.mem_univ (fun _ => false))).symm
          change α * α * H {b} + (1 - α * α) * m ≤
            ∑ ω, G.delProb p q S ω * G.delExpect p q (G.clusterUnion ω U) (fun ω' => H (G.cluster ω' b)) ∧
            ∑ ω, G.delProb p q S ω * G.delExpect p q (G.clusterUnion ω U) (fun ω' => H (G.cluster ω' b)) ≤
            α * α * H {b} + (1 - α * α) * M
          rw [hspS, G.clusterUnion_all_false]
          constructor
          · have hrem : (1 - G.delProb p q S (fun _ => false)) * m ≤
                ∑ ω ∈ Finset.univ.erase (fun _ => false), G.delProb p q S ω *
                  G.delExpect p q (G.clusterUnion ω U) (fun ω' => H (G.cluster ω' b)) := by
              rw [← hsS, Finset.sum_mul]
              exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hg_bd _).1 (G.delProb_nonneg hp0 hp_lt hq0 S ω)
            nlinarith [(hg_bd U).1]
          · have hrem : ∑ ω ∈ Finset.univ.erase (fun _ => false), G.delProb p q S ω *
                  G.delExpect p q (G.clusterUnion ω U) (fun ω' => H (G.cluster ω' b)) ≤
                (1 - G.delProb p q S (fun _ => false)) * M := by
              rw [← hsS, Finset.sum_mul]
              exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hg_bd _).2 (G.delProb_nonneg hp0 hp_lt hq0 S ω)
            nlinarith [(hg_bd U).2]
        -- Iterate `mop` `t` times!
        let B : ℝ := ∑ S : Finset V, |F S|
        have hF_bd : ∀ S, 0 ≤ F S ∧ F S ≤ B := fun S => ⟨hF_nn S, by
          calc F S ≤ |F S| := le_abs_self _
            _ ≤ ∑ T : Finset V, |F T| := Finset.single_le_sum (f := fun T : Finset V => |F T|) (fun _ _ => abs_nonneg _) (Finset.mem_univ S)⟩
        have hiter : ∀ t : ℕ, ∃ (m M : ℝ),
            (∀ S, m ≤ mop^[t] F S ∧ mop^[t] F S ≤ M) ∧
            M - m ≤ (1 - α * α) ^ t * B ∧
            G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω b) * (mop^[t] F) (G.cluster ω b) else 0) ≤
            G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω b) * F (G.cluster ω b) else 0) ∧
            (∀ S, 0 ≤ mop^[t] F S) ∧ IsIncSetFn (mop^[t] F) := by
          intro t; induction t with
          | zero => exact ⟨0, B, hF_bd, by simp, le_rfl, hF_nn, hF_inc⟩
          | succ t iht =>
            rcases iht with ⟨m, M, hbd, hosc, hle, hnn, hinc⟩
            rcases hosc_step (mop^[t] F) m M hbd with ⟨m', M', hbd', hosc'⟩
            rcases hmop (mop^[t] F) hnn hinc with ⟨hnn', hinc', hle'⟩
            refine ⟨m', M', ?_, ?_, ?_, ?_, ?_⟩
            · simpa [Function.iterate_succ_apply'] using hbd'
            · calc M' - m' ≤ (1 - α * α) * (M - m) := hosc'
                _ ≤ (1 - α * α) * ((1 - α * α) ^ t * B) :=
                    mul_le_mul_of_nonneg_left hosc (by nlinarith)
                _ = (1 - α * α) ^ (t + 1) * B := by ring
            · rw [Function.iterate_succ_apply']; exact hle'.trans hle
            · simpa [Function.iterate_succ_apply'] using hnn'
            · simpa [Function.iterate_succ_apply'] using hinc'
        -- Send `t → ∞` using `E[1_{D_j} W(C_j)] = 0`!
        let Cw : ℝ := ∑ ω : Config E, G.fkProb freePartition p q ω * |if Dev j ω then W (G.cluster ω b) else 0|
        have hCw_nn : 0 ≤ Cw := Finset.sum_nonneg fun ω _ =>
          mul_nonneg (G.fkProb_nonneg freePartition hp0 hp1 hq0 ω) (abs_nonneg _)
        have hge_neg : ∀ t : ℕ, -Cw * ((1 - α * α) ^ t * B) ≤
            G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω b) * F (G.cluster ω b) else 0) := by
          intro t; rcases hiter t with ⟨m, M, hbd, hosc, hle, _, _⟩
          have hsub : G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω b) * (mop^[t] F) (G.cluster ω b) else 0) =
              G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω b) * ((mop^[t] F) (G.cluster ω b) - m) else 0) := by
            have h0 := hmean_zero j hj_lt; unfold fkExpect at h0 ⊢
            have : ∑ ω, G.fkProb freePartition p q ω * (if Dev j ω then W (G.cluster ω b) * ((mop^[t] F) (G.cluster ω b) - m) else 0) =
                (∑ ω, G.fkProb freePartition p q ω * (if Dev j ω then W (G.cluster ω b) * (mop^[t] F) (G.cluster ω b) else 0)) -
                m * ∑ ω, G.fkProb freePartition p q ω * (if Dev j ω then W (G.cluster ω b) else 0) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun ω _ => by
                by_cases hD : Dev j ω
                · simp only [hD, ↓reduceIte]; ring
                · simp [hD]
            rw [this, h0, mul_zero, sub_zero]
          have habs : -Cw * (M - m) ≤
              G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω b) * ((mop^[t] F) (G.cluster ω b) - m) else 0) := by
            unfold fkExpect; dsimp [Cw]
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun ω _ => ?_
            have hdiff : 0 ≤ (mop^[t] F) (G.cluster ω b) - m ∧ (mop^[t] F) (G.cluster ω b) - m ≤ M - m :=
              ⟨sub_nonneg.mpr (hbd _).1, sub_le_sub_right (hbd _).2 m⟩
            have hprob_nn := G.fkProb_nonneg freePartition hp0 hp1 hq0 ω
            by_cases hD : Dev j ω
            · rw [if_pos hD, if_pos hD]
              have : -(|W (G.cluster ω b)| * (M - m)) ≤ W (G.cluster ω b) * ((mop^[t] F) (G.cluster ω b) - m) := by
                have := abs_mul (W (G.cluster ω b)) ((mop^[t] F) (G.cluster ω b) - m)
                have h1 := neg_abs_le (W (G.cluster ω b) * ((mop^[t] F) (G.cluster ω b) - m))
                rw [this, abs_of_nonneg hdiff.1] at h1
                nlinarith [abs_nonneg (W (G.cluster ω b))]
              nlinarith
            · simp [hD]
          have hle1 : -Cw * ((1 - α * α) ^ t * B) ≤ -Cw * (M - m) := by
            have := mul_le_mul_of_nonneg_left hosc hCw_nn; linarith
          exact hle1.trans (habs.trans (by rw [← hsub]; exact hle))
        have htend : Filter.Tendsto (fun t : ℕ => -Cw * ((1 - α * α) ^ t * B)) Filter.atTop (nhds 0) := by
          have hsq_pos : 0 < α * α := mul_pos hα_pos hα_pos
          have hsq_le1 : α * α ≤ 1 := by nlinarith [hα_pos, hα_le1]
          have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hsq_le1) (by linarith : 1 - α * α < 1)
          have h1 := (hpow.mul_const B).const_mul (-Cw)
          rwa [zero_mul, mul_zero] at h1
        exact le_of_tendsto' htend hge_neg
  -- Final 3 lines of Appendix A!
  have hw_nonpos : ∀ j : Fin n, j.val < n - 1 → w j ≤ 0 := fun j hj => by
    let Fgt1 : Finset V → ℝ := fun S => if 1 < S.card then 1 else 0
    have hFgt1_nn : ∀ S, 0 ≤ Fgt1 S := fun S => by dsimp only [Fgt1]; by_cases h : 1 < S.card <;> simp [h]
    have hFgt1_inc : IsIncSetFn Fgt1 := fun S T hST => by
      dsimp only [Fgt1]
      by_cases ha : 1 < S.card
      · have hb : 1 < T.card := lt_of_lt_of_le ha (Finset.card_le_card hST)
        rw [if_pos ha, if_pos hb]
      · rw [if_neg ha]; by_cases hb : 1 < T.card
        · rw [if_pos hb]; norm_num
        · rw [if_neg hb]
    have h1 := hsigned (n - 1 - j.val) j rfl Fgt1 hFgt1_nn hFgt1_inc
    have h0 := hmean_zero j hj
    have hsub : G.fkExpect freePartition p q (fun ω =>
        if Dev j ω then W (G.cluster ω (v j)) * (if (G.cluster ω (v j)).card = 1 then 1 else 0) else 0) ≤ 0 := by
      have : ∀ ω, (if Dev j ω then W (G.cluster ω (v j)) * (if (G.cluster ω (v j)).card = 1 then 1 else 0) else 0) +
          (if Dev j ω then W (G.cluster ω (v j)) * (if 1 < (G.cluster ω (v j)).card then 1 else 0) else 0) =
          if Dev j ω then W (G.cluster ω (v j)) else 0 := fun ω => by
        have hpos : 1 ≤ (G.cluster ω (v j)).card := Finset.card_pos.mpr ⟨v j, G.mem_cluster_self ω (v j)⟩
        by_cases hD : Dev j ω
        · rw [if_pos hD, if_pos hD, if_pos hD]
          by_cases hc : (G.cluster ω (v j)).card = 1
          · simp [hc]
          · have hgt : 1 < (G.cluster ω (v j)).card := by omega
            simp [hc, hgt]
        · simp [hD]
      have hsum : G.fkExpect freePartition p q (fun ω =>
            if Dev j ω then W (G.cluster ω (v j)) * (if (G.cluster ω (v j)).card = 1 then 1 else 0) else 0) +
          G.fkExpect freePartition p q (fun ω =>
            if Dev j ω then W (G.cluster ω (v j)) * (if 1 < (G.cluster ω (v j)).card then 1 else 0) else 0) =
          G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω (v j)) else 0) := by
        unfold fkExpect; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ => by
          dsimp only; rw [← mul_add, this ω]
      linarith [h0]
    have heval : G.fkExpect freePartition p q (fun ω =>
        if Dev j ω then W (G.cluster ω (v j)) * (if (G.cluster ω (v j)).card = 1 then 1 else 0) else 0) =
        w j * G.fkEventProb freePartition p q (fun ω => Dev j ω ∧ (G.cluster ω (v j)).card = 1) := by
      unfold fkExpect fkEventProb; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hD : Dev j ω
      · by_cases hc : (G.cluster ω (v j)).card = 1
        · have hsing : G.cluster ω (v j) = {v j} := by
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
            have hself := G.mem_cluster_self ω (v j); rw [hu, Finset.mem_singleton] at hself
            rw [hu, hself]
          simp [hD, hc, hsing, W, hwv_v j]; ring
        · simp [hD, hc]
      · simp [hD]
    have hpos_ev : 0 < G.fkEventProb freePartition p q (fun ω => Dev j ω ∧ (G.cluster ω (v j)).card = 1) := by
      have h0_in : Dev j (fun _ => false) ∧ (G.cluster (fun _ => false) (v j)).card = 1 := by
        refine ⟨?_, by rw [G.cluster_all_false]; simp⟩
        rintro ⟨u, hu, hc⟩; have heq := (G.connRel_all_false_iff _ _).mp hc
        have ⟨i, hij, hvi⟩ := (Finset.mem_filter.mp hu).2
        exact lt_irrefl j ((hv_inj (hvi.trans heq.symm)) ▸ hij)
      have hle : G.fkProb freePartition p q (fun _ => false) ≤
          G.fkEventProb freePartition p q (fun ω => Dev j ω ∧ (G.cluster ω (v j)).card = 1) := by
        unfold fkEventProb
        have hs := Finset.single_le_sum
          (f := fun ω : Config E => if Dev j ω ∧ (G.cluster ω (v j)).card = 1 then G.fkProb freePartition p q ω else 0)
          (fun ω _ => by by_cases h : Dev j ω ∧ (G.cluster ω (v j)).card = 1 <;> simp [h, G.fkProb_nonneg freePartition hp0 hp1 hq0 ω])
          (Finset.mem_univ (fun _ => false))
        rw [if_pos h0_in] at hs
        refine hs.trans (le_of_eq (Finset.sum_congr rfl fun ω _ => by
          by_cases h : Dev j ω ∧ (G.cluster ω (v j)).card = 1 <;> simp [h]))
      exact lt_of_lt_of_le (G.fkProb_pos freePartition hp_pos hp_lt hq0 (fun _ => false)) hle
    rw [heval] at hsub; exact nonpos_of_mul_nonpos_left hsub hpos_ev
  have hsum_w : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n - 1), (-w j) =
      G.fkEventProb freePartition p q (fun ω => G.connToSet ω x A) := by
    have hU0 : Uset ⟨0, hn_pos⟩ = ∅ := by
      ext u; simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨i, hi, _⟩; exact Nat.not_lt_zero i.val hi
    have hpart_n : (Finset.univ : Finset (Fin n)) = insert last (Finset.univ.filter (fun j : Fin n => j.val < n - 1)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      have hj := j.isLt
      by_cases h : j.val < n - 1
      · exact Or.inr h
      · exact Or.inl (Fin.ext (show j.val = n - 1 by omega))
    have htot_eq : ∀ ω, ∑ i : Fin n, (if Dev i ω then W (G.cluster ω (v i)) else 0) =
        1 + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n - 1), w j := fun ω => by
      have hd := hfirst_decomp ⟨0, hn_pos⟩ ω (fun _ => 1)
      have hcu0 : G.clusterUnion ω ∅ = ∅ := by ext u; simp [mem_clusterUnion_iff]
      simp only [mul_one, hU0, hcu0, Finset.sdiff_empty] at hd
      rw [show Finset.univ.filter (fun i : Fin n => ⟨0, hn_pos⟩ ≤ i) = Finset.univ from
        Finset.filter_true_of_mem (fun i _ => Fin.mk_le_mk.mpr (Nat.zero_le i.val))] at hd
      rw [hd]
      have h1' : ∑ u : V, wv u = ∑ i : Fin n, w i := by
        symm; have := Finset.sum_image (s := Finset.univ) (f := wv) (g := v) (fun a _ b _ h => hv_inj h)
        simp_rw [hwv_v] at this; rw [← this]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro u _ hnu; dsimp [wv]; rw [dif_neg]
        rintro ⟨i, rfl⟩; exact hnu (Finset.mem_image_of_mem v (Finset.mem_univ i))
      rw [h1']; nth_rw 1 [hpart_n]; rw [Finset.sum_insert (by simp [last]), hw_last]
    have hE_tot : G.fkExpect freePartition p q (fun ω => ∑ i : Fin n, (if Dev i ω then W (G.cluster ω (v i)) else 0)) =
        G.fkEventProb freePartition p q (Dev last) := by
      have hswap : G.fkExpect freePartition p q (fun ω => ∑ i : Fin n, (if Dev i ω then W (G.cluster ω (v i)) else 0)) =
          ∑ i : Fin n, G.fkExpect freePartition p q (fun ω => if Dev i ω then W (G.cluster ω (v i)) else 0) := by
        unfold fkExpect; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
      rw [hswap, hpart_n, Finset.sum_insert (by simp [last])]
      have hrest : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n - 1),
          G.fkExpect freePartition p q (fun ω => if Dev j ω then W (G.cluster ω (v j)) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => hmean_zero j (Finset.mem_filter.mp hj).2
      rw [hrest, add_zero]; unfold fkExpect fkEventProb
      exact Finset.sum_congr rfl fun ω _ => by
        dsimp only; by_cases hD : Dev last ω
        · rw [if_pos hD, if_pos hD, hW_last ω hD, mul_one]
        · rw [if_neg hD, if_neg hD, mul_zero]
    have hconst : G.fkExpect freePartition p q (fun ω => ∑ i : Fin n, (if Dev i ω then W (G.cluster ω (v i)) else 0)) =
        1 + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n - 1), w j := by
      simp_rw [htot_eq]; unfold fkExpect; rw [← Finset.sum_mul, G.sum_fkProb_eq_one freePartition hp0 hp1 hq0, one_mul]
    have hDlast_compl : G.fkEventProb freePartition p q (Dev last) =
        1 - G.fkEventProb freePartition p q (fun ω => G.connToSet ω x A) := by
      have hiff : ∀ ω, Dev last ω ↔ ¬ G.connToSet ω x A := fun ω => by
        dsimp [Dev]; rw [hv_last]
        have hUlast : Uset last = A := by
          ext u; simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
          · rintro ⟨i, hi, rfl⟩; exact (hv_lt_mem i).mp hi
          · intro hu; obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_append_left [x] (Finset.mem_toList.mpr hu))
            refine ⟨i, (hv_lt_mem i).mpr ?_, hi⟩
            change vs.get i ∈ A; rw [show vs.get i = u from hi]; exact hu
        rw [hUlast]
      rw [← G.fkEventProb_compl freePartition hp0 hp1 hq0]
      unfold fkEventProb; exact Finset.sum_congr rfl fun ω _ => by
        by_cases hc : G.connToSet ω x A <;> simp [hiff ω, hc]
    rw [hconst, hDlast_compl] at hE_tot; rw [Finset.sum_neg_distrib]; linarith
  let FY : Finset V → ℝ := fun S => if (S ∩ Y).Nonempty then 1 else 0
  have hsum_pos : 0 ≤ ∑ j : Fin n, G.fkExpect freePartition p q (fun ω =>
      if Dev j ω then W (G.cluster ω (v j)) * FY (G.cluster ω (v j)) else 0) :=
    Finset.sum_nonneg fun j _ => hsigned (n - 1 - j.val) j rfl FY (fun _ => by dsimp [FY]; split_ifs <;> norm_num)
      (fun S T hST => by
        dsimp [FY]; split_ifs with ha hb
        · exact le_rfl
        · exact (hb (ha.mono (Finset.inter_subset_inter_right hST))).elim
        · norm_num
        · exact le_rfl)
  have hsum_eval : (∑ j : Fin n, G.fkExpect freePartition p q (fun ω =>
        if Dev j ω then W (G.cluster ω (v j)) * FY (G.cluster ω (v j)) else 0)) =
      G.fkEventProb freePartition p q (fun ω => G.connToSet ω x Y) -
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n - 1),
        (-w j) * G.fkEventProb freePartition p q (fun ω => G.connToSet ω (v j) Y) := by
    have hswap : (∑ j : Fin n, G.fkExpect freePartition p q (fun ω =>
          if Dev j ω then W (G.cluster ω (v j)) * FY (G.cluster ω (v j)) else 0)) =
        G.fkExpect freePartition p q (fun ω =>
          ∑ j : Fin n, if Dev j ω then W (G.cluster ω (v j)) * FY (G.cluster ω (v j)) else 0) := by
      unfold fkExpect; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
    rw [hswap]
    have hpt : ∀ ω, (∑ j : Fin n, if Dev j ω then W (G.cluster ω (v j)) * FY (G.cluster ω (v j)) else 0) =
        (if G.connToSet ω x Y then 1 else 0) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n - 1),
          (-w j) * (if G.connToSet ω (v j) Y then 1 else 0) := fun ω => by
      have hU0 : Uset ⟨0, hn_pos⟩ = ∅ := by
        ext u; simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨i, hi, _⟩; exact Nat.not_lt_zero i.val hi
      have hd := hfirst_decomp ⟨0, hn_pos⟩ ω FY
      have hcu0 : G.clusterUnion ω ∅ = ∅ := by ext u; simp [mem_clusterUnion_iff]
      simp only [hU0, hcu0, Finset.sdiff_empty] at hd
      rw [show Finset.univ.filter (fun i : Fin n => ⟨0, hn_pos⟩ ≤ i) = Finset.univ from
        Finset.filter_true_of_mem (fun i _ => Fin.mk_le_mk.mpr (Nat.zero_le i.val))] at hd
      rw [hd]
      have h1' : ∑ u : V, wv u * FY (G.cluster ω u) = ∑ j : Fin n, w j * FY (G.cluster ω (v j)) := by
        symm; have := Finset.sum_image (s := Finset.univ) (f := fun u => wv u * FY (G.cluster ω u)) (g := v) (fun a _ b _ h => hv_inj h)
        simp_rw [hwv_v] at this; rw [← this]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro u _ hnu; have h0 : wv u = 0 := by
          dsimp [wv]; rw [dif_neg]; rintro ⟨i, rfl⟩; exact hnu (Finset.mem_image_of_mem v (Finset.mem_univ i))
        simp [h0]
      have hFY_iff : ∀ u, FY (G.cluster ω u) = if G.connToSet ω u Y then 1 else 0 := fun u => by
        dsimp [FY]
        by_cases hconn : G.connToSet ω u Y
        · have hne : (G.cluster ω u ∩ Y).Nonempty := by
            rcases hconn with ⟨y, hy, hcy⟩; exact ⟨y, Finset.mem_inter.mpr ⟨(G.mem_cluster_iff _ _ _).mpr hcy, hy⟩⟩
          simp [hne, hconn]
        · have hne : ¬ (G.cluster ω u ∩ Y).Nonempty := by
            rintro ⟨y, hy⟩; rcases Finset.mem_inter.mp hy with ⟨hc, hyY⟩
            exact hconn ⟨y, hyY, (G.mem_cluster_iff _ _ _).mp hc⟩
          simp [hne, hconn]
      rw [h1']; simp_rw [hFY_iff]
      have hpart_n : (Finset.univ : Finset (Fin n)) = insert last (Finset.univ.filter (fun j : Fin n => j.val < n - 1)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        have hj := j.isLt
        by_cases h : j.val < n - 1
        · exact Or.inr h
        · exact Or.inl (Fin.ext (show j.val = n - 1 by omega))
      nth_rw 1 [hpart_n]
      rw [Finset.sum_insert (by simp [last]), hw_last, hv_last, one_mul,
          sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hpt]; unfold fkExpect fkEventProb
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]; congr 1
    · exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    · exact Finset.sum_congr rfl fun j _ => by
        exact Finset.sum_congr rfl fun ω _ => by
          by_cases h : G.connToSet ω (v j) Y
          · simp only [h, ↓reduceIte]; ring
          · simp [h]
  rw [hsum_eval] at hsum_pos
  have hbound : G.fkEventProb freePartition p q (fun ω => G.connToSet ω x A) *
        A.inf' hA (fun a => G.fkEventProb freePartition p q (fun ω => G.connToSet ω a Y)) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n - 1),
        (-w j) * G.fkEventProb freePartition p q (fun ω => G.connToSet ω (v j) Y) := by
    rw [← hsum_w, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (Finset.inf'_le _ ((hv_lt_mem j).mp (Finset.mem_filter.mp hj).2))
        (neg_nonneg.mpr (hw_nonpos j (Finset.mem_filter.mp hj).2))
  linarith

end FkSlab.FinGraph
