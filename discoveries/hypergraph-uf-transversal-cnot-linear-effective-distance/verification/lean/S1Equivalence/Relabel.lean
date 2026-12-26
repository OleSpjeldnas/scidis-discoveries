import HUFTransversalCNOT

/-!
# HUF does not depend on the labels or on the halting round

`Relabel H K ψ φ` says that `ψ` is a bijection between the vertices of two hypergraphs, with inverse `φ`, under which
both have the same sets of hyperedges up to repetition. Then growth counters, clusters and validity correspond at
every round. Once all clusters are valid the clusters no longer change.
-/

namespace PaperS1

open HUFTransversalCNOT Classical

variable {n n' E E' : Nat}

theorem xorFin_push {f : Fin E → Fin E'} (M : Fin E → Bool) (g : Fin E' → Bool) :
    xorFin (fun e' => xorFin (fun e => if f e == e' then M e else false) && g e') = xorFin fun e => M e && g (f e) := by
  rw [xorFin_group f (fun e => M e && g (f e))]
  congr 1; funext e'
  rw [Bool.and_comm, ← xorFin_and_const]
  congr 1; funext e
  by_cases h : f e = e'
  · subst h; simp [Bool.and_comm]
  · simp [h]

/-- The image of an edge set under an edge map, with repeated edges cancelling. -/
def push (f : Fin E → Fin E') (M : Fin E → Bool) (e' : Fin E') : Bool := xorFin fun e => if f e == e' then M e else false

theorem push_true {f : Fin E → Fin E'} {M : Fin E → Bool} {e' : Fin E'} (h : push f M e' = true) :
    ∃ e, f e = e' ∧ M e = true := by
  obtain ⟨e, he⟩ := xorFin_eq_true_exists _ h
  by_cases hf : f e = e'
  · exact ⟨e, hf, by simpa [hf] using he⟩
  · simp [hf] at he

/-- `ψ` identifies the vertices of `e` with those of `e'`. -/
def Same (H : FinHypergraph n E) (K : FinHypergraph n' E') (ψ : Fin n → Fin n') (e : Fin E) (e' : Fin E') : Prop :=
  ∀ v, v ∈ H.verts e ↔ ψ v ∈ K.verts e'

structure Relabel (H : FinHypergraph n E) (K : FinHypergraph n' E') (ψ : Fin n → Fin n') (φ : Fin n' → Fin n) : Prop where
  left : ∀ v, φ (ψ v) = v
  right : ∀ w, ψ (φ w) = w
  h12 : ∀ e, ∃ e', Same H K ψ e e'
  h21 : ∀ e', ∃ e, Same H K ψ e e'

variable {H : FinHypergraph n E} {K : FinHypergraph n' E'} {ψ : Fin n → Fin n'} {φ : Fin n' → Fin n}

theorem Relabel.same_symm (R : Relabel H K ψ φ) {e : Fin E} {e' : Fin E'} (h : Same H K ψ e e') : Same K H φ e' e :=
  fun w => by rw [h (φ w), R.right]

theorem Relabel.symm (R : Relabel H K ψ φ) : Relabel K H φ ψ :=
  ⟨R.right, R.left, fun e' => (R.h21 e').imp fun _ h => R.same_symm h, fun e => (R.h12 e).imp fun _ h => R.same_symm h⟩

theorem containedIn_same {e : Fin E} {e' : Fin E'} (R : Relabel H K ψ φ) (h : Same H K ψ e e') (C : Fin n → Bool)
    (C' : Fin n' → Bool) (hC : ∀ v, C v = C' (ψ v)) : H.containedIn C e = K.containedIn C' e' := by
  apply Bool.eq_iff_iff.mpr
  rw [H.containedIn_iff, K.containedIn_iff]
  constructor
  · intro h1 w hw
    rw [← R.right w, ← hC]; exact h1 _ ((h _).mpr (by rw [R.right]; exact hw))
  · intro h1 v hv; rw [hC]; exact h1 _ ((h v).mp hv)

theorem crosses_same {e : Fin E} {e' : Fin E'} (R : Relabel H K ψ φ) (h : Same H K ψ e e') (C : Fin n → Bool)
    (C' : Fin n' → Bool) (hC : ∀ v, C v = C' (ψ v)) : H.crosses C e = K.crosses C' e' := by
  unfold FinHypergraph.crosses
  rw [containedIn_same R h C C' hC]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [H.touches_iff, K.touches_iff]
  constructor
  · rintro ⟨v, hv, h1⟩; exact ⟨ψ v, (h v).mp hv, by rw [← hC]; exact h1⟩
  · rintro ⟨w, hw, h1⟩; exact ⟨φ w, (h _).mpr (by rw [R.right]; exact hw), by rw [hC, R.right]; exact h1⟩

theorem syndrome_push {f : Fin E → Fin E'} (hf : ∀ e, Same H K ψ e (f e)) {B : Fin n → Bool} {B' : Fin n' → Bool}
    (hB : ∀ v, B v = B' (ψ v)) (M : Fin E → Bool) (v : Fin n) :
    syndrome K B' (push f M) (ψ v) = syndrome H B M v := by
  unfold syndrome
  rw [hB]
  split
  · rfl
  · have := xorFin_push (f := f) M (fun e' => K.memE (ψ v) e')
    refine this.trans ?_
    show xorFin _ = xorFin _
    congr 1; funext e; congr 1
    apply Bool.eq_iff_iff.mpr
    rw [K.memE_iff, H.memE_iff]; exact (hf e v).symm

theorem valid_of_same (R : Relabel H K ψ φ) {B σ : Fin n → Bool} {B' σ' : Fin n' → Bool} (hB : ∀ v, B v = B' (ψ v))
    (hσ : ∀ v, σ v = σ' (ψ v)) {C : Fin n → Bool} {C' : Fin n' → Bool} (hC : ∀ v, C v = C' (ψ v))
    (h : IsValidCluster H B σ C) : IsValidCluster K B' σ' C' := by
  obtain ⟨M, h1, h2⟩ := h
  let f : Fin E → Fin E' := fun e => choose (R.h12 e)
  have hf : ∀ e, Same H K ψ e (f e) := fun e => choose_spec (R.h12 e)
  refine ⟨push f M, fun e' he' => ?_, fun w hw hbw => ?_⟩
  · obtain ⟨e, rfl, he⟩ := push_true he'
    rw [← containedIn_same R (hf e) C C' hC]; exact h1 e he
  · rw [← R.right w] at hw hbw ⊢
    rw [syndrome_push hf hB, ← hσ]
    exact h2 _ (by rw [hC]; exact hw) (by rw [hB]; exact hbw)

theorem valid_iff_same (R : Relabel H K ψ φ) {B σ : Fin n → Bool} {B' σ' : Fin n' → Bool} (hB : ∀ v, B v = B' (ψ v))
    (hσ : ∀ v, σ v = σ' (ψ v)) {C : Fin n → Bool} {C' : Fin n' → Bool} (hC : ∀ v, C v = C' (ψ v)) :
    IsValidCluster H B σ C ↔ IsValidCluster K B' σ' C' :=
  ⟨valid_of_same R hB hσ hC, valid_of_same R.symm (fun w => by rw [hB, R.right]) (fun w => by rw [hσ, R.right])
    (fun w => by rw [hC, R.right])⟩

theorem reach_same (R : Relabel H K ψ φ) {F : Fin E → Bool} {F' : Fin E' → Bool}
    (hF : ∀ e e', Same H K ψ e e' → F e = F' e') {v u : Fin n} (h : HReach H F v u) : HReach K F' (ψ v) (ψ u) := by
  induction h with
  | refl => exact .refl _
  | @step a b e _ he ha hb ih =>
    obtain ⟨e', h'⟩ := R.h12 e
    exact .step ih (by rw [← hF e e' h']; exact he) ((h' a).mp ha) ((h' b).mp hb)

theorem clusterOf_same (R : Relabel H K ψ φ) {F : Fin E → Bool} {F' : Fin E' → Bool}
    (hF : ∀ e e', Same H K ψ e e' → F e = F' e') (v u : Fin n) : clusterOf H F v u = clusterOf K F' (ψ v) (ψ u) := by
  apply Bool.eq_iff_iff.mpr
  rw [clusterOf_iff, clusterOf_iff]
  refine ⟨reach_same R hF, fun h => ?_⟩
  have hF' : ∀ e' e, Same K H φ e' e → F' e' = F e := fun e' e h1 =>
    (hF e e' (fun v => by rw [h1 (ψ v), R.left])).symm
  have := reach_same R.symm hF' h
  rwa [R.left, R.left] at this

theorem activeCrossCount_le (R : Relabel H K ψ φ) {B σ : Fin n → Bool} {B' σ' : Fin n' → Bool}
    (hB : ∀ v, B v = B' (ψ v)) (hσ : ∀ v, σ v = σ' (ψ v)) {F : Fin E → Bool} {F' : Fin E' → Bool}
    (hF : ∀ e e', Same H K ψ e e' → F e = F' e') {e : Fin E} {e' : Fin E'} (h : Same H K ψ e e') :
    activeCrossCount H B σ F e ≤ activeCrossCount K B' σ' F' e' := by
  unfold activeCrossCount
  let rep : Fin n → Fin n' := fun v => choose (exists_unique_clusterRep K F' (ψ v))
  have hrep : ∀ v, isClusterRep K F' (rep v) = true ∧ clusterOf K F' (rep v) = clusterOf K F' (ψ v) := fun v =>
    choose_spec (exists_unique_clusterRep K F' (ψ v))
  have hC : ∀ v u, clusterOf H F v u = clusterOf K F' (rep v) (ψ u) := fun v u => by
    rw [(hrep v).2]; exact clusterOf_same R hF v u
  apply length_filter_le_of_inj _ _ _ rep (List.nodup_finRange n)
  · intro v _ hv
    simp only [Bool.and_eq_true] at hv
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true]
    refine ⟨⟨(hrep v).1, ?_⟩, ?_⟩
    · have := hv.1.2
      simp only [isActiveVert, decide_eq_true_eq] at this ⊢
      rwa [← valid_iff_same R hB hσ (hC v)]
    · rw [← crosses_same R h _ _ (hC v)]; exact hv.2
  · intro v _ u _ hv hu huv
    simp only [Bool.and_eq_true] at hv hu
    refine clusterRep_unique H F hv.1.1 hu.1.1 (funext fun w => ?_)
    rw [hC v, hC u, huv]

theorem activeCrossCount_same (R : Relabel H K ψ φ) {B σ : Fin n → Bool} {B' σ' : Fin n' → Bool}
    (hB : ∀ v, B v = B' (ψ v)) (hσ : ∀ v, σ v = σ' (ψ v)) {F : Fin E → Bool} {F' : Fin E' → Bool}
    (hF : ∀ e e', Same H K ψ e e' → F e = F' e') {e : Fin E} {e' : Fin E'} (h : Same H K ψ e e') :
    activeCrossCount H B σ F e = activeCrossCount K B' σ' F' e' :=
  Nat.le_antisymm (activeCrossCount_le R hB hσ hF h)
    (activeCrossCount_le R.symm (fun w => by rw [hB, R.right]) (fun w => by rw [hσ, R.right])
      (fun e' e h1 => (hF e e' (fun v => by rw [h1 (ψ v), R.left])).symm) (R.same_symm h))

/-- Counters correspond at every round. -/
theorem hufG_same (R : Relabel H K ψ φ) {B σ : Fin n → Bool} {B' σ' : Fin n' → Bool} (hB : ∀ v, B v = B' (ψ v))
    (hσ : ∀ v, σ v = σ' (ψ v)) : ∀ t e e', Same H K ψ e e' → hufG H B σ t e = hufG K B' σ' t e'
  | 0, _, _, _ => rfl
  | t + 1, e, e', h => by
    have ih := hufG_same R hB hσ t
    simp only [hufG, hufStep]
    rw [ih e e' h, activeCrossCount_same R hB hσ (F' := grownOf (hufG K B' σ' t)) (fun a a' h' => by simp only [grownOf, ih a a' h']) h]

/-- Clusters correspond at every round. -/
theorem hufC_same (R : Relabel H K ψ φ) {B σ : Fin n → Bool} {B' σ' : Fin n' → Bool} (hB : ∀ v, B v = B' (ψ v))
    (hσ : ∀ v, σ v = σ' (ψ v)) (t : Nat) (v u : Fin n) : hufC H B σ t v u = hufC K B' σ' t (ψ v) (ψ u) :=
  clusterOf_same R (fun a a' h' => by simp only [hufF, grownOf, hufG_same R hB hσ t a a' h']) v u

/-- If all clusters are valid after round `T`, no counter changes afterwards. -/
theorem hufG_const {B σ : Fin n → Bool} {T : Nat} (hT : ∀ v, IsValidCluster H B σ (hufC H B σ T v)) :
    ∀ t, T ≤ t → hufG H B σ t = hufG H B σ T := by
  intro t ht
  induction ht with
  | refl => rfl
  | @step t _ ih =>
    funext e
    have h0 : activeCrossCount H B σ (grownOf (hufG H B σ T)) e = 0 := by
      unfold activeCrossCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro v _ hv
      simp only [Bool.and_eq_true, isActiveVert, decide_eq_true_eq] at hv
      exact hv.1.2 (hT v)
    have h2 := hufG_le_two H B σ T e
    rw [← ih]
    simp only [hufG, hufStep]
    rw [ih, h0]; omega

/-- All halting rounds give the same clusters. -/
theorem hufC_halted {B σ : Fin n → Bool} {T T' : Nat} (hT : ∀ v, IsValidCluster H B σ (hufC H B σ T v))
    (hT' : ∀ v, IsValidCluster H B σ (hufC H B σ T' v)) : hufC H B σ T = hufC H B σ T' := by
  have h : hufG H B σ T = hufG H B σ T' := by
    rcases Nat.le_total T T' with h | h
    · exact (hufG_const hT _ h).symm
    · exact hufG_const hT' _ h
  unfold hufC hufF; rw [h]

end PaperS1
