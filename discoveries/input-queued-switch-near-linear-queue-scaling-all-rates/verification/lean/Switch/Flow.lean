import Switch.Statements
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # Exact-degree subgraphs under the cut condition, by a gadget reduction to Hall's theorem -/

open scoped BigOperators

namespace Switch

/-- Packets of an integer matrix. -/
abbrev FlowE {n : ℕ} (G : QMat n) := Σ p : Fin n × Fin n, Fin (G p.1 p.2)
/-- Left vertices of the gadget: input tokens and packets. -/
abbrev FlowL {n : ℕ} (G : QMat n) (f : Port n → ℕ) := (Σ i : Fin n, Fin (f (.inl i))) ⊕ FlowE G
/-- Right vertices of the gadget: packets and output tokens. -/
abbrev FlowR {n : ℕ} (G : QMat n) (f : Port n → ℕ) := FlowE G ⊕ (Σ j : Fin n, Fin (f (.inr j)))

/-- Adjacency of the gadget. -/
def flowAdj {n : ℕ} (G : QMat n) (f : Port n → ℕ) : FlowL G f → FlowR G f → Prop
  | .inl t, .inl e => e.1.1 = t.1
  | .inl _, .inr _ => False
  | .inr e, .inl e' => e' = e
  | .inr e, .inr u => u.1 = e.1.2

/-- Number of elements of a sigma type of `Fin`s over a set of indices. -/
lemma flow_card_sigma {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → ℕ) (p : ι → Prop)
    [DecidablePred p] :
    (Finset.univ.filter (fun e : Σ i, Fin (g i) => p e.1)).card = ∑ i, if p i then g i else 0 := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i <;> simp [h]

/-- The cut condition summed over the cells. -/
lemma flow_global {n : ℕ} (part : Port n → ℕ) (G : QMat n) (f : Port n → ℕ)
    (hcut : ∀ c, ∀ S ⊆ cell part c,
      (∑ i, if Sum.inl i ∈ S then f (.inl i) else 0) ≤
        (∑ j, if Sum.inr j ∈ S then f (.inr j) else 0) +
        ∑ i, ∑ j, if Sum.inl i ∈ S ∧ Sum.inr j ∈ cell part c \ S then G i j else 0)
    (X W : Finset (Fin n)) :
    (∑ i, if i ∈ X then f (.inl i) else 0) ≤
      (∑ j, if j ∈ W then f (.inr j) else 0) + ∑ i, ∑ j, if i ∈ X ∧ j ∉ W then G i j else 0 := by
  classical
  set K : Finset ℕ := Finset.univ.image part with hK
  have hmem : ∀ v, part v ∈ K := fun v => Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have split : ∀ (v : Port n) (a : ℕ), ∑ c ∈ K, (if part v = c then a else 0) = a := by
    intro v a
    rw [Finset.sum_ite_eq]; simp [hmem]
  have h := Finset.sum_le_sum (s := K) fun c _ =>
    hcut c ((cell part c).filter (fun v => Sum.elim (· ∈ X) (· ∈ W) v)) (Finset.filter_subset _ _)
  rw [Finset.sum_add_distrib] at h
  have e1 : ∑ c ∈ K, (∑ i, if Sum.inl i ∈ (cell part c).filter
      (fun v => Sum.elim (· ∈ X) (· ∈ W) v) then f (.inl i) else 0) =
      ∑ i, if i ∈ X then f (.inl i) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← split (.inl i) (if i ∈ X then f (.inl i) else 0)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl, ite_and]
  have e2 : ∑ c ∈ K, (∑ j, if Sum.inr j ∈ (cell part c).filter
      (fun v => Sum.elim (· ∈ X) (· ∈ W) v) then f (.inr j) else 0) =
      ∑ j, if j ∈ W then f (.inr j) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← split (.inr j) (if j ∈ W then f (.inr j) else 0)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inr, ite_and]
  rw [e1, e2] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← split (.inl i) (if i ∈ X ∧ j ∉ W then G i j else 0)]
  refine Finset.sum_le_sum fun c _ => ?_
  simp only [cell, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Sum.elim_inl,
    Sum.elim_inr]
  split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | (exfalso; tauto)

/-- Hall's condition for the gadget gives an injective choice of neighbours. -/
lemma flow_hall {n : ℕ} (G : QMat n) (f : Port n → ℕ)
    (hg : ∀ X W : Finset (Fin n), (∑ i, if i ∈ X then f (.inl i) else 0) ≤
      (∑ j, if j ∈ W then f (.inr j) else 0) + ∑ i, ∑ j, if i ∈ X ∧ j ∉ W then G i j else 0) :
    ∃ φ : FlowL G f → FlowR G f, Function.Injective φ ∧ ∀ a, flowAdj G f a (φ a) := by
  classical
  refine (Fintype.all_card_le_filter_rel_iff_exists_injective (flowAdj G f)).1 fun A => ?_
  set X : Finset (Fin n) := A.toLeft.image (fun t => t.1) with hX
  set F : Finset (FlowE G) := A.toRight with hF
  set W : Finset (Fin n) := F.image (fun e => e.1.2) with hW
  set E1 : Finset (FlowE G) := Finset.univ.filter (fun e => e.1.1 ∈ X ∧ e.1.2 ∉ W) with hE1
  have c1 : A.toLeft.card ≤ ∑ i, if i ∈ X then f (.inl i) else 0 := by
    rw [← flow_card_sigma (fun i => f (.inl i)) (· ∈ X)]
    refine Finset.card_le_card fun t ht => ?_
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem (fun t => t.1) ht⟩
  have c2 : E1.card = ∑ i, ∑ j, if i ∈ X ∧ j ∉ W then G i j else 0 := by
    rw [hE1, flow_card_sigma (fun p : Fin n × Fin n => G p.1 p.2) (fun p => p.1 ∈ X ∧ p.2 ∉ W),
      Fintype.sum_prod_type]
  have c3 := flow_card_sigma (fun j => f (.inr j)) (· ∈ W)
  have hdis : Disjoint F E1 := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact (Finset.mem_filter.1 he').2.2 (Finset.mem_image_of_mem (fun e : FlowE G => e.1.2) he)
  refine le_trans (b := ((F ∪ E1).disjSum (Finset.univ.filter
      (fun u : Σ j : Fin n, Fin (f (.inr j)) => u.1 ∈ W))).card) ?_ (Finset.card_le_card ?_)
  · rw [Finset.card_disjSum, Finset.card_union_of_disjoint hdis, c2, c3]
    have hA := Finset.card_toLeft_add_card_toRight (u := A)
    rw [← hF] at hA
    have := hg X W
    omega
  · intro b hb
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases b with e | u
    · rw [Finset.inl_mem_disjSum, Finset.mem_union] at hb
      rcases hb with he | he
      · exact ⟨.inr e, Finset.mem_toRight.1 he, rfl⟩
      · obtain ⟨t, ht, hte⟩ := Finset.mem_image.1 (Finset.mem_filter.1 he).2.1
        exact ⟨.inl t, Finset.mem_toLeft.1 ht, hte.symm⟩
    · rw [Finset.inr_mem_disjSum, Finset.mem_filter] at hb
      obtain ⟨e, he, heu⟩ := Finset.mem_image.1 hb.2
      exact ⟨.inr e, Finset.mem_toRight.1 he, heu.symm⟩

/-- Number of packets of the pair `(i, j)` matched to an output token. -/
def flowX {n : ℕ} {G : QMat n} {f : Port n → ℕ} (φ : FlowL G f → FlowR G f) : QMat n :=
  fun i j => ∑ b : Fin (G i j), if (φ (.inr ⟨(i, j), b⟩)).isRight then 1 else 0

lemma flowX_le {n : ℕ} {G : QMat n} {f : Port n → ℕ} (φ : FlowL G f → FlowR G f) (i j : Fin n) :
    flowX φ i j ≤ G i j := by
  unfold flowX
  refine (Finset.sum_le_card_nsmul _ _ 1 fun b _ => ?_).trans (by simp)
  split_ifs <;> simp

lemma flowX_card {n : ℕ} {G : QMat n} {f : Port n → ℕ} (φ : FlowL G f → FlowR G f)
    (p : Fin n × Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun e : FlowE G => p e.1 ∧ (φ (.inr e)).isRight)).card =
      ∑ i, ∑ j, if p (i, j) then flowX φ i j else 0 := by
  rw [Finset.card_filter, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : p (i, j) <;> simp [h, flowX]

lemma flowX_row {n : ℕ} {G : QMat n} {f : Port n → ℕ} (φ : FlowL G f → FlowR G f)
    (hφ : Function.Injective φ) (hadj : ∀ a, flowAdj G f a (φ a)) (i : Fin n) :
    f (.inl i) ≤ ∑ j, flowX φ i j := by
  classical
  have hrow : ∑ j, flowX φ i j =
      (Finset.univ.filter (fun e : FlowE G => e.1.1 = i ∧ (φ (.inr e)).isRight)).card := by
    rw [flowX_card φ (fun p => p.1 = i)]
    symm
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  -- packets of row `i` that are matched to an input token or to themselves
  have key : f (.inl i) + (Finset.univ.filter
      (fun e : FlowE G => e.1.1 = i ∧ ¬ (φ (.inr e)).isRight)).card ≤
      (Finset.univ.filter (fun e : FlowE G => e.1.1 = i)).card := by
    have hcard : f (.inl i) = (Finset.univ : Finset (Fin (f (.inl i)))).card := by simp
    rw [hcard, ← Finset.card_disjSum]
    refine (Finset.card_le_card_of_injOn (t := (Finset.univ.filter
      (fun e : FlowE G => e.1.1 = i)).map ⟨Sum.inl, Sum.inl_injective⟩)
      (fun a => φ (Sum.elim (fun t => .inl ⟨i, t⟩) .inr a)) ?_ ?_).trans (by simp)
    · intro a ha
      rw [Finset.mem_coe] at ha
      rcases a with t | e
      · have := hadj (.inl ⟨i, t⟩)
        rcases hv : φ (.inl ⟨i, t⟩) with e | u
        · rw [hv] at this
          have h' : e.1.1 = i := this
          simpa [hv] using h'
        · rw [hv] at this
          exact this.elim
      · rw [Finset.inr_mem_disjSum, Finset.mem_filter] at ha
        have := hadj (.inr e)
        rcases hv : φ (.inr e) with e' | u
        · rw [hv] at this
          have h' : e' = e := this
          subst h'
          simpa [hv] using ha.2.1
        · exact absurd (by simp [hv]) ha.2.2
    · intro a _ b _ hab
      have := hφ hab
      rcases a with a | a <;> rcases b with b | b <;> simp_all
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun e : FlowE G => e.1.1 = i)) (fun e => (φ (.inr e)).isRight)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  rw [hrow]
  omega

lemma flowX_col {n : ℕ} {G : QMat n} {f : Port n → ℕ} (φ : FlowL G f → FlowR G f)
    (hφ : Function.Injective φ) (hadj : ∀ a, flowAdj G f a (φ a)) (j : Fin n) :
    ∑ i, flowX φ i j ≤ f (.inr j) := by
  classical
  have hcol : ∑ i, flowX φ i j =
      (Finset.univ.filter (fun e : FlowE G => e.1.2 = j ∧ (φ (.inr e)).isRight)).card := by
    rw [flowX_card φ (fun p => p.2 = j)]
    simp
  have hc := flow_card_sigma (fun j => f (.inr j)) (· = j)
  rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ _)] at hc
  rw [hcol, ← hc]
  refine (Finset.card_le_card_of_injOn (t := (Finset.univ.filter
    (fun u : Σ j : Fin n, Fin (f (.inr j)) => u.1 = j)).map ⟨Sum.inr, Sum.inr_injective⟩)
    (fun e => φ (.inr e)) ?_ ?_).trans (by simp)
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter] at he
    have := hadj (.inr e)
    rcases hv : φ (.inr e) with e' | u
    · simp [hv] at he
    · rw [hv] at this
      have h' : u.1 = e.1.2 := this
      simpa [hv] using h'.trans he.2.1
  · intro a _ b _ hab
    exact Sum.inr_injective (hφ hab)

theorem flow : FlowStatement := by
  classical
  intro n part G f _ hbal hcut
  obtain ⟨φ, hφ, hadj⟩ := flow_hall G f (flow_global part G f hcut)
  have hr := flowX_row φ hφ hadj
  have hc := flowX_col φ hφ hadj
  have htot : ∑ i, f (.inl i) = ∑ j, f (.inr j) := by
    have h := Finset.sum_congr (rfl : Finset.univ.image part = Finset.univ.image part)
      fun c _ => hbal c
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ.image part)] at h
    simpa using h
  have hsw : ∑ i, ∑ j, flowX φ i j = ∑ j, ∑ i, flowX φ i j := Finset.sum_comm
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hr i
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hc j
  refine ⟨flowX φ, flowX_le φ, fun v => ?_⟩
  rcases v with i | j
  · exact ((Finset.sum_eq_sum_iff_of_le fun i _ => hr i).1 (by omega) i (Finset.mem_univ _)).symm
  · exact (Finset.sum_eq_sum_iff_of_le fun j _ => hc j).1 (by omega) j (Finset.mem_univ _)

end Switch
