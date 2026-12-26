import HUFTransversalCNOT.Hypergraph

namespace HUFTransversalCNOT

open Classical

/-! ### Reachability and Connected Components in a Hypergraph -/

inductive HReach {n E : Nat} (H : FinHypergraph n E) (F : Fin E → Bool) : Fin n → Fin n → Prop where
  | refl (v : Fin n) : HReach H F v v
  | step {u v w : Fin n} {e : Fin E} :
      HReach H F u v → F e = true → v ∈ H.verts e → w ∈ H.verts e → HReach H F u w

theorem HReach.trans {n E : Nat} {H : FinHypergraph n E} {F : Fin E → Bool}
    {u v w : Fin n} (h1 : HReach H F u v) (h2 : HReach H F v w) : HReach H F u w := by
  induction h2 with
  | refl => exact h1
  | step _ hFe hv hw ih => exact HReach.step ih hFe hv hw

theorem HReach.symm {n E : Nat} {H : FinHypergraph n E} {F : Fin E → Bool}
    {u v : Fin n} (h : HReach H F u v) : HReach H F v u := by
  induction h with
  | refl => exact HReach.refl _
  | step _ hFe hv hw ih => exact HReach.trans (HReach.step (HReach.refl _) hFe hw hv) ih

theorem HReach.mono {n E : Nat} {H : FinHypergraph n E} {F₁ F₂ : Fin E → Bool}
    (hsub : ∀ e, F₁ e = true → F₂ e = true) {u v : Fin n} (h : HReach H F₁ u v) :
    HReach H F₂ u v := by
  induction h with
  | refl => exact HReach.refl _
  | step _ hFe hv hw ih => exact HReach.step ih (hsub _ hFe) hv hw

/-- Cluster indicator of `v` under grown hyperedges `F`. -/
noncomputable def clusterOf {n E : Nat} (H : FinHypergraph n E) (F : Fin E → Bool) (v : Fin n) : Fin n → Bool :=
  fun u => decide (HReach H F v u)

theorem clusterOf_iff {n E : Nat} (H : FinHypergraph n E) (F : Fin E → Bool) (v u : Fin n) :
    clusterOf H F v u = true ↔ HReach H F v u := by
  simp [clusterOf]

theorem clusterOf_self {n E : Nat} (H : FinHypergraph n E) (F : Fin E → Bool) (v : Fin n) :
    clusterOf H F v v = true :=
  (clusterOf_iff H F v v).mpr (HReach.refl v)

theorem clusterOf_eq_of_mem {n E : Nat} (H : FinHypergraph n E) (F : Fin E → Bool) {v u : Fin n}
    (h : clusterOf H F v u = true) : clusterOf H F v = clusterOf H F u := by
  funext w
  have hr : HReach H F v u := (clusterOf_iff H F v u).mp h
  apply Bool.eq_iff_iff.mpr
  rw [clusterOf_iff, clusterOf_iff]
  exact ⟨fun hvw => HReach.trans (HReach.symm hr) hvw, fun huw => HReach.trans hr huw⟩

theorem clusterOf_disjoint_or_eq {n E : Nat} (H : FinHypergraph n E) (F : Fin E → Bool) (u v : Fin n) :
    clusterOf H F u = clusterOf H F v ∨ ∀ w, ¬ (clusterOf H F u w = true ∧ clusterOf H F v w = true) := by
  by_cases h : HReach H F u v
  · left; exact clusterOf_eq_of_mem H F ((clusterOf_iff H F u v).mpr h)
  · right
    intro w ⟨huw, hvw⟩
    exact h (HReach.trans ((clusterOf_iff H F u w).mp huw) (HReach.symm ((clusterOf_iff H F v w).mp hvw)))

/-- Canonical representative (minimum vertex) of a cluster. -/
noncomputable def isClusterRep {n E : Nat} (H : FinHypergraph n E) (F : Fin E → Bool) (r : Fin n) : Bool :=
  decide (∀ u : Fin n, clusterOf H F r u = true → r.val ≤ u.val)

theorem exists_unique_clusterRep {n E : Nat} (H : FinHypergraph n E) (F : Fin E → Bool) (v : Fin n) :
    ∃ r : Fin n, isClusterRep H F r = true ∧ clusterOf H F r = clusterOf H F v := by
  let S := (List.finRange n).filter (fun u => clusterOf H F v u)
  have hvS : v ∈ S := by simp [S, List.mem_finRange, clusterOf_self]
  have hmin : ∀ (xs : List (Fin n)), xs ≠ [] → ∃ r ∈ xs, ∀ u ∈ xs, r.val ≤ u.val := by
    intro xs hne
    induction xs with
    | nil => exact False.elim (hne rfl)
    | cons a t ih =>
      cases t with
      | nil => exact ⟨a, by simp, fun u hu => by simp at hu; subst hu; exact Nat.le_refl _⟩
      | cons b t' =>
        obtain ⟨r, hr_mem, hr_min⟩ := ih (by simp)
        by_cases hle : a.val ≤ r.val
        · refine ⟨a, by simp, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | ht
          · exact Nat.le_refl _
          · exact Nat.le_trans hle (hr_min u ht)
        · refine ⟨r, List.mem_cons_of_mem a hr_mem, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | ht
          · omega
          · exact hr_min u ht
  have hSne : S ≠ [] := by intro h; rw [h] at hvS; cases hvS
  obtain ⟨r, hrS, hr_min⟩ := hmin S hSne
  have hrv : clusterOf H F v r = true := (List.mem_filter.mp hrS).2
  have heq : clusterOf H F r = clusterOf H F v := (clusterOf_eq_of_mem H F hrv).symm
  refine ⟨r, ?_, heq⟩
  simp only [isClusterRep, decide_eq_true_eq]
  intro u hu
  rw [heq] at hu
  exact hr_min u (by simp [S, List.mem_finRange, hu])

theorem clusterRep_unique {n E : Nat} (H : FinHypergraph n E) (F : Fin E → Bool) {r₁ r₂ : Fin n}
    (h1 : isClusterRep H F r₁ = true) (h2 : isClusterRep H F r₂ = true)
    (heq : clusterOf H F r₁ = clusterOf H F r₂) : r₁ = r₂ := by
  simp only [isClusterRep, decide_eq_true_eq] at h1 h2
  have hr2 : clusterOf H F r₁ r₂ = true := by rw [heq]; exact clusterOf_self H F r₂
  have hr1 : clusterOf H F r₂ r₁ = true := by rw [← heq]; exact clusterOf_self H F r₁
  exact Fin.ext (Nat.le_antisymm (h1 r₂ hr2) (h2 r₁ hr1))

/-! ### Exact-Validity Hypergraph Union-Find (HUF) Dynamics -/

/-- Grown hyperedge set from counter `g : Fin E → Nat`: `e ∈ F` iff `g(e) ≥ 2`. -/
def grownOf {E : Nat} (g : Fin E → Nat) (e : Fin E) : Bool :=
  decide (2 ≤ g e)

/-- Whether vertex `v`'s cluster is invalid (active) under grown hyperedges `F`. -/
noncomputable def isActiveVert {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (F : Fin E → Bool) (v : Fin n) : Bool :=
  decide (¬ IsValidCluster H B σ (clusterOf H F v))

/-- Number of distinct active clusters crossed by hyperedge `e`. -/
noncomputable def activeCrossCount {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (F : Fin E → Bool) (e : Fin E) : Nat :=
  ((List.finRange n).filter (fun r =>
    isClusterRep H F r && isActiveVert H B σ F r && H.crosses (clusterOf H F r) e)).length

/-- One synchronous exact-validity HUF growth round (counter capped at 2). -/
noncomputable def hufStep {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (g : Fin E → Nat) (e : Fin E) : Nat :=
  min 2 (g e + activeCrossCount H B σ (grownOf g) e)

/-- Exact-validity HUF counter after `t` synchronous rounds. -/
noncomputable def hufG {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool) : Nat → Fin E → Nat
  | 0, _ => 0
  | t + 1, e => hufStep H B σ (hufG H B σ t) e

/-- Grown hyperedges `F_t` after `t` synchronous rounds. -/
noncomputable def hufF {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool) (t : Nat) : Fin E → Bool :=
  grownOf (hufG H B σ t)

/-- Cluster of `v` at round `t`. -/
noncomputable def hufC {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool) (t : Nat) (v : Fin n) : Fin n → Bool :=
  clusterOf H (hufF H B σ t) v

theorem hufG_le_two {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool) (t : Nat) (e : Fin E) :
    hufG H B σ t e ≤ 2 := by
  cases t with
  | zero => simp [hufG]
  | succ t' => simp only [hufG, hufStep]; exact Nat.min_le_left _ _

theorem hufG_mono_step {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool) (t : Nat) (e : Fin E) :
    hufG H B σ t e ≤ hufG H B σ (t + 1) e := by
  have h2 := hufG_le_two H B σ t e
  simp only [hufG, hufStep]
  omega

theorem hufG_mono {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool) {t₁ t₂ : Nat}
    (h : t₁ ≤ t₂) (e : Fin E) : hufG H B σ t₁ e ≤ hufG H B σ t₂ e := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (hufG_mono_step H B σ _ e)

theorem hufF_mono {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool) {t₁ t₂ : Nat}
    (h : t₁ ≤ t₂) (e : Fin E) (he : hufF H B σ t₁ e = true) : hufF H B σ t₂ e = true := by
  simp only [hufF, grownOf, decide_eq_true_eq] at he ⊢
  exact Nat.le_trans he (hufG_mono H B σ h e)

theorem hufC_mono {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool) {t₁ t₂ : Nat}
    (h : t₁ ≤ t₂) (v u : Fin n) (hu : hufC H B σ t₁ v u = true) : hufC H B σ t₂ v u = true := by
  rw [hufC, clusterOf_iff] at hu ⊢
  exact HReach.mono (hufF_mono H B σ h) hu

/-- If `e ∈ F_t`, then `e` does not cross any cluster of `F_t`. -/
theorem not_crosses_of_grown {n E : Nat} (H : FinHypergraph n E) (F : Fin E → Bool)
    (v : Fin n) (e : Fin E) (hFe : F e = true) :
    H.crosses (clusterOf H F v) e = false := by
  cases hc : H.crosses (clusterOf H F v) e
  · rfl
  · exfalso
    obtain ⟨⟨u, hu, hCu⟩, ⟨w, hw, hCw⟩⟩ := (H.crosses_iff _ e).mp hc
    have hr1 : HReach H F v u := (clusterOf_iff H F v u).mp hCu
    have hr2 : HReach H F v w := HReach.step hr1 hFe hu hw
    have hCw' : clusterOf H F v w = true := (clusterOf_iff H F v w).mpr hr2
    rw [hCw'] at hCw; cases hCw

/-- Every invalid cluster under `σ = syndrome H B N` is crossed by at least one error hyperedge `e ∈ N`. -/
theorem exists_error_crossing_invalid {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool)
    (N : Fin E → Bool) (C : Fin n → Bool) (hinv : ¬ IsValidCluster H B (syndrome H B N) C) :
    ∃ e : Fin E, N e = true ∧ H.crosses C e = true := by
  obtain ⟨Z, hZ_sub, hZ_orth, hZ_odd⟩ := exists_dual_witness_of_not_valid H B (syndrome H B N) C hinv
  apply Classical.byContradiction
  intro hno
  have hclosed : ∀ e, N e = true → H.crosses C e = false := by
    intro e hNe
    cases hc : H.crosses C e
    · rfl
    · exact False.elim (hno ⟨e, hNe, hc⟩)
  have hzero := dual_parity_zero_on_error_closed H B N C C Z (fun _ h => h) hZ_sub hZ_orth hclosed
  have hcongr : (List.finRange n).map (fun v => (Z v && C v) && syndrome H B N v) =
      (List.finRange n).map (fun v => Z v && syndrome H B N v) := by
    apply List.map_congr_left
    intro v _
    cases hZv : Z v
    · rfl
    · simp [(hZ_sub v hZv).1]
  rw [hcongr] at hzero
  rw [hzero] at hZ_odd
  cases hZ_odd

/-- Sum of `f` over `List.finRange k`. -/
def finSum {k : Nat} (f : Fin k → Nat) : Nat :=
  (List.finRange k).foldl (fun acc x => acc + f x) 0

theorem finSum_foldl_shift {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl, Nat.zero_add]
    rw [ih (init + f a), ih (f a), Nat.add_assoc]

theorem listSum_cons {α : Type} (a : α) (t : List α) (f : α → Nat) :
    (a :: t).foldl (fun acc x => acc + f x) 0 = f a + t.foldl (fun acc x => acc + f x) 0 := by
  simp only [List.foldl, Nat.zero_add]
  exact finSum_foldl_shift t f (f a)

theorem listSum_le {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    xs.foldl (fun acc x => acc + f x) 0 ≤ xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    rw [listSum_cons, listSum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem listSum_lt_of_exists_lt {α : Type} (xs : List α) (f g : α → Nat)
    (hle : ∀ x ∈ xs, f x ≤ g x) (x₀ : α) (hx₀ : x₀ ∈ xs) (hlt : f x₀ < g x₀) :
    xs.foldl (fun acc x => acc + f x) 0 < xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs with
  | nil => cases hx₀
  | cons a t ih =>
    rw [listSum_cons, listSum_cons]
    rcases List.mem_cons.mp hx₀ with rfl | ht
    · have hrest := listSum_le t f g (fun x hx => hle x (by simp [hx]))
      omega
    · have ha := hle a (by simp)
      have hrest := ih (fun x hx => hle x (by simp [hx])) ht
      omega

theorem listSum_add {α : Type} (xs : List α) (f g : α → Nat) :
    xs.foldl (fun acc x => acc + (f x + g x)) 0 =
      xs.foldl (fun acc x => acc + f x) 0 + xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    rw [listSum_cons, listSum_cons, listSum_cons, ih]
    omega

theorem listSum_const {α : Type} (xs : List α) (c : Nat) :
    xs.foldl (fun acc _ => acc + c) 0 = xs.length * c := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [listSum_cons, ih, List.length_cons, Nat.succ_mul]
    omega

theorem listSum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    xs.foldl (fun acc a => acc + ys.foldl (fun acc' b => acc' + f a b) 0) 0 =
      ys.foldl (fun acc b => acc + xs.foldl (fun acc' a => acc' + f a b) 0) 0 := by
  induction xs with
  | nil =>
    simp only [List.foldl]
    symm
    have : ys.foldl (fun acc _ => acc + 0) 0 = 0 := by rw [listSum_const]; simp
    exact this
  | cons a t ih =>
    rw [listSum_cons, ih]
    have hstep : ys.foldl (fun acc b => acc + (a :: t).foldl (fun acc' x => acc' + f x b) 0) 0 =
        ys.foldl (fun acc b => acc + (f a b + t.foldl (fun acc' x => acc' + f x b) 0)) 0 := by
      congr 1; funext acc b; rw [listSum_cons]
    rw [hstep, listSum_add]

theorem listSum_filter_one {α : Type} (xs : List α) (p : α → Bool) :
    xs.foldl (fun acc x => acc + if p x then 1 else 0) 0 = (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [listSum_cons, ih]
    cases hpa : p a <;> simp [hpa] <;> omega

theorem finSum_le {k : Nat} (f g : Fin k → Nat) (h : ∀ x, f x ≤ g x) :
    finSum f ≤ finSum g :=
  listSum_le (List.finRange k) f g (fun x _ => h x)

theorem finSum_add {k : Nat} (f g : Fin k → Nat) :
    finSum (fun x => f x + g x) = finSum f + finSum g :=
  listSum_add (List.finRange k) f g

theorem finSum_filter_eq {k : Nat} (p : Fin k → Bool) :
    finSum (fun x => if p x then 1 else 0) = ((List.finRange k).filter p).length :=
  listSum_filter_one (List.finRange k) p

theorem finSum_le_of_mem {k : Nat} (f : Fin k → Nat) (x₀ : Fin k) :
    f x₀ ≤ finSum f := by
  have hgen : ∀ (xs : List (Fin k)), x₀ ∈ xs → f x₀ ≤ xs.foldl (fun acc x => acc + f x) 0 := by
    intro xs hx
    induction xs with
    | nil => cases hx
    | cons a t ih =>
      rw [listSum_cons]
      rcases List.mem_cons.mp hx with rfl | ht
      · omega
      · have := ih ht; omega
  exact hgen (List.finRange k) (List.mem_finRange x₀)

/-- Exact-validity HUF halts in at most `2 * E` rounds whenever `σ = syndrome H B N`. -/
theorem huf_halts {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool) :
    ∀ v : Fin n, IsValidCluster H B (syndrome H B N) (hufC H B (syndrome H B N) (2 * E) v) := by
  let σ := syndrome H B N
  have hprog : ∀ t : Nat,
      (∀ v : Fin n, IsValidCluster H B σ (hufC H B σ t v)) ∨
      finSum (hufG H B σ t) < finSum (hufG H B σ (t + 1)) := by
    intro t
    by_cases hall : ∀ v : Fin n, IsValidCluster H B σ (hufC H B σ t v)
    · exact Or.inl hall
    · right
      have hex : ∃ v : Fin n, ¬ IsValidCluster H B σ (hufC H B σ t v) := by
        apply Classical.byContradiction
        intro h
        exact hall (fun v => Classical.byContradiction (fun hv => h ⟨v, hv⟩))
      obtain ⟨v, hinv⟩ := hex
      obtain ⟨r, hr_rep, hr_eq⟩ := exists_unique_clusterRep H (hufF H B σ t) v
      have hr_inv : ¬ IsValidCluster H B σ (clusterOf H (hufF H B σ t) r) := by
        rwa [hr_eq]
      obtain ⟨e, _, hcross⟩ := exists_error_crossing_invalid H B N _ hr_inv
      have hlt2 : hufG H B σ t e < 2 := by
        apply Classical.byContradiction
        intro hge
        have hFe : hufF H B σ t e = true := by
          simp only [hufF, grownOf, decide_eq_true_eq]; omega
        have hnc := not_crosses_of_grown H (hufF H B σ t) r e hFe
        rw [hnc] at hcross; cases hcross
      have hcnt_pos : 0 < activeCrossCount H B σ (hufF H B σ t) e := by
        unfold activeCrossCount
        apply List.length_pos_of_mem (a := r)
        simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true]
        refine ⟨⟨hr_rep, ?_⟩, hcross⟩
        simp [isActiveVert, hr_inv]
      have hstep_lt : hufG H B σ t e < hufG H B σ (t + 1) e := by
        simp only [hufG, hufStep]
        change hufG H B σ t e < min 2 (hufG H B σ t e + activeCrossCount H B σ (hufF H B σ t) e)
        omega
      exact listSum_lt_of_exists_lt (List.finRange E) (hufG H B σ t) (hufG H B σ (t + 1))
        (fun e' _ => hufG_mono_step H B σ t e') e (List.mem_finRange e) hstep_lt
  -- If all valid at some t ≤ 2*E, then g stops changing, so still all valid at 2*E
  have hstay : ∀ t : Nat, (∀ v : Fin n, IsValidCluster H B σ (hufC H B σ t v)) →
      ∀ e : Fin E, hufG H B σ (t + 1) e = hufG H B σ t e := by
    intro t hall e
    have h0 : activeCrossCount H B σ (hufF H B σ t) e = 0 := by
      unfold activeCrossCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro r _
      simp only [Bool.and_eq_true, not_and]
      intro hact
      exfalso
      have hinv : ¬ IsValidCluster H B σ (hufC H B σ t r) := by
        have := hact.2
        simp [isActiveVert] at this
        exact this
      exact hinv (hall r)
    have h2 := hufG_le_two H B σ t e
    simp only [hufG, hufStep]
    change min 2 (hufG H B σ t e + activeCrossCount H B σ (hufF H B σ t) e) = hufG H B σ t e
    rw [h0]
    omega
  have hstay_all : ∀ t k : Nat, (∀ v : Fin n, IsValidCluster H B σ (hufC H B σ t v)) →
      ∀ v : Fin n, IsValidCluster H B σ (hufC H B σ (t + k) v) := by
    intro t k hall
    induction k with
    | zero => exact hall
    | succ k' ih =>
      have heq : hufG H B σ (t + k' + 1) = hufG H B σ (t + k') := funext (hstay (t + k') ih)
      intro v
      have hc : hufC H B σ (t + k' + 1) v = hufC H B σ (t + k') v := by
        simp only [hufC, hufF, heq]
      rw [← Nat.add_assoc, hc]
      exact ih v
  -- By induction on t, either all valid at t or finSum (hufG t) ≥ t
  have hlb : ∀ t : Nat, (∀ v : Fin n, IsValidCluster H B σ (hufC H B σ t v)) ∨ t ≤ finSum (hufG H B σ t) := by
    intro t
    induction t with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ t' ih =>
      rcases ih with hvalid | hge
      · left; exact hstay_all t' 1 hvalid
      · rcases hprog t' with hvalid' | hlt
        · left; exact hstay_all t' 1 hvalid'
        · right; omega
  have hub : finSum (hufG H B σ (2 * E)) ≤ 2 * E := by
    have h1 := finSum_le (hufG H B σ (2 * E)) (fun _ => 2) (fun e => hufG_le_two H B σ (2 * E) e)
    have h2 : finSum (fun _ : Fin E => 2) = E * 2 := by
      unfold finSum; rw [listSum_const, List.length_finRange]
    omega
  rcases hlb (2 * E) with hvalid | hge
  · exact hvalid
  · rcases hprog (2 * E) with hvalid | hlt
    · exact hvalid
    · exfalso
      have hub2 : finSum (hufG H B σ (2 * E + 1)) ≤ 2 * E := by
        have h1 := finSum_le (hufG H B σ (2 * E + 1)) (fun _ => 2) (fun e => hufG_le_two H B σ (2 * E + 1) e)
        have h2 : finSum (fun _ : Fin E => 2) = E * 2 := by
          unfold finSum; rw [listSum_const, List.length_finRange]
        omega
      omega

/-! ### Lemma 2: Vertex-Incident Half-Edge Credit `hCredit` and `HCredit` -/

/-- Credit absorbed at vertex `v` from error hyperedge `e ∈ N` at round `t'` (0-indexed: transition `t' → t'+1`). -/
noncomputable def hCreditStep {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (t' : Nat) (v : Fin n) (e : Fin E) : Nat :=
  if N e && H.memE v e && isActiveVert H B (syndrome H B N) (hufF H B (syndrome H B N) t') v &&
     H.crosses (hufC H B (syndrome H B N) t' v) e then 1 else 0

/-- Total credit at vertex `v` through round `t` (sum over `t' ∈ {0, ..., t-1}` and `e ∈ E`). -/
noncomputable def hCredit {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (t : Nat) (v : Fin n) : Nat :=
  (List.range t).foldl (fun acc t' => acc + finSum (fun e => hCreditStep H B N t' v e)) 0

/-- Total credit on vertex subset `U : Fin n → Bool` through round `t`. -/
noncomputable def HCredit {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (t : Nat) (U : Fin n → Bool) : Nat :=
  finSum (fun v => if U v then hCredit H B N t v else 0)

theorem HCredit_add_disjoint {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (t : Nat) (U₁ U₂ : Fin n → Bool) (hdisj : ∀ v, ¬ (U₁ v = true ∧ U₂ v = true)) :
    HCredit H B N t (fun v => U₁ v || U₂ v) = HCredit H B N t U₁ + HCredit H B N t U₂ := by
  unfold HCredit
  rw [← finSum_add]
  congr 1; funext v
  cases h1 : U₁ v <;> cases h2 : U₂ v
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · exact False.elim (hdisj v ⟨h1, h2⟩)

theorem HCredit_mono_set {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (t : Nat) (U₁ U₂ : Fin n → Bool) (hsub : ∀ v, U₁ v = true → U₂ v = true) :
    HCredit H B N t U₁ ≤ HCredit H B N t U₂ := by
  apply finSum_le
  intro v
  cases h1 : U₁ v
  · simp
  · simp [hsub v h1]

theorem hCredit_succ {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (t : Nat) (v : Fin n) :
    hCredit H B N (t + 1) v = hCredit H B N t v + finSum (fun e => hCreditStep H B N t v e) := by
  unfold hCredit
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem HCredit_mono_time {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    {t₁ t₂ : Nat} (h : t₁ ≤ t₂) (U : Fin n → Bool) :
    HCredit H B N t₁ U ≤ HCredit H B N t₂ U := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    refine Nat.le_trans ih ?_
    apply finSum_le
    intro v
    cases U v
    · simp
    · simp [hCredit_succ]

/-- Lemma 2(4): Coverage increment. -/
theorem HCredit_coverage_inc {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (t' : Nat) (U : Fin n → Bool) (v : Fin n) (e : Fin E)
    (hUv : U v = true) (hNe : N e = true) (hve : v ∈ H.verts e)
    (hact : isActiveVert H B (syndrome H B N) (hufF H B (syndrome H B N) t') v = true)
    (hcross : H.crosses (hufC H B (syndrome H B N) t' v) e = true) :
    HCredit H B N t' U + 1 ≤ HCredit H B N (t' + 1) U := by
  have hstep1 : 1 ≤ finSum (fun e' => hCreditStep H B N t' v e') := by
    have hmem := finSum_le_of_mem (fun e' => hCreditStep H B N t' v e') e
    have hval : hCreditStep H B N t' v e = 1 := by
      simp [hCreditStep, hNe, (H.memE_iff v e).mpr hve, hact, hcross]
    omega
  have hsplit : HCredit H B N (t' + 1) U =
      HCredit H B N t' U + finSum (fun u => if U u then finSum (fun e' => hCreditStep H B N t' u e') else 0) := by
    unfold HCredit
    rw [← finSum_add]
    congr 1; funext u
    cases U u <;> simp [hCredit_succ]
  rw [hsplit]
  have h2 := finSum_le_of_mem (fun u => if U u then finSum (fun e' => hCreditStep H B N t' u e') else 0) v
  simp only [hUv, ite_true] at h2
  omega

/-- Each `(v, e)` pair contributes at most 2 to `hCredit` over all time `t`,
    because each contribution increments `g(e)` by at least 1, and once `g(e) = 2`,
    `e` is permanently merged and never crosses any cluster again. -/
theorem hCreditStep_time_sum_le_two {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (t : Nat) (v : Fin n) (e : Fin E) :
    (List.range t).foldl (fun acc t' => acc + hCreditStep H B N t' v e) 0 ≤ hufG H B (syndrome H B N) t e := by
  let σ := syndrome H B N
  induction t with
  | zero => simp [hufG]
  | succ t' ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases h1 : hCreditStep H B N t' v e = 1
    · have hcond : N e = true ∧ H.memE v e = true ∧
          isActiveVert H B σ (hufF H B σ t') v = true ∧ H.crosses (hufC H B σ t' v) e = true := by
        unfold hCreditStep at h1
        split at h1
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
        · cases h1
      have hlt2 : hufG H B σ t' e < 2 := by
        apply Classical.byContradiction
        intro hge
        have hFe : hufF H B σ t' e = true := by simp [hufF, grownOf]; omega
        have hnc := not_crosses_of_grown H (hufF H B σ t') v e hFe
        change H.crosses (hufC H B σ t' v) e = false at hnc
        rw [hnc] at hcond
        cases hcond.2.2.2
      obtain ⟨r, hr_rep, hr_eq⟩ := exists_unique_clusterRep H (hufF H B σ t') v
      have hcnt : 1 ≤ activeCrossCount H B σ (hufF H B σ t') e := by
        unfold activeCrossCount
        apply List.length_pos_of_mem (a := r)
        simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true]
        refine ⟨⟨hr_rep, ?_⟩, ?_⟩
        · have hact_v := hcond.2.2.1
          simp only [isActiveVert] at hact_v ⊢
          rwa [hr_eq]
        · rw [hr_eq]; exact hcond.2.2.2
      have hstep : hufG H B σ t' e + 1 ≤ hufG H B σ (t' + 1) e := by
        simp only [hufG, hufStep]
        change hufG H B σ t' e + 1 ≤ min 2 (hufG H B σ t' e + activeCrossCount H B σ (hufF H B σ t') e)
        omega
      rw [h1]
      exact Nat.le_trans (Nat.add_le_add_right ih 1) hstep
    · have h0 : hCreditStep H B N t' v e = 0 := by
        unfold hCreditStep at h1 ⊢; split at h1 <;> simp_all
      rw [h0, Nat.add_zero]
      exact Nat.le_trans ih (hufG_mono_step H B σ t' e)

/-- Lemma 2(3): Error-hyperedge upper bound `H_t(U) ≤ 2 w |N(U)|`. -/
theorem HCredit_le_two_w_N {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (t : Nat) (U : Fin n → Bool) :
    HCredit H B N t U ≤ (2 * H.w) * ((List.finRange E).filter (fun e => N e && H.touches U e)).length := by
  -- Swap sums: ∑_v U(v) ∑_{t'} ∑_e step(t', v, e) = ∑_e ∑_v U(v) ∑_{t'} step(t', v, e)
  have h1 : HCredit H B N t U =
      finSum (fun e => finSum (fun v => if U v then (List.range t).foldl (fun acc t' => acc + hCreditStep H B N t' v e) 0 else 0)) := by
    unfold HCredit hCredit finSum
    have hinner : ∀ v : Fin n,
        (if U v then (List.range t).foldl (fun acc t' => acc + (List.finRange E).foldl (fun acc' e => acc' + hCreditStep H B N t' v e) 0) 0 else 0) =
        (List.finRange E).foldl (fun acc e => acc + if U v then (List.range t).foldl (fun acc' t' => acc' + hCreditStep H B N t' v e) 0 else 0) 0 := by
      intro v
      cases U v
      · simp only [Bool.false_eq_true, ite_false]
        symm; rw [listSum_const]; simp
      · simp only [ite_true]
        exact listSum_swap (List.range t) (List.finRange E) (fun t' e => hCreditStep H B N t' v e)
    have hcongr : (List.finRange n).foldl (fun acc v => acc + if U v then (List.range t).foldl (fun acc' t' => acc' + (List.finRange E).foldl (fun acc'' e => acc'' + hCreditStep H B N t' v e) 0) 0 else 0) 0 =
        (List.finRange n).foldl (fun acc v => acc + (List.finRange E).foldl (fun acc' e => acc' + if U v then (List.range t).foldl (fun acc'' t' => acc'' + hCreditStep H B N t' v e) 0 else 0) 0) 0 := by
      congr 1; funext acc v; rw [hinner v]
    rw [hcongr]
    exact listSum_swap (List.finRange n) (List.finRange E) _
  rw [h1]
  -- Bound each e's contribution by (if N e && H.touches U e then 2 * H.w else 0)
  have hper_e : ∀ e : Fin E,
      finSum (fun v => if U v then (List.range t).foldl (fun acc t' => acc + hCreditStep H B N t' v e) 0 else 0) ≤
      if N e && H.touches U e then 2 * H.w else 0 := by
    intro e
    by_cases htouch : N e = true ∧ H.touches U e = true
    · simp only [htouch.1, htouch.2, Bool.and_self, ite_true]
      have hbound_v : ∀ v : Fin n,
          (if U v then (List.range t).foldl (fun acc t' => acc + hCreditStep H B N t' v e) 0 else 0) ≤
          if H.memE v e then 2 else 0 := by
        intro v
        cases hve : H.memE v e
        · have hz : (List.range t).foldl (fun acc t' => acc + hCreditStep H B N t' v e) 0 = 0 := by
            have h0 : ∀ t' ∈ List.range t, hCreditStep H B N t' v e = 0 := by
              intro t' _; simp [hCreditStep, hve]
            have := listSum_le (List.range t) (fun t' => hCreditStep H B N t' v e) (fun _ => 0)
              (fun t' ht' => Nat.le_of_eq (h0 t' ht'))
            rw [listSum_const] at this; omega
          cases U v <;> simp [hz]
        · cases U v
          · simp
          · simp only [ite_true]
            exact Nat.le_trans (hCreditStep_time_sum_le_two H B N t v e) (hufG_le_two H B (syndrome H B N) t e)
      have hsum_le := finSum_le _ _ hbound_v
      have hcard : finSum (fun v => if H.memE v e then 2 else 0) = 2 * ((List.finRange n).filter (fun v => H.memE v e)).length := by
        have h2 : ∀ v : Fin n, (if H.memE v e then 2 else 0) = (if H.memE v e then 1 else 0) + (if H.memE v e then 1 else 0) := by
          intro v; cases H.memE v e <;> rfl
        have hcon : finSum (fun v => if H.memE v e then 2 else 0) =
            finSum (fun v => (if H.memE v e then 1 else 0) + (if H.memE v e then 1 else 0)) := by
          congr 1; funext v; exact h2 v
        rw [hcon, finSum_add, finSum_filter_eq]; omega
      have hlen_le : ((List.finRange n).filter (fun v => H.memE v e)).length ≤ H.w := by
        have hsub := length_subset_le ((List.finRange n).filter (fun v => H.memE v e)) (H.verts e)
          ((List.nodup_finRange n).filter _)
          (fun v hv => (H.memE_iff v e).mp (List.mem_filter.mp hv).2)
        exact Nat.le_trans hsub (H.verts_card_le e)
      omega
    · have hfalse : (N e && H.touches U e) = false := by
        cases h1 : N e <;> cases h2 : H.touches U e <;> simp_all
      simp only [hfalse, Bool.false_eq_true, ite_false]
      have hz : ∀ v : Fin n, (if U v then (List.range t).foldl (fun acc t' => acc + hCreditStep H B N t' v e) 0 else 0) = 0 := by
        intro v
        cases hUv : U v
        · rfl
        · simp only [ite_true]
          have h0 : ∀ t' ∈ List.range t, hCreditStep H B N t' v e = 0 := by
            intro t' _
            cases hNe : N e
            · simp [hCreditStep, hNe]
            · cases hve : H.memE v e
              · simp [hCreditStep, hve]
              · exfalso
                have ht : H.touches U e = true := (H.touches_iff U e).mpr ⟨v, (H.memE_iff v e).mp hve, hUv⟩
                exact htouch ⟨hNe, ht⟩
          have := listSum_le (List.range t) (fun t' => hCreditStep H B N t' v e) (fun _ => 0)
            (fun t' ht' => Nat.le_of_eq (h0 t' ht'))
          rw [listSum_const] at this; omega
      have hle := finSum_le _ (fun _ => 0) (fun v => Nat.le_of_eq (hz v))
      have h0 : finSum (fun _ : Fin n => 0) = 0 := by unfold finSum; rw [listSum_const]; simp
      omega
  have hsum := finSum_le _ _ hper_e
  have hmul : finSum (fun e => if N e && H.touches U e then 2 * H.w else 0) =
      (2 * H.w) * ((List.finRange E).filter (fun e => N e && H.touches U e)).length := by
    have hgen : ∀ (xs : List (Fin E)) (p : Fin E → Bool) (c : Nat),
        xs.foldl (fun acc x => acc + if p x then c else 0) 0 = c * (xs.filter p).length := by
      intro xs p c
      induction xs with
      | nil => simp
      | cons a t ih =>
        rw [listSum_cons, ih]
        cases hpa : p a <;> simp [hpa, Nat.mul_succ] <;> omega
    exact hgen (List.finRange E) (fun e => N e && H.touches U e) (2 * H.w)
  omega

/-! ### Lex-Minimal Hyperpath Contiguity Lemma -/

/-- A hyperpath `Q : List (Fin E)` in `F` from `a` to `b`. -/
def IsHyperpath {n E : Nat} (H : FinHypergraph n E) (F : Fin E → Bool) :
    Fin n → Fin n → List (Fin E) → Prop
  | a, b, [] => a = b
  | a, b, [e] => F e = true ∧ a ∈ H.verts e ∧ b ∈ H.verts e
  | a, b, e :: e' :: rest =>
      F e = true ∧ a ∈ H.verts e ∧ ∃ mid : Fin n, mid ∈ H.verts e ∧ IsHyperpath H F mid b (e' :: rest)

theorem isHyperpath_append {n E : Nat} {H : FinHypergraph n E} {F : Fin E → Bool}
    {a b c : Fin n} {P Q : List (Fin E)}
    (hP : IsHyperpath H F a b P) (hQ : IsHyperpath H F b c Q) :
    IsHyperpath H F a c (P ++ Q) := by
  induction P generalizing a with
  | nil =>
    simp only [IsHyperpath] at hP
    subst hP; exact hQ
  | cons e rest ih =>
    cases rest with
    | nil =>
      obtain ⟨hFe, ha, hb⟩ := hP
      cases Q with
      | nil =>
        simp only [IsHyperpath] at hQ
        subst hQ; exact ⟨hFe, ha, hb⟩
      | cons e' qt =>
        exact ⟨hFe, ha, b, hb, hQ⟩
    | cons e2 rest2 =>
      obtain ⟨hFe, ha, mid, hmid, hrest⟩ := hP
      exact ⟨hFe, ha, mid, hmid, ih hrest⟩

theorem isHyperpath_of_hReach {n E : Nat} {H : FinHypergraph n E} {F : Fin E → Bool}
    {a b : Fin n} (h : HReach H F a b) : ∃ Q : List (Fin E), IsHyperpath H F a b Q := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | step _ hFe hv hw ih =>
    obtain ⟨Q, hQ⟩ := ih
    exact ⟨Q ++ [ _ ], isHyperpath_append hQ ⟨hFe, hv, hw⟩⟩

theorem isHyperpath_all_F {n E : Nat} {H : FinHypergraph n E} {F : Fin E → Bool}
    {a b : Fin n} {Q : List (Fin E)} (hQ : IsHyperpath H F a b Q) :
    ∀ e ∈ Q, F e = true := by
  induction Q generalizing a with
  | nil => intro e he; cases he
  | cons e rest ih =>
    cases rest with
    | nil =>
      intro e' he'
      simp at he'; subst he'; exact hQ.1
    | cons e2 rest2 =>
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | hmem
      · exact hQ.1
      · obtain ⟨_, _, mid, _, hrest⟩ := hQ
        exact ih hrest e' hmem

theorem isHyperpath_hReach {n E : Nat} {H : FinHypergraph n E} {F : Fin E → Bool}
    {a b : Fin n} {Q : List (Fin E)} (hQ : IsHyperpath H F a b Q) :
    HReach H F a b := by
  induction Q generalizing a with
  | nil =>
    simp only [IsHyperpath] at hQ; subst hQ; exact HReach.refl _
  | cons e rest ih =>
    cases rest with
    | nil =>
      obtain ⟨hFe, ha, hb⟩ := hQ
      exact HReach.step (HReach.refl a) hFe ha hb
    | cons e2 rest2 =>
      obtain ⟨hFe, ha, mid, hmid, hrest⟩ := hQ
      exact HReach.trans (HReach.step (HReach.refl a) hFe ha hmid) (ih hrest)

theorem isHyperpath_split {n E : Nat} {H : FinHypergraph n E} {F : Fin E → Bool}
    {a b : Fin n} {Q₁ Q₂ : List (Fin E)} (hQ : IsHyperpath H F a b (Q₁ ++ Q₂)) :
    ∃ mid : Fin n, IsHyperpath H F a mid Q₁ ∧ IsHyperpath H F mid b Q₂ := by
  induction Q₁ generalizing a with
  | nil => exact ⟨a, rfl, hQ⟩
  | cons e rest ih =>
    cases rest with
    | nil =>
      cases Q₂ with
      | nil => exact ⟨b, hQ, rfl⟩
      | cons e' qt =>
        obtain ⟨hFe, ha, mid, hmid, hrest⟩ := hQ
        exact ⟨mid, ⟨hFe, ha, hmid⟩, hrest⟩
    | cons e2 rest2 =>
      obtain ⟨hFe, ha, mid1, hmid1, hrest⟩ := hQ
      obtain ⟨mid2, h1, h2⟩ := ih hrest
      exact ⟨mid2, ⟨hFe, ha, mid1, hmid1, h1⟩, h2⟩

theorem isHyperpath_verts_reach {n E : Nat} {H : FinHypergraph n E} {F : Fin E → Bool}
    {a b : Fin n} {Q : List (Fin E)} (hQ : IsHyperpath H F a b Q)
    (e : Fin E) (he : e ∈ Q) (v : Fin n) (hv : v ∈ H.verts e) :
    HReach H F a v := by
  obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem he
  obtain ⟨mid, h1, h2⟩ := isHyperpath_split hQ
  have hrmid : HReach H F a mid := isHyperpath_hReach h1
  cases Q₂ with
  | nil =>
    obtain ⟨hFe, hmid, _⟩ := h2
    exact HReach.step hrmid hFe hmid hv
  | cons e2 rest2 =>
    obtain ⟨hFe, hmid, _⟩ := h2
    exact HReach.step hrmid hFe hmid hv

/-- Birth time of a hyperedge `e` in `F_t`: smallest `τ` with `e ∈ F_τ` (or `t + 1` if never). -/
noncomputable def birthTime {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (t : Nat) (e : Fin E) : Nat :=
  match (List.range (t + 1)).find? (fun τ => hufF H B σ τ e) with
  | some τ => τ
  | none => t + 1

theorem birthTime_spec {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (t : Nat) (e : Fin E) (he : hufF H B σ t e = true) :
    birthTime H B σ t e ≤ t ∧
    hufF H B σ (birthTime H B σ t e) e = true ∧
    ∀ τ < birthTime H B σ t e, hufF H B σ τ e = false := by
  unfold birthTime
  have hex : ∃ τ ∈ List.range (t + 1), hufF H B σ τ e = true :=
    ⟨t, List.mem_range.mpr (by omega), he⟩
  cases hfind : (List.range (t + 1)).find? (fun τ => hufF H B σ τ e) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hfind t (List.mem_range.mpr (by omega))
    exact this he
  | some τ =>
    dsimp only
    have hmem : τ ∈ List.range (t + 1) := List.mem_of_find?_eq_some hfind
    have htrue : hufF H B σ τ e = true := List.find?_some (p := fun τ => hufF H B σ τ e) hfind
    refine ⟨by have := List.mem_range.mp hmem; omega, htrue, ?_⟩
    intro τ' hlt
    cases h : hufF H B σ τ' e
    · rfl
    · exfalso
      have hfirst : ∀ (k : Nat) (p : Nat → Bool) (a b : Nat),
          (List.range k).find? p = some a → b < a → p b = false := by
        intro k p a b hf hba
        induction k with
        | zero => simp at hf
        | succ k' ih =>
          rw [List.range_succ, List.find?_append] at hf
          cases hleft : (List.range k').find? p with
          | some a' =>
            rw [hleft] at hf
            simp only [Option.some_or, Option.some.injEq] at hf
            subst hf
            exact ih hleft
          | none =>
            rw [hleft] at hf
            simp only [Option.none_or, List.find?] at hf
            cases hpk : p k'
            · simp [hpk] at hf
            · simp only [hpk, Option.some.injEq] at hf
              subst hf
              have hb_mem : b ∈ List.range k' := List.mem_range.mpr hba
              have hne := List.find?_eq_none.mp hleft b hb_mem
              cases hpb : p b
              · rfl
              · exact False.elim (hne hpb)
      have hfalse := hfirst (t + 1) (fun τ => hufF H B σ τ e) τ τ' hfind hlt
      rw [h] at hfalse; cases hfalse

/-- Count of hyperedges in `Q` with birth time `τ`. -/
noncomputable def countBirth {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (t : Nat) (Q : List (Fin E)) (τ : Nat) : Nat :=
  (Q.filter (fun e => decide (birthTime H B σ t e = τ))).length

/-- Reverse-lexicographic strict order on birth-time multisets up to `t`. -/
def LexLt {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool) (t : Nat)
    (Q₁ Q₂ : List (Fin E)) : Prop :=
  ∃ τ ≤ t, (∀ τ', τ < τ' → τ' ≤ t → countBirth H B σ t Q₁ τ' = countBirth H B σ t Q₂ τ') ∧
    countBirth H B σ t Q₁ τ < countBirth H B σ t Q₂ τ

theorem exists_lexMin {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool) (t : Nat)
    (P : List (Fin E) → Prop) (hne : ∃ Q, P Q) :
    ∃ Q, P Q ∧ ∀ Q', P Q' → ¬ LexLt H B σ t Q' Q := by
  -- Prove by induction on k ≤ t+1: find a non-empty subset minimizing countBirth at t, t-1, ..., t-k+1
  have hstep : ∀ (k : Nat),
      ∃ Q, P Q ∧ ∀ Q', P Q' →
        ¬ (∃ τ, t + 1 - k ≤ τ ∧ τ ≤ t ∧
           (∀ τ', τ < τ' → τ' ≤ t → countBirth H B σ t Q' τ' = countBirth H B σ t Q τ') ∧
           countBirth H B σ t Q' τ < countBirth H B σ t Q τ) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨Q, hQ⟩ := hne
      refine ⟨Q, hQ, ?_⟩
      rintro Q' _ ⟨τ, h1, h2, _, _⟩
      omega
    | succ k' ih =>
      by_cases hgt : t + 1 ≤ k'
      · obtain ⟨Q, hQ, hmin⟩ := ih
        refine ⟨Q, hQ, ?_⟩
        rintro Q' hQ' ⟨τ, h1, h2, heq, hlt⟩
        exact hmin Q' hQ' ⟨τ, by omega, h2, heq, hlt⟩
      · -- Minimize countBirth at τ₀ := t - k' among all Q' satisfying P and matching the higher prefix!
        obtain ⟨Q₀, hQ₀, hmin₀⟩ := ih
        let τ₀ := t - k'
        let P' (Q : List (Fin E)) : Prop :=
          P Q ∧ ∀ τ', τ₀ < τ' → τ' ≤ t → countBirth H B σ t Q τ' = countBirth H B σ t Q₀ τ'
        have hP'0 : P' Q₀ := ⟨hQ₀, fun _ _ _ => rfl⟩
        -- Well-founded minimum on Nat for countBirth at τ₀
        have hnatMin : ∀ (m : Nat), (∃ Q, P' Q ∧ countBirth H B σ t Q τ₀ = m) →
            ∃ Q, P' Q ∧ ∀ Q', P' Q' → countBirth H B σ t Q τ₀ ≤ countBirth H B σ t Q' τ₀ := by
          intro m
          induction m using Nat.strongRecOn with
          | ind m ihm =>
            rintro ⟨Q, hPQ, hm⟩
            by_cases hlt : ∃ Q', P' Q' ∧ countBirth H B σ t Q' τ₀ < m
            · obtain ⟨Q', hPQ', hlt'⟩ := hlt
              exact ihm (countBirth H B σ t Q' τ₀) hlt' ⟨Q', hPQ', rfl⟩
            · refine ⟨Q, hPQ, fun Q' hPQ' => ?_⟩
              apply Classical.byContradiction
              intro hnot
              exact hlt ⟨Q', hPQ', by omega⟩
        obtain ⟨Q, ⟨hPQ, hprefix⟩, hmin_τ0⟩ := hnatMin (countBirth H B σ t Q₀ τ₀) ⟨Q₀, hP'0, rfl⟩
        refine ⟨Q, hPQ, ?_⟩
        rintro Q' hQ' ⟨τ, h1, h2, heq, hlt⟩
        have hτ_ge : τ₀ ≤ τ := by omega
        by_cases hτ_eq : τ = τ₀
        · subst hτ_eq
          have hP'Q' : P' Q' := ⟨hQ', fun τ' hgt' hle' => (heq τ' hgt' hle').trans (hprefix τ' hgt' hle')⟩
          have := hmin_τ0 Q' hP'Q'
          omega
        · have hτ_gt : τ₀ < τ := by omega
          apply hmin₀ Q' hQ'
          refine ⟨τ, by omega, h2, ?_, ?_⟩
          · intro τ' h1' h2'
            exact (heq τ' h1' h2').trans (hprefix τ' (by omega) h2')
          · rw [← hprefix τ hτ_gt h2]; exact hlt
  obtain ⟨Q, hQ, hmin⟩ := hstep (t + 1)
  refine ⟨Q, hQ, fun Q' hQ' ⟨τ, hle, heq, hlt⟩ => hmin Q' hQ' ⟨τ, by omega, hle, heq, hlt⟩⟩

theorem countBirth_append {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (t : Nat) (P Q : List (Fin E)) (τ : Nat) :
    countBirth H B σ t (P ++ Q) τ = countBirth H B σ t P τ + countBirth H B σ t Q τ := by
  simp [countBirth, List.filter_append]

theorem countBirth_zero_of_lt {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (t : Nat) (P : List (Fin E)) (τ : Nat) (h : ∀ e ∈ P, birthTime H B σ t e < τ) :
    countBirth H B σ t P τ = 0 := by
  unfold countBirth
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  have hlt := h e he
  simp [Nat.ne_of_lt hlt]

/-- Replacement lemma: replacing a non-empty sublist `mid` (having an edge of birth time `≥ t'`)
    with a list `rep` (all of whose edges have birth time `< t'`) strictly decreases `LexLt`. -/
theorem lexLt_replace {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (t t' : Nat) (pre mid suf rep : List (Fin E))
    (hmid_all : ∀ e ∈ mid, birthTime H B σ t e ≤ t)
    (hmid_ex : ∃ e ∈ mid, t' ≤ birthTime H B σ t e)
    (hrep_lt : ∀ e ∈ rep, birthTime H B σ t e < t') :
    LexLt H B σ t (pre ++ rep ++ suf) (pre ++ mid ++ suf) := by
  -- Let τ_max be the maximum birthTime in mid (≥ t' and ≤ t)
  have hmax : ∀ (xs : List (Fin E)), (∃ e ∈ xs, t' ≤ birthTime H B σ t e) →
      ∃ e₀ ∈ xs, t' ≤ birthTime H B σ t e₀ ∧ ∀ e ∈ xs, birthTime H B σ t e ≤ birthTime H B σ t e₀ := by
    intro xs hex
    induction xs with
    | nil => obtain ⟨_, h, _⟩ := hex; cases h
    | cons a tl ih =>
      by_cases htl : ∃ e ∈ tl, t' ≤ birthTime H B σ t e
      · obtain ⟨e0, he0, hge0, hmax0⟩ := ih htl
        by_cases ha : birthTime H B σ t a ≤ birthTime H B σ t e0
        · refine ⟨e0, List.mem_cons_of_mem a he0, hge0, fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | ht
          · exact ha
          · exact hmax0 e ht
        · refine ⟨a, by simp, by omega, fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | ht
          · exact Nat.le_refl _
          · exact Nat.le_trans (hmax0 e ht) (by omega)
      · obtain ⟨e, he, hge⟩ := hex
        rcases List.mem_cons.mp he with heq | ht
        · subst heq
          refine ⟨e, by simp, hge, fun e' he' => ?_⟩
          rcases List.mem_cons.mp he' with rfl | ht'
          · exact Nat.le_refl _
          · have hlt : birthTime H B σ t e' < t' := by
              apply Classical.byContradiction
              intro hnot; exact htl ⟨e', ht', by omega⟩
            omega
        · exact False.elim (htl ⟨e, ht, hge⟩)
  obtain ⟨e₀, he₀_mem, he₀_ge, he₀_max⟩ := hmax mid hmid_ex
  let τ := birthTime H B σ t e₀
  refine ⟨τ, hmid_all e₀ he₀_mem, ?_, ?_⟩
  · intro τ' hgt _
    rw [countBirth_append, countBirth_append, countBirth_append, countBirth_append]
    have hrep0 : countBirth H B σ t rep τ' = 0 :=
      countBirth_zero_of_lt H B σ t rep τ' (fun e he => by have := hrep_lt e he; omega)
    have hmid0 : countBirth H B σ t mid τ' = 0 :=
      countBirth_zero_of_lt H B σ t mid τ' (fun e he => by have := he₀_max e he; omega)
    rw [hrep0, hmid0]
  · rw [countBirth_append, countBirth_append, countBirth_append, countBirth_append]
    have hrep0 : countBirth H B σ t rep τ = 0 :=
      countBirth_zero_of_lt H B σ t rep τ (fun e he => by have := hrep_lt e he; omega)
    have hmid_pos : 0 < countBirth H B σ t mid τ := by
      unfold countBirth
      apply List.length_pos_of_mem (a := e₀)
      simp [he₀_mem, τ]
    omega

/-- **Universal 2-Edge Hyperpath Contiguity**: for any `LexLt`-minimal hyperpath `Q` in `F_t`
    from `a` to `b`, and any earlier round `t' ≤ t` and cluster `A` of `F_{t'-1}`,
    at most 2 hyperedges of `Q` cross `A`. -/
theorem lex_min_contiguity {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (t t' : Nat) (ht' : 1 ≤ t') (ht'le : t' ≤ t) (a b : Fin n) (Q : List (Fin E))
    (hQ : IsHyperpath H (hufF H B σ t) a b Q)
    (hmin : ∀ Q', IsHyperpath H (hufF H B σ t) a b Q' → ¬ LexLt H B σ t Q' Q)
    (r : Fin n) :
    (Q.filter (fun e => H.crosses (hufC H B σ (t' - 1) r) e)).length ≤ 2 := by
  let A := hufC H B σ (t' - 1) r
  apply Classical.byContradiction
  intro hgt
  have h1_first : ∀ (ys : List (Fin E)) (p : Fin E → Bool), 1 ≤ (ys.filter p).length →
      ∃ l e r, ys = l ++ [e] ++ r ∧ p e = true ∧ (l.filter p).length = 0 := by
    intro ys p hy
    induction ys with
    | nil => simp at hy
    | cons hd tl ih =>
      cases hphd : p hd
      · simp [hphd] at hy
        obtain ⟨l, e, r, rfl, hpe, hl0⟩ := ih hy
        exact ⟨hd :: l, e, r, by simp, hpe, by simp [hphd, hl0]⟩
      · exact ⟨[], hd, tl, by simp, hphd, by simp⟩
  let p : Fin E → Bool := fun e => H.crosses A e
  have hge3 : 3 ≤ (Q.filter p).length := by
    change ¬ (Q.filter p).length ≤ 2 at hgt
    omega
  obtain ⟨pre, e₁, r₁, rfl, hp1, hpre0⟩ := h1_first Q p (by omega)
  have hr1_ge2 : 2 ≤ (r₁.filter p).length := by
    simp only [List.filter_append, List.filter_cons, hp1, ite_true, List.filter_nil, List.length_append,
      List.length_cons, List.length_nil] at hge3
    omega
  obtain ⟨mid₁, e₂, r₂, rfl, hp2, hmid10⟩ := h1_first r₁ p (by omega)
  have hr2_ge1 : 1 ≤ (r₂.filter p).length := by
    simp only [List.filter_append, List.filter_cons, hp2, ite_true, List.filter_nil, List.length_append,
      List.length_cons, List.length_nil] at hr1_ge2
    omega
  obtain ⟨mid₂, e₃, suf, rfl, hp3, _⟩ := h1_first r₂ p hr2_ge1
  -- Decompose Q = ((pre ++ [e₁]) ++ (mid₁ ++ [e₂] ++ mid₂)) ++ ([e₃] ++ suf)
  have hQ_eq : pre ++ [e₁] ++ (mid₁ ++ [e₂] ++ (mid₂ ++ [e₃] ++ suf)) =
      ((pre ++ [e₁]) ++ (mid₁ ++ [e₂] ++ mid₂)) ++ ([e₃] ++ suf) := by simp [List.append_assoc]
  rw [hQ_eq] at hQ hmin
  obtain ⟨u3, hP12, hP3⟩ := isHyperpath_split hQ
  obtain ⟨u1, hP1, hPmid⟩ := isHyperpath_split hP12
  -- e₁ touches A at z1, e₃ touches A at z3
  obtain ⟨⟨z1, hz1_e1, hz1_A⟩, _⟩ := (H.crosses_iff A e₁).mp hp1
  obtain ⟨⟨z3, hz3_e3, hz3_A⟩, _⟩ := (H.crosses_iff A e₃).mp hp3
  -- Connect z1 to z3 inside F_{t'-1}(A)
  have hr13 : HReach H (hufF H B σ (t' - 1)) z1 z3 :=
    HReach.trans (HReach.symm ((clusterOf_iff H (hufF H B σ (t' - 1)) r z1).mp hz1_A))
                 ((clusterOf_iff H (hufF H B σ (t' - 1)) r z3).mp hz3_A)
  obtain ⟨rep, hrep_path⟩ := isHyperpath_of_hReach hr13
  -- Build shortcut hyperpath Q' = (pre ++ [e₁]) ++ rep ++ ([e₃] ++ suf) from a to b!
  have hP1' : IsHyperpath H (hufF H B σ t) a z1 (pre ++ [e₁]) := by
    obtain ⟨v0, hpre, he1⟩ := isHyperpath_split hP1
    exact isHyperpath_append hpre ⟨he1.1, he1.2.1, hz1_e1⟩
  have hP3' : IsHyperpath H (hufF H B σ t) z3 b ([e₃] ++ suf) := by
    obtain ⟨v3, he3, hsuf⟩ := isHyperpath_split hP3
    exact isHyperpath_append ⟨he3.1, hz3_e3, he3.2.2⟩ hsuf
  have hrep_t : IsHyperpath H (hufF H B σ t) z1 z3 rep := by
    have hmono : ∀ (F₁ F₂ : Fin E → Bool) (x y : Fin n) (P : List (Fin E)),
        (∀ e, F₁ e = true → F₂ e = true) → IsHyperpath H F₁ x y P → IsHyperpath H F₂ x y P := by
      intro F₁ F₂ x y P hm hP
      induction P generalizing x with
      | nil => exact hP
      | cons e rest ih =>
        cases rest with
        | nil => exact ⟨hm e hP.1, hP.2.1, hP.2.2⟩
        | cons e' rest' =>
          obtain ⟨hFe, hx, mid, hmid, hr⟩ := hP
          exact ⟨hm e hFe, hx, mid, hmid, ih mid hr⟩
    exact hmono (hufF H B σ (t' - 1)) (hufF H B σ t) z1 z3 rep (hufF_mono H B σ (by omega)) hrep_path
  have hQ' : IsHyperpath H (hufF H B σ t) a b ((pre ++ [e₁]) ++ rep ++ ([e₃] ++ suf)) :=
    isHyperpath_append (isHyperpath_append hP1' hrep_t) hP3'
  -- All edges in rep have birthTime < t'
  have hrep_lt : ∀ e ∈ rep, birthTime H B σ t e < t' := by
    intro e he
    have hFe_prev : hufF H B σ (t' - 1) e = true := isHyperpath_all_F hrep_path e he
    have hFe_t : hufF H B σ t e = true := hufF_mono H B σ (by omega) e hFe_prev
    have hspec := birthTime_spec H B σ t e hFe_t
    apply Classical.byContradiction
    intro hge
    have hfalse := hspec.2.2 (t' - 1) (by omega)
    rw [hFe_prev] at hfalse; cases hfalse
  -- e₂ ∈ mid₁ ++ [e₂] ++ mid₂ has birthTime ≥ t'
  have he2_ge : t' ≤ birthTime H B σ t e₂ := by
    apply Classical.byContradiction
    intro hlt
    have hFe2_t : hufF H B σ t e₂ = true := isHyperpath_all_F hPmid e₂ (by simp)
    have hspec := birthTime_spec H B σ t e₂ hFe2_t
    have hFe2_prev : hufF H B σ (t' - 1) e₂ = true := hufF_mono H B σ (by omega) e₂ hspec.2.1
    have hnc := not_crosses_of_grown H (hufF H B σ (t' - 1)) r e₂ hFe2_prev
    change p e₂ = false at hnc
    rw [hnc] at hp2; cases hp2
  have hmid_all : ∀ e ∈ mid₁ ++ [e₂] ++ mid₂, birthTime H B σ t e ≤ t := fun e he =>
    (birthTime_spec H B σ t e (isHyperpath_all_F hPmid e he)).1
  exact hmin _ hQ' (lexLt_replace H B σ t t' (pre ++ [e₁]) (mid₁ ++ [e₂] ++ mid₂) ([e₃] ++ suf) rep
    hmid_all ⟨e₂, by simp, he2_ge⟩ hrep_lt)

/-! ### Generalized Set-to-Set Lex-Minimal Contiguity -/

/-- A hyperpath `Q` in `F` from a vertex set `S` to a vertex set `W`. -/
def IsSetHyperpath {n E : Nat} (H : FinHypergraph n E) (F : Fin E → Bool)
    (S W : Fin n → Bool) (Q : List (Fin E)) : Prop :=
  ∃ a b : Fin n, S a = true ∧ W b = true ∧ IsHyperpath H F a b Q

theorem isHyperpath_mono {n E : Nat} {H : FinHypergraph n E} {F₁ F₂ : Fin E → Bool}
    (hm : ∀ e, F₁ e = true → F₂ e = true) {a b : Fin n} {P : List (Fin E)}
    (hP : IsHyperpath H F₁ a b P) : IsHyperpath H F₂ a b P := by
  induction P generalizing a with
  | nil => exact hP
  | cons e rest ih =>
    cases rest with
    | nil => exact ⟨hm e hP.1, hP.2.1, hP.2.2⟩
    | cons e' rest' =>
      obtain ⟨hFe, hx, mid, hmid, hr⟩ := hP
      exact ⟨hm e hFe, hx, mid, hmid, ih hr⟩

/-- Any `LexLt`-minimal set-to-set hyperpath `Q` from `S` to `W` satisfies:
    1. 2-edge contiguity for every cluster `A` of `F_{t'-1}` (`1 ≤ t' ≤ t`),
    2. At most 1 edge of `Q` touches `S` (and if `Q ≠ []` it is the head),
    3. At each `1 ≤ t' ≤ t`, at most 1 edge of `Q` has `birthTime ≥ t'` and touches `K_{t'-1}(W)`. -/
theorem lex_min_set_props {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (t : Nat) (S W : Fin n → Bool) (Q : List (Fin E))
    (hQ : IsSetHyperpath H (hufF H B σ t) S W Q)
    (hmin : ∀ Q', IsSetHyperpath H (hufF H B σ t) S W Q' → ¬ LexLt H B σ t Q' Q) :
    (∀ t' : Nat, 1 ≤ t' → t' ≤ t → ∀ r : Fin n,
      (Q.filter (fun e => H.crosses (hufC H B σ (t' - 1) r) e)).length ≤ 2) ∧
    (Q.filter (fun e => H.touches S e)).length ≤ 1 ∧
    (∀ t' : Nat, 1 ≤ t' → t' ≤ t →
      (Q.filter (fun e => decide (t' ≤ birthTime H B σ t e) &&
        (H.verts e).any (fun v => (List.finRange n).any (fun w => W w && hufC H B σ (t' - 1) w v)))).length ≤ 1) := by
  obtain ⟨a, b, hSa, hWb, hQab⟩ := hQ
  refine ⟨?_, ?_, ?_⟩
  · -- (1) 2-edge contiguity follows directly from endpoint-fixed lex-minimality!
    intro t' ht' ht'le r
    exact lex_min_contiguity H B σ t t' ht' ht'le a b Q hQab
      (fun Q' hQ' => hmin Q' ⟨a, b, hSa, hWb, hQ'⟩) r
  · -- (2) At most 1 edge of Q touches S
    apply Classical.byContradiction
    intro hgt
    have h1_first : ∀ (ys : List (Fin E)) (p : Fin E → Bool), 1 ≤ (ys.filter p).length →
        ∃ l e r, ys = l ++ [e] ++ r ∧ p e = true ∧ (l.filter p).length = 0 := by
      intro ys p hy
      induction ys with
      | nil => simp at hy
      | cons hd tl ih =>
        cases hphd : p hd
        · simp [hphd] at hy
          obtain ⟨l, e, r, rfl, hpe, hl0⟩ := ih hy
          exact ⟨hd :: l, e, r, by simp, hpe, by simp [hphd, hl0]⟩
        · exact ⟨[], hd, tl, by simp, hphd, by simp⟩
    let p : Fin E → Bool := fun e => H.touches S e
    have hge2 : 2 ≤ (Q.filter p).length := by change ¬ (Q.filter p).length ≤ 1 at hgt; omega
    obtain ⟨pre, e₁, r₁, rfl, hp1, hpre0⟩ := h1_first Q p (by omega)
    have hr1_ge1 : 1 ≤ (r₁.filter p).length := by
      simp only [List.filter_append, List.filter_cons, hp1, ite_true, List.filter_nil,
        List.length_append, List.length_cons, List.length_nil] at hge2
      omega
    obtain ⟨mid, e₂, suf, rfl, hp2, _⟩ := h1_first r₁ p hr1_ge1
    have hQ_eq : pre ++ [e₁] ++ (mid ++ [e₂] ++ suf) = [] ++ (pre ++ [e₁] ++ mid) ++ ([e₂] ++ suf) := by
      simp [List.append_assoc]
    rw [hQ_eq] at hQab hmin
    obtain ⟨u2, hP1, hP2⟩ := isHyperpath_split hQab
    obtain ⟨s2, hs2_e2, hs2_S⟩ := (H.touches_iff S e₂).mp hp2
    have hP2' : IsHyperpath H (hufF H B σ t) s2 b ([e₂] ++ suf) := by
      obtain ⟨v2, he2, hsuf⟩ := isHyperpath_split hP2
      exact isHyperpath_append ⟨he2.1, hs2_e2, he2.2.2⟩ hsuf
    have he1_all : ∀ e ∈ pre ++ [e₁] ++ mid, birthTime H B σ t e ≤ t := fun e he =>
      (birthTime_spec H B σ t e (isHyperpath_all_F hP1 e he)).1
    have hQ'_lt : LexLt H B σ t ([] ++ [] ++ ([e₂] ++ suf)) ([] ++ (pre ++ [e₁] ++ mid) ++ ([e₂] ++ suf)) :=
      lexLt_replace H B σ t 0 [] (pre ++ [e₁] ++ mid) ([e₂] ++ suf) []
        he1_all ⟨e₁, by simp, Nat.zero_le _⟩ (fun _ h => by cases h)
    exact hmin ([e₂] ++ suf) ⟨s2, b, hs2_S, hWb, hP2'⟩ (by simpa using hQ'_lt)
  · -- (3) At each t', at most 1 edge of Q has birthTime ≥ t' and touches K_{t'-1}(W)
    intro t' ht' ht'le
    let KW (v : Fin n) : Bool := (List.finRange n).any (fun w => W w && hufC H B σ (t' - 1) w v)
    let p : Fin E → Bool := fun e => decide (t' ≤ birthTime H B σ t e) && (H.verts e).any KW
    apply Classical.byContradiction
    intro hgt
    have h1_first : ∀ (ys : List (Fin E)) (p : Fin E → Bool), 1 ≤ (ys.filter p).length →
        ∃ l e r, ys = l ++ [e] ++ r ∧ p e = true ∧ (l.filter p).length = 0 := by
      intro ys p hy
      induction ys with
      | nil => simp at hy
      | cons hd tl ih =>
        cases hphd : p hd
        · simp [hphd] at hy
          obtain ⟨l, e, r, rfl, hpe, hl0⟩ := ih hy
          exact ⟨hd :: l, e, r, by simp, hpe, by simp [hphd, hl0]⟩
        · exact ⟨[], hd, tl, by simp, hphd, by simp⟩
    have hge2 : 2 ≤ (Q.filter p).length := by change ¬ (Q.filter p).length ≤ 1 at hgt; omega
    obtain ⟨pre, e₁, r₁, rfl, hp1, hpre0⟩ := h1_first Q p (by omega)
    have hr1_ge1 : 1 ≤ (r₁.filter p).length := by
      simp only [List.filter_append, List.filter_cons, hp1, ite_true, List.filter_nil,
        List.length_append, List.length_cons, List.length_nil] at hge2
      omega
    obtain ⟨mid, e₂, suf, rfl, hp2, _⟩ := h1_first r₁ p hr1_ge1
    have hQ_eq : pre ++ [e₁] ++ (mid ++ [e₂] ++ suf) = (pre ++ [e₁]) ++ (mid ++ [e₂] ++ suf) ++ [] := by
      simp [List.append_assoc]
    rw [hQ_eq] at hQab hmin
    have hQ_eq2 : (pre ++ [e₁]) ++ (mid ++ [e₂] ++ suf) ++ [] = (pre ++ [e₁]) ++ (mid ++ [e₂] ++ suf) := by simp
    rw [hQ_eq2] at hQab
    obtain ⟨u1, hP1, hP2⟩ := isHyperpath_split hQab
    -- e₁ touches KW at some z1, which is in hufC (t'-1) w1 for some w1 ∈ W
    simp only [p, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hp1 hp2
    obtain ⟨z1, hz1_e1, hz1_KW⟩ := hp1.2
    simp only [KW, List.any_eq_true, Bool.and_eq_true] at hz1_KW
    obtain ⟨w1, _, hWw1, hCw1⟩ := hz1_KW
    have hrz1 : HReach H (hufF H B σ (t' - 1)) z1 w1 :=
      HReach.symm ((clusterOf_iff H (hufF H B σ (t' - 1)) w1 z1).mp hCw1)
    obtain ⟨rep, hrep_path⟩ := isHyperpath_of_hReach hrz1
    have hP1' : IsHyperpath H (hufF H B σ t) a z1 (pre ++ [e₁]) := by
      obtain ⟨v0, hpre, he1⟩ := isHyperpath_split hP1
      exact isHyperpath_append hpre ⟨he1.1, he1.2.1, hz1_e1⟩
    have hrep_t : IsHyperpath H (hufF H B σ t) z1 w1 rep :=
      isHyperpath_mono (hufF_mono H B σ (by omega)) hrep_path
    have hQ' : IsHyperpath H (hufF H B σ t) a w1 ((pre ++ [e₁]) ++ rep) :=
      isHyperpath_append hP1' hrep_t
    have hrep_lt : ∀ e ∈ rep, birthTime H B σ t e < t' := by
      intro e he
      have hFe_prev : hufF H B σ (t' - 1) e = true := isHyperpath_all_F hrep_path e he
      have hFe_t : hufF H B σ t e = true := hufF_mono H B σ (by omega) e hFe_prev
      have hspec := birthTime_spec H B σ t e hFe_t
      apply Classical.byContradiction
      intro hge
      have hfalse := hspec.2.2 (t' - 1) (by omega)
      rw [hFe_prev] at hfalse; cases hfalse
    have hmid_all : ∀ e ∈ mid ++ [e₂] ++ suf, birthTime H B σ t e ≤ t := fun e he =>
      (birthTime_spec H B σ t e (isHyperpath_all_F hP2 e he)).1
    have hlt := lexLt_replace H B σ t t' (pre ++ [e₁]) (mid ++ [e₂] ++ suf) [] rep
      hmid_all ⟨e₂, by simp, hp2.1⟩ hrep_lt
    exact hmin ((pre ++ [e₁]) ++ rep) ⟨a, w1, hSa, hWw1, hQ'⟩ (by simpa using hlt)

/-! ### Non-Error Edge Count and Sub-Hypergraph Helpers -/

def nonErrCount {E : Nat} (N EH : Fin E → Bool) : Nat :=
  ((List.finRange E).filter (fun e => EH e && !(N e))).length

theorem nonErrCount_union_le {E : Nat} (N E₁ E₂ : Fin E → Bool) :
    nonErrCount N (fun e => E₁ e || E₂ e) ≤ nonErrCount N E₁ + nonErrCount N E₂ := by
  unfold nonErrCount
  rw [← finSum_filter_eq, ← finSum_filter_eq, ← finSum_filter_eq, ← finSum_add]
  apply finSum_le
  intro e
  cases h1 : E₁ e <;> cases h2 : E₂ e <;> cases h3 : N e <;> simp [h1, h2]

theorem nonErrCount_add_err {E : Nat} (N EH : Fin E → Bool) (e₀ : Fin E) (hN : N e₀ = true) :
    nonErrCount N (fun e => EH e || (e == e₀)) = nonErrCount N EH := by
  unfold nonErrCount
  congr 1
  apply List.filter_congr
  intro e _
  by_cases he : e = e₀
  · subst he; simp [hN]
  · simp [beq_false_of_ne he]

theorem nonErrCount_of_list_le {E : Nat} (N : Fin E → Bool) (Q : List (Fin E)) :
    nonErrCount N (fun e => Q.contains e) ≤ Q.length := by
  unfold nonErrCount
  exact length_subset_le ((List.finRange E).filter (fun e => Q.contains e && !(N e))) Q
    ((List.nodup_finRange E).filter _)
    (fun e he => List.contains_iff_mem.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp he).2).1)

/-- Number of vertices in `A \ U`. -/
def remCount {n : Nat} (A U : Fin n → Bool) : Nat :=
  ((List.finRange n).filter (fun v => A v && !(U v))).length

/-- Vertex-set of a list of hyperedges. -/
def vertsOfList {n E : Nat} (H : FinHypergraph n E) (Q : List (Fin E)) (v : Fin n) : Bool :=
  Q.any (fun e => H.memE v e)

/-! ### Growth Accounting for a Hyperpath `Q` -/

theorem hufG_eq_sum_increments {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (t : Nat) (e : Fin E) :
    hufG H B σ t e = (List.range t).foldl (fun acc t' => acc + (hufG H B σ (t' + 1) e - hufG H B σ t' e)) 0 := by
  induction t with
  | zero => simp [hufG]
  | succ t' ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    have hle := hufG_mono_step H B σ t' e
    omega

theorem hufG_step_diff_le_two {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (t' : Nat) (e : Fin E) :
    hufG H B σ (t' + 1) e - hufG H B σ t' e ≤ 2 := by
  have h2 := hufG_le_two H B σ (t' + 1) e
  omega

theorem hufG_step_diff_le_activeCount {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (t' : Nat) (e : Fin E) :
    hufG H B σ (t' + 1) e - hufG H B σ t' e ≤ activeCrossCount H B σ (hufF H B σ t') e := by
  have hle : hufG H B σ (t' + 1) e ≤ hufG H B σ t' e + activeCrossCount H B σ (hufF H B σ t') e := by
    simp only [hufG, hufStep]
    exact Nat.min_le_right _ _
  omega

/-! ### Theorem 3 (Simultaneous Strong Induction on `t ≥ 0`) -/

/-- Part 1 statement at time `t`. -/
def Part1Stmt {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool) (t : Nat) : Prop :=
  let σ := syndrome H B N
  ∀ (r : Fin n) (W Z : Fin n → Bool),
    (∃ w, W w = true) →
    (∀ v, W v = true → hufC H B σ t r v = true) →
    (∀ v, Z v = true → hufC H B σ t r v = true ∧ B v = false) →
    (∀ e, H.containedIn (hufC H B σ t r) e = true → parityBool ((H.verts e).map Z) = false) →
    parityBool ((List.finRange n).map (fun v => (Z v && !(W v)) && σ v)) = true →
    ∃ (U' : Fin n → Bool) (E' : Fin E → Bool),
      (∀ v, U' v = true → hufC H B σ t r v = true) ∧
      (∀ e, E' e = true → (hufF H B σ t e = true ∨ N e = true) ∧ H.containedIn U' e = true) ∧
      (∃ v, U' v = true ∧ W v = false) ∧
      (∀ v, U' v = true → ∃ w, W w = true ∧ HReach H E' w v) ∧
      nonErrCount N E' ≤ 2 * HCredit H B N t (fun v => U' v && !(W v))

/-- Part 2 statement at time `t`. -/
def Part2Stmt {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool) (t : Nat) : Prop :=
  let σ := syndrome H B N
  ∀ (u : Fin n),
    isActiveVert H B σ (hufF H B σ t) u = true →
    ∃ (U' : Fin n → Bool) (E' : Fin E → Bool),
      U' u = true ∧
      (∀ v, U' v = true → hufC H B σ t u v = true) ∧
      (∀ e, E' e = true → (hufF H B σ t e = true ∨ N e = true) ∧ H.containedIn U' e = true) ∧
      (∀ v, U' v = true → HReach H E' u v) ∧
      nonErrCount N E' + (t + 2) ≤ 2 * HCredit H B N (t + 1) U'

/-- **Chronological Coverage Subroutine**: given Part 1 at `t_prev`, an active cluster `A` at `t_prev`
    intersecting `U`, grows `(U, EH)` strictly inside `A` without increasing `|EH \ N| - 2 H_{t_prev}(U)`
    until `U ∩ A` absorbs `+1` credit at step `t_prev → t_prev + 1`. -/
theorem chronological_coverage {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (t_prev : Nat) (hPart1 : Part1Stmt H B N t_prev)
    (r : Fin n) (hact : isActiveVert H B (syndrome H B N) (hufF H B (syndrome H B N) t_prev) r = true)
    (U : Fin n → Bool) (EH : Fin E → Bool)
    (hmeet : ∃ v, U v = true ∧ hufC H B (syndrome H B N) t_prev r v = true) :
    ∃ (U' : Fin n → Bool) (E' : Fin E → Bool),
      (∀ v, U v = true → U' v = true) ∧
      (∀ v, U' v = true → U v = false → hufC H B (syndrome H B N) t_prev r v = true) ∧
      (∀ e, EH e = true → E' e = true) ∧
      (∀ e, E' e = true → EH e = false →
        (hufF H B (syndrome H B N) t_prev e = true ∨ N e = true) ∧
        H.containedIn (hufC H B (syndrome H B N) t_prev r) e = true ∧
        H.containedIn U' e = true) ∧
      (∀ v, U' v = true → ∃ u₀, U u₀ = true ∧ HReach H E' u₀ v) ∧
      nonErrCount N E' + 2 * HCredit H B N t_prev U + 2 ≤
        nonErrCount N EH + 2 * HCredit H B N (t_prev + 1) U' := by
  let σ := syndrome H B N
  let A := hufC H B σ t_prev r
  -- Induction on remCount A U
  suffices hgen : ∀ (k : Nat) (U : Fin n → Bool) (EH : Fin E → Bool),
      remCount A U = k →
      (∃ v, U v = true ∧ A v = true) →
      ∃ (U' : Fin n → Bool) (E' : Fin E → Bool),
        (∀ v, U v = true → U' v = true) ∧
        (∀ v, U' v = true → U v = false → A v = true) ∧
        (∀ e, EH e = true → E' e = true) ∧
        (∀ e, E' e = true → EH e = false →
          (hufF H B σ t_prev e = true ∨ N e = true) ∧ H.containedIn A e = true ∧ H.containedIn U' e = true) ∧
        (∀ v, U' v = true → ∃ u₀, U u₀ = true ∧ HReach H E' u₀ v) ∧
        nonErrCount N E' + 2 * HCredit H B N t_prev U + 2 ≤
          nonErrCount N EH + 2 * HCredit H B N (t_prev + 1) U' from
    hgen (remCount A U) U EH rfl hmeet
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro U EH hk hmeetU
    -- Case 1: Some e ∈ N crosses A at a vertex v ∈ U ∩ A!
    by_cases hcase1 : ∃ e : Fin E, N e = true ∧ H.crosses A e = true ∧ ∃ v ∈ H.verts e, U v = true ∧ A v = true
    · obtain ⟨e, hNe, hcross, v, hve, hUv, hAv⟩ := hcase1
      have hCeq : hufC H B σ t_prev v = A := (clusterOf_eq_of_mem H (hufF H B σ t_prev) hAv).symm
      have hact_v : isActiveVert H B σ (hufF H B σ t_prev) v = true := by
        simp only [isActiveVert] at hact ⊢
        change decide (¬ IsValidCluster H B σ (hufC H B σ t_prev v)) = true
        rw [hCeq]; exact hact
      have hcross_v : H.crosses (hufC H B σ t_prev v) e = true := by rw [hCeq]; exact hcross
      have hinc := HCredit_coverage_inc H B N t_prev U v e hUv hNe hve hact_v hcross_v
      refine ⟨U, EH, fun _ h => h, fun _ h1 h2 => (by rw [h1] at h2; cases h2),
        fun _ h => h, fun _ h1 h2 => (by rw [h1] at h2; cases h2),
        fun v hUv => ⟨v, hUv, HReach.refl v⟩, by omega⟩
    · -- Case 2: Some e ∈ N is contained in A and crosses U ∩ A!
      let UA (v : Fin n) : Bool := U v && A v
      by_cases hcase2 : ∃ e : Fin E, N e = true ∧ H.containedIn A e = true ∧ H.crosses UA e = true
      · obtain ⟨e, hNe, heA, heCross⟩ := hcase2
        obtain ⟨⟨v_in, hv_in_e, hv_in_UA⟩, ⟨v_out, hv_out_e, hv_out_UA⟩⟩ := (H.crosses_iff UA e).mp heCross
        have hv_out_A : A v_out = true := (H.containedIn_iff A e).mp heA v_out hv_out_e
        have hv_out_nU : U v_out = false := by
          cases h : U v_out
          · rfl
          · simp [UA, h, hv_out_A] at hv_out_UA
        let U1 (v : Fin n) : Bool := U v || H.memE v e
        let E1 (e' : Fin E) : Bool := EH e' || (e' == e)
        have hrem_lt : remCount A U1 < k := by
          rw [← hk]
          unfold remCount
          rw [← finSum_filter_eq, ← finSum_filter_eq]
          apply listSum_lt_of_exists_lt (List.finRange n) _ _
            (fun v _ => by cases hA : A v <;> cases hU : U v <;> cases hm : H.memE v e <;> simp [U1, hU, hm])
            v_out (List.mem_finRange v_out)
          simp [U1, hv_out_A, hv_out_nU, (H.memE_iff v_out e).mpr hv_out_e]
        have hmeet1 : ∃ v, U1 v = true ∧ A v = true := by
          obtain ⟨v, hUv, hAv⟩ := hmeetU
          exact ⟨v, by simp [U1, hUv], hAv⟩
        obtain ⟨U', E', hU1_sub, hU1_new, hE1_sub, hE1_new, hreach1, hcost1⟩ := ih (remCount A U1) hrem_lt U1 E1 rfl hmeet1
        have hHC_mono : HCredit H B N t_prev U ≤ HCredit H B N t_prev U1 :=
          HCredit_mono_set H B N t_prev U U1 (fun v h => by simp [U1, h])
        have hNE_eq : nonErrCount N E1 = nonErrCount N EH := nonErrCount_add_err N EH e hNe
        refine ⟨U', E', fun v h => hU1_sub v (by simp [U1, h]), ?_, fun e' h => hE1_sub e' (by simp [E1, h]), ?_, ?_, by omega⟩
        · intro v hU'v hUnv
          cases hU1v : U1 v
          · exact hU1_new v hU'v hU1v
          · simp [U1, hUnv] at hU1v
            exact (H.containedIn_iff A e).mp heA v ((H.memE_iff v e).mp hU1v)
        · intro e' hE'e' hEHe'
          cases hE1e' : E1 e'
          · exact hE1_new e' hE'e' hE1e'
          · simp [E1, hEHe'] at hE1e'
            subst hE1e'
            refine ⟨Or.inr hNe, heA, (H.containedIn_iff U' e').mpr (fun v hv => hU1_sub v (by simp [U1, (H.memE_iff v e').mpr hv]))⟩
        · intro v hU'v
          obtain ⟨u1, hU1u1, hru1⟩ := hreach1 v hU'v
          cases hUu1 : U u1
          · simp [U1, hUu1] at hU1u1
            have hv_in_U : U v_in = true := (Bool.and_eq_true _ _ |>.mp hv_in_UA).1
            have hE'e : E' e = true := hE1_sub e (by simp [E1])
            exact ⟨v_in, hv_in_U, HReach.trans (HReach.step (HReach.refl v_in) hE'e hv_in_e ((H.memE_iff u1 e).mp hU1u1)) hru1⟩
          · exact ⟨u1, hUu1, hru1⟩
      · -- Case 3: No error edge crosses UA! Use dual witness + Part 1 at t_prev!
        have hinvA : ¬ IsValidCluster H B σ A := by
          simp only [isActiveVert, decide_eq_true_eq] at hact; exact hact
        obtain ⟨Z, hZ_sub, hZ_orth, hZ_odd⟩ := exists_dual_witness_of_not_valid H B σ A hinvA
        have hclosed_UA : ∀ e, N e = true → H.crosses UA e = false := by
          intro e hNe
          cases hc : H.crosses UA e
          · rfl
          · exfalso
            cases heA : H.containedIn A e
            · -- e touches UA ⊆ A and is not contained in A => crosses A at some v ∈ U ∩ A (Case 1!)
              obtain ⟨⟨v, hve, hvUA⟩, _⟩ := (H.crosses_iff UA e).mp hc
              have hvU : U v = true := (Bool.and_eq_true _ _ |>.mp hvUA).1
              have hvA : A v = true := (Bool.and_eq_true _ _ |>.mp hvUA).2
              have htA : H.touches A e = true := (H.touches_iff A e).mpr ⟨v, hve, hvA⟩
              have hcrA : H.crosses A e = true := by simp [FinHypergraph.crosses, htA, heA]
              exact hcase1 ⟨e, hNe, hcrA, v, hve, hvU, hvA⟩
            · exact hcase2 ⟨e, hNe, heA, hc⟩
        have hzero_UA := dual_parity_zero_on_error_closed H B N A UA Z
          (fun v hv => (Bool.and_eq_true _ _ |>.mp hv).2) hZ_sub hZ_orth hclosed_UA
        -- Hence |(Z \ UA) ∩ σ| = true!
        have hodd_rem : parityBool ((List.finRange n).map (fun v => (Z v && !(UA v)) && σ v)) = true := by
          have hsplit : (List.finRange n).map (fun v => Z v && σ v) =
              (List.finRange n).map (fun v => xor ((Z v && UA v) && σ v) ((Z v && !(UA v)) && σ v)) := by
            apply List.map_congr_left
            intro v _
            cases Z v <;> cases UA v <;> cases σ v <;> rfl
          rw [hsplit, parityBool_map_xor, hzero_UA, Bool.false_xor] at hZ_odd
          exact hZ_odd
        -- Apply Part 1 at t_prev to (r, UA, Z)!
        have hUA_ne : ∃ w, UA w = true := by
          obtain ⟨v, hUv, hAv⟩ := hmeetU
          exact ⟨v, by simp [UA, hUv, hAv]⟩
        obtain ⟨U_A, E_A, hUA_sub, hEA_valid, ⟨v_new, hv_new_in, hv_new_nUA⟩, hUA_reach, hcost_A⟩ :=
          hPart1 r UA Z hUA_ne (fun v hv => (Bool.and_eq_true _ _ |>.mp hv).2) hZ_sub hZ_orth hodd_rem
        have hv_new_A : A v_new = true := hUA_sub v_new hv_new_in
        have hv_new_nU : U v_new = false := by
          cases h : U v_new
          · rfl
          · simp [UA, h, hv_new_A] at hv_new_nUA
        let U1 (v : Fin n) : Bool := U v || U_A v
        let E1 (e : Fin E) : Bool := EH e || E_A e
        have hrem_lt : remCount A U1 < k := by
          rw [← hk]
          unfold remCount
          rw [← finSum_filter_eq, ← finSum_filter_eq]
          apply listSum_lt_of_exists_lt (List.finRange n) _ _
            (fun v _ => by cases hA : A v <;> cases hU : U v <;> cases hUA : U_A v <;> simp [U1, hU, hUA])
            v_new (List.mem_finRange v_new)
          simp [U1, hv_new_A, hv_new_nU, hv_new_in]
        have hmeet1 : ∃ v, U1 v = true ∧ A v = true := by
          obtain ⟨v, hUv, hAv⟩ := hmeetU
          exact ⟨v, by simp [U1, hUv], hAv⟩
        obtain ⟨U', E', hU1_sub, hU1_new, hE1_sub, hE1_new, hreach1, hcost1⟩ := ih (remCount A U1) hrem_lt U1 E1 rfl hmeet1
        -- Key additivity: U1 = U ⊔ (U_A \ UA) since U_A ⊆ A!
        have hU1_eq : U1 = fun v => U v || (U_A v && !(UA v)) := by
          funext v
          cases hUv : U v <;> cases hUAv : U_A v
          · simp [U1, hUv, hUAv]
          · have hAv : A v = true := hUA_sub v hUAv
            simp [U1, UA, hUv, hUAv, hAv]
          · simp [U1, hUv, hUAv]
          · simp [U1, hUv, hUAv]
        have hdisj_U : ∀ v, ¬ (U v = true ∧ (U_A v && !(UA v)) = true) := by
          intro v ⟨hUv, h2⟩
          have hUAv : U_A v = true := (Bool.and_eq_true _ _ |>.mp h2).1
          have hAv : A v = true := hUA_sub v hUAv
          simp [UA, hUv, hAv] at h2
        have hHC_eq : HCredit H B N t_prev U1 = HCredit H B N t_prev U + HCredit H B N t_prev (fun v => U_A v && !(UA v)) := by
          rw [hU1_eq]; exact HCredit_add_disjoint H B N t_prev U _ hdisj_U
        have hNE_le : nonErrCount N E1 ≤ nonErrCount N EH + nonErrCount N E_A := nonErrCount_union_le N EH E_A
        refine ⟨U', E', fun v h => hU1_sub v (by simp [U1, h]), ?_, fun e h => hE1_sub e (by simp [E1, h]), ?_, ?_, by omega⟩
        · intro v hU'v hUnv
          cases hU1v : U1 v
          · exact hU1_new v hU'v hU1v
          · simp [U1, hUnv] at hU1v
            exact hUA_sub v hU1v
        · intro e hE'e hEHe
          cases hE1e : E1 e
          · exact hE1_new e hE'e hE1e
          · simp [E1, hEHe] at hE1e
            obtain ⟨hFN, hcont⟩ := hEA_valid e hE1e
            refine ⟨hFN, (H.containedIn_iff A e).mpr (fun v hv => hUA_sub v ((H.containedIn_iff U_A e).mp hcont v hv)),
              (H.containedIn_iff U' e).mpr (fun v hv => hU1_sub v (by simp [U1, (H.containedIn_iff U_A e).mp hcont v hv]))⟩
        · intro v hU'v
          obtain ⟨u1, hU1u1, hru1⟩ := hreach1 v hU'v
          cases hUu1 : U u1
          · simp [U1, hUu1] at hU1u1
            obtain ⟨w, hwUA, hrw⟩ := hUA_reach u1 hU1u1
            have hwU : U w = true := (Bool.and_eq_true _ _ |>.mp hwUA).1
            have hrw' : HReach H E' w u1 := HReach.mono (fun e he => hE1_sub e (by simp [E1, he])) hrw
            exact ⟨w, hwU, HReach.trans hrw' hru1⟩
          · exact ⟨u1, hUu1, hru1⟩

/-- Sweep chronological coverage over a list `rs` of pairwise-distinct active cluster representatives
    at round `t_prev`. Returns `(U', E')` extending `U` strictly inside `⋃_{r ∈ rs} C(r)` such that
    `nonErrCount N E' + 2 * HCredit t_prev U + 2 * rs.length ≤ 2 * HCredit (t_prev + 1) U'`. -/
theorem sweep_clusters_one_round {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (t_prev : Nat) (hPart1 : Part1Stmt H B N t_prev)
    (U : Fin n → Bool)
    (rs : List (Fin n)) (hnd : rs.Nodup)
    (hreps : ∀ r ∈ rs, isClusterRep H (hufF H B (syndrome H B N) t_prev) r = true ∧
      isActiveVert H B (syndrome H B N) (hufF H B (syndrome H B N) t_prev) r = true ∧
      ∃ v, U v = true ∧ hufC H B (syndrome H B N) t_prev r v = true) :
    ∃ (U' : Fin n → Bool) (E' : Fin E → Bool),
      (∀ v, U v = true → U' v = true) ∧
      (∀ v, U' v = true → U v = false → ∃ r ∈ rs, hufC H B (syndrome H B N) t_prev r v = true) ∧
      (∀ e, E' e = true →
        (hufF H B (syndrome H B N) t_prev e = true ∨ N e = true) ∧
        (∃ r ∈ rs, H.containedIn (hufC H B (syndrome H B N) t_prev r) e = true) ∧
        H.containedIn U' e = true) ∧
      (∀ v, U' v = true → ∃ u₀, U u₀ = true ∧ HReach H E' u₀ v) ∧
      nonErrCount N E' + 2 * HCredit H B N t_prev U + 2 * rs.length ≤
        2 * HCredit H B N (t_prev + 1) U' := by
  let σ := syndrome H B N
  induction rs generalizing U with
  | nil =>
    have h0 : nonErrCount N (fun _ => false) = 0 := by
      unfold nonErrCount; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e _; simp
    have hmono := HCredit_mono_time H B N (Nat.le_add_right t_prev 1) U
    refine ⟨U, fun _ => false, fun _ h => h, fun _ h1 h2 => (by rw [h1] at h2; cases h2),
      fun _ h => Bool.noConfusion h, fun v hv => ⟨v, hv, HReach.refl v⟩, by rw [h0, List.length_nil]; omega⟩
  | cons r0 rt ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hr0_rep, hr0_act, hr0_meet⟩ := hreps r0 (by simp)
    let A0 := hufC H B σ t_prev r0
    let UA0 (v : Fin n) : Bool := U v && A0 v
    let UnA0 (v : Fin n) : Bool := U v && !(A0 v)
    have hdisj_A0_rt : ∀ r ∈ rt, ∀ v, ¬ (A0 v = true ∧ hufC H B σ t_prev r v = true) := by
      intro r hr v ⟨hv0, hvr⟩
      have heq : hufC H B σ t_prev r0 = hufC H B σ t_prev r := by
        rcases clusterOf_disjoint_or_eq H (hufF H B σ t_prev) r0 r with heq | hdisj
        · exact heq
        · exact False.elim (hdisj v ⟨hv0, hvr⟩)
      have hr0r : r0 = r := clusterRep_unique H (hufF H B σ t_prev) hr0_rep (hreps r (by simp [hr])).1 heq
      exact hnd.1 (hr0r ▸ hr)
    -- Run chronological_coverage on (UA0, empty) inside A0
    have hmeet0 : ∃ v, UA0 v = true ∧ A0 v = true := by
      obtain ⟨v, hUv, hAv⟩ := hr0_meet
      change A0 v = true at hAv
      exact ⟨v, by simp [UA0, hUv, hAv], hAv⟩
    obtain ⟨U1, E1, hU1_sub, hU1_new, _, hE1_new, hreach1, hcost1⟩ :=
      chronological_coverage H B N t_prev hPart1 r0 hr0_act UA0 (fun _ => false) hmeet0
    have h0_ne : nonErrCount N (fun _ => false) = 0 := by
      unfold nonErrCount; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e _; simp
    rw [h0_ne] at hcost1
    have hU1_in_A0 : ∀ v, U1 v = true → A0 v = true := by
      intro v hU1v
      cases hUA0v : UA0 v
      · exact hU1_new v hU1v hUA0v
      · exact (Bool.and_eq_true _ _ |>.mp hUA0v).2
    -- Run ih on (UnA0, rt)
    have hrt_reps : ∀ r ∈ rt, isClusterRep H (hufF H B σ t_prev) r = true ∧
        isActiveVert H B σ (hufF H B σ t_prev) r = true ∧
        ∃ v, UnA0 v = true ∧ hufC H B σ t_prev r v = true := by
      intro r hr
      obtain ⟨h1, h2, v, hUv, hrv⟩ := hreps r (by simp [hr])
      have hnv : A0 v = false := by
        cases h : A0 v
        · rfl
        · exact False.elim (hdisj_A0_rt r hr v ⟨h, hrv⟩)
      exact ⟨h1, h2, v, by simp [UnA0, hUv, hnv], hrv⟩
    obtain ⟨Ut, Et, hUt_sub, hUt_new, hEt_valid, hreacht, hcostt⟩ := ih UnA0 hnd.2 hrt_reps
    have hUt_out_A0 : ∀ v, Ut v = true → A0 v = false := by
      intro v hUtv
      cases hUn : UnA0 v
      · obtain ⟨r, hr, hrv⟩ := hUt_new v hUtv hUn
        cases h : A0 v
        · rfl
        · exact False.elim (hdisj_A0_rt r hr v ⟨h, hrv⟩)
      · have := (Bool.and_eq_true _ _ |>.mp hUn).2
        simpa using this
    let U' (v : Fin n) : Bool := U1 v || Ut v
    let E' (e : Fin E) : Bool := E1 e || Et e
    have hdisj_U1_Ut : ∀ v, ¬ (U1 v = true ∧ Ut v = true) := by
      intro v ⟨h1, h2⟩
      have ha1 := hU1_in_A0 v h1
      have ha2 := hUt_out_A0 v h2
      rw [ha1] at ha2; cases ha2
    have hU_eq : U = fun v => UA0 v || UnA0 v := by
      funext v; simp only [UA0, UnA0]; cases U v <;> cases A0 v <;> rfl
    have hHC_U : HCredit H B N t_prev U = HCredit H B N t_prev UA0 + HCredit H B N t_prev UnA0 := by
      have h1 := HCredit_add_disjoint H B N t_prev UA0 UnA0 (fun v ⟨h1, h2⟩ => by
        simp only [UA0, UnA0] at h1 h2; cases hA : A0 v <;> simp [hA] at h1 h2)
      rwa [← hU_eq] at h1
    have hHC_U' : HCredit H B N (t_prev + 1) U' = HCredit H B N (t_prev + 1) U1 + HCredit H B N (t_prev + 1) Ut :=
      HCredit_add_disjoint H B N (t_prev + 1) U1 Ut hdisj_U1_Ut
    have hNE_le : nonErrCount N E' ≤ nonErrCount N E1 + nonErrCount N Et := nonErrCount_union_le N E1 Et
    refine ⟨U', E', ?_, ?_, ?_, ?_, by rw [hHC_U, hHC_U', List.length_cons]; omega⟩
    · intro v hUv
      cases hAv : A0 v
      · simp [U', hUt_sub v (by simp [UnA0, hUv, hAv])]
      · simp [U', hU1_sub v (by simp [UA0, hUv, hAv])]
    · intro v hU'v hUnv
      rcases Bool.or_eq_true _ _ |>.mp hU'v with h1 | h2
      · exact ⟨r0, by simp, hU1_in_A0 v h1⟩
      · have hUn : UnA0 v = false := by simp [UnA0, hUnv]
        obtain ⟨r, hr, hrv⟩ := hUt_new v h2 hUn
        exact ⟨r, by simp [hr], hrv⟩
    · intro e hE'e
      rcases Bool.or_eq_true _ _ |>.mp hE'e with h1 | h2
      · obtain ⟨hFN, hA0, hcont1⟩ := hE1_new e h1 rfl
        refine ⟨hFN, ⟨r0, by simp, hA0⟩, (H.containedIn_iff U' e).mpr (fun v hv => by simp [U', (H.containedIn_iff U1 e).mp hcont1 v hv])⟩
      · obtain ⟨hFN, ⟨r, hr, hcr⟩, hcontt⟩ := hEt_valid e h2
        refine ⟨hFN, ⟨r, by simp [hr], hcr⟩, (H.containedIn_iff U' e).mpr (fun v hv => by simp [U', (H.containedIn_iff Ut e).mp hcontt v hv])⟩
    · intro v hU'v
      rcases Bool.or_eq_true _ _ |>.mp hU'v with h1 | h2
      · obtain ⟨u0, hu0, hr1⟩ := hreach1 v h1
        exact ⟨u0, (Bool.and_eq_true _ _ |>.mp hu0).1, HReach.mono (fun e he => by simp [E', he]) hr1⟩
      · obtain ⟨u0, hu0, hrt⟩ := hreacht v h2
        exact ⟨u0, (Bool.and_eq_true _ _ |>.mp hu0).1, HReach.mono (fun e he => by simp [E', he]) hrt⟩

/-- Multi-round chronological sweep over `t' = 0, ..., t_end - 1` on a chosen subset of active clusters
    `allowed t' r` at each round `t'`. Returns `(U', E')` extending `U₀` such that:
    `nonErrCount N E' + 2 * HCredit 0 U₀ + 2 * totalClusters ≤ 2 * HCredit t_end U'`. -/
theorem sweep_clusters_multi_round {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (t_end : Nat) (hPart1_lt : ∀ t' < t_end, Part1Stmt H B N t')
    (U₀ : Fin n → Bool)
    (allowed : Nat → Fin n → Bool)
    (hallowed_spec : ∀ t' < t_end, ∀ r, allowed t' r = true →
      isClusterRep H (hufF H B (syndrome H B N) t') r = true ∧
      isActiveVert H B (syndrome H B N) (hufF H B (syndrome H B N) t') r = true ∧
      ∃ v, U₀ v = true ∧ hufC H B (syndrome H B N) t' r v = true) :
    ∃ (U' : Fin n → Bool) (E' : Fin E → Bool),
      (∀ v, U₀ v = true → U' v = true) ∧
      (∀ v, U' v = true → U₀ v = false → ∃ t' < t_end, ∃ r, allowed t' r = true ∧ hufC H B (syndrome H B N) t' r v = true) ∧
      (∀ e, E' e = true →
        (hufF H B (syndrome H B N) t_end e = true ∨ N e = true) ∧
        H.containedIn U' e = true) ∧
      (∀ v, U' v = true → ∃ u₀, U₀ u₀ = true ∧ HReach H E' u₀ v) ∧
      nonErrCount N E' + 2 * (List.range t_end).foldl (fun acc t' => acc + ((List.finRange n).filter (allowed t')).length) 0 ≤
        2 * HCredit H B N t_end U' := by
  let σ := syndrome H B N
  induction t_end with
  | zero =>
    have h0 : nonErrCount N (fun _ => false) = 0 := by
      unfold nonErrCount; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e _; simp
    refine ⟨U₀, fun _ => false, fun _ h => h, fun _ h1 h2 => (by rw [h1] at h2; cases h2),
      fun _ h => Bool.noConfusion h, fun v hv => ⟨v, hv, HReach.refl v⟩, by rw [h0]; simp⟩
  | succ k ih =>
    obtain ⟨Uk, Ek, hUk_sub, hUk_new, hEk_valid, hreachk, hcostk⟩ :=
      ih (fun t' ht' => hPart1_lt t' (by omega)) (fun t' ht' => hallowed_spec t' (by omega))
    let rs := (List.finRange n).filter (allowed k)
    have hrs_nd : rs.Nodup := (List.nodup_finRange n).filter _
    have hrs_reps : ∀ r ∈ rs, isClusterRep H (hufF H B σ k) r = true ∧
        isActiveVert H B σ (hufF H B σ k) r = true ∧
        ∃ v, Uk v = true ∧ hufC H B σ k r v = true := by
      intro r hr
      have ha : allowed k r = true := (List.mem_filter.mp hr).2
      obtain ⟨h1, h2, v, hv0, hrv⟩ := hallowed_spec k (by omega) r ha
      exact ⟨h1, h2, v, hUk_sub v hv0, hrv⟩
    obtain ⟨U', E_step, hU'_sub, hU'_new, hEs_valid, hreachs, hcosts⟩ :=
      sweep_clusters_one_round H B N k (hPart1_lt k (by omega)) Uk rs hrs_nd hrs_reps
    let E' (e : Fin E) : Bool := Ek e || E_step e
    have hNE_le : nonErrCount N E' ≤ nonErrCount N Ek + nonErrCount N E_step := nonErrCount_union_le N Ek E_step
    refine ⟨U', E', fun v hv => hU'_sub v (hUk_sub v hv), ?_, ?_, ?_, ?_⟩
    · intro v hU'v hU0v
      cases hUkv : Uk v
      · obtain ⟨r, hr, hrv⟩ := hU'_new v hU'v hUkv
        exact ⟨k, by omega, r, (List.mem_filter.mp hr).2, hrv⟩
      · obtain ⟨t', ht', r, har, hrv⟩ := hUk_new v hUkv hU0v
        exact ⟨t', by omega, r, har, hrv⟩
    · intro e hE'e
      rcases Bool.or_eq_true _ _ |>.mp hE'e with h1 | h2
      · obtain ⟨hFN, hcont⟩ := hEk_valid e h1
        refine ⟨hFN.elim (fun hf => Or.inl (hufF_mono H B σ (Nat.le_succ k) e hf)) Or.inr,
          (H.containedIn_iff U' e).mpr (fun v hv => hU'_sub v ((H.containedIn_iff Uk e).mp hcont v hv))⟩
      · obtain ⟨hFN, _, hcont⟩ := hEs_valid e h2
        exact ⟨hFN.elim (fun hf => Or.inl (hufF_mono H B σ (Nat.le_succ k) e hf)) Or.inr, hcont⟩
    · intro v hU'v
      obtain ⟨u1, hUku1, hrs⟩ := hreachs v hU'v
      obtain ⟨u0, hU0u0, hrk⟩ := hreachk u1 hUku1
      exact ⟨u0, hU0u0, HReach.trans (HReach.mono (fun e he => by simp [E', he]) hrk)
        (HReach.mono (fun e he => by simp [E', he]) hrs)⟩
    · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change nonErrCount N E' + 2 * ((List.range k).foldl (fun acc t' => acc + ((List.finRange n).filter (allowed t')).length) 0 + rs.length) ≤
        2 * HCredit H B N (k + 1) U'
      omega

/-! ### Helper: Growth Accounting Along a Hyperpath `Q` -/

/-- For a list `Q` of hyperedges all in `F_{t_end}`, `2 * Q.length ≤ ∑_{t' < t_end} ∑_{e ∈ Q} Δg_{t'}(e)`
    (in fact equality if `Q` has no duplicates, or `≤` in general since each `e ∈ Q` has `g_{t_end}(e) = 2`). -/
theorem path_growth_lower_bound {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (t_end : Nat) (Q : List (Fin E)) (hQ_in : ∀ e ∈ Q, hufF H B σ t_end e = true) :
    2 * Q.length ≤ (List.range t_end).foldl (fun acc t' =>
      acc + Q.foldl (fun acc' e => acc' + (hufG H B σ (t' + 1) e - hufG H B σ t' e)) 0) 0 := by
  rw [listSum_swap]
  have hper : ∀ e ∈ Q, 2 ≤ (List.range t_end).foldl (fun acc t' => acc + (hufG H B σ (t' + 1) e - hufG H B σ t' e)) 0 := by
    intro e he
    rw [← hufG_eq_sum_increments]
    have hFe := hQ_in e he
    simp only [hufF, grownOf, decide_eq_true_eq] at hFe
    exact hFe
  have hle := listSum_le Q (fun _ => 2) _ hper
  rw [listSum_const] at hle
  omega

/-- Double-counting active cluster crossings on `Q` at a single round `t'`:
    `∑_{e ∈ Q} |{r : allowed r ∧ e crosses C(r)}| = ∑_{r : allowed r} |{e ∈ Q : e crosses C(r)}|`. -/
theorem sum_crossings_swap {n E : Nat} (H : FinHypergraph n E) (B σ : Fin n → Bool)
    (t' : Nat) (Q : List (Fin E)) (allowed : Fin n → Bool) :
    Q.foldl (fun acc e => acc + ((List.finRange n).filter (fun r => allowed r && H.crosses (hufC H B σ t' r) e)).length) 0 =
    ((List.finRange n).filter allowed).foldl (fun acc r => acc + (Q.filter (fun e => H.crosses (hufC H B σ t' r) e)).length) 0 := by
  have h1 : Q.foldl (fun acc e => acc + ((List.finRange n).filter (fun r => allowed r && H.crosses (hufC H B σ t' r) e)).length) 0 =
      Q.foldl (fun acc e => acc + (List.finRange n).foldl (fun acc' r => acc' + if allowed r && H.crosses (hufC H B σ t' r) e then 1 else 0) 0) 0 := by
    congr 1; funext acc e; rw [listSum_filter_one]
  rw [h1, listSum_swap]
  have h2 : ∀ (xs : List (Fin n)),
      xs.foldl (fun acc r => acc + Q.foldl (fun acc' e => acc' + if allowed r && H.crosses (hufC H B σ t' r) e then 1 else 0) 0) 0 =
      (xs.filter allowed).foldl (fun acc r => acc + (Q.filter (fun e => H.crosses (hufC H B σ t' r) e)).length) 0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons r tl ih =>
      rw [listSum_cons, ih]
      cases har : allowed r
      · simp only [List.filter_cons, har, Bool.false_eq_true, ite_false]
        have hz : Q.foldl (fun acc' e => acc' + if false && H.crosses (hufC H B σ t' r) e then 1 else 0) 0 = 0 := by
          have : Q.foldl (fun acc' _ => acc' + 0) 0 = 0 := by rw [listSum_const]; simp
          simpa using this
        omega
      · simp only [List.filter_cons, har, ite_true, listSum_cons, Bool.true_and, listSum_filter_one]
  exact h2 (List.finRange n)

/-- Parity sum over a partition of vertices into clusters of `F_t`:
    if `f` is supported on `S` (a union of clusters of `F_t`) and `parityBool (finRange.map f) = true`,
    then there is a cluster rep `r` with `S r = true` and `parityBool (finRange.map (fun v => hufC t r v && f v)) = true`. -/
theorem exists_odd_cluster_rep {n E : Nat} (H : FinHypergraph n E) (F : Fin E → Bool)
    (f : Fin n → Bool) (hodd : parityBool ((List.finRange n).map f) = true) :
    ∃ r : Fin n, isClusterRep H F r = true ∧
      parityBool ((List.finRange n).map (fun v => clusterOf H F r v && f v)) = true := by
  -- Every v ∈ Fin n belongs to a UNIQUE cluster rep r!
  have hpart : ∀ v : Fin n,
      parityBool ((List.finRange n).map (fun r => if isClusterRep H F r then clusterOf H F r v && f v else false)) = f v := by
    intro v
    obtain ⟨r0, hr0_rep, hr0_eq⟩ := exists_unique_clusterRep H F v
    have hcongr : (List.finRange n).map (fun r => if isClusterRep H F r then clusterOf H F r v && f v else false) =
        (List.finRange n).map (fun r => (r == r0) && f v) := by
      apply List.map_congr_left
      intro r _
      by_cases hrr0 : r = r0
      · subst hrr0
        have hv : clusterOf H F r v = true := by rw [hr0_eq]; exact clusterOf_self H F v
        simp [hr0_rep, hv]
      · have hbeq : (r == r0) = false := beq_false_of_ne hrr0
        simp only [hbeq, Bool.false_and]
        cases hr_rep : isClusterRep H F r
        · rfl
        · simp only [ite_true]
          cases hrv : clusterOf H F r v
          · rfl
          · exfalso
            have heq1 : clusterOf H F r = clusterOf H F v := clusterOf_eq_of_mem H F hrv
            have heq2 : clusterOf H F r = clusterOf H F r0 := heq1.trans hr0_eq.symm
            exact hrr0 (clusterRep_unique H F hr_rep hr0_rep heq2)
    rw [hcongr]
    exact parityBool_map_and_single (fun _ => f v) r0
  have hsum_eq : parityBool ((List.finRange n).map (fun r =>
      if isClusterRep H F r then parityBool ((List.finRange n).map (fun v => clusterOf H F r v && f v)) else false)) = true := by
    have h1 : (List.finRange n).map (fun r =>
        if isClusterRep H F r then parityBool ((List.finRange n).map (fun v => clusterOf H F r v && f v)) else false) =
        (List.finRange n).map (fun r =>
          parityBool ((List.finRange n).map (fun v => if isClusterRep H F r then clusterOf H F r v && f v else false))) := by
      apply List.map_congr_left
      intro r _
      cases isClusterRep H F r
      · symm; exact parityBool_all_false _ (fun x hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl)
      · rfl
    rw [h1, parityBool_swap]
    have h2 : (List.finRange n).map (fun v =>
        parityBool ((List.finRange n).map (fun r => if isClusterRep H F r then clusterOf H F r v && f v else false))) =
        (List.finRange n).map f := by
      apply List.map_congr_left; intro v _; exact hpart v
    rw [h2]; exact hodd
  -- A list with parityBool = true must contain a true element!
  apply Classical.byContradiction
  intro hno
  have hall_f : ∀ x ∈ (List.finRange n).map (fun r =>
      if isClusterRep H F r then parityBool ((List.finRange n).map (fun v => clusterOf H F r v && f v)) else false), x = false := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    cases hr : isClusterRep H F r
    · rfl
    · simp only [ite_true]
      cases hp : parityBool ((List.finRange n).map (fun v => clusterOf H F r v && f v))
      · rfl
      · exact False.elim (hno ⟨r, hr, hp⟩)
  rw [parityBool_all_false _ hall_f] at hsum_eq
  cases hsum_eq

/-! ### Part 1 Step and Part 2 Step of Master Strong Induction -/

theorem part1_step {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (t : Nat)
    (hP1_lt : ∀ t' < t, Part1Stmt H B N t')
    (hP2_lt : ∀ t' < t, Part2Stmt H B N t') :
    Part1Stmt H B N t := by
  let σ := syndrome H B N
  intro r W Z hW_ne hW_sub hZ_sub hZ_orth hZ_odd
  let C := hufC H B σ t r
  let KW (τ : Nat) (v : Fin n) : Bool := (List.finRange n).any (fun w => W w && hufC H B σ τ w v)
  have hKW_mono : ∀ {τ₁ τ₂ : Nat}, τ₁ ≤ τ₂ → ∀ v, KW τ₁ v = true → KW τ₂ v = true := by
    intro τ₁ τ₂ hle v hv
    simp only [KW, List.any_eq_true, Bool.and_eq_true] at hv ⊢
    obtain ⟨w, hw_mem, hWw, hCw⟩ := hv
    exact ⟨w, hw_mem, hWw, hufC_mono H B σ hle w v hCw⟩
  have hK0_parity : parityBool ((List.finRange n).map (fun v => (Z v && (KW 0 v && !(W v))) && σ v)) = false := by
    apply parityBool_all_false
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
    cases hWv : W v
    · have hKW0 : KW 0 v = false := by
        cases h : KW 0 v
        · rfl
        · exfalso
          simp only [KW, List.any_eq_true, Bool.and_eq_true] at h
          obtain ⟨w, _, hWw, hCw⟩ := h
          have hr0 : HReach H (hufF H B σ 0) w v := (clusterOf_iff H (hufF H B σ 0) w v).mp hCw
          have hweqv : w = v := by
            induction hr0 with
            | refl => rfl
            | step _ hFe _ _ _ => simp [hufF, grownOf, hufG] at hFe
          rw [hweqv] at hWw; rw [hWw] at hWv; cases hWv
      simp [hKW0]
    · simp
  have hKt_eq_C : ∀ v, C v = true → KW t v = true := by
    intro v hCv
    obtain ⟨w0, hWw0⟩ := hW_ne
    have hCw0 : C w0 = true := hW_sub w0 hWw0
    have heq : hufC H B σ t w0 = C := (clusterOf_eq_of_mem H (hufF H B σ t) hCw0).symm
    simp only [KW, List.any_eq_true, Bool.and_eq_true]
    exact ⟨w0, List.mem_finRange w0, hWw0, by rw [heq]; exact hCv⟩
  have hKt_parity : parityBool ((List.finRange n).map (fun v => (Z v && (KW t v && !(W v))) && σ v)) = true := by
    have hcongr : (List.finRange n).map (fun v => (Z v && (KW t v && !(W v))) && σ v) =
        (List.finRange n).map (fun v => (Z v && !(W v)) && σ v) := by
      apply List.map_congr_left
      intro v _
      cases hZv : Z v
      · simp
      · have hCv : C v = true := (hZ_sub v hZv).1
        simp [hKt_eq_C v hCv]
    rw [hcongr]; exact hZ_odd
  -- Find a parity flip step t2 ∈ {1, ..., t}: parity at t2-1 is false, parity at t2 is true!
  have hflip : ∀ k : Nat,
      parityBool ((List.finRange n).map (fun v => (Z v && (KW 0 v && !(W v))) && σ v)) = false →
      parityBool ((List.finRange n).map (fun v => (Z v && (KW k v && !(W v))) && σ v)) = true →
      ∃ t2, 1 ≤ t2 ∧ t2 ≤ k ∧
        parityBool ((List.finRange n).map (fun v => (Z v && (KW (t2 - 1) v && !(W v))) && σ v)) = false ∧
        parityBool ((List.finRange n).map (fun v => (Z v && (KW t2 v && !(W v))) && σ v)) = true := by
    intro k
    induction k with
    | zero => intro h0 h1; rw [h0] at h1; cases h1
    | succ k' ih =>
      intro h0 h1
      cases hk' : parityBool ((List.finRange n).map (fun v => (Z v && (KW k' v && !(W v))) && σ v))
      · exact ⟨k' + 1, by omega, by omega, by simpa using hk', h1⟩
      · obtain ⟨t2, h1', h2', hf, ht'⟩ := ih h0 hk'
        exact ⟨t2, h1', by omega, hf, ht'⟩
  obtain ⟨t2, ht2_ge1, ht2_le, hpar_prev, hpar_cur⟩ := hflip t hK0_parity hKt_parity
  -- Therefore parity on Z ∩ (KW t2 \ KW (t2 - 1)) is true!
  let diffK (v : Fin n) : Bool := KW t2 v && !(KW (t2 - 1) v)
  have hdiff_odd : parityBool ((List.finRange n).map (fun v => (Z v && diffK v) && σ v)) = true := by
    have hxor : (List.finRange n).map (fun v => (Z v && diffK v) && σ v) =
        (List.finRange n).map (fun v => xor ((Z v && (KW t2 v && !(W v))) && σ v)
                                            ((Z v && (KW (t2 - 1) v && !(W v))) && σ v)) := by
      apply List.map_congr_left
      intro v _
      cases hWv : W v
      · cases hK1 : KW (t2 - 1) v
        · simp [diffK, hK1]
        · have hK2 : KW t2 v = true := hKW_mono (by omega) v hK1
          cases Z v <;> cases σ v <;> simp [diffK, hK1, hK2]
      · have hK1 : KW (t2 - 1) v = true := by
          simp only [KW, List.any_eq_true, Bool.and_eq_true]
          exact ⟨v, List.mem_finRange v, hWv, clusterOf_self H _ v⟩
        simp [diffK, hK1]
    rw [hxor, parityBool_map_xor, hpar_cur, hpar_prev]; rfl
  -- Partition into clusters of F_{t2 - 1}: some cluster S* = hufC (t2 - 1) r* has odd parity!
  obtain ⟨rS, hrS_rep, hrS_odd⟩ := exists_odd_cluster_rep H (hufF H B σ (t2 - 1))
    (fun v => (Z v && diffK v) && σ v) hdiff_odd
  let Sstar := hufC H B σ (t2 - 1) rS
  -- Find a witness vertex v0 ∈ S* with Z v0 && diffK v0 && σ v0 = true
  have hv0_ex : ∃ v0, Sstar v0 = true ∧ Z v0 = true ∧ diffK v0 = true := by
    apply Classical.byContradiction
    intro hno
    have hf := parityBool_all_false ((List.finRange n).map (fun v => Sstar v && ((Z v && diffK v) && σ v))) (fun x hx => by
      rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
      cases h1 : Sstar v <;> cases h2 : Z v <;> cases h3 : diffK v <;> simp [h1, h2, h3]
      exact False.elim (hno ⟨v, h1, h2, h3⟩))
    change parityBool ((List.finRange n).map (fun v => Sstar v && ((Z v && diffK v) && σ v))) = true at hrS_odd
    rw [hf] at hrS_odd; cases hrS_odd
  obtain ⟨v0, hv0_S, hv0_Z, hv0_diff⟩ := hv0_ex
  have hv0_K2 : KW t2 v0 = true := (Bool.and_eq_true _ _ |>.mp hv0_diff).1
  have hv0_nK1 : KW (t2 - 1) v0 = false := by
    have := (Bool.and_eq_true _ _ |>.mp hv0_diff).2; simpa using this
  -- Every vertex of S* is in KW t2 and NOT in KW (t2 - 1), and in C!
  have hS_in_K2 : ∀ v, Sstar v = true → KW t2 v = true := by
    intro v hSv
    simp only [KW, List.any_eq_true, Bool.and_eq_true] at hv0_K2 ⊢
    obtain ⟨w, hw_mem, hWw, hCw⟩ := hv0_K2
    have hr_v0v : HReach H (hufF H B σ t2) v0 v :=
      HReach.mono (hufF_mono H B σ (by omega))
        (HReach.trans (HReach.symm ((clusterOf_iff H _ rS v0).mp hv0_S)) ((clusterOf_iff H _ rS v).mp hSv))
    exact ⟨w, hw_mem, hWw, (clusterOf_iff H _ w v).mpr (HReach.trans ((clusterOf_iff H _ w v0).mp hCw) hr_v0v)⟩
  have hS_disj_K1 : ∀ v, Sstar v = true → KW (t2 - 1) v = false := by
    intro v hSv
    cases h : KW (t2 - 1) v
    · rfl
    · exfalso
      simp only [KW, List.any_eq_true, Bool.and_eq_true] at h
      obtain ⟨w, hw_mem, hWw, hCw⟩ := h
      have hr_vv0 : HReach H (hufF H B σ (t2 - 1)) v v0 :=
        HReach.trans (HReach.symm ((clusterOf_iff H _ rS v).mp hSv)) ((clusterOf_iff H _ rS v0).mp hv0_S)
      have hK1_v0 : KW (t2 - 1) v0 = true := by
        simp only [KW, List.any_eq_true, Bool.and_eq_true]
        exact ⟨w, hw_mem, hWw, (clusterOf_iff H _ w v0).mpr (HReach.trans ((clusterOf_iff H _ w v).mp hCw) hr_vv0)⟩
      rw [hK1_v0] at hv0_nK1; cases hv0_nK1
  have hS_in_C : ∀ v, Sstar v = true → C v = true := by
    intro v hSv
    have hv0_C : C v0 = true := (hZ_sub v0 hv0_Z).1
    have hr_v0v : HReach H (hufF H B σ t) v0 v :=
      HReach.mono (hufF_mono H B σ (by omega))
        (HReach.trans (HReach.symm ((clusterOf_iff H _ rS v0).mp hv0_S)) ((clusterOf_iff H _ rS v).mp hSv))
    exact (clusterOf_iff H _ r v).mpr (HReach.trans ((clusterOf_iff H _ r v0).mp hv0_C) hr_v0v)
  have hS_disj_W : ∀ v, Sstar v = true → W v = false := by
    intro v hSv
    cases hWv : W v
    · rfl
    · exfalso
      have hK1 : KW (t2 - 1) v = true := by
        simp only [KW, List.any_eq_true, Bool.and_eq_true]
        exact ⟨v, List.mem_finRange v, hWv, clusterOf_self H _ v⟩
      rw [hS_disj_K1 v hSv] at hK1; cases hK1
  -- S* is ACTIVE (invalid) at t2 - 1 via the restricted dual witness Z* = Z ∩ S*!
  have hS_active : isActiveVert H B σ (hufF H B σ (t2 - 1)) rS = true := by
    simp only [isActiveVert, decide_eq_true_eq]
    apply not_valid_of_dual_witness H B σ Sstar (fun v => Z v && Sstar v)
    refine ⟨fun v hv => ⟨(Bool.and_eq_true _ _ |>.mp hv).2, (hZ_sub v (Bool.and_eq_true _ _ |>.mp hv).1).2⟩,
      dual_orth_restrict H C Sstar Z hS_in_C hZ_orth, ?_⟩
    have hcongr : (List.finRange n).map (fun v => (Z v && Sstar v) && σ v) =
        (List.finRange n).map (fun v => Sstar v && ((Z v && diffK v) && σ v)) := by
      apply List.map_congr_left
      intro v _
      cases hSv : Sstar v
      · simp
      · simp [diffK, hS_in_K2 v hSv, hS_disj_K1 v hSv]
    rw [hcongr]; exact hrS_odd
  -- Pick a LexLt-minimal hyperpath Q in F_{t2} from Sstar to W!
  have hQ_ex : ∃ Q, IsSetHyperpath H (hufF H B σ t2) Sstar W Q := by
    simp only [KW, List.any_eq_true, Bool.and_eq_true] at hv0_K2
    obtain ⟨w0, _, hWw0, hCw0⟩ := hv0_K2
    obtain ⟨Q, hQ⟩ := isHyperpath_of_hReach (HReach.symm ((clusterOf_iff H _ w0 v0).mp hCw0))
    exact ⟨Q, v0, w0, hv0_S, hWw0, hQ⟩
  obtain ⟨Q, hQ_set, hQ_min⟩ := exists_lexMin H B σ t2 (IsSetHyperpath H (hufF H B σ t2) Sstar W) hQ_ex
  obtain ⟨uStar, pB, huStar_S, hpB_W, hQ_path⟩ := hQ_set
  obtain ⟨hQ_contig, hQ_type2, hQ_type1⟩ := lex_min_set_props H B σ t2 Sstar W Q ⟨uStar, pB, huStar_S, hpB_W, hQ_path⟩ hQ_min
  -- Initialize U0 = vertsOfList Q \ (W ∪ Sstar)
  let U0 (v : Fin n) : Bool := vertsOfList H Q v && !(W v) && !(Sstar v)
  -- Type 3 active clusters at t' < t2: active cluster reps r whose cluster touches Q, is disjoint from W and Sstar!
  let isType3 (t' : Nat) (r_c : Fin n) : Bool :=
    isClusterRep H (hufF H B σ t') r_c &&
    isActiveVert H B σ (hufF H B σ t') r_c &&
    decide (∀ w, W w = true → hufC H B σ t' r_c w = false) &&
    decide (∀ s, Sstar s = true → hufC H B σ t' r_c s = false) &&
    (List.finRange n).any (fun v => U0 v && hufC H B σ t' r_c v)
  have hT3_spec : ∀ t' < t2, ∀ rc, isType3 t' rc = true →
      isClusterRep H (hufF H B σ t') rc = true ∧
      isActiveVert H B σ (hufF H B σ t') rc = true ∧
      ∃ v, U0 v = true ∧ hufC H B σ t' rc v = true := by
    intro t' _ rc hrc
    simp only [isType3, Bool.and_eq_true, List.any_eq_true] at hrc
    obtain ⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, v, _, hv0, hcv⟩ := hrc
    exact ⟨h1, h2, v, hv0, hcv⟩
  obtain ⟨U_sw, E_sw, hUsw_sub, hUsw_new, hEsw_valid, hreach_sw, hcost_sw⟩ :=
    sweep_clusters_multi_round H B N t2 (fun t' ht' => hP1_lt t' (by omega)) U0 isType3 hT3_spec
  -- Check U_sw is disjoint from W and Sstar, and contained in C!
  have hUsw_disj_W : ∀ v, U_sw v = true → W v = false := by
    intro v hv
    cases hU0v : U0 v
    · obtain ⟨t', _, rc, hrc, hrcv⟩ := hUsw_new v hv hU0v
      simp only [isType3, Bool.and_eq_true, decide_eq_true_eq] at hrc
      cases hWv : W v
      · rfl
      · have := hrc.1.1.2 v hWv; rw [hrcv] at this; cases this
    · simp only [U0, Bool.and_eq_true, Bool.not_eq_true'] at hU0v
      exact hU0v.1.2
  have hUsw_disj_S : ∀ v, U_sw v = true → Sstar v = false := by
    intro v hv
    cases hU0v : U0 v
    · obtain ⟨t', _, rc, hrc, hrcv⟩ := hUsw_new v hv hU0v
      simp only [isType3, Bool.and_eq_true, decide_eq_true_eq] at hrc
      cases hSv : Sstar v
      · rfl
      · have := hrc.1.2 v hSv; rw [hrcv] at this; cases this
    · simp only [U0, Bool.and_eq_true, Bool.not_eq_true'] at hU0v
      exact hU0v.2
  -- Growth bound on Q: 2 * Q.length ≤ 2 * t2 + 2 + 2 * total_Type3_clusters!
  have hQ_len_bound : Q.length ≤ t2 + 1 +
      (List.range t2).foldl (fun acc t' => acc + ((List.finRange n).filter (isType3 t')).length) 0 := by
    have hlb := path_growth_lower_bound H B σ t2 Q (isHyperpath_all_F hQ_path)
    -- Split Δg_{t'}(e) into:
    -- (a) e touches Sstar (Type 2): at most 1 edge in Q touches Sstar (hQ_type2), total Δg over all t' ≤ 2!
    -- (b) e has birthTime ≥ t'+1 and touches KW t' (Type 1): at most 1 edge in Q per t' (hQ_type1), Δg ≤ 2 per t' => total ≤ 2 * t2!
    -- (c) otherwise every active cluster crossing e at t' MUST be Type 3!
    have hsplit_e : ∀ t' ∈ List.range t2, ∀ e ∈ Q,
        hufG H B σ (t' + 1) e - hufG H B σ t' e ≤
        (if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) +
        (if decide (t' + 1 ≤ birthTime H B σ t2 e) && (H.verts e).any (KW t') then 2 else 0) +
        ((List.finRange n).filter (fun rc => isType3 t' rc && H.crosses (hufC H B σ t' rc) e)).length := by
      intro t' ht' e heQ
      have ht'_lt : t' < t2 := List.mem_range.mp ht'
      cases hts : H.touches Sstar e
      · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
        by_cases hbt : t' + 1 ≤ birthTime H B σ t2 e
        · cases hkw : (H.verts e).any (KW t')
          · simp only [hbt, decide_true, Bool.and_false, Bool.false_eq_true, ite_false, Nat.zero_add]
            refine Nat.le_trans (hufG_step_diff_le_activeCount H B σ t' e) ?_
            unfold activeCrossCount
            apply length_subset_le _ _ ((List.nodup_finRange n).filter _)
            intro rc hrc
            simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at hrc ⊢
            obtain ⟨⟨hrep, hact⟩, hcross⟩ := hrc
            refine ⟨?_, hcross⟩
            simp only [isType3, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
            obtain ⟨⟨v_in, hv_in_e, hv_in_rc⟩, _⟩ := (H.crosses_iff _ e).mp hcross
            have hdisjW : ∀ w, W w = true → hufC H B σ t' rc w = false := by
              intro w hWw
              cases hcw : hufC H B σ t' rc w
              · rfl
              · exfalso
                have hr_wv : HReach H (hufF H B σ t') w v_in :=
                  HReach.trans (HReach.symm ((clusterOf_iff H _ rc w).mp hcw)) ((clusterOf_iff H _ rc v_in).mp hv_in_rc)
                have hKW_v : KW t' v_in = true := by
                  simp only [KW, List.any_eq_true, Bool.and_eq_true]
                  exact ⟨w, List.mem_finRange w, hWw, (clusterOf_iff H _ w v_in).mpr hr_wv⟩
                have hany : (H.verts e).any (KW t') = true := List.any_eq_true.mpr ⟨v_in, hv_in_e, hKW_v⟩
                rw [hany] at hkw; cases hkw
            have hdisjS : ∀ s, Sstar s = true → hufC H B σ t' rc s = false := by
              intro s hSs
              cases hcs : hufC H B σ t' rc s
              · rfl
              · exfalso
                -- Since t' ≤ t2 - 1, cluster of rc at t' is a subset of Sstar!
                have hr_sv : HReach H (hufF H B σ (t2 - 1)) s v_in :=
                  HReach.mono (hufF_mono H B σ (by omega))
                    (HReach.trans (HReach.symm ((clusterOf_iff H _ rc s).mp hcs)) ((clusterOf_iff H _ rc v_in).mp hv_in_rc))
                have hv_S : Sstar v_in = true :=
                  (clusterOf_iff H _ rS v_in).mpr (HReach.trans ((clusterOf_iff H _ rS s).mp hSs) hr_sv)
                have htS : H.touches Sstar e = true := (H.touches_iff Sstar e).mpr ⟨v_in, hv_in_e, hv_S⟩
                rw [htS] at hts; cases hts
            have hv_nW : W v_in = false := by
              cases hWv : W v_in
              · rfl
              · have := hdisjW v_in hWv; change hufC H B σ t' rc v_in = true at hv_in_rc; rw [hv_in_rc] at this; cases this
            have hv_nS : Sstar v_in = false := by
              cases hSv : Sstar v_in
              · rfl
              · have := hdisjS v_in hSv; change hufC H B σ t' rc v_in = true at hv_in_rc; rw [hv_in_rc] at this; cases this
            have hv_U0 : U0 v_in = true := by
              simp only [U0, vertsOfList, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
              exact ⟨⟨⟨e, heQ, (H.memE_iff v_in e).mpr hv_in_e⟩, hv_nW⟩, hv_nS⟩
            exact ⟨⟨⟨⟨hrep, hact⟩, hdisjW⟩, hdisjS⟩, ⟨v_in, List.mem_finRange v_in, hv_U0, hv_in_rc⟩⟩
          · simp only [hbt, decide_true, Bool.and_self, ite_true]
            have := hufG_step_diff_le_two H B σ t' e; omega
        · -- birthTime ≤ t' => e is already in F_{t'}, so Δg = 0!
          have hspec := birthTime_spec H B σ t2 e (isHyperpath_all_F hQ_path e heQ)
          have hFe : hufF H B σ t' e = true := hufF_mono H B σ (by omega) e hspec.2.1
          simp only [hufF, grownOf, decide_eq_true_eq] at hFe
          have h2 := hufG_le_two H B σ (t' + 1) e
          omega
      · simp only [ite_true]; omega
    -- Sum hsplit_e over t' < t2 and e ∈ Q!
    have hsum1 := listSum_le (List.range t2)
      (fun t' => Q.foldl (fun acc e => acc + (hufG H B σ (t' + 1) e - hufG H B σ t' e)) 0)
      (fun t' => Q.foldl (fun acc e => acc +
        ((if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) +
         (if decide (t' + 1 ≤ birthTime H B σ t2 e) && (H.verts e).any (KW t') then 2 else 0) +
         ((List.finRange n).filter (fun rc => isType3 t' rc && H.crosses (hufC H B σ t' rc) e)).length)) 0)
      (fun t' ht' => listSum_le Q _ _ (fun e he => hsplit_e t' ht' e he))
    -- Bound the 3 parts separately:
    -- Part (a): Type 2 sum ≤ 2
    have hpartA : (List.range t2).foldl (fun acc t' => acc + Q.foldl (fun acc' e => acc' +
        if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) 0) 0 ≤ 2 := by
      rw [listSum_swap]
      have hper : ∀ e ∈ Q, (List.range t2).foldl (fun acc t' => acc +
          if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) 0 ≤
          if H.touches Sstar e then 2 else 0 := by
        intro e _
        cases hts : H.touches Sstar e
        · simp only [Bool.false_eq_true, ite_false]; rw [listSum_const]; simp
        · simp only [ite_true]; rw [← hufG_eq_sum_increments]; exact hufG_le_two H B σ t2 e
      have h1 := listSum_le Q _ _ hper
      have h2 : Q.foldl (fun acc e => acc + if H.touches Sstar e then 2 else 0) 0 =
          2 * (Q.filter (fun e => H.touches Sstar e)).length := by
        have hgen : ∀ (xs : List (Fin E)) (p : Fin E → Bool),
            xs.foldl (fun acc e => acc + if p e then 2 else 0) 0 = 2 * (xs.filter p).length := by
          intro xs p; induction xs with
          | nil => simp
          | cons a tl ih => rw [listSum_cons, ih]; cases ha : p a <;> simp [ha] <;> omega
        exact hgen Q _
      omega
    -- Part (b): Type 1 sum ≤ 2 * t2
    have hpartB : (List.range t2).foldl (fun acc t' => acc + Q.foldl (fun acc' e => acc' +
        if decide (t' + 1 ≤ birthTime H B σ t2 e) && (H.verts e).any (KW t') then 2 else 0) 0) 0 ≤ 2 * t2 := by
      have hper : ∀ t' ∈ List.range t2, Q.foldl (fun acc e => acc +
          if decide (t' + 1 ≤ birthTime H B σ t2 e) && (H.verts e).any (KW t') then 2 else 0) 0 ≤ 2 := by
        intro t' ht'
        have ht'_lt : t' < t2 := List.mem_range.mp ht'
        have h1 := hQ_type1 (t' + 1) (by omega) (by omega)
        have h2 : Q.foldl (fun acc e => acc +
            if decide (t' + 1 ≤ birthTime H B σ t2 e) && (H.verts e).any (KW t') then 2 else 0) 0 =
            2 * (Q.filter (fun e => decide (t' + 1 ≤ birthTime H B σ t2 e) && (H.verts e).any (KW t'))).length := by
          have hgen : ∀ (xs : List (Fin E)) (p : Fin E → Bool),
              xs.foldl (fun acc e => acc + if p e then 2 else 0) 0 = 2 * (xs.filter p).length := by
            intro xs p; induction xs with
            | nil => simp
            | cons a tl ih => rw [listSum_cons, ih]; cases ha : p a <;> simp [ha] <;> omega
          exact hgen Q _
        simpa [KW] using Nat.le_trans (Nat.le_of_eq h2) (Nat.mul_le_mul_left 2 h1)
      have hsum := listSum_le (List.range t2) _ (fun _ => 2) hper
      rw [listSum_const, List.length_range] at hsum; omega
    -- Part (c): Type 3 sum ≤ 2 * total_Type3_clusters
    have hpartC : (List.range t2).foldl (fun acc t' => acc + Q.foldl (fun acc' e => acc' +
        ((List.finRange n).filter (fun rc => isType3 t' rc && H.crosses (hufC H B σ t' rc) e)).length) 0) 0 ≤
        2 * (List.range t2).foldl (fun acc t' => acc + ((List.finRange n).filter (isType3 t')).length) 0 := by
      have hper : ∀ t' ∈ List.range t2,
          Q.foldl (fun acc e => acc + ((List.finRange n).filter (fun rc => isType3 t' rc && H.crosses (hufC H B σ t' rc) e)).length) 0 ≤
          2 * ((List.finRange n).filter (isType3 t')).length := by
        intro t' ht'
        have ht'_lt : t' < t2 := List.mem_range.mp ht'
        rw [sum_crossings_swap]
        have hle := listSum_le ((List.finRange n).filter (isType3 t'))
          (fun rc => (Q.filter (fun e => H.crosses (hufC H B σ t' rc) e)).length)
          (fun _ => 2)
          (fun rc _ => by simpa using hQ_contig (t' + 1) (by omega) (by omega) rc)
        rw [listSum_const] at hle; omega
      have hsum := listSum_le (List.range t2) _ (fun t' => 2 * ((List.finRange n).filter (isType3 t')).length) hper
      have hmul : ∀ (xs : List Nat) (f : Nat → Nat),
          xs.foldl (fun acc x => acc + 2 * f x) 0 = 2 * xs.foldl (fun acc x => acc + f x) 0 := by
        intro xs f
        induction xs with
        | nil => simp
        | cons a tl ih => rw [listSum_cons, listSum_cons, ih]; omega
      rw [hmul] at hsum; exact hsum
    -- Combine hsum1, hpartA, hpartB, hpartC via listSum_add
    have hadd_split : (List.range t2).foldl (fun acc t' => acc + Q.foldl (fun acc' e => acc' +
        ((if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) +
         (if decide (t' + 1 ≤ birthTime H B σ t2 e) && (H.verts e).any (KW t') then 2 else 0) +
         ((List.finRange n).filter (fun rc => isType3 t' rc && H.crosses (hufC H B σ t' rc) e)).length)) 0) 0 =
      (List.range t2).foldl (fun acc t' => acc + Q.foldl (fun acc' e => acc' +
        if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) 0) 0 +
      (List.range t2).foldl (fun acc t' => acc + Q.foldl (fun acc' e => acc' +
        if decide (t' + 1 ≤ birthTime H B σ t2 e) && (H.verts e).any (KW t') then 2 else 0) 0) 0 +
      (List.range t2).foldl (fun acc t' => acc + Q.foldl (fun acc' e => acc' +
        ((List.finRange n).filter (fun rc => isType3 t' rc && H.crosses (hufC H B σ t' rc) e)).length) 0) 0 := by
      have hinner : ∀ t' : Nat,
          Q.foldl (fun acc' e => acc' +
            ((if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) +
             (if decide (t' + 1 ≤ birthTime H B σ t2 e) && (H.verts e).any (KW t') then 2 else 0) +
             ((List.finRange n).filter (fun rc => isType3 t' rc && H.crosses (hufC H B σ t' rc) e)).length)) 0 =
          Q.foldl (fun acc' e => acc' + if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) 0 +
          Q.foldl (fun acc' e => acc' + if decide (t' + 1 ≤ birthTime H B σ t2 e) && (H.verts e).any (KW t') then 2 else 0) 0 +
          Q.foldl (fun acc' e => acc' + ((List.finRange n).filter (fun rc => isType3 t' rc && H.crosses (hufC H B σ t' rc) e)).length) 0 := by
        intro t'
        rw [listSum_add, listSum_add]
      have hcongr : (List.range t2).foldl (fun acc t' => acc + Q.foldl (fun acc' e => acc' +
          ((if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) +
           (if decide (t' + 1 ≤ birthTime H B σ t2 e) && (H.verts e).any (KW t') then 2 else 0) +
           ((List.finRange n).filter (fun rc => isType3 t' rc && H.crosses (hufC H B σ t' rc) e)).length)) 0) 0 =
          (List.range t2).foldl (fun acc t' => acc +
            (Q.foldl (fun acc' e => acc' + if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) 0 +
             Q.foldl (fun acc' e => acc' + if decide (t' + 1 ≤ birthTime H B σ t2 e) && (H.verts e).any (KW t') then 2 else 0) 0 +
             Q.foldl (fun acc' e => acc' + ((List.finRange n).filter (fun rc => isType3 t' rc && H.crosses (hufC H B σ t' rc) e)).length) 0)) 0 := by
        congr 1; funext acc t'; rw [hinner t']
      rw [hcongr, listSum_add, listSum_add]
    omega
  -- Apply Part 2 at t2 - 1 to uStar ∈ Sstar!
  have huStar_act : isActiveVert H B σ (hufF H B σ (t2 - 1)) uStar = true := by
    have heq : hufC H B σ (t2 - 1) uStar = Sstar := (clusterOf_eq_of_mem H _ huStar_S).symm
    simp only [isActiveVert] at hS_active ⊢
    change decide (¬ IsValidCluster H B σ (hufC H B σ (t2 - 1) uStar)) = true
    rw [heq]; exact hS_active
  obtain ⟨U_S, E_S, hUS_u, hUS_sub_u, hES_valid, hUS_reach, hcost_S⟩ := hP2_lt (t2 - 1) (by omega) uStar huStar_act
  have hUS_sub_S : ∀ v, U_S v = true → Sstar v = true := by
    intro v hv
    have heq : hufC H B σ (t2 - 1) uStar = Sstar := (clusterOf_eq_of_mem H _ huStar_S).symm
    rw [← heq]; exact hUS_sub_u v hv
  -- Combine H' = (U_sw ∪ vertsOfList Q ∪ U_S, E_sw ∪ Q ∪ E_S)!
  let U' (v : Fin n) : Bool := U_sw v || vertsOfList H Q v || U_S v
  let E' (e : Fin E) : Bool := E_sw e || Q.contains e || E_S e
  have hU_sw_S_disj : ∀ v, ¬ (U_sw v = true ∧ U_S v = true) := fun v ⟨h1, h2⟩ => by
    have := hUsw_disj_S v h1; rw [hUS_sub_S v h2] at this; cases this
  have hU'_sub_HC : HCredit H B N t2 U_sw + HCredit H B N t2 U_S ≤ HCredit H B N t (fun v => U' v && !(W v)) := by
    rw [← HCredit_add_disjoint H B N t2 U_sw U_S hU_sw_S_disj]
    refine Nat.le_trans (HCredit_mono_set H B N t2 (fun v => U_sw v || U_S v) (fun v => U' v && !(W v)) ?_)
      (HCredit_mono_time H B N ht2_le _)
    intro v hv
    rcases Bool.or_eq_true _ _ |>.mp hv with h1 | h2
    · simp [U', h1, hUsw_disj_W v h1]
    · simp [U', h2, hS_disj_W v (hUS_sub_S v h2)]
  have hNE_E' : nonErrCount N E' ≤ nonErrCount N E_sw + Q.length + nonErrCount N E_S := by
    have h1 : nonErrCount N E' ≤ nonErrCount N (fun e => E_sw e || Q.contains e) + nonErrCount N E_S :=
      nonErrCount_union_le N (fun e => E_sw e || Q.contains e) E_S
    have h2 := nonErrCount_union_le N E_sw (fun e => Q.contains e)
    have h3 := nonErrCount_of_list_le N Q
    omega
  have ht2_eq : t2 - 1 + 1 = t2 := by omega
  rw [ht2_eq] at hcost_S
  have hQ_to_E' : ∀ e, Q.contains e = true → E' e = true := fun e he => by
    simp only [E', he, Bool.or_true, Bool.true_or]
  have hcost_final : nonErrCount N E' ≤ 2 * HCredit H B N t (fun v => U' v && !(W v)) := by
    have h4 : t2 - 1 + 2 = t2 + 1 := by omega
    rw [h4] at hcost_S
    omega
  refine ⟨U', E', ?_, ?_, ⟨uStar, by simp [U', hUS_u], hS_disj_W uStar huStar_S⟩, ?_, hcost_final⟩
  · -- U' ⊆ C
    intro v hv
    rcases Bool.or_eq_true _ _ |>.mp hv with h12 | h3
    · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
      · obtain ⟨u0, hU0u0, hr_sw⟩ := hreach_sw v h1
        have hu0_Q : vertsOfList H Q u0 = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hU0u0).1).1
        simp only [vertsOfList, List.any_eq_true] at hu0_Q
        obtain ⟨e, heQ, hu0_e⟩ := hu0_Q
        have hr_uStar_u0 : HReach H (hufF H B σ t) uStar u0 :=
          HReach.mono (hufF_mono H B σ ht2_le) (isHyperpath_verts_reach hQ_path e heQ u0 ((H.memE_iff u0 e).mp hu0_e))
        have hu0_C : C u0 = true :=
          (clusterOf_iff H _ r u0).mpr (HReach.trans ((clusterOf_iff H _ r uStar).mp (hS_in_C uStar huStar_S)) hr_uStar_u0)
        -- v is reachable from u0 via E_sw, wait: E_sw may contain N-edges, NOT just F_t!
        -- Wait: each new vertex of U_sw came from hUsw_new: it is in some cluster hufC t' rc intersecting U0!
        cases hU0v : U0 v
        · obtain ⟨t', ht', rc, hrc, hrcv⟩ := hUsw_new v h1 hU0v
          obtain ⟨_, _, w0, hU0w0, hrcw0⟩ := hT3_spec t' ht' rc hrc
          have hw0_Q : vertsOfList H Q w0 = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hU0w0).1).1
          simp only [vertsOfList, List.any_eq_true] at hw0_Q
          obtain ⟨ew, hewQ, hw0_e⟩ := hw0_Q
          have hr_uStar_w0 : HReach H (hufF H B σ t) uStar w0 :=
            HReach.mono (hufF_mono H B σ ht2_le) (isHyperpath_verts_reach hQ_path ew hewQ w0 ((H.memE_iff w0 ew).mp hw0_e))
          have hr_w0_v : HReach H (hufF H B σ t) w0 v :=
            HReach.mono (hufF_mono H B σ (by omega))
              (HReach.trans (HReach.symm ((clusterOf_iff H _ rc w0).mp hrcw0)) ((clusterOf_iff H _ rc v).mp hrcv))
          exact (clusterOf_iff H _ r v).mpr (HReach.trans (HReach.trans ((clusterOf_iff H _ r uStar).mp (hS_in_C uStar huStar_S)) hr_uStar_w0) hr_w0_v)
        · have hv_Q : vertsOfList H Q v = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hU0v).1).1
          simp only [vertsOfList, List.any_eq_true] at hv_Q
          obtain ⟨ev, hevQ, hv_e⟩ := hv_Q
          have hr_uStar_v : HReach H (hufF H B σ t) uStar v :=
            HReach.mono (hufF_mono H B σ ht2_le) (isHyperpath_verts_reach hQ_path ev hevQ v ((H.memE_iff v ev).mp hv_e))
          exact (clusterOf_iff H _ r v).mpr (HReach.trans ((clusterOf_iff H _ r uStar).mp (hS_in_C uStar huStar_S)) hr_uStar_v)
      · simp only [vertsOfList, List.any_eq_true] at h2
        obtain ⟨ev, hevQ, hv_e⟩ := h2
        have hr_uStar_v : HReach H (hufF H B σ t) uStar v :=
          HReach.mono (hufF_mono H B σ ht2_le) (isHyperpath_verts_reach hQ_path ev hevQ v ((H.memE_iff v ev).mp hv_e))
        exact (clusterOf_iff H _ r v).mpr (HReach.trans ((clusterOf_iff H _ r uStar).mp (hS_in_C uStar huStar_S)) hr_uStar_v)
    · exact hS_in_C v (hUS_sub_S v h3)
  · -- E' ⊆ F_t ∪ N and contained in U'
    intro e he
    rcases Bool.or_eq_true _ _ |>.mp he with h12 | h3
    · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
      · obtain ⟨hFN, hcont⟩ := hEsw_valid e h1
        exact ⟨hFN.elim (fun hf => Or.inl (hufF_mono H B σ ht2_le e hf)) Or.inr,
          (H.containedIn_iff U' e).mpr (fun v hv => by simp [U', (H.containedIn_iff U_sw e).mp hcont v hv])⟩
      · have heQ : e ∈ Q := List.contains_iff_mem.mp h2
        refine ⟨Or.inl (hufF_mono H B σ ht2_le e (isHyperpath_all_F hQ_path e heQ)),
          (H.containedIn_iff U' e).mpr (fun v hv => ?_)⟩
        have hvQ : vertsOfList H Q v = true := List.any_eq_true.mpr ⟨e, heQ, (H.memE_iff v e).mpr hv⟩
        simp [U', hvQ]
    · obtain ⟨hFN, hcont⟩ := hES_valid e h3
      exact ⟨hFN.elim (fun hf => Or.inl (hufF_mono H B σ (by omega) e hf)) Or.inr,
        (H.containedIn_iff U' e).mpr (fun v hv => by simp [U', (H.containedIn_iff U_S e).mp hcont v hv])⟩
  · -- Every v ∈ U' is reachable from pB ∈ W in E'!
    have hQ_reach_pB : ∀ v, vertsOfList H Q v = true → HReach H E' pB v := by
      intro v hv
      simp only [vertsOfList, List.any_eq_true] at hv
      obtain ⟨e, heQ, hve⟩ := hv
      have hr1 : HReach H (fun e' => Q.contains e') uStar pB := by
        have hQp : IsHyperpath H (fun e' => Q.contains e') uStar pB Q := by
          clear hQ_min hQ_contig hQ_type2 hQ_type1 hQ_len_bound hUsw_sub hUsw_new hEsw_valid hreach_sw hcost_sw
          have hsub : ∀ (a b : Fin n) (P : List (Fin E)), IsHyperpath H (hufF H B σ t2) a b P →
              ∀ (L : List (Fin E)), (∀ e ∈ P, e ∈ L) → IsHyperpath H (fun e' => L.contains e') a b P := by
            intro a b P hP L hPL
            induction P generalizing a with
            | nil => exact hP
            | cons e rest ih =>
              cases rest with
              | nil => exact ⟨List.contains_iff_mem.mpr (hPL e (by simp)), hP.2.1, hP.2.2⟩
              | cons e' rest' =>
                obtain ⟨_, ha, mid, hmid, hrest⟩ := hP
                exact ⟨List.contains_iff_mem.mpr (hPL e (by simp)), ha, mid, hmid, ih mid hrest (fun x hx => hPL x (by simp [hx]))⟩
          exact hsub uStar pB Q hQ_path Q (fun _ h => h)
        exact isHyperpath_hReach hQp
      have hr2 : HReach H (fun e' => Q.contains e') uStar v := by
        have hQp : IsHyperpath H (fun e' => Q.contains e') uStar pB Q := by
          have hsub : ∀ (a b : Fin n) (P : List (Fin E)), IsHyperpath H (hufF H B σ t2) a b P →
              ∀ (L : List (Fin E)), (∀ e ∈ P, e ∈ L) → IsHyperpath H (fun e' => L.contains e') a b P := by
            intro a b P hP L hPL
            induction P generalizing a with
            | nil => exact hP
            | cons e rest ih =>
              cases rest with
              | nil => exact ⟨List.contains_iff_mem.mpr (hPL e (by simp)), hP.2.1, hP.2.2⟩
              | cons e' rest' =>
                obtain ⟨_, ha, mid, hmid, hrest⟩ := hP
                exact ⟨List.contains_iff_mem.mpr (hPL e (by simp)), ha, mid, hmid, ih mid hrest (fun x hx => hPL x (by simp [hx]))⟩
          exact hsub uStar pB Q hQ_path Q (fun _ h => h)
        exact isHyperpath_verts_reach hQp e heQ v ((H.memE_iff v e).mp hve)
      exact HReach.mono hQ_to_E' (HReach.trans (HReach.symm hr1) hr2)
    have hreach_uStar : HReach H E' pB uStar := by
      have hQp : IsHyperpath H (fun e' => Q.contains e') uStar pB Q := by
        have hsub : ∀ (a b : Fin n) (P : List (Fin E)), IsHyperpath H (hufF H B σ t2) a b P →
            ∀ (L : List (Fin E)), (∀ e ∈ P, e ∈ L) → IsHyperpath H (fun e' => L.contains e') a b P := by
          intro a b P hP L hPL
          induction P generalizing a with
          | nil => exact hP
          | cons e rest ih =>
            cases rest with
            | nil => exact ⟨List.contains_iff_mem.mpr (hPL e (by simp)), hP.2.1, hP.2.2⟩
            | cons e' rest' =>
              obtain ⟨_, ha, mid, hmid, hrest⟩ := hP
              exact ⟨List.contains_iff_mem.mpr (hPL e (by simp)), ha, mid, hmid, ih mid hrest (fun x hx => hPL x (by simp [hx]))⟩
        exact hsub uStar pB Q hQ_path Q (fun _ h => h)
      exact HReach.mono hQ_to_E' (HReach.symm (isHyperpath_hReach hQp))
    intro v hv
    refine ⟨pB, hpB_W, ?_⟩
    rcases Bool.or_eq_true _ _ |>.mp hv with h12 | h3
    · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
      · obtain ⟨u0, hU0u0, hrsw⟩ := hreach_sw v h1
        have hu0_Q : vertsOfList H Q u0 = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hU0u0).1).1
        exact HReach.trans (hQ_reach_pB u0 hu0_Q) (HReach.mono (fun e he => by simp [E', he]) hrsw)
      · exact hQ_reach_pB v h2
    · exact HReach.trans hreach_uStar (HReach.mono (fun e he => by simp [E', he]) (hUS_reach v h3))

/-! ### Part 2 Step, Master Strong Induction (Theorem 3), and Corollary 4 -/

/-- Run `chronological_coverage` on `hufC t' u` consecutively for `t' = t_start, ..., t_end` (inclusive). -/
theorem cover_chain_active {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (t_start t_end : Nat) (hle : t_start ≤ t_end)
    (hP1_le : ∀ t' ≤ t_end, Part1Stmt H B N t')
    (u : Fin n)
    (hact_all : ∀ t', t_start ≤ t' → t' ≤ t_end → isActiveVert H B (syndrome H B N) (hufF H B (syndrome H B N) t') u = true)
    (U0 : Fin n → Bool) (E0 : Fin E → Bool)
    (hU0_u : U0 u = true)
    (hU0_sub : ∀ v, U0 v = true → hufC H B (syndrome H B N) t_start u v = true)
    (hE0_valid : ∀ e, E0 e = true → (hufF H B (syndrome H B N) t_start e = true ∨ N e = true) ∧ H.containedIn U0 e = true)
    (hU0_reach : ∀ v, U0 v = true → HReach H E0 u v) :
    ∃ (U' : Fin n → Bool) (E' : Fin E → Bool),
      U' u = true ∧
      (∀ v, U' v = true → hufC H B (syndrome H B N) t_end u v = true) ∧
      (∀ e, E' e = true → (hufF H B (syndrome H B N) t_end e = true ∨ N e = true) ∧ H.containedIn U' e = true) ∧
      (∀ v, U' v = true → HReach H E' u v) ∧
      nonErrCount N E' + 2 * HCredit H B N t_start U0 + 2 * (t_end + 1 - t_start) ≤
        nonErrCount N E0 + 2 * HCredit H B N (t_end + 1) U' := by
  let σ := syndrome H B N
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero =>
    simp only [Nat.add_zero] at hP1_le hact_all ⊢
    obtain ⟨U', E', hU_sub, hU_new, hE_sub, hE_new, hreach, hcost⟩ :=
      chronological_coverage H B N t_start (hP1_le t_start (Nat.le_refl _)) u
        (hact_all t_start (Nat.le_refl _) (Nat.le_refl _)) U0 E0 ⟨u, hU0_u, clusterOf_self H _ u⟩
    refine ⟨U', E', hU_sub u hU0_u, ?_, ?_, ?_, by omega⟩
    · intro v hv
      cases h0 : U0 v
      · exact hU_new v hv h0
      · exact hU0_sub v h0
    · intro e he
      cases h0 : E0 e
      · have := hE_new e he h0; exact ⟨this.1, this.2.2⟩
      · have := hE0_valid e h0
        exact ⟨this.1, (H.containedIn_iff U' e).mpr (fun v hv => hU_sub v ((H.containedIn_iff U0 e).mp this.2 v hv))⟩
    · intro v hv
      obtain ⟨u0, hU0u0, hr⟩ := hreach v hv
      exact HReach.trans (HReach.mono hE_sub (hU0_reach u0 hU0u0)) hr
  | succ k' ih =>
    obtain ⟨Uk, Ek, hUk_u, hUk_sub, hEk_valid, hUk_reach, hcostk⟩ :=
      ih (fun t' ht' => hP1_le t' (by omega)) (fun t' h1 h2 => hact_all t' h1 (by omega))
    have hUk_sub_next : ∀ v, Uk v = true → hufC H B σ (t_start + k' + 1) u v = true :=
      fun v hv => hufC_mono H B σ (Nat.le_add_right _ 1) u v (hUk_sub v hv)
    obtain ⟨U', E', hU_sub, hU_new, hE_sub, hE_new, hreach, hcost⟩ :=
      chronological_coverage H B N (t_start + k' + 1) (hP1_le (t_start + k' + 1) (by omega)) u
        (hact_all (t_start + k' + 1) (by omega) (by omega)) Uk Ek ⟨u, hUk_u, clusterOf_self H _ u⟩
    have hteq : t_start + (k' + 1) + 1 = t_start + k' + 1 + 1 := by omega
    refine ⟨U', E', hU_sub u hUk_u, ?_, ?_, ?_, by rw [hteq]; omega⟩
    · intro v hv
      cases h0 : Uk v
      · exact hU_new v hv h0
      · exact hUk_sub_next v h0
    · intro e he
      cases h0 : Ek e
      · have := hE_new e he h0; exact ⟨this.1, this.2.2⟩
      · have := hEk_valid e h0
        exact ⟨this.1.elim (fun hf => Or.inl (hufF_mono H B σ (Nat.le_add_right _ 1) e hf)) Or.inr,
          (H.containedIn_iff U' e).mpr (fun v hv => hU_sub v ((H.containedIn_iff Uk e).mp this.2 v hv))⟩
    · intro v hv
      obtain ⟨u0, hUku0, hr⟩ := hreach v hv
      exact HReach.trans (HReach.mono hE_sub (hUk_reach u0 hUku0)) hr

theorem part2_step {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (t : Nat)
    (hP1_le : ∀ t' ≤ t, Part1Stmt H B N t')
    (hP2_lt : ∀ t' < t, Part2Stmt H B N t') :
    Part2Stmt H B N t := by
  let σ := syndrome H B N
  intro u hu_act
  -- Find smallest t1 ≤ t such that hufC t' u is active for all t' ∈ [t1, t]
  have hex_t1 : ∃ t1 ≤ t,
      (∀ t', t1 ≤ t' → t' ≤ t → isActiveVert H B σ (hufF H B σ t') u = true) ∧
      (t1 = 0 ∨ isActiveVert H B σ (hufF H B σ (t1 - 1)) u = false) := by
    have hdown : ∀ s ≤ t,
        (∀ t', s ≤ t' → t' ≤ t → isActiveVert H B σ (hufF H B σ t') u = true) →
        ∃ t1 ≤ s,
          (∀ t', t1 ≤ t' → t' ≤ t → isActiveVert H B σ (hufF H B σ t') u = true) ∧
          (t1 = 0 ∨ isActiveVert H B σ (hufF H B σ (t1 - 1)) u = false) := by
      intro s
      induction s with
      | zero => intro _ hall; exact ⟨0, Nat.le_refl 0, hall, Or.inl rfl⟩
      | succ s' ih =>
        intro hs hall
        cases hprev : isActiveVert H B σ (hufF H B σ s') u
        · exact ⟨s' + 1, Nat.le_refl _, hall, Or.inr (by simpa using hprev)⟩
        · obtain ⟨t1, ht1_le, ht1_all, ht1_edge⟩ := ih (by omega) (fun t' h1 h2 => by
            by_cases heq : t' = s'
            · subst heq; exact hprev
            · exact hall t' (by omega) h2)
          exact ⟨t1, by omega, ht1_all, ht1_edge⟩
    exact hdown t (Nat.le_refl t) (fun t' h1 h2 => (Nat.le_antisymm h2 h1) ▸ hu_act)
  obtain ⟨t1, ht1_le, ht1_all, ht1_edge⟩ := hex_t1
  rcases ht1_edge with rfl | ht1_prev_valid
  · -- Case A (t1 = 0): start from ({u}, empty) and run cover_chain_active from 0 to t!
    let U0 : Fin n → Bool := fun v => v == u
    let E0 : Fin E → Bool := fun _ => false
    have h0_ne : nonErrCount N E0 = 0 := by
      unfold nonErrCount; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e _; simp [E0]
    obtain ⟨U', E', hU'u, hU'sub, hE'val, hU'reach, hcost⟩ :=
      cover_chain_active H B N 0 t (Nat.zero_le t) hP1_le u ht1_all U0 E0
        (by simp [U0])
        (fun v hv => by simp [U0] at hv; subst v; exact clusterOf_self H _ u)
        (fun e he => Bool.noConfusion he)
        (fun v hv => by simp [U0] at hv; subst v; exact HReach.refl u)
    rw [h0_ne] at hcost
    exact ⟨U', E', hU'u, hU'sub, hE'val, hU'reach, by omega⟩
  · -- Case B (1 ≤ t1 ≤ t): hufC (t1 - 1) u is VALID, while hufC t1 u is INVALID!
    have ht1_ge1 : 1 ≤ t1 := by
      apply Classical.byContradiction; intro h0
      have hz : t1 = 0 := by omega
      subst hz
      have hact0 := ht1_all 0 (Nat.le_refl 0) (Nat.zero_le t)
      simp at ht1_prev_valid; rw [hact0] at ht1_prev_valid; cases ht1_prev_valid
    let C1 := hufC H B σ t1 u
    let Cprev := hufC H B σ (t1 - 1) u
    have hC1_inv : ¬ IsValidCluster H B σ C1 := by
      have h := ht1_all t1 (Nat.le_refl t1) ht1_le
      simp only [isActiveVert, decide_eq_true_eq] at h; exact h
    have hCprev_val : IsValidCluster H B σ Cprev := by
      simp only [isActiveVert, decide_eq_false_iff_not, not_not] at ht1_prev_valid; exact ht1_prev_valid
    obtain ⟨Z, hZ_sub, hZ_orth, hZ_odd⟩ := exists_dual_witness_of_not_valid H B σ C1 hC1_inv
    have hCprev_sub_C1 : ∀ v, Cprev v = true → C1 v = true := fun v hv => hufC_mono H B σ (by omega) u v hv
    -- Z ∩ Cprev cannot be a dual witness for Cprev (since Cprev is valid!), so |(Z ∩ Cprev) ∩ σ| = false!
    have hZ_Cprev_even : parityBool ((List.finRange n).map (fun v => (Z v && Cprev v) && σ v)) = false := by
      cases hp : parityBool ((List.finRange n).map (fun v => (Z v && Cprev v) && σ v))
      · rfl
      · exfalso
        exact not_valid_of_dual_witness H B σ Cprev (fun v => Z v && Cprev v)
          ⟨fun v hv => ⟨(Bool.and_eq_true _ _ |>.mp hv).2, (hZ_sub v (Bool.and_eq_true _ _ |>.mp hv).1).2⟩,
           dual_orth_restrict H C1 Cprev Z hCprev_sub_C1 hZ_orth, hp⟩ hCprev_val
    -- Hence |(Z \ Cprev) ∩ σ| = true!
    have hZ_diff_odd : parityBool ((List.finRange n).map (fun v => (Z v && !(Cprev v)) && σ v)) = true := by
      have hxor : (List.finRange n).map (fun v => Z v && σ v) =
          (List.finRange n).map (fun v => xor ((Z v && Cprev v) && σ v) ((Z v && !(Cprev v)) && σ v)) := by
        apply List.map_congr_left; intro v _; cases Z v <;> cases Cprev v <;> cases σ v <;> rfl
      rw [hxor, parityBool_map_xor, hZ_Cprev_even, Bool.false_xor] at hZ_odd
      exact hZ_odd
    -- Some cluster S* = hufC (t1 - 1) rS inside C1 \ Cprev is active at t1 - 1!
    obtain ⟨rS, hrS_rep, hrS_odd⟩ := exists_odd_cluster_rep H (hufF H B σ (t1 - 1))
      (fun v => (Z v && !(Cprev v)) && σ v) hZ_diff_odd
    let Sstar := hufC H B σ (t1 - 1) rS
    have hv0_ex : ∃ v0, Sstar v0 = true ∧ Z v0 = true ∧ Cprev v0 = false := by
      apply Classical.byContradiction; intro hno
      have hf := parityBool_all_false ((List.finRange n).map (fun v => Sstar v && ((Z v && !(Cprev v)) && σ v))) (fun x hx => by
        rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
        cases h1 : Sstar v <;> cases h2 : Z v <;> cases h3 : Cprev v <;> simp [h1, h2, h3]
        exact False.elim (hno ⟨v, h1, h2, h3⟩))
      change parityBool ((List.finRange n).map (fun v => Sstar v && ((Z v && !(Cprev v)) && σ v))) = true at hrS_odd
      rw [hf] at hrS_odd; cases hrS_odd
    obtain ⟨v0, hv0_S, hv0_Z, hv0_nCp⟩ := hv0_ex
    have hS_in_C1 : ∀ v, Sstar v = true → C1 v = true := by
      intro v hSv
      have hv0_C1 : C1 v0 = true := (hZ_sub v0 hv0_Z).1
      have hr : HReach H (hufF H B σ t1) v0 v :=
        HReach.mono (hufF_mono H B σ (by omega))
          (HReach.trans (HReach.symm ((clusterOf_iff H _ rS v0).mp hv0_S)) ((clusterOf_iff H _ rS v).mp hSv))
      exact (clusterOf_iff H _ u v).mpr (HReach.trans ((clusterOf_iff H _ u v0).mp hv0_C1) hr)
    have hS_disj_Cp : ∀ v, Sstar v = true → Cprev v = false := by
      intro v hSv
      cases h : Cprev v
      · rfl
      · exfalso
        have hr : HReach H (hufF H B σ (t1 - 1)) v v0 :=
          HReach.trans (HReach.symm ((clusterOf_iff H _ rS v).mp hSv)) ((clusterOf_iff H _ rS v0).mp hv0_S)
        have hv0_Cp : Cprev v0 = true := (clusterOf_iff H _ u v0).mpr (HReach.trans ((clusterOf_iff H _ u v).mp h) hr)
        rw [hv0_Cp] at hv0_nCp; cases hv0_nCp
    have hS_act : isActiveVert H B σ (hufF H B σ (t1 - 1)) rS = true := by
      simp only [isActiveVert, decide_eq_true_eq]
      apply not_valid_of_dual_witness H B σ Sstar (fun v => Z v && Sstar v)
      refine ⟨fun v hv => ⟨(Bool.and_eq_true _ _ |>.mp hv).2, (hZ_sub v (Bool.and_eq_true _ _ |>.mp hv).1).2⟩,
        dual_orth_restrict H C1 Sstar Z hS_in_C1 hZ_orth, ?_⟩
      have hcongr : (List.finRange n).map (fun v => (Z v && Sstar v) && σ v) =
          (List.finRange n).map (fun v => Sstar v && ((Z v && !(Cprev v)) && σ v)) := by
        apply List.map_congr_left; intro v _
        cases hSv : Sstar v
        · simp
        · simp [hS_disj_Cp v hSv]
      rw [hcongr]; exact hrS_odd
    -- Pick LexLt-minimal hyperpath Q in F_{t1} from Sstar to {u}!
    let Wu (v : Fin n) : Bool := v == u
    have hQ_ex : ∃ Q, IsSetHyperpath H (hufF H B σ t1) Sstar Wu Q := by
      obtain ⟨Q, hQ⟩ := isHyperpath_of_hReach (HReach.symm ((clusterOf_iff H _ u v0).mp (hZ_sub v0 hv0_Z).1))
      exact ⟨Q, v0, u, hv0_S, by simp [Wu], hQ⟩
    obtain ⟨Q, hQ_set, hQ_min⟩ := exists_lexMin H B σ t1 (IsSetHyperpath H (hufF H B σ t1) Sstar Wu) hQ_ex
    obtain ⟨uStar, u', huStar_S, hu'_Wu, hQ_path⟩ := hQ_set
    have hu'_eq : u' = u := by simpa [Wu] using hu'_Wu
    subst u'
    obtain ⟨hQ_contig, hQ_type2, _⟩ := lex_min_set_props H B σ t1 Sstar Wu Q ⟨uStar, u, huStar_S, hu'_Wu, hQ_path⟩ hQ_min
    -- Sweep ALL active clusters disjoint from Sstar touching U0 := vertsOfList Q \ Sstar!
    let U0 (v : Fin n) : Bool := vertsOfList H Q v && !(Sstar v)
    let isAllowed (t' : Nat) (rc : Fin n) : Bool :=
      isClusterRep H (hufF H B σ t') rc &&
      isActiveVert H B σ (hufF H B σ t') rc &&
      decide (∀ s, Sstar s = true → hufC H B σ t' rc s = false) &&
      (List.finRange n).any (fun v => U0 v && hufC H B σ t' rc v)
    have hAllow_spec : ∀ t' < t1, ∀ rc, isAllowed t' rc = true →
        isClusterRep H (hufF H B σ t') rc = true ∧
        isActiveVert H B σ (hufF H B σ t') rc = true ∧
        ∃ v, U0 v = true ∧ hufC H B σ t' rc v = true := by
      intro t' _ rc hrc
      simp only [isAllowed, Bool.and_eq_true, List.any_eq_true] at hrc
      obtain ⟨⟨⟨h1, h2⟩, _⟩, v, _, hv0, hcv⟩ := hrc
      exact ⟨h1, h2, v, hv0, hcv⟩
    obtain ⟨U_sw, E_sw, hUsw_sub, hUsw_new, hEsw_valid, hreach_sw, hcost_sw⟩ :=
      sweep_clusters_multi_round H B N t1 (fun t' ht' => hP1_le t' (by omega)) U0 isAllowed hAllow_spec
    have hUsw_disj_S : ∀ v, U_sw v = true → Sstar v = false := by
      intro v hv
      cases hU0v : U0 v
      · obtain ⟨t', _, rc, hrc, hrcv⟩ := hUsw_new v hv hU0v
        simp only [isAllowed, Bool.and_eq_true, decide_eq_true_eq] at hrc
        cases hSv : Sstar v
        · rfl
        · have := hrc.1.2 v hSv; rw [hrcv] at this; cases this
      · exact Bool.not_eq_true' _ |>.mp (Bool.and_eq_true _ _ |>.mp hU0v).2
    -- Growth bound on Q: Q.length ≤ 1 + total_allowed_clusters!
    have hQ_len_bound : Q.length ≤ 1 +
        (List.range t1).foldl (fun acc t' => acc + ((List.finRange n).filter (isAllowed t')).length) 0 := by
      have hlb := path_growth_lower_bound H B σ t1 Q (isHyperpath_all_F hQ_path)
      have hsplit_e : ∀ t' ∈ List.range t1, ∀ e ∈ Q,
          hufG H B σ (t' + 1) e - hufG H B σ t' e ≤
          (if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) +
          ((List.finRange n).filter (fun rc => isAllowed t' rc && H.crosses (hufC H B σ t' rc) e)).length := by
        intro t' ht' e heQ
        have ht'_lt : t' < t1 := List.mem_range.mp ht'
        cases hts : H.touches Sstar e
        · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
          refine Nat.le_trans (hufG_step_diff_le_activeCount H B σ t' e) ?_
          unfold activeCrossCount
          apply length_subset_le _ _ ((List.nodup_finRange n).filter _)
          intro rc hrc
          simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at hrc ⊢
          obtain ⟨⟨hrep, hact⟩, hcross⟩ := hrc
          refine ⟨?_, hcross⟩
          simp only [isAllowed, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
          obtain ⟨⟨v_in, hv_in_e, hv_in_rc⟩, _⟩ := (H.crosses_iff _ e).mp hcross
          have hdisjS : ∀ s, Sstar s = true → hufC H B σ t' rc s = false := by
            intro s hSs
            cases hcs : hufC H B σ t' rc s
            · rfl
            · exfalso
              have hr_sv : HReach H (hufF H B σ (t1 - 1)) s v_in :=
                HReach.mono (hufF_mono H B σ (by omega))
                  (HReach.trans (HReach.symm ((clusterOf_iff H _ rc s).mp hcs)) ((clusterOf_iff H _ rc v_in).mp hv_in_rc))
              have hv_S : Sstar v_in = true :=
                (clusterOf_iff H _ rS v_in).mpr (HReach.trans ((clusterOf_iff H _ rS s).mp hSs) hr_sv)
              have htS : H.touches Sstar e = true := (H.touches_iff Sstar e).mpr ⟨v_in, hv_in_e, hv_S⟩
              rw [htS] at hts; cases hts
          have hv_nS : Sstar v_in = false := by
            cases hSv : Sstar v_in
            · rfl
            · have := hdisjS v_in hSv; change hufC H B σ t' rc v_in = true at hv_in_rc; rw [hv_in_rc] at this; cases this
          have hv_U0 : U0 v_in = true := by
            simp only [U0, vertsOfList, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
            exact ⟨⟨e, heQ, (H.memE_iff v_in e).mpr hv_in_e⟩, hv_nS⟩
          exact ⟨⟨⟨hrep, hact⟩, hdisjS⟩, ⟨v_in, List.mem_finRange v_in, hv_U0, hv_in_rc⟩⟩
        · simp only [ite_true]; omega
      have hsum1 := listSum_le (List.range t1)
        (fun t' => Q.foldl (fun acc e => acc + (hufG H B σ (t' + 1) e - hufG H B σ t' e)) 0)
        (fun t' => Q.foldl (fun acc e => acc +
          ((if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) +
           ((List.finRange n).filter (fun rc => isAllowed t' rc && H.crosses (hufC H B σ t' rc) e)).length)) 0)
        (fun t' ht' => listSum_le Q _ _ (fun e he => hsplit_e t' ht' e he))
      have hpartA : (List.range t1).foldl (fun acc t' => acc + Q.foldl (fun acc' e => acc' +
          if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) 0) 0 ≤ 2 := by
        rw [listSum_swap]
        have hper : ∀ e ∈ Q, (List.range t1).foldl (fun acc t' => acc +
            if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) 0 ≤
            if H.touches Sstar e then 2 else 0 := by
          intro e _
          cases hts : H.touches Sstar e
          · simp only [Bool.false_eq_true, ite_false]; rw [listSum_const]; simp
          · simp only [ite_true]; rw [← hufG_eq_sum_increments]; exact hufG_le_two H B σ t1 e
        have h1 := listSum_le Q _ _ hper
        have h2 : Q.foldl (fun acc e => acc + if H.touches Sstar e then 2 else 0) 0 =
            2 * (Q.filter (fun e => H.touches Sstar e)).length := by
          have hgen : ∀ (xs : List (Fin E)) (p : Fin E → Bool),
              xs.foldl (fun acc e => acc + if p e then 2 else 0) 0 = 2 * (xs.filter p).length := by
            intro xs p; induction xs with
            | nil => simp
            | cons a tl ih => rw [listSum_cons, ih]; cases ha : p a <;> simp [ha] <;> omega
          exact hgen Q _
        omega
      have hpartC : (List.range t1).foldl (fun acc t' => acc + Q.foldl (fun acc' e => acc' +
          ((List.finRange n).filter (fun rc => isAllowed t' rc && H.crosses (hufC H B σ t' rc) e)).length) 0) 0 ≤
          2 * (List.range t1).foldl (fun acc t' => acc + ((List.finRange n).filter (isAllowed t')).length) 0 := by
        have hper : ∀ t' ∈ List.range t1,
            Q.foldl (fun acc e => acc + ((List.finRange n).filter (fun rc => isAllowed t' rc && H.crosses (hufC H B σ t' rc) e)).length) 0 ≤
            2 * ((List.finRange n).filter (isAllowed t')).length := by
          intro t' ht'
          have ht'_lt : t' < t1 := List.mem_range.mp ht'
          rw [sum_crossings_swap]
          have hle := listSum_le ((List.finRange n).filter (isAllowed t'))
            (fun rc => (Q.filter (fun e => H.crosses (hufC H B σ t' rc) e)).length)
            (fun _ => 2)
            (fun rc _ => by simpa using hQ_contig (t' + 1) (by omega) (by omega) rc)
          rw [listSum_const] at hle; omega
        have hsum := listSum_le (List.range t1) _ (fun t' => 2 * ((List.finRange n).filter (isAllowed t')).length) hper
        have hmul : ∀ (xs : List Nat) (f : Nat → Nat),
            xs.foldl (fun acc x => acc + 2 * f x) 0 = 2 * xs.foldl (fun acc x => acc + f x) 0 := by
          intro xs f; induction xs with
          | nil => simp
          | cons a tl ih => rw [listSum_cons, listSum_cons, ih]; omega
        rw [hmul] at hsum; exact hsum
      have hadd_split : (List.range t1).foldl (fun acc t' => acc + Q.foldl (fun acc' e => acc' +
          ((if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) +
           ((List.finRange n).filter (fun rc => isAllowed t' rc && H.crosses (hufC H B σ t' rc) e)).length)) 0) 0 =
        (List.range t1).foldl (fun acc t' => acc + Q.foldl (fun acc' e => acc' +
          if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) 0) 0 +
        (List.range t1).foldl (fun acc t' => acc + Q.foldl (fun acc' e => acc' +
          ((List.finRange n).filter (fun rc => isAllowed t' rc && H.crosses (hufC H B σ t' rc) e)).length) 0) 0 := by
        have hcongr : (List.range t1).foldl (fun acc t' => acc + Q.foldl (fun acc' e => acc' +
            ((if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) +
             ((List.finRange n).filter (fun rc => isAllowed t' rc && H.crosses (hufC H B σ t' rc) e)).length)) 0) 0 =
            (List.range t1).foldl (fun acc t' => acc +
              (Q.foldl (fun acc' e => acc' + if H.touches Sstar e then hufG H B σ (t' + 1) e - hufG H B σ t' e else 0) 0 +
               Q.foldl (fun acc' e => acc' + ((List.finRange n).filter (fun rc => isAllowed t' rc && H.crosses (hufC H B σ t' rc) e)).length) 0)) 0 := by
          congr 1; funext acc t'; rw [listSum_add]
        rw [hcongr, listSum_add]
      omega
    -- Apply Part 2 at t1 - 1 to uStar ∈ Sstar!
    have huStar_act : isActiveVert H B σ (hufF H B σ (t1 - 1)) uStar = true := by
      have heq : hufC H B σ (t1 - 1) uStar = Sstar := (clusterOf_eq_of_mem H _ huStar_S).symm
      simp only [isActiveVert] at hS_act ⊢
      change decide (¬ IsValidCluster H B σ (hufC H B σ (t1 - 1) uStar)) = true
      rw [heq]; exact hS_act
    obtain ⟨U_S, E_S, hUS_u, hUS_sub_u, hES_valid, hUS_reach, hcost_S⟩ := hP2_lt (t1 - 1) (by omega) uStar huStar_act
    have hUS_sub_S : ∀ v, U_S v = true → Sstar v = true := by
      intro v hv
      have heq : hufC H B σ (t1 - 1) uStar = Sstar := (clusterOf_eq_of_mem H _ huStar_S).symm
      rw [← heq]; exact hUS_sub_u v hv
    -- Build H_{t1} = (U1, E1) inside C1 containing u with nonErrCount N E1 + t1 ≤ 2 * HCredit t1 U1!
    let U1 (v : Fin n) : Bool := (v == u) || U_sw v || vertsOfList H Q v || U_S v
    let E1 (e : Fin E) : Bool := E_sw e || Q.contains e || E_S e
    have hU_sw_S_disj : ∀ v, ¬ (U_sw v = true ∧ U_S v = true) := fun v ⟨h1, h2⟩ => by
      have := hUsw_disj_S v h1; rw [hUS_sub_S v h2] at this; cases this
    have hHC_U1 : HCredit H B N t1 U_sw + HCredit H B N t1 U_S ≤ HCredit H B N t1 U1 := by
      rw [← HCredit_add_disjoint H B N t1 U_sw U_S hU_sw_S_disj]
      exact HCredit_mono_set H B N t1 _ U1 (fun v hv => by
        rcases Bool.or_eq_true _ _ |>.mp hv with h1 | h2
        · simp [U1, h1]
        · simp [U1, h2])
    have hNE_E1 : nonErrCount N E1 ≤ nonErrCount N E_sw + Q.length + nonErrCount N E_S := by
      have h1 : nonErrCount N E1 ≤ nonErrCount N (fun e => E_sw e || Q.contains e) + nonErrCount N E_S :=
        nonErrCount_union_le N (fun e => E_sw e || Q.contains e) E_S
      have h2 := nonErrCount_union_le N E_sw (fun e => Q.contains e)
      have h3 := nonErrCount_of_list_le N Q
      omega
    have ht1_eq : t1 - 1 + 1 = t1 := by omega
    rw [ht1_eq] at hcost_S
    have hcost_U1 : nonErrCount N E1 + t1 ≤ 2 * HCredit H B N t1 U1 := by
      have h4 : t1 - 1 + 2 = t1 + 1 := by omega
      rw [h4] at hcost_S
      omega
    -- Check U1 ⊆ C1, E1 valid, and every v ∈ U1 reachable from u in E1!
    have hU1_sub : ∀ v, U1 v = true → C1 v = true := by
      intro v hv
      rcases Bool.or_eq_true _ _ |>.mp hv with h123 | h4
      · rcases Bool.or_eq_true _ _ |>.mp h123 with h12 | h3
        · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
          · simp at h1; subst v; exact clusterOf_self H _ u
          · cases hU0v : U0 v
            · obtain ⟨t', ht', rc, hrc, hrcv⟩ := hUsw_new v h2 hU0v
              obtain ⟨_, _, w0, hU0w0, hrcw0⟩ := hAllow_spec t' ht' rc hrc
              have hw0_Q : vertsOfList H Q w0 = true := (Bool.and_eq_true _ _ |>.mp hU0w0).1
              simp only [vertsOfList, List.any_eq_true] at hw0_Q
              obtain ⟨ew, hewQ, hw0_e⟩ := hw0_Q
              have hr_uStar_w0 : HReach H (hufF H B σ t1) uStar w0 :=
                isHyperpath_verts_reach hQ_path ew hewQ w0 ((H.memE_iff w0 ew).mp hw0_e)
              have hr_w0_v : HReach H (hufF H B σ t1) w0 v :=
                HReach.mono (hufF_mono H B σ (by omega))
                  (HReach.trans (HReach.symm ((clusterOf_iff H _ rc w0).mp hrcw0)) ((clusterOf_iff H _ rc v).mp hrcv))
              exact (clusterOf_iff H _ u v).mpr (HReach.trans (HReach.trans ((clusterOf_iff H _ u uStar).mp (hS_in_C1 uStar huStar_S)) hr_uStar_w0) hr_w0_v)
            · have hv_Q : vertsOfList H Q v = true := (Bool.and_eq_true _ _ |>.mp hU0v).1
              simp only [vertsOfList, List.any_eq_true] at hv_Q
              obtain ⟨ev, hevQ, hv_e⟩ := hv_Q
              have hr_uStar_v : HReach H (hufF H B σ t1) uStar v :=
                isHyperpath_verts_reach hQ_path ev hevQ v ((H.memE_iff v ev).mp hv_e)
              exact (clusterOf_iff H _ u v).mpr (HReach.trans ((clusterOf_iff H _ u uStar).mp (hS_in_C1 uStar huStar_S)) hr_uStar_v)
        · simp only [vertsOfList, List.any_eq_true] at h3
          obtain ⟨ev, hevQ, hv_e⟩ := h3
          have hr_uStar_v : HReach H (hufF H B σ t1) uStar v :=
            isHyperpath_verts_reach hQ_path ev hevQ v ((H.memE_iff v ev).mp hv_e)
          exact (clusterOf_iff H _ u v).mpr (HReach.trans ((clusterOf_iff H _ u uStar).mp (hS_in_C1 uStar huStar_S)) hr_uStar_v)
      · exact hS_in_C1 v (hUS_sub_S v h4)
    have hE1_valid : ∀ e, E1 e = true → (hufF H B σ t1 e = true ∨ N e = true) ∧ H.containedIn U1 e = true := by
      intro e he
      rcases Bool.or_eq_true _ _ |>.mp he with h12 | h3
      · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
        · obtain ⟨hFN, hcont⟩ := hEsw_valid e h1
          exact ⟨hFN, (H.containedIn_iff U1 e).mpr (fun v hv => by simp [U1, (H.containedIn_iff U_sw e).mp hcont v hv])⟩
        · have heQ : e ∈ Q := List.contains_iff_mem.mp h2
          refine ⟨Or.inl (isHyperpath_all_F hQ_path e heQ), (H.containedIn_iff U1 e).mpr (fun v hv => ?_)⟩
          have hvQ : vertsOfList H Q v = true := List.any_eq_true.mpr ⟨e, heQ, (H.memE_iff v e).mpr hv⟩
          simp [U1, hvQ]
      · obtain ⟨hFN, hcont⟩ := hES_valid e h3
        exact ⟨hFN.elim (fun hf => Or.inl (hufF_mono H B σ (by omega) e hf)) Or.inr,
          (H.containedIn_iff U1 e).mpr (fun v hv => by simp [U1, (H.containedIn_iff U_S e).mp hcont v hv])⟩
    have hU1_reach : ∀ v, U1 v = true → HReach H E1 u v := by
      have hQ_to_E1 : ∀ e, Q.contains e = true → E1 e = true := fun e he => by simp only [E1, he, Bool.or_true, Bool.true_or]
      have hQp : IsHyperpath H (fun e' => Q.contains e') uStar u Q := by
        have hsub : ∀ (a b : Fin n) (P : List (Fin E)), IsHyperpath H (hufF H B σ t1) a b P →
            ∀ (L : List (Fin E)), (∀ e ∈ P, e ∈ L) → IsHyperpath H (fun e' => L.contains e') a b P := by
          intro a b P hP L hPL
          induction P generalizing a with
          | nil => exact hP
          | cons e rest ih =>
            cases rest with
            | nil => exact ⟨List.contains_iff_mem.mpr (hPL e (by simp)), hP.2.1, hP.2.2⟩
            | cons e' rest' =>
              obtain ⟨_, ha, mid, hmid, hrest⟩ := hP
              exact ⟨List.contains_iff_mem.mpr (hPL e (by simp)), ha, mid, hmid, ih mid hrest (fun x hx => hPL x (by simp [hx]))⟩
        exact hsub uStar u Q hQ_path Q (fun _ h => h)
      have hreach_uStar : HReach H E1 u uStar := HReach.mono hQ_to_E1 (HReach.symm (isHyperpath_hReach hQp))
      have hQ_reach_u : ∀ v, vertsOfList H Q v = true → HReach H E1 u v := by
        intro v hv
        simp only [vertsOfList, List.any_eq_true] at hv
        obtain ⟨e, heQ, hve⟩ := hv
        exact HReach.trans hreach_uStar (HReach.mono hQ_to_E1 (isHyperpath_verts_reach hQp e heQ v ((H.memE_iff v e).mp hve)))
      intro v hv
      rcases Bool.or_eq_true _ _ |>.mp hv with h123 | h4
      · rcases Bool.or_eq_true _ _ |>.mp h123 with h12 | h3
        · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
          · simp at h1; subst v; exact HReach.refl u
          · obtain ⟨u0, hU0u0, hrsw⟩ := hreach_sw v h2
            have hu0_Q : vertsOfList H Q u0 = true := (Bool.and_eq_true _ _ |>.mp hU0u0).1
            exact HReach.trans (hQ_reach_u u0 hu0_Q) (HReach.mono (fun e he => by simp [E1, he]) hrsw)
        · exact hQ_reach_u v h3
      · exact HReach.trans hreach_uStar (HReach.mono (fun e he => by simp [E1, he]) (hUS_reach v h4))
    -- Finally run cover_chain_active from t1 to t!
    obtain ⟨U', E', hU'u, hU'sub, hE'val, hU'reach, hcost_chain⟩ :=
      cover_chain_active H B N t1 t ht1_le hP1_le u ht1_all U1 E1
        (by simp [U1]) hU1_sub hE1_valid hU1_reach
    exact ⟨U', E', hU'u, hU'sub, hE'val, hU'reach, by omega⟩

/-- **Theorem 3 (Master Strong Induction)**: Parts 1 and 2 hold simultaneously for all `t ≥ 0`. -/
theorem theorem3_master_induction {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool) :
    ∀ t : Nat, Part1Stmt H B N t ∧ Part2Stmt H B N t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have hP1 : Part1Stmt H B N t :=
      part1_step H B N t (fun t' ht' => (ih t' ht').1) (fun t' ht' => (ih t' ht').2)
    have hP2 : Part2Stmt H B N t :=
      part2_step H B N t
        (fun t' ht' => by
          by_cases heq : t' = t
          · subst heq; exact hP1
          · exact (ih t' (by omega)).1)
        (fun t' ht' => (ih t' ht').2)
    exact ⟨hP1, hP2⟩

/-! ### Corollary 4: Single-Cluster & Multi-Cluster Dense Sub-Hypergraph Extraction -/

/-- **Corollary 4(1) (Single-Cluster 2-Terminal Extraction)**:
    For every cluster `C = hufC T r` of `F_T` and any `a, b ∈ C`, there exists a connected sub-hypergraph
    `(U, EH)` inside `C` containing `a, b` with `nonErrCount N EH ≤ 2 * HCredit T U`. -/
theorem corollary4_single_cluster {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (T : Nat) (a b : Fin n) (hreach : HReach H (hufF H B (syndrome H B N) T) a b) :
    ∃ (U : Fin n → Bool) (EH : Fin E → Bool),
      U a = true ∧ U b = true ∧
      (∀ v, U v = true → hufC H B (syndrome H B N) T a v = true) ∧
      (∀ e, EH e = true → H.containedIn U e = true) ∧
      (∀ v, U v = true → HReach H EH a v) ∧
      nonErrCount N EH ≤ 2 * HCredit H B N T U := by
  let σ := syndrome H B N
  have hP1 : ∀ t' < T, Part1Stmt H B N t' := fun t' _ => (theorem3_master_induction H B N t').1
  obtain ⟨Q, hQ_path, hQ_min⟩ := exists_lexMin H B σ T (IsHyperpath H (hufF H B σ T) a b) (isHyperpath_of_hReach hreach)
  let U0 (v : Fin n) : Bool := (v == a) || vertsOfList H Q v
  let isActQ (t' : Nat) (rc : Fin n) : Bool :=
    isClusterRep H (hufF H B σ t') rc &&
    isActiveVert H B σ (hufF H B σ t') rc &&
    (List.finRange n).any (fun v => U0 v && hufC H B σ t' rc v)
  have hAct_spec : ∀ t' < T, ∀ rc, isActQ t' rc = true →
      isClusterRep H (hufF H B σ t') rc = true ∧
      isActiveVert H B σ (hufF H B σ t') rc = true ∧
      ∃ v, U0 v = true ∧ hufC H B σ t' rc v = true := by
    intro t' _ rc hrc
    simp only [isActQ, Bool.and_eq_true, List.any_eq_true] at hrc
    obtain ⟨⟨h1, h2⟩, v, _, hv0, hcv⟩ := hrc
    exact ⟨h1, h2, v, hv0, hcv⟩
  obtain ⟨U_sw, E_sw, hUsw_sub, hUsw_new, hEsw_valid, hreach_sw, hcost_sw⟩ :=
    sweep_clusters_multi_round H B N T hP1 U0 isActQ hAct_spec
  -- Growth bound: Q.length ≤ total_active_clusters_touching_Q!
  have hQ_len_bound : Q.length ≤
      (List.range T).foldl (fun acc t' => acc + ((List.finRange n).filter (isActQ t')).length) 0 := by
    have hlb := path_growth_lower_bound H B σ T Q (isHyperpath_all_F hQ_path)
    have hper : ∀ t' ∈ List.range T,
        Q.foldl (fun acc e => acc + (hufG H B σ (t' + 1) e - hufG H B σ t' e)) 0 ≤
        2 * ((List.finRange n).filter (isActQ t')).length := by
      intro t' ht'
      have ht'_lt : t' < T := List.mem_range.mp ht'
      have hle1 : Q.foldl (fun acc e => acc + (hufG H B σ (t' + 1) e - hufG H B σ t' e)) 0 ≤
          Q.foldl (fun acc e => acc + ((List.finRange n).filter (fun rc => isActQ t' rc && H.crosses (hufC H B σ t' rc) e)).length) 0 := by
        apply listSum_le Q
        intro e heQ
        refine Nat.le_trans (hufG_step_diff_le_activeCount H B σ t' e) ?_
        unfold activeCrossCount
        apply length_subset_le _ _ ((List.nodup_finRange n).filter _)
        intro rc hrc
        simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at hrc ⊢
        obtain ⟨⟨hrep, hact⟩, hcross⟩ := hrc
        refine ⟨?_, hcross⟩
        simp only [isActQ, Bool.and_eq_true, List.any_eq_true]
        obtain ⟨⟨v_in, hv_in_e, hv_in_rc⟩, _⟩ := (H.crosses_iff _ e).mp hcross
        have hv_U0 : U0 v_in = true := by
          simp only [U0, vertsOfList, Bool.or_eq_true, List.any_eq_true]
          exact Or.inr ⟨e, heQ, (H.memE_iff v_in e).mpr hv_in_e⟩
        exact ⟨⟨hrep, hact⟩, ⟨v_in, List.mem_finRange v_in, hv_U0, hv_in_rc⟩⟩
      rw [sum_crossings_swap] at hle1
      have hle2 := listSum_le ((List.finRange n).filter (isActQ t'))
        (fun rc => (Q.filter (fun e => H.crosses (hufC H B σ t' rc) e)).length)
        (fun _ => 2)
        (fun rc _ => by simpa using lex_min_contiguity H B σ T (t' + 1) (by omega) (by omega) a b Q hQ_path hQ_min rc)
      rw [listSum_const] at hle2; omega
    have hsum := listSum_le (List.range T) _ (fun t' => 2 * ((List.finRange n).filter (isActQ t')).length) hper
    have hmul : ∀ (xs : List Nat) (f : Nat → Nat),
        xs.foldl (fun acc x => acc + 2 * f x) 0 = 2 * xs.foldl (fun acc x => acc + f x) 0 := by
      intro xs f; induction xs with
      | nil => simp
      | cons x tl ih => rw [listSum_cons, listSum_cons, ih]; omega
    rw [hmul] at hsum; omega
  let EH (e : Fin E) : Bool := E_sw e || Q.contains e
  have hNE_le : nonErrCount N EH ≤ nonErrCount N E_sw + Q.length := by
    have h1 : nonErrCount N EH ≤ nonErrCount N E_sw + nonErrCount N (fun e => Q.contains e) :=
      nonErrCount_union_le N E_sw (fun e => Q.contains e)
    have h2 := nonErrCount_of_list_le N Q
    omega
  have hb_U0 : U0 b = true := by
    cases Q with
    | nil =>
      simp only [IsHyperpath] at hQ_path
      rw [← hQ_path]; simp [U0]
    | cons e rest =>
      have hlast : ∀ (x : Fin n) (P : List (Fin E)), P ≠ [] → IsHyperpath H (hufF H B σ T) x b P →
          ∃ e' ∈ P, b ∈ H.verts e' := by
        intro x P hne hP
        induction P generalizing x with
        | nil => exact False.elim (hne rfl)
        | cons hd tl ih =>
          cases tl with
          | nil => exact ⟨hd, by simp, hP.2.2⟩
          | cons hd2 tl2 =>
            obtain ⟨_, _, mid, _, hrest⟩ := hP
            obtain ⟨e', he', hb'⟩ := ih mid (by simp) hrest
            exact ⟨e', by simp [he'], hb'⟩
      obtain ⟨e', he', hb'⟩ := hlast a (e :: rest) (by simp) hQ_path
      simp only [U0, vertsOfList, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨e', he', (H.memE_iff b e').mpr hb'⟩
  have hU0_in_C : ∀ v, U0 v = true → hufC H B σ T a v = true := by
    intro v hv
    rcases Bool.or_eq_true _ _ |>.mp hv with h1 | h2
    · simp at h1; subst v; exact clusterOf_self H _ a
    · simp only [vertsOfList, List.any_eq_true] at h2
      obtain ⟨e, heQ, hve⟩ := h2
      exact (clusterOf_iff H _ a v).mpr (isHyperpath_verts_reach hQ_path e heQ v ((H.memE_iff v e).mp hve))
  refine ⟨U_sw, EH, hUsw_sub a (by simp [U0]), hUsw_sub b hb_U0, ?_, ?_, ?_, by omega⟩
  · intro v hv
    cases hU0v : U0 v
    · obtain ⟨t', ht', rc, hrc, hrcv⟩ := hUsw_new v hv hU0v
      obtain ⟨_, _, w0, hU0w0, hrcw0⟩ := hAct_spec t' ht' rc hrc
      have hr_w0_v : HReach H (hufF H B σ T) w0 v :=
        HReach.mono (hufF_mono H B σ (by omega))
          (HReach.trans (HReach.symm ((clusterOf_iff H _ rc w0).mp hrcw0)) ((clusterOf_iff H _ rc v).mp hrcv))
      exact (clusterOf_iff H _ a v).mpr (HReach.trans ((clusterOf_iff H _ a w0).mp (hU0_in_C w0 hU0w0)) hr_w0_v)
    · exact hU0_in_C v hU0v
  · intro e he
    rcases Bool.or_eq_true _ _ |>.mp he with h1 | h2
    · exact (hEsw_valid e h1).2
    · have heQ : e ∈ Q := List.contains_iff_mem.mp h2
      refine (H.containedIn_iff U_sw e).mpr (fun v hv => hUsw_sub v ?_)
      simp only [U0, vertsOfList, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨e, heQ, (H.memE_iff v e).mpr hv⟩
  · have hQ_to_EH : ∀ e, Q.contains e = true → EH e = true := fun e he => by simp only [EH, he, Bool.or_true]
    have hQp : IsHyperpath H (fun e' => Q.contains e') a b Q := by
      have hsub : ∀ (x y : Fin n) (P : List (Fin E)), IsHyperpath H (hufF H B σ T) x y P →
          ∀ (L : List (Fin E)), (∀ e ∈ P, e ∈ L) → IsHyperpath H (fun e' => L.contains e') x y P := by
        intro x y P hP L hPL
        induction P generalizing x with
        | nil => exact hP
        | cons e rest ih =>
          cases rest with
          | nil => exact ⟨List.contains_iff_mem.mpr (hPL e (by simp)), hP.2.1, hP.2.2⟩
          | cons e' rest' =>
            obtain ⟨_, hx, mid, hmid, hrest⟩ := hP
            exact ⟨List.contains_iff_mem.mpr (hPL e (by simp)), hx, mid, hmid, ih mid hrest (fun z hz => hPL z (by simp [hz]))⟩
      exact hsub a b Q hQ_path Q (fun _ h => h)
    intro v hv
    obtain ⟨u0, hU0u0, hrsw⟩ := hreach_sw v hv
    have hr_au0 : HReach H EH a u0 := by
      rcases Bool.or_eq_true _ _ |>.mp hU0u0 with h1 | h2
      · simp at h1; subst u0; exact HReach.refl a
      · simp only [vertsOfList, List.any_eq_true] at h2
        obtain ⟨e, heQ, hu0e⟩ := h2
        exact HReach.mono hQ_to_EH (isHyperpath_verts_reach hQp e heQ u0 ((H.memE_iff u0 e).mp hu0e))
    exact HReach.trans hr_au0 (HReach.mono (fun e he => by simp [EH, he]) hrsw)

/-- **Corollary 4(2) (Multi-Cluster Dense Connected Sub-Hypergraph Extraction)**:
    Given ANY hyperpath `P` from `a` to `b` using edges in `M ∪ N` where every `e ∈ M` lies inside
    some final HUF cluster of `F_T`, there exists a connected sub-hypergraph `E* : Fin E → Bool`
    connecting `a` to `b` such that:
    `|E*| ≤ (4 * H.w + 1) * |E* ∩ N|`. -/
theorem corollary4_multi_cluster {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (N M : Fin E → Bool)
    (T : Nat)
    (hM_local : ∀ e : Fin E, M e = true → ∃ r : Fin n, H.containedIn (hufC H B (syndrome H B N) T r) e = true)
    (a b : Fin n) (hreach : HReach H (fun e => M e || N e) a b) :
    ∃ (E_star : Fin E → Bool),
      HReach H E_star a b ∧
      (∀ e : Fin E, E_star e = true → ∃ v ∈ H.verts e, HReach H E_star a v) ∧
      ((List.finRange E).filter E_star).length ≤
        (4 * H.w + 1) * ((List.finRange E).filter (fun e => E_star e && N e)).length := by
  let σ := syndrome H B N
  -- A sequence of vertices `vs` is a valid cluster-chain from `a` to `b` if consecutive vertices are
  -- either in the same final cluster of `F_T` or joined by an error edge `e ∈ N`.
  -- Extract a SHORTEST sequence of distinct clusters `r₁, ..., r_k` from `hufC T a` to `hufC T b`
  -- connected by error edges `e_i ∈ N`!
  -- Induct on the length of a cluster-hop list `xs : List (Fin n × Fin n)` (pairs `(a_i, b_i)` in distinct clusters)!
  have hchain_ex : ∃ (segs : List (Fin n × Fin n)) (errs : List (Fin E)) (hne : 0 < segs.length),
      (segs[0]'hne).1 = a ∧
      (segs[segs.length - 1]'(by omega)).2 = b ∧
      (∀ p ∈ segs, HReach H (hufF H B σ T) p.1 p.2) ∧
      (∀ i j (hi : i < segs.length) (hj : j < segs.length), i ≠ j →
        ∀ v, ¬ (hufC H B σ T (segs[i]).1 v = true ∧ hufC H B σ T (segs[j]).1 v = true)) ∧
      (∀ e ∈ errs, N e = true) ∧
      (∀ i (hi : i + 1 < segs.length), ∃ e ∈ errs, (segs[i]).2 ∈ H.verts e ∧ (segs[i + 1]).1 ∈ H.verts e) := by
    have hraw : ∃ (segs : List (Fin n × Fin n)) (errs : List (Fin E)) (hne : 0 < segs.length),
        (segs[0]'hne).1 = a ∧
        (segs[segs.length - 1]'(by omega)).2 = b ∧
        (∀ p ∈ segs, HReach H (hufF H B σ T) p.1 p.2) ∧
        (∀ e ∈ errs, N e = true) ∧
        (∀ i (hi : i + 1 < segs.length), ∃ e ∈ errs, (segs[i]).2 ∈ H.verts e ∧ (segs[i + 1]).1 ∈ H.verts e) := by
      induction hreach with
      | refl =>
        exact ⟨[(a, a)], [], by simp, rfl, rfl, fun p hp => by simp at hp; subst hp; exact HReach.refl a,
          fun _ h => False.elim (List.not_mem_nil h), fun i hi => by simp at hi⟩
      | @step v w e _ hMN hv hw ih =>
        obtain ⟨segs, errs, hne, hhd, hlast, hseg, herr, hlink⟩ := ih
        have hsplit_last : ∃ init last, segs = init ++ [last] := by
          cases hrev : segs.reverse with
          | nil =>
            have : segs.length = 0 := by rw [← List.length_reverse, hrev]; rfl
            omega
          | cons l rinit => exact ⟨rinit.reverse, l, by rw [← List.reverse_reverse segs, hrev]; simp⟩
        obtain ⟨init, ⟨lx, ly⟩, rfl⟩ := hsplit_last
        have hly : ly = v := by
          have hidx : (init ++ [(lx, ly)]).length - 1 = init.length := by simp
          have hge : (init ++ [(lx, ly)])[(init ++ [(lx, ly)]).length - 1]'(by omega) = (lx, ly) := by
            simp [hidx]
          rw [hge] at hlast; exact hlast
        subst ly
        rcases Bool.or_eq_true _ _ |>.mp hMN with hMe | hNe
        · obtain ⟨r, hr⟩ := hM_local e hMe
          have hrv : hufC H B σ T r v = true := (H.containedIn_iff _ e).mp hr v hv
          have hrw : hufC H B σ T r w = true := (H.containedIn_iff _ e).mp hr w hw
          have hr_vw : HReach H (hufF H B σ T) v w :=
            HReach.trans (HReach.symm ((clusterOf_iff H _ r v).mp hrv)) ((clusterOf_iff H _ r w).mp hrw)
          refine ⟨init ++ [(lx, w)], errs, by simp, ?_, ?_, ?_, herr, ?_⟩
          · cases init with
            | nil => simpa using hhd
            | cons p pt => simpa using hhd
          · have hidx : (init ++ [(lx, w)]).length - 1 = init.length := by simp
            simp [hidx]
          · intro p hp
            rcases List.mem_append.mp hp with h1 | h2
            · exact hseg p (List.mem_append_left _ h1)
            · simp at h2; subst h2
              exact HReach.trans (hseg (lx, v) (by simp)) hr_vw
          · intro i hi
            simp only [List.length_append, List.length_cons, List.length_nil] at hi
            have hi' : i + 1 < (init ++ [(lx, v)]).length := by simp; omega
            obtain ⟨e0, he0, h1, h2⟩ := hlink i hi'
            refine ⟨e0, he0, ?_, ?_⟩
            · have hlt : i < init.length := by omega
              simpa [List.getElem_append_left hlt] using h1
            · by_cases heq : i + 1 < init.length
              · simpa [List.getElem_append_left heq] using h2
              · have heq2 : i + 1 = init.length := by omega
                have h2' : (init ++ [(lx, v)])[init.length]'(by simp) = (lx, v) := by simp
                have h2'' : (init ++ [(lx, w)])[init.length]'(by simp) = (lx, w) := by simp
                simp only [heq2, h2'] at h2; simp only [heq2, h2'']; exact h2
        · refine ⟨(init ++ [(lx, v)]) ++ [(w, w)], e :: errs, by simp, ?_, ?_, ?_, ?_, ?_⟩
          · cases init with
            | nil => simpa using hhd
            | cons p pt => simpa using hhd
          · have hidx : ((init ++ [(lx, v)]) ++ [(w, w)]).length - 1 = (init ++ [(lx, v)]).length := by simp
            simp [hidx]
          · intro p hp
            rcases List.mem_append.mp hp with h1 | h2
            · exact hseg p h1
            · simp at h2; subst h2; exact HReach.refl w
          · intro e' he'
            rcases List.mem_cons.mp he' with rfl | ht
            · exact hNe
            · exact herr e' ht
          · intro i hi
            simp only [List.length_append, List.length_cons, List.length_nil] at hi
            by_cases hlt : i + 1 < (init ++ [(lx, v)]).length
            · obtain ⟨e0, he0, h1, h2⟩ := hlink i hlt
              refine ⟨e0, List.mem_cons_of_mem e he0, ?_, ?_⟩
              · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt)]; exact h1
              · rw [List.getElem_append_left hlt]; exact h2
            · have hi_eq : i = init.length := by simp at hlt; omega
              refine ⟨e, by simp, ?_, ?_⟩
              · have h1 : ((init ++ [(lx, v)]) ++ [(w, w)])[init.length]'(by simp) = (lx, v) := by
                  rw [List.getElem_append_left (by simp)]; simp
                simp only [hi_eq, h1]; exact hv
              · have h2 : ((init ++ [(lx, v)]) ++ [(w, w)])[init.length + 1]'(by simp) = (w, w) := by
                  rw [List.getElem_append_right (by simp)]
                  have : init.length + 1 - (init ++ [(lx, v)]).length = 0 := by simp
                  simp [this]
                simp only [hi_eq, h2]; exact hw
    suffices hmin : ∀ k, (∃ (segs : List (Fin n × Fin n)) (errs : List (Fin E)) (hne : 0 < segs.length),
        segs.length = k ∧
        (segs[0]'hne).1 = a ∧ (segs[segs.length - 1]'(by omega)).2 = b ∧
        (∀ p ∈ segs, HReach H (hufF H B σ T) p.1 p.2) ∧
        (∀ e ∈ errs, N e = true) ∧
        (∀ i (hi : i + 1 < segs.length), ∃ e ∈ errs, (segs[i]).2 ∈ H.verts e ∧ (segs[i + 1]).1 ∈ H.verts e)) →
        ∃ (segs : List (Fin n × Fin n)) (errs : List (Fin E)) (hne : 0 < segs.length),
          (segs[0]'hne).1 = a ∧ (segs[segs.length - 1]'(by omega)).2 = b ∧
          (∀ p ∈ segs, HReach H (hufF H B σ T) p.1 p.2) ∧
          (∀ i j (hi : i < segs.length) (hj : j < segs.length), i ≠ j →
            ∀ v, ¬ (hufC H B σ T (segs[i]).1 v = true ∧ hufC H B σ T (segs[j]).1 v = true)) ∧
          (∀ e ∈ errs, N e = true) ∧
          (∀ i (hi : i + 1 < segs.length), ∃ e ∈ errs, (segs[i]).2 ∈ H.verts e ∧ (segs[i + 1]).1 ∈ H.verts e) by
      obtain ⟨segs, errs, hne, h1, h2, h3, h4, h5⟩ := hraw
      exact hmin segs.length ⟨segs, errs, hne, rfl, h1, h2, h3, h4, h5⟩
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rintro ⟨segs, errs, hne, rfl, hhd, hlast, hseg, herr, hlink⟩
      by_cases hdisj : ∀ i j (hi : i < segs.length) (hj : j < segs.length), i ≠ j →
          ∀ v, ¬ (hufC H B σ T (segs[i]).1 v = true ∧ hufC H B σ T (segs[j]).1 v = true)
      · exact ⟨segs, errs, hne, hhd, hlast, hseg, hdisj, herr, hlink⟩
      · have hex : ∃ (i j : Nat) (hi : i < segs.length) (hj : j < segs.length), i < j ∧
            ∃ v, hufC H B σ T (segs[i]).1 v = true ∧ hufC H B σ T (segs[j]).1 v = true := by
          apply Classical.byContradiction; intro hno
          apply hdisj; intro i j hi hj hne_ij v ⟨h1, h2⟩
          by_cases hlt : i < j
          · exact hno ⟨i, j, hi, hj, hlt, v, h1, h2⟩
          · exact hno ⟨j, i, hj, hi, by omega, v, h2, h1⟩
        obtain ⟨i, j, hi, hj, hij, v, hv_i, hv_j⟩ := hex
        let merged : Fin n × Fin n := ((segs[i]).1, (segs[j]).2)
        let segs' := segs.take i ++ [merged] ++ segs.drop (j + 1)
        have hti : (segs.take i).length = i := List.length_take_of_le (by omega)
        have hlen_s' : segs'.length = i + 1 + (segs.length - (j + 1)) := by simp [segs', hti]; omega
        have hlen' : segs'.length < segs.length := by omega
        have hne' : 0 < segs'.length := by omega
        have hmerged_reach : HReach H (hufF H B σ T) merged.1 merged.2 := by
          have hr1 : HReach H (hufF H B σ T) (segs[i]).1 (segs[j]).1 :=
            HReach.trans ((clusterOf_iff H _ _ v).mp hv_i) (HReach.symm ((clusterOf_iff H _ _ v).mp hv_j))
          exact HReach.trans hr1 (hseg (segs[j]) (List.getElem_mem hj))
        apply ih segs'.length hlen'
        refine ⟨segs', errs, hne', rfl, ?_, ?_, ?_, herr, ?_⟩
        · cases i with
          | zero => simp [segs', merged, hhd]
          | succ i' =>
            have h0 : 0 < (segs.take (i' + 1)).length := by omega
            simp only [segs', List.append_assoc, List.getElem_append_left h0, List.getElem_take]
            exact hhd
        · by_cases hj_last : j + 1 = segs.length
          · have hdrop : segs.drop (j + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
            have hidx : segs'.length - 1 = i := by omega
            have hge : segs'[segs'.length - 1]'(by omega) = merged := by
              simp [segs', hdrop]
            rw [hge]; simp only [merged]
            have hjeq : j = segs.length - 1 := by omega
            simpa [hjeq] using hlast
          · have hge : segs'[segs'.length - 1]'(by omega) = segs[segs.length - 1]'(by omega) := by
              simp only [segs']
              rw [List.getElem_append_right (by simp [hti]; omega), List.getElem_drop]
              congr 1; simp [hti]; omega
            rw [hge]; exact hlast
        · intro p hp
          simp only [segs', List.mem_append, List.mem_singleton] at hp
          rcases hp with (h1 | rfl) | h3
          · exact hseg p (List.mem_of_mem_take h1)
          · exact hmerged_reach
          · exact hseg p (List.mem_of_mem_drop h3)
        · intro idx hidx
          by_cases h1 : idx + 1 < i
          · obtain ⟨e0, he0, ha0, hb0⟩ := hlink idx (by omega)
            refine ⟨e0, he0, ?_, ?_⟩
            · have : segs'[idx] = segs[idx] := by
                simp only [segs', List.append_assoc, List.getElem_append_left (by omega : idx < (segs.take i).length), List.getElem_take]
              rw [this]; exact ha0
            · have : segs'[idx + 1] = segs[idx + 1] := by
                simp only [segs', List.append_assoc, List.getElem_append_left (by omega : idx + 1 < (segs.take i).length), List.getElem_take]
              rw [this]; exact hb0
          · by_cases h2 : idx + 1 = i
            · obtain ⟨e0, he0, ha0, hb0⟩ := hlink idx (by omega)
              refine ⟨e0, he0, ?_, ?_⟩
              · have : segs'[idx] = segs[idx] := by
                  simp only [segs', List.append_assoc, List.getElem_append_left (by omega : idx < (segs.take i).length), List.getElem_take]
                rw [this]; exact ha0
              · have : segs'[idx + 1] = merged := by
                  simp only [segs', List.append_assoc]
                  rw [List.getElem_append_right (by omega : (segs.take i).length ≤ idx + 1)]
                  have hsub : idx + 1 - (segs.take i).length = 0 := by omega
                  simp only [hsub, List.cons_append, List.getElem_cons_zero]
                rw [this]; simp only [merged]; simpa [h2] using hb0
            · by_cases h3 : idx = i
              · obtain ⟨e0, he0, ha0, hb0⟩ := hlink j (by omega)
                refine ⟨e0, he0, ?_, ?_⟩
                · have : segs'[idx] = merged := by
                    simp only [segs', List.append_assoc]
                    rw [List.getElem_append_right (by omega : (segs.take i).length ≤ idx)]
                    have hsub : idx - (segs.take i).length = 0 := by omega
                    simp only [hsub, List.cons_append, List.getElem_cons_zero]
                  rw [this]; exact ha0
                · have : segs'[idx + 1] = segs[j + 1] := by
                    simp only [segs']
                    rw [List.getElem_append_right (by simp [hti]; omega), List.getElem_drop]
                    congr 1; simp [hti]; omega
                  rw [this]; exact hb0
              · let orig := j + (idx - i)
                obtain ⟨e0, he0, ha0, hb0⟩ := hlink orig (by omega)
                refine ⟨e0, he0, ?_, ?_⟩
                · have : segs'[idx] = segs[orig] := by
                    simp only [segs']
                    rw [List.getElem_append_right (by simp [hti]; omega), List.getElem_drop]
                    congr 1; simp [hti, orig]; omega
                  rw [this]; exact ha0
                · have : segs'[idx + 1] = segs[orig + 1] := by
                    simp only [segs']
                    rw [List.getElem_append_right (by simp [hti]; omega), List.getElem_drop]
                    congr 1; simp [hti, orig]; omega
                  rw [this]; exact hb0
  obtain ⟨segs, errs, hne, hhd, hlast, hseg, hdisj, herr, hlink⟩ := hchain_ex
  have hbuild : ∀ (k : Nat) (hk : 1 ≤ k) (hkle : k ≤ segs.length),
      ∃ (Ub : Fin n → Bool) (Eb : Fin E → Bool),
        Ub a = true ∧ Ub (segs[k - 1]'(by omega)).2 = true ∧
        (∀ v, Ub v = true → ∃ (i : Nat) (hi : i < k), hufC H B σ T (segs[i]'(by omega)).1 v = true) ∧
        (∀ e, Eb e = true → H.containedIn Ub e = true ∨ N e = true) ∧
        (∀ v, Ub v = true → HReach H Eb a v) ∧
        (∀ e, Eb e = true → ∃ v ∈ H.verts e, HReach H Eb a v) ∧
        nonErrCount N Eb ≤ 2 * HCredit H B N T Ub := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k' ih =>
      intro _ hkle
      cases k' with
      | zero =>
        have h0 : 0 < segs.length := by omega
        obtain ⟨U0, E0, hU0a, hU0b, hU0sub, hE0sub, hU0reach, hcost0⟩ :=
          corollary4_single_cluster H B N T (segs[0]'h0).1 (segs[0]'h0).2 (hseg (segs[0]'h0) (List.getElem_mem h0))
        refine ⟨U0, E0, by rwa [← hhd], hU0b, fun v hv => ⟨0, by omega, hU0sub v hv⟩,
          fun e he => Or.inl (hE0sub e he), fun v hv => by rw [← hhd]; exact hU0reach v hv, ?_, hcost0⟩
        intro e he
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil (H.verts e) (H.verts_nonempty e)
        have hUv : U0 v = true := (H.containedIn_iff U0 e).mp (hE0sub e he) v hv
        exact ⟨v, hv, by rw [← hhd]; exact hU0reach v hUv⟩
      | succ m =>
        obtain ⟨Uprev, Eprev, hUp_a, hUp_end, hUp_sub, hEp_sub, hUp_reach, hEp_conn, hcost_prev⟩ :=
          ih (by omega) (by omega)
        have hidx : m + 1 < segs.length := by omega
        obtain ⟨e_link, he_link_mem, hv1, hv2⟩ := hlink m (by omega)
        have he_link_N : N e_link = true := herr e_link he_link_mem
        obtain ⟨Uk, Ek, hUk_a, hUk_b, hUk_sub, hEk_sub, hUk_reach, hcost_k⟩ :=
          corollary4_single_cluster H B N T (segs[m + 1]'hidx).1 (segs[m + 1]'hidx).2 (hseg (segs[m + 1]'hidx) (List.getElem_mem hidx))
        let Ub (v : Fin n) : Bool := Uprev v || Uk v
        let Eb (e : Fin E) : Bool := Eprev e || (e == e_link) || Ek e
        have hdisj_U : ∀ v, ¬ (Uprev v = true ∧ Uk v = true) := by
          intro v ⟨h1, h2⟩
          obtain ⟨i, hi, hCi⟩ := hUp_sub v h1
          exact hdisj i (m + 1) (by omega) hidx (by omega) v ⟨hCi, hUk_sub v h2⟩
        have hHC_add : HCredit H B N T Ub = HCredit H B N T Uprev + HCredit H B N T Uk :=
          HCredit_add_disjoint H B N T Uprev Uk hdisj_U
        have hNE_le : nonErrCount N Eb ≤ nonErrCount N Eprev + nonErrCount N Ek := by
          have h1 : nonErrCount N Eb ≤ nonErrCount N (fun e => Eprev e || (e == e_link)) + nonErrCount N Ek :=
            nonErrCount_union_le N (fun e => Eprev e || (e == e_link)) Ek
          have h2 := nonErrCount_add_err N Eprev e_link he_link_N
          omega
        have hreach_new_start : HReach H Eb a (segs[m + 1]'hidx).1 :=
          HReach.step (HReach.mono (fun e he => by simp [Eb, he]) (hUp_reach _ hUp_end))
            (by simp [Eb]) hv1 hv2
        refine ⟨Ub, Eb, by simp [Ub, hUp_a], by simp [Ub, hUk_b], ?_, ?_, ?_, ?_, by omega⟩
        · intro v hv
          rcases Bool.or_eq_true _ _ |>.mp hv with h1 | h2
          · obtain ⟨i, hi, hCi⟩ := hUp_sub v h1; exact ⟨i, by omega, hCi⟩
          · exact ⟨m + 1, by omega, hUk_sub v h2⟩
        · intro e he
          rcases Bool.or_eq_true _ _ |>.mp he with h12 | h3
          · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
            · rcases hEp_sub e h1 with hc | hN
              · exact Or.inl ((H.containedIn_iff Ub e).mpr (fun v hv => by simp [Ub, (H.containedIn_iff Uprev e).mp hc v hv]))
              · exact Or.inr hN
            · simp at h2; subst e; exact Or.inr he_link_N
          · exact Or.inl ((H.containedIn_iff Ub e).mpr (fun v hv => by simp [Ub, (H.containedIn_iff Uk e).mp (hEk_sub e h3) v hv]))
        · intro v hv
          rcases Bool.or_eq_true _ _ |>.mp hv with h1 | h2
          · exact HReach.mono (fun e he => by simp [Eb, he]) (hUp_reach v h1)
          · exact HReach.trans hreach_new_start (HReach.mono (fun e he => by simp [Eb, he]) (hUk_reach v h2))
        · intro e he
          rcases Bool.or_eq_true _ _ |>.mp he with h12 | h3
          · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
            · obtain ⟨v, hv, hr⟩ := hEp_conn e h1
              exact ⟨v, hv, HReach.mono (fun e' he' => by simp [Eb, he']) hr⟩
            · simp at h2; subst e
              exact ⟨(segs[m]'(by omega)).2, hv1, HReach.mono (fun e' he' => by simp [Eb, he']) (hUp_reach _ hUp_end)⟩
          · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil (H.verts e) (H.verts_nonempty e)
            have hUkv : Uk v = true := (H.containedIn_iff Uk e).mp (hEk_sub e h3) v hv
            exact ⟨v, hv, HReach.trans hreach_new_start (HReach.mono (fun e' he' => by simp [Eb, he']) (hUk_reach v hUkv))⟩
  obtain ⟨Ub, Eb, hUb_a, hUb_end, _, hEb_sub, hUb_reach_all, hEb_conn, hcost_b⟩ :=
    hbuild segs.length hne (Nat.le_refl _)
  rw [hlast] at hUb_end
  have hEb_reach : HReach H Eb a b := hUb_reach_all b hUb_end
  let E_star (e : Fin E) : Bool := Eb e || (N e && H.touches Ub e)
  have hnonerr_eq : nonErrCount N E_star = nonErrCount N Eb := by
    unfold nonErrCount; congr 1; apply List.filter_congr; intro e _
    cases h1 : Eb e <;> cases h2 : N e <;> simp [E_star, h1, h2]
  have hNUb_le : ((List.finRange E).filter (fun e => N e && H.touches Ub e)).length ≤
      ((List.finRange E).filter (fun e => E_star e && N e)).length := by
    apply length_subset_le _ _ ((List.nodup_finRange E).filter _)
    intro e he
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at he ⊢
    exact ⟨by simp [E_star, he.1, he.2], he.1⟩
  have hHC_ub := HCredit_le_two_w_N H B N T Ub
  have hsplit_Estar : ((List.finRange E).filter E_star).length =
      nonErrCount N E_star + ((List.finRange E).filter (fun e => E_star e && N e)).length := by
    unfold nonErrCount
    rw [← finSum_filter_eq, ← finSum_filter_eq, ← finSum_filter_eq, ← finSum_add]
    congr 1; funext e
    cases E_star e <;> cases N e <;> rfl
  refine ⟨E_star, HReach.mono (fun e he => by simp [E_star, he]) hEb_reach, ?_, ?_⟩
  · intro e he
    rcases Bool.or_eq_true _ _ |>.mp he with h1 | h2
    · obtain ⟨v, hv, hr⟩ := hEb_conn e h1
      exact ⟨v, hv, HReach.mono (fun e' he' => by simp [E_star, he']) hr⟩
    · have ht := (Bool.and_eq_true _ _ |>.mp h2).2
      obtain ⟨v, hve, hUbv⟩ := (H.touches_iff Ub e).mp ht
      exact ⟨v, hve, HReach.mono (fun e' he' => by simp [E_star, he']) (hUb_reach_all v hUbv)⟩
  · have h4w : 2 * (2 * H.w) = 4 * H.w := by omega
    have hmul := Nat.mul_le_mul_left (4 * H.w) hNUb_le
    have hstep1 : nonErrCount N E_star ≤ 4 * H.w * ((List.finRange E).filter (fun e => N e && H.touches Ub e)).length := by
      have : nonErrCount N Eb ≤ 2 * (2 * H.w * ((List.finRange E).filter (fun e => N e && H.touches Ub e)).length) :=
        Nat.le_trans hcost_b (Nat.mul_le_mul_left 2 hHC_ub)
      rw [hnonerr_eq]; rw [← Nat.mul_assoc, h4w] at this; exact this
    have hstep2 := Nat.le_trans hstep1 hmul
    rw [hsplit_Estar, Nat.add_mul, Nat.one_mul]
    omega

/-! ### Parallel-Edge / Deduplication Invariance of Exact-Validity HUF -/

/-- **Parallel-Edge Invariance**: If two hypergraphs `H₁, H₂` on the same vertex set `Fin n`
    have the exact same set of hyperedge vertex-sets (e.g., `H₁` is a mechanism-indexed hypergraph
    and `H₂` is its vertex-set-deduplicated detector hypergraph), then for every boundary `B` and
    syndrome `σ`, exact-validity HUF produces:
    (1) identical cluster validity `IsValidCluster H₁ B σ C ↔ IsValidCluster H₂ B σ C`,
    (2) identical growth counters `hufG H₁ B σ t e₁ = hufG H₂ B σ t e₂` for matching edges, and
    (3) identical clusters `hufC H₁ B σ t v = hufC H₂ B σ t v` at every synchronous round `t`. -/
theorem huf_parallel_edge_invariance {n E₁ E₂ : Nat}
    (H₁ : FinHypergraph n E₁) (H₂ : FinHypergraph n E₂)
    (B σ : Fin n → Bool)
    (h12 : ∀ e₁ : Fin E₁, ∃ e₂ : Fin E₂, ∀ v : Fin n, v ∈ H₁.verts e₁ ↔ v ∈ H₂.verts e₂)
    (h21 : ∀ e₂ : Fin E₂, ∃ e₁ : Fin E₁, ∀ v : Fin n, v ∈ H₂.verts e₂ ↔ v ∈ H₁.verts e₁) :
    (∀ C : Fin n → Bool, IsValidCluster H₁ B σ C ↔ IsValidCluster H₂ B σ C) ∧
    (∀ t : Nat,
      (∀ e₁ e₂, (∀ v, v ∈ H₁.verts e₁ ↔ v ∈ H₂.verts e₂) → hufG H₁ B σ t e₁ = hufG H₂ B σ t e₂) ∧
      (∀ v : Fin n, hufC H₁ B σ t v = hufC H₂ B σ t v)) := by
  -- Helper: same vertex set implies same `memE`, `containedIn`, `crosses`
  have hmem_eq : ∀ e₁ e₂, (∀ v, v ∈ H₁.verts e₁ ↔ v ∈ H₂.verts e₂) → ∀ v, H₁.memE v e₁ = H₂.memE v e₂ := by
    intro e₁ e₂ heq v
    apply Bool.eq_iff_iff.mpr
    unfold FinHypergraph.memE
    rw [List.contains_iff_mem, List.contains_iff_mem]
    exact heq v
  have hcont_eq : ∀ C e₁ e₂, (∀ v, v ∈ H₁.verts e₁ ↔ v ∈ H₂.verts e₂) →
      H₁.containedIn C e₁ = H₂.containedIn C e₂ := by
    intro C e₁ e₂ heq
    apply Bool.eq_iff_iff.mpr
    rw [H₁.containedIn_iff, H₂.containedIn_iff]
    constructor
    · intro h v hv; exact h v ((heq v).mpr hv)
    · intro h v hv; exact h v ((heq v).mp hv)
  have hcross_eq : ∀ C e₁ e₂, (∀ v, v ∈ H₁.verts e₁ ↔ v ∈ H₂.verts e₂) →
      H₁.crosses C e₁ = H₂.crosses C e₂ := by
    intro C e₁ e₂ heq
    apply Bool.eq_iff_iff.mpr
    unfold FinHypergraph.crosses
    rw [Bool.and_eq_true, Bool.and_eq_true, H₁.touches_iff, H₂.touches_iff,
        Bool.not_eq_true', Bool.not_eq_true', hcont_eq C e₁ e₂ heq]
    constructor
    · rintro ⟨⟨v, hv, hCv⟩, hnc⟩; exact ⟨⟨v, (heq v).mp hv, hCv⟩, hnc⟩
    · rintro ⟨⟨v, hv, hCv⟩, hnc⟩; exact ⟨⟨v, (heq v).mpr hv, hCv⟩, hnc⟩
  -- Part 1: Validity invariance via exact F₂ duality (`not_valid_iff_exists_dual_witness`)!
  have hvalid_iff : ∀ C : Fin n → Bool, IsValidCluster H₁ B σ C ↔ IsValidCluster H₂ B σ C := by
    intro C
    have hinv_iff : ¬ IsValidCluster H₁ B σ C ↔ ¬ IsValidCluster H₂ B σ C := by
      rw [not_valid_iff_exists_dual_witness H₁ B σ C, not_valid_iff_exists_dual_witness H₂ B σ C]
      constructor
      · rintro ⟨Z, hZsub, hZorth, hZodd⟩
        refine ⟨Z, hZsub, fun e₂ hce₂ => ?_, hZodd⟩
        obtain ⟨e₁, heq⟩ := h21 e₂
        have hce₁ : H₁.containedIn C e₁ = true := by rw [hcont_eq C e₁ e₂ (fun v => (heq v).symm)]; exact hce₂
        rw [parityBool_verts_eq_finRange, ← hZorth e₁ hce₁, parityBool_verts_eq_finRange]
        congr 1; apply List.map_congr_left; intro v _
        rw [hmem_eq e₁ e₂ (fun u => (heq u).symm) v]
      · rintro ⟨Z, hZsub, hZorth, hZodd⟩
        refine ⟨Z, hZsub, fun e₁ hce₁ => ?_, hZodd⟩
        obtain ⟨e₂, heq⟩ := h12 e₁
        have hce₂ : H₂.containedIn C e₂ = true := by rw [← hcont_eq C e₁ e₂ heq]; exact hce₁
        rw [parityBool_verts_eq_finRange, ← hZorth e₂ hce₂, parityBool_verts_eq_finRange]
        congr 1; apply List.map_congr_left; intro v _
        rw [hmem_eq e₁ e₂ heq v]
    constructor
    · intro h1; exact Classical.byContradiction (fun h2 => hinv_iff.mpr h2 h1)
    · intro h2; exact Classical.byContradiction (fun h1 => hinv_iff.mp h1 h2)
  -- Helper: matching grown sets implies identical `HReach` and `clusterOf`
  have hcluster_of_eq : ∀ (F₁ : Fin E₁ → Bool) (F₂ : Fin E₂ → Bool),
      (∀ e₁ e₂, (∀ v, v ∈ H₁.verts e₁ ↔ v ∈ H₂.verts e₂) → F₁ e₁ = F₂ e₂) →
      ∀ v : Fin n, clusterOf H₁ F₁ v = clusterOf H₂ F₂ v := by
    intro F₁ F₂ hF v
    funext u
    apply Bool.eq_iff_iff.mpr
    rw [clusterOf_iff, clusterOf_iff]
    constructor
    · intro hr; induction hr with
      | refl => exact HReach.refl v
      | @step w c e₁ _ hFe₁ hw hc ih =>
        obtain ⟨e₂, heq⟩ := h12 e₁
        exact HReach.step ih (by rw [← hF e₁ e₂ heq]; exact hFe₁) ((heq w).mp hw) ((heq c).mp hc)
    · intro hr; induction hr with
      | refl => exact HReach.refl v
      | @step w c e₂ _ hFe₂ hw hc ih =>
        obtain ⟨e₁, heq⟩ := h21 e₂
        exact HReach.step ih (by rw [hF e₁ e₂ (fun z => (heq z).symm)]; exact hFe₂) ((heq w).mp hw) ((heq c).mp hc)
  refine ⟨hvalid_iff, ?_⟩
  intro t
  induction t with
  | zero =>
    have hg0 : ∀ e₁ e₂, (∀ v, v ∈ H₁.verts e₁ ↔ v ∈ H₂.verts e₂) → hufG H₁ B σ 0 e₁ = hufG H₂ B σ 0 e₂ :=
      fun _ _ _ => rfl
    refine ⟨hg0, fun v => hcluster_of_eq _ _ (fun e₁ e₂ heq => by simp [hufF, grownOf, hg0 e₁ e₂ heq]) v⟩
  | succ t' ih =>
    rcases ih with ⟨ihg, ihc⟩
    have hg_succ : ∀ e₁ e₂, (∀ v, v ∈ H₁.verts e₁ ↔ v ∈ H₂.verts e₂) →
        hufG H₁ B σ (t' + 1) e₁ = hufG H₂ B σ (t' + 1) e₂ := by
      intro e₁ e₂ heq
      simp only [hufG, hufStep]
      rw [ihg e₁ e₂ heq]
      congr 1; congr 1
      unfold activeCrossCount
      congr 1; apply List.filter_congr; intro r _
      have hcr_eq : isClusterRep H₁ (hufF H₁ B σ t') r = isClusterRep H₂ (hufF H₂ B σ t') r := by
        unfold isClusterRep; congr 1; apply propext
        have hc := ihc r; unfold hufC at hc
        rw [hc]
      have hact_eq : isActiveVert H₁ B σ (hufF H₁ B σ t') r = isActiveVert H₂ B σ (hufF H₂ B σ t') r := by
        unfold isActiveVert; congr 1; apply propext
        have hc := ihc r; unfold hufC at hc
        rw [hc, hvalid_iff]
      have hcx_eq : H₁.crosses (clusterOf H₁ (hufF H₁ B σ t') r) e₁ = H₂.crosses (clusterOf H₂ (hufF H₂ B σ t') r) e₂ := by
        have hc := ihc r; unfold hufC at hc
        rw [hc]; exact hcross_eq _ e₁ e₂ heq
      change (isClusterRep H₁ (hufF H₁ B σ t') r && isActiveVert H₁ B σ (hufF H₁ B σ t') r &&
        H₁.crosses (clusterOf H₁ (hufF H₁ B σ t') r) e₁) =
        (isClusterRep H₂ (hufF H₂ B σ t') r && isActiveVert H₂ B σ (hufF H₂ B σ t') r &&
        H₂.crosses (clusterOf H₂ (hufF H₂ B σ t') r) e₂)
      rw [hcr_eq, hact_eq, hcx_eq]
    refine ⟨hg_succ, fun v => hcluster_of_eq _ _ (fun e₁ e₂ heq => by simp [hufF, grownOf, hg_succ e₁ e₂ heq]) v⟩

end HUFTransversalCNOT

