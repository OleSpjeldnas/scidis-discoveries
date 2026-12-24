import CubeRootScheduling.Upper.Defs
import CubeRootScheduling.Opt
import CubeRootScheduling.Upper.Alg

namespace CubeRootScheduling.Upper

open scoped BigOperators Classical

noncomputable section

/-!
# Consistency Bound for the Two-Regime Dyadic Random-Probing Scheduler

We prove that for every `R ≥ 16`, every `n : ℕ`, and every positive prediction vector
`y : Fin n → ℝ`, the two-regime dyadic random-probing scheduler `dyadicProbeScheduler R hR`
achieves deterministic (hence expected) consistency:
`expectedCost (dyadicProbeScheduler R hR) n y y ≤ (1 + 512 / (R : ℝ) ^ 3) * optCost n y`.
-/

/-! ## Section 1: Plan-to-Schedule and Prefix Matching Helpers -/

/-- Convert a list of planned steps directly into a schedule (ignoring `checkJob`). -/
def planToSchedule {n : ℕ} (steps : List (PlanStep n)) : Schedule n :=
  steps.map (fun s => ⟨s.duration, s.duration_pos, s.rate, s.rate_nonneg, s.rate_sum_le⟩)

@[simp] lemma planToSchedule_nil {n : ℕ} :
    planToSchedule ([] : List (PlanStep n)) = [] := rfl

@[simp] lemma planToSchedule_cons {n : ℕ} (s : PlanStep n) (rest : List (PlanStep n)) :
    planToSchedule (s :: rest) =
      ⟨s.duration, s.duration_pos, s.rate, s.rate_nonneg, s.rate_sum_le⟩ :: planToSchedule rest := rfl

lemma planToSchedule_append {n : ℕ} (s₁ s₂ : List (PlanStep n)) :
    planToSchedule (s₁ ++ s₂) = planToSchedule s₁ ++ planToSchedule s₂ :=
  List.map_append

lemma totalDuration_planToSchedule {n : ℕ} (steps : List (PlanStep n)) :
    totalDuration (planToSchedule steps) = (steps.map (fun s => s.duration)).sum := by
  induction steps with
  | nil => simp
  | cons s rest ih => simp [ih]

lemma totalWork_planToSchedule {n : ℕ} (steps : List (PlanStep n)) (j : Fin n) :
    totalWork (planToSchedule steps) j = (steps.map (fun s => s.duration * s.rate j)).sum := by
  induction steps with
  | nil => simp
  | cons s rest ih => simp [ih]

/-- Prefix version of `PlanMatches` without the final `∀ j, w j = p j` check. -/
def PlanMatchesPrefix {n : ℕ} : List (PlanStep n) → (Fin n → ℝ) → (Fin n → ℝ) → Prop
  | [], _, _ => True
  | step :: rest, w, p =>
    let w' : Fin n → ℝ := fun j => w j + step.duration * step.rate j
    (∀ j, 0 < step.rate j → w' j ≤ p j) ∧
    (∀ j, 0 < step.rate j → w' j = p j → some j = step.checkJob) ∧
    (match step.checkJob with | none => True | some k => w' k = p k) ∧
    PlanMatchesPrefix rest w' p

lemma planMatches_iff_prefix {n : ℕ} (steps : List (PlanStep n)) (w p : Fin n → ℝ) :
    PlanMatches steps w p ↔
      PlanMatchesPrefix steps w p ∧ ∀ j, w j + totalWork (planToSchedule steps) j = p j := by
  induction steps generalizing w with
  | nil => simp [PlanMatches, PlanMatchesPrefix]
  | cons step rest ih =>
    simp only [PlanMatches, PlanMatchesPrefix, planToSchedule_cons, totalWork_cons]
    rw [ih (fun j => w j + step.duration * step.rate j)]
    have hfun : (∀ j, w j + step.duration * step.rate j + totalWork (planToSchedule rest) j = p j) ↔
        (∀ j, w j + (step.duration * step.rate j + totalWork (planToSchedule rest) j) = p j) := by
      constructor <;> intro h j <;> linarith [h j]
    rw [hfun]
    tauto

lemma planMatchesPrefix_append {n : ℕ} (s₁ s₂ : List (PlanStep n)) (w p : Fin n → ℝ) :
    PlanMatchesPrefix (s₁ ++ s₂) w p ↔
      PlanMatchesPrefix s₁ w p ∧
      PlanMatchesPrefix s₂ (fun j => w j + totalWork (planToSchedule s₁) j) p := by
  induction s₁ generalizing w with
  | nil => simp [PlanMatchesPrefix]
  | cons step rest ih =>
    simp only [List.cons_append, PlanMatchesPrefix, planToSchedule_cons, totalWork_cons]
    rw [ih (fun j => w j + step.duration * step.rate j)]
    have hfun : (fun j => w j + step.duration * step.rate j + totalWork (planToSchedule rest) j) =
        (fun j => w j + (step.duration * step.rate j + totalWork (planToSchedule rest) j)) := by
      ext j; ring
    rw [hfun]
    tauto

lemma planMatches_append {n : ℕ} (s₁ s₂ : List (PlanStep n)) (w p : Fin n → ℝ) :
    PlanMatches (s₁ ++ s₂) w p ↔
      PlanMatchesPrefix s₁ w p ∧
      PlanMatches s₂ (fun j => w j + totalWork (planToSchedule s₁) j) p := by
  rw [planMatches_iff_prefix, planMatchesPrefix_append, planMatches_iff_prefix]
  have hfun : (∀ j, w j + totalWork (planToSchedule (s₁ ++ s₂)) j = p j) ↔
      (∀ j, w j + totalWork (planToSchedule s₁) j + totalWork (planToSchedule s₂) j = p j) := by
    simp only [planToSchedule_append, totalWork_append]
    constructor <;> intro h j <;> linarith [h j]
  rw [hfun]
  tauto

/-! ## Section 2: `topUpStep` and `sortedScalesWhere` Lemmas -/

lemma topUpStep_work_eq_plan {n : ℕ} (v : Fin n) (target : ℝ) (w : Fin n → ℝ) (j : Fin n) :
    (topUpStep v target w).2 j =
      w j + totalWork (planToSchedule (topUpStep v target w).1) j := by
  rw [totalWork_planToSchedule]
  exact topUpStep_work_eq v target w j

lemma topUpStep_work_val {n : ℕ} (v : Fin n) (target : ℝ) (w : Fin n → ℝ) (j : Fin n) :
    (topUpStep v target w).2 j = if j = v then max (w v) target else w j := by
  unfold topUpStep
  by_cases h1 : w v < target
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : j = v
    · subst h2; simp [max_eq_right (le_of_lt h1)]
    · simp [h2]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : j = v
    · subst h2; simp [max_eq_left (not_lt.mp h1)]
    · simp [h2]

lemma topUpStep_matchesPrefix {n : ℕ} (v : Fin n) (target : ℝ) (w p : Fin n → ℝ)
    (hlt : target < p v) :
    PlanMatchesPrefix (topUpStep v target w).1 w p := by
  unfold topUpStep
  split_ifs with h
  · refine ⟨?_, ?_, trivial, trivial⟩
    · intro j hr
      simp only [unitJobStep] at hr ⊢
      by_cases hj : j = v
      · subst hj; simp; linarith
      · simp [hj] at hr
    · intro j hr heq
      simp only [unitJobStep] at hr heq ⊢
      by_cases hj : j = v
      · subst hj; simp at heq; linarith
      · simp [hj] at hr
  · trivial

lemma topUpStep_duration_eq_sub {n : ℕ} (v : Fin n) (target : ℝ) (w : Fin n → ℝ) :
    totalDuration (planToSchedule (topUpStep v target w).1) = (topUpStep v target w).2 v - w v := by
  unfold topUpStep
  split_ifs with h
  · simp [unitJobStep]
  · simp

lemma topUpStep_duration_le_target {n : ℕ} (v : Fin n) (target : ℝ) (w : Fin n → ℝ)
    (hw : 0 ≤ w v) (ht : 0 ≤ target) :
    totalDuration (planToSchedule (topUpStep v target w).1) ≤ target := by
  rw [totalDuration_planToSchedule]
  calc ((topUpStep v target w).1.map (fun s => s.duration)).sum
      ≤ max 0 target := topUpStep_duration_le v target w hw
    _ = target := max_eq_right ht

lemma mem_sortedScalesWhere {n : ℕ} (R : ℕ) (y' : Fin n → ℝ) (P : ℤ → Prop) [DecidablePred P]
    (ℓ : {x : ℤ // x ∈ activeScales R y'}) :
    ℓ ∈ sortedScalesWhere R y' P ↔ P ℓ.1 := by
  unfold sortedScalesWhere
  simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, ha, hEq⟩
    have hmem := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp ha)).2
    have hval : a = ℓ.1 := congrArg Subtype.val hEq
    rwa [← hval]
  · intro hP
    refine ⟨ℓ.1, (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨ℓ.2, hP⟩), rfl⟩

lemma sum_map_sortedScalesWhere {n : ℕ} (R : ℕ) (y' : Fin n → ℝ) (P : ℤ → Prop) [DecidablePred P]
    (f : ℤ → ℝ) :
    ((sortedScalesWhere R y' P).map (fun ℓ => f ℓ.1)).sum =
      ∑ ℓ ∈ (activeScales R y').filter P, f ℓ := by
  unfold sortedScalesWhere
  set L := ((activeScales R y').filter P).sort (· ≤ ·)
  have hmap : (L.attach.map (fun x =>
      (⟨x.1, (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp x.2)).1⟩ :
        {x : ℤ // x ∈ activeScales R y'}))).map (fun ℓ => f ℓ.1) = L.map f := by
    rw [List.map_map]
    change L.attach.map (fun x => f x.1) = L.map f
    exact List.attach_map_val
  rw [hmap]
  have hnd : L.Nodup := Finset.sort_nodup _ (· ≤ ·)
  have hto : L.toFinset = (activeScales R y').filter P := by
    ext x
    simp [L]
  rw [← hto, List.sum_toFinset f hnd]

/-! ## Section 3: Invariants of `buildInteriorScales`, `buildBoundaryScales`, and `buildRegime2From` -/

lemma kOf_ge_of_prefixSum_lt {n : ℕ} (hn : 1 ≤ n) {y' : Fin n → ℝ}
    (hy : ∀ j, 0 < y' j) {T : ℝ} (hT0 : 0 < T) (hTn : T ≤ prefixSum y' n)
    {k : ℕ} (hk : prefixSum y' k < T) :
    k ≤ kOf y' T := by
  have hkn : k ≤ n := by
    by_contra hgt
    push Not at hgt
    have heq : prefixSum y' k = prefixSum y' n := by
      unfold prefixSum
      congr 1; ext j
      simp [show j.1 < k by omega]
    linarith
  by_contra hlt
  push Not at hlt
  have hspec := (kOf_spec hy hT0 hTn hn).2
  have hmono_pre : prefixSum y' (kOf y' T + 1) ≤ prefixSum y' k :=
    prefixSum_mono hy (by omega) hkn
  linarith

lemma buildInteriorScales_spec {n : ℕ} (hn : 1 ≤ n) {R : ℕ} (hR : 16 ≤ R)
    {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (hmono : Monotone y')
    (probes : (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))})
    (jk : Fin n) (L : List {ℓ : ℤ // ℓ ∈ activeScales R y'})
    (hL : ∀ ℓ ∈ L, prefixSum y' jk.1 < (2 : ℝ) ^ ℓ.1 ∧ (2 : ℝ) ^ ℓ.1 < prefixSum y' (jk.1 + 1))
    (w : Fin n → ℝ)
    (hw_nn : ∀ j, 0 ≤ w j)
    (hw_lt : ∀ j : Fin n, j.1 < jk.1 → w j = y' j)
    (hw_ge : ∀ j : Fin n, jk.1 ≤ j.1 → w j < y' j) :
    let res := buildInteriorScales R y' probes jk L w
    PlanMatchesPrefix res.1 w y' ∧
    (∀ j, res.2 j = w j + totalWork (planToSchedule res.1) j) ∧
    (∀ j, 0 ≤ res.2 j) ∧
    (∀ j : Fin n, j.1 < jk.1 → res.2 j = y' j) ∧
    (∀ j : Fin n, jk.1 ≤ j.1 → res.2 j < y' j) ∧
    totalDuration (planToSchedule res.1) ≤
      (res.2 jk - w jk) + (L.map (fun ℓ => 2 * tau R y' ℓ.1)).sum := by
  induction L generalizing w with
  | nil =>
    simp [buildInteriorScales, PlanMatchesPrefix]
    exact ⟨hw_nn, hw_lt, hw_ge⟩
  | cons ℓ rest ih =>
    have hℓ_int := hL ℓ (by simp)
    have hrest_int : ∀ ℓ' ∈ rest,
        prefixSum y' jk.1 < (2 : ℝ) ^ ℓ'.1 ∧ (2 : ℝ) ^ ℓ'.1 < prefixSum y' (jk.1 + 1) :=
      fun ℓ' hℓ' => hL ℓ' (by simp [hℓ'])
    have hℓ_mem := (mem_activeScales hn R hy).mp ℓ.2
    have hT0 : 0 < (2 : ℝ) ^ ℓ.1 := zpow_pos (by norm_num) ℓ.1
    have hk_le : jk.1 ≤ kOf y' ((2 : ℝ) ^ ℓ.1) :=
      kOf_ge_of_prefixSum_lt hn hy hT0 hℓ_mem.2.1 hℓ_int.1
    set e_target : ℝ := (2 : ℝ) ^ ℓ.1 - prefixSum y' jk.1
    have he_lt : e_target < y' jk := by
      have hsucc := prefixSum_succ y' jk.2
      dsimp [e_target]; linarith [hℓ_int.2]
    set τ : ℝ := tau R y' ℓ.1
    have hτ_nn : 0 ≤ τ := by
      dsimp [τ, tau]; positivity
    set p1 := (probes ℓ).1.1
    set p2 := (probes ℓ).2.1
    have hp1_gt : jk.1 < p1.1 := by
      have hS := (probes ℓ).1.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      omega
    have hp2_gt : jk.1 < p2.1 := by
      have hS := (probes ℓ).2.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      omega
    have hp1_ne : p1 ≠ jk := fun h => by rw [h] at hp1_gt; omega
    have hp2_ne : p2 ≠ jk := fun h => by rw [h] at hp2_gt; omega
    have hτ_lt1 : τ < y' p1 := by
      have hS := (probes ℓ).1.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact tau_lt_y' hn hR hy hmono ℓ.2 (by omega)
    have hτ_lt2 : τ < y' p2 := by
      have hS := (probes ℓ).2.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact tau_lt_y' hn hR hy hmono ℓ.2 (by omega)
    set s0 := (topUpStep jk e_target w).1
    set w0 := (topUpStep jk e_target w).2
    set s1 := (topUpStep p1 τ w0).1
    set w1 := (topUpStep p1 τ w0).2
    set s2 := (topUpStep p2 τ w1).1
    set w2 := (topUpStep p2 τ w1).2
    have hw0_work : ∀ j, w0 j = w j + totalWork (planToSchedule s0) j :=
      topUpStep_work_eq_plan jk e_target w
    have hw1_work : ∀ j, w1 j = w0 j + totalWork (planToSchedule s1) j :=
      topUpStep_work_eq_plan p1 τ w0
    have hw2_work : ∀ j, w2 j = w1 j + totalWork (planToSchedule s2) j :=
      topUpStep_work_eq_plan p2 τ w1
    have hw0_nn : ∀ j, 0 ≤ w0 j := by
      intro j; dsimp only [w0]; rw [topUpStep_work_val]; split_ifs
      · exact le_trans (hw_nn jk) (le_max_left _ _)
      · exact hw_nn j
    have hw1_nn : ∀ j, 0 ≤ w1 j := by
      intro j; dsimp only [w1]; rw [topUpStep_work_val]; split_ifs
      · exact le_trans (hw0_nn p1) (le_max_left _ _)
      · exact hw0_nn j
    have hw2_nn : ∀ j, 0 ≤ w2 j := by
      intro j; dsimp only [w2]; rw [topUpStep_work_val]; split_ifs
      · exact le_trans (hw1_nn p2) (le_max_left _ _)
      · exact hw1_nn j
    have hw0_lt : ∀ j : Fin n, j.1 < jk.1 → w0 j = y' j := by
      intro j hj; dsimp only [w0]; rw [topUpStep_work_val]
      have hne : j ≠ jk := fun h => by rw [h] at hj; omega
      simp [hne, hw_lt j hj]
    have hw1_lt : ∀ j : Fin n, j.1 < jk.1 → w1 j = y' j := by
      intro j hj; dsimp only [w1]; rw [topUpStep_work_val]
      have hne : j ≠ p1 := fun h => by rw [h] at hj; omega
      simp [hne, hw0_lt j hj]
    have hw2_lt : ∀ j : Fin n, j.1 < jk.1 → w2 j = y' j := by
      intro j hj; dsimp only [w2]; rw [topUpStep_work_val]
      have hne : j ≠ p2 := fun h => by rw [h] at hj; omega
      simp [hne, hw1_lt j hj]
    have hw0_ge : ∀ j : Fin n, jk.1 ≤ j.1 → w0 j < y' j := by
      intro j hj; dsimp only [w0]; rw [topUpStep_work_val]
      split_ifs with h
      · rw [h]; exact max_lt (hw_ge jk le_rfl) he_lt
      · exact hw_ge j hj
    have hw1_ge : ∀ j : Fin n, jk.1 ≤ j.1 → w1 j < y' j := by
      intro j hj; dsimp only [w1]; rw [topUpStep_work_val]
      split_ifs with h
      · subst h; exact max_lt (hw0_ge p1 (le_of_lt hp1_gt)) hτ_lt1
      · exact hw0_ge j hj
    have hw2_ge : ∀ j : Fin n, jk.1 ≤ j.1 → w2 j < y' j := by
      intro j hj; dsimp only [w2]; rw [topUpStep_work_val]
      split_ifs with h
      · subst h; exact max_lt (hw1_ge p2 (le_of_lt hp2_gt)) hτ_lt2
      · exact hw1_ge j hj
    have hw2_jk : w2 jk = w0 jk := by
      have h2 : w2 jk = w1 jk := by
        dsimp only [w2]; rw [topUpStep_work_val]; simp [hp2_ne.symm]
      have h1 : w1 jk = w0 jk := by
        dsimp only [w1]; rw [topUpStep_work_val]; simp [hp1_ne.symm]
      rw [h2, h1]
    have hih := ih hrest_int w2 hw2_nn hw2_lt hw2_ge
    obtain ⟨hmatch_rest, hwork_rest, hnn_rest, hlt_rest, hge_rest, hdur_rest⟩ := hih
    dsimp only [buildInteriorScales]
    have hmatch0 : PlanMatchesPrefix s0 w y' := topUpStep_matchesPrefix jk e_target w y' he_lt
    have hmatch1 : PlanMatchesPrefix s1 w0 y' := topUpStep_matchesPrefix p1 τ w0 y' hτ_lt1
    have hmatch2 : PlanMatchesPrefix s2 w1 y' := topUpStep_matchesPrefix p2 τ w1 y' hτ_lt2
    have hmatch_all : PlanMatchesPrefix (s0 ++ s1 ++ s2 ++ (buildInteriorScales R y' probes jk rest w2).1) w y' := by
      rw [planMatchesPrefix_append]
      refine ⟨?_, ?_⟩
      · rw [planMatchesPrefix_append]
        refine ⟨?_, ?_⟩
        · rw [planMatchesPrefix_append]
          refine ⟨hmatch0, ?_⟩
          have hw0_fun : (fun j => w j + totalWork (planToSchedule s0) j) = w0 :=
            funext fun j => (hw0_work j).symm
          rw [hw0_fun]; exact hmatch1
        · have hw1_fun : (fun j => w j + totalWork (planToSchedule (s0 ++ s1)) j) = w1 := by
            ext j; rw [planToSchedule_append, totalWork_append, hw1_work j, hw0_work j]; ring
          rw [hw1_fun]; exact hmatch2
      · have hw2_fun : (fun j => w j + totalWork (planToSchedule (s0 ++ s1 ++ s2)) j) = w2 := by
          ext j; simp only [planToSchedule_append, totalWork_append]
          rw [hw2_work j, hw1_work j, hw0_work j]; ring
        rw [hw2_fun]; exact hmatch_rest
    refine ⟨hmatch_all, ?_, hnn_rest, hlt_rest, hge_rest, ?_⟩
    · intro j
      simp only [planToSchedule_append, totalWork_append]
      rw [hwork_rest j, hw2_work j, hw1_work j, hw0_work j]; ring
    · simp only [planToSchedule_append, totalDuration_append, List.map_cons, List.sum_cons]
      have hd0 : totalDuration (planToSchedule s0) = w0 jk - w jk :=
        topUpStep_duration_eq_sub jk e_target w
      have hd1 : totalDuration (planToSchedule s1) ≤ τ :=
        topUpStep_duration_le_target p1 τ w0 (hw0_nn p1) hτ_nn
      have hd2 : totalDuration (planToSchedule s2) ≤ τ :=
        topUpStep_duration_le_target p2 τ w1 (hw1_nn p2) hτ_nn
      rw [hw2_jk] at hdur_rest
      linarith

lemma buildBoundaryScales_spec {n : ℕ} (hn : 1 ≤ n) {R : ℕ} (hR : 16 ≤ R)
    {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (hmono : Monotone y')
    (probes : (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))})
    (k : ℕ) (hk : k < n) (L : List {ℓ : ℤ // ℓ ∈ activeScales R y'})
    (hL : ∀ ℓ ∈ L, (2 : ℝ) ^ ℓ.1 = prefixSum y' (k + 1))
    (w : Fin n → ℝ)
    (hw_nn : ∀ j, 0 ≤ w j)
    (hw_lt : ∀ j : Fin n, j.1 < k + 1 → w j = y' j)
    (hw_ge : ∀ j : Fin n, k + 1 ≤ j.1 → w j < y' j) :
    let res := buildBoundaryScales R y' probes L w
    PlanMatchesPrefix res.1 w y' ∧
    (∀ j, res.2 j = w j + totalWork (planToSchedule res.1) j) ∧
    (∀ j, 0 ≤ res.2 j) ∧
    (∀ j : Fin n, j.1 < k + 1 → res.2 j = y' j) ∧
    (∀ j : Fin n, k + 1 ≤ j.1 → res.2 j < y' j) ∧
    totalDuration (planToSchedule res.1) ≤ (L.map (fun ℓ => 2 * tau R y' ℓ.1)).sum := by
  induction L generalizing w with
  | nil =>
    simp [buildBoundaryScales, PlanMatchesPrefix]
    exact ⟨hw_nn, fun j hj => hw_lt j (by omega), hw_ge⟩
  | cons ℓ rest ih =>
    have hℓ_eq : (2 : ℝ) ^ ℓ.1 = prefixSum y' (k + 1) := hL ℓ (by simp)
    have hrest_eq : ∀ ℓ' ∈ rest, (2 : ℝ) ^ ℓ'.1 = prefixSum y' (k + 1) :=
      fun ℓ' hℓ' => hL ℓ' (by simp [hℓ'])
    have hℓ_mem := (mem_activeScales hn R hy).mp ℓ.2
    have hT0 : 0 < (2 : ℝ) ^ ℓ.1 := zpow_pos (by norm_num) ℓ.1
    have hpre_lt : prefixSum y' k < (2 : ℝ) ^ ℓ.1 := by
      rw [hℓ_eq, prefixSum_succ y' hk]
      linarith [hy ⟨k, hk⟩]
    have hk_le : k ≤ kOf y' ((2 : ℝ) ^ ℓ.1) :=
      kOf_ge_of_prefixSum_lt hn hy hT0 hℓ_mem.2.1 hpre_lt
    set τ : ℝ := tau R y' ℓ.1
    have hτ_nn : 0 ≤ τ := by dsimp [τ, tau]; positivity
    set p1 := (probes ℓ).1.1
    set p2 := (probes ℓ).2.1
    have hp1_ge : k + 1 ≤ p1.1 := by
      have hS := (probes ℓ).1.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      omega
    have hp2_ge : k + 1 ≤ p2.1 := by
      have hS := (probes ℓ).2.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      omega
    have hτ_lt1 : τ < y' p1 := by
      have hS := (probes ℓ).1.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact tau_lt_y' hn hR hy hmono ℓ.2 (by omega)
    have hτ_lt2 : τ < y' p2 := by
      have hS := (probes ℓ).2.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact tau_lt_y' hn hR hy hmono ℓ.2 (by omega)
    set s1 := (topUpStep p1 τ w).1
    set w1 := (topUpStep p1 τ w).2
    set s2 := (topUpStep p2 τ w1).1
    set w2 := (topUpStep p2 τ w1).2
    have hw1_work : ∀ j, w1 j = w j + totalWork (planToSchedule s1) j :=
      topUpStep_work_eq_plan p1 τ w
    have hw2_work : ∀ j, w2 j = w1 j + totalWork (planToSchedule s2) j :=
      topUpStep_work_eq_plan p2 τ w1
    have hw1_nn : ∀ j, 0 ≤ w1 j := by
      intro j; dsimp only [w1]; rw [topUpStep_work_val]; split_ifs
      · exact le_trans (hw_nn p1) (le_max_left _ _)
      · exact hw_nn j
    have hw2_nn : ∀ j, 0 ≤ w2 j := by
      intro j; dsimp only [w2]; rw [topUpStep_work_val]; split_ifs
      · exact le_trans (hw1_nn p2) (le_max_left _ _)
      · exact hw1_nn j
    have hw1_lt : ∀ j : Fin n, j.1 < k + 1 → w1 j = y' j := by
      intro j hj; dsimp only [w1]; rw [topUpStep_work_val]
      have hne : j ≠ p1 := fun h => by rw [h] at hj; omega
      simp [hne, hw_lt j hj]
    have hw2_lt : ∀ j : Fin n, j.1 < k + 1 → w2 j = y' j := by
      intro j hj; dsimp only [w2]; rw [topUpStep_work_val]
      have hne : j ≠ p2 := fun h => by rw [h] at hj; omega
      simp [hne, hw1_lt j hj]
    have hw1_ge : ∀ j : Fin n, k + 1 ≤ j.1 → w1 j < y' j := by
      intro j hj; dsimp only [w1]; rw [topUpStep_work_val]
      split_ifs with h
      · subst h; exact max_lt (hw_ge p1 hp1_ge) hτ_lt1
      · exact hw_ge j hj
    have hw2_ge : ∀ j : Fin n, k + 1 ≤ j.1 → w2 j < y' j := by
      intro j hj; dsimp only [w2]; rw [topUpStep_work_val]
      split_ifs with h
      · subst h; exact max_lt (hw1_ge p2 hp2_ge) hτ_lt2
      · exact hw1_ge j hj
    have hih := ih hrest_eq w2 hw2_nn hw2_lt hw2_ge
    obtain ⟨hmatch_rest, hwork_rest, hnn_rest, hlt_rest, hge_rest, hdur_rest⟩ := hih
    dsimp only [buildBoundaryScales]
    have hmatch1 : PlanMatchesPrefix s1 w y' := topUpStep_matchesPrefix p1 τ w y' hτ_lt1
    have hmatch2 : PlanMatchesPrefix s2 w1 y' := topUpStep_matchesPrefix p2 τ w1 y' hτ_lt2
    have hmatch_all : PlanMatchesPrefix (s1 ++ s2 ++ (buildBoundaryScales R y' probes rest w2).1) w y' := by
      rw [planMatchesPrefix_append]
      refine ⟨?_, ?_⟩
      · rw [planMatchesPrefix_append]
        refine ⟨hmatch1, ?_⟩
        have hw1_fun : (fun j => w j + totalWork (planToSchedule s1) j) = w1 :=
          funext fun j => (hw1_work j).symm
        rw [hw1_fun]; exact hmatch2
      · have hw2_fun : (fun j => w j + totalWork (planToSchedule (s1 ++ s2)) j) = w2 := by
          ext j; rw [planToSchedule_append, totalWork_append, hw2_work j, hw1_work j]; ring
        rw [hw2_fun]; exact hmatch_rest
    refine ⟨hmatch_all, ?_, hnn_rest, hlt_rest, hge_rest, ?_⟩
    · intro j
      simp only [planToSchedule_append, totalWork_append]
      rw [hwork_rest j, hw2_work j, hw1_work j]; ring
    · simp only [planToSchedule_append, totalDuration_append, List.map_cons, List.sum_cons]
      have hd1 : totalDuration (planToSchedule s1) ≤ τ :=
        topUpStep_duration_le_target p1 τ w (hw_nn p1) hτ_nn
      have hd2 : totalDuration (planToSchedule s2) ≤ τ :=
        topUpStep_duration_le_target p2 τ w1 (hw1_nn p2) hτ_nn
      linarith

lemma buildRegime2From_spec {n : ℕ} (hn : 1 ≤ n) {R : ℕ} (hR : 16 ≤ R)
    {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (hmono : Monotone y')
    (probes : (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))})
    (k : ℕ) (hk_le : k ≤ n) (w : Fin n → ℝ)
    (hw_nn : ∀ j, 0 ≤ w j)
    (hw_lt : ∀ j : Fin n, j.1 < k → w j = y' j)
    (hw_ge : ∀ j : Fin n, k ≤ j.1 → w j < y' j) :
    let res := buildRegime2From R y' probes k w
    PlanMatches res.1 w y' ∧
    (∀ j : Fin n, k ≤ j.1 →
      ∃ s_pre s_suf : List (PlanStep n),
        res.1 = s_pre ++ s_suf ∧
        w j + totalWork (planToSchedule s_pre) j = y' j ∧
        totalDuration (planToSchedule s_pre) ≤
          (prefixSum y' (j.1 + 1) - prefixSum y' k) +
          ∑ ℓ ∈ (activeScales R y').filter
            (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1)),
            2 * tau R y' ℓ) := by
  induction hdiff : n - k generalizing k w with
  | zero =>
    have hkn : ¬ k < n := by omega
    rw [buildRegime2From]
    simp only [hkn, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · intro j; exact hw_lt j (by omega)
    · intro j hj; omega
  | succ d ih =>
    have hk : k < n := by omega
    set jk : Fin n := ⟨k, hk⟩
    set interior := sortedScalesWhere R y' (fun ℓ =>
      prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (k + 1))
    have hint_spec := buildInteriorScales_spec hn hR hy hmono probes jk interior
      (fun ℓ hℓ => (mem_sortedScalesWhere R y' _ ℓ).mp hℓ) w hw_nn hw_lt hw_ge
    obtain ⟨hmatch_int, hwork_int, hnn_int, hlt_int, hge_int, hdur_int⟩ := hint_spec
    set s_int := (buildInteriorScales R y' probes jk interior w).1
    set w_int := (buildInteriorScales R y' probes jk interior w).2
    have hrem : w_int jk < y' jk := hge_int jk le_rfl
    set s_fin : List (PlanStep n) := [unitJobStep jk (y' jk - w_int jk) (by linarith) (some jk)]
    set w_fin : Fin n → ℝ := fun j => if j = jk then y' jk else w_int j
    have hwork_fin : ∀ j, w_fin j = w_int j + totalWork (planToSchedule s_fin) j := by
      intro j
      simp only [s_fin, w_fin, planToSchedule_cons, planToSchedule_nil, totalWork_cons,
        totalWork_nil, add_zero, unitJobStep]
      by_cases hj : j = jk
      · subst hj; simp
      · simp [hj]
    have hmatch_fin : PlanMatchesPrefix s_fin w_int y' := by
      refine ⟨?_, ?_, ?_, trivial⟩
      · intro j hr
        simp only [unitJobStep] at hr ⊢
        by_cases hj : j = jk
        · subst hj; simp
        · simp [hj] at hr
      · intro j hr _
        simp only [unitJobStep] at hr ⊢
        by_cases hj : j = jk
        · subst hj; rfl
        · simp [hj] at hr
      · simp [unitJobStep]
    have hnn_fin : ∀ j, 0 ≤ w_fin j := by
      intro j; dsimp [w_fin]; split_ifs
      · exact le_of_lt (hy jk)
      · exact hnn_int j
    have hlt_fin : ∀ j : Fin n, j.1 < k + 1 → w_fin j = y' j := by
      intro j hj; dsimp [w_fin]; split_ifs with h
      · subst h; rfl
      · exact hlt_int j (by
          have : j.1 ≠ k := fun heq => h (Fin.ext heq)
          dsimp [jk]; omega)
    have hge_fin : ∀ j : Fin n, k + 1 ≤ j.1 → w_fin j < y' j := by
      intro j hj; dsimp [w_fin]; split_ifs with h
      · exfalso; rw [h] at hj; dsimp [jk] at hj; omega
      · exact hge_int j (by dsimp [jk]; omega)
    set boundary := sortedScalesWhere R y' (fun ℓ => (2 : ℝ) ^ ℓ = prefixSum y' (k + 1))
    have hbnd_spec := buildBoundaryScales_spec hn hR hy hmono probes k hk boundary
      (fun ℓ hℓ => (mem_sortedScalesWhere R y' _ ℓ).mp hℓ) w_fin hnn_fin hlt_fin hge_fin
    obtain ⟨hmatch_bnd, hwork_bnd, hnn_bnd, hlt_bnd, hge_bnd, hdur_bnd⟩ := hbnd_spec
    set s_bnd := (buildBoundaryScales R y' probes boundary w_fin).1
    set w_bnd := (buildBoundaryScales R y' probes boundary w_fin).2
    have hih := ih (k + 1) (by omega) w_bnd hnn_bnd hlt_bnd hge_bnd (by omega)
    obtain ⟨hmatch_rest, hpre_rest⟩ := hih
    set s_rest := (buildRegime2From R y' probes (k + 1) w_bnd).1
    have hres_eq : (buildRegime2From R y' probes k w).1 = s_int ++ s_fin ++ s_bnd ++ s_rest := by
      have hrem' : (buildInteriorScales R y' probes ⟨k, hk⟩
          (sortedScalesWhere R y' fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (k + 1))
          w).2 ⟨k, hk⟩ < y' ⟨k, hk⟩ := hrem
      rw [buildRegime2From]
      simp only [hk, hrem', ↓reduceDIte]
      rfl
    dsimp only
    rw [hres_eq]
    have hdur_int_sum : (interior.map (fun ℓ => 2 * tau R y' ℓ.1)).sum =
        ∑ ℓ ∈ (activeScales R y').filter
          (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (k + 1)),
          2 * tau R y' ℓ :=
      sum_map_sortedScalesWhere R y' _ (fun ℓ => 2 * tau R y' ℓ)
    have hdur_bnd_sum : (boundary.map (fun ℓ => 2 * tau R y' ℓ.1)).sum =
        ∑ ℓ ∈ (activeScales R y').filter (fun ℓ => (2 : ℝ) ^ ℓ = prefixSum y' (k + 1)),
          2 * tau R y' ℓ :=
      sum_map_sortedScalesWhere R y' _ (fun ℓ => 2 * tau R y' ℓ)
    have hdur_fin : totalDuration (planToSchedule s_fin) = y' jk - w_int jk := by
      simp [s_fin, unitJobStep]
    have hdur_int_fin : totalDuration (planToSchedule (s_int ++ s_fin)) ≤
        y' jk + ∑ ℓ ∈ (activeScales R y').filter
          (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (k + 1)),
          2 * tau R y' ℓ := by
      rw [planToSchedule_append, totalDuration_append, hdur_fin]
      rw [hdur_int_sum] at hdur_int
      linarith [hw_nn jk]
    refine ⟨?_, ?_⟩
    · rw [planMatches_append]
      refine ⟨?_, ?_⟩
      · rw [planMatchesPrefix_append]
        refine ⟨?_, ?_⟩
        · rw [planMatchesPrefix_append]
          refine ⟨hmatch_int, ?_⟩
          have hwint_fun : (fun j => w j + totalWork (planToSchedule s_int) j) = w_int :=
            funext fun j => (hwork_int j).symm
          rw [hwint_fun]; exact hmatch_fin
        · have hwfin_fun : (fun j => w j + totalWork (planToSchedule (s_int ++ s_fin)) j) = w_fin := by
            ext j; rw [planToSchedule_append, totalWork_append, hwork_fin j, hwork_int j]; ring
          rw [hwfin_fun]; exact hmatch_bnd
      · have hwbnd_fun : (fun j => w j + totalWork (planToSchedule (s_int ++ s_fin ++ s_bnd)) j) = w_bnd := by
          ext j; simp only [planToSchedule_append, totalWork_append]
          rw [hwork_bnd j, hwork_fin j, hwork_int j]; ring
        rw [hwbnd_fun]; exact hmatch_rest
    · intro j hj
      by_cases hjk : j.1 = k
      · have hjeq : j = jk := Fin.ext hjk
        subst hjeq
        refine ⟨s_int ++ s_fin, s_bnd ++ s_rest, by simp [List.append_assoc], ?_, ?_⟩
        · rw [planToSchedule_append, totalWork_append]
          have h1 := hwork_int jk
          have h2 := hwork_fin jk
          have h3 : w_fin jk = y' jk := by simp [w_fin]
          linarith
        · have hsucc := prefixSum_succ y' hk
          dsimp [jk] at hdur_int_fin ⊢
          linarith
      · have hj' : k + 1 ≤ j.1 := by omega
        obtain ⟨s_pre', s_suf', hrest_split, hwork_j, hdur_j⟩ := hpre_rest j hj'
        refine ⟨s_int ++ s_fin ++ s_bnd ++ s_pre', s_suf',
          by rw [hrest_split]; simp [List.append_assoc], ?_, ?_⟩
        · simp only [planToSchedule_append, totalWork_append]
          rw [← hwork_j, hwork_bnd j, hwork_fin j, hwork_int j]; ring
        · simp only [planToSchedule_append, totalDuration_append]
          rw [hdur_bnd_sum] at hdur_bnd
          have hsucc := prefixSum_succ y' hk
          have hpk1_lt : prefixSum y' (k + 1) < prefixSum y' (j.1 + 1) :=
            prefixSum_strictMono hy (by omega) (by omega)
          have hpk_lt : prefixSum y' k < prefixSum y' (k + 1) := by
            rw [hsucc]; linarith [hy jk]
          set F1 := (activeScales R y').filter
            (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (k + 1))
          set F2 := (activeScales R y').filter (fun ℓ => (2 : ℝ) ^ ℓ = prefixSum y' (k + 1))
          set F3 := (activeScales R y').filter
            (fun ℓ => prefixSum y' (k + 1) < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1))
          set Fall := (activeScales R y').filter
            (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1))
          have hd12 : Disjoint F1 F2 := by
            rw [Finset.disjoint_left]
            intro ℓ h1 h2
            simp only [F1, F2, Finset.mem_filter] at h1 h2
            linarith
          have hd123 : Disjoint (F1 ∪ F2) F3 := by
            rw [Finset.disjoint_left]
            intro ℓ h12 h3
            simp only [F1, F2, F3, Finset.mem_union, Finset.mem_filter] at h12 h3
            rcases h12 with h1 | h2 <;> linarith
          have hunion : F1 ∪ F2 ∪ F3 = Fall := by
            ext ℓ
            simp only [F1, F2, F3, Fall, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ((⟨hA, hlo, hhi⟩ | ⟨hA, heq⟩) | ⟨hA, hlo, hhi⟩)
              · exact ⟨hA, hlo, lt_trans hhi hpk1_lt⟩
              · exact ⟨hA, by linarith, by linarith⟩
              · exact ⟨hA, lt_trans hpk_lt hlo, hhi⟩
            · rintro ⟨hA, hlo, hhi⟩
              rcases lt_trichotomy ((2 : ℝ) ^ ℓ) (prefixSum y' (k + 1)) with hlt | heq | hgt
              · exact Or.inl (Or.inl ⟨hA, hlo, hlt⟩)
              · exact Or.inl (Or.inr ⟨hA, heq⟩)
              · exact Or.inr ⟨hA, hgt, hhi⟩
          have hsum_split : ∑ ℓ ∈ F1, 2 * tau R y' ℓ + ∑ ℓ ∈ F2, 2 * tau R y' ℓ +
              ∑ ℓ ∈ F3, 2 * tau R y' ℓ = ∑ ℓ ∈ Fall, 2 * tau R y' ℓ := by
            rw [← Finset.sum_union hd12, ← Finset.sum_union hd123, hunion]
          rw [planToSchedule_append, totalDuration_append] at hdur_int_fin
          dsimp only [jk] at hdur_int_fin
          linarith

/-! ## Section 4: Per-Job Completion Time Bound and Sum-Swap Consistency Proof -/

lemma dyadicPlan_completionTime_le {n : ℕ} (hn : 2 ≤ n) {R : ℕ} (hR : 16 ≤ R)
    {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (hmono : Monotone y')
    (u₁ u₂ : Fin (n - 1))
    (probes : (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))}) :
    let steps := dyadicPlan hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂ probes
    let S := execPlan steps (fun _ => 0) y'
    ∀ j : Fin n,
      completionTime S y' j ≤
        prefixSum y' (j.1 + 1) +
        ((regime1Step hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂).1.duration - y' ⟨0, by omega⟩) +
        ∑ ℓ ∈ (activeScales R y').filter (fun ℓ => (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1)),
          2 * tau R y' ℓ := by
  set step1 := (regime1Step hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂).1
  set w1 := (regime1Step hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂).2
  have hw1_eq : ∀ j, w1 j = 0 + step1.duration * step1.rate j := by
    intro j
    dsimp [step1, w1, regime1Step]
    split_ifs with hsmall
    · simp only [unitJobStep, zero_add]
      by_cases hj : j.1 = 0
      · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [h0]; simp
      · have hne : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
        simp [hj, hne]
    · simp
  have hw1_nn : ∀ j, 0 ≤ w1 j := by
    intro j; rw [hw1_eq j, zero_add]
    exact mul_nonneg (le_of_lt step1.duration_pos) (step1.rate_nonneg j)
  have hw1_lt : ∀ j : Fin n, j.1 < 1 → w1 j = y' j := by
    intro j hj
    have h0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h0]
    exact regime1Step_work_zero hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂
  have hw1_ge : ∀ j : Fin n, 1 ≤ j.1 → w1 j < y' j := by
    intro j hj
    calc w1 j < y' ⟨0, by omega⟩ :=
          regime1Step_work_pos_lt hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂ (by omega)
      _ ≤ y' j := hmono (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
  have hmatch1 : PlanMatchesPrefix [step1] (fun _ => 0) y' := by
    refine ⟨?_, ?_, ?_, trivial⟩
    · intro j _
      dsimp only
      rw [← hw1_eq j]
      by_cases hj : j.1 = 0
      · exact le_of_eq (hw1_lt j (by omega))
      · exact le_of_lt (hw1_ge j (by omega))
    · intro j _ heq
      dsimp only at heq
      rw [← hw1_eq j] at heq
      by_cases hj : j.1 = 0
      · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [h0]
        have hchk : step1.checkJob = some ⟨0, by omega⟩ := by
          dsimp [step1, regime1Step]; split_ifs <;> rfl
        rw [hchk]
      · exfalso; linarith [hw1_ge j (by omega)]
    · have hchk : step1.checkJob = some ⟨0, by omega⟩ := by
        dsimp [step1, regime1Step]; split_ifs <;> rfl
      rw [hchk]
      dsimp only
      rw [← hw1_eq ⟨0, by omega⟩]
      exact hw1_lt ⟨0, by omega⟩ (by dsimp; omega)
  have hr2 := buildRegime2From_spec (by omega) hR hy hmono probes 1 (by omega) w1 hw1_nn hw1_lt hw1_ge
  obtain ⟨hmatch2, hpre2⟩ := hr2
  set steps2 := (buildRegime2From R y' probes 1 w1).1
  have hplan_eq : dyadicPlan hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂ probes = [step1] ++ steps2 := rfl
  have hmatch_all : PlanMatches ([step1] ++ steps2) (fun _ => 0) y' := by
    rw [planMatches_append]
    refine ⟨hmatch1, ?_⟩
    have hw1_fun : (fun j => 0 + totalWork (planToSchedule [step1]) j) = w1 := by
      ext j; simp only [planToSchedule_cons, planToSchedule_nil, totalWork_cons, totalWork_nil,
        add_zero]; exact (hw1_eq j).symm
    rw [hw1_fun]; exact hmatch2
  have hexec : execPlan (dyadicPlan hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂ probes) (fun _ => 0) y' =
      planToSchedule ([step1] ++ steps2) := by
    rw [hplan_eq]
    exact execPlan_of_planMatches ([step1] ++ steps2) (fun _ => 0) y' hmatch_all
  dsimp only
  intro j
  rw [hexec]
  have hpre1 : prefixSum y' 1 = y' ⟨0, by omega⟩ := by
    rw [prefixSum_succ y' (by omega), prefixSum_zero, zero_add]
  by_cases hj0 : j.1 = 0
  · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [h0]
    have hcomp1 : y' ⟨0, by omega⟩ ≤ totalWork (planToSchedule [step1]) ⟨0, by omega⟩ := by
      simp only [planToSchedule_cons, planToSchedule_nil, totalWork_cons, totalWork_nil, add_zero]
      have h := hw1_eq ⟨0, by omega⟩
      have h0' := hw1_lt ⟨0, by omega⟩ (by dsimp; omega)
      linarith
    rw [planToSchedule_append, completionTime_append_of_le _ _ _ _ (hy _) hcomp1]
    have hle := completionTime_le_totalDuration (planToSchedule [step1]) y' ⟨0, by omega⟩ hcomp1
    have hdur1 : totalDuration (planToSchedule [step1]) = step1.duration := by simp
    rw [hdur1] at hle
    have hsum_nn : 0 ≤ ∑ ℓ ∈ (activeScales R y').filter
        (fun ℓ => (2 : ℝ) ^ ℓ < prefixSum y' (0 + 1)), 2 * tau R y' ℓ :=
      Finset.sum_nonneg fun ℓ _ => by dsimp [tau]; positivity
    dsimp only at hle ⊢
    simp only [zero_add, hpre1] at hsum_nn ⊢
    linarith
  · have hj1 : 1 ≤ j.1 := by omega
    obtain ⟨s_pre, s_suf, hs2_eq, hwork_j, hdur_j⟩ := hpre2 j hj1
    have hsplit : [step1] ++ steps2 = ([step1] ++ s_pre) ++ s_suf := by
      rw [hs2_eq, List.append_assoc]
    rw [hsplit, planToSchedule_append]
    have hcomp_pre : y' j ≤ totalWork (planToSchedule ([step1] ++ s_pre)) j := by
      rw [planToSchedule_append, totalWork_append]
      simp only [planToSchedule_cons, planToSchedule_nil, totalWork_cons, totalWork_nil, add_zero]
      have h1 := hw1_eq j
      linarith
    rw [completionTime_append_of_le _ _ _ _ (hy j) hcomp_pre]
    have hle := completionTime_le_totalDuration (planToSchedule ([step1] ++ s_pre)) y' j hcomp_pre
    have hdur_pre : totalDuration (planToSchedule ([step1] ++ s_pre)) =
        step1.duration + totalDuration (planToSchedule s_pre) := by
      rw [planToSchedule_append, totalDuration_append]; simp
    rw [hdur_pre] at hle
    have hfilt_eq : (activeScales R y').filter
        (fun ℓ => prefixSum y' 1 < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1)) =
        (activeScales R y').filter (fun ℓ => (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1)) := by
      ext ℓ
      simp only [Finset.mem_filter]
      constructor
      · exact fun ⟨hA, _, hhi⟩ => ⟨hA, hhi⟩
      · intro ⟨hA, hhi⟩
        have hlo := ((mem_activeScales (by omega) R hy).mp hA).1
        rw [hpre1]
        exact ⟨hA, hlo, hhi⟩
    rw [hfilt_eq, hpre1] at hdur_j
    linarith

lemma sum_prefixSum_eq_optCost {n : ℕ} {y' : Fin n → ℝ} (hmono : Monotone y') :
    ∑ j : Fin n, prefixSum y' (j.1 + 1) = optCost n y' := by
  rw [optCost_eq_spt_of_monotone hmono]
  unfold prefixSum
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun j : Fin n => i.1 < j.1 + 1)).card = n - i.1 := by
    have hbij : (Finset.univ.filter (fun j : Fin n => i.1 < j.1 + 1)).card =
        (Finset.Ico i.1 n).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_Ico.mpr ⟨by omega, j.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro m hm
        rw [Finset.mem_Ico] at hm
        exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  rw [hcard]

lemma regime1_extra_cost_le {n : ℕ} (hn : 2 ≤ n) {R : ℕ} (hR : 16 ≤ R)
    {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (hmono : Monotone y')
    (u₁ u₂ : Fin (n - 1)) :
    (n : ℝ) * ((regime1Step hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂).1.duration - y' ⟨0, by omega⟩) ≤
      (16 / (R : ℝ) ^ 3) * optCost n y' := by
  have hsub := regime1Step_duration_sub_le hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂
  split_ifs at hsub with hsmall
  · have hopt_nn : 0 ≤ optCost n y' := optCost_nonneg (fun j => le_of_lt (hy j))
    have h1 : (n : ℝ) * ((regime1Step hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂).1.duration -
        y' ⟨0, by omega⟩) ≤ (n : ℝ) * 0 :=
      mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg n)
    have h2 : 0 ≤ (16 / (R : ℝ) ^ 3) * optCost n y' := by positivity
    linarith
  · have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    have hnm1_ge : R ≤ n - 1 := by omega
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast (by omega : 0 < n - 1)
    have hn_le : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - 1) := by omega
      exact_mod_cast this
    have hR_le_nm1 : (R : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnm1_ge
    set S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 1 ≤ j.1)
    have hScard : S.card = n - 1 := by
      have hbij : S.card = (Finset.Ico 1 n).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_Ico.mpr ⟨hj, j.2⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_Ico] at hm
          exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    have hpack := packing_lower_bound_sq (fun j => le_of_lt (hy j)) S
      (le_of_lt (hy ⟨0, by omega⟩)) (fun j hj => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hmono (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))
    rw [hScard] at hpack
    have hRsq_opt : (R : ℝ) ^ 2 / 2 * y' ⟨0, by omega⟩ ≤ optCost n y' := by
      have hsq : (R : ℝ) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have h1 : (R : ℝ) ^ 2 / 2 * y' ⟨0, by omega⟩ ≤
          ((n - 1 : ℕ) : ℝ) ^ 2 / 2 * y' ⟨0, by omega⟩ :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (hy ⟨0, by omega⟩))
      linarith
    have hstep1 : (n : ℝ) * ((regime1Step hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂).1.duration -
        y' ⟨0, by omega⟩) ≤ (8 / (R : ℝ)) * y' ⟨0, by omega⟩ := by
      calc (n : ℝ) * ((regime1Step hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂).1.duration -
              y' ⟨0, by omega⟩)
          ≤ (n : ℝ) * (4 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ)) * y' ⟨0, by omega⟩) :=
            mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg n)
        _ ≤ (2 * ((n - 1 : ℕ) : ℝ)) * (4 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ)) * y' ⟨0, by omega⟩) :=
            mul_le_mul_of_nonneg_right hn_le (by
              have := hy ⟨0, by omega⟩; positivity)
        _ = (8 / (R : ℝ)) * y' ⟨0, by omega⟩ := by
            field_simp [ne_of_gt hR_pos, ne_of_gt hnm1_pos]
            ring
    have hstep2 : (8 / (R : ℝ)) * y' ⟨0, by omega⟩ ≤ (16 / (R : ℝ) ^ 3) * optCost n y' := by
      have h1 : (8 / (R : ℝ)) * y' ⟨0, by omega⟩ =
          (16 / (R : ℝ) ^ 3) * ((R : ℝ) ^ 2 / 2 * y' ⟨0, by omega⟩) := by
        field_simp [ne_of_gt hR_pos]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hRsq_opt (by positivity)
    linarith

lemma regime2_extra_cost_le {n : ℕ} (hn : 1 ≤ n) {R : ℕ} (hR : 16 ≤ R)
    {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (hmono : Monotone y') :
    ∑ j : Fin n, ∑ ℓ ∈ (activeScales R y').filter (fun ℓ => (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1)),
        2 * tau R y' ℓ ≤
      (256 / (R : ℝ) ^ 3) * optCost n y' := by
  have hswap : ∑ j : Fin n,
      ∑ ℓ ∈ (activeScales R y').filter (fun ℓ => (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1)),
        2 * tau R y' ℓ =
      ∑ ℓ ∈ activeScales R y',
        ((Finset.univ.filter (fun j : Fin n => (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1))).card : ℝ) *
          (2 * tau R y' ℓ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hterm : ∀ ℓ ∈ activeScales R y',
      ((Finset.univ.filter (fun j : Fin n => (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1))).card : ℝ) *
        (2 * tau R y' ℓ) ≤ (32 / (R : ℝ)) * (2 : ℝ) ^ ℓ := by
    intro ℓ hℓ
    have hmem := (mem_activeScales hn R hy).mp hℓ
    have hT0 : 0 < (2 : ℝ) ^ ℓ := zpow_pos (by norm_num) ℓ
    have hklt : kOf y' ((2 : ℝ) ^ ℓ) < n := kOf_lt_n hy hmem.2.1 hn
    have hkspec := kOf_spec hy hT0 hmem.2.1 hn
    have hsub : Finset.univ.filter (fun j : Fin n => (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1)) ⊆
        Finset.univ.filter (fun j : Fin n => kOf y' ((2 : ℝ) ^ ℓ) ≤ j.1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hlt
      push Not at hlt
      have hle : prefixSum y' (j.1 + 1) ≤ prefixSum y' (kOf y' ((2 : ℝ) ^ ℓ)) :=
        prefixSum_mono hy (by omega) (le_of_lt (kOf_lt_n hy hmem.2.1 hn))
      linarith [hkspec.1]
    have hcard_ge : (Finset.univ.filter (fun j : Fin n => kOf y' ((2 : ℝ) ^ ℓ) ≤ j.1)).card =
        mOf y' ((2 : ℝ) ^ ℓ) + 1 := by
      have h1 : (Finset.univ.filter (fun j : Fin n => kOf y' ((2 : ℝ) ^ ℓ) ≤ j.1)).card =
          n - kOf y' ((2 : ℝ) ^ ℓ) := by
        have hbij : (Finset.univ.filter (fun j : Fin n => kOf y' ((2 : ℝ) ^ ℓ) ≤ j.1)).card =
            (Finset.Ico (kOf y' ((2 : ℝ) ^ ℓ)) n).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_Ico.mpr ⟨hj, j.2⟩
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro m hm
            rw [Finset.mem_Ico] at hm
            exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      have h2 : mOf y' ((2 : ℝ) ^ ℓ) = n - (kOf y' ((2 : ℝ) ^ ℓ) + 1) := by
        rw [← card_SOf]
        have hbij : (SOf y' ((2 : ℝ) ^ ℓ)).card =
            (Finset.Ico (kOf y' ((2 : ℝ) ^ ℓ) + 1) n).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj
            simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_Ico.mpr ⟨hj, j.2⟩
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro m hm
            rw [Finset.mem_Ico] at hm
            exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      omega
    have hcard_le : (Finset.univ.filter (fun j : Fin n => (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1))).card ≤
        2 * mOf y' ((2 : ℝ) ^ ℓ) := by
      have hle := Finset.card_le_card hsub
      rw [hcard_ge] at hle
      have hm_ge : R ≤ mOf y' ((2 : ℝ) ^ ℓ) := hmem.2.2.1
      omega
    have hcard_real : ((Finset.univ.filter (fun j : Fin n => (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1))).card : ℝ) ≤
        2 * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) := by exact_mod_cast hcard_le
    have hm_pos : (0 : ℝ) < (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) := by
      have : 0 < mOf y' ((2 : ℝ) ^ ℓ) := by omega
      exact_mod_cast this
    have hτ_nn : 0 ≤ 2 * tau R y' ℓ := by dsimp [tau]; positivity
    calc ((Finset.univ.filter (fun j : Fin n => (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1))).card : ℝ) *
            (2 * tau R y' ℓ)
        ≤ (2 * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ)) * (2 * tau R y' ℓ) :=
          mul_le_mul_of_nonneg_right hcard_real hτ_nn
      _ = (32 / (R : ℝ)) * (2 : ℝ) ^ ℓ := by
          dsimp [tau]
          field_simp [ne_of_gt hR_pos, ne_of_gt hm_pos]
          ring
  calc ∑ ℓ ∈ activeScales R y',
          ((Finset.univ.filter (fun j : Fin n => (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1))).card : ℝ) *
            (2 * tau R y' ℓ)
      ≤ ∑ ℓ ∈ activeScales R y', (32 / (R : ℝ)) * (2 : ℝ) ^ ℓ :=
        Finset.sum_le_sum hterm
    _ = (32 / (R : ℝ)) * ∑ ℓ ∈ activeScales R y', (2 : ℝ) ^ ℓ := by
        rw [Finset.mul_sum]
    _ ≤ (256 / (R : ℝ) ^ 3) * optCost n y' := by
        by_cases hne : (activeScales R y').Nonempty
        · set ℓ_max := (activeScales R y').max' hne
          have hℓ_max_mem : ℓ_max ∈ activeScales R y' := Finset.max'_mem _ hne
          have hsum_le : ∑ ℓ ∈ activeScales R y', (2 : ℝ) ^ ℓ ≤ 2 * (2 : ℝ) ^ ℓ_max :=
            sum_zpow_two_le (fun ℓ hℓ => Finset.le_max' _ ℓ hℓ)
          have hopt_bound := activeScale_two_pow_le_optCost hn hy hmono hℓ_max_mem
          have htwo_le : (2 : ℝ) ^ ℓ_max ≤ (4 / (R : ℝ) ^ 2) * optCost n y' := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            linarith
          calc (32 / (R : ℝ)) * ∑ ℓ ∈ activeScales R y', (2 : ℝ) ^ ℓ
              ≤ (32 / (R : ℝ)) * (2 * (2 : ℝ) ^ ℓ_max) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ ≤ (32 / (R : ℝ)) * (2 * ((4 / (R : ℝ) ^ 2) * optCost n y')) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = (256 / (R : ℝ) ^ 3) * optCost n y' := by
                field_simp [ne_of_gt hR_pos]; ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
          have hopt_nn : 0 ≤ optCost n y' := optCost_nonneg (fun j => le_of_lt (hy j))
          positivity

/-! ## Section 5: Main Consistency Theorem -/

/-- For every `ω : DyadicOmega R n y`, the two-regime dyadic random-probing scheduler
    achieves deterministic consistency `(1 + 512 / R^3) * optCost n y`. -/
theorem dyadicRun_consistency (R : ℕ) (hR : 16 ≤ R) (n : ℕ) (y : Fin n → ℝ)
    (hy : ∀ j, 0 < y j) (ω : DyadicOmega R n y) :
    totalCompletionTime (dyadicRun R hR n y ω y) y ≤
      (1 + 512 / (R : ℝ) ^ 3) * optCost n y := by
  by_cases hn : n ≤ 1
  · have hrun : dyadicRun R hR n y ω y = roundRobinSchedule y := by
      unfold dyadicRun; simp [hn]
    rw [hrun]
    have hrr : totalCompletionTime (roundRobinSchedule y) y = optCost n y := by
      unfold totalCompletionTime optCost
      simp_rw [completionTime_roundRobinSchedule (fun j => le_of_lt (hy j))]
      cases n with
      | zero => simp
      | succ m =>
        have hm : m = 0 := by omega
        subst hm
        simp
    rw [hrr]
    have hopt_nn : 0 ≤ optCost n y := optCost_nonneg (fun j => le_of_lt (hy j))
    have hpos : (0 : ℝ) ≤ 512 / (R : ℝ) ^ 3 := by positivity
    nlinarith
  · have hn2 : 2 ≤ n := by omega
    set σ := Tuple.sort y
    set y' := y ∘ σ
    have hy' : ∀ j, 0 < y' j := fun j => hy (σ j)
    have hmono : Monotone y' := Tuple.monotone_sort y
    have hy0 : 0 < y' ⟨0, by omega⟩ := hy' ⟨0, by omega⟩
    have hω : DyadicOmega R n y =
        ((Fin (n - 1) × Fin (n - 1)) ×
          ((ℓ : activeScales R y') →
            {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
            {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))})) := by
      unfold DyadicOmega; simp [hn, y', σ]
    set ω' := cast hω ω
    have hrun : dyadicRun R hR n y ω y =
        reindexSchedule σ (execPlan (dyadicPlan hn2 R hR y' hy0 ω'.1.1 ω'.1.2 ω'.2)
          (fun _ => 0) y') := by
      have hy0' : 0 < (y ∘ Tuple.sort y) ⟨0, by omega⟩ := hy0
      dsimp only [dyadicRun]
      simp only [hn, hy0', ↓reduceDIte]
      rfl
    rw [hrun, totalCompletionTime_reindex, ← optCost_perm y σ]
    change totalCompletionTime (execPlan (dyadicPlan hn2 R hR y' hy0 ω'.1.1 ω'.1.2 ω'.2)
        (fun _ => 0) y') y' ≤ (1 + 512 / (R : ℝ) ^ 3) * optCost n y'
    unfold totalCompletionTime
    have hper := dyadicPlan_completionTime_le hn2 hR hy' hmono ω'.1.1 ω'.1.2 ω'.2
    have hsum_le : ∑ j : Fin n,
        completionTime (execPlan (dyadicPlan hn2 R hR y' hy0 ω'.1.1 ω'.1.2 ω'.2)
          (fun _ => 0) y') y' j ≤
        ∑ j : Fin n, prefixSum y' (j.1 + 1) +
        (n : ℝ) * ((regime1Step hn2 R hR y' hy0 ω'.1.1 ω'.1.2).1.duration - y' ⟨0, by omega⟩) +
        ∑ j : Fin n, ∑ ℓ ∈ (activeScales R y').filter
          (fun ℓ => (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1)), 2 * tau R y' ℓ := by
      calc ∑ j : Fin n,
            completionTime (execPlan (dyadicPlan hn2 R hR y' hy0 ω'.1.1 ω'.1.2 ω'.2)
              (fun _ => 0) y') y' j
          ≤ ∑ j : Fin n, (prefixSum y' (j.1 + 1) +
              ((regime1Step hn2 R hR y' hy0 ω'.1.1 ω'.1.2).1.duration - y' ⟨0, by omega⟩) +
              ∑ ℓ ∈ (activeScales R y').filter
                (fun ℓ => (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1)), 2 * tau R y' ℓ) :=
            Finset.sum_le_sum fun j _ => hper j
        _ = ∑ j : Fin n, prefixSum y' (j.1 + 1) +
            ∑ _j : Fin n, ((regime1Step hn2 R hR y' hy0 ω'.1.1 ω'.1.2).1.duration -
              y' ⟨0, by omega⟩) +
            ∑ j : Fin n, ∑ ℓ ∈ (activeScales R y').filter
              (fun ℓ => (2 : ℝ) ^ ℓ < prefixSum y' (j.1 + 1)), 2 * tau R y' ℓ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = _ := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
    have h1 := sum_prefixSum_eq_optCost hmono
    have h2 := regime1_extra_cost_le hn2 hR hy' hmono ω'.1.1 ω'.1.2
    have h3 := regime2_extra_cost_le (by omega) hR hy' hmono
    have hopt_nn : 0 ≤ optCost n y' := optCost_nonneg (fun j => le_of_lt (hy' j))
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    have h272 : (1 + 16 / (R : ℝ) ^ 3 + 256 / (R : ℝ) ^ 3) * optCost n y' ≤
        (1 + 512 / (R : ℝ) ^ 3) * optCost n y' := by
      have hcoef : 1 + 16 / (R : ℝ) ^ 3 + 256 / (R : ℝ) ^ 3 ≤ 1 + 512 / (R : ℝ) ^ 3 := by
        have hpos : (0 : ℝ) < (R : ℝ) ^ 3 := by positivity
        have hdiff : 512 / (R : ℝ) ^ 3 - (16 / (R : ℝ) ^ 3 + 256 / (R : ℝ) ^ 3) =
            240 / (R : ℝ) ^ 3 := by ring
        have hnn : 0 ≤ 240 / (R : ℝ) ^ 3 := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right hcoef hopt_nn
    linarith

/-- Main Consistency Theorem: for every `R ≥ 16`, `n : ℕ`, and positive predictions `y`,
    the two-regime dyadic random-probing scheduler is `(1 + 512 / R^3)`-consistent. -/
theorem dyadicProbeScheduler_consistency (R : ℕ) (hR : 16 ≤ R) (n : ℕ) (y : Fin n → ℝ)
    (hy : ∀ j, 0 < y j) :
    expectedCost (dyadicProbeScheduler R hR) n y y ≤
      (1 + 512 / (R : ℝ) ^ 3) * optCost n y := by
  unfold expectedCost
  have : Nonempty ((dyadicProbeScheduler R hR).Ω n y) :=
    (dyadicProbeScheduler R hR).nonemptyΩ n y
  have hcard_pos : (0 : ℝ) < (Fintype.card ((dyadicProbeScheduler R hR).Ω n y) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hcard_pos]
  calc ∑ ω : (dyadicProbeScheduler R hR).Ω n y,
          totalCompletionTime ((dyadicProbeScheduler R hR).run n y ω y) y
      ≤ ∑ _ω : (dyadicProbeScheduler R hR).Ω n y,
          (1 + 512 / (R : ℝ) ^ 3) * optCost n y := by
        refine Finset.sum_le_sum fun ω _ => ?_
        exact dyadicRun_consistency R hR n y hy ω
    _ = (1 + 512 / (R : ℝ) ^ 3) * optCost n y *
          (Fintype.card ((dyadicProbeScheduler R hR).Ω n y) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end

end CubeRootScheduling.Upper
