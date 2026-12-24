import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# WSEPT has no Delta-independent guarantee on any fixed number `m ≥ 2` of machines

Instance family `I_{m,k}` (`m ≥ 2`, `k ≥ 2`) for `P_m || E[Σ w_j C_j]`:
* `m` deterministic jobs `A` with processing time `1` and weight `2` (ratio `w/E[P] = 2`);
* `N = k^(2m-2)` independent jobs `B_i` with `P = k^(m+1)` w.p. `1/k^(2m)` and `P = 0` otherwise,
  weight `1/k^(m-1) = E[P]` (ratio `1`), squared coefficient of variation `Δ = k^(2m) - 1`.
WSEPT = list scheduling in order `A_1, ..., A_m, B_0, ..., B_{N-1}`.
The fixed (hence non-anticipatory) list policy `B_0, ..., B_{N-1}, A_1, ..., A_m` costs at most
`m(m+1) + 3` in expectation, while WSEPT costs at least `k^(m-1) + 2m`.
Hence `E[WSEPT] / E[OPT] ≥ ((Δ+1)^((m-1)/(2m)) + 2m) / (m(m+1) + 3) = Ω_m(Δ^((m-1)/(2m)))`.
For every fixed `m ≥ 3`, `(m-1)/(2m) ≥ 1/3 > 1/4`, strictly dominating `Δ^(1/4)` and approaching
`1/2` as `m → ∞`.
-/

namespace WseptGapGeneral

open Finset

/-- Pick the first index in `is` minimizing `loads`, starting from accumulator `best`. -/
def argminAux {m : ℕ} (loads : Fin m → ℚ) : Fin m → List (Fin m) → Fin m
  | best, [] => best
  | best, i :: is =>
      if loads i < loads best then argminAux loads i is else argminAux loads best is

/-- Machine index of minimum current load on `m` identical machines (smallest index breaks ties). -/
def minMachine {m : ℕ} (hm : 0 < m) (loads : Fin m → ℚ) : Fin m :=
  argminAux loads ⟨0, hm⟩ (List.finRange m)

/-- Greedy list scheduling on `m` identical machines from initial free times `loads`: each job in
turn starts on a machine of minimum current load (`minMachine`) and completes at `loads i + p`.
Returns the list of completion times. -/
def ls {m : ℕ} (hm : 0 < m) : (Fin m → ℚ) → List ℚ → List ℚ
  | _, [] => []
  | loads, p :: ps =>
      let i := minMachine hm loads
      (loads i + p) :: ls hm (Function.update loads i (loads i + p)) ps

/-- Total weighted completion time of a list of jobs `(weight, processing time)` list-scheduled on
`m` identical machines from time 0. -/
def cost {m : ℕ} (hm : 0 < m) (jobs : List (ℚ × ℚ)) : ℚ :=
  (List.zipWith (· * ·) (jobs.map Prod.fst) (ls hm (fun _ => 0) (jobs.map Prod.snd))).sum

/-- Number of `B` jobs in `I_{m,k}`. -/
def NB (m k : ℕ) : ℕ := k ^ (2 * m - 2)
/-- Probability that a `B` job is long. -/
def pB (m k : ℕ) : ℚ := 1 / (k : ℚ) ^ (2 * m)
/-- Long processing time of a `B` job. -/
def LB (m k : ℕ) : ℚ := (k : ℚ) ^ (m + 1)
/-- Weight of a `B` job. -/
def wB (m k : ℕ) : ℚ := 1 / (k : ℚ) ^ (m - 1)
/-- Expected processing time of a `B` job. -/
def meanB (m k : ℕ) : ℚ := pB m k * LB m k
/-- Second moment of a `B` job's processing time. -/
def secondB (m k : ℕ) : ℚ := pB m k * LB m k ^ 2

/-- Probability of realization `ω` (`ω i = true` iff `B_i` is long). -/
def prob (m k : ℕ) (ω : Fin (NB m k) → Bool) : ℚ :=
  ∏ i, if ω i then pB m k else 1 - pB m k

/-- Expectation over realizations. -/
def E (m k : ℕ) (f : (Fin (NB m k) → Bool) → ℚ) : ℚ :=
  ∑ ω, prob m k ω * f ω

def aJobs (m : ℕ) : List (ℚ × ℚ) := List.replicate m (2, 1)

def bJobs (m k : ℕ) (ω : Fin (NB m k) → Bool) : List (ℚ × ℚ) :=
  (List.finRange (NB m k)).map (fun i => (wB m k, if ω i then LB m k else 0))

/-- WSEPT order: `m` ratio-2 jobs `A` before `NB m k` ratio-1 jobs `B`. -/
def wseptJobs (m k : ℕ) (ω : Fin (NB m k) → Bool) : List (ℚ × ℚ) :=
  aJobs m ++ bJobs m k ω

/-- An alternative fixed list policy (non-anticipatory). -/
def altJobs (m k : ℕ) (ω : Fin (NB m k) → Bool) : List (ℚ × ℚ) :=
  bJobs m k ω ++ aJobs m

/-! ## Helper material: list scheduling on `m` machines -/

/-- Weighted cost of list scheduling `jobs` from machine free times `loads`. -/
def costFrom {m : ℕ} (hm : 0 < m) : (Fin m → ℚ) → List (ℚ × ℚ) → ℚ
  | _, [] => 0
  | loads, j :: js =>
      j.1 * (loads (minMachine hm loads) + j.2) +
        costFrom hm (Function.update loads (minMachine hm loads)
          (loads (minMachine hm loads) + j.2)) js

lemma zipWith_ls_eq {m : ℕ} (hm : 0 < m) (js : List (ℚ × ℚ)) (loads : Fin m → ℚ) :
    (List.zipWith (· * ·) (js.map Prod.fst) (ls hm loads (js.map Prod.snd))).sum =
      costFrom hm loads js := by
  induction js generalizing loads with
  | nil => simp [ls, costFrom]
  | cons j js ih => simp [ls, costFrom, ih]

lemma cost_eq {m : ℕ} (hm : 0 < m) (js : List (ℚ × ℚ)) :
    cost hm js = costFrom hm (fun _ => 0) js :=
  zipWith_ls_eq hm js _

lemma argminAux_le {m : ℕ} (loads : Fin m → ℚ) :
    ∀ (is : List (Fin m)) (best : Fin m),
      loads (argminAux loads best is) ≤ loads best ∧
        ∀ j ∈ is, loads (argminAux loads best is) ≤ loads j
  | [], best => by simp [argminAux]
  | i :: is, best => by
    simp only [argminAux]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := argminAux_le loads is i
      refine ⟨by linarith, fun j hj => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact h1
      · exact h2 j hj
    · obtain ⟨h1, h2⟩ := argminAux_le loads is best
      refine ⟨h1, fun j hj => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · linarith
      · exact h2 j hj

lemma minMachine_le {m : ℕ} (hm : 0 < m) (loads : Fin m → ℚ) (j : Fin m) :
    loads (minMachine hm loads) ≤ loads j :=
  (argminAux_le loads _ _).2 j (List.mem_finRange j)

/-- If every machine is free no earlier than `c` and all data are nonnegative, every job
completes at time `≥ c`. -/
lemma costFrom_ge {m : ℕ} (hm : 0 < m) (c : ℚ) (js : List (ℚ × ℚ))
    (hjs : ∀ x ∈ js, 0 ≤ x.1 ∧ 0 ≤ x.2) (loads : Fin m → ℚ) (hl : ∀ i, c ≤ loads i) :
    c * (js.map Prod.fst).sum ≤ costFrom hm loads js := by
  induction js generalizing loads with
  | nil => simp [costFrom]
  | cons j js ih =>
    have hj := hjs j (by simp)
    have hrest : ∀ x ∈ js, 0 ≤ x.1 ∧ 0 ≤ x.2 := fun x hx => hjs x (by simp [hx])
    simp only [List.map_cons, List.sum_cons, costFrom]
    have hi := hl (minMachine hm loads)
    have h1 := ih hrest (Function.update loads (minMachine hm loads)
      (loads (minMachine hm loads) + j.2)) (fun i => by
        rw [Function.update_apply]
        split_ifs
        · linarith [hj.2]
        · exact hl i)
    have h2 : j.1 * c ≤ j.1 * (loads (minMachine hm loads) + j.2) :=
      mul_le_mul_of_nonneg_left (by linarith [hj.2]) hj.1
    linarith

/-- Balance invariant: every load is `c q` or `c (q + 1)`, and exactly `r < m` loads are
`c (q + 1)`. -/
def Bal (m : ℕ) (c : ℚ) (loads : Fin m → ℚ) (q r : ℕ) : Prop :=
  (∀ i, loads i = c * q ∨ loads i = c * (q + 1)) ∧
    (univ.filter (fun i => loads i = c * (q + 1))).card = r ∧ r < m

lemma bal_min {m : ℕ} (hm : 0 < m) {c : ℚ} (hc : 0 < c) {loads : Fin m → ℚ} {q r : ℕ}
    (h : Bal m c loads q r) : loads (minMachine hm loads) = c * q := by
  obtain ⟨h1, h2, h3⟩ := h
  have hex : ∃ i, loads i = c * q := by
    by_contra hne
    simp only [not_exists] at hne
    have hu : univ.filter (fun i => loads i = c * (q + 1)) = univ := by
      apply Finset.filter_true_of_mem
      intro i _
      rcases h1 i with h | h
      · exact absurd h (hne i)
      · exact h
    rw [hu, Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨i, hi⟩ := hex
  have hle := minMachine_le hm loads i
  rcases h1 (minMachine hm loads) with h | h
  · exact h
  · rw [h, hi] at hle
    linarith

lemma bal_step {m : ℕ} (hm : 0 < m) {c : ℚ} (hc : 0 < c) {loads : Fin m → ℚ} {q r : ℕ}
    (h : Bal m c loads q r) :
    ∃ q' r', q' * m + r' = q * m + r + 1 ∧
      Bal m c (Function.update loads (minMachine hm loads)
        (loads (minMachine hm loads) + c)) q' r' := by
  have hmin := bal_min hm hc h
  obtain ⟨h1, h2, h3⟩ := h
  set i0 := minMachine hm loads
  set L' := Function.update loads i0 (loads i0 + c) with hL'
  have hL'i0 : L' i0 = c * (q + 1) := by
    rw [hL', Function.update_self, hmin]; ring
  have hL'j : ∀ j, j ≠ i0 → L' j = loads j := fun j hj => Function.update_of_ne hj _ _
  have hfilt : univ.filter (fun j => L' j = c * (q + 1)) =
      insert i0 (univ.filter (fun j => loads j = c * (q + 1))) := by
    ext j
    by_cases hj : j = i0
    · subst hj; simp [hL'i0]
    · simp [hL'j j hj, hj]
  have hnot : i0 ∉ univ.filter (fun j => loads j = c * (q + 1)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmin]
    intro h
    linarith
  have hcard : (univ.filter (fun j => L' j = c * (q + 1))).card = r + 1 := by
    rw [hfilt, Finset.card_insert_of_notMem hnot, h2]
  by_cases hr : r + 1 < m
  · refine ⟨q, r + 1, by ring, ?_, hcard, hr⟩
    intro j
    by_cases hj : j = i0
    · rw [hj]; right; exact hL'i0
    · rw [hL'j j hj]; exact h1 j
  · have hr' : r + 1 = m := by omega
    have hall : ∀ j, L' j = c * (q + 1) := by
      have hu : univ.filter (fun j => L' j = c * (q + 1)) = univ :=
        Finset.eq_univ_of_card _ (by rw [hcard, hr', Fintype.card_fin])
      intro j
      have hj : j ∈ univ.filter (fun j => L' j = c * (q + 1)) := by rw [hu]; exact mem_univ j
      exact (Finset.mem_filter.1 hj).2
    refine ⟨q + 1, 0, ?_, ?_, ?_, hm⟩
    · rw [← hr']; ring
    · intro j; left; push_cast; exact hall j
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      rw [hall j]
      push_cast
      intro h
      linarith

/-! ## WSEPT lower bound -/

lemma wsept_A {m : ℕ} (hm : 0 < m) (js : List (ℚ × ℚ)) (hjs : ∀ x ∈ js, 0 ≤ x.1 ∧ 0 ≤ x.2) :
    ∀ (t : ℕ) (loads : Fin m → ℚ) (q r : ℕ), Bal m 1 loads q r → q * m + r + t = m →
      2 * (t : ℚ) + (js.map Prod.fst).sum ≤
        costFrom hm loads (List.replicate t ((2 : ℚ), (1 : ℚ)) ++ js)
  | 0, loads, q, r, hbal, ht => by
    obtain ⟨h1, h2, h3⟩ := hbal
    have hq : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · omega
      · exact hq
    have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
    have hl : ∀ i, (1 : ℚ) ≤ loads i := by
      intro i
      rcases h1 i with h | h <;> rw [h] <;> linarith
    have := costFrom_ge hm 1 js hjs loads hl
    simp only [Nat.cast_zero, mul_zero, zero_add, List.replicate_zero, List.nil_append]
    linarith
  | t + 1, loads, q, r, hbal, ht => by
    have hmin := bal_min hm one_pos hbal
    obtain ⟨q', r', hq', hbal'⟩ := bal_step hm one_pos hbal
    have ih := wsept_A hm js hjs t _ q' r' hbal' (by omega)
    simp only [List.replicate_succ, List.cons_append, costFrom]
    rw [hmin] at ih ⊢
    have hq0 : (0 : ℚ) ≤ q := by positivity
    push_cast
    linarith

/-- The `B` job attached to a realization bit. -/
def gB (m k : ℕ) (x : Bool) : ℚ × ℚ := (wB m k, if x then LB m k else 0)

lemma bJobs_eq (m k : ℕ) (ω : Fin (NB m k) → Bool) :
    bJobs m k ω = (List.ofFn ω).map (gB m k) := by
  rw [bJobs, List.ofFn_eq_map, List.map_map]
  rfl

lemma LB_pos (m k : ℕ) (hk : 2 ≤ k) : 0 < LB m k := by
  have : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold LB; positivity

lemma wB_nonneg (m k : ℕ) : 0 ≤ wB m k := by unfold wB; positivity

/-- Each definition in terms of `x = k` and `y = k^n`, where `m = n + 1`. -/
lemma defs_eq (n k : ℕ) :
    ((NB (n + 1) k : ℕ) : ℚ) = ((k : ℚ) ^ n) ^ 2 ∧
    pB (n + 1) k = 1 / (((k : ℚ) ^ n) ^ 2 * (k : ℚ) ^ 2) ∧
    LB (n + 1) k = (k : ℚ) ^ n * (k : ℚ) ^ 2 ∧
    wB (n + 1) k = 1 / (k : ℚ) ^ n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold NB; rw [show 2 * (n + 1) - 2 = 2 * n by omega]; push_cast; ring
  · unfold pB; ring
  · unfold LB; ring
  · unfold wB; rw [Nat.add_sub_cancel]

lemma NB_wB (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    ((NB m k : ℕ) : ℚ) * wB m k = (k : ℚ) ^ (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨h1, -, -, h4⟩ := defs_eq n k
  have hk0 : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [h1, h4, Nat.add_sub_cancel]
  field_simp

lemma wsept_path (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) (ω : Fin (NB m k) → Bool) :
    (k : ℚ) ^ (m - 1) + 2 * (m : ℚ) ≤ cost (by omega : 0 < m) (wseptJobs m k ω) := by
  have hm0 : 0 < m := by omega
  have hnn : ∀ x ∈ bJobs m k ω, 0 ≤ x.1 ∧ 0 ≤ x.2 := by
    intro x hx
    rw [bJobs_eq, List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    refine ⟨wB_nonneg m k, ?_⟩
    cases y <;> simp [gB, (LB_pos m k hk).le]
  have hbal : Bal m 1 (fun _ => 0) 0 0 := by
    refine ⟨fun _ => Or.inl (by simp), ?_, hm0⟩
    simp
  have h := wsept_A hm0 (bJobs m k ω) hnn m _ 0 0 hbal (by omega)
  have hsum : ((bJobs m k ω).map Prod.fst).sum = (k : ℚ) ^ (m - 1) := by
    rw [← NB_wB m k hm hk, bJobs_eq, List.map_map, List.map_ofFn, List.sum_ofFn]
    simp [gB, Function.comp_def]
  rw [cost_eq, wseptJobs, aJobs]
  linarith

/-! ## Alternative policy: pathwise upper bound -/

lemma A_upper {m : ℕ} (hm : 0 < m) :
    ∀ (t : ℕ) (loads : Fin m → ℚ) (B0 : ℚ), (∃ μ, loads μ ≤ B0) →
      costFrom hm loads (List.replicate t ((2 : ℚ), (1 : ℚ))) ≤ 2 * t * B0 + t * (t + 1)
  | 0, loads, B0, _ => by simp [costFrom]
  | t + 1, loads, B0, ⟨μ, hμ⟩ => by
    have hle := minMachine_le hm loads μ
    have ih := A_upper hm t (Function.update loads (minMachine hm loads)
      (loads (minMachine hm loads) + 1)) (B0 + 1)
      ⟨minMachine hm loads, by rw [Function.update_self]; linarith⟩
    simp only [List.replicate_succ, costFrom]
    push_cast
    nlinarith

lemma alt_B {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : 2 ≤ k) (Q : ℕ) :
    ∀ (bs : List Bool) (loads : Fin m → ℚ) (q r : ℕ), Bal m (LB m k) loads q r →
      q * m + r + bs.count true < (Q + 1) * m →
      costFrom hm loads (bs.map (gB m k) ++ aJobs m) ≤
        wB m k * bs.length * (LB m k * Q) + wB m k * (LB m k * (bs.count true : ℕ)) +
          (2 * m * (LB m k * Q) + m * (m + 1))
  | [], loads, q, r, hbal, hQ => by
    have hL := LB_pos m k hk
    have hmin := bal_min hm hL hbal
    have hqQ : q ≤ Q := by
      have : q * m < (Q + 1) * m := by simp at hQ; omega
      have := Nat.lt_of_mul_lt_mul_right this
      omega
    have hqQ' : (q : ℚ) ≤ Q := by exact_mod_cast hqQ
    have h := A_upper hm m loads (LB m k * Q)
      ⟨minMachine hm loads, by rw [hmin]; exact mul_le_mul_of_nonneg_left hqQ' hL.le⟩
    simp only [List.map_nil, List.nil_append, List.length_nil, List.count_nil, Nat.cast_zero,
      mul_zero, zero_mul, zero_add, aJobs]
    linarith
  | x :: tl, loads, q, r, hbal, hQ => by
    have hL := LB_pos m k hk
    have hw := wB_nonneg m k
    have hmin := bal_min hm hL hbal
    have hqQ : q ≤ Q := by
      have : q * m < (Q + 1) * m := by omega
      have := Nat.lt_of_mul_lt_mul_right this
      omega
    have hqQ' : (q : ℚ) ≤ Q := by exact_mod_cast hqQ
    have hprod : wB m k * (LB m k * q) ≤ wB m k * (LB m k * Q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqQ' hL.le) hw
    cases x with
    | false =>
      have hc : (false :: tl).count true = tl.count true := by simp
      rw [hc] at hQ ⊢
      have ih := alt_B hm k hk Q tl loads q r hbal hQ
      simp only [List.map_cons, List.cons_append, costFrom, gB, Bool.false_eq_true, ↓reduceIte,
        add_zero, Function.update_eq_self, List.length_cons]
      rw [hmin]
      push_cast
      linarith
    | true =>
      have hc : (true :: tl).count true = tl.count true + 1 := by simp
      rw [hc] at hQ ⊢
      obtain ⟨q', r', hq', hbal'⟩ := bal_step hm hL hbal
      have ih := alt_B hm k hk Q tl _ q' r' hbal' (by omega)
      simp only [List.map_cons, List.cons_append, costFrom, gB, ↓reduceIte, List.length_cons]
      rw [hmin] at ih ⊢
      push_cast at ih ⊢
      linarith

/-- Number of long `B` jobs. -/
def Kc (m k : ℕ) (ω : Fin (NB m k) → Bool) : ℕ := (List.ofFn ω).count true

lemma count_true_cast (bs : List Bool) :
    ((bs.count true : ℕ) : ℚ) = (bs.map (fun x => if x then (1 : ℚ) else 0)).sum := by
  induction bs with
  | nil => simp
  | cons x tl ih => cases x <;> simp [ih]; ring

lemma Kc_cast (m k : ℕ) (ω : Fin (NB m k) → Bool) :
    ((Kc m k ω : ℕ) : ℚ) = ∑ i, if ω i then (1 : ℚ) else 0 := by
  rw [Kc, count_true_cast, List.map_ofFn, List.sum_ofFn]
  rfl

lemma Kc_eq_card (m k : ℕ) (ω : Fin (NB m k) → Bool) :
    Kc m k ω = (univ.filter (fun i => ω i = true)).card := by
  have h := Kc_cast m k ω
  rw [← Finset.natCast_card_filter] at h
  exact_mod_cast h

lemma alt_path (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) (ω : Fin (NB m k) → Bool) :
    cost (by omega : 0 < m) (altJobs m k ω) ≤
      (((NB m k : ℕ) : ℚ) * wB m k + 2 * m) * LB m k * ((Kc m k ω / m : ℕ) : ℚ) +
        wB m k * LB m k * ((Kc m k ω : ℕ) : ℚ) + m * (m + 1) := by
  have hm0 : 0 < m := by omega
  have hL := LB_pos m k hk
  have hbal : Bal m (LB m k) (fun _ => 0) 0 0 := by
    refine ⟨fun _ => Or.inl (by simp), ?_, hm0⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    simp only [Nat.cast_zero, zero_add, mul_one]
    exact hL.ne
  have hQ : 0 * m + 0 + (List.ofFn ω).count true < (Kc m k ω / m + 1) * m := by
    have h1 := Nat.div_add_mod (Kc m k ω) m
    have h2 := Nat.mod_lt (Kc m k ω) hm0
    have h3 : (Kc m k ω / m + 1) * m = m * (Kc m k ω / m) + m := by ring
    rw [Kc] at h1 h2 h3 ⊢
    omega
  have h := alt_B hm0 k hk (Kc m k ω / m) (List.ofFn ω) _ 0 0 hbal hQ
  have hK : (List.ofFn ω).count true = Kc m k ω := rfl
  rw [List.length_ofFn, hK] at h
  rw [cost_eq, altJobs, bJobs_eq]
  linarith

/-! ## Helper material: expectations -/

lemma E_prod (m k : ℕ) (g : Fin (NB m k) → Bool → ℚ) :
    E m k (fun ω => ∏ i, g i (ω i)) = ∏ i, (pB m k * g i true + (1 - pB m k) * g i false) := by
  have e : ∀ i, pB m k * g i true + (1 - pB m k) * g i false =
      ∑ b : Bool, (if b then pB m k else 1 - pB m k) * g i b := by
    intro i; simp
  simp_rw [e]
  rw [Fintype.prod_sum]
  unfold E prob
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma sum_prob (m k : ℕ) : ∑ ω, prob m k ω = 1 := by
  have h := E_prod m k (fun _ _ => 1)
  simp only [E, Finset.prod_const_one, mul_one] at h
  rw [h]
  simp

lemma E_add (m k : ℕ) (f g : (Fin (NB m k) → Bool) → ℚ) :
    E m k (fun ω => f ω + g ω) = E m k f + E m k g := by
  simp [E, mul_add, Finset.sum_add_distrib]

lemma E_mul (m k : ℕ) (c : ℚ) (f : (Fin (NB m k) → Bool) → ℚ) :
    E m k (fun ω => c * f ω) = c * E m k f := by
  simp only [E, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  ring

lemma E_const (m k : ℕ) (c : ℚ) : E m k (fun _ => c) = c := by
  simp [E, ← Finset.sum_mul, sum_prob]

lemma E_sum (m k : ℕ) {ι : Type*} (s : Finset ι) (f : ι → (Fin (NB m k) → Bool) → ℚ) :
    E m k (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, E m k (f i) := by
  simp only [E, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma pB_le_one (m k : ℕ) (hk : 2 ≤ k) : 0 ≤ pB m k ∧ pB m k ≤ 1 := by
  have hk1 : (1 : ℚ) ≤ (k : ℚ) ^ (2 * m) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
  refine ⟨by unfold pB; positivity, ?_⟩
  unfold pB; rw [div_le_one (by positivity)]; exact hk1

lemma prob_nonneg (m k : ℕ) (hk : 2 ≤ k) (ω : Fin (NB m k) → Bool) : 0 ≤ prob m k ω := by
  obtain ⟨hp0, hp1⟩ := pB_le_one m k hk
  unfold prob
  refine Finset.prod_nonneg (fun i _ => ?_)
  split_ifs <;> linarith

lemma E_mono (m k : ℕ) (hk : 2 ≤ k) (f g : (Fin (NB m k) → Bool) → ℚ)
    (hfg : ∀ ω, f ω ≤ g ω) : E m k f ≤ E m k g := by
  unfold E
  exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (prob_nonneg m k hk ω))

lemma E_prod_subset (m k : ℕ) (S : Finset (Fin (NB m k))) :
    E m k (fun ω => ∏ i ∈ S, if ω i then (1 : ℚ) else 0) = pB m k ^ S.card := by
  have h := E_prod m k (fun i b => if i ∈ S then (if b then 1 else 0) else 1)
  have e : (fun ω : Fin (NB m k) → Bool =>
      ∏ i, (if i ∈ S then (if ω i then (1 : ℚ) else 0) else 1)) =
      fun ω => ∏ i ∈ S, if ω i then (1 : ℚ) else 0 := by
    funext ω; rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [e] at h
  rw [h, Finset.prod_congr rfl (fun i _ => show _ = (if i ∈ S then pB m k else 1) from by
    by_cases hi : i ∈ S <;> simp [hi]), Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

lemma E_Kc (m k : ℕ) :
    E m k (fun ω => ((Kc m k ω : ℕ) : ℚ)) = ((NB m k : ℕ) : ℚ) * pB m k := by
  simp_rw [Kc_cast]
  rw [E_sum]
  have : ∀ i : Fin (NB m k), E m k (fun ω => if ω i then (1 : ℚ) else 0) = pB m k := by
    intro i
    have h := E_prod_subset m k {i}
    simpa using h
  simp [this]

lemma choose_Kc (m k : ℕ) (ω : Fin (NB m k) → Bool) :
    ((Nat.choose (Kc m k ω) m : ℕ) : ℚ) =
      ∑ S ∈ (univ : Finset (Fin (NB m k))).powersetCard m,
        ∏ i ∈ S, if ω i then (1 : ℚ) else 0 := by
  have hp : ∀ S : Finset (Fin (NB m k)), (∏ i ∈ S, if ω i then (1 : ℚ) else 0) =
      if S ⊆ univ.filter (fun i => ω i = true) then 1 else 0 := by
    intro S
    split_ifs with hS
    · apply Finset.prod_eq_one
      intro i hi
      simp [(Finset.mem_filter.1 (hS hi)).2]
    · rw [Finset.not_subset] at hS
      obtain ⟨i, hi, hiT⟩ := hS
      apply Finset.prod_eq_zero hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiT
      simp [hiT]
  rw [Kc_eq_card, ← Finset.card_powersetCard, Finset.sum_congr rfl (fun S _ => hp S),
    Finset.sum_boole]
  congr 2
  ext S
  simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
  tauto

lemma div_le_choose (K m : ℕ) (hm : 1 ≤ m) : K / m ≤ Nat.choose K m := by
  rcases Nat.lt_or_ge K m with h | h
  · rw [Nat.div_eq_of_lt h]; exact Nat.zero_le _
  · apply Nat.div_le_of_le_mul
    obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have e := Nat.add_one_mul_choose_eq n j
    have hpos := Nat.choose_pos (show j ≤ n by omega)
    have : n + 1 ≤ (n + 1) * Nat.choose n j := Nat.le_mul_of_pos_right _ hpos
    rw [e] at this
    linarith

lemma E_div (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    E m k (fun ω => ((Kc m k ω / m : ℕ) : ℚ)) ≤
      (((NB m k : ℕ) : ℚ) * pB m k) ^ m / (m.factorial : ℚ) := by
  have h1 : E m k (fun ω => ((Kc m k ω / m : ℕ) : ℚ)) ≤
      E m k (fun ω => ((Nat.choose (Kc m k ω) m : ℕ) : ℚ)) :=
    E_mono m k hk _ _ (fun ω => by exact_mod_cast div_le_choose _ m (by omega))
  have h2 : E m k (fun ω => ((Nat.choose (Kc m k ω) m : ℕ) : ℚ)) =
      ((Nat.choose (NB m k) m : ℕ) : ℚ) * pB m k ^ m := by
    simp_rw [choose_Kc]
    rw [E_sum]
    rw [Finset.sum_congr rfl (fun S hS => by
      rw [E_prod_subset, (Finset.mem_powersetCard.1 hS).2])]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have h3 : ((Nat.choose (NB m k) m : ℕ) : ℚ) ≤ ((NB m k : ℕ) : ℚ) ^ m / (m.factorial : ℚ) :=
    Nat.choose_le_pow_div (α := ℚ) m (NB m k)
  have hp := (pB_le_one m k hk).1
  have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hp m)
  rw [mul_pow]
  calc E m k (fun ω => ((Kc m k ω / m : ℕ) : ℚ)) ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h4
    _ = _ := by ring

/-- WSEPT really orders `A` first: ratio of `A` is `2/1`, ratio of `B` is `wB/meanB = 1`;
the `B` jobs have squared coefficient of variation exactly `k^(2m) - 1` (the `A` jobs have `0`). -/
theorem instance_facts (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    wB m k / meanB m k = 1 ∧ (2 : ℚ) / 1 > wB m k / meanB m k ∧
    (secondB m k - meanB m k ^ 2) / meanB m k ^ 2 = (k : ℚ) ^ (2 * m) - 1 ∧
    0 ≤ pB m k ∧ pB m k ≤ 1 ∧ ∑ ω, prob m k ω = 1 := by
  obtain ⟨hp0, hp1⟩ := pB_le_one m k hk
  have hk0 : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨-, h2, h3, h4⟩ := defs_eq n k
  have h1 : wB (n + 1) k / meanB (n + 1) k = 1 := by
    unfold meanB
    rw [h2, h3, h4]
    field_simp
  refine ⟨h1, ?_, ?_, hp0, hp1, sum_prob _ k⟩
  · rw [h1]; norm_num
  · unfold secondB meanB
    rw [h2, h3, show (k : ℚ) ^ (2 * (n + 1)) = ((k : ℚ) ^ n) ^ 2 * (k : ℚ) ^ 2 by ring]
    field_simp

theorem wsept_lower (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (k : ℚ) ^ (m - 1) + 2 * (m : ℚ) ≤
      E m k (fun ω => cost (by omega : 0 < m) (wseptJobs m k ω)) := by
  have h := E_mono m k hk (fun _ => (k : ℚ) ^ (m - 1) + 2 * (m : ℚ)) _ (wsept_path m k hm hk)
  rwa [E_const] at h

theorem alt_upper (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    E m k (fun ω => cost (by omega : 0 < m) (altJobs m k ω)) ≤
      (m : ℚ) * ((m : ℚ) + 1) + 3 := by
  obtain ⟨A, hA⟩ : ∃ A : ℚ, A = (((NB m k : ℕ) : ℚ) * wB m k + 2 * m) * LB m k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℚ, B = wB m k * LB m k := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℚ, C = (m : ℚ) * (m + 1) := ⟨_, rfl⟩
  have hpt : ∀ ω, cost (by omega : 0 < m) (altJobs m k ω) ≤
      A * ((Kc m k ω / m : ℕ) : ℚ) + B * ((Kc m k ω : ℕ) : ℚ) + C := by
    intro ω
    rw [hA, hB, hC]
    exact alt_path m k hm hk ω
  have h1 := E_mono m k hk _ _ hpt
  have e2 : E m k (fun ω => A * ((Kc m k ω / m : ℕ) : ℚ) + B * ((Kc m k ω : ℕ) : ℚ) + C) =
      A * E m k (fun ω => ((Kc m k ω / m : ℕ) : ℚ)) +
        B * E m k (fun ω => ((Kc m k ω : ℕ) : ℚ)) + C := by
    rw [E_add m k (fun ω => A * ((Kc m k ω / m : ℕ) : ℚ) + B * ((Kc m k ω : ℕ) : ℚ)) (fun _ => C),
      E_add, E_mul, E_mul, E_const]
  rw [e2, E_Kc] at h1
  have hdiv := E_div m k hm hk
  have hA0 : 0 ≤ A := by
    rw [hA]
    have := wB_nonneg m k
    have := (LB_pos m k hk).le
    positivity
  have h5 := mul_le_mul_of_nonneg_left hdiv hA0
  -- Algebra with `m = n + 1`, `x = k`, `y = k^n`.
  have hk0 : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℚ) ≤ k := by exact_mod_cast hk
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨d1, d2, d3, d4⟩ := defs_eq n k
  have hy : (2 : ℚ) ≤ (k : ℚ) ^ n := by
    calc (2 : ℚ) ≤ k := hk2
      _ = (k : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (k : ℚ) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
  have hy0 : (0 : ℚ) < (k : ℚ) ^ n := by linarith
  have hF : ((n + 1 : ℕ) : ℚ) ≤ ((n + 1).factorial : ℚ) := by
    exact_mod_cast Nat.self_le_factorial (n + 1)
  have hF1 : (1 : ℚ) ≤ ((n + 1).factorial : ℚ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hm1 : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hAval : A * ((((NB (n + 1) k : ℕ) : ℚ) * pB (n + 1) k) ^ (n + 1) /
      ((n + 1).factorial : ℚ)) = ((k : ℚ) ^ n + 2 * ((n + 1 : ℕ) : ℚ)) /
        ((k : ℚ) ^ n * ((n + 1).factorial : ℚ)) := by
    have hp : (((k : ℚ) ^ n) ^ 2 * (1 / (((k : ℚ) ^ n) ^ 2 * (k : ℚ) ^ 2))) ^ (n + 1) =
        1 / (((k : ℚ) ^ n) ^ 2 * (k : ℚ) ^ 2) := by
      rw [show ((k : ℚ) ^ n) ^ 2 * (1 / (((k : ℚ) ^ n) ^ 2 * (k : ℚ) ^ 2)) = 1 / (k : ℚ) ^ 2 by
        field_simp, div_pow, one_pow]
      congr 1
      ring
    rw [hA, d1, d2, d3, d4, hp]
    field_simp
  have hBval : B * (((NB (n + 1) k : ℕ) : ℚ) * pB (n + 1) k) = 1 := by
    rw [hB, d1, d2, d3, d4]
    field_simp
  have hfrac : ((k : ℚ) ^ n + 2 * ((n + 1 : ℕ) : ℚ)) /
      ((k : ℚ) ^ n * ((n + 1).factorial : ℚ)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Main theorem: for every fixed `m ≥ 2` and `k ≥ 2`, the expected WSEPT cost is at least
`(k^(m-1) + 2m) / (m(m+1) + 3)` times the expected cost of a non-anticipatory policy, while the
squared coefficient of variation is `Δ = k^(2m) - 1`; hence the WSEPT ratio on `m` machines is at
least `((Δ+1)^((m-1)/(2m)) + 2m) / (m(m+1) + 3) = Ω_m(Δ^((m-1)/(2m)))`. -/
theorem main (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    ((k : ℚ) ^ (m - 1) + 2 * (m : ℚ)) / ((m : ℚ) * ((m : ℚ) + 1) + 3) *
      E m k (fun ω => cost (by omega : 0 < m) (altJobs m k ω)) ≤
      E m k (fun ω => cost (by omega : 0 < m) (wseptJobs m k ω)) ∧
    (secondB m k - meanB m k ^ 2) / meanB m k ^ 2 = (k : ℚ) ^ (2 * m) - 1 := by
  refine ⟨?_, (instance_facts m k hm hk).2.2.1⟩
  have h1 := alt_upper m k hm hk
  have h2 := wsept_lower m k hm hk
  have hD : (0 : ℚ) < (m : ℚ) * ((m : ℚ) + 1) + 3 := by positivity
  have hN : (0 : ℚ) ≤ (k : ℚ) ^ (m - 1) + 2 * (m : ℚ) := by positivity
  have hc : 0 ≤ ((k : ℚ) ^ (m - 1) + 2 * (m : ℚ)) / ((m : ℚ) * ((m : ℚ) + 1) + 3) := by
    positivity
  have h3 := mul_le_mul_of_nonneg_left h1 hc
  rw [div_mul_cancel₀ _ hD.ne'] at h3
  linarith

end WseptGapGeneral
