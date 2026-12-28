import UnaryPinwheelScheduling.ShortClockRigidity
import UnaryPinwheelScheduling.PinwheelEncoding
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# End-to-end constructive Daily → explicit unary pinwheel word reduction

Integrates `ShortClockRigidity.lean` (Section 7) and `PinwheelEncoding.lean` (Section 8)
with a **fully computable** (no `Classical.choose` / `Nat.find`) stretching-parameter
selector and explicit agent enumeration:

* `log2Succ (bound : ℕ) : ℕ`: computable exponent satisfying `bound < 2 ^ log2Succ bound`
  and `2 ^ log2Succ bound ≤ 2 * max 1 bound`.
* `computableStretchParams (inst : OrdinaryDaily) : StretchParams inst`:
  computable parameters `(D, r, k)` with `H ≤ 2 * w * max 1 D` and
  `T ≤ 2 * H * (1 + B * w * D)`.
* `stretchedDeadlineList (w m : ℕ) (b d : Fin m → ℕ) (k : ℕ) : List ℕ`:
  explicit constructive list of deadlines (payloads followed by clocks of levels `1..k`).
  Takes only computational data `(w, m, b, d, k)` — no `Prop` fields and no `noncomputable`.
* `dailyToPinwheelWord (inst : OrdinaryDaily) : Word`:
  the actual binary unary word `encodeUnary (stretchedDeadlineList ...)`.
* `stretchedAgentListEquiv`: explicit bijection
  `Fin (stretchedDeadlineList inst.w inst.m inst.b inst.d k).length ≃ StretchedAgent inst.m inst.w k`
  preserving every deadline verbatim.
* `ordinaryDaily_iff_PW_dailyToPinwheelWord`:
  exact equivalence `Nonempty (OrdinaryDailySchedule inst) ↔ PW (dailyToPinwheelWord inst)`.
* `dailyToPinwheelWord_size_bounds`:
  explicit polynomial bounds on agent count, every deadline, and the binary word length
  (pure size bounds; machine running time is handled separately).
-/

namespace UnaryPinwheel

/-! ## Computable power-of-two exponent selector -/

/-- Computable smallest-ish exponent `e` with `bound < 2 ^ e`:
    `log2Succ 0 = 0`, `log2Succ (n + 1) = 1 + log2Succ ((n + 1) / 2)`. -/
def log2Succ (bound : ℕ) : ℕ :=
  if _h : bound = 0 then 0
  else 1 + log2Succ (bound / 2)
termination_by bound
decreasing_by omega

lemma lt_two_pow_log2Succ (bound : ℕ) : bound < 2 ^ log2Succ bound := by
  induction bound using Nat.strong_induction_on with
  | _ n ih =>
      unfold log2Succ
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceDIte]
        have hrec := ih (n / 2) (by omega)
        have hpow : 2 ^ (1 + log2Succ (n / 2)) = 2 * 2 ^ log2Succ (n / 2) := by
          rw [pow_add, pow_one]
        omega

lemma two_pow_log2Succ_le (bound : ℕ) : 2 ^ log2Succ bound ≤ 2 * max 1 bound := by
  induction bound using Nat.strong_induction_on with
  | _ n ih =>
      unfold log2Succ
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceDIte]
        have hpow : 2 ^ (1 + log2Succ (n / 2)) = 2 * 2 ^ log2Succ (n / 2) := by
          rw [pow_add, pow_one]
        rw [hpow]
        by_cases h1 : n = 1
        · subst h1
          have : log2Succ 0 = 0 := by unfold log2Succ; simp
          simp [this]
        · have hrec := ih (n / 2) (by omega)
          have hmax : max 1 (n / 2) = n / 2 := max_eq_right (by omega)
          rw [hmax] at hrec
          omega

/-- Computable maximum of `d : Fin m → ℕ` (returns `0` if `m = 0`). -/
def listMaxAux : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMaxAux xs)

lemma le_listMaxAux {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) : x ≤ listMaxAux xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_max_left _ _
      · exact (ih hmem).trans (le_max_right _ _)

lemma listMaxAux_lt {xs : List ℕ} {w : ℕ} (hw : 0 < w) (h : ∀ x ∈ xs, x < w) :
    listMaxAux xs < w := by
  induction xs with
  | nil => simpa [listMaxAux] using hw
  | cons y ys ih =>
      simp only [listMaxAux]
      exact max_lt (h y (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem y hx))

/-- Computable `D = max_i d_i` (`0` if `m = 0`). -/
def computableD {m : ℕ} (d : Fin m → ℕ) : ℕ :=
  listMaxAux ((List.finRange m).map d)

lemma le_computableD {m : ℕ} (d : Fin m → ℕ) (i : Fin m) : d i ≤ computableD d :=
  le_listMaxAux (List.mem_map_of_mem (List.mem_finRange i))

lemma computableD_lt_w (inst : OrdinaryDaily) : computableD inst.d < inst.w :=
  listMaxAux_lt inst.hw fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact inst.hd i

/-- Computable `B = 1 + ∑ i, (b i - 1)`. -/
def computableB {m : ℕ} (b : Fin m → ℕ) : ℕ :=
  1 + ((List.finRange m).map (fun i => b i - 1)).sum

lemma computableB_eq_dailyB (inst : OrdinaryDaily) : computableB inst.b = dailyB inst := by
  unfold computableB dailyB
  have hsum : ∀ (n : ℕ) (f : Fin n → ℕ), ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
        intro f
        rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
        exact congrArg (f 0 + ·) (ih (fun i => f i.succ))
  exact congrArg (1 + ·) (hsum inst.m (fun i => inst.b i - 1))

/-- Computable stretching parameters `(D, r, k)` using `log2Succ` (no `Classical` / `Nat.find`). -/
def computableStretchParams (inst : OrdinaryDaily) : StretchParams inst :=
  let D := computableD inst.d
  let r := max 1 (log2Succ D)
  let B := computableB inst.b
  let dr := log2Succ (1 + B * inst.w * D)
  { D := D
    r := r
    k := r + dr
    hd_le := le_computableD inst.d
    hD_lt_w := computableD_lt_w inst
    hr_pos := le_max_left _ _
    hr_le_k := Nat.le_add_right r dr
    hH_gt := by
      have h1 : D < 2 ^ log2Succ D := lt_two_pow_log2Succ D
      have h2 : 2 ^ log2Succ D ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 h2) inst.hw
    hTH_gt := by
      rw [Nat.add_sub_cancel_left, ← computableB_eq_dailyB inst]
      exact lt_two_pow_log2Succ _ }

theorem computableStretchParams_bounds (inst : OrdinaryDaily) :
    let p := computableStretchParams inst
    p.H ≤ 2 * inst.w * max 1 p.D ∧ p.T ≤ 2 * p.H * (1 + p.B * inst.w * p.D) := by
  dsimp only [computableStretchParams, StretchParams.H, StretchParams.T, StretchParams.B]
  constructor
  · by_cases hD0 : computableD inst.d = 0
    · have h0 : log2Succ 0 = 0 := by unfold log2Succ; simp
      rw [hD0, h0]; simp; omega
    · have hr_pos' : 1 ≤ log2Succ (computableD inst.d) := by
        by_contra h0
        have heq : log2Succ (computableD inst.d) = 0 := by omega
        have hlt := lt_two_pow_log2Succ (computableD inst.d)
        rw [heq] at hlt; omega
      rw [max_eq_right hr_pos']
      have hle := two_pow_log2Succ_le (computableD inst.d)
      calc inst.w * 2 ^ log2Succ (computableD inst.d)
          ≤ inst.w * (2 * max 1 (computableD inst.d)) := Nat.mul_le_mul_left _ hle
        _ = 2 * inst.w * max 1 (computableD inst.d) := by ring
  · rw [← computableB_eq_dailyB inst]
    have hle := two_pow_log2Succ_le (1 + computableB inst.b * inst.w * computableD inst.d)
    rw [max_eq_right (by omega)] at hle
    rw [pow_add]
    calc inst.w * (2 ^ max 1 (log2Succ (computableD inst.d)) *
            2 ^ log2Succ (1 + computableB inst.b * inst.w * computableD inst.d))
        = (inst.w * 2 ^ max 1 (log2Succ (computableD inst.d))) *
            2 ^ log2Succ (1 + computableB inst.b * inst.w * computableD inst.d) := by ring
      _ ≤ (inst.w * 2 ^ max 1 (log2Succ (computableD inst.d))) *
            (2 * (1 + computableB inst.b * inst.w * computableD inst.d)) := Nat.mul_le_mul_left _ hle
      _ = 2 * (inst.w * 2 ^ max 1 (log2Succ (computableD inst.d))) *
            (1 + computableB inst.b * inst.w * computableD inst.d) := by ring

/-! ## Constructive agent enumeration and unary word generation -/

/-- Explicit list of stretched payload deadlines. -/
def payloadDeadlineList (w m : ℕ) (b d : Fin m → ℕ) (k : ℕ) : List ℕ :=
  (List.finRange m).map (fun i => (w * 2 ^ k) * b i + d i)

/-- Explicit list of stretched clock deadlines (`w` copies of `w * 2^(h+1)` for `h = 0..k-1`). -/
def clockDeadlineList (w k : ℕ) : List ℕ :=
  (List.finRange k).flatMap (fun h => List.replicate w (w * 2 ^ (h.val + 1)))

/-- Complete explicit list of deadlines for the stretched pinwheel instance. -/
def stretchedDeadlineList (w m : ℕ) (b d : Fin m → ℕ) (k : ℕ) : List ℕ :=
  payloadDeadlineList w m b d k ++ clockDeadlineList w k

/-- Explicit list of `StretchedAgent`s in the exact same order as `stretchedDeadlineList`. -/
def stretchedAgentList (w m k : ℕ) : List (StretchedAgent m w k) :=
  (List.finRange m).map StretchedAgent.payload ++
  (List.finRange k).flatMap (fun h => (List.finRange w).map (StretchedAgent.clock h))

lemma length_payloadDeadlineList (w m : ℕ) (b d : Fin m → ℕ) (k : ℕ) :
    (payloadDeadlineList w m b d k).length = m := by
  simp [payloadDeadlineList]

lemma length_clockDeadlineList (w k : ℕ) :
    (clockDeadlineList w k).length = k * w := by
  unfold clockDeadlineList
  have haux : ∀ (l : List (Fin k)),
      (l.flatMap (fun h => List.replicate w (w * 2 ^ (h.val + 1)))).length = l.length * w := by
    intro l
    induction l with
    | nil => simp
    | cons h hs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_replicate, ih, List.length_cons]
        ring
  rw [haux, List.length_finRange]

lemma length_stretchedDeadlineList (w m : ℕ) (b d : Fin m → ℕ) (k : ℕ) :
    (stretchedDeadlineList w m b d k).length = m + k * w := by
  rw [stretchedDeadlineList, List.length_append, length_payloadDeadlineList, length_clockDeadlineList]

lemma length_stretchedAgentList (w m k : ℕ) :
    (stretchedAgentList w m k).length = m + k * w := by
  unfold stretchedAgentList
  rw [List.length_append, List.length_map, List.length_finRange]
  congr 1
  have haux : ∀ (l : List (Fin k)),
      (l.flatMap (fun h => (List.finRange w).map (StretchedAgent.clock (m := m) h))).length = l.length * w := by
    intro l
    induction l with
    | nil => simp
    | cons h hs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih,
          List.length_cons]
        ring
  rw [haux, List.length_finRange]

/-- Mapping `stretchedDeadline inst k` over `stretchedAgentList` yields
    `stretchedDeadlineList` verbatim! -/
lemma map_stretchedDeadline_agentList (inst : OrdinaryDaily) (k : ℕ) :
    (stretchedAgentList inst.w inst.m k).map (stretchedDeadline inst k) =
      stretchedDeadlineList inst.w inst.m inst.b inst.d k := by
  unfold stretchedAgentList stretchedDeadlineList payloadDeadlineList clockDeadlineList
  rw [List.map_append, List.map_map, List.map_flatMap]
  congr 1
  congr 1; funext h
  rw [List.map_map]
  change (List.finRange inst.w).map (fun _ => inst.w * 2 ^ (h.val + 1)) =
    List.replicate inst.w (inst.w * 2 ^ (h.val + 1))
  rw [List.map_const', List.length_finRange]

lemma stretchedAgentList_nodup (w m k : ℕ) : (stretchedAgentList w m k).Nodup := by
  unfold stretchedAgentList
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact (List.nodup_finRange m).map (fun i j hij => by cases hij; rfl)
  · rw [List.nodup_flatMap]
    refine ⟨fun h _ => (List.nodup_finRange w).map (fun s₁ s₂ hs => by cases hs; rfl), ?_⟩
    exact (List.nodup_finRange k).pairwise_of_forall_ne fun h₁ _ h₂ _ hne a ha₁ ha₂ => by
      obtain ⟨s₁, _, rfl⟩ := List.mem_map.mp ha₁
      obtain ⟨s₂, _, hs⟩ := List.mem_map.mp ha₂
      cases hs
      exact hne rfl
  · intro a ha₁ b hb heq
    subst heq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha₁
    obtain ⟨h, _, hh⟩ := List.mem_flatMap.mp hb
    obtain ⟨s, _, hs⟩ := List.mem_map.mp hh
    cases hs

lemma mem_stretchedAgentList (w m k : ℕ) (a : StretchedAgent m w k) :
    a ∈ stretchedAgentList w m k := by
  unfold stretchedAgentList
  cases a with
  | payload i =>
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
  | clock h s =>
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨h, List.mem_finRange h, ?_⟩)
      exact List.mem_map_of_mem (List.mem_finRange s)

/-- Explicit **computable** bijection between list positions `Fin L.length` and
    `StretchedAgent` (payloads first, then clocks level-by-level in slot order). -/
def stretchedAgentEquivList (inst : OrdinaryDaily) (k : ℕ) :
    Fin (stretchedDeadlineList inst.w inst.m inst.b inst.d k).length ≃
      StretchedAgent inst.m inst.w k where
  toFun idx :=
    if hm : idx.val < inst.m then .payload ⟨idx.val, hm⟩
    else
      have hlen := length_stretchedDeadlineList inst.w inst.m inst.b inst.d k
      have hlt : idx.val - inst.m < k * inst.w := by have := idx.isLt; omega
      .clock
        ⟨(idx.val - inst.m) / inst.w, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        ⟨(idx.val - inst.m) % inst.w, Nat.mod_lt _ inst.hw⟩
  invFun
    | .payload i =>
        ⟨i.val, by rw [length_stretchedDeadlineList]; omega⟩
    | .clock h s =>
        ⟨inst.m + h.val * inst.w + s.val, by
          rw [length_stretchedDeadlineList]
          have h1 : (h.val + 1) * inst.w ≤ k * inst.w := Nat.mul_le_mul_right _ h.isLt
          have := s.isLt
          have : h.val * inst.w + inst.w = (h.val + 1) * inst.w := by ring
          omega⟩
  left_inv idx := by
    by_cases hm : idx.val < inst.m
    · simp [hm]
    · simp only [hm, ↓reduceDIte]
      refine Fin.ext ?_
      dsimp only
      have hdiv := Nat.div_add_mod (idx.val - inst.m) inst.w
      have : ((idx.val - inst.m) / inst.w) * inst.w = inst.w * ((idx.val - inst.m) / inst.w) :=
        mul_comm _ _
      omega
  right_inv a := by
    cases a with
    | payload i => simp [i.isLt]
    | clock h s =>
        have hnot : ¬(inst.m + h.val * inst.w + s.val < inst.m) := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : inst.m + h.val * inst.w + s.val - inst.m = s.val + inst.w * h.val := by
          have : h.val * inst.w = inst.w * h.val := mul_comm _ _; omega
        congr 1
        · exact Fin.ext (by
            dsimp only; rw [hsub, Nat.add_mul_div_left _ _ inst.hw,
              Nat.div_eq_of_lt s.isLt, zero_add])
        · exact Fin.ext (by
            dsimp only; rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt])

/-- Helper: indexing `clockDeadlineList` at `h * w + s` yields `w * 2^(h+1)`. -/
lemma getElem_clockDeadlineList (w k : ℕ) (h : Fin k) (s : Fin w) :
    (clockDeadlineList w k)[h.val * w + s.val]'(by
      rw [length_clockDeadlineList]
      have h1 : (h.val + 1) * w ≤ k * w := Nat.mul_le_mul_right _ h.isLt
      have := s.isLt
      have : h.val * w + w = (h.val + 1) * w := by ring
      omega) = w * 2 ^ (h.val + 1) := by
  have hrange : clockDeadlineList w k =
      (List.range k).flatMap (fun j => List.replicate w (w * 2 ^ (j + 1))) := by
    unfold clockDeadlineList
    have hmap : List.map Fin.val (List.finRange k) = List.range k := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp
    rw [← hmap, List.flatMap_map]
  have haux : ∀ (l : List ℕ) (idx : ℕ) (s' : Fin w) (hidx : idx < l.length),
      (l.flatMap (fun j => List.replicate w (w * 2 ^ (j + 1))))[idx * w + s'.val]'(by
        have hl : ∀ (xs : List ℕ),
            (xs.flatMap (fun j => List.replicate w (w * 2 ^ (j + 1)))).length = xs.length * w := by
          intro xs; induction xs with
          | nil => simp
          | cons x xs ih =>
              rw [List.flatMap_cons, List.length_append, List.length_replicate, ih, List.length_cons]
              ring
        rw [hl]
        have h1 : (idx + 1) * w ≤ l.length * w := Nat.mul_le_mul_right _ hidx
        have := s'.isLt
        have : idx * w + w = (idx + 1) * w := by ring
        omega) = w * 2 ^ (l[idx]'hidx + 1) := by
    intro l
    induction l with
    | nil => intro idx _ hidx; exact (Nat.not_lt_zero _ hidx).elim
    | cons x xs ih =>
        intro idx s' hidx
        simp only [List.flatMap_cons]
        cases idx with
        | zero =>
            simp only [zero_mul, zero_add]
            rw [List.getElem_append_left (by simp [s'.isLt])]
            simp
        | succ d =>
            rw [List.getElem_append_right (by
              simp only [List.length_replicate]
              have : (d + 1) * w = d * w + w := by ring
              omega)]
            have hsub : (d + 1) * w + s'.val - (List.replicate w (w * 2 ^ (x + 1))).length =
                d * w + s'.val := by
              rw [List.length_replicate]
              have : (d + 1) * w = d * w + w := by ring
              omega
            have hrec := ih d s' (by simp at hidx; omega)
            simpa only [hsub, List.getElem_cons_succ] using hrec
  have h1 := haux (List.range k) h.val s (by simp [h.isLt])
  have hget : (List.range k)[h.val]'(by simp [h.isLt]) = h.val := List.getElem_range _
  simp only [hrange]
  simpa [hget] using h1

/-- The explicit list bijection preserves every deadline verbatim. -/
lemma stretchedDeadlineList_get_eq (inst : OrdinaryDaily) (k : ℕ)
    (idx : Fin (stretchedDeadlineList inst.w inst.m inst.b inst.d k).length) :
    (stretchedDeadlineList inst.w inst.m inst.b inst.d k).get idx =
      stretchedDeadline inst k (stretchedAgentEquivList inst k idx) := by
  have hlen := length_stretchedDeadlineList inst.w inst.m inst.b inst.d k
  rw [List.get_eq_getElem]
  unfold stretchedAgentEquivList
  change (stretchedDeadlineList inst.w inst.m inst.b inst.d k)[idx.val]'idx.isLt =
    stretchedDeadline inst k
      (if hm : idx.val < inst.m then StretchedAgent.payload ⟨idx.val, hm⟩
       else StretchedAgent.clock
         ⟨(idx.val - inst.m) / inst.w, Nat.div_lt_of_lt_mul (by
           have := idx.isLt; rw [mul_comm]; omega)⟩
         ⟨(idx.val - inst.m) % inst.w, Nat.mod_lt _ inst.hw⟩)
  by_cases hm : idx.val < inst.m
  · simp only [hm, ↓reduceDIte]
    simp only [stretchedDeadlineList]
    rw [List.getElem_append_left (by rw [length_payloadDeadlineList]; exact hm)]
    simp [payloadDeadlineList, stretchedDeadline]
  · simp only [hm, ↓reduceDIte]
    simp only [stretchedDeadlineList]
    rw [List.getElem_append_right (by rw [length_payloadDeadlineList]; omega)]
    have hidx : idx.val - (payloadDeadlineList inst.w inst.m inst.b inst.d k).length =
        ((idx.val - inst.m) / inst.w) * inst.w + ((idx.val - inst.m) % inst.w) := by
      rw [length_payloadDeadlineList]
      have := Nat.div_add_mod (idx.val - inst.m) inst.w
      linarith
    simp only [stretchedDeadline]
    have hlt : idx.val - inst.m < k * inst.w := by have := idx.isLt; omega
    have hg := getElem_clockDeadlineList inst.w k
      ⟨(idx.val - inst.m) / inst.w, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      ⟨(idx.val - inst.m) % inst.w, Nat.mod_lt _ inst.hw⟩
    simpa only [hidx] using hg

/-- Every entry of `stretchedDeadlineList` is strictly positive when `w ≥ 1`, `b i ≥ 1`. -/
lemma stretchedDeadlineList_pos (inst : OrdinaryDaily) (k : ℕ)
    (x : ℕ) (hx : x ∈ stretchedDeadlineList inst.w inst.m inst.b inst.d k) : 0 < x := by
  rw [← map_stretchedDeadline_agentList inst k] at hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  cases a with
  | payload i =>
      unfold stretchedDeadline
      have hpos : 0 < (inst.w * 2 ^ k) * inst.b i :=
        Nat.mul_pos (Nat.mul_pos inst.hw (Nat.two_pow_pos k)) (inst.hb i)
      exact Nat.add_pos_left hpos (inst.d i)
  | clock h _ =>
      unfold stretchedDeadline
      exact Nat.mul_pos inst.hw (Nat.two_pow_pos (h.val + 1))

/-- The stretched deadline list is nonempty whenever `w ≥ 1` and `k ≥ 1`. -/
lemma stretchedDeadlineList_ne_nil (inst : OrdinaryDaily) (k : ℕ) (hk : 1 ≤ k) :
    stretchedDeadlineList inst.w inst.m inst.b inst.d k ≠ [] := by
  intro hemp
  have hlen := length_stretchedDeadlineList inst.w inst.m inst.b inst.d k
  rw [hemp, List.length_nil] at hlen
  have := Nat.mul_pos hk inst.hw
  omega

/-- Purely computational encoder from Daily data `(w, m, b, d)` and parameter `k` to
    the explicit binary unary pinwheel word. -/
def encodeDailyToPinwheelWord (w m : ℕ) (b d : Fin m → ℕ) (k : ℕ) : Word :=
  encodeUnary (stretchedDeadlineList w m b d k)

/-- The actual explicit unary pinwheel word produced from an `OrdinaryDaily` instance
    using the computable stretching parameters `computableStretchParams`. -/
def dailyToPinwheelWord (inst : OrdinaryDaily) : Word :=
  encodeDailyToPinwheelWord inst.w inst.m inst.b inst.d (computableStretchParams inst).k

/-- `decodeUnary` recovers the exact explicit stretched deadline list from `dailyToPinwheelWord`. -/
theorem decodeUnary_dailyToPinwheelWord (inst : OrdinaryDaily) :
    decodeUnary (dailyToPinwheelWord inst) =
      some (stretchedDeadlineList inst.w inst.m inst.b inst.d (computableStretchParams inst).k) := by
  let p := computableStretchParams inst
  have hk : 1 ≤ p.k := le_trans p.hr_pos p.hr_le_k
  exact decodeUnary_encodeUnary _ (stretchedDeadlineList_ne_nil inst p.k hk)
    (stretchedDeadlineList_pos inst p.k)

/-! ## End-to-end equivalence: Ordinary Daily ↔ PW(actual unary word) -/

/-- **Main end-to-end equivalence for Sections 7 & 8**:
    an ordinary saturated Daily instance is feasible if and only if the **actual**
    explicit unary word `dailyToPinwheelWord inst` belongs to `PW`. -/
theorem ordinaryDaily_iff_PW_dailyToPinwheelWord (inst : OrdinaryDaily) :
    Nonempty (OrdinaryDailySchedule inst) ↔ PW (dailyToPinwheelWord inst) := by
  let p := computableStretchParams inst
  let L := stretchedDeadlineList inst.w inst.m inst.b inst.d p.k
  let e := stretchedAgentEquivList inst p.k
  rw [daily_iff_stretched_pinwheel inst p]
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨L, decodeUnary_dailyToPinwheelWord inst, fun t => e.symm (S t), fun idx t => ?_⟩
    obtain ⟨t', hlo, hhi, hhit⟩ := hS (e idx) t
    refine ⟨t', hlo, ?_, by simp [hhit]⟩
    have hdl : L.get idx = stretchedDeadline inst p.k (e idx) :=
      stretchedDeadlineList_get_eq inst p.k idx
    change t' < t + (L.get idx : ℤ)
    rwa [hdl]
  · rintro ⟨a, hdec, S, hS⟩
    have hdec' : decodeUnary (dailyToPinwheelWord inst) = some L :=
      decodeUnary_dailyToPinwheelWord inst
    have ha_eq : a = L := Option.some.inj (hdec.symm.trans hdec')
    subst ha_eq
    refine ⟨fun t => e (S t), fun ag t => ?_⟩
    obtain ⟨t', hlo, hhi, hhit⟩ := hS (e.symm ag) t
    refine ⟨t', hlo, ?_, by simp [hhit]⟩
    have hdl : L.get (e.symm ag) = stretchedDeadline inst p.k ag := by
      have h1 := stretchedDeadlineList_get_eq inst p.k (e.symm ag)
      have h2 : e (e.symm ag) = ag := e.apply_symm_apply ag
      exact h1.trans (congrArg (stretchedDeadline inst p.k) h2)
    change t' < t + (L.get (e.symm ag) : ℤ) at hhi
    rwa [hdl] at hhi

/-! ## Explicit polynomial size bounds (separate from machine running time) -/

/-- Every deadline in `stretchedDeadlineList inst p.k` is bounded by `T * maxB + D`. -/
lemma stretchedDeadlineList_entry_le (inst : OrdinaryDaily) (p : StretchParams inst)
    (x : ℕ) (hx : x ∈ stretchedDeadlineList inst.w inst.m inst.b inst.d p.k) :
    x ≤ p.T * max 1 (computableD inst.b) + p.D := by
  rw [← map_stretchedDeadline_agentList inst p.k] at hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  cases a with
  | payload i =>
      unfold stretchedDeadline StretchParams.T
      have hb_le : inst.b i ≤ max 1 (computableD inst.b) :=
        (le_computableD inst.b i).trans (le_max_right _ _)
      have hd_le : inst.d i ≤ p.D := p.hd_le i
      exact add_le_add (Nat.mul_le_mul_left _ hb_le) hd_le
  | clock h _ =>
      change inst.w * 2 ^ (h.val + 1) ≤ (inst.w * 2 ^ p.k) * max 1 (computableD inst.b) + p.D
      have hpow : 2 ^ (h.val + 1) ≤ 2 ^ p.k := Nat.pow_le_pow_right (by omega) h.isLt
      have h1 : inst.w * 2 ^ (h.val + 1) ≤ inst.w * 2 ^ p.k := Nat.mul_le_mul_left _ hpow
      have h2 : inst.w * 2 ^ p.k ≤ (inst.w * 2 ^ p.k) * max 1 (computableD inst.b) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega

/-- Sum bound: if every element of `l` is `≤ M`, then `(l.map (· + 1)).sum ≤ l.length * (M + 1)`. -/
lemma sum_succ_le_length_mul {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x ≤ M) :
    (l.map (· + 1)).sum ≤ l.length * (M + 1) := by
  induction l with
  | nil => simp
  | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hy := h y (List.mem_cons_self ..)
      have hys := ih fun x hx => h x (List.mem_cons_of_mem y hx)
      calc y + 1 + (ys.map (· + 1)).sum
          ≤ (M + 1) + ys.length * (M + 1) := by omega
        _ = (ys.length + 1) * (M + 1) := by ring

/-- **Explicit polynomial size bounds** on the generated explicit unary pinwheel word:
    agent count, every individual deadline, `H`, `T`, and total bit length of
    `dailyToPinwheelWord inst`.
    (Machine running time is kept separate and handled by the machine-interface layer.) -/
theorem dailyToPinwheelWord_size_bounds (inst : OrdinaryDaily) :
    let p := computableStretchParams inst
    let L := stretchedDeadlineList inst.w inst.m inst.b inst.d p.k
    let maxB := max 1 (computableD inst.b)
    let M := p.T * maxB + p.D
    p.H ≤ 2 * inst.w * max 1 p.D ∧
    p.T ≤ 2 * p.H * (1 + p.B * inst.w * p.D) ∧
    L.length = inst.m + p.k * inst.w ∧
    (∀ x ∈ L, 0 < x ∧ x ≤ M) ∧
    (dailyToPinwheelWord inst).length ≤ (inst.m + p.k * inst.w) * (M + 1) := by
  let p := computableStretchParams inst
  have hHT := computableStretchParams_bounds inst
  refine ⟨hHT.1, hHT.2, length_stretchedDeadlineList inst.w inst.m inst.b inst.d p.k,
    fun x hx => ⟨stretchedDeadlineList_pos inst p.k x hx,
      stretchedDeadlineList_entry_le inst p x hx⟩, ?_⟩
  change (encodeUnary (stretchedDeadlineList inst.w inst.m inst.b inst.d p.k)).length ≤ _
  rw [length_encodeUnary]
  calc ((stretchedDeadlineList inst.w inst.m inst.b inst.d p.k).map (· + 1)).sum
      ≤ (stretchedDeadlineList inst.w inst.m inst.b inst.d p.k).length *
          (p.T * max 1 (computableD inst.b) + p.D + 1) :=
          sum_succ_le_length_mul (stretchedDeadlineList_entry_le inst p)
    _ = (inst.m + p.k * inst.w) * (p.T * max 1 (computableD inst.b) + p.D + 1) := by
          rw [length_stretchedDeadlineList]

end UnaryPinwheel

#print axioms UnaryPinwheel.lt_two_pow_log2Succ
#print axioms UnaryPinwheel.two_pow_log2Succ_le
#print axioms UnaryPinwheel.computableStretchParams_bounds
#print axioms UnaryPinwheel.decodeUnary_dailyToPinwheelWord
#print axioms UnaryPinwheel.ordinaryDaily_iff_PW_dailyToPinwheelWord
#print axioms UnaryPinwheel.dailyToPinwheelWord_size_bounds
