import DLDefs
import DLRat
import DLList
import DLPool

/-! # The Online Algorithm `blockPool` and Its Causality

Every job is either *heavy* (`‖x‖₁ > 1/64`, private bin `2k+1`) or *light* (`‖x‖₁ ≤ 1/64`; zero
vectors included). Light jobs are grouped into *blocks*. A block opens a base pool with budget
`K = d` and `16 K` slots (bins `2 (off + s)`). When a light vector would push some cumulative pool
coordinate above `K`, a fresh pool with budget `2K` is opened and the first such job `f` of the
block is recorded. The block is closed at the first light arrival `now` with `dep_f ≤ now`, i.e. as
soon as the history reveals that `f` has departed. Inside a pool the slot is `choosePool`
(the soft-count potential rule of `DLPool`).

The fields `cur.s`, `cur.boff`, `done` are ghost bookkeeping: they never influence a label.
-/

namespace DVBP

/-- Light test: `‖x‖₁ ≤ 1/64`. -/
def isLight (d : Nat) (x : Fin d → Rat) : Bool := decide (finSum d x ≤ 1 / 64)

/-- Block record: start arrival `s`, base label offset `boff`, current budget `K`, first overflow job `f`. -/
structure BRec where
  s : Rat
  boff : Nat
  K : Nat
  f : Option Nat

/-- Algorithm state. -/
structure St (d : Nat) where
  next : Nat
  opn : Bool
  off : Nat
  hs : List ((Fin d → Rat) × Nat)
  cur : BRec
  done : List BRec

/-- Initial state. -/
def St.init (d : Nat) : St d :=
  { next := 0, opn := false, off := 0, hs := [], cur := { s := 0, boff := 0, K := d, f := none }, done := [] }

/-- Place light vector `x` (job index `i`) into the open block. Returns the new state and the label. -/
def place (d : Nat) (i : Nat) (x : Fin d → Rat) (st : St d) : St d × Nat :=
  if (List.finRange d).all (fun j => decide (cumLoad st.hs j + x j ≤ (st.cur.K : Rat))) then
    ({ st with hs := st.hs ++ [(x, choosePool d st.cur.K st.hs x)] }, 2 * (st.off + choosePool d st.cur.K st.hs x))
  else
    ({ next := st.next + 16 * (2 * st.cur.K), opn := st.opn, off := st.next,
        hs := [(x, choosePool d (2 * st.cur.K) [] x)],
        cur := { s := st.cur.s, boff := st.cur.boff, K := 2 * st.cur.K, f := st.cur.f.or (some i) },
        done := st.done },
      2 * (st.next + choosePool d (2 * st.cur.K) [] x))

/-- Whether the arrival of a light job at time `a` must open a new block. -/
def needNew {d : Nat} (gone : Nat → Rat → Bool) (a : Rat) (st : St d) : Bool :=
  !st.opn || (match st.cur.f with | some f => gone f a | none => false)

/-- Open a new block at time `a`. -/
def openBlock (d : Nat) (a : Rat) (st : St d) : St d :=
  { next := st.next + 16 * d, opn := true, off := st.next, hs := [],
    cur := { s := a, boff := st.next, K := d, f := none },
    done := if st.opn then st.done ++ [st.cur] else st.done }

/-- One step of the algorithm on job `i` with arrival `a` and size `x`;
`gone f a` reports whether job `f` has departed by time `a`. -/
def stepSt (d : Nat) (gone : Nat → Rat → Bool) (i : Nat) (a : Rat) (x : Fin d → Rat) (st : St d) : St d × Nat :=
  if isLight d x then
    place d i x (if needNew gone a st then openBlock d a st else st)
  else (st, 2 * i + 1)

/-- State after the first `n` jobs. -/
def stN (d : Nat) (gone : Nat → Rat → Bool) (obs : Nat → Rat × (Fin d → Rat)) : Nat → St d
  | 0 => St.init d
  | n + 1 => (stepSt d gone n (obs n).1 (obs n).2 (stN d gone obs n)).1

/-- Departure oracle reconstructed from a causal view: only already-revealed departures are used. -/
def viewGone {d : Nat} (v : CausalView d) (f : Nat) (t : Rat) : Bool :=
  if h : f < v.history.length then
    (match (v.history[f]).departureIfGone with | some δ => decide (δ ≤ t) | none => false)
  else false

/-- Observed (arrival, size) of job `i` in a causal view (`i = history.length` is the current job). -/
def viewObs {d : Nat} (v : CausalView d) (i : Nat) : Rat × (Fin d → Rat) :=
  if h : i < v.history.length then ((v.history[i]).arrival, (v.history[i]).size) else (v.now, v.currentSize)

/-- **The deterministic, non-clairvoyant, scale-free policy.** -/
def blockPolicy (d : Nat) : CausalDetPolicy d := fun v =>
  (stepSt d (viewGone v) v.history.length (viewObs v v.history.length).1 (viewObs v v.history.length).2
    (stN d (viewGone v) (viewObs v) v.history.length)).2

/-! ## The true run -/

/-- True observations of stream `R`. -/
def obsR {d : Nat} (R : List (Job d)) (i : Nat) : Rat × (Fin d → Rat) :=
  if h : i < R.length then ((R[i]).arrival, (R[i]).size) else (0, fun _ => 0)

/-- True departure oracle of stream `R`. -/
def goneR {d : Nat} (R : List (Job d)) (f : Nat) (t : Rat) : Bool :=
  if h : f < R.length then decide ((R[f]).departure ≤ t) else false

/-- State of the true run after `n` jobs. -/
def stR {d : Nat} (R : List (Job d)) (n : Nat) : St d := stN d (goneR R) (obsR R) n

/-- Label of job `k` in the true run. -/
def labR {d : Nat} (R : List (Job d)) (k : Nat) : Nat :=
  (stepSt d (goneR R) k (obsR R k).1 (obsR R k).2 (stR R k)).2

/-! ## Causality -/

theorem place_f {d : Nat} (i : Nat) (x : Fin d → Rat) (st : St d) (f : Nat)
    (h : (place d i x st).1.cur.f = some f) : st.cur.f = some f ∨ f = i := by
  unfold place at h
  split at h
  · exact Or.inl h
  · simp only at h
    rcases hcf : st.cur.f with _ | g
    · rw [hcf] at h; simp at h; exact Or.inr h.symm
    · rw [hcf] at h; simp at h; exact Or.inl (by rw [h])

theorem stN_f_lt (d : Nat) (gone : Nat → Rat → Bool) (obs : Nat → Rat × (Fin d → Rat)) :
    ∀ n f, (stN d gone obs n).cur.f = some f → f < n := by
  intro n
  induction n with
  | zero => intro f h; simp [stN, St.init] at h
  | succ k ih =>
    intro f h
    simp only [stN, stepSt] at h
    split at h
    · rcases place_f _ _ _ f h with h1 | h1
      · split at h1
        · simp [openBlock] at h1
        · have := ih f h1; omega
      · omega
    · have := ih f h; omega

theorem stepSt_congr {d : Nat} (gone1 gone2 : Nat → Rat → Bool) (i : Nat) (a : Rat) (x : Fin d → Rat) (st : St d)
    (h : ∀ f, st.cur.f = some f → gone1 f a = gone2 f a) :
    stepSt d gone1 i a x st = stepSt d gone2 i a x st := by
  have hn : needNew gone1 a st = needNew gone2 a st := by
    unfold needNew
    rcases hcf : st.cur.f with _ | f
    · rfl
    · simp only [h f hcf]
  simp only [stepSt, hn]

theorem stN_congr {d : Nat} (gone1 gone2 : Nat → Rat → Bool) (obs1 obs2 : Nat → Rat × (Fin d → Rat)) :
    ∀ n, (∀ i < n, obs1 i = obs2 i) → (∀ i < n, ∀ f < i, gone1 f (obs1 i).1 = gone2 f (obs1 i).1) →
      stN d gone1 obs1 n = stN d gone2 obs2 n := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hobs hgone
    have hk := ih (fun i hi => hobs i (by omega)) (fun i hi f hf => hgone i (by omega) f hf)
    simp only [stN]
    rw [← hk, ← hobs k (by omega)]
    rw [stepSt_congr gone1 gone2 k _ _ _ (fun f hf => hgone k (by omega) f (stN_f_lt d gone1 obs1 k f hf))]

theorem arrivalOrdered_le {d : Nat} : ∀ (R : List (Job d)), ArrivalOrdered R →
    ∀ i j (hi : i < R.length) (hj : j < R.length), i ≤ j → (R[i]).arrival ≤ (R[j]).arrival := by
  intro R
  induction R with
  | nil => intro _ i _ hi; simp at hi
  | cons r rest ih =>
    intro hR i j hi hj hij
    have hrest : ArrivalOrdered rest := by
      rcases rest with _ | ⟨r2, rest2⟩
      · trivial
      · exact hR.2
    have hhead : ∀ j (hj : j < rest.length), r.arrival ≤ (rest[j]).arrival := by
      intro j hj
      rcases rest with _ | ⟨r2, rest2⟩
      · simp at hj
      · have h0 := ih hrest 0 j (by simp) hj (Nat.zero_le _)
        simp only [List.getElem_cons_zero] at h0
        exact Rat.le_trans hR.1 h0
    rcases i with _ | i
    · rcases j with _ | j
      · exact Rat.le_refl
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ]; exact hhead j (by simp at hj; omega)
    · rcases j with _ | j
      · omega
      · simp only [List.getElem_cons_succ]
        exact ih hrest i j (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-- The causal policy reproduces the true run exactly. -/
theorem runDetPolicy_blockPolicy {d : Nat} (R : List (Job d)) (hord : ArrivalOrdered R) (k : Fin R.length) :
    runDetPolicy (blockPolicy d) R k = labR R k.val := by
  simp only [runDetPolicy, blockPolicy, labR, stR]
  have hlen : (observeStep R k).history.length = k.val := by
    simp [observeStep]
  rw [hlen]
  have hobs : ∀ i, i ≤ k.val → viewObs (observeStep R k) i = obsR R i := by
    intro i hi
    unfold viewObs obsR
    rcases Nat.lt_or_ge i k.val with hlt | hge
    · have h1 : i < (observeStep R k).history.length := by rw [hlen]; exact hlt
      have h2 : i < R.length := by omega
      rw [dif_pos h1, dif_pos h2]
      simp [observeStep, observePastJob]
      split <;> simp [List.getElem_take]
    · have hik : i = k.val := by omega
      subst hik
      have h1 : ¬ k.val < (observeStep R k).history.length := by rw [hlen]; omega
      rw [dif_neg h1, dif_pos k.isLt]
      simp [observeStep]
  have hgone : ∀ i, i ≤ k.val → ∀ f < i, viewGone (observeStep R k) f (obsR R i).1 = goneR R f (obsR R i).1 := by
    intro i hi f hf
    have hfl : f < R.length := by omega
    have hil : i < R.length := by omega
    have hai : (obsR R i).1 = (R[i]).arrival := by simp [obsR, hil]
    rw [hai]
    have hord' := arrivalOrdered_le R hord i k.val hil k.isLt hi
    unfold viewGone goneR
    have h1 : f < (observeStep R k).history.length := by rw [hlen]; omega
    rw [dif_pos h1, dif_pos hfl]
    simp only [observeStep, List.getElem_map, observePastJob]
    have e : ∀ h, (List.take k.val R)[f]'h = R[f] := fun h => by simp
    simp only [e]
    by_cases hdep : R[f].departure ≤ R[k].arrival
    · simp only [hdep, ↓reduceIte]
    · simp only [hdep, ↓reduceIte, Bool.false_eq, decide_eq_false_iff_not]
      intro hle; exact hdep (Rat.le_trans hle hord')
  have hst := stN_congr (viewGone (observeStep R k)) (goneR R) (viewObs (observeStep R k)) (obsR R) k.val
    (fun i hi => hobs i (by omega)) (fun i hi f hf => by rw [hobs i (by omega)]; exact hgone i (by omega) f hf)
  rw [hst, hobs k.val (Nat.le_refl _)]
  rw [stepSt_congr _ (goneR R) _ _ _ _ (fun f hf => hgone k.val (Nat.le_refl _) f
    (stN_f_lt d (goneR R) (obsR R) k.val f hf))]

end DVBP
