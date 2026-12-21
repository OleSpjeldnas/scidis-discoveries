/-
  LReadPrimeProduct.lean
  Pure-Std Lean 4 (v4.36.0) formalization of:
  - Bridged reconstruction and burst decomposition (Lemma 1 → GoodTrajectory / Single Bad Burst)
  - Deterministic separation in Cases 1, 2a, 2b (Lemmas 3–6 + unique prime factorization)
  - Case 3 pair count and Case 3b l1-norm bound on goodWords (Lemma 8)
  - Prime-Product Syndrome Phi/Psi and greedy H + uniform prime Q averaging (Lemma 10)
-/
import LReadChannel
import LReadFineWilf
import LReadChebyshev
import LReadIntegerCRC
import LReadCollapse
import LReadBadBurst
import LReadAperiodic

namespace LRead

/-! ## Section 1: Bridged Reconstruction and Burst Decomposition (Lemma 1) -/

/-- Interior greedy reconstruction with overlap capped at `l - 1`. -/
def reconInterior {q : Nat} (l : Nat) (curr : Word q) : List (Word q) → Word q → Word q
  | [], v => curr.take (l - maxOverlap curr v) ++ v
  | next :: rest, v =>
    let m := maxOverlapAux curr next (l - 1)
    curr.take (l - m) ++ reconInterior l next rest v

/-- Minimal bridged reconstruction `w_hat(R')` from known boundary `l`-mers `u, v` and `R'`. -/
def bridgedReconstruct {q : Nat} (l : Nat) (u v : Word q) : List (Word q) → Word q
  | [] => u.take (l - maxOverlap u v) ++ v
  | r0 :: rest => u.take (l - maxOverlap u r0) ++ reconInterior l r0 rest v

/-- Visible gaps of `R'` (interior gaps capped at `l - 1`, boundary gaps capped at `l`). -/
def visibleGapsInterior {q : Nat} (l : Nat) (curr : Word q) : List (Word q) → Word q → List Nat
  | [], v => [l - maxOverlap curr v]
  | next :: rest, v =>
    ((l - 1) - maxOverlapAux curr next (l - 1)) :: visibleGapsInterior l next rest v

def visibleGaps {q : Nat} (l : Nat) (u v : Word q) : List (Word q) → List Nat
  | [] => [l - maxOverlap u v]
  | r0 :: rest => (l - maxOverlap u r0) :: visibleGapsInterior l r0 rest v

/-- A single gap step between adjacent surviving `l`-mers in `w`. -/
structure GapStep where
  i : Nat
  j : Nat
  m : Nat
  d : Nat
  sigma : Nat
  deriving DecidableEq, Repr

def GapStep.a (l : Nat) (g : GapStep) : Nat := g.i + l - g.m
def GapStep.delta (g : GapStep) : Nat := g.d - g.sigma

/-- Validity invariants of a single `GapStep` inside `w`. -/
def ValidGapStep {q : Nat} (l t : Nat) (w : Word q) (g : GapStep) : Prop :=
  g.i ≤ g.j ∧ g.j + l ≤ w.length ∧ g.m ≤ l ∧
  g.sigma ≤ g.d ∧ g.d ≤ t ∧
  g.a l + g.delta = g.j ∧
  l - 1 - g.sigma ≤ g.m ∧
  g.delta + 1 ≤ g.m ∧
  (0 < g.delta → HasPeriod (slice w (g.a l) (g.j + g.m)) g.delta)

/-- A chained sequence of `GapStep`s from index `start` to `w.length - l`. -/
def ValidGapChain {q : Nat} (l t : Nat) (w : Word q) : Nat → List GapStep → Prop
  | start, [] => start = w.length - l
  | start, g :: gs =>
    g.i = start ∧ ValidGapStep l t w g ∧ ValidGapChain l t w g.j gs

/-- Deleting `[a, a + delta)` when `slice w a (a + m + delta)` has period `delta`
    preserves `w.take (a + m)` verbatim! -/
theorem shortenAt_take_eq_of_periodic {q : Nat} (w : Word q) (a m delta : Nat)
    (hbound : a + m + delta ≤ w.length)
    (hper : HasPeriod (slice w a (a + m + delta)) delta) :
    (shortenAt w a (a + delta)).take (a + m) = w.take (a + m) := by
  have hsh_len : (shortenAt w a (a + delta)).length = w.length - delta := by
    have := shortenAt_length w a (a + delta) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using this
  apply List.ext_getElem
  · simp only [List.length_take, hsh_len]; omega
  · intro k hk1 hk2
    simp only [List.length_take, hsh_len] at hk1
    simp only [List.getElem_take]
    by_cases hka : k < a
    · exact shortenAt_getElem_lt w a (a + delta) k (by omega) (by omega) hka
    · have hge : a ≤ k := by omega
      have hsh := shortenAt_getElem_ge w a (a + delta) k (by omega) (by omega) hge (by omega)
      rw [hsh]
      have hlen_sl : (slice w a (a + m + delta)).length = m + delta := by
        rw [slice_length w a (a + m + delta) hbound]; omega
      have hpe := hper.2 (k - a) (by omega)
      rw [slice_getElem w a (a + m + delta) (k - a) (by omega)] at hpe
      rw [slice_getElem w a (a + m + delta) (k - a + delta) (by omega)] at hpe
      have he1 : a + (k - a) = k := by omega
      have he2 : a + (k - a + delta) = k + (a + delta - a) := by omega
      simpa [he1, he2] using hpe.symm

/-- Applying `shortenAt` at `[a, a + delta)` when `delta = 0` is the identity. -/
theorem shortenAt_zero_len {q : Nat} (w : Word q) (a : Nat) (ha : a ≤ w.length) :
    shortenAt w a (a + 0) = w := by
  simpa using shortenAt_self w a ha

/-- `slice w i (i + l)` equals `(w.drop i).take l`. -/
private theorem slice_eq_drop_take {q : Nat} (w : Word q) (i len : Nat) :
    slice w i (i + len) = (w.drop i).take len := by
  unfold slice
  simp [Nat.add_sub_cancel_left]

/-- Applying a list of `GapStep`s from right to left. -/
def applyGaps {q : Nat} (l : Nat) (w : Word q) : List GapStep → Word q
  | [] => w
  | g :: gs =>
    let w1 := applyGaps l w gs
    shortenAt w1 (g.a l) (g.j)

private theorem applyGaps_length {q : Nat} (l t : Nat) (w : Word q) :
    ∀ (start : Nat) (gs : List GapStep),
      ValidGapChain l t w start gs →
      (applyGaps l w gs).length + (gs.map GapStep.delta).sum = w.length ∧
      (applyGaps l w gs).take (start + l) = w.take (start + l)
  | start, [], hchain => by
    simp [applyGaps]
  | start, g :: gs, ⟨hi, hval, hrest⟩ => by
    rcases applyGaps_length l t w g.j gs hrest with ⟨hlen1, htake1⟩
    rcases hval with ⟨hij, hjl, hml, hsd, hdt, had, hmgap, hmdel, hper⟩
    have hsum_le : (gs.map GapStep.delta).sum ≤ w.length - (g.j + l) := by
      have : g.j + l ≤ (applyGaps l w gs).length := by
        have hlen_take := congrArg List.length htake1
        simp only [List.length_take] at hlen_take
        omega
      omega
    have ha_le : g.a l ≤ g.j := by omega
    have hj_le1 : g.j ≤ (applyGaps l w gs).length := by omega
    have hsh_len : (shortenAt (applyGaps l w gs) (g.a l) g.j).length =
        (applyGaps l w gs).length - g.delta := by
      have := shortenAt_length (applyGaps l w gs) (g.a l) g.j ha_le hj_le1
      have hsub : g.j - g.a l = g.delta := by omega
      rw [hsub] at this
      exact this
    constructor
    · simp only [applyGaps, List.map_cons, List.sum_cons]
      omega
    · simp only [applyGaps]
      have hslice_eq : slice (applyGaps l w gs) (g.a l) (g.j + g.m) = slice w (g.a l) (g.j + g.m) := by
        have hjm : g.j + g.m ≤ g.j + l := by omega
        apply List.ext_getElem
        · rw [slice_length _ _ _ (by omega), slice_length _ _ _ (by omega)]
        · intro k hk1 hk2
          rw [slice_getElem _ _ _ k hk1, slice_getElem _ _ _ k hk2]
          have hk_lt : g.a l + k < g.j + l := by
            rw [slice_length _ _ _ (by omega)] at hk1; omega
          have hget := congrArg (fun lst => lst[g.a l + k]?) htake1
          simp only [List.getElem?_take, hk_lt, ↓reduceIte,
            List.getElem?_eq_getElem (by omega : g.a l + k < (applyGaps l w gs).length),
            List.getElem?_eq_getElem (by omega : g.a l + k < w.length)] at hget
          exact Option.some.inj hget
      by_cases hdel0 : g.delta = 0
      · have hjeq : g.j = g.a l := by omega
        rw [hjeq, shortenAt_self _ _ (by omega)]
        have hle : start + l ≤ g.j + l := by omega
        calc (applyGaps l w gs).take (start + l)
            = ((applyGaps l w gs).take (g.j + l)).take (start + l) := by
                rw [List.take_take, Nat.min_eq_left hle]
          _ = (w.take (g.j + l)).take (start + l) := by rw [htake1]
          _ = w.take (start + l) := by rw [List.take_take, Nat.min_eq_left hle]
      · have hdel_pos : 0 < g.delta := by omega
        have hper1 : HasPeriod (slice (applyGaps l w gs) (g.a l) (g.a l + g.m + g.delta)) g.delta := by
          have heq : g.a l + g.m + g.delta = g.j + g.m := by omega
          rw [heq, hslice_eq]
          exact hper hdel_pos
        have htake_am : (shortenAt (applyGaps l w gs) (g.a l) g.j).take (g.a l + g.m) =
            (applyGaps l w gs).take (g.a l + g.m) := by
          have heq : g.j = g.a l + g.delta := by omega
          rw [heq]
          exact shortenAt_take_eq_of_periodic (applyGaps l w gs) (g.a l) g.m g.delta (by omega) hper1
        have hle_am : start + l = g.a l + g.m := by unfold GapStep.a; omega
        rw [hle_am, htake_am]
        have hle_jl : g.a l + g.m ≤ g.j + l := by omega
        calc (applyGaps l w gs).take (g.a l + g.m)
            = ((applyGaps l w gs).take (g.j + l)).take (g.a l + g.m) := by
                rw [List.take_take, Nat.min_eq_left hle_jl]
          _ = (w.take (g.j + l)).take (g.a l + g.m) := by rw [htake1]
          _ = w.take (g.a l + g.m) := by rw [List.take_take, Nat.min_eq_left hle_jl]

private theorem shortenAt_eq_take_drop {q : Nat} (w : Word q) (a b : Nat) :
    shortenAt w a b = w.take a ++ w.drop b := by
  unfold shortenAt slice
  simp only [Nat.sub_zero, List.drop_zero]
  congr 1
  rw [List.take_of_length_le (by simp)]

private theorem validGapChain_start_le_target {q : Nat} (l t : Nat) (w : Word q) (gStar : GapStep)
    (gsR : List GapStep) :
    ∀ (s : Nat) (pref : List GapStep),
      ValidGapChain l t w s (pref ++ gStar :: gsR) → s ≤ gStar.i
  | s, [], hch => by
    simp only [List.nil_append] at hch
    exact Nat.le_of_eq hch.1.symm
  | s, g :: rs, hch => by
    simp only [List.cons_append] at hch
    have h1 : s = g.i := hch.1.symm
    have h2 : g.i ≤ g.j := hch.2.1.1
    have h3 : g.j ≤ gStar.i := validGapChain_start_le_target l t w gStar gsR g.j rs hch.2.2
    omega

private theorem validGapChain_prefix_sum_le {q : Nat} (l t : Nat) (w : Word q) (gStar : GapStep)
    (gsR : List GapStep) :
    ∀ (s : Nat) (pref : List GapStep),
      ValidGapChain l t w s (pref ++ gStar :: gsR) →
      (pref.map GapStep.delta).sum ≤ gStar.i - s
  | s, [], _ => by simp
  | s, g :: rs, hch => by
    simp only [List.cons_append] at hch
    have h1 : g.i = s := hch.1
    have hv := hch.2.1
    have hij : g.i ≤ g.j := hv.1
    have hd : g.delta ≤ g.j - g.i := by
      have := hv.2.2.2.2.2.1; unfold GapStep.a at this; have := hv.2.2.1; omega
    have hle : g.j ≤ gStar.i := validGapChain_start_le_target l t w gStar gsR g.j rs hch.2.2
    have hih := validGapChain_prefix_sum_le l t w gStar gsR g.j rs hch.2.2
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Explicit concatenation formula for `applyGaps`: it keeps `slice w g.i (g.a l)` for each `g`,
    followed by `w.drop (w.length - l)`. -/
private theorem applyGaps_eq_concat {q : Nat} (l t : Nat) (w : Word q) :
    ∀ (start : Nat) (gs : List GapStep),
      ValidGapChain l t w start gs →
      (applyGaps l w gs).drop start =
        (gs.flatMap (fun g => slice w g.i (g.a l))) ++ w.drop (w.length - l)
  | start, [], hchain => by
    simp only [applyGaps, List.flatMap_nil, List.nil_append]
    rw [hchain]
  | start, g :: gs, ⟨hi, hval, hrest⟩ => by
    have ih := applyGaps_eq_concat l t w g.j gs hrest
    rcases applyGaps_length l t w g.j gs hrest with ⟨hlen1, htake1⟩
    rcases hval with ⟨hij, hjl, hml, hsd, hdt, had, hmgap, hmdel, hper⟩
    simp only [applyGaps, List.flatMap_cons, List.append_assoc]
    have hlen_w1 : g.j + l ≤ (applyGaps l w gs).length := by
      have hlen_take := congrArg List.length htake1
      simp only [List.length_take] at hlen_take
      omega
    -- `shortenAt w1 (g.a l) g.j = w1.take (g.a l) ++ w1.drop g.j`
    rw [shortenAt_eq_take_drop]
    have hstart_le : start ≤ g.a l := by unfold GapStep.a; omega
    have htake_len : ((applyGaps l w gs).take (g.a l)).length = g.a l := by
      simp only [List.length_take]; omega
    rw [List.drop_append_of_le_length (by omega)]
    rw [ih]
    congr 1
    -- Show `((applyGaps l w gs).take (g.a l)).drop start = slice w g.i (g.a l)`
    have hga_le : g.a l ≤ g.j + l := by omega
    have htake_eq : (applyGaps l w gs).take (g.a l) = w.take (g.a l) := by
      calc (applyGaps l w gs).take (g.a l)
          = ((applyGaps l w gs).take (g.j + l)).take (g.a l) := by
              rw [List.take_take, Nat.min_eq_left hga_le]
        _ = (w.take (g.j + l)).take (g.a l) := by rw [htake1]
        _ = w.take (g.a l) := by rw [List.take_take, Nat.min_eq_left hga_le]
    rw [htake_eq, ← hi]
    unfold slice
    rw [List.drop_take]

/-- If every gap in `gs` is good (`g.d ≤ d0 t`), then `GoodTrajectory l t w (applyGaps l w gs)`. -/
private theorem goodTrajectory_applyGaps {q : Nat} (l t : Nat) (w : Word q) :
    ∀ (start : Nat) (gs : List GapStep),
      ValidGapChain l t w start gs →
      (∀ g ∈ gs, g.d ≤ d0 t) →
      GoodTrajectory l t w (applyGaps l w gs)
  | start, [], _, _ => GoodTrajectory.refl w
  | start, g :: gs, ⟨hi, hval, hrest⟩, hgood => by
    have hih := goodTrajectory_applyGaps l t w g.j gs hrest
      (fun g' hg' => hgood g' (List.mem_cons_of_mem g hg'))
    rcases applyGaps_length l t w g.j gs hrest with ⟨hlen1, htake1⟩
    rcases hval with ⟨hij, hjl, hml, hsd, hdt, had, hmgap, hmdel, hper⟩
    have hg_good : g.d ≤ d0 t := hgood g List.mem_cons_self
    have hlen_w1 : g.j + l ≤ (applyGaps l w gs).length := by
      have hlen_take := congrArg List.length htake1
      simp only [List.length_take] at hlen_take
      omega
    have hstep : GoodBurstStep l t (applyGaps l w gs) (shortenAt (applyGaps l w gs) (g.a l) g.j) := by
      by_cases hdel0 : g.delta = 0
      · left
        have hjeq : g.j = g.a l := by omega
        rw [hjeq, shortenAt_self _ _ (by omega)]
      · right
        have hdel_pos : 0 < g.delta := by omega
        have hslice_eq : slice (applyGaps l w gs) (g.a l) (g.a l + g.m + g.delta) =
            slice w (g.a l) (g.j + g.m) := by
          have heq : g.a l + g.m + g.delta = g.j + g.m := by omega
          rw [heq]
          apply List.ext_getElem
          · rw [slice_length _ _ _ (by omega), slice_length _ _ _ (by omega)]
          · intro k hk1 hk2
            rw [slice_getElem _ _ _ k hk1, slice_getElem _ _ _ k hk2]
            have hk_lt : g.a l + k < g.j + l := by
              rw [slice_length _ _ _ (by omega)] at hk1; omega
            have hget := congrArg (fun lst => lst[g.a l + k]?) htake1
            simp only [List.getElem?_take, hk_lt, ↓reduceIte,
              List.getElem?_eq_getElem (by omega : g.a l + k < (applyGaps l w gs).length),
              List.getElem?_eq_getElem (by omega : g.a l + k < w.length)] at hget
            exact Option.some.inj hget
        refine ⟨g.a l, g.m, g.delta, by omega, by unfold GapStep.delta; omega, ?_, by omega, ?_, ?_⟩
        · unfold LMin GapStep.delta at *; omega
        · rw [hslice_eq]; exact hper hdel_pos
        · congr 1; exact had.symm
    -- Append one `GoodBurstStep` at the end of `GoodTrajectory`
    have htrans : ∀ {w1 w2 w3 : Word q},
        GoodTrajectory l t w1 w2 → GoodBurstStep l t w2 w3 → GoodTrajectory l t w1 w3 := by
      intro w1 w2 w3 h12 h23
      induction h12 with
      | refl _ => exact GoodTrajectory.step h23 (GoodTrajectory.refl _)
      | step hs _ ih => exact GoodTrajectory.step hs (ih h23)
    exact htrans hih hstep

/-- Splitting a `ValidGapChain` at a single bad gap `g*` (`gs = gsL ++ g* :: gsR`):
    applying all good gaps `gsR` and `gsL` gives an intermediate `w'` with `GoodTrajectory l t w w'`,
    and then a single bad burst at shifted position `a'` turns `w'` into `applyGaps l w gs`! -/
private theorem validGapChain_split_bad {q : Nat} (l t : Nat) (w : Word q) :
    ∀ (start : Nat) (gsL : List GapStep) (gStar : GapStep) (gsR : List GapStep),
      ValidGapChain l t w start (gsL ++ gStar :: gsR) →
      (∀ g ∈ gsL, g.d ≤ d0 t) →
      (∀ g ∈ gsR, g.d ≤ d0 t) →
      ∃ (w' : Word q) (a' : Nat),
        GoodTrajectory l t w w' ∧
        a' + gStar.m + gStar.delta ≤ w'.length ∧
        (0 < gStar.delta → HasPeriod (slice w' a' (a' + gStar.m + gStar.delta)) gStar.delta) ∧
        shortenAt w' a' (a' + gStar.delta) = applyGaps l w (gsL ++ gStar :: gsR) ∧
        w'.length + (gsL.map GapStep.delta).sum + (gsR.map GapStep.delta).sum = w.length := by
  intro start gsL gStar gsR hchain hgoodL hgoodR
  -- First prove by induction on `gsL` that we can apply `gsR` then `gsL` (skipping `gStar`).
  -- Specifically, define `applySkip w gsL gStar gsR` by applying `gsR` to `w` (getting `w1`),
  -- then applying `gsL` to `w1`!
  have hvalidR : ValidGapChain l t w gStar.j gsR ∧ ValidGapStep l t w gStar ∧
      (gsL = [] → start = gStar.i) := by
    clear hgoodL hgoodR
    induction gsL generalizing start with
    | nil =>
      simp only [List.nil_append] at hchain
      exact ⟨hchain.2.2, hchain.2.1, fun _ => hchain.1.symm⟩
    | cons g rest ih =>
      simp only [List.cons_append] at hchain
      rcases ih g.j hchain.2.2 with ⟨hR, hS, _⟩
      exact ⟨hR, hS, fun h => nomatch h⟩
  -- Let `w1 = applyGaps l w gsR`.
  let w1 := applyGaps l w gsR
  have htraj1 : GoodTrajectory l t w w1 :=
    goodTrajectory_applyGaps l t w gStar.j gsR hvalidR.1 hgoodR
  rcases applyGaps_length l t w gStar.j gsR hvalidR.1 with ⟨hlen1, htake1⟩
  have hlen_w1 : gStar.j + l ≤ w1.length := by
    have hjl_star := hvalidR.2.1.2.1
    have hlen_take := congrArg List.length htake1
    simp only [List.length_take] at hlen_take
    dsimp only [w1]
    omega
  -- Now prove by induction on `gsL` that applying `gsL` to `w1` (skipping `gStar`) gives `w'`
  -- with all desired properties!
  have haux : ∀ (s : Nat) (pref : List GapStep),
      ValidGapChain l t w s (pref ++ gStar :: gsR) →
      (∀ g ∈ pref, g.d ≤ d0 t) →
      ∃ (w' : Word q),
        GoodTrajectory l t w1 w' ∧
        w' = applyGaps l w1 pref ∧
        (pref.map GapStep.delta).sum ≤ gStar.i ∧
        w'.take (s + l) = w.take (s + l) ∧
        w'.drop (gStar.i - (pref.map GapStep.delta).sum) = w1.drop gStar.i ∧
        w'.length + (pref.map GapStep.delta).sum = w1.length ∧
        shortenAt w' (gStar.a l - (pref.map GapStep.delta).sum)
          (gStar.a l - (pref.map GapStep.delta).sum + gStar.delta) =
          applyGaps l w (pref ++ gStar :: gsR) := by
    intro s pref hch hgp
    induction pref generalizing s with
    | nil =>
      simp only [List.nil_append] at hch ⊢
      rcases hch with ⟨hi, hval, _⟩
      refine ⟨w1, GoodTrajectory.refl w1, rfl, Nat.zero_le _, ?_, by simp, by simp, ?_⟩
      · have hle : s + l ≤ gStar.j + l := by have := hval.1; omega
        calc w1.take (s + l)
            = (w1.take (gStar.j + l)).take (s + l) := by rw [List.take_take, Nat.min_eq_left hle]
          _ = (w.take (gStar.j + l)).take (s + l) := by rw [htake1]
          _ = w.take (s + l) := by rw [List.take_take, Nat.min_eq_left hle]
      · simp only [List.map_nil, List.sum_nil, Nat.sub_zero, applyGaps]
        rw [hval.2.2.2.2.2.1]
    | cons g rest ih =>
      simp only [List.cons_append] at hch ⊢
      rcases hch with ⟨hgi, hgval, hrest_ch⟩
      rcases ih g.j hrest_ch (fun x hx => hgp x (List.mem_cons_of_mem g hx)) with
        ⟨w2, htraj2, hw2_eq, hsum_le, htake2, hdrop2, hlen2, hsh2⟩
      -- In `w2`, `g` sits at `[g.a l, g.j)` with `g.j ≤ gStar.i`!
      have hgj_le_gi : g.j ≤ gStar.i :=
        validGapChain_start_le_target l t w gStar gsR g.j rest hrest_ch
      rcases hgval with ⟨hgij, hgjl, hgml, hgsd, hgdt, hgad, hgmgap, hgmdel, hgper⟩
      have hlen_w2 : g.j + l ≤ w2.length := by
        have hlen_take := congrArg List.length htake2
        simp only [List.length_take] at hlen_take
        omega
      let w3 := shortenAt w2 (g.a l) g.j
      have hstep : GoodBurstStep l t w2 w3 := by
        by_cases hdel0 : g.delta = 0
        · left
          have hjeq : g.j = g.a l := by omega
          simp only [w3, hjeq]
          exact shortenAt_self w2 (g.a l) (by omega)
        · right
          have hdel_pos : 0 < g.delta := by omega
          have hslice_eq : slice w2 (g.a l) (g.a l + g.m + g.delta) =
              slice w (g.a l) (g.j + g.m) := by
            have heq : g.a l + g.m + g.delta = g.j + g.m := by omega
            rw [heq]
            apply List.ext_getElem
            · rw [slice_length _ _ _ (by omega), slice_length _ _ _ (by omega)]
            · intro k hk1 hk2
              rw [slice_getElem _ _ _ k hk1, slice_getElem _ _ _ k hk2]
              have hk_lt : g.a l + k < g.j + l := by
                rw [slice_length _ _ _ (by omega)] at hk1; omega
              have hget := congrArg (fun lst => lst[g.a l + k]?) htake2
              simp only [List.getElem?_take, hk_lt, ↓reduceIte,
                List.getElem?_eq_getElem (by omega : g.a l + k < w2.length),
                List.getElem?_eq_getElem (by omega : g.a l + k < w.length)] at hget
              exact Option.some.inj hget
          have hg_good : g.d ≤ d0 t := hgp g List.mem_cons_self
          refine ⟨g.a l, g.m, g.delta, by omega, by unfold GapStep.delta; omega, ?_, by omega, ?_, ?_⟩
          · unfold LMin GapStep.delta at *; omega
          · rw [hslice_eq]; exact hgper hdel_pos
          · simp only [w3, hgad]
      have htrans : ∀ {u1 u2 u3 : Word q},
          GoodTrajectory l t u1 u2 → GoodBurstStep l t u2 u3 → GoodTrajectory l t u1 u3 := by
        intro u1 u2 u3 h12 h23
        induction h12 with
        | refl _ => exact GoodTrajectory.step h23 (GoodTrajectory.refl _)
        | step hs _ ih' => exact GoodTrajectory.step hs (ih' h23)
      have hrest_sum : (rest.map GapStep.delta).sum ≤ gStar.i - g.j :=
        validGapChain_prefix_sum_le l t w gStar gsR g.j rest hrest_ch
      have hsum_le' : (g.delta + (rest.map GapStep.delta).sum) ≤ gStar.i := by
        have hgd : g.delta ≤ g.j := by omega
        omega
      have hgj_le_shift : g.j ≤ gStar.i - (rest.map GapStep.delta).sum := by omega
      have hw3_len : w3.length + g.delta = w2.length := by
        have := shortenAt_length w2 (g.a l) g.j (by omega) (by omega)
        have hsub : g.j - g.a l = g.delta := by omega
        dsimp only [w3]
        omega
      have htake3 : w3.take (s + l) = w.take (s + l) := by
        by_cases hdel0 : g.delta = 0
        · have hjeq : g.j = g.a l := by omega
          have hw3_eq : w3 = w2 := by simp only [w3, hjeq]; exact shortenAt_self w2 (g.a l) (by omega)
          rw [hw3_eq]
          have hle : s + l ≤ g.j + l := by omega
          calc w2.take (s + l)
              = (w2.take (g.j + l)).take (s + l) := by rw [List.take_take, Nat.min_eq_left hle]
            _ = (w.take (g.j + l)).take (s + l) := by rw [htake2]
            _ = w.take (s + l) := by rw [List.take_take, Nat.min_eq_left hle]
        · have hdel_pos : 0 < g.delta := by omega
          have hslice_eq : slice w2 (g.a l) (g.a l + g.m + g.delta) =
              slice w (g.a l) (g.j + g.m) := by
            have heq : g.a l + g.m + g.delta = g.j + g.m := by omega
            rw [heq]
            apply List.ext_getElem
            · rw [slice_length _ _ _ (by omega), slice_length _ _ _ (by omega)]
            · intro k hk1 hk2
              rw [slice_getElem _ _ _ k hk1, slice_getElem _ _ _ k hk2]
              have hk_lt : g.a l + k < g.j + l := by
                rw [slice_length _ _ _ (by omega)] at hk1; omega
              have hget := congrArg (fun lst => lst[g.a l + k]?) htake2
              simp only [List.getElem?_take, hk_lt, ↓reduceIte,
                List.getElem?_eq_getElem (by omega : g.a l + k < w2.length),
                List.getElem?_eq_getElem (by omega : g.a l + k < w.length)] at hget
              exact Option.some.inj hget
          have hper2 : HasPeriod (slice w2 (g.a l) (g.a l + g.m + g.delta)) g.delta := by
            rw [hslice_eq]; exact hgper hdel_pos
          have htak := shortenAt_take_eq_of_periodic w2 (g.a l) g.m g.delta (by omega) hper2
          have heq_sl : s + l = g.a l + g.m := by unfold GapStep.a; omega
          simp only [w3, ← hgad, heq_sl, htak]
          have hle_jl : g.a l + g.m ≤ g.j + l := by omega
          calc w2.take (g.a l + g.m)
              = (w2.take (g.j + l)).take (g.a l + g.m) := by rw [List.take_take, Nat.min_eq_left hle_jl]
            _ = (w.take (g.j + l)).take (g.a l + g.m) := by rw [htake2]
            _ = w.take (g.a l + g.m) := by rw [List.take_take, Nat.min_eq_left hle_jl]
      have hdrop3 : w3.drop (gStar.i - (g.delta + (rest.map GapStep.delta).sum)) = w1.drop gStar.i := by
        dsimp only [w3]
        rw [shortenAt_eq_take_drop]
        have hlen_t : (w2.take (g.a l)).length = g.a l := by simp; omega
        have hge : g.a l ≤ gStar.i - (g.delta + (rest.map GapStep.delta).sum) := by omega
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
        have hadd : g.j + (gStar.i - (g.delta + (rest.map GapStep.delta).sum) - (w2.take (g.a l)).length) =
            gStar.i - (rest.map GapStep.delta).sum := by omega
        rw [hadd, hdrop2]
      have hsh3 : shortenAt w3 (gStar.a l - (g.delta + (rest.map GapStep.delta).sum))
          (gStar.a l - (g.delta + (rest.map GapStep.delta).sum) + gStar.delta) =
          applyGaps l w (g :: (rest ++ gStar :: gsR)) := by
        simp only [applyGaps, ← hsh2, w3]
        -- Commute `shortenAt` at `[g.a l, g.j)` (length `g.delta`) and `[gStar.a l - sum_rest, ...)`!
        have hgS := hvalidR.2.1
        have hcomm := shortenAt_shortenAt_comm w2
          (g.a l) g.delta (gStar.a l - (rest.map GapStep.delta).sum) gStar.delta
          (by have := hgS.2.2.1; unfold GapStep.a at *; omega)
          (by have := hgS.2.2.2.2.2.1; have := hgS.2.1; have := hgS.2.2.1; unfold GapStep.a at *; omega)
        have hsub1 : gStar.a l - (rest.map GapStep.delta).sum - g.delta =
            gStar.a l - (g.delta + (rest.map GapStep.delta).sum) := by omega
        rw [hsub1] at hcomm
        simpa [hgad] using hcomm
      refine ⟨w3, htrans htraj2 hstep, by simp [w3, applyGaps, hw2_eq],
        by simpa using hsum_le', htake3, by simpa using hdrop3, by simp; omega, by simpa using hsh3⟩
  rcases haux start gsL hchain hgoodL with
    ⟨w', htraj2, _, hsum_le, _, hdrop', hlen', hsh'⟩
  have htrans_traj : ∀ {u1 u2 u3 : Word q},
      GoodTrajectory l t u1 u2 → GoodTrajectory l t u2 u3 → GoodTrajectory l t u1 u3 := by
    intro u1 u2 u3 h12 h23
    induction h12 with
    | refl _ => exact h23
    | step hs _ ih => exact GoodTrajectory.step hs (ih h23)
  let dL := (gsL.map GapStep.delta).sum
  let a' := gStar.a l - dL
  have hgStar := hvalidR.2.1
  have ha_ge_i : gStar.i ≤ gStar.a l := by unfold GapStep.a; have := hgStar.2.2.1; omega
  have hbound' : a' + gStar.m + gStar.delta ≤ w'.length := by
    have := hgStar.2.2.2.2.2.1; have := hgStar.2.2.1; dsimp only [a', dL, w1] at *; omega
  refine ⟨w', a', htrans_traj htraj1 htraj2, hbound', ?_, hsh', by dsimp only [w1] at *; omega⟩
  intro hdel_pos
  -- Show `slice w' a' (a' + gStar.m + gStar.delta) = slice w (gStar.a l) (gStar.j + gStar.m)`
  have hslice_eq : slice w' a' (a' + gStar.m + gStar.delta) =
      slice w (gStar.a l) (gStar.j + gStar.m) := by
    have heq_len : gStar.a l + gStar.m + gStar.delta = gStar.j + gStar.m := by
      have := hgStar.2.2.2.2.2.1; omega
    apply List.ext_getElem
    · rw [slice_length _ _ _ hbound', slice_length _ _ _ (by have := hgStar.2.1; have := hgStar.2.2.1; omega)]
      dsimp only [a', dL] at *; omega
    · intro k hk1 hk2
      rw [slice_getElem _ _ _ k hk1, slice_getElem _ _ _ k hk2]
      have hk_lt : k < gStar.m + gStar.delta := by
        rw [slice_length _ _ _ hbound'] at hk1; omega
      have hget_drop := congrArg (fun lst => lst[gStar.a l - gStar.i + k]?) hdrop'
      have h1 : gStar.i - (gsL.map GapStep.delta).sum + (gStar.a l - gStar.i + k) < w'.length := by
        dsimp only [a', dL] at *; omega
      have h2 : gStar.i + (gStar.a l - gStar.i + k) < w1.length := by
        have := hgStar.2.2.2.2.2.1; have := hgStar.2.2.1; omega
      simp only [List.getElem?_drop, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        Option.some.injEq] at hget_drop
      have hget_take := congrArg (fun lst => lst[gStar.a l + k]?) htake1
      have h3 : gStar.a l + k < gStar.j + l := by
        have := hgStar.2.2.2.2.2.1; have := hgStar.2.2.1; omega
      have h4 : gStar.a l + k < w.length := by have := hgStar.2.1; omega
      have h5 : gStar.a l + k < (applyGaps l w gsR).length := by dsimp only [w1] at hlen_w1; omega
      simp only [List.getElem?_take, h3, ↓reduceIte,
        List.getElem?_eq_getElem h5,
        List.getElem?_eq_getElem h4, Option.some.injEq] at hget_take
      have he1 : a' + k = gStar.i - (gsL.map GapStep.delta).sum + (gStar.a l - gStar.i + k) := by
        dsimp only [a', dL]; omega
      have he2 : gStar.i + (gStar.a l - gStar.i + k) = gStar.a l + k := by omega
      have hfin : w'[a' + k]'(by omega) = w1[gStar.a l + k]'(by omega) := by
        simpa [he1, he2] using hget_drop
      exact hfin.trans hget_take
  rw [hslice_eq]
  exact hgStar.2.2.2.2.2.2.2.2 hdel_pos

/-! ### Building the `ValidGapChain` from `InDelChannel l t (u ++ x ++ v) R'` -/

/-- Build the interior `GapStep`s from strictly increasing indices `curr :: rest`. -/
def buildGapsInterior {q : Nat} (l : Nat) (w v : Word q) (curr : Nat) :
    List Nat → List GapStep
  | [] =>
    let rCurr := (w.drop curr).take l
    let m := maxOverlap rCurr v
    let d := (w.length - l) - curr
    [⟨curr, w.length - l, m, d, l - m⟩]
  | next :: rest =>
    let rCurr := (w.drop curr).take l
    let rNext := (w.drop next).take l
    let m := maxOverlapAux rCurr rNext (l - 1)
    let d := next - curr - 1
    ⟨curr, next, m, d, (l - 1) - m⟩ :: buildGapsInterior l w v next rest

/-- Build the full `GapStep` list for `u, R', v` given sublist indices `idxs`. -/
def buildGaps {q : Nat} (l : Nat) (w u v : Word q) : List Nat → List GapStep
  | [] =>
    let m := maxOverlap u v
    [⟨0, w.length - l, m, w.length - l, l - m⟩]
  | i0 :: rest =>
    let r0 := (w.drop i0).take l
    let m := maxOverlap u r0
    ⟨0, i0, m, i0, l - m⟩ :: buildGapsInterior l w v i0 rest

private theorem buildGapsInterior_sum {q : Nat} (l : Nat) (w v : Word q) :
    ∀ (curr : Nat) (rest : List Nat),
      (curr :: rest).Pairwise (· < ·) →
      (∀ idx ∈ curr :: rest, idx + l ≤ w.length) →
      ((buildGapsInterior l w v curr rest).map GapStep.d).sum =
        (w.length - l) - curr - rest.length
  | curr, [], _, _ => by simp [buildGapsInterior]
  | curr, next :: rest, hpw, hbd => by
    have hpw_c := List.pairwise_cons.mp hpw
    have hlt : curr < next := hpw_c.1 next List.mem_cons_self
    have ih := buildGapsInterior_sum l w v next rest hpw_c.2
      (fun idx hidx => hbd idx (List.mem_cons_of_mem curr hidx))
    have hnext_le : next + l ≤ w.length := hbd next (List.mem_cons_of_mem curr List.mem_cons_self)
    have hlen_bound : rest.length ≤ (w.length - l) - next := by
      -- Since `next :: rest` is strictly increasing and bounded by `w.length - l`
      clear ih hpw hlt hnext_le
      have aux : ∀ (a : Nat) (ls : List Nat),
          (a :: ls).Pairwise (· < ·) → (∀ z ∈ a :: ls, z + l ≤ w.length) →
          ls.length ≤ (w.length - l) - a := by
        intro a ls
        induction ls generalizing a with
        | nil => intros; simp
        | cons b bs ihb =>
          intro hp hb
          have hpc := List.pairwise_cons.mp hp
          have hab : a < b := hpc.1 b List.mem_cons_self
          have h1 := ihb b hpc.2 (fun z hz => hb z (List.mem_cons_of_mem a hz))
          have hbl : b + l ≤ w.length := hb b (List.mem_cons_of_mem a List.mem_cons_self)
          simp only [List.length_cons]
          omega
      exact aux next rest hpw_c.2 (fun idx hidx => hbd idx (List.mem_cons_of_mem curr hidx))
    simp only [buildGapsInterior, List.map_cons, List.sum_cons, ih, List.length_cons]
    omega

private theorem buildGaps_sum {q : Nat} (l t : Nat) (w u v : Word q) (idxs : List Nat)
    (hnonempty : idxs ≠ [])
    (hpw : idxs.Pairwise (· < ·))
    (hbd : ∀ idx ∈ idxs, idx + l ≤ w.length)
    (hlen : idxs.length + t = w.length + 1 - l)
    (hwl : l ≤ w.length) :
    ((buildGaps l w u v idxs).map GapStep.d).sum = t := by
  cases idxs with
  | nil => exact absurd rfl hnonempty
  | cons i0 rest =>
    have ih := buildGapsInterior_sum l w v i0 rest hpw hbd
    have hi0 : i0 + l ≤ w.length := hbd i0 List.mem_cons_self
    simp only [buildGaps, List.map_cons, List.sum_cons, ih]
    simp only [List.length_cons] at hlen
    have hrest_le : rest.length ≤ (w.length - l) - i0 := by
      clear ih hlen
      have aux : ∀ (a : Nat) (ls : List Nat),
          (a :: ls).Pairwise (· < ·) → (∀ z ∈ a :: ls, z + l ≤ w.length) →
          ls.length ≤ (w.length - l) - a := by
        intro a ls
        induction ls generalizing a with
        | nil => intros; simp
        | cons b bs ihb =>
          intro hp hb
          have hpc := List.pairwise_cons.mp hp
          have hab : a < b := hpc.1 b List.mem_cons_self
          have h1 := ihb b hpc.2 (fun z hz => hb z (List.mem_cons_of_mem a hz))
          have hbl : b + l ≤ w.length := hb b (List.mem_cons_of_mem a List.mem_cons_self)
          simp only [List.length_cons]
          omega
      exact aux i0 rest hpw hbd
    omega

/-- Periodicity helper for `maxOverlapAux` capped at `cap ≤ l`. -/
private theorem hasPeriod_of_overlap_eq {q : Nat} (l : Nat) (w : Word q)
    (i j m : Nat) (hij : i ≤ j) (hjl : j + l ≤ w.length) (hm : m ≤ l)
    (hdelta_pos : 0 < j - (i + l - m))
    (heq : ((w.drop i).take l).drop (l - m) = ((w.drop j).take l).take m) :
    HasPeriod (slice w (i + l - m) (j + m)) (j - (i + l - m)) := by
  refine ⟨hdelta_pos, ?_⟩
  intro r hr
  have hlen_sl : (slice w (i + l - m) (j + m)).length = j + m - (i + l - m) :=
    slice_length w (i + l - m) (j + m) (by omega)
  rw [hlen_sl] at hr
  have hr_lt_m : r < m := by omega
  rw [slice_getElem w (i + l - m) (j + m) r (by rw [hlen_sl]; omega)]
  rw [slice_getElem w (i + l - m) (j + m) (r + (j - (i + l - m))) (by rw [hlen_sl]; omega)]
  have hget := congrArg (fun lst => lst[r]?) heq
  simp only [List.getElem?_drop, List.getElem?_take] at hget
  have h1 : l - m + r < l := by omega
  have h2 : i + (l - m + r) < w.length := by omega
  have h3 : r < l := by omega
  have h4 : j + r < w.length := by omega
  simp only [h1, h3, hr_lt_m, ↓reduceIte, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h4,
    Option.some.injEq] at hget
  have he1 : i + l - m + r = i + (l - m + r) := by omega
  have he2 : i + l - m + (r + (j - (i + l - m))) = j + r := by omega
  simpa [he1, he2] using hget

private theorem buildGapsInterior_valid {q : Nat} (l t : Nat) (w v : Word q)
    (ht : t + 2 ≤ l) (hv : v = w.drop (w.length - l)) (hwl : l ≤ w.length) :
    ∀ (curr : Nat) (rest : List Nat),
      (curr :: rest).Pairwise (· < ·) →
      (∀ idx ∈ curr :: rest, idx + l ≤ w.length) →
      (∀ g ∈ buildGapsInterior l w v curr rest, g.d ≤ t) →
      ValidGapChain l t w curr (buildGapsInterior l w v curr rest)
  | curr, [], _, hbd, hdt => by
    have hcl : curr + l ≤ w.length := hbd curr List.mem_cons_self
    have hd_le : (w.length - l) - curr ≤ t := hdt _ List.mem_cons_self
    let rCurr := (w.drop curr).take l
    let m := maxOverlap rCurr v
    have hrCurr_len : rCurr.length = l := by simp [rCurr]; omega
    have hv_len : v.length = l := by rw [hv]; simp; omega
    have hv_eq : v = (w.drop (w.length - l)).take l := by
      rw [hv, List.take_of_length_le (by simp; omega)]
    have hm_le : m ≤ l := by
      have := maxOverlap_le_left rCurr v; omega
    have hm_ge : l - ((w.length - l) - curr) ≤ m := by
      by_cases hceq : curr = w.length - l
      · have heq : rCurr = v := by simp [rCurr, hv_eq, hceq]
        have hle := le_maxOverlap rCurr v l (by omega) (by omega)
          (by rw [heq, hv_len, Nat.sub_self, List.drop_zero, List.take_of_length_le (by omega)])
        omega
      · have h1 := true_overlap_le_maxOverlap l w curr (w.length - l) (by omega) (by omega) (by omega)
        simpa [m, rCurr, hv_eq] using h1
    refine ⟨rfl, ?_, rfl⟩
    dsimp only [ValidGapStep, GapStep.a, GapStep.delta]
    dsimp only [m, rCurr] at hm_le hm_ge
    refine ⟨by omega, by omega, hm_le, by omega, hd_le, by omega,
      by omega, by omega, ?_⟩
    intro hdel_pos
    have hmeq : rCurr.drop (l - m) = v.take m := by
      have := maxOverlap_eq rCurr v; simpa [m, hrCurr_len] using this
    have hper := hasPeriod_of_overlap_eq l w curr (w.length - l) (maxOverlap ((w.drop curr).take l) v)
      (by omega) (by omega) hm_le (by omega) (by simpa [m, rCurr, hv_eq] using hmeq)
    have hdeq : w.length - l - (curr + l - maxOverlap ((w.drop curr).take l) v) =
        (w.length - l) - curr - (l - maxOverlap ((w.drop curr).take l) v) := by omega
    simpa [hdeq] using hper
  | curr, next :: rest, hpw, hbd, hdt => by
    have hpw_c := List.pairwise_cons.mp hpw
    have hlt : curr < next := hpw_c.1 next List.mem_cons_self
    have hcl : curr + l ≤ w.length := hbd curr List.mem_cons_self
    have hnl : next + l ≤ w.length := hbd next (List.mem_cons_of_mem curr List.mem_cons_self)
    have hd_le : next - curr - 1 ≤ t := hdt _ List.mem_cons_self
    let rCurr := (w.drop curr).take l
    let rNext := (w.drop next).take l
    let m := maxOverlapAux rCurr rNext (l - 1)
    have hrCurr_len : rCurr.length = l := by simp [rCurr]; omega
    have hrNext_len : rNext.length = l := by simp [rNext]; omega
    have hm_le : m ≤ l - 1 := maxOverlapAux_le rCurr rNext (l - 1)
    have hm_ge : l - (next - curr) ≤ m := by
      apply le_maxOverlapAux rCurr rNext (l - 1) (l - (next - curr)) (by omega)
      apply List.ext_getElem
      · simp only [List.length_drop, List.length_take, hrCurr_len, hrNext_len]; omega
      · intro r hr1 hr2
        simp only [List.getElem_drop, List.getElem_take, hrCurr_len, rCurr, rNext]
        congr 1; omega
    have hrest := buildGapsInterior_valid l t w v ht hv hwl next rest hpw_c.2
      (fun idx hidx => hbd idx (List.mem_cons_of_mem curr hidx))
      (fun g hg => hdt g (List.mem_cons_of_mem _ hg))
    refine ⟨rfl, ?_, hrest⟩
    dsimp only [ValidGapStep, GapStep.a, GapStep.delta]
    dsimp only [m, rCurr, rNext] at hm_le hm_ge
    refine ⟨by omega, hnl, by omega, by omega, hd_le, by omega,
      by omega, by omega, ?_⟩
    intro hdel_pos
    have hmeq : rCurr.drop (l - m) = rNext.take m := by
      have := maxOverlapAux_eq rCurr rNext (l - 1); simpa [m, hrCurr_len] using this
    have hper := hasPeriod_of_overlap_eq l w curr next (maxOverlapAux ((w.drop curr).take l) ((w.drop next).take l) (l - 1))
      (by omega) hnl (by omega) (by omega) (by simpa [m, rCurr, rNext] using hmeq)
    have hdeq : next - (curr + l - maxOverlapAux ((w.drop curr).take l) ((w.drop next).take l) (l - 1)) =
        next - curr - 1 - (l - 1 - maxOverlapAux ((w.drop curr).take l) ((w.drop next).take l) (l - 1)) := by omega
    simpa [hdeq] using hper

private theorem buildGaps_valid {q : Nat} (l t : Nat) (w u v : Word q)
    (ht : t + 2 ≤ l) (hu : u = w.take l) (hv : v = w.drop (w.length - l))
    (hwl : l ≤ w.length) (idxs : List Nat) (hnonempty : idxs ≠ [])
    (hpw : idxs.Pairwise (· < ·)) (hbd : ∀ idx ∈ idxs, idx + l ≤ w.length)
    (hlen : idxs.length + t = w.length + 1 - l) :
    ValidGapChain l t w 0 (buildGaps l w u v idxs) := by
  have hsum := buildGaps_sum l t w u v idxs hnonempty hpw hbd hlen hwl
  have hdt : ∀ g ∈ buildGaps l w u v idxs, g.d ≤ t := by
    intro g hg
    have hmem : g.d ∈ (buildGaps l w u v idxs).map GapStep.d := List.mem_map_of_mem hg
    have hle : g.d ≤ ((buildGaps l w u v idxs).map GapStep.d).sum := by
      rcases List.getElem_of_mem hmem with ⟨k, hk, heq⟩
      rw [← heq]
      exact list_getElem_le_sum _ k hk
    omega
  cases idxs with
  | nil => exact absurd rfl hnonempty
  | cons i0 rest =>
    have hi0l : i0 + l ≤ w.length := hbd i0 List.mem_cons_self
    have hd_le : i0 ≤ t := hdt _ List.mem_cons_self
    let r0 := (w.drop i0).take l
    let m := maxOverlap u r0
    have hu_len : u.length = l := by rw [hu]; simp; omega
    have hu_eq : u = (w.drop 0).take l := by simp [hu]
    have hr0_len : r0.length = l := by simp [r0]; omega
    have hm_le : m ≤ l := by have := maxOverlap_le_left u r0; omega
    have hm_ge : l - i0 ≤ m := by
      by_cases hi00 : i0 = 0
      · have heq : u = r0 := by simp [r0, hu, hi00]
        have hle := le_maxOverlap u r0 l (by omega) (by omega)
          (by rw [heq, hr0_len, Nat.sub_self, List.drop_zero, List.take_of_length_le (by omega)])
        omega
      · have h1 := true_overlap_le_maxOverlap l w 0 i0 (by omega) (by omega) hi0l
        simpa [m, r0, hu_eq] using h1
    have hrest := buildGapsInterior_valid l t w v ht hv hwl i0 rest hpw hbd
      (fun g hg => hdt g (List.mem_cons_of_mem _ hg))
    refine ⟨rfl, ?_, hrest⟩
    dsimp only [ValidGapStep, GapStep.a, GapStep.delta]
    dsimp only [m, r0] at hm_le hm_ge
    refine ⟨Nat.zero_le _, hi0l, hm_le, by omega, hd_le, by omega,
      by omega, by omega, ?_⟩
    intro hdel_pos
    have hmeq : u.drop (l - m) = r0.take m := by
      have := maxOverlap_eq u r0; simpa [m, hu_len] using this
    have hper := hasPeriod_of_overlap_eq l w 0 i0 (maxOverlap u ((w.drop i0).take l))
      (Nat.zero_le _) hi0l hm_le (by omega) (by simpa [m, r0, hu_eq] using hmeq)
    have hdeq : i0 - (0 + l - maxOverlap u ((w.drop i0).take l)) =
        i0 - (l - maxOverlap u ((w.drop i0).take l)) := by omega
    simpa [hdeq] using hper

/-- `applyGaps l w (buildGaps l w u v idxs) = bridgedReconstruct l u v R'`! -/
private theorem applyGaps_buildGaps_eq_bridgedReconstruct {q : Nat} (l t : Nat) (w u v : Word q)
    (ht : t + 2 ≤ l) (hu : u = w.take l) (hv : v = w.drop (w.length - l))
    (hwl : l ≤ w.length) (R' : List (Word q)) (idxs : List Nat)
    (hnonempty : idxs ≠ []) (hsub : IsSublistAt R' (readVec l w) idxs)
    (hlen : idxs.length + t = w.length + 1 - l) :
    applyGaps l w (buildGaps l w u v idxs) = bridgedReconstruct l u v R' ∧
    (buildGaps l w u v idxs).map GapStep.sigma = visibleGaps l u v R' := by
  have hbd : ∀ idx ∈ idxs, idx + l ≤ w.length := by
    intro idx hidx
    rcases List.getElem_of_mem hidx with ⟨k, hk, rfl⟩
    rcases hsub.2.2 k hk with ⟨_, h2, _⟩
    rw [readVec_length] at h2; omega
  have hvalid := buildGaps_valid l t w u v ht hu hv hwl idxs hnonempty hsub.2.1 hbd hlen
  have hcat := applyGaps_eq_concat l t w 0 (buildGaps l w u v idxs) hvalid
  simp only [List.drop_zero] at hcat
  -- Prove the interior correspondence by induction on `R'` and `idxs`!
  have hR_eq : ∀ (k : Nat) (hk : k < idxs.length),
      R'[k]'(by rw [← hsub.1]; exact hk) = (w.drop idxs[k]).take l := by
    intro k hk
    rcases hsub.2.2 k hk with ⟨h1, h2, heq⟩
    rw [heq, readVec_getElem l w idxs[k] h2]
  have hinterior : ∀ (curr : Nat) (rCurr : Word q) (rest : List Nat) (Rrest : List (Word q)),
      rCurr = (w.drop curr).take l →
      (hlenR : rest.length = Rrest.length) →
      (∀ k (hk : k < rest.length), Rrest[k]'(by omega) = (w.drop rest[k]).take l) →
      ((buildGapsInterior l w v curr rest).flatMap (fun g => slice w g.i (g.a l))) ++ w.drop (w.length - l) =
        reconInterior l rCurr Rrest v ∧
      (buildGapsInterior l w v curr rest).map GapStep.sigma =
        visibleGapsInterior l rCurr Rrest v := by
    intro curr rCurr rest
    induction rest generalizing curr rCurr with
    | nil =>
      intro Rrest hrc hlenR _
      cases Rrest with
      | nil =>
        simp only [buildGapsInterior, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          reconInterior, visibleGapsInterior, List.map_cons, List.map_nil, GapStep.a]
        rw [← hv, ← hrc]
        constructor
        · congr 1
          have hrlen : rCurr.length ≤ l := by rw [hrc]; simp; exact Nat.min_le_left _ _
          have hmle : maxOverlap rCurr v ≤ l := Nat.le_trans (maxOverlap_le_left rCurr v) hrlen
          have heq_idx : curr + l - maxOverlap rCurr v = curr + (l - maxOverlap rCurr v) := by omega
          rw [heq_idx, slice_eq_drop_take, hrc, List.take_take, Nat.min_eq_left (Nat.sub_le l _)]
        · rfl
      | cons _ _ => simp at hlenR
    | cons next rest' ih =>
      intro Rrest hrc hlenR hgetR
      cases Rrest with
      | nil => simp at hlenR
      | cons rNext Rrest' =>
        have hrNext : rNext = (w.drop next).take l := by
          have := hgetR 0 (by simp); simpa using this
        have hih := ih next rNext Rrest' hrNext (by simpa using hlenR)
          (fun k hk => by
            have := hgetR (k + 1) (by simpa using hk)
            simpa only [List.getElem_cons_succ] using this)
        simp only [buildGapsInterior, List.flatMap_cons, List.append_assoc,
          reconInterior, visibleGapsInterior, List.map_cons]
        rw [← hrc, ← hrNext, hih.1, hih.2]
        simp only [GapStep.a]
        constructor
        · congr 1
          have hmle : maxOverlapAux rCurr rNext (l - 1) ≤ l :=
            Nat.le_trans (maxOverlapAux_le rCurr rNext (l - 1)) (Nat.sub_le l 1)
          have heq_idx : curr + l - maxOverlapAux rCurr rNext (l - 1) =
              curr + (l - maxOverlapAux rCurr rNext (l - 1)) := by omega
          rw [heq_idx, slice_eq_drop_take, hrc, List.take_take, Nat.min_eq_left (Nat.sub_le l _)]
        · trivial
  cases idxs with
  | nil => exact absurd rfl hnonempty
  | cons i0 rest =>
    cases R' with
    | nil => have := hsub.1; simp at this
    | cons r0 Rrest =>
      have hr0 : r0 = (w.drop i0).take l := by
        have := hR_eq 0 (by simp); simpa using this
      have hih := hinterior i0 r0 rest Rrest hr0 (by have := hsub.1; simpa using this)
        (fun k hk => by
          have := hR_eq (k + 1) (by simpa using hk)
          simpa only [List.getElem_cons_succ] using this)
      rw [hcat]
      simp only [buildGaps, List.flatMap_cons, List.append_assoc,
        bridgedReconstruct, visibleGaps, List.map_cons]
      rw [← hr0, hih.1, hih.2]
      simp only [GapStep.a]
      constructor
      · congr 1
        have heq_idx : 0 + l - maxOverlap u r0 = 0 + (l - maxOverlap u r0) := by omega
        rw [heq_idx, slice_eq_drop_take, List.drop_zero, hu, List.take_take, Nat.min_eq_left (Nat.sub_le l _)]
      · trivial

/-- Trajectory classification for `InDelChannel l t (u ++ x ++ v) R'`:
    either ALL bursts are good (`∀ g, g.d ≤ d0 t`), or there is a UNIQUE bad burst (`g*.d > d0 t`). -/
def TrajectoryAllGood {q : Nat} (l t : Nat) (u v x : Word q) (R' : List (Word q)) : Prop :=
  ∃ idxs, IsSublistAt R' (readVec l (u ++ x ++ v)) idxs ∧
    (∀ g ∈ buildGaps l (u ++ x ++ v) u v idxs, g.d ≤ d0 t)

def TrajectoryHasBad {q : Nat} (l t : Nat) (u v x : Word q) (R' : List (Word q)) : Prop :=
  ∃ idxs, IsSublistAt R' (readVec l (u ++ x ++ v)) idxs ∧
    (∃ g ∈ buildGaps l (u ++ x ++ v) u v idxs, d0 t < g.d)

/-- Every `InDelChannel l t (u ++ x ++ v) R'` is either `TrajectoryAllGood` or `TrajectoryHasBad`. -/
theorem inDelChannel_dichotomy {q : Nat} (l t : Nat) (u v x : Word q) (R' : List (Word q))
    (hch : InDelChannel l t (u ++ x ++ v) R') :
    TrajectoryAllGood l t u v x R' ∨ TrajectoryHasBad l t u v x R' := by
  rcases sublist_exists_indices hch.1 with ⟨idxs, hsub⟩
  by_cases hall : ∀ g ∈ buildGaps l (u ++ x ++ v) u v idxs, g.d ≤ d0 t
  · exact Or.inl ⟨idxs, hsub, hall⟩
  · right
    refine ⟨idxs, hsub, ?_⟩
    exact Classical.byContradiction fun hnone =>
      hall fun g hg => Classical.byContradiction fun hgt => hnone ⟨g, hg, by omega⟩

/-- Helper: `u ++ x ++ v` has `take l = u` and `drop (length - l) = v`. -/
theorem boundary_take_eq {q : Nat} {l : Nat} (u x v : Word q) (hu : u.length = l) :
    (u ++ x ++ v).take l = u := by
  rw [List.append_assoc, List.take_append_of_le_length (by omega), ← hu, List.take_length]

theorem boundary_drop_eq {q : Nat} {l : Nat} (u x v : Word q) (hv : v.length = l) :
    (u ++ x ++ v).drop ((u ++ x ++ v).length - l) = v := by
  have hlen : (u ++ x ++ v).length - l = (u ++ x).length := by simp [hv]; omega
  rw [hlen, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]

/-- From `TrajectoryAllGood`, deduce `GoodTrajectory l t w w_hat`, `w.length - w_hat.length ≤ t`,
    and every visible gap of `R'` is `≤ d0 t`. -/
theorem allGood_implies_goodTrajectory {q : Nat} (l t : Nat) (ht : t + 2 ≤ l)
    (u v x : Word q) (hu : u.length = l) (hv : v.length = l) (R' : List (Word q))
    (hch : InDelChannel l t (u ++ x ++ v) R')
    (hgood : TrajectoryAllGood l t u v x R') :
    GoodTrajectory l t (u ++ x ++ v) (bridgedReconstruct l u v R') ∧
    (u ++ x ++ v).length - (bridgedReconstruct l u v R').length ≤ t ∧
    (∀ s ∈ visibleGaps l u v R', s ≤ d0 t) := by
  let w := u ++ x ++ v
  have hwl : 2 * l ≤ w.length := by simp [w, hu, hv]; omega
  rcases hgood with ⟨idxs, hsub, hall⟩
  have hlen_idxs : idxs.length + t = w.length + 1 - l := by
    rw [hsub.1, hch.2, readVec_length]
  have hne : idxs ≠ [] := by
    intro h0; rw [h0] at hlen_idxs; simp at hlen_idxs; omega
  have hbd : ∀ idx ∈ idxs, idx + l ≤ w.length := by
    intro idx hidx
    rcases List.getElem_of_mem hidx with ⟨k, hk, rfl⟩
    rcases hsub.2.2 k hk with ⟨_, h2, _⟩
    rw [readVec_length] at h2; dsimp only [w]; omega
  have hvalid := buildGaps_valid l t w u v ht (boundary_take_eq u x v hu).symm
    (boundary_drop_eq u x v hv).symm (by omega) idxs hne hsub.2.1 hbd hlen_idxs
  have hrecon := applyGaps_buildGaps_eq_bridgedReconstruct l t w u v ht
    (boundary_take_eq u x v hu).symm (boundary_drop_eq u x v hv).symm (by omega)
    R' idxs hne hsub hlen_idxs
  have htraj := goodTrajectory_applyGaps l t w 0 (buildGaps l w u v idxs) hvalid hall
  rw [hrecon.1] at htraj
  rcases applyGaps_length l t w 0 (buildGaps l w u v idxs) hvalid with ⟨hlen_gap, _⟩
  rw [hrecon.1] at hlen_gap
  have hsum_d := buildGaps_sum l t w u v idxs hne hsub.2.1 hbd hlen_idxs (by omega)
  have hsum_del_le : ((buildGaps l w u v idxs).map GapStep.delta).sum ≤
      ((buildGaps l w u v idxs).map GapStep.d).sum := by
    have aux : ∀ gs : List GapStep, (gs.map GapStep.delta).sum ≤ (gs.map GapStep.d).sum := by
      intro gs
      induction gs with
      | nil => simp
      | cons g rest ih =>
        simp only [List.map_cons, List.sum_cons, GapStep.delta]; omega
    exact aux _
  refine ⟨htraj, by dsimp only [w] at hlen_gap hsum_d hsum_del_le; omega, ?_⟩
  intro s hs
  rw [← hrecon.2] at hs
  rcases List.mem_map.mp hs with ⟨g, hg, rfl⟩
  have hgd := hall g hg
  -- `g.sigma ≤ g.d` from `ValidGapChain`
  have hsd : ∀ (st : Nat) (gs : List GapStep), ValidGapChain l t w st gs →
      ∀ g ∈ gs, g.sigma ≤ g.d := by
    intro st gs
    induction gs generalizing st with
    | nil => intros _ g hg; cases hg
    | cons g0 rest ih =>
      intro ⟨_, hv0, hrc⟩ g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact hv0.2.2.2.1
      · exact ih g0.j hrc g hmem
  have := hsd 0 (buildGaps l w u v idxs) hvalid g hg
  omega

/-- From `TrajectoryHasBad`, split into `GoodTrajectory l t w w'` followed by a single bad burst
    `w' → shortenAt w' a' (a' + delta)` equal to `bridgedReconstruct l u v R'`, with
    `w.length - w_hat.length ≤ t` and `gStar.sigma ∈ visibleGaps l u v R'`. -/
theorem hasBad_implies_good_then_bad {q : Nat} (l t : Nat) (ht : t + 2 ≤ l)
    (u v x : Word q) (hu : u.length = l) (hv : v.length = l) (R' : List (Word q))
    (hch : InDelChannel l t (u ++ x ++ v) R')
    (hbad : TrajectoryHasBad l t u v x R') :
    ∃ (w' : Word q) (a' m1 delta sigma1 : Nat),
      GoodTrajectory l t (u ++ x ++ v) w' ∧
      delta ≤ t ∧
      l - 1 - sigma1 ≤ m1 ∧
      delta + 1 ≤ m1 ∧
      sigma1 ∈ visibleGaps l u v R' ∧
      a' + m1 + delta ≤ w'.length ∧
      (0 < delta → HasPeriod (slice w' a' (a' + m1 + delta)) delta) ∧
      shortenAt w' a' (a' + delta) = bridgedReconstruct l u v R' ∧
      (u ++ x ++ v).length - (bridgedReconstruct l u v R').length ≤ t := by
  let w := u ++ x ++ v
  have hwl : 2 * l ≤ w.length := by simp [w, hu, hv]; omega
  rcases hbad with ⟨idxs, hsub, gStar, hgStar_mem, hgStar_bad⟩
  have hlen_idxs : idxs.length + t = w.length + 1 - l := by
    rw [hsub.1, hch.2, readVec_length]
  have hne : idxs ≠ [] := by
    intro h0; rw [h0] at hlen_idxs; simp at hlen_idxs; omega
  have hbd : ∀ idx ∈ idxs, idx + l ≤ w.length := by
    intro idx hidx
    rcases List.getElem_of_mem hidx with ⟨k, hk, rfl⟩
    rcases hsub.2.2 k hk with ⟨_, h2, _⟩
    rw [readVec_length] at h2; dsimp only [w]; omega
  let gs := buildGaps l w u v idxs
  have hvalid := buildGaps_valid l t w u v ht (boundary_take_eq u x v hu).symm
    (boundary_drop_eq u x v hv).symm (by omega) idxs hne hsub.2.1 hbd hlen_idxs
  have hrecon := applyGaps_buildGaps_eq_bridgedReconstruct l t w u v ht
    (boundary_take_eq u x v hu).symm (boundary_drop_eq u x v hv).symm (by omega)
    R' idxs hne hsub hlen_idxs
  have hsum_d := buildGaps_sum l t w u v idxs hne hsub.2.1 hbd hlen_idxs (by omega)
  -- Split `gs = gsL ++ gStar :: gsR`
  rcases List.append_of_mem hgStar_mem with ⟨gsL, gsR, hgs_eq⟩
  -- Every other gap in `gsL` and `gsR` has `g.d ≤ d0 t` because `2 * (d0 t + 1) > t`!
  have hsum_split : (gsL.map GapStep.d).sum + gStar.d + (gsR.map GapStep.d).sum = t := by
    have : (gs.map GapStep.d).sum = t := hsum_d
    dsimp only [gs, w] at this
    rw [hgs_eq, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at this
    omega
  have hgoodL : ∀ g ∈ gsL, g.d ≤ d0 t := by
    intro g hg
    have hmem : g.d ∈ gsL.map GapStep.d := List.mem_map_of_mem hg
    rcases List.getElem_of_mem hmem with ⟨k, hk, heq⟩
    have hle := list_getElem_le_sum (gsL.map GapStep.d) k hk
    rw [heq] at hle
    have h2 := two_mul_d0_succ_gt t
    omega
  have hgoodR : ∀ g ∈ gsR, g.d ≤ d0 t := by
    intro g hg
    have hmem : g.d ∈ gsR.map GapStep.d := List.mem_map_of_mem hg
    rcases List.getElem_of_mem hmem with ⟨k, hk, heq⟩
    have hle := list_getElem_le_sum (gsR.map GapStep.d) k hk
    rw [heq] at hle
    have h2 := two_mul_d0_succ_gt t
    omega
  have hvalid' : ValidGapChain l t w 0 (gsL ++ gStar :: gsR) := by rw [← hgs_eq]; exact hvalid
  rcases validGapChain_split_bad l t w 0 gsL gStar gsR hvalid' hgoodL hgoodR with
    ⟨w', a', htraj, hbound', hper', hsh', hlen'⟩
  rw [← hgs_eq, hrecon.1] at hsh'
  -- Extract `ValidGapStep l t w gStar`
  have hvStar : ValidGapStep l t w gStar := by
    have aux : ∀ (st : Nat) (ls : List GapStep), ValidGapChain l t w st ls →
        ∀ g ∈ ls, ValidGapStep l t w g := by
      intro st ls
      induction ls generalizing st with
      | nil => intros _ g hg; cases hg
      | cons g0 rs ih =>
        intro ⟨_, hv0, hrc⟩ g hg
        rcases List.mem_cons.mp hg with rfl | hm
        · exact hv0
        · exact ih g0.j hrc g hm
    exact aux 0 gs hvalid gStar hgStar_mem
  have hsig_mem : gStar.sigma ∈ visibleGaps l u v R' := by
    rw [← hrecon.2]
    exact List.mem_map_of_mem hgStar_mem
  have hlen_hat : w.length - (bridgedReconstruct l u v R').length ≤ t := by
    rcases applyGaps_length l t w 0 gs hvalid with ⟨hlen_gap, _⟩
    rw [hrecon.1] at hlen_gap
    have hsum_del_le : (gs.map GapStep.delta).sum ≤ (gs.map GapStep.d).sum := by
      have aux : ∀ ls : List GapStep, (ls.map GapStep.delta).sum ≤ (ls.map GapStep.d).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons g rs ih => simp only [List.map_cons, List.sum_cons, GapStep.delta]; omega
      exact aux gs
    dsimp only [gs] at hlen_gap hsum_del_le
    omega
  exact ⟨w', a', gStar.m, gStar.delta, gStar.sigma, htraj,
    by unfold GapStep.delta; have := hvStar.2.2.2.2.1; omega,
    hvStar.2.2.2.2.2.2.1, hvStar.2.2.2.2.2.2.2.1, hsig_mem, hbound', hper', hsh', hlen_hat⟩

/-! ## Section 2: Prime-Product Syndrome and Deterministic Separation (Cases 1, 2a, 2b) -/

/-- The first `N` primes `[p_0, p_1, ..., p_{N-1}]`. -/
def firstPrimes (N : Nat) : List Nat :=
  (List.range N).map nthPrime

theorem firstPrimes_length (N : Nat) : (firstPrimes N).length = N := by
  simp [firstPrimes]

theorem firstPrimes_isPrime (N : Nat) : ∀ p ∈ firstPrimes N, IsPrime p := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨k, _, rfl⟩
  exact isPrime_nthPrime k

theorem firstPrimes_nodup (N : Nat) : (firstPrimes N).Nodup := by
  unfold firstPrimes
  exact List.Pairwise.map nthPrime (fun _ _ hne heq => hne (nthPrime_inj heq)) List.nodup_range

theorem firstPrimes_lt_nthPrime (N : Nat) : ∀ p ∈ firstPrimes N, p < nthPrime N := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
  rw [List.mem_range] at hk
  exact nthPrime_strictMono hk

/-- Syndrome parameter `B(n, l, t) = (nthPrime (n + 2*l)) ^ t * (Nat.log2 n + 1) ^ 4`. -/
def syndromeB (n l t : Nat) : Nat :=
  (nthPrime (n + 2 * l)) ^ t * (Nat.log2 n + 1) ^ 4

/-- Prime-Product Syndrome `Phi` and full syndrome `Psi`. -/
def Phi {q : Nat} (l t N Q : Nat) (H : Word q → Nat) (w : Word q) : Nat :=
  (primePowProd (firstPrimes N) (patternLengths l t w) + H (collapse l t w)) % Q

def Psi {q : Nat} (l t N Q : Nat) (H : Word q → Nat) (u v x : Word q) : Nat × Nat :=
  (crcICode q l (collapse l t (u ++ x ++ v)), Phi l t N Q H (u ++ x ++ v))

/-- `primePowProd` only depends on `ps.take es.length`. -/
theorem primePowProd_take {ps es : List Nat} (hle : es.length ≤ ps.length) :
    primePowProd ps es = primePowProd (ps.take es.length) es := by
  unfold primePowProd
  induction ps generalizing es with
  | nil =>
    cases es with
    | nil => rfl
    | cons _ _ => simp at hle
  | cons p ps ih =>
    cases es with
    | nil => simp
    | cons e es =>
      simp only [List.length_cons, List.take_succ_cons, List.zipWith_cons_cons, List.prod_cons]
      congr 1
      exact ih (by simpa using hle)

/-- `primePowProd` is multiplicative in the exponent vector when lengths match. -/
theorem primePowProd_zipWith_add :
    ∀ {ps es1 es2 : List Nat},
      es1.length = ps.length → es2.length = ps.length →
      primePowProd ps (List.zipWith (· + ·) es1 es2) =
        primePowProd ps es1 * primePowProd ps es2
  | [], [], [], _, _ => by simp [primePowProd]
  | p :: ps, e1 :: es1, e2 :: es2, h1, h2 => by
    simp only [primePowProd, List.zipWith_cons_cons, List.prod_cons, Nat.pow_add]
    have ih := primePowProd_zipWith_add (ps := ps) (es1 := es1) (es2 := es2)
      (by simpa using h1) (by simpa using h2)
    unfold primePowProd at ih
    rw [ih]
    ac_rfl
  | [], _ :: _, _, h1, _ => by simp at h1
  | [], _, _ :: _, _, h2 => by simp at h2
  | _ :: _, [], _, h1, _ => by simp at h1
  | _ :: _, _, [], _, h2 => by simp at h2

/-- Upper bound: if every `p ∈ ps` satisfies `p ≤ M`, then `primePowProd ps es ≤ M ^ es.sum`. -/
theorem primePowProd_le_pow_sum :
    ∀ {ps es : List Nat} {M : Nat},
      (∀ p ∈ ps, p ≤ M) →
      es.length ≤ ps.length →
      primePowProd ps es ≤ M ^ es.sum
  | _, [], _, _, _ => by simp [primePowProd]
  | [], _ :: _, _, _, hlen => by simp at hlen
  | p :: ps, e :: es, M, hM, hlen => by
    simp only [primePowProd, List.zipWith_cons_cons, List.prod_cons, List.sum_cons, Nat.pow_add]
    have hp : p ≤ M := hM p List.mem_cons_self
    have h1 : p ^ e ≤ M ^ e := Nat.pow_le_pow_left hp e
    have h2 : primePowProd ps es ≤ M ^ es.sum :=
      primePowProd_le_pow_sum (fun r hr => hM r (List.mem_cons_of_mem p hr)) (by simpa using hlen)
    exact Nat.mul_le_mul h1 h2

/-- Modular cancellation: if `(a + c) % Q = (b + c) % Q`, then `a % Q = b % Q`. -/
theorem mod_eq_of_add_mod_eq {a b c Q : Nat} (hQ : 0 < Q)
    (h : (a + c) % Q = (b + c) % Q) : a % Q = b % Q := by
  have h1 : (a % Q + c % Q) % Q = (b % Q + c % Q) % Q := by
    rw [← Nat.add_mod, ← Nat.add_mod, h]
  have ha := Nat.mod_lt a hQ
  have hb := Nat.mod_lt b hQ
  have hc := Nat.mod_lt c hQ
  by_cases h1lt : a % Q + c % Q < Q
  · rw [Nat.mod_eq_of_lt h1lt] at h1
    by_cases h2lt : b % Q + c % Q < Q
    · rw [Nat.mod_eq_of_lt h2lt] at h1; omega
    · have hsub : (b % Q + c % Q) % Q = b % Q + c % Q - Q := by
        have heq : b % Q + c % Q = Q + (b % Q + c % Q - Q) := by omega
        calc (b % Q + c % Q) % Q = (Q + (b % Q + c % Q - Q)) % Q := congrArg (· % Q) heq
          _ = (b % Q + c % Q - Q) % Q := Nat.add_mod_left _ _
          _ = b % Q + c % Q - Q := Nat.mod_eq_of_lt (by omega)
      rw [hsub] at h1; omega
  · have hsub1 : (a % Q + c % Q) % Q = a % Q + c % Q - Q := by
      have heq : a % Q + c % Q = Q + (a % Q + c % Q - Q) := by omega
      calc (a % Q + c % Q) % Q = (Q + (a % Q + c % Q - Q)) % Q := congrArg (· % Q) heq
        _ = (a % Q + c % Q - Q) % Q := Nat.add_mod_left _ _
        _ = a % Q + c % Q - Q := Nat.mod_eq_of_lt (by omega)
    rw [hsub1] at h1
    by_cases h2lt : b % Q + c % Q < Q
    · rw [Nat.mod_eq_of_lt h2lt] at h1; omega
    · have hsub2 : (b % Q + c % Q) % Q = b % Q + c % Q - Q := by
        have heq : b % Q + c % Q = Q + (b % Q + c % Q - Q) := by omega
        calc (b % Q + c % Q) % Q = (Q + (b % Q + c % Q - Q)) % Q := congrArg (· % Q) heq
          _ = (b % Q + c % Q - Q) % Q := Nat.add_mod_left _ _
          _ = b % Q + c % Q - Q := Nat.mod_eq_of_lt (by omega)
      rw [hsub2] at h1; omega

/-- If `Q` is prime and `Q ∉ ps` (all elements of `ps` prime), then `Nat.Coprime Q (primePowProd ps es)`. -/
theorem coprime_primePowProd {Q : Nat} (hQ : IsPrime Q) {ps es : List Nat}
    (hpr : ∀ p ∈ ps, IsPrime p) (hnot : Q ∉ ps) :
    Nat.Coprime Q (primePowProd ps es) :=
  hQ.coprime_of_not_dvd (primePowProd_not_dvd hQ hpr hnot)

/-- If `(k * a) % Q = (k * b) % Q` and `Nat.Coprime Q k`, then `a % Q = b % Q`. -/
theorem mod_eq_of_mul_mod_eq {k a b Q : Nat} (hQ : 0 < Q) (hcop : Nat.Coprime Q k)
    (h : (k * a) % Q = (k * b) % Q) : a % Q = b % Q := by
  have hdvd_diff : ∀ x y : Nat, x ≤ y → (k * x) % Q = (k * y) % Q → Q ∣ y - x := by
    intro x y hle hmod
    have hmul : k * y = k * x + k * (y - x) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hle]
    rw [hmul] at hmod
    have hd : Q ∣ k * (y - x) := by
      -- `(k * x + k * (y - x)) % Q = (k * x) % Q` implies `Q ∣ k * (y - x)`
      have h1 : ((k * x) % Q + (k * (y - x)) % Q) % Q = (k * x) % Q := by
        rw [← Nat.add_mod, hmod.symm]
      have hx := Nat.mod_lt (k * x) hQ
      have hy := Nat.mod_lt (k * (y - x)) hQ
      have h0 : (k * (y - x)) % Q = 0 := by
        by_cases hlt : (k * x) % Q + (k * (y - x)) % Q < Q
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have hsub : ((k * x) % Q + (k * (y - x)) % Q) % Q =
              (k * x) % Q + (k * (y - x)) % Q - Q := by
            have heq : (k * x) % Q + (k * (y - x)) % Q = Q + ((k * x) % Q + (k * (y - x)) % Q - Q) := by omega
            calc ((k * x) % Q + (k * (y - x)) % Q) % Q
                = (Q + ((k * x) % Q + (k * (y - x)) % Q - Q)) % Q := congrArg (· % Q) heq
              _ = ((k * x) % Q + (k * (y - x)) % Q - Q) % Q := Nat.add_mod_left _ _
              _ = (k * x) % Q + (k * (y - x)) % Q - Q := Nat.mod_eq_of_lt (by omega)
          rw [hsub] at h1; omega
      exact Nat.dvd_of_mod_eq_zero h0
    exact hcop.dvd_of_dvd_mul_left hd
  by_cases hle : a ≤ b
  · rcases hdvd_diff a b hle h with ⟨m, hm⟩
    have hb : b = a + Q * m := by omega
    rw [hb, Nat.add_mul_mod_self_left]
  · rcases hdvd_diff b a (by omega) h.symm with ⟨m, hm⟩
    have ha : a = b + Q * m := by omega
    rw [ha, Nat.add_mul_mod_self_left]

/-- Pointwise `L_hat[m] ≤ L[m]` and `∑ (L[m] - L_hat[m]) ≤ t` for a collapse-preserving
    good-then-bad trajectory. -/
private theorem collapse_preserving_length_dominates {q : Nat} (l t : Nat) (ht : t + 2 ≤ l)
    (w w' w_hat : Word q) (a' m1 delta : Nat)
    (htraj : GoodTrajectory l t w w')
    (hdelta_le : delta ≤ t)
    (hm1_gap : l - 1 - d0 t ≤ m1) (hm1_delta : delta + 1 ≤ m1)
    (hbound : a' + m1 + delta ≤ w'.length)
    (hper : 0 < delta → HasPeriod (slice w' a' (a' + m1 + delta)) delta)
    (hsh : shortenAt w' a' (a' + delta) = w_hat)
    (hcol_hat : collapse l t w' = collapse l t w_hat)
    (hlen_diff : w.length - w_hat.length ≤ t) :
    collapse l t w = collapse l t w_hat ∧
    (patternLengths l t w).length = (patternLengths l t w_hat).length ∧
    (∀ m (hm1 : m < (patternLengths l t w).length) (hm2 : m < (patternLengths l t w_hat).length),
      (patternLengths l t w_hat)[m]'hm2 ≤ (patternLengths l t w)[m]'hm1) ∧
    (List.zipWith (· - ·) (patternLengths l t w) (patternLengths l t w_hat)).sum ≤ t := by
  rcases good_trajectory_invariance l t ht htraj with
    ⟨hcol_ww', _, hlen_ww', _, hw'len, hpt_ww', hsum_ww'⟩
  by_cases hdel0 : delta = 0
  · subst hdel0
    have hw'_eq : w' = w_hat := by
      have := shortenAt_self w' a' (by omega)
      simpa using this.symm.trans hsh
    subst hw'_eq
    exact ⟨hcol_ww', hlen_ww', hpt_ww', by omega⟩
  · have hdel_pos : 0 < delta := by omega
    have hsh_len : w_hat.length = w'.length - delta := by
      rw [← hsh]
      have := shortenAt_length w' a' (a' + delta) (by omega) (by omega)
      simpa [Nat.add_sub_cancel_left] using this
    rcases bad_burst_collapse_preserving_single_index l t w' ht a' m1 delta
      hdel_pos hdelta_le hm1_gap hm1_delta hbound (hper hdel_pos) (by rw [hsh]; exact hcol_hat) with
      ⟨m0, hm0_1, hm0_2, hm0_eq, hother⟩
    have hlen_w'hat : (patternLengths l t w').length = (patternLengths l t w_hat).length := by
      have h1 := patternLengths_collapse_length l t w' ht
      have h2 := patternLengths_collapse_length l t w_hat ht
      rw [hcol_hat] at h1
      omega
    have hpt_w'hat : ∀ m (hm1 : m < (patternLengths l t w').length)
        (hm2 : m < (patternLengths l t w_hat).length),
        (patternLengths l t w_hat)[m]'hm2 ≤ (patternLengths l t w')[m]'hm1 := by
      intro m hm1 hm2
      by_cases hmeq : m = m0
      · subst hmeq
        have : (patternLengths l t w')[m]'hm1 = (patternLengths l t w_hat)[m]'hm2 + delta := by
          simpa [hsh] using hm0_eq
        omega
      · have := hother m hm1 (by rwa [hsh]) hmeq
        simpa [hsh] using Nat.le_of_eq this.symm
    have hsum_w'hat : (List.zipWith (· - ·) (patternLengths l t w') (patternLengths l t w_hat)).sum =
        delta := by
      -- Same proof as `zipWith_sub_sum_single`
      have aux : ∀ (xs ys : List Nat) (idx d : Nat),
          xs.length = ys.length →
          (h1 : idx < xs.length) → (h2 : idx < ys.length) →
          xs[idx]'h1 = ys[idx]'h2 + d →
          (∀ k (hk1 : k < xs.length) (hk2 : k < ys.length), k ≠ idx → xs[k]'hk1 = ys[k]'hk2) →
          (List.zipWith (· - ·) xs ys).sum = d := by
        intro xs
        induction xs with
        | nil => intro ys idx d _ h1; simp at h1
        | cons x xs ih =>
          intro ys idx d hlen h1 h2 heq hoth
          cases ys with
          | nil => simp at hlen
          | cons y ys =>
            cases idx with
            | zero =>
              simp only [List.getElem_cons_zero] at heq
              have htail : xs = ys := List.ext_getElem (by simpa using hlen)
                (fun k hk1 hk2 => hoth (k + 1) (by simpa using hk1) (by simpa using hk2) (by omega))
              rw [htail]
              have hself : ∀ zs : List Nat, (List.zipWith (· - ·) zs zs).sum = 0 := by
                intro zs; induction zs with
                | nil => rfl
                | cons _ _ ihz => simp only [List.zipWith_cons_cons, List.sum_cons, Nat.sub_self, Nat.zero_add, ihz]
              simp only [List.zipWith_cons_cons, List.sum_cons, hself]; omega
            | succ idx' =>
              have h0 : x = y := hoth 0 (by simp) (by simp) (by omega)
              have hrest := ih ys idx' d (by simpa using hlen) (by simpa using h1) (by simpa using h2)
                (by simpa using heq)
                (fun k hk1 hk2 hne => hoth (k + 1) (by simpa using hk1) (by simpa using hk2) (by omega))
              simp only [List.zipWith_cons_cons, List.sum_cons, h0, Nat.sub_self, Nat.zero_add, hrest]
      exact aux _ _ m0 delta hlen_w'hat hm0_1 (by rwa [hsh] at hm0_2)
        (by simpa [hsh] using hm0_eq)
        (fun k hk1 hk2 hne => by simpa [hsh] using hother k hk1 (by rwa [hsh]) hne)
    have hsum_add : ∀ (xs ys zs : List Nat),
        xs.length = ys.length → ys.length = zs.length →
        (∀ k (hk1 : k < xs.length) (hk2 : k < ys.length) (hk3 : k < zs.length),
          zs[k]'hk3 ≤ ys[k]'hk2 ∧ ys[k]'hk2 ≤ xs[k]'hk1) →
        (List.zipWith (· - ·) xs zs).sum =
          (List.zipWith (· - ·) xs ys).sum + (List.zipWith (· - ·) ys zs).sum := by
      intro xs
      induction xs with
      | nil =>
        intro ys zs h1 h2 _
        cases ys with
        | nil => cases zs with | nil => rfl | cons _ _ => simp at h2
        | cons _ _ => simp at h1
      | cons x xs ih =>
        intro ys zs h1 h2 hle
        cases ys with
        | nil => simp at h1
        | cons y ys =>
          cases zs with
          | nil => simp at h2
          | cons z zs =>
            have h0 := hle 0 (by simp) (by simp) (by simp)
            simp only [List.getElem_cons_zero] at h0
            have hrest := ih ys zs (by simpa using h1) (by simpa using h2)
              (fun k hk1 hk2 hk3 => hle (k + 1) (by simpa using hk1) (by simpa using hk2) (by simpa using hk3))
            simp only [List.zipWith_cons_cons, List.sum_cons]; omega
    have htot := hsum_add (patternLengths l t w) (patternLengths l t w') (patternLengths l t w_hat)
      hlen_ww' hlen_w'hat (fun k hk1 hk2 hk3 => ⟨hpt_w'hat k hk2 hk3, hpt_ww' k hk1 hk2⟩)
    refine ⟨hcol_ww'.trans hcol_hat, hlen_ww'.trans hlen_w'hat,
      fun m hm1 hm2 => Nat.le_trans (hpt_w'hat m (by omega) hm2) (hpt_ww' m hm1 (by omega)),
      by omega⟩

/-- Deterministic separation for Cases 1 and 2a:
    if `w_x ≠ w_y` share `w_hat` with identical `collapse` and length dominance `≤ t`,
    then `Phi l t N Q H w_x ≠ Phi l t N Q H w_y` for EVERY prime `Q > (nthPrime N) ^ t`. -/
theorem phi_ne_of_length_dominance {q : Nat} (l t N Q : Nat) (ht : t + 2 ≤ l) (ht1 : 1 ≤ t)
    (hQ_prime : IsPrime Q) (hQ_gt : (nthPrime N) ^ t < Q) (H : Word q → Nat)
    (w_x w_y w_hat : Word q) (hne : w_x ≠ w_y)
    (hx_len : w_x.length = N) (hy_len : w_y.length = N)
    (hcol_x : collapse l t w_x = collapse l t w_hat)
    (hcol_y : collapse l t w_y = collapse l t w_hat)
    (hpt_x : ∀ m (hm1 : m < (patternLengths l t w_x).length) (hm2 : m < (patternLengths l t w_hat).length),
      (patternLengths l t w_hat)[m]'hm2 ≤ (patternLengths l t w_x)[m]'hm1)
    (hpt_y : ∀ m (hm1 : m < (patternLengths l t w_y).length) (hm2 : m < (patternLengths l t w_hat).length),
      (patternLengths l t w_hat)[m]'hm2 ≤ (patternLengths l t w_y)[m]'hm1)
    (hsum_x : (List.zipWith (· - ·) (patternLengths l t w_x) (patternLengths l t w_hat)).sum ≤ t)
    (hsum_y : (List.zipWith (· - ·) (patternLengths l t w_y) (patternLengths l t w_hat)).sum ≤ t) :
    Phi l t N Q H w_x ≠ Phi l t N Q H w_y := by
  intro hphi
  unfold Phi at hphi
  have hcol_xy : collapse l t w_x = collapse l t w_y := hcol_x.trans hcol_y.symm
  rw [hcol_xy] at hphi
  have hmod : primePowProd (firstPrimes N) (patternLengths l t w_x) % Q =
      primePowProd (firstPrimes N) (patternLengths l t w_y) % Q :=
    mod_eq_of_add_mod_eq hQ_prime.pos hphi
  let Lx := patternLengths l t w_x
  let Ly := patternLengths l t w_y
  let Lh := patternLengths l t w_hat
  have hlen_x : Lx.length = Lh.length := by
    have h1 := patternLengths_collapse_length l t w_x ht
    have h2 := patternLengths_collapse_length l t w_hat ht
    rw [hcol_x] at h1; dsimp only [Lx, Lh]; omega
  have hlen_y : Ly.length = Lh.length := by
    have h1 := patternLengths_collapse_length l t w_y ht
    have h2 := patternLengths_collapse_length l t w_hat ht
    rw [hcol_y] at h1; dsimp only [Ly, Lh]; omega
  have hM_le : Lh.length ≤ N := by
    have := patternLengths_length_le_word_length l t w_x ht
    dsimp only [Lx] at hlen_x; omega
  let psM := (firstPrimes N).take Lh.length
  have hpsM_len : psM.length = Lh.length := by simp [psM, firstPrimes_length, hM_le]
  let alpha := List.zipWith (· - ·) Lx Lh
  let beta := List.zipWith (· - ·) Ly Lh
  have halpha_len : alpha.length = Lh.length := by simp [alpha, hlen_x]
  have hbeta_len : beta.length = Lh.length := by simp [beta, hlen_y]
  have hLx_eq : Lx = List.zipWith (· + ·) Lh alpha := by
    apply List.ext_getElem (by simp [alpha, hlen_x])
    intro m hm1 hm2
    simp only [List.getElem_zipWith, alpha]
    have := hpt_x m (by dsimp only [Lx] at hm1; exact hm1) (by dsimp only [Lx, Lh] at hm1 hlen_x; omega)
    dsimp only [Lx, Lh]; omega
  have hLy_eq : Ly = List.zipWith (· + ·) Lh beta := by
    apply List.ext_getElem (by simp [beta, hlen_y])
    intro m hm1 hm2
    simp only [List.getElem_zipWith, beta]
    have := hpt_y m (by dsimp only [Ly] at hm1; exact hm1) (by dsimp only [Ly, Lh] at hm1 hlen_y; omega)
    dsimp only [Ly, Lh]; omega
  have hprod_x : primePowProd (firstPrimes N) Lx =
      primePowProd psM Lh * primePowProd psM alpha := by
    rw [primePowProd_take (by rw [firstPrimes_length]; omega)]
    have : (firstPrimes N).take Lx.length = psM := by simp [psM, hlen_x]
    rw [this, hLx_eq, primePowProd_zipWith_add hpsM_len.symm (by rw [halpha_len, hpsM_len])]
  have hprod_y : primePowProd (firstPrimes N) Ly =
      primePowProd psM Lh * primePowProd psM beta := by
    rw [primePowProd_take (by rw [firstPrimes_length]; omega)]
    have : (firstPrimes N).take Ly.length = psM := by simp [psM, hlen_y]
    rw [this, hLy_eq, primePowProd_zipWith_add hpsM_len.symm (by rw [hbeta_len, hpsM_len])]
  rw [hprod_x, hprod_y] at hmod
  have hpsM_prime : ∀ p ∈ psM, IsPrime p := fun p hp =>
    firstPrimes_isPrime N p (List.mem_of_mem_take hp)
  have hQ_not_in : Q ∉ psM := by
    intro hmem
    have hlt := firstPrimes_lt_nthPrime N Q (List.mem_of_mem_take hmem)
    have hpow : nthPrime N ≤ (nthPrime N) ^ t := by
      calc nthPrime N = (nthPrime N) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (nthPrime N) ^ t := Nat.pow_le_pow_right (isPrime_nthPrime N).pos ht1
    omega
  have hcop : Nat.Coprime Q (primePowProd psM Lh) :=
    coprime_primePowProd hQ_prime hpsM_prime hQ_not_in
  have hmod_ab : primePowProd psM alpha % Q = primePowProd psM beta % Q :=
    mod_eq_of_mul_mod_eq hQ_prime.pos hcop hmod
  have hpsM_le : ∀ p ∈ psM, p ≤ nthPrime N := fun p hp =>
    Nat.le_of_lt (firstPrimes_lt_nthPrime N p (List.mem_of_mem_take hp))
  have ha_lt : primePowProd psM alpha < Q := by
    have h1 : primePowProd psM alpha ≤ (nthPrime N) ^ alpha.sum :=
      primePowProd_le_pow_sum hpsM_le (by rw [halpha_len, hpsM_len]; exact Nat.le_refl _)
    have h2 : (nthPrime N) ^ alpha.sum ≤ (nthPrime N) ^ t :=
      Nat.pow_le_pow_right (isPrime_nthPrime N).pos hsum_x
    omega
  have hb_lt : primePowProd psM beta < Q := by
    have h1 : primePowProd psM beta ≤ (nthPrime N) ^ beta.sum :=
      primePowProd_le_pow_sum hpsM_le (by rw [hbeta_len, hpsM_len]; exact Nat.le_refl _)
    have h2 : (nthPrime N) ^ beta.sum ≤ (nthPrime N) ^ t :=
      Nat.pow_le_pow_right (isPrime_nthPrime N).pos hsum_y
    omega
  rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod_ab
  have hpsM_nodup : psM.Nodup := (firstPrimes_nodup N).take
  have hab_eq : alpha = beta :=
    primePowProd_inj hpsM_nodup hpsM_prime (by rw [halpha_len, hpsM_len])
      (by rw [hbeta_len, hpsM_len]) hmod_ab
  have hL_eq : Lx = Ly := by rw [hLx_eq, hLy_eq, hab_eq]
  exact hne (collapse_injective l t ht w_x w_y hcol_xy hL_eq)

/-- Deterministic separation for Cases 1, 2a, and 2b:
    if `x ≠ y` share `R'` and at least one of `w_x → R'`, `w_y → R'` is `TrajectoryAllGood`,
    then `Psi l t N Q H u v x ≠ Psi l t N Q H u v y` for EVERY prime `Q > (nthPrime N) ^ t`
    and EVERY function `H`! -/
theorem psi_ne_of_not_both_bad {q : Nat} (l t n Q : Nat)
    (hq : 2 ≤ q) (ht : t + 2 ≤ l) (ht1 : 1 ≤ t)
    (hQ_prime : IsPrime Q) (hQ_gt : (nthPrime (n + 2 * l)) ^ t < Q)
    (H : Word q → Nat) (u v x y : Word q)
    (hu : u.length = l) (hv : v.length = l) (hx : x.length = n) (hy : y.length = n)
    (hne : x ≠ y) (R' : List (Word q))
    (hchx : InDelChannel l t (u ++ x ++ v) R')
    (hchy : InDelChannel l t (u ++ y ++ v) R')
    (hnot_both : TrajectoryAllGood l t u v x R' ∨ TrajectoryAllGood l t u v y R') :
    Psi l t (n + 2 * l) Q H u v x ≠ Psi l t (n + 2 * l) Q H u v y := by
  let w_x := u ++ x ++ v
  let w_y := u ++ y ++ v
  let w_hat := bridgedReconstruct l u v R'
  have hwx_ne_wy : w_x ≠ w_y := by
    intro heq
    apply hne
    have h1 : u ++ (x ++ v) = u ++ (y ++ v) := by simpa [w_x, w_y, List.append_assoc] using heq
    have h2 : x ++ v = y ++ v := List.append_cancel_left h1
    exact List.append_cancel_right h2
  have hwx_len : w_x.length = n + 2 * l := by simp [w_x, hu, hv, hx]; omega
  have hwy_len : w_y.length = n + 2 * l := by simp [w_y, hu, hv, hy]; omega
  -- Helper for the asymmetric case: `w_y` is all-good, `w_x` is arbitrary.
  have h_one_good : ∀ (a b : Word q),
      a.length = n → b.length = n → a ≠ b →
      InDelChannel l t (u ++ a ++ v) R' →
      InDelChannel l t (u ++ b ++ v) R' →
      TrajectoryAllGood l t u v b R' →
      Psi l t (n + 2 * l) Q H u v a ≠ Psi l t (n + 2 * l) Q H u v b := by
    intro a b ha hb hab hcha hchb hgoodb
    let wa := u ++ a ++ v
    let wb := u ++ b ++ v
    have hwa_ne_wb : wa ≠ wb := by
      intro heq; apply hab
      have h1 : u ++ (a ++ v) = u ++ (b ++ v) := by simpa [wa, wb, List.append_assoc] using heq
      exact List.append_cancel_right (List.append_cancel_left h1)
    have hwa_len : wa.length = n + 2 * l := by simp [wa, hu, hv, ha]; omega
    have hwb_len : wb.length = n + 2 * l := by simp [wb, hu, hv, hb]; omega
    rcases allGood_implies_goodTrajectory l t ht u v b hu hv R' hchb hgoodb with
      ⟨htrajb, hlenb, hvis_le⟩
    rcases good_trajectory_invariance l t ht htrajb with
      ⟨hcol_b, _, _, _, _, hpt_b, hsum_b⟩
    rcases inDelChannel_dichotomy l t u v a R' hcha with hgooda | hbada
    · -- Case 1: Both good
      rcases allGood_implies_goodTrajectory l t ht u v a hu hv R' hcha hgooda with
        ⟨htraja, hlena, _⟩
      rcases good_trajectory_invariance l t ht htraja with
        ⟨hcol_a, _, _, _, _, hpt_a, hsum_a⟩
      intro hpsi
      have hphi : Phi l t (n + 2 * l) Q H wa = Phi l t (n + 2 * l) Q H wb :=
        congrArg Prod.snd hpsi
      exact phi_ne_of_length_dominance l t (n + 2 * l) Q ht ht1 hQ_prime hQ_gt H
        wa wb w_hat hwa_ne_wb hwa_len hwb_len hcol_a hcol_b hpt_a hpt_b
        (by dsimp only [wa, w_hat]; omega) (by dsimp only [wb, w_hat]; omega) hphi
    · -- Case 2: `a` has a bad burst, `b` is all-good
      rcases hasBad_implies_good_then_bad l t ht u v a hu hv R' hcha hbada with
        ⟨wa', a', m1, delta, sigma1, htraja', hdel_le, hm1_gap, hm1_del, hsig_mem, hbd', hper', hsh', hlena⟩
      have hsig_le : sigma1 ≤ d0 t := hvis_le sigma1 hsig_mem
      have hm1_gap' : l - 1 - d0 t ≤ m1 := by omega
      by_cases hcol_eq : collapse l t wa' = collapse l t w_hat
      · -- Case 2a: Collapse-preserving bad burst
        rcases collapse_preserving_length_dominates l t ht wa wa' w_hat a' m1 delta
          htraja' hdel_le hm1_gap' hm1_del hbd' hper' hsh' hcol_eq hlena with
          ⟨hcol_a, _, hpt_a, hsum_a⟩
        intro hpsi
        have hphi : Phi l t (n + 2 * l) Q H wa = Phi l t (n + 2 * l) Q H wb :=
          congrArg Prod.snd hpsi
        exact phi_ne_of_length_dominance l t (n + 2 * l) Q ht ht1 hQ_prime hQ_gt H
          wa wb w_hat hwa_ne_wb hwa_len hwb_len hcol_a hcol_b hpt_a hpt_b hsum_a
          (by dsimp only [wb, w_hat]; omega) hphi
      · -- Case 2b: Collapse-changing bad burst → separated by `crcICode`
        rcases good_trajectory_invariance l t ht htraja' with ⟨hcol_aa', _⟩
        rcases bad_burst_localized_collapse l t wa' ht a' delta hdel_le (by omega) with
          ⟨P, U, V, S, hc1, hc2, hU, hV⟩
        rw [hsh'] at hc2
        have hne_col : P ++ U ++ S ≠ P ++ V ++ S := by
          rw [← hc1, ← hc2]; exact hcol_eq
        have hcrc_ne := crcICode_ne_of_local_edit hq (by omega) hU hV hne_col
        rw [← hc1, ← hc2, ← hcol_aa', ← hcol_b] at hcrc_ne
        intro hpsi
        exact hcrc_ne (congrArg Prod.fst hpsi)
  rcases hnot_both with hgx | hgy
  · intro hpsi
    exact h_one_good y x hy hx hne.symm hchy hchx hgx hpsi.symm
  · exact h_one_good x y hx hy hne hchx hchy hgy

end LRead
