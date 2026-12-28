import UnaryPinwheelScheduling.ShortClockRigidity
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit unary encoding and deterministic PSPACE membership core

The following definitions give the encoding and finite graph characterization.

* Binary words `Word := List Bool` (`true` = `1`, `false` = `0`).
* Explicit unary encoding `encodeUnary [a₁, ..., aₖ] = concat (1^{aᵢ} 0)`.
* Exact strict decoder `decodeUnary` accepting only nonempty lists of positive
  deadlines encoded as complete nonempty `1`-runs terminated by `0`.
* Exact round-trip theorems `decodeUnary_encodeUnary` and `encodeUnary_decodeUnary`.
* Target predicate `PW (v : Word)` preserving explicit unary list and bi-infinite
  pinwheel semantics over `ℤ`.
* Age-vector transition graph `AgeSpace a = ∀ i : Fin k, Fin (a i)` and directed edge
  `ageEdge a α β i`: `β i = 0` and `∀ j ≠ i, β j = α j + 1` (no wrapping).
* Exact equivalences:
  - `pinwheel_iff_bilateral_age_walk`
  - `pinwheel_iff_positive_closed_walk` (periodic witness!)
  - `pinwheel_iff_exact_pow2_walk` (length `2^n` walk for `n = |v|`, via `∏ aᵢ ≤ 2^|v|`)
  - Savitch midpoint doubling relation `savitchReach a h α β ↔ HasWalk a (2^h) α β`.
-/

namespace UnaryPinwheel

/-! ## Binary words and explicit unary encoding -/

abbrev Word := List Bool

/-- Encode a single positive deadline `d` as `1^d 0`. -/
def encodeOne (d : ℕ) : Word :=
  List.replicate d true ++ [false]

/-- Encode an explicit list of deadlines `[a₁, ..., aₖ]` as `1^{a₁}0 1^{a₂}0 ... 1^{aₖ}0`. -/
def encodeUnary (a : List ℕ) : Word :=
  a.flatMap encodeOne

/-- Helper decoder tracking the current run length of `true`s. -/
def decodeUnaryAux (run : ℕ) : Word → Option (List ℕ)
  | [] => if run = 0 then some [] else none
  | true :: rest => decodeUnaryAux (run + 1) rest
  | false :: rest =>
      if run = 0 then none
      else (decodeUnaryAux 0 rest).map (run :: ·)

/-- Strict decoder: accepts only nonempty lists of positive deadlines encoded as
    complete runs `1^{aᵢ} 0`. -/
def decodeUnary (v : Word) : Option (List ℕ) :=
  match decodeUnaryAux 0 v with
  | some (x :: xs) => some (x :: xs)
  | _ => none

lemma decodeUnaryAux_append_encodeOne (d : ℕ) (hd : 0 < d) (rest : Word) (run : ℕ) :
    decodeUnaryAux run (List.replicate d true ++ false :: rest) =
      (decodeUnaryAux 0 rest).map ((run + d) :: ·) := by
  induction d generalizing run with
  | zero => omega
  | succ d ih =>
      cases d with
      | zero =>
          simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
            decodeUnaryAux]
          have hne : run + 1 ≠ 0 := by omega
          exact ite_eq_right hne
      | succ d' =>
          rw [List.replicate_succ, List.cons_append]
          change decodeUnaryAux (run + 1) (List.replicate (d' + 1) true ++ false :: rest) = _
          rw [ih (by omega) (run + 1)]
          have hadd : run + 1 + (d' + 1) = run + (d' + 1 + 1) := by omega
          rw [hadd]

lemma decodeUnaryAux_encodeUnary (a : List ℕ) (hpos : ∀ x ∈ a, 0 < x) :
    decodeUnaryAux 0 (encodeUnary a) = some a := by
  induction a with
  | nil => simp [encodeUnary, decodeUnaryAux]
  | cons d ds ih =>
      have hd : 0 < d := hpos d (List.mem_cons_self ..)
      have hds : ∀ x ∈ ds, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem d hx)
      change decodeUnaryAux 0 (List.replicate d true ++ [false] ++ encodeUnary ds) = some (d :: ds)
      rw [List.append_assoc, List.singleton_append]
      rw [decodeUnaryAux_append_encodeOne d hd (encodeUnary ds) 0, zero_add, ih hds]
      rfl

/-- Round-trip: decoding an encoded nonempty list of positive deadlines recovers it exactly. -/
theorem decodeUnary_encodeUnary (a : List ℕ) (hne : a ≠ []) (hpos : ∀ x ∈ a, 0 < x) :
    decodeUnary (encodeUnary a) = some a := by
  unfold decodeUnary
  rw [decodeUnaryAux_encodeUnary a hpos]
  cases a with
  | nil => exact (hne rfl).elim
  | cons x xs => rfl

lemma decodeUnaryAux_sound (v : Word) (run : ℕ) (a : List ℕ)
    (h : decodeUnaryAux run v = some a) :
    (∀ x ∈ a, 0 < x) ∧ (if run = 0 then encodeUnary a = v
      else List.replicate run true ++ v = encodeUnary a) := by
  induction v generalizing run a with
  | nil =>
      unfold decodeUnaryAux at h
      split_ifs at h with hr
      · cases h; simp [encodeUnary, hr]
  | cons b rest ih =>
      cases b with
      | true =>
          change decodeUnaryAux (run + 1) rest = some a at h
          obtain ⟨hpos, heq⟩ := ih (run + 1) a h
          have hne : run + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceIte] at heq
          refine ⟨hpos, ?_⟩
          split_ifs with hr
          · subst hr; simpa [List.replicate_one] using heq.symm
          · rw [← heq, List.replicate_succ', List.append_assoc, List.singleton_append]
      | false =>
          unfold decodeUnaryAux at h
          split_ifs at h with hr
          cases hd : decodeUnaryAux 0 rest with
          | none => simp [hd] at h
          | some ds =>
              simp [hd] at h
              subst h
              obtain ⟨hpos_ds, heq_ds⟩ := ih 0 ds hd
              simp only [↓reduceIte] at heq_ds
              refine ⟨fun x hx => ?_, ?_⟩
              · rcases List.mem_cons.mp hx with rfl | hmem
                · omega
                · exact hpos_ds x hmem
              · simp only [hr, ↓reduceIte, encodeUnary, List.flatMap_cons, encodeOne]
                change List.replicate run true ++ (false :: rest) =
                  (List.replicate run true ++ [false]) ++ encodeUnary ds
                rw [List.append_assoc, List.singleton_append, heq_ds]

/-- Exact soundness of `decodeUnary`: any accepted word parses as a nonempty positive list
    whose unary encoding equals the original word. -/
theorem decodeUnary_sound (v : Word) (a : List ℕ) (h : decodeUnary v = some a) :
    a ≠ [] ∧ (∀ x ∈ a, 0 < x) ∧ encodeUnary a = v := by
  unfold decodeUnary at h
  cases hd : decodeUnaryAux 0 v with
  | none => simp [hd] at h
  | some xs =>
      cases xs with
      | nil => simp [hd] at h
      | cons y ys =>
          simp [hd] at h
          subst h
          obtain ⟨hpos, heq⟩ := decodeUnaryAux_sound v 0 (y :: ys) hd
          simp only [↓reduceIte] at heq
          exact ⟨List.cons_ne_nil y ys, hpos, heq⟩

/-- Length of the explicit unary encoding is `∑ i, (a i + 1)`. -/
lemma length_encodeUnary (a : List ℕ) :
    (encodeUnary a).length = (a.map (· + 1)).sum := by
  induction a with
  | nil => simp [encodeUnary]
  | cons d ds ih =>
      simp only [encodeUnary, List.flatMap_cons, List.length_append, encodeOne,
        List.length_replicate, List.length_singleton, List.map_cons, List.sum_cons]
      change d + 1 + (encodeUnary ds).length = d + 1 + (ds.map (· + 1)).sum
      rw [ih]

/-- Target language `PW(v)` on binary words. -/
def PW (v : Word) : Prop :=
  ∃ a : List ℕ, decodeUnary v = some a ∧
    ∃ S : ℤ → Fin a.length, PinwheelSchedule (fun i : Fin a.length => a.get i) S

/-! ## Age-vector transition graph and exact path characterizations -/

section AgeGraph

variable {k : ℕ} (d : Fin k → ℕ)

/-- Vertices of the age graph: `α i < d i` is the age of agent `i` just BEFORE slot `t`
    (age `0` means `i` was visited at `t - 1`). -/
abbrev AgeSpace := ∀ i : Fin k, Fin (d i)

/-- Directed edge labelled by agent `i`: reset `i` to `0`, increment every `j ≠ i` by `1`
    without wrapping. -/
def ageEdgeLabel (α β : AgeSpace d) (i : Fin k) : Prop :=
  (β i).val = 0 ∧ ∀ j : Fin k, j ≠ i → (β j).val = (α j).val + 1

/-- Unlabelled directed edge `α → β`. -/
def ageEdge (α β : AgeSpace d) : Prop :=
  ∃ i : Fin k, ageEdgeLabel d α β i

/-- Walk of exact length `L` from `α` to `β` in the age graph. -/
inductive HasWalk : ℕ → AgeSpace d → AgeSpace d → Prop
  | zero (α : AgeSpace d) : HasWalk 0 α α
  | succ {L : ℕ} {α β γ : AgeSpace d} :
      ageEdge d α β → HasWalk L β γ → HasWalk (L + 1) α γ

/-- Concatenation of walks adds lengths. -/
lemma hasWalk_trans {L₁ L₂ : ℕ} {α β γ : AgeSpace d}
    (h1 : HasWalk d L₁ α β) (h2 : HasWalk d L₂ β γ) :
    HasWalk d (L₁ + L₂) α γ := by
  induction h1 with
  | zero _ => simpa using h2
  | succ hedge _ ih =>
      rw [Nat.succ_add]
      exact HasWalk.succ hedge (ih h2)

/-- Splitting a walk of length `L₁ + L₂` at an intermediate vertex. -/
lemma hasWalk_split {L₁ L₂ : ℕ} {α γ : AgeSpace d}
    (h : HasWalk d (L₁ + L₂) α γ) :
    ∃ β : AgeSpace d, HasWalk d L₁ α β ∧ HasWalk d L₂ β γ := by
  induction L₁ generalizing α with
  | zero => exact ⟨α, HasWalk.zero α, by simpa using h⟩
  | succ L₁ ih =>
      rw [Nat.succ_add] at h
      cases h with
      | succ hedge hrest =>
          obtain ⟨β, h1, h2⟩ := ih hrest
          exact ⟨β, HasWalk.succ hedge h1, h2⟩

/-- Walk of length `L` indexed as a sequence of vertices `f : Fin (L + 1) → AgeSpace d`. -/
lemma hasWalk_iff_seq {L : ℕ} {α β : AgeSpace d} :
    HasWalk d L α β ↔
      ∃ f : Fin (L + 1) → AgeSpace d,
        f ⟨0, by omega⟩ = α ∧
        f ⟨L, by omega⟩ = β ∧
        ∀ j : Fin L, ageEdge d (f ⟨j.val, by omega⟩) (f ⟨j.val + 1, by omega⟩) := by
  constructor
  · intro hw
    induction hw with
    | zero α =>
        exact ⟨fun _ => α, rfl, rfl, fun j => (Nat.not_lt_zero _ j.isLt).elim⟩
    | @succ L α β γ hedge _ ih =>
        obtain ⟨f, h0, hL, hedges⟩ := ih
        let g : Fin (L + 2) → AgeSpace d := fun j =>
          if h : j.val = 0 then α else f ⟨j.val - 1, by omega⟩
        refine ⟨g, by simp [g], ?_, ?_⟩
        · simp only [g, show L + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel]; exact hL
        · intro j
          by_cases hj : j.val = 0
          · simp only [g, hj, ↓reduceDIte, Nat.zero_add, show (1 : ℕ) ≠ 0 by omega, Nat.sub_self]
            rwa [h0]
          · simp only [g, hj, ↓reduceDIte, show j.val + 1 ≠ 0 by omega, Nat.add_sub_cancel]
            have hstep := hedges ⟨j.val - 1, by omega⟩
            have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin (L + 1)) = ⟨j.val, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin] at hstep
            exact hstep
  · rintro ⟨f, h0, hL, hedges⟩
    subst h0; subst hL
    have haux : ∀ n (hn : n ≤ L), HasWalk d n (f ⟨L - n, by omega⟩) (f ⟨L, by omega⟩) := by
      intro n
      induction n with
      | zero => intro _; simpa using HasWalk.zero (f ⟨L, by omega⟩)
      | succ n ih =>
          intro hn
          have hstep := hedges ⟨L - (n + 1), by omega⟩
          have hfin : (⟨L - (n + 1) + 1, by omega⟩ : Fin (L + 1)) = ⟨L - n, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin] at hstep
          exact HasWalk.succ hstep (ih (by omega))
    simpa using haux L le_rfl

/-- Savitch midpoint doubling relation: `savitchReach d h α β ↔ HasWalk d (2^h) α β`. -/
def savitchReach : ℕ → AgeSpace d → AgeSpace d → Prop
  | 0, α, β => ageEdge d α β
  | h + 1, α, β => ∃ γ : AgeSpace d, savitchReach h α γ ∧ savitchReach h γ β

theorem savitchReach_iff_hasWalk (h : ℕ) (α β : AgeSpace d) :
    savitchReach d h α β ↔ HasWalk d (2 ^ h) α β := by
  induction h generalizing α β with
  | zero =>
      simp only [savitchReach, pow_zero]
      constructor
      · intro he; exact HasWalk.succ he (HasWalk.zero β)
      · intro hw; cases hw with
        | succ he hrest => cases hrest; exact he
  | succ h ih =>
      simp only [savitchReach]
      have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; ring
      rw [hpow]
      constructor
      · rintro ⟨γ, h1, h2⟩
        exact hasWalk_trans d ((ih α γ).mp h1) ((ih γ β).mp h2)
      · intro hw
        obtain ⟨γ, h1, h2⟩ := hasWalk_split d hw
        exact ⟨γ, (ih α γ).mpr h1, (ih γ β).mpr h2⟩

/-- **Bilateral walk equivalence**: a bi-infinite pinwheel schedule exists iff there is
    a bi-infinite walk in the age graph. -/
theorem pinwheel_iff_bilateral_age_walk (hd : ∀ i, 1 ≤ d i) :
    (∃ S : ℤ → Fin k, PinwheelSchedule d S) ↔
    (∃ α : ℤ → AgeSpace d, ∀ t : ℤ, ageEdge d (α t) (α (t + 1))) := by
  constructor
  · rintro ⟨S, hS⟩
    -- For each i and t, there is a least r ∈ [0, d i) with S(t - 1 - r) = i.
    have hex : ∀ (t : ℤ) (i : Fin k), ∃ r : ℕ, r < d i ∧ S (t - 1 - r) = i := by
      intro t i
      obtain ⟨t', hlo, hhi, hhit⟩ := hS i (t - d i)
      refine ⟨(t - 1 - t').toNat, by omega, ?_⟩
      have : t - 1 - ↑(t - 1 - t').toNat = t' := by omega
      rwa [this]
    classical
    let α : ℤ → AgeSpace d := fun t i =>
      ⟨Nat.find (hex t i), (Nat.find_spec (hex t i)).1⟩
    refine ⟨α, fun t => ?_⟩
    refine ⟨S t, ?_, ?_⟩
    · -- At t + 1, agent S t was visited at (t + 1) - 1 - 0 = t, so its age is 0.
      change Nat.find (hex (t + 1) (S t)) = 0
      exact Nat.le_antisymm (Nat.find_min' (hex (t + 1) (S t)) ⟨hd (S t), by simp⟩) (Nat.zero_le _)
    · -- For j ≠ S t, the least r with S(t - r) = j is (least r' with S(t - 1 - r') = j) + 1.
      intro j hj
      change Nat.find (hex (t + 1) j) = Nat.find (hex t j) + 1
      have hspec_t := Nat.find_spec (hex t j)
      have hle : Nat.find (hex (t + 1) j) ≤ Nat.find (hex t j) + 1 := by
        have hspec_t1 := Nat.find_spec (hex (t + 1) j)
        by_contra hgt
        push Not at hgt
        have := Nat.find_min (hex (t + 1) j) (by omega : Nat.find (hex t j) + 1 < Nat.find (hex (t + 1) j))
        apply this
        -- Wait: need Nat.find (hex t j) + 1 < d j! We know Nat.find (hex (t + 1) j) < d j!
        exact ⟨by omega, by
          have : t + 1 - 1 - ↑(Nat.find (hex t j) + 1) = t - 1 - ↑(Nat.find (hex t j)) := by omega
          rw [this]; exact hspec_t.2⟩
      have hge : Nat.find (hex t j) + 1 ≤ Nat.find (hex (t + 1) j) := by
        have hspec_t1 := Nat.find_spec (hex (t + 1) j)
        have hne0 : Nat.find (hex (t + 1) j) ≠ 0 := by
          intro h0
          have hhit := hspec_t1.2
          rw [h0] at hhit
          simp only [add_sub_cancel_right, Nat.cast_zero, sub_zero] at hhit
          exact hj (hhit.symm)
        have hpred := Nat.find_min' (hex t j) (m := Nat.find (hex (t + 1) j) - 1) ⟨by omega, by
          have : t - 1 - ↑(Nat.find (hex (t + 1) j) - 1) = t + 1 - 1 - ↑(Nat.find (hex (t + 1) j)) := by omega
          rw [this]; exact hspec_t1.2⟩
        omega
      omega
  · rintro ⟨α, hα⟩
    choose S hS_reset hS_inc using hα
    refine ⟨S, fun i t => ?_⟩
    -- If S misses i on [t, t + d i), then age increases by d i, exceeding d i - 1.
    by_contra hnone
    push Not at hnone
    have hinc_n : ∀ n : ℕ, n ≤ d i → (α (t + n) i).val = (α t i).val + n := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
          intro hn
          have hmiss : i ≠ S (t + n) := by
            intro heq
            exact hnone (t + n) (by omega) (by omega) heq.symm
          have hstep := hS_inc (t + n) i hmiss
          have heq_t : t + ↑(n + 1) = t + ↑n + 1 := by push_cast; ring
          rw [heq_t, hstep, ih (by omega)]
          omega
    have hbad := hinc_n (d i) le_rfl
    have hlt := (α (t + d i) i).isLt
    omega

/-- From any positive-length closed walk in the age graph, extract a periodic bi-infinite
    pinwheel schedule. -/
lemma pinwheel_of_closed_walk (hd : ∀ i, 1 ≤ d i)
    {L : ℕ} (hL : 1 ≤ L) {α₀ : AgeSpace d} (hw : HasWalk d L α₀ α₀) :
    ∃ S : ℤ → Fin k, PinwheelSchedule d S := by
  rw [pinwheel_iff_bilateral_age_walk d hd]
  obtain ⟨f, h0, hL_eq, hedges⟩ := (hasWalk_iff_seq d).mp hw
  have hL_pos : (0 : ℤ) < L := by omega
  let α : ℤ → AgeSpace d := fun t =>
    f ⟨(t % (L : ℤ)).toNat, by
      have h0 : 0 ≤ t % (L : ℤ) := Int.emod_nonneg t (by omega)
      have h1 : t % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos t hL_pos
      omega⟩
  refine ⟨α, fun t => ?_⟩
  set r : ℤ := t % (L : ℤ)
  have hr_lo : 0 ≤ r := Int.emod_nonneg t (by omega)
  have hr_hi : r < L := Int.emod_lt_of_pos t hL_pos
  have hstep := hedges ⟨r.toNat, by omega⟩
  change ageEdge d (f ⟨r.toNat, _⟩) (f ⟨((t + 1) % (L : ℤ)).toNat, _⟩)
  by_cases hlast : r.toNat + 1 = L
  · have hmod1 : (t + 1) % (L : ℤ) = 0 := by
      rw [Int.add_emod, show t % (L : ℤ) = r from rfl]
      have : r + 1 = L := by omega
      have h1 : r + 1 % (L : ℤ) = L ∨ (L = 1 ∧ r = 0) := by
        by_cases hL1 : L = 1
        · right; exact ⟨hL1, by omega⟩
        · left; rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact this
      rcases h1 with h1 | ⟨hL1, hr0⟩
      · rw [h1, Int.emod_self]
      · subst hL1; simp
    have hfin1 : (⟨((t + 1) % (L : ℤ)).toNat, by omega⟩ : Fin (L + 1)) = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp only; rw [hmod1]; rfl)
    have hfin2 : (⟨r.toNat + 1, by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext hlast
    rw [hfin1, h0, ← hL_eq, ← hfin2]
    exact hstep
  · have hmod1 : (t + 1) % (L : ℤ) = r + 1 := by
      rw [Int.add_emod, show t % (L : ℤ) = r from rfl,
        Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < L),
        Int.emod_eq_of_lt (by omega) (by omega)]
    have hfin : (⟨((t + 1) % (L : ℤ)).toNat, by omega⟩ : Fin (L + 1)) = ⟨r.toNat + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hfin]
    exact hstep

/-- Every walk of length `≥ |AgeSpace d|` contains a positive-length closed subwalk
    (by the Pigeonhole Principle). -/
lemma closed_walk_of_long_walk {L : ℕ} {α₀ β₀ : AgeSpace d}
    (hL : Fintype.card (AgeSpace d) ≤ L) (hw : HasWalk d L α₀ β₀) :
    ∃ (L' : ℕ) (γ : AgeSpace d), 1 ≤ L' ∧ L' ≤ L ∧ HasWalk d L' γ γ := by
  obtain ⟨f, _, _, hedges⟩ := (hasWalk_iff_seq d).mp hw
  have hlt : Fintype.card (AgeSpace d) < Fintype.card (Fin (L + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨j₁, j₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  wlog hjl : j₁.val < j₂.val generalizing j₁ j₂
  · exact this j₂ j₁ hne.symm hfeq.symm (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hjl) (fun h => hne (Fin.ext h.symm)))
  let L' : ℕ := j₂.val - j₁.val
  have hL'_pos : 1 ≤ L' := by omega
  have hL'_le : L' ≤ L := by omega
  let g : Fin (L' + 1) → AgeSpace d := fun j => f ⟨j₁.val + j.val, by omega⟩
  refine ⟨L', f j₁, hL'_pos, hL'_le, (hasWalk_iff_seq d).mpr ⟨g, ?_, ?_, ?_⟩⟩
  · change f ⟨j₁.val + 0, by omega⟩ = f j₁; simp
  · change f ⟨j₁.val + (j₂.val - j₁.val), by omega⟩ = f j₁
    have hfin : (⟨j₁.val + (j₂.val - j₁.val), by omega⟩ : Fin (L + 1)) = j₂ :=
      Fin.ext (by dsimp only; omega)
    rw [hfin, hfeq]
  · intro j
    have hstep := hedges ⟨j₁.val + j.val, by omega⟩
    have hfin : (⟨j₁.val + j.val + 1, by omega⟩ : Fin (L + 1)) = ⟨j₁.val + (j.val + 1), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hfin] at hstep
    exact hstep

/-- **Exact `2^n`-walk characterization** (basis of the `O((n+1)^2)`-space Savitch decider). -/
theorem pinwheel_iff_exists_savitch (hd : ∀ i, 1 ≤ d i) (n : ℕ)
    (hbound : Fintype.card (AgeSpace d) ≤ 2 ^ n) :
    (∃ S : ℤ → Fin k, PinwheelSchedule d S) ↔
    (∃ α β : AgeSpace d, savitchReach d n α β) := by
  constructor
  · intro hpw
    obtain ⟨α, hα⟩ := (pinwheel_iff_bilateral_age_walk d hd).mp hpw
    refine ⟨α 0, α (2 ^ n : ℤ), (savitchReach_iff_hasWalk d n _ _).mpr ?_⟩
    exact (hasWalk_iff_seq d).mpr ⟨fun j => α j.val, by simp, by simp, fun j => by
      have hstep := hα j.val
      have : (j.val : ℤ) + 1 = ↑(j.val + 1) := by push_cast; ring
      rwa [this] at hstep⟩
  · rintro ⟨α, β, hreach⟩
    have hw := (savitchReach_iff_hasWalk d n α β).mp hreach
    obtain ⟨L', γ, hL'_pos, _, hclosed⟩ := closed_walk_of_long_walk d hbound hw
    exact pinwheel_of_closed_walk d hd hL'_pos hclosed

/-- Bound `∏ i, a i ≤ 2^|encodeUnary a|` for any list `a`. -/
lemma card_ageSpace_le_two_pow_encodeLen (a : List ℕ) :
    Fintype.card (AgeSpace (fun i : Fin a.length => a.get i)) ≤ 2 ^ (encodeUnary a).length := by
  rw [Fintype.card_pi, length_encodeUnary]
  simp only [Fintype.card_fin]
  have haux : ∀ n : ℕ, n ≤ 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
        have h1 : 1 ≤ 2 ^ (n + 1) := Nat.two_pow_pos (n + 1)
        have hpow : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ]; ring
        omega
  calc ∏ i : Fin a.length, a.get i
      ≤ ∏ i : Fin a.length, 2 ^ (a.get i + 1) :=
          Finset.prod_le_prod (fun i _ => haux (a.get i))
    _ = 2 ^ (∑ i : Fin a.length, (a.get i + 1)) := (Finset.prod_pow_eq_pow_sum ..)
    _ = 2 ^ (a.map (· + 1)).sum := by
          congr 1
          induction a with
          | nil => simp
          | cons d ds ih =>
              rw [List.map_cons, List.sum_cons, ← ih]
              change ∑ i : Fin (ds.length + 1), ((d :: ds).get i + 1) =
                (d + 1) + ∑ i : Fin ds.length, (ds.get i + 1)
              rw [Fin.sum_univ_succ]
              simp

/-- **Periodic witness corollary**: every feasible explicit unary pinwheel word has a
    periodic witness (in the age graph, a positive-length closed walk of length `≤ 2^|v|`). -/
theorem exists_closed_walk_iff_PW (v : Word) (a : List ℕ) (hdec : decodeUnary v = some a) :
    PW v ↔ ∃ (L : ℕ) (γ : AgeSpace (fun i : Fin a.length => a.get i)),
      1 ≤ L ∧ L ≤ 2 ^ v.length ∧ HasWalk (fun i : Fin a.length => a.get i) L γ γ := by
  obtain ⟨_, hpos, henc⟩ := decodeUnary_sound v a hdec
  have hd : ∀ i : Fin a.length, 1 ≤ a.get i := fun i => hpos (a.get i) (List.get_mem a i)
  have hbound : Fintype.card (AgeSpace (fun i : Fin a.length => a.get i)) ≤ 2 ^ v.length := by
    rw [← henc]; exact card_ageSpace_le_two_pow_encodeLen a
  constructor
  · rintro ⟨a', hdec', hpw⟩
    have ha_eq : a' = a := Option.some.inj (hdec'.symm.trans hdec)
    subst ha_eq
    obtain ⟨α, β, hreach⟩ := (pinwheel_iff_exists_savitch _ hd v.length hbound).mp hpw
    have hw := (savitchReach_iff_hasWalk _ v.length α β).mp hreach
    exact closed_walk_of_long_walk _ hbound hw
  · rintro ⟨L, γ, hL, _, hw⟩
    exact ⟨a, hdec, pinwheel_of_closed_walk _ hd hL hw⟩

end AgeGraph

end UnaryPinwheel

#print axioms UnaryPinwheel.decodeUnary_encodeUnary
#print axioms UnaryPinwheel.decodeUnary_sound
#print axioms UnaryPinwheel.savitchReach_iff_hasWalk
#print axioms UnaryPinwheel.pinwheel_iff_bilateral_age_walk
#print axioms UnaryPinwheel.pinwheel_iff_exists_savitch
#print axioms UnaryPinwheel.exists_closed_walk_iff_PW
