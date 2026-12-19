/-
  ChainResilience.lean
  Complete machine-checked proof of Conjecture 7.4 of Amarilli, Gatterbauer,
  Makhija, Monet, and Munoz (PODS 2025; arXiv:2412.09411 v4):

  "For every finite alphabet Sigma and every infix-free chain language L over
   Sigma (Definition 7.1) whose endpoint graph (Definition 7.2) is not
   bipartite, Res_set(L) is NP-hard in data complexity."

  Self-contained in pure Lean 4 (zero external dependencies, zero custom axioms).
-/

namespace ChainResilience

/-! ## Section 0: Small Pure-Lean Helpers -/

/-- Well-ordering principle on `Nat` (pure Lean 4, no Mathlib). -/
theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m < n, ¬ P m := by
  have aux : ∀ n, P n → ∃ k, P k ∧ ∀ m < k, ¬ P m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      cases Classical.em (∃ m < n, P m) with
      | inl hlt =>
        rcases hlt with ⟨m, hmn, hm⟩
        exact ih m hmn hm
      | inr hno =>
        exact ⟨n, hn, fun m hmn hm => hno ⟨m, hmn, hm⟩⟩
  rcases h with ⟨n, hn⟩
  exact aux n hn

/-- Nonempty list decomposes as `init ++ [last]`. -/
theorem list_eq_append_singleton {α : Type} :
    ∀ l : List α, l ≠ [] → ∃ init : List α, ∃ last : α, l = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ => by
    rcases list_eq_append_singleton (y :: rest) (by simp) with ⟨init, last, heq⟩
    exact ⟨x :: init, last, by simp [heq]⟩

/-! ## Section 1: Core Definitions (Amarilli et al., arXiv:2412.09411) -/

/-- `u` is an infix (contiguous sublist) of `v`. -/
def IsInfix {α : Type} (u v : List α) : Prop :=
  ∃ p s : List α, v = p ++ u ++ s

/-- A language `L` is infix-free if no word in `L` is a strict infix of another. -/
def IsInfixFree {α : Type} (L : List α → Prop) : Prop :=
  ∀ u v : List α, L u → L v → IsInfix u v → u = v

/-- Definition 7.1 (Chain language):
    (1) No word in `L` contains a repeated letter (`w.Nodup`).
    (2) For every word `w = a :: (γ ++ [b])` in `L` of length >= 2, no interior
        letter `c ∈ γ` occurs in any other word `w' ∈ L` (`w' ≠ w`). -/
def IsChainLanguage {α : Type} (L : List α → Prop) : Prop :=
  (∀ w : List α, L w → w.Nodup) ∧
  (∀ w : List α, L w → ∀ a b : α, ∀ γ : List α,
    w = a :: (γ ++ [b]) → ∀ c ∈ γ, ∀ w' : List α, L w' → c ∈ w' → w' = w)

/-- Every word of `L` uses only letters from the finite `alphabet`. -/
def OverAlphabet {α : Type} (alphabet : List α) (L : List α → Prop) : Prop :=
  ∀ w : List α, L w → ∀ c ∈ w, c ∈ alphabet

/-- Definition 7.2 (Endpoint graph):
    Undirected adjacency on `α` joining distinct `a, b` iff some word in `L`
    of length >= 2 has endpoints `{a, b}` (in either order). -/
def EndpointAdj {α : Type} (L : List α → Prop) (a b : α) : Prop :=
  a ≠ b ∧ ∃ w : List α, L w ∧ ∃ γ : List α,
    w = a :: (γ ++ [b]) ∨ w = b :: (γ ++ [a])

/-- Bipartiteness of the endpoint graph of `L` over `alphabet`. -/
def IsBipartite {α : Type} (alphabet : List α) (L : List α → Prop) : Prop :=
  ∃ col : α → Bool, ∀ a ∈ alphabet, ∀ b ∈ alphabet,
    EndpointAdj L a b → col a ≠ col b

/-- A directed labeled fact `tail --label--> head` in a graph database. -/
structure Fact (V α : Type) where
  tail : V
  label : α
  head : V
  deriving DecidableEq

/-- A set graph database is a duplicate-free finite list of facts. -/
abbrev Database (V α : Type) := List (Fact V α)

/-- Walk semantics (Section 2): a walk in `D` from `u` to `v` with label `w`
    and underlying list of traversed facts `fs`. -/
inductive IsWalk {V α : Type} (D : Database V α) :
    V → V → List α → List (Fact V α) → Prop where
  | nil (v : V) : IsWalk D v v [] []
  | cons {u v z : V} {a : α} {w : List α} {fs : List (Fact V α)}
      (hf : Fact.mk u a v ∈ D)
      (hrest : IsWalk D v z w fs) :
      IsWalk D u z (a :: w) (Fact.mk u a v :: fs)

/-- Boolean RPQ evaluation `D ⊨ Q_L`: there exists an `L`-walk in `D`. -/
def Satisfies {V α : Type} (D : Database V α) (L : List α → Prop) : Prop :=
  ∃ u v : V, ∃ w : List α, ∃ fs : List (Fact V α), L w ∧ IsWalk D u v w fs

/-- Set-semantics resilience threshold decision problem `Res_set(L, D, k)`:
    there exists a contingency set `S ⊆ D` of cardinality `≤ k` whose removal
    falsifies `Q_L`. -/
def HasResilienceAtMost {V α : Type} [DecidableEq V] [DecidableEq α]
    (L : List α → Prop) (D : Database V α) (k : Nat) : Prop :=
  ∃ S : List (Fact V α),
    S.Nodup ∧ (∀ f ∈ S, f ∈ D) ∧ S.length ≤ k ∧
    ¬ Satisfies (D.filter (fun f => decide (f ∉ S))) L

/-- Definition 4.3 (Pre-gadget):
    A database `D` with two distinct domain elements `t_in ≠ t_out` that never
    occur as heads of facts in `D`, and a label `a : α`. -/
structure PreGadget (V α : Type) where
  D : Database V α
  t_in : V
  t_out : V
  a : α
  nodup : D.Nodup
  distinct : t_in ≠ t_out
  in_no_head : ∀ f ∈ D, f.head ≠ t_in
  out_no_head : ∀ f ∈ D, f.head ≠ t_out

/-- Vertex cover threshold decision problem on a finite undirected graph
    `(n, edges)` (vertices `Fin n`, undirected edges `List (Fin n × Fin n)`). -/
def HasVertexCover (n : Nat) (edges : List (Fin n × Fin n)) (r : Nat) : Prop :=
  ∃ C : List (Fin n), C.Nodup ∧ C.length ≤ r ∧
    ∀ e ∈ edges, e.1 ∈ C ∨ e.2 ∈ C

/-! ## Section 2: Graph Theory — Non-Bipartite ⇒ Chordless Odd Cycle + Directed 2-Path -/

section GraphTheory

variable {α : Type} {alphabet : List α} {L : List α → Prop}

theorem endpointAdj_symm {a b : α} (h : EndpointAdj L a b) : EndpointAdj L b a := by
  rcases h with ⟨hne, w, hLw, γ, h1 | h2⟩
  · exact ⟨hne.symm, w, hLw, γ, Or.inr h1⟩
  · exact ⟨hne.symm, w, hLw, γ, Or.inl h2⟩

theorem endpointAdj_irrefl (a : α) : ¬ EndpointAdj L a a := by
  rintro ⟨hne, _⟩
  exact hne rfl

/-- Parity-tracked walks in `EndpointAdj L`. -/
inductive AdjWalk (L : List α → Prop) : α → α → Nat → Prop where
  | nil (u : α) : AdjWalk L u u 0
  | cons {u v z : α} {n : Nat} (h : EndpointAdj L u v) (hr : AdjWalk L v z n) :
      AdjWalk L u z (n + 1)

theorem adjWalk_trans {u v z : α} {n m : Nat}
    (h1 : AdjWalk L u v n) (h2 : AdjWalk L v z m) : AdjWalk L u z (n + m) := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hedge _ ih =>
    have := AdjWalk.cons hedge (ih h2)
    simpa [Nat.succ_add] using this

theorem adjWalk_symm {u v : α} {n : Nat} (h : AdjWalk L u v n) : AdjWalk L v u n := by
  induction h with
  | nil _ => exact AdjWalk.nil _
  | cons hedge _ ih =>
    exact adjWalk_trans ih (AdjWalk.cons (endpointAdj_symm hedge) (AdjWalk.nil _))

/-- Equivalence closure of a relation (for quotienting connected components). -/
inductive EqvCl {β : Type} (R : β → β → Prop) : β → β → Prop where
  | rel {x y} : R x y → EqvCl R x y
  | refl (x) : EqvCl R x x
  | symm {x y} : EqvCl R x y → EqvCl R y x
  | trans {x y z} : EqvCl R x y → EqvCl R y z → EqvCl R x z

/-- If `EndpointAdj L` is not bipartite on `alphabet`, there is a closed walk of
    odd length in `EndpointAdj L`. -/
theorem exists_odd_closed_walk (hnb : ¬ IsBipartite alphabet L) :
    ∃ u : α, ∃ n : Nat, n % 2 = 1 ∧ AdjWalk L u u n := by
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ u n, n % 2 = 1 → ¬ AdjWalk L u u n := fun u n hodd hw => hno ⟨u, n, hodd, hw⟩
  have hsame : ∀ u v n m, AdjWalk L u v n → AdjWalk L u v m → n % 2 = m % 2 := by
    intro u v n m h1 h2
    have hloop := adjWalk_trans h1 (adjWalk_symm h2)
    cases Classical.em ((n + m) % 2 = 1) with
    | inl hodd => exact absurd hloop (hno' u (n + m) hodd)
    | inr heven => omega
  let Conn (u v : α) : Prop := ∃ n, AdjWalk L u v n
  have hconn_refl : ∀ u, Conn u u := fun u => ⟨0, AdjWalk.nil u⟩
  have hconn_symm : ∀ {u v}, Conn u v → Conn v u := fun ⟨n, h⟩ => ⟨n, adjWalk_symm h⟩
  have hconn_trans : ∀ {u v z}, Conn u v → Conn v z → Conn u z :=
    fun ⟨n, h1⟩ ⟨m, h2⟩ => ⟨n + m, adjWalk_trans h1 h2⟩
  let st : Setoid α := ⟨Conn, ⟨hconn_refl, fun h => hconn_symm h, fun h1 h2 => hconn_trans h1 h2⟩⟩
  let qout : Quotient st → α := fun q => Classical.choose (Quot.exists_rep q)
  have hqout_eq : ∀ q : Quotient st, Quotient.mk st (qout q) = q :=
    fun q => Classical.choose_spec (Quot.exists_rep q)
  let rep' : α → α := fun u => qout (Quotient.mk st u)
  have hrep_conn : ∀ u, Conn (rep' u) u := by
    intro u
    exact Quotient.exact (hqout_eq (Quotient.mk st u))
  have hrep_eq : ∀ {u v}, EndpointAdj L u v → rep' u = rep' v := by
    intro u v h
    have hq : Quotient.mk st u = Quotient.mk st v :=
      Quotient.sound ⟨1, AdjWalk.cons h (AdjWalk.nil _)⟩
    show qout (Quotient.mk st u) = qout (Quotient.mk st v)
    rw [hq]
  let col : α → Bool := fun u => @decide (∃ n, n % 2 = 1 ∧ AdjWalk L (rep' u) u n) (Classical.propDecidable _)
  apply hnb
  refine ⟨col, ?_⟩
  intro a _ b _ hab
  have hr : rep' a = rep' b := hrep_eq hab
  rcases hrep_conn a with ⟨na, hwa⟩
  have hwb : AdjWalk L (rep' b) b (na + 1) := by
    rw [← hr]
    exact adjWalk_trans hwa (AdjWalk.cons hab (AdjWalk.nil _))
  intro hcol
  simp only [col] at hcol
  by_cases hodd : na % 2 = 1
  · have ha_true : @decide (∃ n, n % 2 = 1 ∧ AdjWalk L (rep' a) a n) (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) ⟨na, hodd, hwa⟩
    rw [ha_true] at hcol
    have hb_true : ∃ n, n % 2 = 1 ∧ AdjWalk L (rep' b) b n :=
      @of_decide_eq_true _ (Classical.propDecidable _) hcol.symm
    rcases hb_true with ⟨nb, hnb_odd, hwb'⟩
    have := hsame (rep' b) b (na + 1) nb hwb hwb'
    omega
  · have ha_false : @decide (∃ n, n % 2 = 1 ∧ AdjWalk L (rep' a) a n) (Classical.propDecidable _) = false := by
      apply @decide_eq_false _ (Classical.propDecidable _)
      rintro ⟨na', hna'_odd, hwa'⟩
      have := hsame (rep' a) a na na' hwa hwa'
      omega
    have hb_true : @decide (∃ n, n % 2 = 1 ∧ AdjWalk L (rep' b) b n) (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) ⟨na + 1, by omega, hwb⟩
    rw [ha_false, hb_true] at hcol
    exact Bool.false_ne_true hcol

/-- A closed walk of length `k` as a function `Fin k → α`. -/
def IsClosedWalk (L : List α → Prop) (k : Nat) (c : Fin k → α) : Prop :=
  ∃ hk : 0 < k, ∀ i : Fin k, EndpointAdj L (c i) (c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩)

theorem adjWalk_to_closedWalk {u : α} {k : Nat} (hk : 0 < k) (hw : AdjWalk L u u k) :
    ∃ c : Fin k → α, IsClosedWalk L k c := by
  have aux : ∀ {a b : α} {n : Nat}, AdjWalk L a b n →
      ∃ vs : List α, ∃ hlen : vs.length = n,
        (∀ i (hi : i < n),
          let nxt := if h : i + 1 < n then vs[i + 1]'(by omega) else b
          EndpointAdj L (vs[i]'(by omega)) nxt) ∧
        (∀ (h0 : 0 < n), vs[0]'(by omega) = a) := by
    intro a b n h
    induction h with
    | nil x =>
      exact ⟨[], rfl, fun i hi => by omega, fun h0 => by omega⟩
    | @cons x y z m hxy hrest ih =>
      rcases ih with ⟨vs, hlen, hadj, h0⟩
      refine ⟨x :: vs, by simp [hlen], ?_, fun _ => rfl⟩
      intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        by_cases hm : 0 < m
        · have h1 : 1 < m + 1 := by omega
          simp only [h1, dite_true, List.getElem_cons_succ]
          rw [h0 hm]
          exact hxy
        · have h1 : ¬ (1 < m + 1) := by omega
          simp only [h1, dite_false]
          have hm0 : m = 0 := by omega
          subst hm0
          cases hrest
          exact hxy
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hj : j < m := by omega
        have hstep := hadj j hj
        by_cases hlt : j + 1 < m
        · have hlt' : j + 1 + 1 < m + 1 := by omega
          simp only [hlt', dite_true]
          simpa [hlt] using hstep
        · have hlt' : ¬ (j + 1 + 1 < m + 1) := by omega
          simp only [hlt', dite_false]
          simpa [hlt] using hstep
  rcases aux hw with ⟨vs, hlen, hadj, h0⟩
  refine ⟨fun i => vs[i.1]'(by omega), hk, ?_⟩
  intro i
  have hstep := hadj i.1 i.2
  by_cases hlt : i.1 + 1 < k
  · have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt hlt
    simp only [hmod]
    simpa [hlt] using hstep
  · have heq : i.1 + 1 = k := by omega
    have hmod : (i.1 + 1) % k = 0 := by rw [heq, Nat.mod_self]
    simp only [hmod]
    rw [h0 hk]
    simpa [hlt] using hstep

/-- A chordless odd cycle of length `k = 2m + 1 ≥ 3` in `EndpointAdj L`. -/
structure ChordlessOddCycle (L : List α → Prop) where
  k : Nat
  hk_ge : 3 ≤ k
  hk_odd : k % 2 = 1
  v : Fin k → α
  edge : ∀ i : Fin k, EndpointAdj L (v i) (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)
  inj : ∀ i j : Fin k, v i = v j → i = j
  chordless : ∀ i j : Fin k, EndpointAdj L (v i) (v j) →
    (i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1

/-- Splitting a closed walk at `i < j` with `v i = v j` produces two closed walks
    of lengths `j - i` and `k - (j - i)`. -/
theorem closedWalk_split_eq {k : Nat} {c : Fin k → α} (hc : IsClosedWalk L k c)
    {i j : Fin k} (hij : i.1 < j.1) (heq : c i = c j) :
    (∃ c1 : Fin (j.1 - i.1) → α, IsClosedWalk L (j.1 - i.1) c1) ∧
    (∃ c2 : Fin (k - (j.1 - i.1)) → α, IsClosedWalk L (k - (j.1 - i.1)) c2) := by
  rcases hc with ⟨hk, hedge⟩
  constructor
  · refine ⟨fun t => c ⟨i.1 + t.1, by omega⟩, by omega, ?_⟩
    intro t
    by_cases hlast : t.1 + 1 < j.1 - i.1
    · have hmod1 : (t.1 + 1) % (j.1 - i.1) = t.1 + 1 := Nat.mod_eq_of_lt hlast
      have hmod2 : (i.1 + t.1 + 1) % k = i.1 + (t.1 + 1) := by
        rw [Nat.add_assoc]; exact Nat.mod_eq_of_lt (by omega)
      have h := hedge ⟨i.1 + t.1, by omega⟩
      simp only [hmod1]
      have h' : EndpointAdj L (c ⟨i.1 + t.1, by omega⟩) (c ⟨i.1 + (t.1 + 1), by omega⟩) := by
        simpa [hmod2] using h
      exact h'
    · have ht : t.1 + 1 = j.1 - i.1 := by omega
      have hmod1 : (t.1 + 1) % (j.1 - i.1) = 0 := by rw [ht, Nat.mod_self]
      have hmod2 : (i.1 + t.1 + 1) % k = j.1 := by
        have : i.1 + t.1 + 1 = j.1 := by omega
        rw [this, Nat.mod_eq_of_lt j.2]
      have h := hedge ⟨i.1 + t.1, by omega⟩
      have h' : EndpointAdj L (c ⟨i.1 + t.1, by omega⟩) (c j) := by
        simpa [hmod2] using h
      have hi0 : (⟨i.1 + (t.1 + 1) % (j.1 - i.1), by omega⟩ : Fin k) = i := by
        ext; simp [hmod1]
      dsimp only
      rw [hi0, heq]
      exact h'
  · refine ⟨fun t => c ⟨(j.1 + t.1) % k, Nat.mod_lt _ hk⟩, by omega, ?_⟩
    intro t
    by_cases hlast : t.1 + 1 < k - (j.1 - i.1)
    · have hmod1 : (t.1 + 1) % (k - (j.1 - i.1)) = t.1 + 1 := Nat.mod_eq_of_lt hlast
      have h := hedge ⟨(j.1 + t.1) % k, Nat.mod_lt _ hk⟩
      have hmod2 : ((j.1 + t.1) % k + 1) % k = (j.1 + (t.1 + 1)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      dsimp only
      simp only [hmod1]
      simpa [hmod2] using h
    · have ht : t.1 + 1 = k - (j.1 - i.1) := by omega
      have hmod1 : (t.1 + 1) % (k - (j.1 - i.1)) = 0 := by rw [ht, Nat.mod_self]
      have h := hedge ⟨(j.1 + t.1) % k, Nat.mod_lt _ hk⟩
      have hmod2 : ((j.1 + t.1) % k + 1) % k = i.1 := by
        have hsum : j.1 + t.1 + 1 = k + i.1 := by omega
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum,
            Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
      have h' : EndpointAdj L (c ⟨(j.1 + t.1) % k, Nat.mod_lt _ hk⟩) (c i) := by
        simpa [hmod2] using h
      have hj0 : (⟨(j.1 + (t.1 + 1) % (k - (j.1 - i.1))) % k, Nat.mod_lt _ hk⟩ : Fin k) = j := by
        ext; simp [hmod1, Nat.mod_eq_of_lt j.2]
      dsimp only
      rw [hj0, ← heq]
      exact h'

/-- Splitting a closed walk along a chord `(c i, c j)` with `i < j` produces two
    closed walks of lengths `(j - i) + 1` and `k - (j - i) + 1`. -/
theorem closedWalk_split_chord {k : Nat} {c : Fin k → α} (hc : IsClosedWalk L k c)
    {i j : Fin k} (hij : i.1 < j.1) (hchord : EndpointAdj L (c i) (c j)) :
    (∃ c1 : Fin (j.1 - i.1 + 1) → α, IsClosedWalk L (j.1 - i.1 + 1) c1) ∧
    (∃ c2 : Fin (k - (j.1 - i.1) + 1) → α, IsClosedWalk L (k - (j.1 - i.1) + 1) c2) := by
  rcases hc with ⟨hk, hedge⟩
  constructor
  · refine ⟨fun t => c ⟨i.1 + t.1, by omega⟩, by omega, ?_⟩
    intro t
    by_cases hlast : t.1 + 1 < j.1 - i.1 + 1
    · have hmod1 : (t.1 + 1) % (j.1 - i.1 + 1) = t.1 + 1 := Nat.mod_eq_of_lt hlast
      have hmod2 : (i.1 + t.1 + 1) % k = i.1 + (t.1 + 1) := by
        rw [Nat.add_assoc]; exact Nat.mod_eq_of_lt (by omega)
      have h := hedge ⟨i.1 + t.1, by omega⟩
      simp only [hmod1]
      simpa [hmod2] using h
    · have ht : t.1 = j.1 - i.1 := by omega
      have hmod1 : (t.1 + 1) % (j.1 - i.1 + 1) = 0 := by
        have : t.1 + 1 = j.1 - i.1 + 1 := by omega
        rw [this, Nat.mod_self]
      have hit : (⟨i.1 + t.1, by omega⟩ : Fin k) = j := by apply Fin.ext; dsimp only; omega
      have hi0 : (⟨i.1 + (t.1 + 1) % (j.1 - i.1 + 1), by omega⟩ : Fin k) = i := by
        apply Fin.ext; simp [hmod1]
      dsimp only
      rw [hit, hi0]
      exact endpointAdj_symm hchord
  · refine ⟨fun t => c ⟨(j.1 + t.1) % k, Nat.mod_lt _ hk⟩, by omega, ?_⟩
    intro t
    by_cases hlast : t.1 + 1 < k - (j.1 - i.1) + 1
    · have hmod1 : (t.1 + 1) % (k - (j.1 - i.1) + 1) = t.1 + 1 := Nat.mod_eq_of_lt hlast
      have h := hedge ⟨(j.1 + t.1) % k, Nat.mod_lt _ hk⟩
      have hmod2 : ((j.1 + t.1) % k + 1) % k = (j.1 + (t.1 + 1)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      dsimp only
      simp only [hmod1]
      simpa [hmod2] using h
    · have ht : t.1 = k - (j.1 - i.1) := by omega
      have hmod1 : (t.1 + 1) % (k - (j.1 - i.1) + 1) = 0 := by
        have : t.1 + 1 = k - (j.1 - i.1) + 1 := by omega
        rw [this, Nat.mod_self]
      have hmodt : (j.1 + t.1) % k = i.1 := by
        have : j.1 + t.1 = k + i.1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
      have h1 : (⟨(j.1 + t.1) % k, Nat.mod_lt _ hk⟩ : Fin k) = i := Fin.ext hmodt
      have h2 : (⟨(j.1 + (t.1 + 1) % (k - (j.1 - i.1) + 1)) % k, Nat.mod_lt _ hk⟩ : Fin k) = j := by
        apply Fin.ext; simp [hmod1, Nat.mod_eq_of_lt j.2]
      dsimp only
      rw [h1, h2]
      exact hchord

/-- Every non-bipartite endpoint graph contains a chordless odd cycle. -/
theorem exists_chordless_odd_cycle (hnb : ¬ IsBipartite alphabet L) :
    Nonempty (ChordlessOddCycle L) := by
  have hex : ∃ k : Nat, k % 2 = 1 ∧ ∃ c : Fin k → α, IsClosedWalk L k c := by
    rcases exists_odd_closed_walk hnb with ⟨u, n, hodd, hw⟩
    have hn : 0 < n := by omega
    rcases adjWalk_to_closedWalk hn hw with ⟨c, hc⟩
    exact ⟨n, hodd, c, hc⟩
  rcases exists_min_nat (fun k => k % 2 = 1 ∧ ∃ c : Fin k → α, IsClosedWalk L k c) hex with
    ⟨k, ⟨hk_odd, c, hc⟩, hk_min⟩
  have hk_ge : 3 ≤ k := by
    rcases hc with ⟨hk_pos, hedge⟩
    apply Classical.byContradiction
    intro hlt
    have hk1 : k = 1 := by omega
    subst hk1
    have h0 := hedge ⟨0, by omega⟩
    exact endpointAdj_irrefl (c ⟨0, by omega⟩) (by simpa using h0)
  have hinj : ∀ i j : Fin k, c i = c j → i = j := by
    intro i j heq
    apply Classical.byContradiction
    intro hne
    have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := by
      have : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      omega
    have split_contra : ∀ (a b : Fin k), a.1 < b.1 → c a = c b → False := by
      intro a b hab heq'
      rcases closedWalk_split_eq hc hab heq' with ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩⟩
      by_cases h1 : (b.1 - a.1) % 2 = 1
      · exact hk_min (b.1 - a.1) (by omega) ⟨h1, c1, hc1⟩
      · exact hk_min (k - (b.1 - a.1)) (by omega) ⟨by omega, c2, hc2⟩
    rcases hlt_or with h | h
    · exact split_contra i j h heq
    · exact split_contra j i h heq.symm
  have hchord : ∀ i j : Fin k, EndpointAdj L (c i) (c j) →
      (i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1 := by
    intro i j hadj
    apply Classical.byContradiction
    intro hnot
    have hne : i.1 ≠ j.1 := by
      intro h
      have : i = j := Fin.ext h
      subst this
      exact endpointAdj_irrefl _ hadj
    have chord_contra : ∀ (a b : Fin k), a.1 < b.1 →
        (a.1 + 1) % k ≠ b.1 → (b.1 + 1) % k ≠ a.1 →
        EndpointAdj L (c a) (c b) → False := by
      intro a b hab hna hnb' hadj'
      have hgap1 : 2 ≤ b.1 - a.1 := by
        apply Classical.byContradiction
        intro h
        have : a.1 + 1 = b.1 := by omega
        apply hna
        rw [this, Nat.mod_eq_of_lt b.2]
      have hgap2 : 2 ≤ k - (b.1 - a.1) := by
        apply Classical.byContradiction
        intro h
        have hb1 : b.1 + 1 = k ∧ a.1 = 0 := by omega
        apply hnb'
        rw [hb1.1, hb1.2, Nat.mod_self]
      rcases closedWalk_split_chord hc hab hadj' with ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩⟩
      by_cases h1 : (b.1 - a.1 + 1) % 2 = 1
      · exact hk_min (b.1 - a.1 + 1) (by omega) ⟨h1, c1, hc1⟩
      · exact hk_min (k - (b.1 - a.1) + 1) (by omega) ⟨by omega, c2, hc2⟩
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact chord_contra i j h (fun h1 => hnot (Or.inl h1)) (fun h2 => hnot (Or.inr h2)) hadj
    · exact chord_contra j i h (fun h1 => hnot (Or.inr h1)) (fun h2 => hnot (Or.inl h2))
        (endpointAdj_symm hadj)
  exact ⟨⟨k, hk_ge, hk_odd, c, hc.2, hinj, hchord⟩⟩

/-- Oriented chordless odd cycle with chosen cycle words `w i = p_i :: (γ_i ++ [q_i])`
    such that `w 0` is forward (`v 0 → v 1`) and `w 1` is forward (`v 1 → v 2`). -/
structure OrientedOddCycle (L : List α → Prop) where
  k : Nat
  hk_ge : 3 ≤ k
  hk_odd : k % 2 = 1
  v : Fin k → α
  inj : ∀ i j : Fin k, v i = v j → i = j
  chordless : ∀ i j : Fin k, EndpointAdj L (v i) (v j) →
    (i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1
  dir : Fin k → Bool
  mid : Fin k → List α
  word_mem : ∀ i : Fin k,
    let nxt : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    L (if dir i then v i :: (mid i ++ [v nxt]) else v nxt :: (mid i ++ [v i]))
  dir0 : dir ⟨0, by omega⟩ = true
  dir1 : dir ⟨1, by omega⟩ = true

/-- Helper: cyclic shift of a `ChordlessOddCycle` preserves all properties. -/
private def shiftCycle (C : ChordlessOddCycle L) (s : Nat) : ChordlessOddCycle L where
  k := C.k
  hk_ge := C.hk_ge
  hk_odd := C.hk_odd
  v := fun i => C.v ⟨(i.1 + s) % C.k, Nat.mod_lt _ (by have := C.hk_ge; omega)⟩
  edge := fun i => by
    have hk : 0 < C.k := by have := C.hk_ge; omega
    have h := C.edge ⟨(i.1 + s) % C.k, Nat.mod_lt _ hk⟩
    have hmod : ((i.1 + s) % C.k + 1) % C.k = ((i.1 + 1) % C.k + s) % C.k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod ((i.1 + 1) % C.k) s, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    simpa [hmod] using h
  inj := fun i j heq => by
    have h := C.inj _ _ heq
    have hval : (i.1 + s) % C.k = (j.1 + s) % C.k := congrArg Fin.val h
    have hi := i.2; have hj := j.2; have hk := C.hk_ge
    ext
    have hs := Nat.mod_lt s (by omega : 0 < C.k)
    have h1 : (i.1 + s % C.k) % C.k = (j.1 + s % C.k) % C.k := by
      rw [Nat.add_mod i.1, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod j.1, Nat.mod_mod, ← Nat.add_mod]
      exact hval
    by_cases hia : i.1 + s % C.k < C.k <;> by_cases hja : j.1 + s % C.k < C.k
    · rw [Nat.mod_eq_of_lt hia, Nat.mod_eq_of_lt hja] at h1; omega
    · rw [Nat.mod_eq_of_lt hia] at h1
      have hjb : (j.1 + s % C.k) % C.k = j.1 + s % C.k - C.k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hjb] at h1; omega
    · rw [Nat.mod_eq_of_lt hja] at h1
      have hib : (i.1 + s % C.k) % C.k = i.1 + s % C.k - C.k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hib] at h1; omega
    · have hib : (i.1 + s % C.k) % C.k = i.1 + s % C.k - C.k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hjb : (j.1 + s % C.k) % C.k = j.1 + s % C.k - C.k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hib, hjb] at h1; omega
  chordless := fun i j hadj => by
    have hk : 0 < C.k := by have := C.hk_ge; omega
    have h := C.chordless _ _ hadj
    have cancel : ∀ (a b : Fin C.k), ((a.1 + s) % C.k + 1) % C.k = (b.1 + s) % C.k →
        (a.1 + 1) % C.k = b.1 := by
      intro a b hEq
      have h1 : ((a.1 + 1) % C.k + s) % C.k = (b.1 + s) % C.k := by
        rw [Nat.add_mod ((a.1 + 1) % C.k) s, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod ((a.1 + s) % C.k) 1, Nat.mod_mod, ← Nat.add_mod] at hEq
        have : a.1 + 1 + s = a.1 + s + 1 := by omega
        rw [this]; exact hEq
      have ha1 := Nat.mod_lt (a.1 + 1) hk
      have hb := b.2
      have hs := Nat.mod_lt s hk
      have add_cancel : ∀ x y r : Nat, x < C.k → y < C.k → r < C.k →
          (x + r) % C.k = (y + r) % C.k → x = y := by
        intro x y r hx hy hr hxy
        by_cases hxr : x + r < C.k <;> by_cases hyr : y + r < C.k
        · rw [Nat.mod_eq_of_lt hxr, Nat.mod_eq_of_lt hyr] at hxy; omega
        · rw [Nat.mod_eq_of_lt hxr] at hxy
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxy; omega
        · rw [Nat.mod_eq_of_lt hyr] at hxy
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxy; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxy
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxy; omega
      have h2 : ((a.1 + 1) % C.k + s % C.k) % C.k = (b.1 + s % C.k) % C.k := by
        rw [Nat.add_mod ((a.1 + 1) % C.k) (s % C.k), Nat.add_mod b.1 (s % C.k)]
        rw [Nat.add_mod ((a.1 + 1) % C.k) s, Nat.add_mod b.1 s] at h1
        simpa [Nat.mod_mod] using h1
      exact add_cancel ((a.1 + 1) % C.k) b.1 (s % C.k) ha1 hb hs h2
    rcases h with h1 | h2
    · exact Or.inl (cancel i j h1)
    · exact Or.inr (cancel j i h2)

/-- Helper: reversal of a `ChordlessOddCycle` preserves all properties. -/
private def revCycle (C : ChordlessOddCycle L) : ChordlessOddCycle L where
  k := C.k
  hk_ge := C.hk_ge
  hk_odd := C.hk_odd
  v := fun i => C.v ⟨(C.k - 1 - i.1), by have := C.hk_ge; omega⟩
  edge := fun i => by
    have hk := C.hk_ge
    by_cases hlast : i.1 + 1 < C.k
    · have hmod : (i.1 + 1) % C.k = i.1 + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod]
      have h := C.edge ⟨C.k - 1 - (i.1 + 1), by omega⟩
      have hidx : (C.k - 1 - (i.1 + 1) + 1) % C.k = C.k - 1 - i.1 := by
        have : C.k - 1 - (i.1 + 1) + 1 = C.k - 1 - i.1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      exact endpointAdj_symm (by simpa [hidx] using h)
    · have hi : i.1 = C.k - 1 := by omega
      have hmod : (i.1 + 1) % C.k = 0 := by
        have : i.1 + 1 = C.k := by omega
        rw [this, Nat.mod_self]
      dsimp only
      simp only [hi, Nat.sub_self]
      have hmod' : (C.k - 1 + 1) % C.k = 0 := by
        have : C.k - 1 + 1 = C.k := by omega
        rw [this, Nat.mod_self]
      simp only [hmod', Nat.sub_zero]
      have h := C.edge ⟨C.k - 1, by omega⟩
      have hidx : (C.k - 1 + 1) % C.k = 0 := by
        have : C.k - 1 + 1 = C.k := by omega
        rw [this, Nat.mod_self]
      exact endpointAdj_symm (by simpa [hidx] using h)
  inj := fun i j heq => by
    have h := C.inj _ _ heq
    have hval : C.k - 1 - i.1 = C.k - 1 - j.1 := congrArg Fin.val h
    have hi := i.2; have hj := j.2
    ext; omega
  chordless := fun i j hadj => by
    have h := C.chordless _ _ hadj
    dsimp only at h
    have hi := i.2; have hj := j.2; have hk := C.hk_ge
    rcases h with h1 | h2
    · right
      by_cases hjlast : j.1 + 1 < C.k
      · rw [Nat.mod_eq_of_lt hjlast]
        by_cases hi0 : i.1 = 0
        · rw [hi0, Nat.sub_zero] at h1
          have : (C.k - 1 + 1) % C.k = 0 := by
            have : C.k - 1 + 1 = C.k := by omega
            rw [this, Nat.mod_self]
          rw [this] at h1; omega
        · have hlt : C.k - 1 - i.1 + 1 < C.k := by omega
          rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have hjv : j.1 = C.k - 1 := by omega
        have hmodj : (j.1 + 1) % C.k = 0 := by
          have : j.1 + 1 = C.k := by omega
          rw [this, Nat.mod_self]
        rw [hmodj]
        rw [hjv, Nat.sub_self] at h1
        by_cases hi0 : i.1 = 0
        · exact hi0.symm
        · have hlt : C.k - 1 - i.1 + 1 < C.k := by omega
          rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · left
      by_cases hilast : i.1 + 1 < C.k
      · rw [Nat.mod_eq_of_lt hilast]
        by_cases hj0 : j.1 = 0
        · rw [hj0, Nat.sub_zero] at h2
          have : (C.k - 1 + 1) % C.k = 0 := by
            have : C.k - 1 + 1 = C.k := by omega
            rw [this, Nat.mod_self]
          rw [this] at h2; omega
        · have hlt : C.k - 1 - j.1 + 1 < C.k := by omega
          rw [Nat.mod_eq_of_lt hlt] at h2; omega
      · have hiv : i.1 = C.k - 1 := by omega
        have hmodi : (i.1 + 1) % C.k = 0 := by
          have : i.1 + 1 = C.k := by omega
          rw [this, Nat.mod_self]
        rw [hmodi]
        rw [hiv, Nat.sub_self] at h2
        by_cases hj0 : j.1 = 0
        · exact hj0.symm
        · have hlt : C.k - 1 - j.1 + 1 < C.k := by omega
          rw [Nat.mod_eq_of_lt hlt] at h2; omega

/-- Every non-bipartite endpoint graph admits an `OrientedOddCycle` with `dir 0 = dir 1 = true`. -/
theorem exists_oriented_odd_cycle (hnb : ¬ IsBipartite alphabet L) :
    Nonempty (OrientedOddCycle L) := by
  rcases exists_chordless_odd_cycle hnb with ⟨C⟩
  have hpick : ∀ i : Fin C.k, ∃ d : Bool, ∃ γ : List α,
      let nxt : Fin C.k := ⟨(i.1 + 1) % C.k, Nat.mod_lt _ (by have := C.hk_ge; omega)⟩
      L (if d then C.v i :: (γ ++ [C.v nxt]) else C.v nxt :: (γ ++ [C.v i])) := by
    intro i
    rcases C.edge i with ⟨_, w, hLw, γ, h1 | h2⟩
    · exact ⟨true, γ, by simpa [h1] using hLw⟩
    · exact ⟨false, γ, by simpa [h2] using hLw⟩
  let d0 : Fin C.k → Bool := fun i => Classical.choose (hpick i)
  let γ0 : Fin C.k → List α := fun i => Classical.choose (Classical.choose_spec (hpick i))
  have hw0 : ∀ i : Fin C.k,
      let nxt : Fin C.k := ⟨(i.1 + 1) % C.k, Nat.mod_lt _ (by have := C.hk_ge; omega)⟩
      L (if d0 i then C.v i :: (γ0 i ++ [C.v nxt]) else C.v nxt :: (γ0 i ++ [C.v i])) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hpick i))
  have hsame_dir : ∃ i : Fin C.k,
      d0 i = d0 ⟨(i.1 + 1) % C.k, Nat.mod_lt _ (by have := C.hk_ge; omega)⟩ := by
    apply Classical.byContradiction
    intro hno
    have hno' : ∀ i : Fin C.k,
        d0 i ≠ d0 ⟨(i.1 + 1) % C.k, Nat.mod_lt _ (by have := C.hk_ge; omega)⟩ :=
      fun i heq => hno ⟨i, heq⟩
    have halt : ∀ m (hm : m < C.k),
        d0 ⟨m, hm⟩ = (if m % 2 = 0 then d0 ⟨0, by have := C.hk_ge; omega⟩ else !d0 ⟨0, by have := C.hk_ge; omega⟩) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hne := hno' ⟨m, by omega⟩
        have hmod : (m + 1) % C.k = m + 1 := Nat.mod_eq_of_lt hm
        simp only [hmod] at hne
        rw [hprev] at hne
        cases hb : d0 ⟨0, by have := C.hk_ge; omega⟩ <;>
          cases hc : d0 ⟨m + 1, hm⟩ <;>
          by_cases hm2 : m % 2 = 0 <;> simp_all <;> omega
    have hlast := halt (C.k - 1) (by have := C.hk_ge; omega)
    have hkeven : (C.k - 1) % 2 = 0 := by have := C.hk_odd; have := C.hk_ge; omega
    simp only [hkeven, ite_true] at hlast
    have hne := hno' ⟨C.k - 1, by have := C.hk_ge; omega⟩
    have hmod : (C.k - 1 + 1) % C.k = 0 := by
      have : C.k - 1 + 1 = C.k := by have := C.hk_ge; omega
      rw [this, Nat.mod_self]
    simp only [hmod] at hne
    exact hne hlast
  rcases hsame_dir with ⟨i0, hi0⟩
  cases hd : d0 i0 with
  | true =>
    let C' := shiftCycle C i0.1
    refine ⟨{
      k := C'.k
      hk_ge := C'.hk_ge
      hk_odd := C'.hk_odd
      v := C'.v
      inj := C'.inj
      chordless := C'.chordless
      dir := fun j => d0 ⟨(j.1 + i0.1) % C.k, Nat.mod_lt _ (by have := C.hk_ge; omega)⟩
      mid := fun j => γ0 ⟨(j.1 + i0.1) % C.k, Nat.mod_lt _ (by have := C.hk_ge; omega)⟩
      word_mem := fun j => by
        have hk : 0 < C.k := by have := C.hk_ge; omega
        have h := hw0 ⟨(j.1 + i0.1) % C.k, Nat.mod_lt _ hk⟩
        have hmod : ((j.1 + i0.1) % C.k + 1) % C.k = ((j.1 + 1) % C.k + i0.1) % C.k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_mod ((j.1 + 1) % C.k) i0.1, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        simpa [C', shiftCycle, hmod] using h
      dir0 := by
        simp [Nat.mod_eq_of_lt i0.2, hd]
      dir1 := by
        have h1 : (1 + i0.1) % C.k = (i0.1 + 1) % C.k := by congr 1; omega
        simp only [h1]
        rw [← hi0, hd]
    }⟩
  | false =>
    let C1 := shiftCycle C i0.1
    let C2 := shiftCycle (revCycle C1) (C.k - 3)
    let oldEdge (j : Fin C.k) : Fin C.k :=
      ⟨((C.k - 1 - (j.1 + (C.k - 3)) % C.k) + (C.k - 1) + i0.1) % C.k,
        Nat.mod_lt _ (by have := C.hk_ge; omega)⟩
    have hedge_match : ∀ j : Fin C.k,
        C2.v j = C.v ⟨((oldEdge j).1 + 1) % C.k, Nat.mod_lt _ (by have := C.hk_ge; omega)⟩ ∧
        C2.v ⟨(j.1 + 1) % C.k, Nat.mod_lt _ (by have := C.hk_ge; omega)⟩ = C.v (oldEdge j) := by
      intro j
      have hk := C.hk_ge
      have hpos : 0 < C.k := by omega
      have ha_lt : (j.1 + (C.k - 3)) % C.k < C.k := Nat.mod_lt _ hpos
      constructor
      · simp only [C2, C1, shiftCycle, revCycle, oldEdge]
        congr 1; apply Fin.ext; dsimp only
        rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod]
        have h1 : C.k - 1 - (j.1 + (C.k - 3)) % C.k + (C.k - 1) + i0.1 + 1 =
            (C.k - 1 - (j.1 + (C.k - 3)) % C.k + i0.1) + C.k := by omega
        rw [h1, Nat.add_mod_right]
      · simp only [C2, C1, shiftCycle, revCycle, oldEdge]
        congr 1; apply Fin.ext; dsimp only
        have hnext : ((j.1 + 1) % C.k + (C.k - 3)) % C.k = ((j.1 + (C.k - 3)) % C.k + 1) % C.k := by
          rw [Nat.add_mod ((j.1 + 1) % C.k), Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_mod ((j.1 + (C.k - 3)) % C.k), Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [hnext]
        by_cases hmax : (j.1 + (C.k - 3)) % C.k + 1 < C.k
        · rw [Nat.mod_eq_of_lt hmax]
          have h1 : C.k - 1 - (j.1 + (C.k - 3)) % C.k + (C.k - 1) + i0.1 =
              (C.k - 1 - ((j.1 + (C.k - 3)) % C.k + 1) + i0.1) + C.k := by omega
          rw [h1, Nat.add_mod_right]
        · have heq : (j.1 + (C.k - 3)) % C.k = C.k - 1 := by omega
          rw [heq]
          have h0 : (C.k - 1 + 1) % C.k = 0 := by
            have : C.k - 1 + 1 = C.k := by omega
            rw [this, Nat.mod_self]
          rw [h0, Nat.sub_zero, Nat.sub_self, Nat.zero_add]
    refine ⟨{
      k := C.k
      hk_ge := C.hk_ge
      hk_odd := C.hk_odd
      v := C2.v
      inj := C2.inj
      chordless := C2.chordless
      dir := fun j => !d0 (oldEdge j)
      mid := fun j => γ0 (oldEdge j)
      word_mem := fun j => by
        have hm := hedge_match j
        have h := hw0 (oldEdge j)
        show L (if !d0 (oldEdge j) then C2.v j :: (γ0 (oldEdge j) ++ [C2.v ⟨(j.1 + 1) % C.k, _⟩])
                else C2.v ⟨(j.1 + 1) % C.k, _⟩ :: (γ0 (oldEdge j) ++ [C2.v j]))
        rw [hm.1, hm.2]
        cases hdj : d0 (oldEdge j) <;> simpa [hdj] using h
      dir0 := by
        have hk := C.hk_ge
        have hpos : 0 < C.k := by omega
        have hlt3 : 0 + (C.k - 3) < C.k := by omega
        have hmod1 : (0 + (C.k - 3)) % C.k = C.k - 3 := by
          rw [Nat.mod_eq_of_lt hlt3]; omega
        have hidx : oldEdge ⟨0, hpos⟩ = ⟨(i0.1 + 1) % C.k, Nat.mod_lt _ hpos⟩ := by
          apply Fin.ext
          simp only [oldEdge, hmod1]
          have h1 : C.k - 1 - (C.k - 3) + (C.k - 1) + i0.1 = (i0.1 + 1) + C.k := by omega
          rw [h1, Nat.add_mod_right]
        show !d0 (oldEdge ⟨0, hpos⟩) = true
        rw [hidx, ← hi0, hd]; rfl
      dir1 := by
        have hk := C.hk_ge
        have hlt2 : 1 + (C.k - 3) < C.k := by omega
        have hmod1 : (1 + (C.k - 3)) % C.k = C.k - 2 := by
          rw [Nat.mod_eq_of_lt hlt2]; omega
        have hidx : oldEdge ⟨1, by omega⟩ = i0 := by
          apply Fin.ext
          simp only [oldEdge, hmod1]
          have h1 : C.k - 1 - (C.k - 2) + (C.k - 1) + i0.1 = i0.1 + C.k := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i0.2]
        show !d0 (oldEdge ⟨1, by omega⟩) = true
        rw [hidx, hd]; rfl
    }⟩

/-! ## Section 3: Language Restriction Lemma on `Σ_C` -/

/-- The chosen word `w_i ∈ L` for edge `i` of `C`. -/
def cycleWord (C : OrientedOddCycle L) (i : Fin C.k) : List α :=
  let nxt : Fin C.k := ⟨(i.1 + 1) % C.k, Nat.mod_lt _ (by have := C.hk_ge; omega)⟩
  if C.dir i then C.v i :: (C.mid i ++ [C.v nxt]) else C.v nxt :: (C.mid i ++ [C.v i])

theorem cycleWord_mem (C : OrientedOddCycle L) (i : Fin C.k) : L (cycleWord C i) :=
  C.word_mem i

theorem cycleWord_first_last (C : OrientedOddCycle L) (i : Fin C.k) :
    let nxt : Fin C.k := ⟨(i.1 + 1) % C.k, Nat.mod_lt _ (by have := C.hk_ge; omega)⟩
    ∃ p q : α, cycleWord C i = p :: (C.mid i ++ [q]) ∧
      ((C.dir i = true ∧ p = C.v i ∧ q = C.v nxt) ∨
       (C.dir i = false ∧ p = C.v nxt ∧ q = C.v i)) := by
  cases hd : C.dir i with
  | true => exact ⟨_, _, by simp [cycleWord, hd], Or.inl ⟨rfl, rfl, rfl⟩⟩
  | false => exact ⟨_, _, by simp [cycleWord, hd], Or.inr ⟨rfl, rfl, rfl⟩⟩

/-- Every cycle vertex `C.v i` occurs in `cycleWord C i` and in `cycleWord C (i - 1)`. -/
theorem cycleVertex_in_two_words (C : OrientedOddCycle L) (i : Fin C.k) :
    let prev : Fin C.k := ⟨(i.1 + C.k - 1) % C.k, Nat.mod_lt _ (by have := C.hk_ge; omega)⟩
    C.v i ∈ cycleWord C i ∧ C.v i ∈ cycleWord C prev ∧ cycleWord C i ≠ cycleWord C prev := by
  have hk := C.hk_ge
  let prev : Fin C.k := ⟨(i.1 + C.k - 1) % C.k, Nat.mod_lt _ (by omega)⟩
  have hprev_nxt : (prev.1 + 1) % C.k = i.1 := by
    show ((i.1 + C.k - 1) % C.k + 1) % C.k = i.1
    by_cases hi0 : i.1 = 0
    · simp [hi0, Nat.mod_eq_of_lt (by omega : C.k - 1 < C.k)]
      have : C.k - 1 + 1 = C.k := by omega
      rw [this, Nat.mod_self]
    · have h1 : i.1 + C.k - 1 = (i.1 - 1) + C.k := by omega
      have hlt : i.1 - 1 < C.k := by have := i.2; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have h2 : i.1 - 1 + 1 = i.1 := by omega
      rw [h2, Nat.mod_eq_of_lt i.2]
  have hmem1 : C.v i ∈ cycleWord C i := by
    unfold cycleWord; cases C.dir i <;> simp
  have hmem2 : C.v i ∈ cycleWord C prev := by
    unfold cycleWord
    have : (⟨(prev.1 + 1) % C.k, Nat.mod_lt _ (by omega)⟩ : Fin C.k) = i := Fin.ext hprev_nxt
    rw [this]; cases C.dir prev <;> simp
  refine ⟨hmem1, hmem2, ?_⟩
  intro heq
  have hhead_last : ∀ (p q : α) (γ : List α),
      (p :: (γ ++ [q])).head? = some p ∧ (p :: (γ ++ [q])).getLast? = some q := by
    intro p q γ
    constructor
    · rfl
    · induction γ generalizing p with
      | nil => rfl
      | cons x xs ih => simpa using ih x
  rcases cycleWord_first_last C i with ⟨p1, q1, hw1, h1⟩
  rcases cycleWord_first_last C prev with ⟨p2, q2, hw2, h2⟩
  rw [hw1, hw2] at heq
  have hp : p1 = p2 := by
    have := congrArg List.head? heq
    rw [(hhead_last p1 q1 _).1, (hhead_last p2 q2 _).1] at this
    exact Option.some.inj this
  have hq : q1 = q2 := by
    have := congrArg List.getLast? heq
    rw [(hhead_last p1 q1 _).2, (hhead_last p2 q2 _).2] at this
    exact Option.some.inj this
  have hprev_ne_nxt : prev.1 ≠ (i.1 + 1) % C.k := by
    show (i.1 + C.k - 1) % C.k ≠ (i.1 + 1) % C.k
    by_cases hi0 : i.1 = 0
    · simp [hi0, Nat.mod_eq_of_lt (by omega : C.k - 1 < C.k), Nat.mod_eq_of_lt (by omega : 1 < C.k)]
      omega
    · by_cases hilast : i.1 = C.k - 1
      · have h1' : (C.k - 1 + C.k - 1) % C.k = C.k - 2 := by
          have : C.k - 1 + C.k - 1 = (C.k - 2) + C.k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2' : (C.k - 1 + 1) % C.k = 0 := by
          have : C.k - 1 + 1 = C.k := by omega
          rw [this, Nat.mod_self]
        rw [hilast, h1', h2']; omega
      · have h1' : (i.1 + C.k - 1) % C.k = i.1 - 1 := by
          have : i.1 + C.k - 1 = (i.1 - 1) + C.k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1', Nat.mod_eq_of_lt (by omega)]; omega
  have hi_ne_nxt : i.1 ≠ (i.1 + 1) % C.k := by
    by_cases hilast : i.1 + 1 < C.k
    · rw [Nat.mod_eq_of_lt hilast]; omega
    · have : i.1 + 1 = C.k := by omega
      rw [this, Nat.mod_self]; omega
  have hpn : (⟨(prev.1 + 1) % C.k, Nat.mod_lt _ (by omega)⟩ : Fin C.k) = i := Fin.ext hprev_nxt
  rw [hpn] at h2
  rcases h1 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases h2 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · have := congrArg Fin.val (C.inj _ _ hq); exact hi_ne_nxt this.symm
  · have := congrArg Fin.val (C.inj _ _ hq); exact hprev_ne_nxt this.symm
  · have := congrArg Fin.val (C.inj _ _ hp); exact hprev_ne_nxt this.symm
  · have := congrArg Fin.val (C.inj _ _ hp); exact hi_ne_nxt this.symm

/-- Predicate that a letter `c` belongs to the sub-alphabet `Σ_C` of the cycle words. -/
def InCycleAlphabet (C : OrientedOddCycle L) (c : α) : Prop :=
  (∃ i : Fin C.k, c = C.v i) ∨ (∃ i : Fin C.k, c ∈ C.mid i)

/-- **Language Restriction Lemma**:
    For an infix-free chain language `L`, any word `w ∈ L` using only letters from
    `Σ_C` either:
    (a) equals `cycleWord C i` for some `i` with `C.mid i ≠ []`, OR
    (b) has length 2, `w = [C.v a, C.v b]`, with `{a, b}` an edge of `C`. -/
theorem word_over_cycle_alphabet
    (hif : IsInfixFree L) (hch : IsChainLanguage L) (C : OrientedOddCycle L)
    {w : List α} (hLw : L w) (hsub : ∀ c ∈ w, InCycleAlphabet C c) :
    (∃ i : Fin C.k, C.mid i ≠ [] ∧ w = cycleWord C i) ∨
    (∃ a b : Fin C.k, w = [C.v a, C.v b] ∧
      ((a.1 + 1) % C.k = b.1 ∨ (b.1 + 1) % C.k = a.1)) := by
  have hk := C.hk_ge
  have hne_nil : w ≠ [] := by
    intro hnil
    subst hnil
    have hinf : IsInfix [] (cycleWord C ⟨0, by omega⟩) :=
      ⟨[], cycleWord C ⟨0, by omega⟩, by simp⟩
    have heq := hif [] _ hLw (cycleWord_mem C ⟨0, by omega⟩) hinf
    rcases cycleWord_first_last C ⟨0, by omega⟩ with ⟨p, q, hw, _⟩
    rw [hw] at heq
    simp at heq
  have hlen_ge2 : 2 ≤ w.length := by
    cases w with
    | nil => exact absurd rfl hne_nil
    | cons c rest =>
      cases rest with
      | nil =>
        exfalso
        have hc := hsub c (by simp)
        have hmem_cw : ∃ i : Fin C.k, c ∈ cycleWord C i := by
          rcases hc with ⟨i, rfl⟩ | ⟨i, hmi⟩
          · exact ⟨i, (cycleVertex_in_two_words C i).1⟩
          · refine ⟨i, ?_⟩
            rcases cycleWord_first_last C i with ⟨p, q, hw, _⟩
            rw [hw]; simp [hmi]
        rcases hmem_cw with ⟨i, hci⟩
        rcases List.append_of_mem hci with ⟨p, s, hps⟩
        have hinf : IsInfix [c] (cycleWord C i) := ⟨p, s, by simpa [List.append_assoc] using hps⟩
        have heq := hif [c] (cycleWord C i) hLw (cycleWord_mem C i) hinf
        rcases cycleWord_first_last C i with ⟨a, b, hw, _⟩
        rw [hw] at heq
        have hlen := congrArg List.length heq
        simp at hlen
      | cons d rest' => simp
  have hdecomp : ∃ a b : α, ∃ γ : List α, w = a :: (γ ++ [b]) := by
    cases w with
    | nil => simp at hlen_ge2
    | cons a tl =>
      have htl_ne : tl ≠ [] := by
        intro h; rw [h] at hlen_ge2; simp at hlen_ge2
      rcases list_eq_append_singleton tl htl_ne with ⟨γ, b, htl⟩
      exact ⟨a, b, γ, by rw [htl]⟩
  rcases hdecomp with ⟨a, b, γ, hw_eq⟩
  cases Classical.em (∃ c ∈ w, ∃ i : Fin C.k, c ∈ C.mid i) with
  | inl hmid =>
    rcases hmid with ⟨c, hcw, i, hcmi⟩
    rcases cycleWord_first_last C i with ⟨p, q, hwi, _⟩
    have heq := hch.2 (cycleWord C i) (cycleWord_mem C i) p q (C.mid i) hwi c hcmi w hLw hcw
    left
    refine ⟨i, ?_, heq⟩
    intro hnil; rw [hnil] at hcmi; simp at hcmi
  | inr hmid =>
    have hall_v : ∀ c ∈ w, ∃ j : Fin C.k, c = C.v j := by
      intro c hcw
      rcases hsub c hcw with h | ⟨i, hmi⟩
      · exact h
      · exact absurd ⟨c, hcw, i, hmi⟩ hmid
    have hγ_nil : γ = [] := by
      cases γ with
      | nil => rfl
      | cons c γ' =>
        exfalso
        have hcw : c ∈ w := by rw [hw_eq]; simp
        rcases hall_v c hcw with ⟨j, rfl⟩
        have htwo := cycleVertex_in_two_words C j
        have heq1 := hch.2 w hLw a b (C.v j :: γ') hw_eq (C.v j) (by simp)
          (cycleWord C j) (cycleWord_mem C j) htwo.1
        have heq2 := hch.2 w hLw a b (C.v j :: γ') hw_eq (C.v j) (by simp)
          (cycleWord C ⟨(j.1 + C.k - 1) % C.k, Nat.mod_lt _ (by omega)⟩)
          (cycleWord_mem C _) htwo.2.1
        exact htwo.2.2 (heq1.trans heq2.symm)
    subst hγ_nil
    simp only [List.nil_append] at hw_eq
    rcases hall_v a (by rw [hw_eq]; simp) with ⟨ia, rfl⟩
    rcases hall_v b (by rw [hw_eq]; simp) with ⟨ib, rfl⟩
    have hnodup := hch.1 w hLw
    rw [hw_eq] at hnodup
    have hne : C.v ia ≠ C.v ib := by
      simpa [List.nodup_cons] using hnodup
    have hadj : EndpointAdj L (C.v ia) (C.v ib) :=
      ⟨hne, w, hLw, [], Or.inl hw_eq⟩
    right
    exact ⟨ia, ib, hw_eq, C.chordless ia ib hadj⟩

end GraphTheory

/-! ## Section 4: Uniform Pre-Gadget Construction and Exact Match Classification -/

noncomputable section GadgetConstruction

variable {α : Type} {L : List α → Prop}

/-- Helper: `List.filter` preserves `Nodup` (pure Lean 4). -/
theorem nodup_filter {β : Type} (p : β → Bool) :
    ∀ {l : List β}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ite_false]
      exact nodup_filter p (List.nodup_cons.mp hnd).2
    · simp only [ite_true, List.nodup_cons]
      exact ⟨fun h => (List.nodup_cons.mp hnd).1 (List.mem_filter.mp h).1,
             nodup_filter p (List.nodup_cons.mp hnd).2⟩

/-- Simple duplicate-removal function with elementary proofs (pure Lean 4). -/
def dedup {β : Type} [DecidableEq β] : List β → List β
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem mem_dedup {β : Type} [DecidableEq β] {x : β} :
    ∀ {l : List β}, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | a :: as => by
    unfold dedup
    by_cases ha : a ∈ as
    · simp only [ha, ite_true, mem_dedup, List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h); exact ha; exact h
    · simp only [ha, ite_false, List.mem_cons, mem_dedup]

theorem nodup_dedup {β : Type} [DecidableEq β] :
    ∀ (l : List β), (dedup l).Nodup
  | [] => List.nodup_nil
  | a :: as => by
    unfold dedup
    by_cases ha : a ∈ as
    · simp only [ha, ite_true]; exact nodup_dedup as
    · simp only [ha, ite_false, List.nodup_cons]; exact ⟨fun h => ha (mem_dedup.mp h), nodup_dedup as⟩

theorem length_dedup_le {β : Type} [DecidableEq β] :
    ∀ (l : List β), (dedup l).length ≤ l.length
  | [] => Nat.zero_le _
  | a :: as => by
    unfold dedup
    have ih := length_dedup_le as
    by_cases ha : a ∈ as
    · simp only [ha, ite_true, List.length_cons]; omega
    · simp only [ha, ite_false, List.length_cons]; omega

/-- Elementary characterization of membership in `l.zipIdx k` (pure Lean 4). -/
theorem mem_zipIdx_spec {β : Type} :
    ∀ (l : List β) (k : Nat) (x : β) (idx : Nat),
      (x, idx) ∈ l.zipIdx k ↔ k ≤ idx ∧ ∃ h : idx - k < l.length, l[idx - k]'h = x
  | [], k, x, idx => by simp
  | a :: as, k, x, idx => by
    rw [List.zipIdx_cons, List.mem_cons, mem_zipIdx_spec as (k + 1) x idx]
    constructor
    · rintro (h | ⟨hge, hlt, hget⟩)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨Nat.le_refl _, by simp, by simp⟩
      · refine ⟨by omega, by simp; omega, ?_⟩
        have hpos : idx - k = (idx - (k + 1)) + 1 := by omega
        simp only [hpos, List.getElem_cons_succ]; exact hget
    · rintro ⟨hge, hlt, hget⟩
      by_cases heq : idx = k
      · left; subst heq; simp only [Nat.sub_self, List.getElem_cons_zero] at hget; exact Prod.ext hget.symm rfl
      · right
        have hpos : idx - k = (idx - (k + 1)) + 1 := by omega
        simp only [hpos, List.getElem_cons_succ] at hget
        exact ⟨by omega, by simp at hlt; omega, hget⟩

/-- Helper: `List.map` preserves `Nodup` under an injective function (pure Lean 4). -/
theorem nodup_map_of_inj {β γ : Type} {f : β → γ} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List β}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hinj (List.nodup_cons.mp hnd).2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact (List.nodup_cons.mp hnd).1 (hinj y x hfy ▸ hy)

/-- Helper: `List.flatMap` preserves `Nodup` when each block is `Nodup` and distinct
    elements map to disjoint blocks (pure Lean 4). -/
theorem nodup_flatMap_of {β γ : Type} {f : β → List γ} :
    ∀ {l : List β}, l.Nodup →
      (∀ x ∈ l, (f x).Nodup) →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ f x, z ∉ f y) →
      (l.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | x :: xs, hnd, hnd_f, hdisj => by
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hnd_f x (by simp),
      nodup_flatMap_of (List.nodup_cons.mp hnd).2
        (fun y hy => hnd_f y (by simp [hy]))
        (fun a ha b hb hne => hdisj a (by simp [ha]) b (by simp [hb]) hne),
      ?_⟩
    intro z hzx w hzs hzw
    subst hzw
    rcases List.mem_flatMap.mp hzs with ⟨y, hy, hzy⟩
    have hne : x ≠ y := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hy)
    exact hdisj x (by simp) y (by simp [hy]) hne z hzx hzy

/-- Helper: injectivity of `getElem` on a `Nodup` list (pure Lean 4). -/
theorem nodup_getElem_inj {β : Type} :
    ∀ {l : List β}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    exfalso
    have h1 := (List.nodup_cons.mp hnd).1
    have hmem : xs[j]'(by simp at hj; omega) ∈ xs := List.getElem_mem _
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact h1 (heq ▸ hmem)
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    exfalso
    have h1 := (List.nodup_cons.mp hnd).1
    have hmem : xs[i]'(by simp at hi; omega) ∈ xs := List.getElem_mem _
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact h1 (heq.symm ▸ hmem)
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    simp only [List.getElem_cons_succ] at heq
    have := nodup_getElem_inj (List.nodup_cons.mp hnd).2 (by simp at hi; omega) (by simp at hj; omega) heq
    omega

/-- Main fact label for `p : Fin (C.k + 5)`:
    `0` (`F_in`): `v 0`; `1..k`: `v (p % k)`; `k+1`: `v 1`; `k+2`: `v 2`;
    `k+3` (`F'_1`): `v 1`; `k+4` (`F_out`): `v 0`. -/
def mainLabel (C : OrientedOddCycle L) (p : Fin (C.k + 5)) : α :=
  have hk : 0 < C.k := by have := C.hk_ge; omega
  if p.1 < C.k + 3 then C.v ⟨p.1 % C.k, Nat.mod_lt _ hk⟩
  else if p.1 = C.k + 3 then C.v ⟨1, by have := C.hk_ge; omega⟩
  else C.v ⟨0, hk⟩

/-- Cycle edge index used by intended pair `e : Fin (C.k + 4)`. -/
def edgeOfPair (C : OrientedOddCycle L) (e : Fin (C.k + 4)) : Fin C.k :=
  if h : e.1 < C.k then ⟨e.1, h⟩
  else if e.1 = C.k then ⟨0, by have := C.hk_ge; omega⟩
  else if e.1 = C.k + 1 then ⟨1, by have := C.hk_ge; omega⟩
  else if e.1 = C.k + 2 then ⟨1, by have := C.hk_ge; omega⟩
  else ⟨0, by have := C.hk_ge; omega⟩

/-- The first main fact (matching the first letter of `cycleWord C (edgeOfPair C e)`)
    of intended pair `e : Fin (C.k + 4)`. -/
def pairFirst (C : OrientedOddCycle L) (e : Fin (C.k + 4)) : Fin (C.k + 5) :=
  if h : e.1 < C.k then
    if C.dir ⟨e.1, h⟩ then ⟨e.1, by omega⟩ else ⟨e.1 + 1, by omega⟩
  else if e.1 = C.k then ⟨C.k, by omega⟩
  else if e.1 = C.k + 1 then ⟨C.k + 1, by omega⟩
  else if e.1 = C.k + 2 then ⟨C.k + 3, by omega⟩
  else ⟨C.k + 4, by omega⟩

/-- The last main fact (matching the last letter of `cycleWord C (edgeOfPair C e)`)
    of intended pair `e : Fin (C.k + 4)`. -/
def pairLast (C : OrientedOddCycle L) (e : Fin (C.k + 4)) : Fin (C.k + 5) :=
  if h : e.1 < C.k then
    if C.dir ⟨e.1, h⟩ then ⟨e.1 + 1, by omega⟩ else ⟨e.1, by omega⟩
  else if e.1 = C.k then ⟨C.k + 1, by omega⟩
  else if e.1 = C.k + 1 then ⟨C.k + 2, by omega⟩
  else if e.1 = C.k + 2 then ⟨C.k + 2, by omega⟩
  else ⟨C.k + 3, by omega⟩

/-- Endpoint of a main fact: `(p, false)` is tail of `F_p`, `(p, true)` is head of `F_p`. -/
abbrev EndPt (k : Nat) := Fin (k + 5) × Bool

/-- One undirected gluing step identifying `head(pairFirst e)` with `tail(pairLast e)`
    whenever `C.mid (edgeOfPair C e) = []`. -/
def GlueStep (C : OrientedOddCycle L) (x y : EndPt C.k) : Prop :=
  ∃ e : Fin (C.k + 4), C.mid (edgeOfPair C e) = [] ∧
    ((x = (pairFirst C e, true) ∧ y = (pairLast C e, false)) ∨
     (y = (pairFirst C e, true) ∧ x = (pairLast C e, false)))

def glueSetoid (C : OrientedOddCycle L) : Setoid (EndPt C.k) where
  r := EqvCl (GlueStep C)
  iseqv := ⟨EqvCl.refl, fun h => EqvCl.symm h, fun h1 h2 => EqvCl.trans h1 h2⟩

def endPtNat {k : Nat} (x : EndPt k) : Nat :=
  2 * x.1.1 + if x.2 then 1 else 0

theorem endPtNat_inj {k : Nat} {x y : EndPt k} (h : endPtNat x = endPtNat y) : x = y := by
  rcases x with ⟨⟨px, hpx⟩, bx⟩; rcases y with ⟨⟨py, hpy⟩, by'⟩
  cases bx <;> cases by'
  · have h' : 2 * px = 2 * py := by simpa [endPtNat] using h
    have hxy : px = py := by omega
    subst hxy; rfl
  · have h' : 2 * px = 2 * py + 1 := by simpa [endPtNat] using h
    omega
  · have h' : 2 * px + 1 = 2 * py := by simpa [endPtNat] using h
    omega
  · have h' : 2 * px + 1 = 2 * py + 1 := by simpa [endPtNat] using h
    have hxy : px = py := by omega
    subst hxy; rfl

/-- Canonical `Nat` component identifier for each main-fact endpoint. -/
def mainId (C : OrientedOddCycle L) (x : EndPt C.k) : Nat :=
  endPtNat (Classical.choose (Quot.exists_rep (Quotient.mk (glueSetoid C) x)))

theorem mainId_eq_iff (C : OrientedOddCycle L) (x y : EndPt C.k) :
    mainId C x = mainId C y ↔ EqvCl (GlueStep C) x y := by
  constructor
  · intro h
    have hrep := endPtNat_inj h
    have hx : Quotient.mk (glueSetoid C)
        (Classical.choose (Quot.exists_rep (Quotient.mk (glueSetoid C) x))) =
        Quotient.mk (glueSetoid C) x :=
      Classical.choose_spec (Quot.exists_rep (Quotient.mk (glueSetoid C) x))
    have hy : Quotient.mk (glueSetoid C)
        (Classical.choose (Quot.exists_rep (Quotient.mk (glueSetoid C) y))) =
        Quotient.mk (glueSetoid C) y :=
      Classical.choose_spec (Quot.exists_rep (Quotient.mk (glueSetoid C) y))
    rw [hrep, hy] at hx
    exact Quotient.exact hx.symm
  · intro h
    have hq : Quotient.mk (glueSetoid C) x = Quotient.mk (glueSetoid C) y := Quotient.sound h
    show endPtNat (Classical.choose (Quot.exists_rep (Quotient.mk (glueSetoid C) x))) =
         endPtNat (Classical.choose (Quot.exists_rep (Quotient.mk (glueSetoid C) y)))
    rw [hq]

/-- Domain elements of the uniform gadget database. -/
inductive GadNode where
  | main (id : Nat)
  | mid (pairIdx : Nat) (stepIdx : Nat)
  deriving DecidableEq

/-- The 7 disjoint component groups of `EndPt C.k`. -/
def groupOfVal (k p : Nat) : Bool → Nat
  | true =>
    if p = 0 then 0
    else if p ≤ k then 3
    else if p = k + 1 then 2
    else if p = k + 2 then 6
    else if p = k + 3 then 2
    else 1
  | false =>
    if p = 0 then 4
    else if p = 1 then 0
    else if p ≤ k + 1 then 3
    else if p = k + 2 then 2
    else if p = k + 3 then 1
    else 5

def groupOf (k : Nat) (x : EndPt k) : Nat := groupOfVal k x.1.1 x.2

/-- Parity tag invariant across all glue steps in Group 3 (`mid`). -/
def midTag {k : Nat} (x : EndPt k) : Bool :=
  (x.1.1 % 2 == 0) == x.2

/-- Clean 6-way characterization of `(edgeOfPair C e, pairFirst C e, pairLast C e)`. -/
theorem pair_spec (C : OrientedOddCycle L) (e : Fin (C.k + 4)) :
    (e.1 = 0 ∧ (edgeOfPair C e).1 = 0 ∧ (pairFirst C e).1 = 0 ∧ (pairLast C e).1 = 1) ∨
    (1 ≤ e.1 ∧ e.1 < C.k ∧ (edgeOfPair C e).1 = e.1 ∧
      (((pairFirst C e).1 = e.1 ∧ (pairLast C e).1 = e.1 + 1) ∨
       (2 ≤ e.1 ∧ (pairFirst C e).1 = e.1 + 1 ∧ (pairLast C e).1 = e.1))) ∨
    (e.1 = C.k ∧ (edgeOfPair C e).1 = 0 ∧ (pairFirst C e).1 = C.k ∧ (pairLast C e).1 = C.k + 1) ∨
    (e.1 = C.k + 1 ∧ (edgeOfPair C e).1 = 1 ∧ (pairFirst C e).1 = C.k + 1 ∧ (pairLast C e).1 = C.k + 2) ∨
    (e.1 = C.k + 2 ∧ (edgeOfPair C e).1 = 1 ∧ (pairFirst C e).1 = C.k + 3 ∧ (pairLast C e).1 = C.k + 2) ∨
    (e.1 = C.k + 3 ∧ (edgeOfPair C e).1 = 0 ∧ (pairFirst C e).1 = C.k + 4 ∧ (pairLast C e).1 = C.k + 3) := by
  have hk := C.hk_ge
  by_cases h0 : e.1 = 0
  · left
    have hlt : e.1 < C.k := by omega
    have hd0 : C.dir ⟨e.1, hlt⟩ = true := by
      have : (⟨e.1, hlt⟩ : Fin C.k) = ⟨0, by omega⟩ := Fin.ext h0
      rw [this]; exact C.dir0
    refine ⟨h0, ?_, ?_, ?_⟩
    · simp only [edgeOfPair, hlt, dite_true]; exact h0
    · simp only [pairFirst, hlt, dite_true, hd0, ite_true]; exact h0
    · simp only [pairLast, hlt, dite_true, hd0, ite_true]; omega
  · by_cases hlt : e.1 < C.k
    · right; left
      refine ⟨by omega, hlt, by simp only [edgeOfPair, hlt, dite_true], ?_⟩
      cases hd : C.dir ⟨e.1, hlt⟩
      · right
        have hge2 : 2 ≤ e.1 := by
          apply Classical.byContradiction; intro hle
          have he1 : e.1 = 1 := by omega
          have hfin : (⟨e.1, hlt⟩ : Fin C.k) = ⟨1, by omega⟩ := Fin.ext he1
          rw [hfin, C.dir1] at hd; exact Bool.noConfusion hd
        refine ⟨hge2, by simp [pairFirst, hlt, hd], by simp [pairLast, hlt, hd]⟩
      · left; simp [pairFirst, pairLast, hlt, hd]
    · by_cases h1 : e.1 = C.k
      · right; right; left
        refine ⟨h1, ?_, ?_, ?_⟩
        · simp only [edgeOfPair, hlt, dite_false]; simp [h1]
        · simp only [pairFirst, hlt, dite_false]; simp [h1]
        · simp only [pairLast, hlt, dite_false]; simp [h1]
      · by_cases h2 : e.1 = C.k + 1
        · right; right; right; left
          refine ⟨h2, ?_, ?_, ?_⟩
          · simp only [edgeOfPair, hlt, dite_false]; simp [h1, h2]
          · simp only [pairFirst, hlt, dite_false]; simp [h1, h2]
          · simp only [pairLast, hlt, dite_false]; simp [h1, h2]
        · by_cases h3 : e.1 = C.k + 2
          · right; right; right; right; left
            refine ⟨h3, ?_, ?_, ?_⟩
            · simp only [edgeOfPair, hlt, dite_false]; simp [h1, h2, h3]
            · simp only [pairFirst, hlt, dite_false]; simp [h1, h2, h3]
            · simp only [pairLast, hlt, dite_false]; simp [h1, h2, h3]
          · right; right; right; right; right
            have h4 : e.1 = C.k + 3 := by omega
            refine ⟨h4, ?_, ?_, ?_⟩
            · simp only [edgeOfPair, hlt, dite_false]; simp [h1, h2, h3]
            · simp only [pairFirst, hlt, dite_false]; simp [h1, h2, h3]
            · simp only [pairLast, hlt, dite_false]; simp [h1, h2, h3]

theorem groupOfVal_true_0 (k : Nat) : groupOfVal k 0 true = 0 := rfl
theorem groupOfVal_true_mid {k p : Nat} (h1 : 1 ≤ p) (h2 : p ≤ k) : groupOfVal k p true = 3 := by
  unfold groupOfVal; simp [show p ≠ 0 by omega, h2]
theorem groupOfVal_true_k1 (k : Nat) : groupOfVal k (k + 1) true = 2 := by
  unfold groupOfVal; simp [show k + 1 ≠ 0 by omega, show ¬ (k + 1 ≤ k) by omega]
theorem groupOfVal_true_k2 (k : Nat) : groupOfVal k (k + 2) true = 6 := by
  unfold groupOfVal; simp [show k + 2 ≠ 0 by omega, show ¬ (k + 2 ≤ k) by omega, show k + 2 ≠ k + 1 by omega]
theorem groupOfVal_true_k3 (k : Nat) : groupOfVal k (k + 3) true = 2 := by
  unfold groupOfVal; simp [show k + 3 ≠ 0 by omega, show ¬ (k + 3 ≤ k) by omega, show k + 3 ≠ k + 1 by omega, show k + 3 ≠ k + 2 by omega]
theorem groupOfVal_true_k4 (k : Nat) : groupOfVal k (k + 4) true = 1 := by
  unfold groupOfVal; simp [show k + 4 ≠ 0 by omega, show ¬ (k + 4 ≤ k) by omega, show k + 4 ≠ k + 1 by omega, show k + 4 ≠ k + 2 by omega, show k + 4 ≠ k + 3 by omega]

theorem groupOfVal_false_0 (k : Nat) : groupOfVal k 0 false = 4 := rfl
theorem groupOfVal_false_1 (k : Nat) : groupOfVal k 1 false = 0 := rfl
theorem groupOfVal_false_mid {k p : Nat} (h1 : 2 ≤ p) (h2 : p ≤ k + 1) : groupOfVal k p false = 3 := by
  unfold groupOfVal; simp [show p ≠ 0 by omega, show p ≠ 1 by omega, h2]
theorem groupOfVal_false_k2 (k : Nat) : groupOfVal k (k + 2) false = 2 := by
  unfold groupOfVal
  have h1 : k + 2 ≠ 0 := by omega
  have h2 : k + 2 ≠ 1 := by omega
  have h3 : ¬ (k + 2 ≤ k + 1) := by omega
  simp [h1, h2, h3]
theorem groupOfVal_false_k3 (k : Nat) : groupOfVal k (k + 3) false = 1 := by
  unfold groupOfVal; simp [show k + 3 ≠ 0 by omega, show k + 3 ≠ 1 by omega, show ¬ (k + 3 ≤ k + 1) by omega, show k + 3 ≠ k + 2 by omega]
theorem groupOfVal_false_k4 (k : Nat) : groupOfVal k (k + 4) false = 5 := by
  unfold groupOfVal; simp [show k + 4 ≠ 0 by omega, show k + 4 ≠ 1 by omega, show ¬ (k + 4 ≤ k + 1) by omega, show k + 4 ≠ k + 2 by omega, show k + 4 ≠ k + 3 by omega]

theorem groupOf_pair (C : OrientedOddCycle L) (e : Fin (C.k + 4)) :
    groupOf C.k (pairFirst C e, true) = groupOf C.k (pairLast C e, false) := by
  have hk := C.hk_ge
  unfold groupOf
  rcases pair_spec C e with ⟨_, _, hf, hl⟩ | ⟨h1, h2, _, ⟨hf, hl⟩ | ⟨hge2, hf, hl⟩⟩ |
    ⟨_, _, hf, hl⟩ | ⟨_, _, hf, hl⟩ | ⟨_, _, hf, hl⟩ | ⟨_, _, hf, hl⟩
  · rw [hf, hl, groupOfVal_true_0, groupOfVal_false_1]
  · rw [hf, hl, groupOfVal_true_mid h1 (by omega), groupOfVal_false_mid (by omega) (by omega)]
  · rw [hf, hl, groupOfVal_true_mid (by omega) (by omega), groupOfVal_false_mid hge2 (by omega)]
  · rw [hf, hl, groupOfVal_true_mid (by omega) (by omega), groupOfVal_false_mid (by omega) (by omega)]
  · rw [hf, hl, groupOfVal_true_k1, groupOfVal_false_k2]
  · rw [hf, hl, groupOfVal_true_k3, groupOfVal_false_k2]
  · rw [hf, hl, groupOfVal_true_k4, groupOfVal_false_k3]

theorem glueStep_groupOf (C : OrientedOddCycle L) {x y : EndPt C.k}
    (h : GlueStep C x y) : groupOf C.k x = groupOf C.k y := by
  rcases h with ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact groupOf_pair C e
  · exact (groupOf_pair C e).symm

theorem glueEq_groupOf (C : OrientedOddCycle L) {x y : EndPt C.k}
    (h : EqvCl (GlueStep C) x y) : groupOf C.k x = groupOf C.k y := by
  induction h with
  | rel hs => exact glueStep_groupOf C hs
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem glueStep_midTag (C : OrientedOddCycle L) {x y : EndPt C.k}
    (hg : groupOf C.k x = 3) (h : GlueStep C x y) : midTag x = midTag y := by
  have hk := C.hk_ge
  have aux : ∀ e : Fin (C.k + 4), groupOf C.k (pairFirst C e, true) = 3 →
      midTag (pairFirst C e, true) = midTag (pairLast C e, false) := by
    intro e hg'
    unfold groupOf at hg'
    unfold midTag
    rcases pair_spec C e with ⟨_, _, hf, hl⟩ | ⟨h1, h2, _, ⟨hf, hl⟩ | ⟨_, hf, hl⟩⟩ |
      ⟨_, _, hf, hl⟩ | ⟨_, _, hf, hl⟩ | ⟨_, _, hf, hl⟩ | ⟨_, _, hf, hl⟩
    · rw [hf, groupOfVal_true_0] at hg'; omega
    · dsimp only; rw [hf, hl]
      by_cases hp : e.1 % 2 = 0
      · have hp1 : (e.1 + 1) % 2 = 1 := by omega
        simp [hp, hp1]
      · have hp1 : (e.1 + 1) % 2 = 0 := by omega
        simp [hp, hp1]
    · dsimp only; rw [hf, hl]
      by_cases hp : e.1 % 2 = 0
      · have hp1 : (e.1 + 1) % 2 = 1 := by omega
        simp [hp, hp1]
      · have hp1 : (e.1 + 1) % 2 = 0 := by omega
        simp [hp, hp1]
    · dsimp only; rw [hf, hl]
      have hk1 : C.k % 2 = 1 := C.hk_odd
      have hk2 : (C.k + 1) % 2 = 0 := by omega
      simp [hk1, hk2]
    · rw [hf, groupOfVal_true_k1] at hg'; omega
    · rw [hf, groupOfVal_true_k3] at hg'; omega
    · rw [hf, groupOfVal_true_k4] at hg'; omega
  rcases h with ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact aux e hg
  · have hg' : groupOf C.k (pairFirst C e, true) = 3 := by rw [groupOf_pair C e]; exact hg
    exact (aux e hg').symm

theorem glueEq_midTag (C : OrientedOddCycle L) {x y : EndPt C.k}
    (hg : groupOf C.k x = 3) (h : EqvCl (GlueStep C) x y) : midTag x = midTag y := by
  induction h with
  | rel hs => exact glueStep_midTag C hg hs
  | refl _ => rfl
  | @symm a b h1 ih => exact (ih ((glueEq_groupOf C h1).trans hg)).symm
  | @trans a b c h1 _ ih1 ih2 => exact (ih1 hg).trans (ih2 ((glueEq_groupOf C h1).symm.trans hg))

theorem edgeOfPair_eq_zero_of_group01 (C : OrientedOddCycle L) (e : Fin (C.k + 4))
    (hg : groupOf C.k (pairFirst C e, true) = 0 ∨ groupOf C.k (pairFirst C e, true) = 1) :
    edgeOfPair C e = ⟨0, by have := C.hk_ge; omega⟩ := by
  have hk := C.hk_ge
  unfold groupOf at hg
  rcases pair_spec C e with ⟨_, he, hf, _⟩ | ⟨h1, h2, _, ⟨hf, _⟩ | ⟨_, hf, _⟩⟩ |
    ⟨_, _, hf, _⟩ | ⟨_, _, hf, _⟩ | ⟨_, _, hf, _⟩ | ⟨_, he, hf, _⟩
  · exact Fin.ext he
  · rw [hf, groupOfVal_true_mid h1 (by omega)] at hg; omega
  · rw [hf, groupOfVal_true_mid (by omega) (by omega)] at hg; omega
  · rw [hf, groupOfVal_true_mid (by omega) (by omega)] at hg; omega
  · rw [hf, groupOfVal_true_k1] at hg; omega
  · rw [hf, groupOfVal_true_k3] at hg; omega
  · exact Fin.ext he

theorem edgeOfPair_eq_one_of_group2 (C : OrientedOddCycle L) (e : Fin (C.k + 4))
    (hg : groupOf C.k (pairFirst C e, true) = 2) :
    edgeOfPair C e = ⟨1, by have := C.hk_ge; omega⟩ := by
  have hk := C.hk_ge
  unfold groupOf at hg
  rcases pair_spec C e with ⟨_, _, hf, _⟩ | ⟨h1, h2, _, ⟨hf, _⟩ | ⟨_, hf, _⟩⟩ |
    ⟨_, _, hf, _⟩ | ⟨_, he, hf, _⟩ | ⟨_, he, hf, _⟩ | ⟨_, _, hf, _⟩
  · rw [hf, groupOfVal_true_0] at hg; omega
  · rw [hf, groupOfVal_true_mid h1 (by omega)] at hg; omega
  · rw [hf, groupOfVal_true_mid (by omega) (by omega)] at hg; omega
  · rw [hf, groupOfVal_true_mid (by omega) (by omega)] at hg; omega
  · exact Fin.ext he
  · exact Fin.ext he
  · rw [hf, groupOfVal_true_k4] at hg; omega

theorem glueEq_eq_of_group01_mid0_ne (C : OrientedOddCycle L)
    (hmid0 : C.mid ⟨0, by have := C.hk_ge; omega⟩ ≠ [])
    {x y : EndPt C.k} (hg : groupOf C.k x = 0 ∨ groupOf C.k x = 1)
    (h : EqvCl (GlueStep C) x y) : x = y := by
  have hnostep : ∀ a b : EndPt C.k, (groupOf C.k a = 0 ∨ groupOf C.k a = 1) → ¬ GlueStep C a b := by
    intro a b hga ⟨e, hme, hcase⟩
    have hge : groupOf C.k (pairFirst C e, true) = 0 ∨ groupOf C.k (pairFirst C e, true) = 1 := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hga
      · rw [groupOf_pair C e]; exact hga
    rw [edgeOfPair_eq_zero_of_group01 C e hge] at hme
    exact hmid0 hme
  induction h with
  | rel hs => exact absurd hs (hnostep _ _ hg)
  | refl _ => rfl
  | @symm a b h1 ih =>
    have hga : groupOf C.k a = 0 ∨ groupOf C.k a = 1 := by rw [glueEq_groupOf C h1]; exact hg
    exact (ih hga).symm
  | @trans a b c h1 _ ih1 ih2 =>
    have hgb : groupOf C.k b = 0 ∨ groupOf C.k b = 1 := by rw [← glueEq_groupOf C h1]; exact hg
    exact (ih1 hg).trans (ih2 hgb)

theorem glueEq_eq_of_group2_mid1_ne (C : OrientedOddCycle L)
    (hmid1 : C.mid ⟨1, by have := C.hk_ge; omega⟩ ≠ [])
    {x y : EndPt C.k} (hg : groupOf C.k x = 2)
    (h : EqvCl (GlueStep C) x y) : x = y := by
  have hnostep : ∀ a b : EndPt C.k, groupOf C.k a = 2 → ¬ GlueStep C a b := by
    intro a b hga ⟨e, hme, hcase⟩
    have hge : groupOf C.k (pairFirst C e, true) = 2 := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hga
      · rw [groupOf_pair C e]; exact hga
    rw [edgeOfPair_eq_one_of_group2 C e hge] at hme
    exact hmid1 hme
  induction h with
  | rel hs => exact absurd hs (hnostep _ _ hg)
  | refl _ => rfl
  | @symm a b h1 ih => exact (ih ((glueEq_groupOf C h1).trans hg)).symm
  | @trans a b c h1 _ ih1 ih2 => exact (ih1 hg).trans (ih2 ((glueEq_groupOf C h1).symm.trans hg))

/-- The main fact `F_p` for `p : Fin (C.k + 5)`. -/
def mainFact (C : OrientedOddCycle L) (p : Fin (C.k + 5)) : Fact GadNode α :=
  Fact.mk (GadNode.main (mainId C (p, false))) (mainLabel C p) (GadNode.main (mainId C (p, true)))

/-- The internal path facts for intended pair `e : Fin (C.k + 4)`. -/
def pairIntFacts (C : OrientedOddCycle L) (e : Fin (C.k + 4)) : List (Fact GadNode α) :=
  let γ := C.mid (edgeOfPair C e)
  (List.finRange γ.length).map fun j =>
    let u := if j.1 = 0 then GadNode.main (mainId C (pairFirst C e, true))
             else GadNode.mid e.1 (j.1 - 1)
    let v := if j.1 + 1 = γ.length then GadNode.main (mainId C (pairLast C e, false))
             else GadNode.mid e.1 j.1
    Fact.mk u γ[j.1] v

/-- Internal main facts of `D_gad` (`p = 1 .. k + 3`). -/
def gadMainFacts (C : OrientedOddCycle L) : List (Fact GadNode α) :=
  (List.finRange (C.k + 3)).map fun i => mainFact C ⟨i.1 + 1, by omega⟩

/-- All internal path facts across all `k + 4` intended pairs. -/
def allIntFacts (C : OrientedOddCycle L) : List (Fact GadNode α) :=
  (List.finRange (C.k + 4)).flatMap (pairIntFacts C)

/-- The pre-gadget database `D_gad` (excluding `F_in = mainFact 0` and `F_out = mainFact (k+4)`). -/
def gadDB (C : OrientedOddCycle L) : Database GadNode α :=
  gadMainFacts C ++ allIntFacts C

/-- The completed gadget database `D_comp = F_in :: F_out :: D_gad`. -/
def compDB (C : OrientedOddCycle L) : Database GadNode α :=
  mainFact C ⟨0, by omega⟩ :: mainFact C ⟨C.k + 4, by omega⟩ :: gadDB C

def gadTIn (C : OrientedOddCycle L) : GadNode :=
  GadNode.main (mainId C (⟨0, by omega⟩, true))

def gadTOut (C : OrientedOddCycle L) : GadNode :=
  GadNode.main (mainId C (⟨C.k + 4, by omega⟩, true))

theorem mainLabel_ne_mid (hch : IsChainLanguage L) (C : OrientedOddCycle L)
    (p : Fin (C.k + 5)) (i : Fin C.k) {c : α} (hc : c ∈ C.mid i) :
    mainLabel C p ≠ c := by
  intro heq
  have hv : ∃ j : Fin C.k, mainLabel C p = C.v j := by
    unfold mainLabel
    by_cases h1 : p.1 < C.k + 3
    · simp only [h1, ite_true]; exact ⟨_, rfl⟩
    by_cases h2 : p.1 = C.k + 3
    · exact ⟨⟨1, by have := C.hk_ge; omega⟩, by simp only [h1, ite_false]; simp [h2]⟩
    · exact ⟨⟨0, by have := C.hk_ge; omega⟩, by simp only [h1, ite_false]; simp [h2]⟩
  rcases hv with ⟨j, hj⟩
  rw [hj] at heq
  have htwo := cycleVertex_in_two_words C j
  rcases cycleWord_first_last C i with ⟨a, b, hwi, _⟩
  have h1 := hch.2 (cycleWord C i) (cycleWord_mem C i) a b (C.mid i) hwi c hc
    (cycleWord C j) (cycleWord_mem C j) (by rw [← heq]; exact htwo.1)
  have h2 := hch.2 (cycleWord C i) (cycleWord_mem C i) a b (C.mid i) hwi c hc
    (cycleWord C ⟨(j.1 + C.k - 1) % C.k, Nat.mod_lt _ (by have := C.hk_ge; omega)⟩)
    (cycleWord_mem C _) (by rw [← heq]; exact htwo.2.1)
  exact htwo.2.2 (h1.trans h2.symm)

theorem mid_disjoint_of_ne (hch : IsChainLanguage L) (C : OrientedOddCycle L)
    {i j : Fin C.k} (hne : i ≠ j) {c : α} (hi : c ∈ C.mid i) (hj : c ∈ C.mid j) : False := by
  have hk := C.hk_ge
  rcases cycleWord_first_last C i with ⟨a1, b1, hwi, h1'⟩
  rcases cycleWord_first_last C j with ⟨a2, b2, hwj, h2'⟩
  have hcw : cycleWord C j = cycleWord C i :=
    hch.2 (cycleWord C i) (cycleWord_mem C i) a1 b1 (C.mid i) hwi c hi
      (cycleWord C j) (cycleWord_mem C j) (by rw [hwj]; simp [hj])
  have hhead_last : ∀ (p q : α) (γ : List α),
      (p :: (γ ++ [q])).head? = some p ∧ (p :: (γ ++ [q])).getLast? = some q := by
    intro p q γ
    constructor
    · rfl
    · induction γ generalizing p with
      | nil => rfl
      | cons x xs ih => simpa using ih x
  rw [hwi, hwj] at hcw
  have hp : a2 = a1 := by
    have := congrArg List.head? hcw
    rw [(hhead_last a2 b2 _).1, (hhead_last a1 b1 _).1] at this
    exact Option.some.inj this
  have hq : b2 = b1 := by
    have := congrArg List.getLast? hcw
    rw [(hhead_last a2 b2 _).2, (hhead_last a1 b1 _).2] at this
    exact Option.some.inj this
  rcases h1' with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases h2' with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact hne (C.inj _ _ hp).symm
  · have h1 := congrArg Fin.val (C.inj _ _ hp)
    have h2 := congrArg Fin.val (C.inj _ _ hq)
    dsimp only at h1 h2
    have hi2 := i.2; have hj2 := j.2
    by_cases hil : i.1 + 1 < C.k <;> by_cases hjl : j.1 + 1 < C.k
    · rw [Nat.mod_eq_of_lt hil] at h2; rw [Nat.mod_eq_of_lt hjl] at h1; omega
    · rw [Nat.mod_eq_of_lt hil] at h2
      have : j.1 + 1 = C.k := by omega
      rw [this, Nat.mod_self] at h1; omega
    · rw [Nat.mod_eq_of_lt hjl] at h1
      have : i.1 + 1 = C.k := by omega
      rw [this, Nat.mod_self] at h2; omega
    · have : i.1 + 1 = C.k := by omega
      have : j.1 + 1 = C.k := by omega
      exact hne (Fin.ext (by omega))
  · have h1 := congrArg Fin.val (C.inj _ _ hp)
    have h2 := congrArg Fin.val (C.inj _ _ hq)
    dsimp only at h1 h2
    have hi2 := i.2; have hj2 := j.2
    by_cases hil : i.1 + 1 < C.k <;> by_cases hjl : j.1 + 1 < C.k
    · rw [Nat.mod_eq_of_lt hil] at h1; rw [Nat.mod_eq_of_lt hjl] at h2; omega
    · rw [Nat.mod_eq_of_lt hil] at h1
      have : j.1 + 1 = C.k := by omega
      rw [this, Nat.mod_self] at h2; omega
    · rw [Nat.mod_eq_of_lt hjl] at h2
      have : i.1 + 1 = C.k := by omega
      rw [this, Nat.mod_self] at h1; omega
    · have : i.1 + 1 = C.k := by omega
      have : j.1 + 1 = C.k := by omega
      exact hne (Fin.ext (by omega))
  · exact hne (C.inj _ _ hq).symm

/-- Helper: characterize `p.1` from `groupOfVal k p false`. -/
theorem groupOfVal_false_cases {k p : Nat} (hp : p < k + 5) :
    (p = 0 ∧ groupOfVal k p false = 4) ∨
    (p = 1 ∧ groupOfVal k p false = 0) ∨
    (2 ≤ p ∧ p ≤ k + 1 ∧ groupOfVal k p false = 3) ∨
    (p = k + 2 ∧ groupOfVal k p false = 2) ∨
    (p = k + 3 ∧ groupOfVal k p false = 1) ∨
    (p = k + 4 ∧ groupOfVal k p false = 5) := by
  by_cases h0 : p = 0
  · left; exact ⟨h0, by rw [h0, groupOfVal_false_0]⟩
  · by_cases h1 : p = 1
    · right; left; exact ⟨h1, by rw [h1, groupOfVal_false_1]⟩
    · by_cases hm : p ≤ k + 1
      · right; right; left; exact ⟨by omega, hm, groupOfVal_false_mid (by omega) hm⟩
      · by_cases h2 : p = k + 2
        · right; right; right; left; exact ⟨h2, by rw [h2, groupOfVal_false_k2]⟩
        · by_cases h3 : p = k + 3
          · right; right; right; right; left; exact ⟨h3, by rw [h3, groupOfVal_false_k3]⟩
          · right; right; right; right; right
            have h4 : p = k + 4 := by omega
            exact ⟨h4, by rw [h4, groupOfVal_false_k4]⟩

/-- Helper: characterize `p.1` from `groupOfVal k p true`. -/
theorem groupOfVal_true_cases {k p : Nat} (hp : p < k + 5) :
    (p = 0 ∧ groupOfVal k p true = 0) ∨
    (1 ≤ p ∧ p ≤ k ∧ groupOfVal k p true = 3) ∨
    (p = k + 1 ∧ groupOfVal k p true = 2) ∨
    (p = k + 2 ∧ groupOfVal k p true = 6) ∨
    (p = k + 3 ∧ groupOfVal k p true = 2) ∨
    (p = k + 4 ∧ groupOfVal k p true = 1) := by
  by_cases h0 : p = 0
  · left; exact ⟨h0, by rw [h0, groupOfVal_true_0]⟩
  · by_cases hm : p ≤ k
    · right; left; exact ⟨by omega, hm, groupOfVal_true_mid (by omega) hm⟩
    · by_cases h1 : p = k + 1
      · right; right; left; exact ⟨h1, by rw [h1, groupOfVal_true_k1]⟩
      · by_cases h2 : p = k + 2
        · right; right; right; left; exact ⟨h2, by rw [h2, groupOfVal_true_k2]⟩
        · by_cases h3 : p = k + 3
          · right; right; right; right; left; exact ⟨h3, by rw [h3, groupOfVal_true_k3]⟩
          · right; right; right; right; right
            have h4 : p = k + 4 := by omega
            exact ⟨h4, by rw [h4, groupOfVal_true_k4]⟩

/-- `mainFact C` is injective on `Fin (C.k + 5)`. -/
theorem mainFact_inj (C : OrientedOddCycle L) {p q : Fin (C.k + 5)}
    (h : mainFact C p = mainFact C q) : p = q := by
  have hk := C.hk_ge
  have htail : EqvCl (GlueStep C) (p, false) (q, false) :=
    (mainId_eq_iff C _ _).mp (GadNode.main.inj (congrArg Fact.tail h))
  have hhead : EqvCl (GlueStep C) (p, true) (q, true) :=
    (mainId_eq_iff C _ _).mp (GadNode.main.inj (congrArg Fact.head h))
  have hlab : mainLabel C p = mainLabel C q := congrArg Fact.label h
  have hgt : groupOfVal C.k p.1 false = groupOfVal C.k q.1 false := glueEq_groupOf C htail
  have hgh : groupOfVal C.k p.1 true = groupOfVal C.k q.1 true := glueEq_groupOf C hhead
  rcases groupOfVal_false_cases p.2 with ⟨hp, gp⟩ | ⟨hp, gp⟩ | ⟨hp1, hp2, gp⟩ | ⟨hp, gp⟩ | ⟨hp, gp⟩ | ⟨hp, gp⟩ <;>
    rcases groupOfVal_false_cases q.2 with ⟨hq, gq⟩ | ⟨hq, gq⟩ | ⟨hq1, hq2, gq⟩ | ⟨hq, gq⟩ | ⟨hq, gq⟩ | ⟨hq, gq⟩
  all_goals try (rw [gp, gq] at hgt; omega)
  all_goals try (exact Fin.ext (by omega))
  -- Only remaining case: 2 ≤ p ≤ k+1 and 2 ≤ q ≤ k+1!
  by_cases hpk1 : p.1 = C.k + 1 <;> by_cases hqk1 : q.1 = C.k + 1
  · exact Fin.ext (by omega)
  · rw [hpk1, groupOfVal_true_k1, groupOfVal_true_mid (by omega) (by omega)] at hgh; omega
  · rw [hqk1, groupOfVal_true_k1, groupOfVal_true_mid (by omega) (by omega)] at hgh; omega
  · have hlp : mainLabel C p = C.v ⟨p.1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
      unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
    have hlq : mainLabel C q = C.v ⟨q.1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
      unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
    rw [hlp, hlq] at hlab
    have hmod := congrArg Fin.val (C.inj _ _ hlab)
    dsimp only at hmod
    by_cases hpk : p.1 = C.k <;> by_cases hqk : q.1 = C.k
    · exact Fin.ext (by omega)
    · rw [hpk, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [hqk, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      exact Fin.ext hmod

/-- The pre-gadget condition (Definition 4.3) holds for `gadDB C`. -/
theorem gadDB_preGadget_heads (C : OrientedOddCycle L) :
    gadTIn C ≠ gadTOut C ∧
    (∀ f ∈ gadDB C, f.head ≠ gadTIn C) ∧
    (∀ f ∈ gadDB C, f.head ≠ gadTOut C) := by
  have hk := C.hk_ge
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h := glueEq_groupOf C ((mainId_eq_iff C _ _).mp (GadNode.main.inj heq))
    show False
    unfold groupOf at h; dsimp only at h
    rw [groupOfVal_true_0, groupOfVal_true_k4] at h; omega
  · intro f hf heq
    simp only [gadDB, List.mem_append] at hf
    rcases hf with hm | hi
    · simp only [gadMainFacts, List.mem_map] at hm
      rcases hm with ⟨i, _, rfl⟩
      have h := glueEq_groupOf C ((mainId_eq_iff C _ _).mp (GadNode.main.inj heq))
      unfold groupOf at h; dsimp only at h
      rw [groupOfVal_true_0] at h
      rcases groupOfVal_true_cases (show i.1 + 1 < C.k + 5 by omega) with
        ⟨h0, _⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨h4, _⟩ <;> try omega
      all_goals (rw [hg] at h; omega)
    · simp only [allIntFacts, List.mem_flatMap, pairIntFacts, List.mem_map] at hi
      rcases hi with ⟨e, _, j, _, rfl⟩
      dsimp only [gadTIn] at heq
      by_cases hlast : j.1 + 1 = (C.mid (edgeOfPair C e)).length
      · simp only [hlast, ite_true] at heq
        have hne : C.mid (edgeOfPair C e) ≠ [] := by
          intro hnil; have hj2 := j.2; have hlen0 : (C.mid (edgeOfPair C e)).length = 0 := by rw [hnil]; rfl
          omega
        have hgeq := (mainId_eq_iff C _ _).mp (GadNode.main.inj heq)
        have hg := glueEq_groupOf C hgeq
        have hg0 : groupOf C.k (⟨0, by omega⟩, true) = 0 := groupOfVal_true_0 C.k
        rw [hg0] at hg
        have hg_first : groupOf C.k (pairFirst C e, true) = 0 := by rw [groupOf_pair C e]; exact hg
        have he0 := edgeOfPair_eq_zero_of_group01 C e (Or.inl hg_first)
        rw [he0] at hne
        have heq_pt := glueEq_eq_of_group01_mid0_ne C hne (Or.inl hg) hgeq
        exact Bool.false_ne_true (congrArg Prod.snd heq_pt)
      · simp only [hlast, ite_false] at heq
        exact GadNode.noConfusion heq
  · intro f hf heq
    simp only [gadDB, List.mem_append] at hf
    rcases hf with hm | hi
    · simp only [gadMainFacts, List.mem_map] at hm
      rcases hm with ⟨i, _, rfl⟩
      have h := glueEq_groupOf C ((mainId_eq_iff C _ _).mp (GadNode.main.inj heq))
      unfold groupOf at h; dsimp only at h
      rw [groupOfVal_true_k4] at h
      rcases groupOfVal_true_cases (show i.1 + 1 < C.k + 5 by omega) with
        ⟨h0, _⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨h4, _⟩ <;> try omega
      all_goals (rw [hg] at h; omega)
    · simp only [allIntFacts, List.mem_flatMap, pairIntFacts, List.mem_map] at hi
      rcases hi with ⟨e, _, j, _, rfl⟩
      dsimp only [gadTOut] at heq
      by_cases hlast : j.1 + 1 = (C.mid (edgeOfPair C e)).length
      · simp only [hlast, ite_true] at heq
        have hne : C.mid (edgeOfPair C e) ≠ [] := by
          intro hnil; have hj2 := j.2; have hlen0 : (C.mid (edgeOfPair C e)).length = 0 := by rw [hnil]; rfl
          omega
        have hgeq := (mainId_eq_iff C _ _).mp (GadNode.main.inj heq)
        have hg := glueEq_groupOf C hgeq
        have hg1 : groupOf C.k (⟨C.k + 4, by omega⟩, true) = 1 := groupOfVal_true_k4 C.k
        rw [hg1] at hg
        have hg_first : groupOf C.k (pairFirst C e, true) = 1 := by rw [groupOf_pair C e]; exact hg
        have he0 := edgeOfPair_eq_zero_of_group01 C e (Or.inr hg_first)
        rw [he0] at hne
        have heq_pt := glueEq_eq_of_group01_mid0_ne C hne (Or.inr hg) hgeq
        exact Bool.false_ne_true (congrArg Prod.snd heq_pt)
      · simp only [hlast, ite_false] at heq
        exact GadNode.noConfusion heq

/-- `compDB C` (and hence `gadDB C`) is duplicate-free (`Nodup`). -/
theorem compDB_nodup (hch : IsChainLanguage L) (C : OrientedOddCycle L) :
    (compDB C).Nodup := by
  have hk := C.hk_ge
  have hint_inj : ∀ (e1 e2 : Fin (C.k + 4))
      (j1 : Fin (C.mid (edgeOfPair C e1)).length)
      (j2 : Fin (C.mid (edgeOfPair C e2)).length),
      (pairIntFacts C e1)[j1.1]'(by simp [pairIntFacts]) =
      (pairIntFacts C e2)[j2.1]'(by simp [pairIntFacts]) →
      e1 = e2 ∧ j1.1 = j2.1 := by
    intro e1 e2 j1 j2 heq
    simp only [pairIntFacts, List.getElem_map, List.getElem_finRange, Fin.val_cast] at heq
    have hlab : (C.mid (edgeOfPair C e1))[j1.1] = (C.mid (edgeOfPair C e2))[j2.1] :=
      congrArg Fact.label heq
    have hedge_eq : edgeOfPair C e1 = edgeOfPair C e2 := by
      apply Classical.byContradiction
      intro hne
      exact mid_disjoint_of_ne hch C hne (List.getElem_mem _) (by rw [hlab]; exact List.getElem_mem _)
    have hj_eq : j1.1 = j2.1 := by
      have hnodup_cw := hch.1 (cycleWord C (edgeOfPair C e1)) (cycleWord_mem C _)
      rcases cycleWord_first_last C (edgeOfPair C e1) with ⟨a, b, hwi, _⟩
      rw [hwi] at hnodup_cw
      have hnodup_mid : (C.mid (edgeOfPair C e1)).Nodup :=
        (List.nodup_append.mp (List.nodup_cons.mp hnodup_cw).2).1
      have hget_eq : ∀ {l1 l2 : List α} (hl : l1 = l2) {i : Nat} (h1 : i < l1.length) (h2 : i < l2.length),
          l1[i]'h1 = l2[i]'h2 := by intro l1 l2 hl; subst hl; intro i _ _; rfl
      have hj2_lt : j2.1 < (C.mid (edgeOfPair C e1)).length := by
        have := congrArg (fun x => (C.mid x).length) hedge_eq; omega
      have hlab' : (C.mid (edgeOfPair C e1))[j1.1]'j1.2 = (C.mid (edgeOfPair C e1))[j2.1]'hj2_lt :=
        hlab.trans (hget_eq (congrArg C.mid hedge_eq.symm) j2.2 hj2_lt)
      exact nodup_getElem_inj hnodup_mid j1.2 hj2_lt hlab'
    refine ⟨?_, hj_eq⟩
    by_cases hj0 : j1.1 = 0
    · by_cases hlast : j1.1 + 1 = (C.mid (edgeOfPair C e1)).length
      · have htail := congrArg Fact.tail heq
        have hj20 : j2.1 = 0 := by omega
        simp only [hj0, hj20, ite_true] at htail
        have hge := (mainId_eq_iff C _ _).mp (GadNode.main.inj htail)
        have hgr : groupOfVal C.k (pairFirst C e1).1 true = groupOfVal C.k (pairFirst C e2).1 true :=
          glueEq_groupOf C hge
        have hne_mid : C.mid (edgeOfPair C e1) ≠ [] := by
          intro hnil; have hj1 := j1.2; have h0 : (C.mid (edgeOfPair C e1)).length = 0 := by rw [hnil]; rfl
          omega
        have hv_eq : (edgeOfPair C e1).1 = (edgeOfPair C e2).1 := congrArg Fin.val hedge_eq
        rcases pair_spec C e1 with ⟨h1, he1, hf1, _⟩ | ⟨h1a, h1b, he1, ⟨hf1, _⟩ | ⟨_, hf1, _⟩⟩ |
          ⟨h1, he1, hf1, _⟩ | ⟨h1, he1, hf1, _⟩ | ⟨h1, he1, hf1, _⟩ | ⟨h1, he1, hf1, _⟩ <;>
        rcases pair_spec C e2 with ⟨h2, he2, hf2, _⟩ | ⟨h2a, h2b, he2, ⟨hf2, _⟩ | ⟨_, hf2, _⟩⟩ |
          ⟨h2, he2, hf2, _⟩ | ⟨h2, he2, hf2, _⟩ | ⟨h2, he2, hf2, _⟩ | ⟨h2, he2, hf2, _⟩
        all_goals try (exact Fin.ext (by omega))
        all_goals try omega
        all_goals try (
          rw [hf1, hf2] at hgr
          first
          | (rw [groupOfVal_true_0] at hgr)
          | (rw [groupOfVal_true_k1] at hgr)
          | (rw [groupOfVal_true_k3] at hgr)
          | (rw [groupOfVal_true_k4] at hgr)
          | (rw [groupOfVal_true_mid (by omega) (by omega)] at hgr)
          first
          | (rw [groupOfVal_true_0] at hgr)
          | (rw [groupOfVal_true_k1] at hgr)
          | (rw [groupOfVal_true_k3] at hgr)
          | (rw [groupOfVal_true_k4] at hgr)
          | (rw [groupOfVal_true_mid (by omega) (by omega)] at hgr)
          omega)
        · have hmid1 : C.mid ⟨1, by omega⟩ ≠ [] := by
            have : edgeOfPair C e1 = ⟨1, by omega⟩ := Fin.ext he1
            rw [← this]; exact hne_mid
          have hpt := glueEq_eq_of_group2_mid1_ne C hmid1 (by unfold groupOf; dsimp only; rw [hf1, groupOfVal_true_k1]) hge
          have hval := congrArg (fun p => p.1.1) hpt; dsimp only at hval; omega
        · have hmid1 : C.mid ⟨1, by omega⟩ ≠ [] := by
            have : edgeOfPair C e1 = ⟨1, by omega⟩ := Fin.ext he1
            rw [← this]; exact hne_mid
          have hpt := glueEq_eq_of_group2_mid1_ne C hmid1 (by unfold groupOf; dsimp only; rw [hf1, groupOfVal_true_k3]) hge
          have hval := congrArg (fun p => p.1.1) hpt; dsimp only at hval; omega
      · have hhead := congrArg Fact.head heq
        have hlen_eq : (C.mid (edgeOfPair C e1)).length = (C.mid (edgeOfPair C e2)).length := by
          rw [hedge_eq]
        have hlast2 : ¬ (j2.1 + 1 = (C.mid (edgeOfPair C e2)).length) := by omega
        simp only [hlast, hlast2, ite_false] at hhead
        exact Fin.ext (GadNode.mid.inj hhead).1
    · have htail := congrArg Fact.tail heq
      have hj20 : j2.1 ≠ 0 := by omega
      simp only [hj0, hj20, ite_false] at htail
      exact Fin.ext (GadNode.mid.inj htail).1
  have hmain_nodup : (mainFact C ⟨0, by omega⟩ :: mainFact C ⟨C.k + 4, by omega⟩ :: gadMainFacts C).Nodup := by
    have hgmf_nodup : (gadMainFacts C).Nodup := by
      unfold gadMainFacts
      exact nodup_map_of_inj (fun a b hab => by
        have := congrArg Fin.val (mainFact_inj C hab); exact Fin.ext (by dsimp only at this; omega))
        (List.nodup_finRange _)
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, hgmf_nodup⟩
    · simp only [List.mem_cons, gadMainFacts, List.mem_map]
      rintro (heq | ⟨i, _, heq⟩)
      · have := congrArg Fin.val (mainFact_inj C heq); dsimp only at this; omega
      · have := congrArg Fin.val (mainFact_inj C heq); dsimp only at this; omega
    · simp only [gadMainFacts, List.mem_map]
      rintro ⟨i, _, heq⟩
      have hi2 := i.2
      have := congrArg Fin.val (mainFact_inj C heq); dsimp only at this; omega
  have hint_nodup : (allIntFacts C).Nodup := by
    unfold allIntFacts
    refine nodup_flatMap_of (List.nodup_finRange _) ?_ ?_
    · intro e _
      unfold pairIntFacts
      exact nodup_map_of_inj (fun j1 j2 heq => by
        have h := hint_inj e e j1 j2 (by simpa [pairIntFacts] using heq)
        exact Fin.ext h.2) (List.nodup_finRange _)
    · intro e1 _ e2 _ hne f hf1 hf2
      simp only [pairIntFacts, List.mem_map] at hf1 hf2
      rcases hf1 with ⟨j1, _, rfl⟩
      rcases hf2 with ⟨j2, _, heq⟩
      have h := hint_inj e1 e2 j1 j2 (by simpa [pairIntFacts] using heq.symm)
      exact hne h.1
  have hdisj : ∀ f ∈ mainFact C ⟨0, by omega⟩ :: mainFact C ⟨C.k + 4, by omega⟩ :: gadMainFacts C,
      f ∉ allIntFacts C := by
    intro f hfm hfi
    simp only [allIntFacts, List.mem_flatMap, pairIntFacts, List.mem_map] at hfi
    rcases hfi with ⟨e, _, j, _, rfl⟩
    simp only [List.mem_cons, gadMainFacts, List.mem_map] at hfm
    rcases hfm with heq | heq | ⟨i, _, heq⟩
    · exact mainLabel_ne_mid hch C ⟨0, by omega⟩ (edgeOfPair C e) (List.getElem_mem _)
        (congrArg Fact.label heq.symm)
    · exact mainLabel_ne_mid hch C ⟨C.k + 4, by omega⟩ (edgeOfPair C e) (List.getElem_mem _)
        (congrArg Fact.label heq.symm)
    · exact mainLabel_ne_mid hch C ⟨i.1 + 1, by omega⟩ (edgeOfPair C e) (List.getElem_mem _)
        (congrArg Fact.label heq)
  have hcomp_eq : compDB C = (mainFact C ⟨0, by omega⟩ :: mainFact C ⟨C.k + 4, by omega⟩ :: gadMainFacts C) ++ allIntFacts C := rfl
  rw [hcomp_eq, List.nodup_append]
  exact ⟨hmain_nodup, hint_nodup, fun f hfm g hfi heq => hdisj f hfm (heq ▸ hfi)⟩

theorem gadDB_nodup (hch : IsChainLanguage L) (C : OrientedOddCycle L) :
    (gadDB C).Nodup :=
  (List.nodup_cons.mp (List.nodup_cons.mp (compDB_nodup hch C)).2).2

/-- The constructed `PreGadget GadNode α` for `C`. -/
def uniformPreGadget (hch : IsChainLanguage L) (C : OrientedOddCycle L) : PreGadget GadNode α where
  D := gadDB C
  t_in := gadTIn C
  t_out := gadTOut C
  a := C.v ⟨0, by have := C.hk_ge; omega⟩
  nodup := gadDB_nodup hch C
  distinct := (gadDB_preGadget_heads C).1
  in_no_head := (gadDB_preGadget_heads C).2.1
  out_no_head := (gadDB_preGadget_heads C).2.2

/-- The cycle word for `edgeOfPair C e` equals `mainLabel (pairFirst e) :: (mid ++ [mainLabel (pairLast e)])`. -/
theorem cycleWord_edgeOfPair_eq (C : OrientedOddCycle L) (e : Fin (C.k + 4)) :
    cycleWord C (edgeOfPair C e) =
      mainLabel C (pairFirst C e) :: (C.mid (edgeOfPair C e) ++ [mainLabel C (pairLast C e)]) := by
  have hk := C.hk_ge
  have hml_lt : ∀ p : Fin (C.k + 5), p.1 < C.k + 3 →
      mainLabel C p = C.v ⟨p.1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
    intro p hp; unfold mainLabel; simp only [hp, ite_true]
  have hml_k3 : ∀ p : Fin (C.k + 5), p.1 = C.k + 3 → mainLabel C p = C.v ⟨1, by omega⟩ := by
    intro p hp; unfold mainLabel; simp only [hp, show ¬ (C.k + 3 < C.k + 3) by omega, ite_false, ite_true]
  have hml_k4 : ∀ p : Fin (C.k + 5), p.1 = C.k + 4 → mainLabel C p = C.v ⟨0, by omega⟩ := by
    intro p hp; unfold mainLabel
    simp only [hp, show ¬ (C.k + 4 < C.k + 3) by omega, show C.k + 4 ≠ C.k + 3 by omega, ite_false]
  unfold cycleWord
  rcases pair_spec C e with ⟨h0, he, hf, hl⟩ | ⟨h1a, h1b, he, hfl⟩ |
    ⟨h1, he, hf, hl⟩ | ⟨h1, he, hf, hl⟩ | ⟨h1, he, hf, hl⟩ | ⟨h1, he, hf, hl⟩
  · have heq : edgeOfPair C e = ⟨0, by omega⟩ := Fin.ext he
    rw [heq, C.dir0, hml_lt _ (by omega), hml_lt _ (by omega)]
    simp only [ite_true, hf, hl, Nat.zero_mod, Nat.zero_add]
  · have heq : edgeOfPair C e = ⟨e.1, h1b⟩ := Fin.ext he
    rw [heq, hml_lt _ (by rcases hfl with ⟨hf, _⟩ | ⟨_, hf, _⟩ <;> omega),
        hml_lt _ (by rcases hfl with ⟨_, hl⟩ | ⟨_, _, hl⟩ <;> omega)]
    cases hd : C.dir ⟨e.1, h1b⟩
    · have hpf : (pairFirst C e).1 = e.1 + 1 := by simp [pairFirst, h1b, hd]
      have hpl : (pairLast C e).1 = e.1 := by simp [pairLast, h1b, hd]
      simp only [Bool.false_eq_true, ite_false, hpf, hpl, Nat.mod_eq_of_lt h1b]
    · have hpf : (pairFirst C e).1 = e.1 := by simp [pairFirst, h1b, hd]
      have hpl : (pairLast C e).1 = e.1 + 1 := by simp [pairLast, h1b, hd]
      simp only [ite_true, hpf, hpl, Nat.mod_eq_of_lt h1b]
  · have heq : edgeOfPair C e = ⟨0, by omega⟩ := Fin.ext he
    rw [heq, C.dir0, hml_lt _ (by omega), hml_lt _ (by omega)]
    simp only [ite_true, hf, hl, Nat.mod_self, Nat.zero_add, Nat.add_mod_left]
  · have heq : edgeOfPair C e = ⟨1, by omega⟩ := Fin.ext he
    rw [heq, C.dir1, hml_lt _ (by omega), hml_lt _ (by omega)]
    simp only [ite_true, hf, hl, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < C.k)]
  · have heq : edgeOfPair C e = ⟨1, by omega⟩ := Fin.ext he
    rw [heq, C.dir1, hml_k3 _ hf, hml_lt _ (by omega)]
    simp only [ite_true, hl, Nat.add_mod_left]
  · have heq : edgeOfPair C e = ⟨0, by omega⟩ := Fin.ext he
    rw [heq, C.dir0, hml_k4 _ hf, hml_k3 _ hl]
    simp only [ite_true]
    congr 1; congr 1; congr 1; congr 1; apply Fin.ext; dsimp only
    exact Nat.mod_eq_of_lt (by omega)

/-- The intended match fact-list `M_e` for pair `e : Fin (C.k + 4)`. -/
def intendedMatch (C : OrientedOddCycle L) (e : Fin (C.k + 4)) : List (Fact GadNode α) :=
  mainFact C (pairFirst C e) :: (pairIntFacts C e ++ [mainFact C (pairLast C e)])

/-- Every intended pair `e : Fin (C.k + 4)` realizes an `L`-walk in `compDB C`
    with exact fact list `intendedMatch C e`. -/
theorem intendedMatch_isWalk (C : OrientedOddCycle L) (e : Fin (C.k + 4)) :
    L (cycleWord C (edgeOfPair C e)) ∧
    IsWalk (compDB C)
      (GadNode.main (mainId C (pairFirst C e, false)))
      (GadNode.main (mainId C (pairLast C e, true)))
      (cycleWord C (edgeOfPair C e))
      (intendedMatch C e) := by
  have hk := C.hk_ge
  refine ⟨cycleWord_mem C (edgeOfPair C e), ?_⟩
  have hmf_mem : ∀ p : Fin (C.k + 5), mainFact C p ∈ compDB C := by
    intro p
    simp only [compDB, gadDB, gadMainFacts, List.mem_cons, List.mem_append, List.mem_map]
    by_cases h0 : p.1 = 0
    · left; congr 1; exact Fin.ext h0
    · by_cases h4 : p.1 = C.k + 4
      · right; left; congr 1; exact Fin.ext h4
      · right; right; left
        refine ⟨⟨p.1 - 1, by omega⟩, List.mem_finRange _, ?_⟩
        congr 1; apply Fin.ext; dsimp only; omega
  have hcw_eq : cycleWord C (edgeOfPair C e) =
      mainLabel C (pairFirst C e) :: (C.mid (edgeOfPair C e) ++ [mainLabel C (pairLast C e)]) := by
    have hml_lt : ∀ p : Fin (C.k + 5), p.1 < C.k + 3 →
        mainLabel C p = C.v ⟨p.1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
      intro p hp; unfold mainLabel; simp only [hp, ite_true]
    have hml_k3 : ∀ p : Fin (C.k + 5), p.1 = C.k + 3 → mainLabel C p = C.v ⟨1, by omega⟩ := by
      intro p hp; unfold mainLabel; simp only [hp, show ¬ (C.k + 3 < C.k + 3) by omega, ite_false, ite_true]
    have hml_k4 : ∀ p : Fin (C.k + 5), p.1 = C.k + 4 → mainLabel C p = C.v ⟨0, by omega⟩ := by
      intro p hp; unfold mainLabel
      simp only [hp, show ¬ (C.k + 4 < C.k + 3) by omega, show C.k + 4 ≠ C.k + 3 by omega, ite_false]
    unfold cycleWord
    rcases pair_spec C e with ⟨h0, he, hf, hl⟩ | ⟨h1a, h1b, he, hfl⟩ |
      ⟨h1, he, hf, hl⟩ | ⟨h1, he, hf, hl⟩ | ⟨h1, he, hf, hl⟩ | ⟨h1, he, hf, hl⟩
    · have heq : edgeOfPair C e = ⟨0, by omega⟩ := Fin.ext he
      rw [heq, C.dir0, hml_lt _ (by omega), hml_lt _ (by omega)]
      simp only [ite_true, hf, hl, Nat.zero_mod, Nat.zero_add]
    · have heq : edgeOfPair C e = ⟨e.1, h1b⟩ := Fin.ext he
      rw [heq, hml_lt _ (by rcases hfl with ⟨hf, _⟩ | ⟨_, hf, _⟩ <;> omega),
          hml_lt _ (by rcases hfl with ⟨_, hl⟩ | ⟨_, _, hl⟩ <;> omega)]
      cases hd : C.dir ⟨e.1, h1b⟩
      · have hpf : (pairFirst C e).1 = e.1 + 1 := by simp [pairFirst, h1b, hd]
        have hpl : (pairLast C e).1 = e.1 := by simp [pairLast, h1b, hd]
        simp only [Bool.false_eq_true, ite_false, hpf, hpl, Nat.mod_eq_of_lt h1b]
      · have hpf : (pairFirst C e).1 = e.1 := by simp [pairFirst, h1b, hd]
        have hpl : (pairLast C e).1 = e.1 + 1 := by simp [pairLast, h1b, hd]
        simp only [ite_true, hpf, hpl, Nat.mod_eq_of_lt h1b]
    · have heq : edgeOfPair C e = ⟨0, by omega⟩ := Fin.ext he
      rw [heq, C.dir0, hml_lt _ (by omega), hml_lt _ (by omega)]
      simp only [ite_true, hf, hl, Nat.mod_self, Nat.zero_add, Nat.add_mod_left]
    · have heq : edgeOfPair C e = ⟨1, by omega⟩ := Fin.ext he
      rw [heq, C.dir1, hml_lt _ (by omega), hml_lt _ (by omega)]
      simp only [ite_true, hf, hl, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < C.k)]
    · have heq : edgeOfPair C e = ⟨1, by omega⟩ := Fin.ext he
      rw [heq, C.dir1, hml_k3 _ hf, hml_lt _ (by omega)]
      simp only [ite_true, hl, Nat.add_mod_left]
    · have heq : edgeOfPair C e = ⟨0, by omega⟩ := Fin.ext he
      rw [heq, C.dir0, hml_k4 _ hf, hml_k3 _ hl]
      simp only [ite_true]
      congr 1; congr 1; congr 1; congr 1; apply Fin.ext; dsimp only
      exact Nat.mod_eq_of_lt (by omega)
  rw [hcw_eq]
  unfold intendedMatch
  apply IsWalk.cons (hmf_mem (pairFirst C e))
  have hlast_walk : IsWalk (compDB C)
      (GadNode.main (mainId C (pairLast C e, false)))
      (GadNode.main (mainId C (pairLast C e, true)))
      [mainLabel C (pairLast C e)]
      [mainFact C (pairLast C e)] :=
    IsWalk.cons (hmf_mem (pairLast C e)) (IsWalk.nil _)
  cases hγ : C.mid (edgeOfPair C e) with
  | nil =>
    have hglue : mainId C (pairFirst C e, true) = mainId C (pairLast C e, false) :=
      (mainId_eq_iff C _ _).mpr (EqvCl.rel ⟨e, hγ, Or.inl ⟨rfl, rfl⟩⟩)
    have hpif_nil : pairIntFacts C e = [] :=
      List.eq_nil_of_length_eq_zero (by simp [pairIntFacts, hγ])
    rw [hpif_nil, List.nil_append, List.nil_append, hglue]
    exact hlast_walk
  | cons c cs =>
    have hwalk_from : ∀ (d t : Nat), t ≤ (C.mid (edgeOfPair C e)).length →
        (C.mid (edgeOfPair C e)).length - t = d →
        let u := if t = 0 then GadNode.main (mainId C (pairFirst C e, true))
                 else if t = (C.mid (edgeOfPair C e)).length then GadNode.main (mainId C (pairLast C e, false))
                 else GadNode.mid e.1 (t - 1)
        IsWalk (compDB C) u (GadNode.main (mainId C (pairLast C e, true)))
          ((C.mid (edgeOfPair C e)).drop t ++ [mainLabel C (pairLast C e)])
          ((pairIntFacts C e).drop t ++ [mainFact C (pairLast C e)]) := by
      intro d
      induction d with
      | zero =>
        intro t ht hdiff
        have hteq : t = (C.mid (edgeOfPair C e)).length := by omega
        have hlen_pos : 0 < (C.mid (edgeOfPair C e)).length := by rw [hγ]; simp
        have htne0 : t ≠ 0 := by omega
        dsimp only
        rw [ite_eq_right_iff.mpr (fun h => absurd h htne0),
            ite_eq_left_iff.mpr (fun h => absurd hteq h), hteq, List.drop_length, List.nil_append]
        have hpif_len : (pairIntFacts C e).length = (C.mid (edgeOfPair C e)).length := by
          simp [pairIntFacts]
        rw [← hpif_len, List.drop_length, List.nil_append]
        exact hlast_walk
      | succ d ih =>
        intro t ht hdiff
        have htlt : t < (C.mid (edgeOfPair C e)).length := by omega
        have hstep_mem : Fact.mk
            (if t = 0 then GadNode.main (mainId C (pairFirst C e, true)) else GadNode.mid e.1 (t - 1))
            ((C.mid (edgeOfPair C e))[t]'htlt)
            (if t + 1 = (C.mid (edgeOfPair C e)).length then GadNode.main (mainId C (pairLast C e, false))
             else GadNode.mid e.1 t) ∈ compDB C := by
          simp only [compDB, gadDB, allIntFacts, List.mem_cons, List.mem_append, List.mem_flatMap,
            pairIntFacts, List.mem_map]
          right; right; right
          refine ⟨e, List.mem_finRange _, ⟨t, htlt⟩, List.mem_finRange _, rfl⟩
        have hnext := ih (t + 1) (by omega) (by omega)
        have hdrop_mid : (C.mid (edgeOfPair C e)).drop t =
            (C.mid (edgeOfPair C e))[t]'htlt :: (C.mid (edgeOfPair C e)).drop (t + 1) :=
          List.drop_eq_getElem_cons htlt
        have hpif_lt : t < (pairIntFacts C e).length := by simp [pairIntFacts]; exact htlt
        have hdrop_pif : (pairIntFacts C e).drop t =
            (pairIntFacts C e)[t]'hpif_lt :: (pairIntFacts C e).drop (t + 1) :=
          List.drop_eq_getElem_cons hpif_lt
        have hpif_get : (pairIntFacts C e)[t]'hpif_lt =
            Fact.mk
              (if t = 0 then GadNode.main (mainId C (pairFirst C e, true)) else GadNode.mid e.1 (t - 1))
              ((C.mid (edgeOfPair C e))[t]'htlt)
              (if t + 1 = (C.mid (edgeOfPair C e)).length then GadNode.main (mainId C (pairLast C e, false))
               else GadNode.mid e.1 t) := by
          simp [pairIntFacts]
        dsimp only at hnext ⊢
        rw [hdrop_mid, hdrop_pif, hpif_get, List.cons_append, List.cons_append]
        have htne_len : t ≠ (C.mid (edgeOfPair C e)).length := by omega
        have ht1ne0 : t + 1 ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h ht1ne0), Nat.add_sub_cancel] at hnext
        have hhead_u : (if t = 0 then GadNode.main (mainId C (pairFirst C e, true))
            else if t = (C.mid (edgeOfPair C e)).length then GadNode.main (mainId C (pairLast C e, false))
            else GadNode.mid e.1 (t - 1)) =
            (if t = 0 then GadNode.main (mainId C (pairFirst C e, true)) else GadNode.mid e.1 (t - 1)) := by
          by_cases ht0 : t = 0
          · simp [ht0]
          · simp [ht0, htne_len]
        rw [hhead_u]
        exact IsWalk.cons hstep_mem hnext
    have h0 := hwalk_from (C.mid (edgeOfPair C e)).length 0 (Nat.zero_le _) (Nat.sub_zero _)
    simpa [hγ] using h0

/-- Every fact in `compDB C` is either a main fact or an internal path fact. -/
theorem mem_compDB_cases (C : OrientedOddCycle L) {f : Fact GadNode α} (hf : f ∈ compDB C) :
    (∃ p : Fin (C.k + 5), f = mainFact C p) ∨
    (∃ e : Fin (C.k + 4), ∃ j : Fin (C.mid (edgeOfPair C e)).length,
      f = (pairIntFacts C e)[j.1]'(by simp [pairIntFacts])) := by
  simp only [compDB, gadDB, gadMainFacts, allIntFacts, List.mem_cons, List.mem_append,
    List.mem_map, List.mem_flatMap] at hf
  rcases hf with rfl | rfl | ⟨i, _, rfl⟩ | ⟨e, _, hfp⟩
  · exact Or.inl ⟨⟨0, by omega⟩, rfl⟩
  · exact Or.inl ⟨⟨C.k + 4, by omega⟩, rfl⟩
  · exact Or.inl ⟨⟨i.1 + 1, by omega⟩, rfl⟩
  · simp only [pairIntFacts, List.mem_map] at hfp
    rcases hfp with ⟨j, _, rfl⟩
    exact Or.inr ⟨e, j, by simp [pairIntFacts]⟩

/-- Every fact in `compDB C` has label in `InCycleAlphabet C`. -/
theorem compDB_label_in_cycleAlphabet (C : OrientedOddCycle L) {f : Fact GadNode α}
    (hf : f ∈ compDB C) : InCycleAlphabet C f.label := by
  rcases mem_compDB_cases C hf with ⟨p, rfl⟩ | ⟨e, j, rfl⟩
  · left
    unfold mainFact mainLabel
    by_cases h1 : p.1 < C.k + 3
    · simp only [h1, ite_true]; exact ⟨_, rfl⟩
    · by_cases h2 : p.1 = C.k + 3
      · exact ⟨⟨1, by have := C.hk_ge; omega⟩, by simp only [h1, ite_false]; simp [h2]⟩
      · exact ⟨⟨0, by have := C.hk_ge; omega⟩, by simp only [h1, ite_false]; simp [h2]⟩
  · right
    refine ⟨edgeOfPair C e, ?_⟩
    simp only [pairIntFacts, List.getElem_map, List.getElem_finRange]
    exact List.getElem_mem _

/-- Every letter in the label of a walk in `compDB C` lies in `InCycleAlphabet C`. -/
theorem walk_compDB_labels_in_cycleAlphabet (C : OrientedOddCycle L)
    {u v : GadNode} {w : List α} {fs : List (Fact GadNode α)}
    (hw : IsWalk (compDB C) u v w fs) : ∀ c ∈ w, InCycleAlphabet C c := by
  induction hw with
  | nil _ => intro c hc; simp at hc
  | cons hf _ ih =>
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hrest
    · exact compDB_label_in_cycleAlphabet C hf
    · exact ih c hrest

/-- Cut invariant: if `1 ≤ e ≤ C.k` and `C.mid (edgeOfPair C ⟨e, _⟩) ≠ []`,
    then `EqvCl (GlueStep C)` never crosses between `p ≤ e` and `p ≥ e + 1` in Group 3. -/
theorem glueEq_cut_mid (C : OrientedOddCycle L) (e0 : Nat) (he1 : 1 ≤ e0) (he2 : e0 ≤ C.k)
    (hmid : C.mid (edgeOfPair C ⟨e0, by omega⟩) ≠ [])
    {x y : EndPt C.k} (hg : groupOf C.k x = 3) (h : EqvCl (GlueStep C) x y) :
    (x.1.1 ≤ e0) ↔ (y.1.1 ≤ e0) := by
  have hk := C.hk_ge
  have hstep : ∀ a b : EndPt C.k, groupOf C.k a = 3 → GlueStep C a b →
      (a.1.1 ≤ e0 ↔ b.1.1 ≤ e0) := by
    intro a b hga ⟨e, hme, hcase⟩
    have haux : ∀ (he_grp : groupOf C.k (pairFirst C e, true) = 3),
        ((pairFirst C e).1 ≤ e0 ↔ (pairLast C e).1 ≤ e0) := by
      intro hg'
      unfold groupOf at hg'
      rcases pair_spec C e with ⟨h0, _, hf, hl⟩ | ⟨h1a, h1b, _, ⟨hf, hl⟩ | ⟨_, hf, hl⟩⟩ |
        ⟨h1, _, hf, hl⟩ | ⟨h1, _, hf, hl⟩ | ⟨h1, _, hf, hl⟩ | ⟨h1, _, hf, hl⟩
      · rw [hf, groupOfVal_true_0] at hg'; omega
      · have hne : e.1 ≠ e0 := by
          intro heq; have : e = ⟨e0, by omega⟩ := Fin.ext heq; rw [this] at hme; exact hmid hme
        omega
      · have hne : e.1 ≠ e0 := by
          intro heq; have : e = ⟨e0, by omega⟩ := Fin.ext heq; rw [this] at hme; exact hmid hme
        omega
      · have hne : e.1 ≠ e0 := by
          intro heq; have : e = ⟨e0, by omega⟩ := Fin.ext heq; rw [this] at hme; exact hmid hme
        omega
      · rw [hf, groupOfVal_true_k1] at hg'; omega
      · rw [hf, groupOfVal_true_k3] at hg'; omega
      · rw [hf, groupOfVal_true_k4] at hg'; omega
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact haux hga
    · have hg' : groupOf C.k (pairFirst C e, true) = 3 := by rw [groupOf_pair C e]; exact hga
      exact (haux hg').symm
  induction h with
  | rel hs => exact hstep _ _ hg hs
  | refl _ => exact Iff.rfl
  | @symm a b h1 ih => exact (ih ((glueEq_groupOf C h1).trans hg)).symm
  | @trans a b c h1 _ ih1 ih2 =>
    exact (ih1 hg).trans (ih2 ((glueEq_groupOf C h1).symm.trans hg))

/-- Uniqueness of main fact entering `mainId (pairFirst e, true)` with label `mainLabel (pairFirst e)`
    when `C.mid (edgeOfPair e) ≠ []`. -/
theorem unique_first_mainFact (C : OrientedOddCycle L) (e : Fin (C.k + 4))
    (hmid : C.mid (edgeOfPair C e) ≠ [])
    {p : Fin (C.k + 5)}
    (hhead : mainId C (p, true) = mainId C (pairFirst C e, true))
    (hlab : mainLabel C p = mainLabel C (pairFirst C e)) :
    p = pairFirst C e := by
  have hk := C.hk_ge
  have hge := (mainId_eq_iff C _ _).mp hhead
  have hgr : groupOfVal C.k p.1 true = groupOfVal C.k (pairFirst C e).1 true := glueEq_groupOf C hge
  rcases pair_spec C e with ⟨h0, he, hf, _⟩ | ⟨h1a, h1b, he, ⟨hf, _⟩ | ⟨_, hf, _⟩⟩ |
    ⟨h1, he, hf, _⟩ | ⟨h1, he, hf, _⟩ | ⟨h1, he, hf, _⟩ | ⟨h1, he, hf, _⟩
  · rw [hf, groupOfVal_true_0] at hgr
    rcases groupOfVal_true_cases p.2 with ⟨hp, _⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩
    · exact Fin.ext (by omega)
    all_goals (rw [hg] at hgr; omega)
  · rw [hf, groupOfVal_true_mid (p := e.1) h1a (by omega)] at hgr
    rcases groupOfVal_true_cases p.2 with ⟨_, hg⟩ | ⟨hp1, hp2, _⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩
    · rw [hg] at hgr; omega
    · have hlp : mainLabel C p = C.v ⟨p.1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
        unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
      have hlf : mainLabel C (pairFirst C e) = C.v ⟨(pairFirst C e).1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
        unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
      rw [hlp, hlf] at hlab
      have hmod := congrArg Fin.val (C.inj _ _ hlab); dsimp only at hmod
      by_cases hpk : p.1 = C.k
      · rw [hpk, Nat.mod_self, hf, Nat.mod_eq_of_lt h1b] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega), hf, Nat.mod_eq_of_lt h1b] at hmod
        exact Fin.ext (by omega)
    all_goals (rw [hg] at hgr; omega)
  · rw [hf, groupOfVal_true_mid (p := e.1 + 1) (by omega) (by omega)] at hgr
    rcases groupOfVal_true_cases p.2 with ⟨_, hg⟩ | ⟨hp1, hp2, _⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩
    · rw [hg] at hgr; omega
    · have hlp : mainLabel C p = C.v ⟨p.1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
        unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
      have hlf : mainLabel C (pairFirst C e) = C.v ⟨(pairFirst C e).1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
        unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
      rw [hlp, hlf] at hlab
      have hmod := congrArg Fin.val (C.inj _ _ hlab); dsimp only at hmod
      by_cases hpk : p.1 = C.k <;> by_cases hfk : (pairFirst C e).1 = C.k
      · exact Fin.ext (by omega)
      · rw [hpk, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [hfk, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        exact Fin.ext hmod
    all_goals (rw [hg] at hgr; omega)
  · rw [hf, groupOfVal_true_mid (p := C.k) (by omega) (by omega)] at hgr
    rcases groupOfVal_true_cases p.2 with ⟨_, hg⟩ | ⟨hp1, hp2, _⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩
    · rw [hg] at hgr; omega
    · have hlp : mainLabel C p = C.v ⟨p.1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
        unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
      have hlf : mainLabel C (pairFirst C e) = C.v ⟨(pairFirst C e).1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
        unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
      rw [hlp, hlf] at hlab
      have hmod := congrArg Fin.val (C.inj _ _ hlab); dsimp only at hmod
      by_cases hpk : p.1 = C.k
      · exact Fin.ext (by omega)
      · rw [hf, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    all_goals (rw [hg] at hgr; omega)
  · have hmid1 : C.mid ⟨1, by omega⟩ ≠ [] := by
      have : edgeOfPair C e = ⟨1, by omega⟩ := Fin.ext he
      rw [← this]; exact hmid
    have hpt := glueEq_eq_of_group2_mid1_ne C hmid1
      (by unfold groupOf; dsimp only; rw [hgr, hf, groupOfVal_true_k1]) hge
    exact congrArg Prod.fst hpt
  · have hmid1 : C.mid ⟨1, by omega⟩ ≠ [] := by
      have : edgeOfPair C e = ⟨1, by omega⟩ := Fin.ext he
      rw [← this]; exact hmid
    have hpt := glueEq_eq_of_group2_mid1_ne C hmid1
      (by unfold groupOf; dsimp only; rw [hgr, hf, groupOfVal_true_k3]) hge
    exact congrArg Prod.fst hpt
  · rw [hf, groupOfVal_true_k4] at hgr
    rcases groupOfVal_true_cases p.2 with ⟨_, hg⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨hp, _⟩
    · rw [hg] at hgr; omega
    · rw [hg] at hgr; omega
    · rw [hg] at hgr; omega
    · rw [hg] at hgr; omega
    · rw [hg] at hgr; omega
    · exact Fin.ext (by omega)

/-- Uniqueness of main fact leaving `mainId (pairLast e, false)` with label `mainLabel (pairLast e)`. -/
theorem unique_last_mainFact (C : OrientedOddCycle L) (e : Fin (C.k + 4))
    {q : Fin (C.k + 5)}
    (htail : mainId C (q, false) = mainId C (pairLast C e, false))
    (hlab : mainLabel C q = mainLabel C (pairLast C e)) :
    q = pairLast C e := by
  have hk := C.hk_ge
  have hge := (mainId_eq_iff C _ _).mp htail
  have hgr : groupOfVal C.k q.1 false = groupOfVal C.k (pairLast C e).1 false := glueEq_groupOf C hge
  rcases pair_spec C e with ⟨h0, _, _, hl⟩ | ⟨h1a, h1b, _, ⟨_, hl⟩ | ⟨hge2, _, hl⟩⟩ |
    ⟨h1, _, _, hl⟩ | ⟨h1, _, _, hl⟩ | ⟨h1, _, _, hl⟩ | ⟨h1, _, _, hl⟩
  · rw [hl, groupOfVal_false_1] at hgr
    rcases groupOfVal_false_cases q.2 with ⟨_, hg⟩ | ⟨hq, _⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩
    · rw [hg] at hgr; omega
    · exact Fin.ext (by omega)
    all_goals (rw [hg] at hgr; omega)
  · rw [hl, groupOfVal_false_mid (p := e.1 + 1) (by omega) (by omega)] at hgr
    rcases groupOfVal_false_cases q.2 with ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨hq1, hq2, _⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩
    · rw [hg] at hgr; omega
    · rw [hg] at hgr; omega
    · have hlq : mainLabel C q = C.v ⟨q.1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
        unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
      have hll : mainLabel C (pairLast C e) = C.v ⟨(pairLast C e).1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
        unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
      rw [hlq, hll] at hlab
      have hmod := congrArg Fin.val (C.inj _ _ hlab); dsimp only at hmod
      -- Both q.1 and (pairLast C e).1 lie in [2, C.k + 1], which has C.k distinct residues mod C.k!
      have hmod_inj : ∀ a b : Nat, 2 ≤ a → a ≤ C.k + 1 → 2 ≤ b → b ≤ C.k + 1 → a % C.k = b % C.k → a = b := by
        intro a b ha1 ha2 hb1 hb2 hab
        by_cases hak : a < C.k <;> by_cases hbk : b < C.k
        · rw [Nat.mod_eq_of_lt hak, Nat.mod_eq_of_lt hbk] at hab; exact hab
        · rw [Nat.mod_eq_of_lt hak, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hab; omega
        · rw [Nat.mod_eq_of_lt hbk, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hab; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hab; omega
      exact Fin.ext (hmod_inj q.1 (pairLast C e).1 hq1 hq2 (by omega) (by omega) hmod)
    all_goals (rw [hg] at hgr; omega)
  · rw [hl, groupOfVal_false_mid (p := e.1) hge2 (by omega)] at hgr
    rcases groupOfVal_false_cases q.2 with ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨hq1, hq2, _⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩
    · rw [hg] at hgr; omega
    · rw [hg] at hgr; omega
    · have hlq : mainLabel C q = C.v ⟨q.1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
        unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
      have hll : mainLabel C (pairLast C e) = C.v ⟨(pairLast C e).1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
        unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
      rw [hlq, hll] at hlab
      have hmod := congrArg Fin.val (C.inj _ _ hlab); dsimp only at hmod
      have hmod_inj : ∀ a b : Nat, 2 ≤ a → a ≤ C.k + 1 → 2 ≤ b → b ≤ C.k + 1 → a % C.k = b % C.k → a = b := by
        intro a b ha1 ha2 hb1 hb2 hab
        by_cases hak : a < C.k <;> by_cases hbk : b < C.k
        · rw [Nat.mod_eq_of_lt hak, Nat.mod_eq_of_lt hbk] at hab; exact hab
        · rw [Nat.mod_eq_of_lt hak, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hab; omega
        · rw [Nat.mod_eq_of_lt hbk, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hab; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hab; omega
      exact Fin.ext (hmod_inj q.1 (pairLast C e).1 hq1 hq2 (by omega) (by omega) hmod)
    all_goals (rw [hg] at hgr; omega)
  · rw [hl, groupOfVal_false_mid (p := C.k + 1) (by omega) (by omega)] at hgr
    rcases groupOfVal_false_cases q.2 with ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨hq1, hq2, _⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩
    · rw [hg] at hgr; omega
    · rw [hg] at hgr; omega
    · have hlq : mainLabel C q = C.v ⟨q.1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
        unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
      have hll : mainLabel C (pairLast C e) = C.v ⟨(pairLast C e).1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
        unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
      rw [hlq, hll] at hlab
      have hmod := congrArg Fin.val (C.inj _ _ hlab); dsimp only at hmod
      have hmod_inj : ∀ a b : Nat, 2 ≤ a → a ≤ C.k + 1 → 2 ≤ b → b ≤ C.k + 1 → a % C.k = b % C.k → a = b := by
        intro a b ha1 ha2 hb1 hb2 hab
        by_cases hak : a < C.k <;> by_cases hbk : b < C.k
        · rw [Nat.mod_eq_of_lt hak, Nat.mod_eq_of_lt hbk] at hab; exact hab
        · rw [Nat.mod_eq_of_lt hak, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hab; omega
        · rw [Nat.mod_eq_of_lt hbk, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hab; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hab; omega
      exact Fin.ext (hmod_inj q.1 (pairLast C e).1 hq1 hq2 (by omega) (by omega) hmod)
    all_goals (rw [hg] at hgr; omega)
  · rw [hl, groupOfVal_false_k2] at hgr
    rcases groupOfVal_false_cases q.2 with ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, _, hg⟩ | ⟨hq, _⟩ | ⟨_, hg⟩ | ⟨_, hg⟩
    · rw [hg] at hgr; omega
    · rw [hg] at hgr; omega
    · rw [hg] at hgr; omega
    · exact Fin.ext (by omega)
    all_goals (rw [hg] at hgr; omega)
  · rw [hl, groupOfVal_false_k2] at hgr
    rcases groupOfVal_false_cases q.2 with ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, _, hg⟩ | ⟨hq, _⟩ | ⟨_, hg⟩ | ⟨_, hg⟩
    · rw [hg] at hgr; omega
    · rw [hg] at hgr; omega
    · rw [hg] at hgr; omega
    · exact Fin.ext (by omega)
    all_goals (rw [hg] at hgr; omega)
  · rw [hl, groupOfVal_false_k3] at hgr
    rcases groupOfVal_false_cases q.2 with ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨hq, _⟩ | ⟨_, hg⟩
    · rw [hg] at hgr; omega
    · rw [hg] at hgr; omega
    · rw [hg] at hgr; omega
    · rw [hg] at hgr; omega
    · exact Fin.ext (by omega)
    · rw [hg] at hgr; omega

/-- **Exact Match Classification Theorem**:
    Every `L`-walk in `compDB C` traverses the exact same set of facts as `intendedMatch C e`
    for some intended pair `e : Fin (C.k + 4)`. -/
theorem walk_in_compDB_is_intended
    (hif : IsInfixFree L) (hch : IsChainLanguage L) (C : OrientedOddCycle L)
    {u v : GadNode} {w : List α} {fs : List (Fact GadNode α)}
    (hLw : L w) (hw : IsWalk (compDB C) u v w fs) :
    ∃ e : Fin (C.k + 4), ∀ f : Fact GadNode α, f ∈ fs ↔ f ∈ intendedMatch C e := by
  have hk := C.hk_ge
  have hsub := walk_compDB_labels_in_cycleAlphabet C hw
  rcases word_over_cycle_alphabet hif hch C hLw hsub with
    ⟨i, hmid_ne, hw_eq⟩ | ⟨ia, ib, hw_eq, hadj⟩
  · -- Case A: w = cycleWord C i with C.mid i ≠ []
    rcases cycleWord_first_last C i with ⟨a, b, hwi, _⟩
    rw [hw_eq, hwi] at hw
    -- Decompose first step of walk
    cases hw with
    | @cons u0 v0 z0 _ _ fs_rest hf0 hrest =>
      -- Since C.mid i ≠ [], let γ = C.mid i; decompose hrest along γ ++ [b]
      have hmid_len : 0 < (C.mid i).length := by
        cases h : C.mid i with
        | nil => exact absurd h hmid_ne
        | cons _ _ => simp
      -- First edge of hrest has label (C.mid i)[0] ∈ C.mid i, so it must be an internal fact of some pair e with edgeOfPair C e = i!
      have hfirst_mid : ∃ e : Fin (C.k + 4), edgeOfPair C e = i ∧
          v0 = GadNode.main (mainId C (pairFirst C e, true)) ∧
          fs_rest = pairIntFacts C e ++ [mainFact C (pairLast C e)] := by
        -- Extract the first fact of hrest
        cases hγ : C.mid i with
        | nil => exact absurd hγ hmid_ne
        | cons c0 cs0 =>
          rw [hγ, List.cons_append] at hrest
          cases hrest with
          | @cons _ v1 _ _ _ fs_after hf1 hafter =>
            rcases mem_compDB_cases C hf1 with ⟨p1, hp1⟩ | ⟨e, j1, hj1⟩
            · exfalso
              have hlab1 : mainLabel C p1 = c0 := (congrArg Fact.label hp1).symm
              exact mainLabel_ne_mid hch C p1 i (by rw [hγ]; simp) hlab1
            · have hlab1 : (C.mid (edgeOfPair C e))[j1.1] = c0 := by
                have := congrArg Fact.label hj1
                simpa [pairIntFacts] using this.symm
              have he_eq : edgeOfPair C e = i := by
                apply Classical.byContradiction
                intro hne
                exact mid_disjoint_of_ne hch C hne (List.getElem_mem _)
                  (by rw [hlab1, hγ]; simp)
              have hj1_zero : j1.1 = 0 := by
                have hnodup_cw := hch.1 (cycleWord C i) (cycleWord_mem C i)
                rw [hwi] at hnodup_cw
                have hnodup_mid : (C.mid i).Nodup :=
                  (List.nodup_append.mp (List.nodup_cons.mp hnodup_cw).2).1
                have hj1_lt : j1.1 < (C.mid i).length := by rw [← he_eq]; exact j1.2
                have hget : (C.mid i)[j1.1]'hj1_lt = (C.mid i)[0]'hmid_len := by
                  have h1 : (C.mid i)[j1.1]'hj1_lt = (C.mid (edgeOfPair C e))[j1.1]'j1.2 := by
                    cases he_eq; rfl
                  rw [h1, hlab1]; simp [hγ]
                exact nodup_getElem_inj hnodup_mid hj1_lt hmid_len hget
              -- Now v0 = tail of hf1 = GadNode.main (mainId C (pairFirst C e, true))
              have hv0 : v0 = GadNode.main (mainId C (pairFirst C e, true)) := by
                have := congrArg Fact.tail hj1
                simpa [pairIntFacts, hj1_zero] using this
              refine ⟨e, he_eq, hv0, ?_⟩
              -- Prove by induction on remaining steps t = 1 .. (C.mid i).length that the rest of the walk
              -- is uniquely `(pairIntFacts C e).drop t ++ [mainFact C (pairLast C e)]`!
              have htail_unique : ∀ (d t : Nat) (htpos : 0 < t) (ht : t ≤ (C.mid (edgeOfPair C e)).length)
                  (hdiff : (C.mid (edgeOfPair C e)).length - t = d)
                  (cur : GadNode) (fs_cur : List (Fact GadNode α)),
                  (t = (C.mid (edgeOfPair C e)).length → cur = GadNode.main (mainId C (pairLast C e, false))) →
                  (t < (C.mid (edgeOfPair C e)).length → cur = GadNode.mid e.1 (t - 1)) →
                  IsWalk (compDB C) cur v ((C.mid (edgeOfPair C e)).drop t ++ [b]) fs_cur →
                  fs_cur = (pairIntFacts C e).drop t ++ [mainFact C (pairLast C e)] := by
                intro d
                induction d with
                | zero =>
                  intro t _ ht hdiff cur fs_cur hcur_end _ hw_cur
                  have hteq : t = (C.mid (edgeOfPair C e)).length := by omega
                  have hcur := hcur_end hteq
                  rw [hteq, List.drop_length, List.nil_append] at hw_cur
                  cases hw_cur with
                  | cons hflast hnil =>
                    cases hnil with
                    | nil _ =>
                      have hpif_len : (pairIntFacts C e).length = (C.mid (edgeOfPair C e)).length := by
                        simp [pairIntFacts]
                      rw [hteq, ← hpif_len, List.drop_length, List.nil_append]
                      rcases mem_compDB_cases C hflast with ⟨qlast, hqlast⟩ | ⟨e', j', hj'⟩
                      · have hb_eq : b = mainLabel C (pairLast C e) := by
                          have hgl : ∀ (p q : α) (γ : List α), (p :: (γ ++ [q])).getLast? = some q := by
                            intro p q γ; induction γ generalizing p with
                            | nil => rfl
                            | cons x xs ih => simpa using ih x
                          have h1 := cycleWord_edgeOfPair_eq C e
                          rw [he_eq] at h1
                          have h2 := congrArg List.getLast? (hwi.symm.trans h1)
                          rw [hgl a b _, hgl (mainLabel C (pairFirst C e)) (mainLabel C (pairLast C e)) _] at h2
                          exact Option.some.inj h2
                        have htail_q : mainId C (qlast, false) = mainId C (pairLast C e, false) := by
                          have := congrArg Fact.tail hqlast
                          rw [hcur] at this
                          exact (GadNode.main.inj this).symm
                        have hlab_q : mainLabel C qlast = b := (congrArg Fact.label hqlast).symm
                        rw [hqlast]; congr 1
                        exact congrArg (mainFact C) (unique_last_mainFact C e htail_q (hlab_q.trans hb_eq))
                      · exfalso
                        have hlab_b : (C.mid (edgeOfPair C e'))[j'.1] = b := by
                          have := congrArg Fact.label hj'
                          simpa [pairIntFacts] using this.symm
                        rcases cycleWord_first_last C i with ⟨a', b', hwi', hfl'⟩
                        have hb_eq' : b = b' := by
                          have hgl : ∀ (p q : α) (γ : List α), (p :: (γ ++ [q])).getLast? = some q := by
                            intro p q γ; induction γ generalizing p with
                            | nil => rfl
                            | cons x xs ih => simpa using ih x
                          have := congrArg List.getLast? (hwi.symm.trans hwi')
                          rw [hgl a b _, hgl a' b' _] at this
                          exact Option.some.inj this
                        have hb_v : ∃ jv : Fin C.k, b = C.v jv := by
                          rw [hb_eq']
                          rcases hfl' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨_, rfl⟩
                        rcases hb_v with ⟨jv, hjv⟩
                        have htwo := cycleVertex_in_two_words C jv
                        rcases cycleWord_first_last C (edgeOfPair C e') with ⟨a1, b1, hwi1, _⟩
                        have hmem : C.v jv ∈ C.mid (edgeOfPair C e') := by
                          rw [← hjv, ← hlab_b]; exact List.getElem_mem _
                        have h1 := hch.2 _ (cycleWord_mem C _) a1 b1 _ hwi1 _ hmem _ (cycleWord_mem C jv) htwo.1
                        have h2 := hch.2 _ (cycleWord_mem C _) a1 b1 _ hwi1 _ hmem _ (cycleWord_mem C _) htwo.2.1
                        exact htwo.2.2 (h1.trans h2.symm)
                | succ d ih =>
                  intro t htpos ht hdiff cur fs_cur _ hcur_mid hw_cur
                  have htlt : t < (C.mid (edgeOfPair C e)).length := by omega
                  have hcur := hcur_mid htlt
                  have hdrop_mid : (C.mid (edgeOfPair C e)).drop t =
                      (C.mid (edgeOfPair C e))[t]'htlt :: (C.mid (edgeOfPair C e)).drop (t + 1) :=
                    List.drop_eq_getElem_cons htlt
                  rw [hdrop_mid, List.cons_append] at hw_cur
                  cases hw_cur with
                  | @cons _ nxt _ _ _ fs_nxt hf_step hw_nxt =>
                    rcases mem_compDB_cases C hf_step with ⟨p', hp'⟩ | ⟨e', j', hj'⟩
                    · exfalso
                      have := congrArg Fact.tail hp'
                      rw [hcur] at this
                      exact GadNode.noConfusion this
                    · have htail_e : (if j'.1 = 0 then GadNode.main (mainId C (pairFirst C e', true))
                          else GadNode.mid e'.1 (j'.1 - 1)) = GadNode.mid e.1 (t - 1) := by
                        have := congrArg Fact.tail hj'
                        rw [hcur] at this
                        simpa [pairIntFacts] using this.symm
                      by_cases hj'0 : j'.1 = 0
                      · simp only [hj'0, ite_true] at htail_e; exact GadNode.noConfusion htail_e
                      · simp only [hj'0, ite_false] at htail_e
                        rcases GadNode.mid.inj htail_e with ⟨he'_eq, hj'_eq⟩
                        have he'_fin : e' = e := Fin.ext he'_eq
                        have hj'_val : j'.1 = t := by omega
                        have hf_eq : Fact.mk cur ((C.mid (edgeOfPair C e))[t]'htlt) nxt =
                            (pairIntFacts C e)[t]'(by simp [pairIntFacts]; exact htlt) := by
                          rw [hj']
                          subst he'_fin
                          congr 1
                        have hnxt : nxt = if t + 1 = (C.mid (edgeOfPair C e)).length then
                            GadNode.main (mainId C (pairLast C e, false)) else GadNode.mid e.1 t := by
                          have := congrArg Fact.head hf_eq
                          simpa [pairIntFacts] using this
                        have hpif_lt : t < (pairIntFacts C e).length := by simp [pairIntFacts]; exact htlt
                        rw [List.drop_eq_getElem_cons hpif_lt, List.cons_append, hf_eq]
                        congr 1
                        exact ih (t + 1) (by omega) (by omega) (by omega) nxt fs_nxt
                          (fun h => by rw [hnxt, ite_eq_left_iff.mpr (fun hn => absurd h hn)])
                          (fun h => by rw [hnxt, ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel])
                          hw_nxt
              have hlen_ge1 : 1 ≤ (C.mid (edgeOfPair C e)).length := by rw [he_eq, hγ]; simp
              have htail1 := htail_unique ((C.mid (edgeOfPair C e)).length - 1) 1 (by omega) hlen_ge1 rfl v1 fs_after
                (fun h1 => by
                  have := congrArg Fact.head hj1
                  simpa [pairIntFacts, hj1_zero, h1] using this)
                (fun h1 => by
                  have := congrArg Fact.head hj1
                  have hne1 : ¬ (1 = (C.mid (edgeOfPair C e)).length) := by omega
                  simpa [pairIntFacts, hj1_zero, hne1] using this)
                (by
                  have hdrop1 : (C.mid (edgeOfPair C e)).drop 1 = cs0 := by rw [he_eq, hγ]; rfl
                  rw [hdrop1]; exact hafter)
              have hpif_pos : 0 < (pairIntFacts C e).length := by simp [pairIntFacts]; omega
              have hcons_pif : pairIntFacts C e = (pairIntFacts C e)[0]'hpif_pos :: (pairIntFacts C e).drop 1 :=
                by simpa using List.drop_eq_getElem_cons hpif_pos
              rw [hcons_pif, List.cons_append, htail1]
              congr 1
              simpa [hj1_zero] using hj1
      rcases hfirst_mid with ⟨e, he_eq, hv0, hfs_rest⟩
      refine ⟨e, ?_⟩
      rcases mem_compDB_cases C hf0 with ⟨p0, hp0⟩ | ⟨e', j', hj'⟩
      · have hhead_p0 : mainId C (p0, true) = mainId C (pairFirst C e, true) := by
          have := congrArg Fact.head hp0
          rw [hv0] at this
          exact (GadNode.main.inj this).symm
        have ha_eq : a = mainLabel C (pairFirst C e) := by
          have h1 := cycleWord_edgeOfPair_eq C e
          rw [he_eq] at h1
          have h2 := congrArg List.head? (hwi.symm.trans h1)
          exact Option.some.inj h2
        have hlab_p0 : mainLabel C p0 = mainLabel C (pairFirst C e) :=
          ((congrArg Fact.label hp0).symm).trans ha_eq
        have hp0_eq : p0 = pairFirst C e :=
          unique_first_mainFact C e (by rw [he_eq]; exact hmid_ne) hhead_p0 hlab_p0
        have hf0_eq : Fact.mk u a v0 = mainFact C (pairFirst C e) := by rw [hp0, hp0_eq]
        rw [hf0_eq, hfs_rest]
        intro f; rfl
      · exfalso
        -- a is a cycle vertex, cannot be in C.mid!
        have hlab_a : (C.mid (edgeOfPair C e'))[j'.1] = a := by
          have := congrArg Fact.label hj'
          simpa [pairIntFacts] using this.symm
        rcases cycleWord_first_last C i with ⟨a', b', hwi', hfl'⟩
        have ha_eq' : a = a' := by
          have := congrArg List.head? (hwi.symm.trans hwi')
          exact Option.some.inj this
        have ha_v : ∃ jv : Fin C.k, a = C.v jv := by
          rw [ha_eq']
          rcases hfl' with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact ⟨_, rfl⟩
        rcases ha_v with ⟨jv, hjv⟩
        have htwo := cycleVertex_in_two_words C jv
        rcases cycleWord_first_last C (edgeOfPair C e') with ⟨a1, b1, hwi1, _⟩
        have hmem : C.v jv ∈ C.mid (edgeOfPair C e') := by
          rw [← hjv, ← hlab_a]; exact List.getElem_mem _
        have h1 := hch.2 _ (cycleWord_mem C _) a1 b1 _ hwi1 _ hmem _ (cycleWord_mem C jv) htwo.1
        have h2 := hch.2 _ (cycleWord_mem C _) a1 b1 _ hwi1 _ hmem _ (cycleWord_mem C _) htwo.2.1
        exact htwo.2.2 (h1.trans h2.symm)
  · -- Case B: w = [C.v ia, C.v ib] with (ia + 1) % k = ib ∨ (ib + 1) % k = ia
    rw [hw_eq] at hw
    cases hw with
    | @cons u0 v0 z0 _ _ fs1 hf1 hrest =>
      cases hrest with
      | @cons _ v1 _ _ _ fs2 hf2 hnil =>
        cases hnil with
        | nil _ =>
          -- Both hf1 and hf2 must be main facts (since C.v ia, C.v ib ∉ C.mid _)
          have hnot_mid : ∀ (jv : Fin C.k) (e' : Fin (C.k + 4)) (j' : Fin (C.mid (edgeOfPair C e')).length),
              (C.mid (edgeOfPair C e'))[j'.1] ≠ C.v jv := by
            intro jv e' j' heq
            have htwo := cycleVertex_in_two_words C jv
            rcases cycleWord_first_last C (edgeOfPair C e') with ⟨a1, b1, hwi1, _⟩
            have hmem : C.v jv ∈ C.mid (edgeOfPair C e') := by rw [← heq]; exact List.getElem_mem _
            have h1 := hch.2 _ (cycleWord_mem C _) a1 b1 _ hwi1 _ hmem _ (cycleWord_mem C jv) htwo.1
            have h2 := hch.2 _ (cycleWord_mem C _) a1 b1 _ hwi1 _ hmem _ (cycleWord_mem C _) htwo.2.1
            exact htwo.2.2 (h1.trans h2.symm)
          have hf1_main : ∃ p : Fin (C.k + 5), Fact.mk u (C.v ia) v0 = mainFact C p := by
            rcases mem_compDB_cases C hf1 with ⟨p, hp⟩ | ⟨e', j', hj'⟩
            · exact ⟨p, hp⟩
            · exfalso; exact hnot_mid ia e' j' (by have := congrArg Fact.label hj'; simpa [pairIntFacts] using this.symm)
          have hf2_main : ∃ q : Fin (C.k + 5), Fact.mk v0 (C.v ib) v = mainFact C q := by
            rcases mem_compDB_cases C hf2 with ⟨q, hq⟩ | ⟨e', j', hj'⟩
            · exact ⟨q, hq⟩
            · exfalso; exact hnot_mid ib e' j' (by have := congrArg Fact.label hj'; simpa [pairIntFacts] using this.symm)
          rcases hf1_main with ⟨p, hp⟩
          rcases hf2_main with ⟨q, hq⟩
          have hglue : EqvCl (GlueStep C) (p, true) (q, false) := by
            have h1 := congrArg Fact.head hp
            have h2 := congrArg Fact.tail hq
            exact (mainId_eq_iff C _ _).mp (GadNode.main.inj (h1.symm.trans h2))
          have hgr : groupOfVal C.k p.1 true = groupOfVal C.k q.1 false := glueEq_groupOf C hglue
          have hlp : mainLabel C p = C.v ia := (congrArg Fact.label hp).symm
          have hlq : mainLabel C q = C.v ib := (congrArg Fact.label hq).symm
          rw [hp, hq]
          -- Case split on the shared group of (p, true) and (q, false): only 0, 1, 2, 3 are possible!
          rcases groupOfVal_true_cases p.2 with ⟨hpv, gp⟩ | ⟨hp1, hp2, gp⟩ | ⟨hpv, gp⟩ | ⟨hpv, gp⟩ | ⟨hpv, gp⟩ | ⟨hpv, gp⟩ <;>
            rcases groupOfVal_false_cases q.2 with ⟨hqv, gq⟩ | ⟨hqv, gq⟩ | ⟨hq1, hq2, gq⟩ | ⟨hqv, gq⟩ | ⟨hqv, gq⟩ | ⟨hqv, gq⟩
          all_goals try (rw [gp, gq] at hgr; omega)
          · -- Group 0: p = 0, q = 1 -> e = 0
            have hmid0 : C.mid ⟨0, by omega⟩ = [] := by
              apply Classical.byContradiction; intro hne
              have hpt := glueEq_eq_of_group01_mid0_ne C hne (Or.inl (by unfold groupOf; exact gp)) hglue
              exact Bool.noConfusion (congrArg Prod.snd hpt)
            refine ⟨⟨0, by omega⟩, ?_⟩
            have hps := pair_spec C ⟨0, by omega⟩
            dsimp only at hps
            rcases hps with ⟨_, he, hf, hl⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩
            · have hp0 : pairFirst C ⟨0, by omega⟩ = p := Fin.ext (by omega)
              have hq1 : pairLast C ⟨0, by omega⟩ = q := Fin.ext (by omega)
              have he0 : edgeOfPair C ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext he
              have hpif : pairIntFacts C ⟨0, by omega⟩ = [] := by
                apply List.eq_nil_of_length_eq_zero
                unfold pairIntFacts; rw [List.length_map, List.length_finRange, he0, hmid0]; rfl
              intro f; unfold intendedMatch; rw [hpif, hp0, hq1]; simp
            all_goals omega
          · -- Group 3 (mid): 1 ≤ p ≤ k, 2 ≤ q ≤ k+1, opposite parity + chordless => q = p+1 ∨ p = q+1!
            have htag := glueEq_midTag C (by unfold groupOf; exact gp) hglue
            have hpar : p.1 % 2 ≠ q.1 % 2 := by
              unfold midTag at htag; dsimp only at htag
              by_cases hp2' : p.1 % 2 = 0 <;> by_cases hq2' : q.1 % 2 = 0 <;> simp_all <;> omega
            have hia : ia.1 = p.1 % C.k := by
              have hml : mainLabel C p = C.v ⟨p.1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
                unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
              rw [hml] at hlp
              exact (congrArg Fin.val (C.inj _ _ hlp)).symm
            have hib : ib.1 = q.1 % C.k := by
              have hml : mainLabel C q = C.v ⟨q.1 % C.k, Nat.mod_lt _ (by omega)⟩ := by
                unfold mainLabel; rw [ite_eq_left_iff.mpr (by omega)]
              rw [hml] at hlq
              exact (congrArg Fin.val (C.inj _ _ hlq)).symm
            rw [hia, hib] at hadj
            have hmod_step : (p.1 + 1) % C.k = q.1 % C.k ∨ (q.1 + 1) % C.k = p.1 % C.k := by
              rw [Nat.add_mod (p.1 % C.k) 1, Nat.mod_mod, ← Nat.add_mod] at hadj
              rw [Nat.add_mod (q.1 % C.k) 1, Nat.mod_mod, ← Nat.add_mod] at hadj
              exact hadj
            have hadj_pq : q.1 = p.1 + 1 ∨ p.1 = q.1 + 1 := by
              have hkodd := C.hk_odd
              rcases hmod_step with h1 | h2
              · by_cases hpk : p.1 + 1 < C.k <;> by_cases hqk : q.1 < C.k
                · rw [Nat.mod_eq_of_lt hpk, Nat.mod_eq_of_lt hqk] at h1; left; omega
                · rw [Nat.mod_eq_of_lt hpk, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hqk] at h1; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; left; omega
              · by_cases hqk : q.1 + 1 < C.k <;> by_cases hpk : p.1 < C.k
                · rw [Nat.mod_eq_of_lt hqk, Nat.mod_eq_of_lt hpk] at h2; right; omega
                · rw [Nat.mod_eq_of_lt hqk, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hpk] at h2; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; right; omega
            rcases hadj_pq with hqp | hpq
            · -- q = p + 1: pair e = p (1 ≤ p ≤ C.k)
              have hmid_nil : C.mid (edgeOfPair C ⟨p.1, by omega⟩) = [] := by
                apply Classical.byContradiction; intro hne
                have hcut := glueEq_cut_mid C p.1 hp1 hp2 hne (by unfold groupOf; exact gp) hglue
                have hle : q.1 ≤ p.1 := hcut.mp (Nat.le_refl p.1)
                omega
              refine ⟨⟨p.1, by omega⟩, ?_⟩
              have hpif : pairIntFacts C ⟨p.1, by omega⟩ = [] :=
                List.eq_nil_of_length_eq_zero (by simp [pairIntFacts, hmid_nil])
              have hps := pair_spec C ⟨p.1, by omega⟩
              dsimp only at hps
              rcases hps with ⟨h0, _, _, _⟩ | ⟨_, _, _, ⟨hf, hl⟩ | ⟨_, hf, hl⟩⟩ |
                ⟨_, _, hf, hl⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩
              · omega
              · have hp' : pairFirst C ⟨p.1, by omega⟩ = p := Fin.ext (by omega)
                have hq' : pairLast C ⟨p.1, by omega⟩ = q := Fin.ext (by omega)
                intro f; unfold intendedMatch; rw [hpif, hp', hq']; simp
              · have hp' : pairLast C ⟨p.1, by omega⟩ = p := Fin.ext (by omega)
                have hq' : pairFirst C ⟨p.1, by omega⟩ = q := Fin.ext (by omega)
                intro f; unfold intendedMatch; rw [hpif, hp', hq']; simp [or_comm]
              · have hp' : pairFirst C ⟨p.1, by omega⟩ = p := Fin.ext (by omega)
                have hq' : pairLast C ⟨p.1, by omega⟩ = q := Fin.ext (by omega)
                intro f; unfold intendedMatch; rw [hpif, hp', hq']; simp
              all_goals omega
            · -- p = q + 1: pair e = q (2 ≤ q ≤ C.k - 1)
              have hmid_nil : C.mid (edgeOfPair C ⟨q.1, by omega⟩) = [] := by
                apply Classical.byContradiction; intro hne
                have hcut := glueEq_cut_mid C q.1 (by omega) (by omega) hne (by unfold groupOf; exact gp) hglue
                have hle : p.1 ≤ q.1 := hcut.mpr (Nat.le_refl q.1)
                omega
              refine ⟨⟨q.1, by omega⟩, ?_⟩
              have hpif : pairIntFacts C ⟨q.1, by omega⟩ = [] :=
                List.eq_nil_of_length_eq_zero (by simp [pairIntFacts, hmid_nil])
              have hps := pair_spec C ⟨q.1, by omega⟩
              dsimp only at hps
              rcases hps with ⟨h0, _, _, _⟩ | ⟨_, _, _, ⟨hf, hl⟩ | ⟨_, hf, hl⟩⟩ |
                ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩
              · omega
              · have hp' : pairLast C ⟨q.1, by omega⟩ = p := Fin.ext (by omega)
                have hq' : pairFirst C ⟨q.1, by omega⟩ = q := Fin.ext (by omega)
                intro f; unfold intendedMatch; rw [hpif, hp', hq']; simp [or_comm]
              · have hp' : pairFirst C ⟨q.1, by omega⟩ = p := Fin.ext (by omega)
                have hq' : pairLast C ⟨q.1, by omega⟩ = q := Fin.ext (by omega)
                intro f; unfold intendedMatch; rw [hpif, hp', hq']; simp
              all_goals omega
          · -- Group 2: p = k+1, q = k+2 -> e = k+1
            have hmid1 : C.mid ⟨1, by omega⟩ = [] := by
              apply Classical.byContradiction; intro hne
              have hpt := glueEq_eq_of_group2_mid1_ne C hne (by unfold groupOf; exact gp) hglue
              exact Bool.noConfusion (congrArg Prod.snd hpt)
            refine ⟨⟨C.k + 1, by omega⟩, ?_⟩
            have hps := pair_spec C ⟨C.k + 1, by omega⟩
            dsimp only at hps
            rcases hps with ⟨h0, _, _, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨_, he, hf, hl⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩
            all_goals try omega
            have hp' : p = pairFirst C ⟨C.k + 1, by omega⟩ := Fin.ext (by omega)
            have hq' : q = pairLast C ⟨C.k + 1, by omega⟩ := Fin.ext (by omega)
            have he1 : edgeOfPair C ⟨C.k + 1, by omega⟩ = ⟨1, by omega⟩ := Fin.ext he
            have hpif : pairIntFacts C ⟨C.k + 1, by omega⟩ = [] :=
              List.eq_nil_of_length_eq_zero (by simp [pairIntFacts, he1, hmid1])
            rw [hp', hq']; intro f; simp [intendedMatch, hpif]
          · -- Group 2: p = k+3, q = k+2 -> e = k+2
            have hmid1 : C.mid ⟨1, by omega⟩ = [] := by
              apply Classical.byContradiction; intro hne
              have hpt := glueEq_eq_of_group2_mid1_ne C hne (by unfold groupOf; exact gp) hglue
              exact Bool.noConfusion (congrArg Prod.snd hpt)
            refine ⟨⟨C.k + 2, by omega⟩, ?_⟩
            have hps := pair_spec C ⟨C.k + 2, by omega⟩
            dsimp only at hps
            rcases hps with ⟨h0, _, _, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨_, he, hf, hl⟩ | ⟨h0, _, _, _⟩
            all_goals try omega
            have hp' : p = pairFirst C ⟨C.k + 2, by omega⟩ := Fin.ext (by omega)
            have hq' : q = pairLast C ⟨C.k + 2, by omega⟩ := Fin.ext (by omega)
            have he1 : edgeOfPair C ⟨C.k + 2, by omega⟩ = ⟨1, by omega⟩ := Fin.ext he
            have hpif : pairIntFacts C ⟨C.k + 2, by omega⟩ = [] :=
              List.eq_nil_of_length_eq_zero (by simp [pairIntFacts, he1, hmid1])
            rw [hp', hq']; intro f; simp [intendedMatch, hpif]
          · -- Group 1: p = k+4, q = k+3 -> e = k+3
            have hmid0 : C.mid ⟨0, by omega⟩ = [] := by
              apply Classical.byContradiction; intro hne
              have hpt := glueEq_eq_of_group01_mid0_ne C hne (Or.inr (by unfold groupOf; exact gp)) hglue
              exact Bool.noConfusion (congrArg Prod.snd hpt)
            refine ⟨⟨C.k + 3, by omega⟩, ?_⟩
            have hps := pair_spec C ⟨C.k + 3, by omega⟩
            dsimp only at hps
            rcases hps with ⟨h0, _, _, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨_, he, hf, hl⟩
            all_goals try omega
            have hp' : p = pairFirst C ⟨C.k + 3, by omega⟩ := Fin.ext (by omega)
            have hq' : q = pairLast C ⟨C.k + 3, by omega⟩ := Fin.ext (by omega)
            have he0 : edgeOfPair C ⟨C.k + 3, by omega⟩ = ⟨0, by omega⟩ := Fin.ext he
            have hpif : pairIntFacts C ⟨C.k + 3, by omega⟩ = [] :=
              List.eq_nil_of_length_eq_zero (by simp [pairIntFacts, he0, hmid0])
            rw [hp', hq']; intro f; simp [intendedMatch, hpif]

/-- Exact endpoints `{pairFirst C e, pairLast C e}` of pair `e` form the `(C.k + 4)`-edge
    odd path `0 — 1 — ... — (C.k + 4)` from `F_in` (`0`) to `F_out` (`C.k + 4`). -/
theorem pair_endpoints_eq_path (C : OrientedOddCycle L) (e : Fin (C.k + 4)) :
    ((pairFirst C e).1 = e.1 ∧ (pairLast C e).1 = e.1 + 1) ∨
    ((pairFirst C e).1 = e.1 + 1 ∧ (pairLast C e).1 = e.1) := by
  have hk := C.hk_ge
  rcases pair_spec C e with ⟨h0, _, hf, hl⟩ | ⟨_, _, _, ⟨hf, hl⟩ | ⟨_, hf, hl⟩⟩ |
    ⟨h1, _, hf, hl⟩ | ⟨h1, _, hf, hl⟩ | ⟨h1, _, hf, hl⟩ | ⟨h1, _, hf, hl⟩
  · left; omega
  · left; omega
  · right; omega
  · left; omega
  · left; omega
  · right; omega
  · right; omega

/-- **Theorem 1 (`exists_hardness_gadget`, Amarilli et al. Definition 4.9)**:
    For every finite alphabet and every infix-free non-bipartite chain language `L`,
    there exists a pre-gadget `Γ = (D, t_in, t_out, a)` whose completion `D'` has
    exact match hypergraph condensing (by removing internal path facts belonging to
    a unique match) to an odd path of length `2m + 5` from `F_in` to `F_out`. -/
theorem exists_hardness_gadget {α : Type}
    (alphabet : List α) (L : List α → Prop)
    (_hover : OverAlphabet alphabet L)
    (hif : IsInfixFree L)
    (hch : IsChainLanguage L)
    (hnb : ¬ IsBipartite alphabet L) :
    ∃ (Γ : PreGadget GadNode α) (s_in s_out : GadNode) (m : Nat)
      (pathFacts : Fin (2 * m + 6) → Fact GadNode α),
      let F_in := Fact.mk s_in Γ.a Γ.t_in
      let F_out := Fact.mk s_out Γ.a Γ.t_out
      let D_comp := F_in :: F_out :: Γ.D
      D_comp.Nodup ∧
      pathFacts ⟨0, by omega⟩ = F_in ∧
      pathFacts ⟨2 * m + 5, by omega⟩ = F_out ∧
      (∀ i j, pathFacts i = pathFacts j → i = j) ∧
      (∀ i : Fin (2 * m + 5), ∃ M : List (Fact GadNode α),
        (∃ u v w, L w ∧ IsWalk D_comp u v w M) ∧
        pathFacts ⟨i.1, by omega⟩ ∈ M ∧
        pathFacts ⟨i.1 + 1, by omega⟩ ∈ M ∧
        (∀ f ∈ M, f = pathFacts ⟨i.1, by omega⟩ ∨ f = pathFacts ⟨i.1 + 1, by omega⟩ ∨
          ∀ j : Fin (2 * m + 6), f ≠ pathFacts j)) ∧
      (∀ u v w fs, L w → IsWalk D_comp u v w fs →
        ∃ i : Fin (2 * m + 5),
          pathFacts ⟨i.1, by omega⟩ ∈ fs ∧ pathFacts ⟨i.1 + 1, by omega⟩ ∈ fs) := by
  rcases exists_oriented_odd_cycle (alphabet := alphabet) hnb with ⟨C⟩
  have hk := C.hk_ge
  have hkodd := C.hk_odd
  let m := (C.k - 1) / 2
  have hkm : C.k = 2 * m + 1 := by omega
  have hlen5 : 2 * m + 6 = C.k + 5 := by omega
  have hlen4 : 2 * m + 5 = C.k + 4 := by omega
  refine ⟨uniformPreGadget hch C,
    GadNode.main (mainId C (⟨0, by omega⟩, false)),
    GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)),
    m,
    fun i => mainFact C ⟨i.1, by omega⟩, ?_⟩
  have hFin_eq : Fact.mk (GadNode.main (mainId C (⟨0, by omega⟩, false)))
      (uniformPreGadget hch C).a (uniformPreGadget hch C).t_in = mainFact C ⟨0, by omega⟩ := by
    unfold uniformPreGadget mainFact gadTIn mainLabel
    simp [show 0 < C.k + 3 by omega, Nat.zero_mod]
  have hFout_eq : Fact.mk (GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)))
      (uniformPreGadget hch C).a (uniformPreGadget hch C).t_out = mainFact C ⟨C.k + 4, by omega⟩ := by
    unfold uniformPreGadget mainFact gadTOut mainLabel
    simp [show ¬ (C.k + 4 < C.k + 3) by omega, show C.k + 4 ≠ C.k + 3 by omega]
  have hDcomp : Fact.mk (GadNode.main (mainId C (⟨0, by omega⟩, false)))
      (uniformPreGadget hch C).a (uniformPreGadget hch C).t_in ::
      Fact.mk (GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)))
      (uniformPreGadget hch C).a (uniformPreGadget hch C).t_out ::
      (uniformPreGadget hch C).D = compDB C := by
    rw [hFin_eq, hFout_eq]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hDcomp]; exact compDB_nodup hch C
  · exact hFin_eq.symm
  · rw [hFout_eq]; apply congrArg (mainFact C); apply Fin.ext; dsimp only; omega
  · intro i j hij
    have hval := congrArg Fin.val (mainFact_inj C hij); dsimp only at hval
    exact Fin.ext hval
  · intro i
    refine ⟨intendedMatch C ⟨i.1, by omega⟩, ?_, ?_, ?_, ?_⟩
    · rcases intendedMatch_isWalk C ⟨i.1, by omega⟩ with ⟨hLw, hwk⟩
      exact ⟨_, _, _, hLw, hDcomp.symm ▸ hwk⟩
    · rcases pair_endpoints_eq_path C ⟨i.1, by omega⟩ with ⟨hf, hl⟩ | ⟨hf, hl⟩
      · simp only [intendedMatch, List.mem_cons]
        left; exact congrArg (mainFact C) (Fin.ext (by dsimp only at hf ⊢; omega))
      · simp only [intendedMatch, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        right; right; exact congrArg (mainFact C) (Fin.ext (by dsimp only at hl ⊢; omega))
    · rcases pair_endpoints_eq_path C ⟨i.1, by omega⟩ with ⟨hf, hl⟩ | ⟨hf, hl⟩
      · simp only [intendedMatch, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        right; right; exact congrArg (mainFact C) (Fin.ext (by dsimp only at hl ⊢; omega))
      · simp only [intendedMatch, List.mem_cons]
        left; exact congrArg (mainFact C) (Fin.ext (by dsimp only at hf ⊢; omega))
    · intro f hf
      simp only [intendedMatch, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf
      rcases pair_endpoints_eq_path C ⟨i.1, by omega⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hf with rfl | hmid | rfl
        · left; congr 1; exact Fin.ext h1
        · right; right; intro j heq
          simp only [pairIntFacts, List.mem_map] at hmid
          rcases hmid with ⟨idx, _, rfl⟩
          exact mainLabel_ne_mid hch C ⟨j.1, by omega⟩ (edgeOfPair C ⟨i.1, by omega⟩) (List.getElem_mem _)
            (congrArg Fact.label heq.symm)
        · right; left; congr 1; exact Fin.ext h2
      · rcases hf with rfl | hmid | rfl
        · right; left; congr 1; exact Fin.ext h1
        · right; right; intro j heq
          simp only [pairIntFacts, List.mem_map] at hmid
          rcases hmid with ⟨idx, _, rfl⟩
          exact mainLabel_ne_mid hch C ⟨j.1, by omega⟩ (edgeOfPair C ⟨i.1, by omega⟩) (List.getElem_mem _)
            (congrArg Fact.label heq.symm)
        · left; congr 1; exact Fin.ext h2
  · intro u v w fs hLw hwk
    rw [hDcomp] at hwk
    rcases walk_in_compDB_is_intended hif hch C hLw hwk with ⟨e, he⟩
    refine ⟨⟨e.1, by omega⟩, ?_, ?_⟩
    · rw [he]
      rcases pair_endpoints_eq_path C e with ⟨hf, hl⟩ | ⟨hf, hl⟩
      · simp only [intendedMatch, List.mem_cons]
        left; exact congrArg (mainFact C) (Fin.ext (by dsimp only; omega))
      · simp only [intendedMatch, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        right; right; exact congrArg (mainFact C) (Fin.ext (by dsimp only; omega))
    · rw [he]
      rcases pair_endpoints_eq_path C e with ⟨hf, hl⟩ | ⟨hf, hl⟩
      · simp only [intendedMatch, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        right; right; exact congrArg (mainFact C) (Fin.ext (by dsimp only; omega))
      · simp only [intendedMatch, List.mem_cons]
        left; exact congrArg (mainFact C) (Fin.ext (by dsimp only; omega))

end GadgetConstruction

/-! ## Section 5: End-to-End Linear-Time Reduction from Vertex Cover (Conjecture 7.4) -/

section VertexCoverReduction

/-- Nodes of the encoded database `Ξ(G)` for an `n`-vertex graph `G`:
    - `Sum.inl (u, false)` = `s_u`, `Sum.inl (u, true)` = `t_u`
    - `Sum.inr (idx, x)` = internal node `x` of the `idx`-th edge copy of `D_gad`. -/
abbrev EncNode (n : Nat) := Sum (Fin n × Bool) (Nat × GadNode)

/-- Map a node of `Γ.D` into copy `idx` for directed edge `(u, v)`. -/
def liftNode {α : Type} (Γ : PreGadget GadNode α) {n : Nat}
    (idx : Nat) (e : Fin n × Fin n) (x : GadNode) : EncNode n :=
  if x = Γ.t_in then Sum.inl (e.1, true)
  else if x = Γ.t_out then Sum.inl (e.2, true)
  else Sum.inr (idx, x)

/-- Map a fact of `Γ.D` into copy `idx` for directed edge `(u, v)`. -/
def liftFact {α : Type} (Γ : PreGadget GadNode α) {n : Nat}
    (idx : Nat) (e : Fin n × Fin n) (f : Fact GadNode α) : Fact (EncNode n) α :=
  Fact.mk (liftNode Γ idx e f.tail) f.label (liftNode Γ idx e f.head)

/-- Vertex fact `s_u --a--> t_u` for vertex `u : Fin n`. -/
def vertexFact {α : Type} (a : α) {n : Nat} (u : Fin n) : Fact (EncNode n) α :=
  Fact.mk (Sum.inl (u, false)) a (Sum.inl (u, true))

/-- Definition 4.5 (Encoding a graph `G = (n, edges)` with pre-gadget `Γ`):
    creates `n` vertex facts `s_u --a--> t_u` plus one disjoint copy of `Γ.D`
    per edge in `edges`, gluing `t_in ↦ t_u` and `t_out ↦ t_v`. -/
def encodeGraph {α : Type} (Γ : PreGadget GadNode α)
    (n : Nat) (edges : List (Fin n × Fin n)) : Database (EncNode n) α :=
  ((List.finRange n).map (vertexFact Γ.a)) ++
  ((edges.zipIdx).flatMap fun ⟨e, idx⟩ => Γ.D.map (liftFact Γ idx e))

theorem encodeGraph_length {α : Type} (Γ : PreGadget GadNode α)
    (n : Nat) (edges : List (Fin n × Fin n)) :
    (encodeGraph Γ n edges).length = n + edges.length * Γ.D.length := by
  unfold encodeGraph
  rw [List.length_append, List.length_map, List.length_finRange]
  congr 1
  have haux : ∀ (l : List ((Fin n × Fin n) × Nat)),
      (l.flatMap fun ⟨e, idx⟩ => Γ.D.map (liftFact Γ idx e)).length = l.length * Γ.D.length := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rcases hd with ⟨e, idx⟩
      simp [List.flatMap_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
  rw [haux, List.length_zipIdx]

theorem liftNode_inj {α : Type} (Γ : PreGadget GadNode α) {n : Nat}
    (idx : Nat) {e : Fin n × Fin n} (hne : e.1 ≠ e.2)
    {x y : GadNode} (h : liftNode Γ idx e x = liftNode Γ idx e y) : x = y := by
  unfold liftNode at h
  by_cases hx1 : x = Γ.t_in <;> by_cases hy1 : y = Γ.t_in
  · rw [hx1, hy1]
  · simp only [hx1, hy1, ite_true, ite_false] at h
    by_cases hy2 : y = Γ.t_out
    · simp only [hy2, ite_true] at h
      exact absurd (congrArg Prod.fst (Sum.inl.inj h)) hne
    · simp only [hy2, ite_false] at h; cases h
  · simp only [hx1, hy1, ite_true, ite_false] at h
    by_cases hx2 : x = Γ.t_out
    · simp only [hx2, ite_true] at h
      exact absurd (congrArg Prod.fst (Sum.inl.inj h)).symm hne
    · simp only [hx2, ite_false] at h; cases h
  · simp only [hx1, hy1, ite_false] at h
    by_cases hx2 : x = Γ.t_out <;> by_cases hy2 : y = Γ.t_out
    · rw [hx2, hy2]
    · simp only [hx2, hy2, ite_true, ite_false] at h; cases h
    · simp only [hx2, hy2, ite_true, ite_false] at h; cases h
    · simp only [hx2, hy2, ite_false] at h
      exact (Prod.mk.inj (Sum.inr.inj h)).2

theorem liftFact_head_inr {α : Type} (Γ : PreGadget GadNode α) {n : Nat}
    (idx : Nat) (e : Fin n × Fin n) {f : Fact GadNode α} (hf : f ∈ Γ.D) :
    (liftFact Γ idx e f).head = Sum.inr (idx, f.head) := by
  unfold liftFact liftNode
  have h1 := Γ.in_no_head f hf
  have h2 := Γ.out_no_head f hf
  simp [h1, h2]

theorem encodeGraph_nodup {α : Type} (Γ : PreGadget GadNode α)
    (n : Nat) (edges : List (Fin n × Fin n)) (hloopless : ∀ e ∈ edges, e.1 ≠ e.2) :
    (encodeGraph Γ n edges).Nodup := by
  unfold encodeGraph
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact nodup_map_of_inj (fun u v h => by
      have := congrArg Fact.tail h
      exact congrArg Prod.fst (Sum.inl.inj this)) (List.nodup_finRange n)
  · have hzip_nd : (edges.zipIdx).Nodup := by
      have aux : ∀ (l : List (Fin n × Fin n)) (k : Nat), (l.zipIdx k).Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro k
          rw [List.zipIdx_cons, List.nodup_cons]
          refine ⟨?_, ih (k + 1)⟩
          intro hmem
          have hge := ((mem_zipIdx_spec xs (k + 1) x k).mp hmem).1
          omega
      exact aux edges 0
    refine nodup_flatMap_of hzip_nd ?_ ?_
    · rintro ⟨e, idx⟩ hmem
      rcases (mem_zipIdx_spec edges 0 e idx).mp hmem with ⟨_, hlt, he_eq⟩
      simp only [Nat.sub_zero] at hlt he_eq
      have hne := hloopless e (he_eq ▸ List.getElem_mem hlt)
      exact nodup_map_of_inj (fun f1 f2 hf => by
        rcases f1 with ⟨t1, l1, h1⟩; rcases f2 with ⟨t2, l2, h2⟩
        have ht := liftNode_inj Γ idx hne (congrArg Fact.tail hf)
        have hl := congrArg Fact.label hf
        have hh := liftNode_inj Γ idx hne (congrArg Fact.head hf)
        dsimp only [liftFact] at ht hl hh
        subst ht; subst hl; subst hh; rfl) Γ.nodup
    · rintro ⟨e1, idx1⟩ hmem1 ⟨e2, idx2⟩ hmem2 hne z hz1 hz2
      rcases List.mem_map.mp hz1 with ⟨f1, hf1, rfl⟩
      rcases List.mem_map.mp hz2 with ⟨f2, hf2, heq⟩
      have hhead1 := liftFact_head_inr Γ idx1 e1 hf1
      have hhead2 := liftFact_head_inr Γ idx2 e2 hf2
      have hidx : idx1 = idx2 := by
        have h := congrArg Fact.head heq
        rw [hhead1, hhead2] at h
        exact (Prod.mk.inj (Sum.inr.inj h)).1.symm
      subst hidx
      rcases (mem_zipIdx_spec edges 0 e1 idx1).mp hmem1 with ⟨_, hlt1, h1⟩
      rcases (mem_zipIdx_spec edges 0 e2 idx1).mp hmem2 with ⟨_, hlt2, h2⟩
      simp only [Nat.sub_zero] at h1 h2
      exact hne (Prod.ext (h1.symm.trans h2) rfl)
  · intro f hf g hg heq
    subst heq
    rcases List.mem_map.mp hf with ⟨u, _, rfl⟩
    rcases List.mem_flatMap.mp hg with ⟨⟨e, idx⟩, _, hg'⟩
    rcases List.mem_map.mp hg' with ⟨f0, hf0, heq'⟩
    have hhead := congrArg Fact.head heq'
    rw [liftFact_head_inr Γ idx e hf0] at hhead
    cases hhead

/-- Pigeonhole lemma for pairwise disjoint hit sets in a `Nodup` list `S`:
    if `sets : List (List β)` are pairwise disjoint and `S` hits every set in `sets`,
    then `sets.length ≤ S.length`. -/
theorem pigeonhole_disjoint_hit {β : Type} [DecidableEq β] :
    ∀ (sets : List (List β)) (S : List β),
      S.Nodup →
      (∀ i j (hi : i < sets.length) (hj : j < sets.length), i ≠ j →
        ∀ x ∈ sets[i]'hi, x ∉ sets[j]'hj) →
      (∀ s ∈ sets, ∃ x ∈ S, x ∈ s) →
      sets.length ≤ S.length
  | [], _, _, _, _ => Nat.zero_le _
  | s :: rest, S, hSnd, hdisj, hhit => by
    rcases hhit s (by simp) with ⟨x, hxS, hxs⟩
    let S' := S.filter (fun y => decide (y ≠ x))
    have hS'_nd : S'.Nodup := nodup_filter _ hSnd
    have hS'_lt : S'.length < S.length := by
      have aux : ∀ (l : List β), x ∈ l → (l.filter (fun y => decide (y ≠ x))).length < l.length := by
        intro l
        induction l with
        | nil => intro h; simp at h
        | cons a as ih =>
          intro hmem
          by_cases hax : a = x
          · subst hax
            simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
            have hle := List.length_filter_le (fun y => decide (y ≠ a)) as
            simp only [List.length_cons]
            have hlt_aux : (List.filter (fun y => decide (y ≠ a)) as).length < as.length + 1 := by omega
            exact hlt_aux
          · simp only [List.filter_cons, decide_eq_true hax, ite_true, List.length_cons]
            have hmem' : x ∈ as := by
              rcases List.mem_cons.mp hmem with rfl | h
              · exact absurd rfl hax
              · exact h
            have := ih hmem'; omega
      exact aux S hxS
    have hdisj' : ∀ i j (hi : i < rest.length) (hj : j < rest.length), i ≠ j →
        ∀ y ∈ rest[i]'hi, y ∉ rest[j]'hj := by
      intro i j hi hj hij y hy
      exact hdisj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega) y hy
    have hhit' : ∀ t ∈ rest, ∃ y ∈ S', y ∈ t := by
      intro t ht
      rcases hhit t (by simp [ht]) with ⟨y, hyS, hyt⟩
      have hyx : y ≠ x := by
        intro heq; subst heq
        rcases List.getElem_of_mem ht with ⟨idx, hidx, rfl⟩
        exact hdisj 0 (idx + 1) (by simp) (by simp; omega) (by omega) y hxs hyt
      exact ⟨y, List.mem_filter.mpr ⟨hyS, decide_eq_true hyx⟩, hyt⟩
    have ih := pigeonhole_disjoint_hit rest S' hS'_nd hdisj' hhit'
    simp only [List.length_cons]; omega

/-- Disjointness of `intendedMatch C e1` and `intendedMatch C e2` whenever `e1.1 + 2 ≤ e2.1`. -/
theorem intendedMatch_disjoint_of_gap {α : Type} {L : List α → Prop}
    (hch : IsChainLanguage L) (C : OrientedOddCycle L)
    {e1 e2 : Fin (C.k + 4)} (hgap : e1.1 + 2 ≤ e2.1)
    {f : Fact GadNode α} (hf1 : f ∈ intendedMatch C e1) (hf2 : f ∈ intendedMatch C e2) : False := by
  have hnd := compDB_nodup hch C
  simp only [intendedMatch, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hf1 hf2
  have hmf_ne_int : ∀ (p : Fin (C.k + 5)) (e : Fin (C.k + 4)),
      mainFact C p ∉ pairIntFacts C e := by
    intro p e hmem
    simp only [pairIntFacts, List.mem_map] at hmem
    rcases hmem with ⟨j, _, heq⟩
    exact mainLabel_ne_mid hch C p (edgeOfPair C e) (List.getElem_mem _) (congrArg Fact.label heq.symm)
  have hint_disj : ∀ (a b : Fin (C.k + 4)), a ≠ b →
      ∀ x ∈ pairIntFacts C a, x ∉ pairIntFacts C b := by
    -- Follows directly from (allIntFacts C).Nodup!
    intro a b hab x hxa hxb
    have hall_nd : (allIntFacts C).Nodup := by
      have h1 := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      exact (List.nodup_append.mp h1).2.1
    -- Split allIntFacts at a and b via List.nodup_flatMap contradiction
    -- Actually easier: reuse List.Pairwise from finRange!
    have haux : ∀ (l : List (Fin (C.k + 4))), (l.flatMap (pairIntFacts C)).Nodup →
        ∀ u ∈ l, ∀ v ∈ l, u ≠ v → ∀ z ∈ pairIntFacts C u, z ∉ pairIntFacts C v := by
      intro l
      induction l with
      | nil => intro _ _ hu; simp at hu
      | cons hd tl ih =>
        intro hflat u hu v hv huv z hzu hzv
        rw [List.flatMap_cons, List.nodup_append] at hflat
        rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
        · exact huv rfl
        · exact hflat.2.2 z hzu z (List.mem_flatMap.mpr ⟨v, hv', hzv⟩) rfl
        · exact hflat.2.2 z hzv z (List.mem_flatMap.mpr ⟨u, hu', hzu⟩) rfl
        · exact ih hflat.2.1 u hu' v hv' huv z hzu hzv
    exact haux (List.finRange (C.k + 4)) hall_nd a (List.mem_finRange _) b (List.mem_finRange _) hab x hxa hxb
  have hp1 := pair_endpoints_eq_path C e1
  have hp2 := pair_endpoints_eq_path C e2
  rcases hf1 with rfl | h1 | rfl <;> rcases hf2 with h2 | h2 | h2
  · have := congrArg Fin.val (mainFact_inj C h2); rcases hp1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hp2 with ⟨c, d⟩ | ⟨c, d⟩ <;> omega
  · exact hmf_ne_int _ _ h2
  · have := congrArg Fin.val (mainFact_inj C h2); rcases hp1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hp2 with ⟨c, d⟩ | ⟨c, d⟩ <;> omega
  · exact hmf_ne_int _ _ (h2 ▸ h1)
  · exact hint_disj e1 e2 (fun heq => by have := congrArg Fin.val heq; omega) f h1 h2
  · exact hmf_ne_int _ _ (h2 ▸ h1)
  · have := congrArg Fin.val (mainFact_inj C h2); rcases hp1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hp2 with ⟨c, d⟩ | ⟨c, d⟩ <;> omega
  · exact hmf_ne_int _ _ h2
  · have := congrArg Fin.val (mainFact_inj C h2); rcases hp1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hp2 with ⟨c, d⟩ | ⟨c, d⟩ <;> omega

/-- Lift a walk in `compDB C` into `encodeGraph (uniformPreGadget hch C) n edges` for edge `idx`. -/
theorem lift_compDB_walk {α : Type} {L : List α → Prop}
    (hch : IsChainLanguage L) (C : OrientedOddCycle L)
    (n : Nat) (edges : List (Fin n × Fin n)) (idx : Nat) (hidx : idx < edges.length) :
    let Γ := uniformPreGadget hch C
    let e := edges[idx]'hidx
    let liftN : GadNode → EncNode n := fun x =>
      if x = GadNode.main (mainId C (⟨0, by omega⟩, false)) then Sum.inl (e.1, false)
      else if x = GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)) then Sum.inl (e.2, false)
      else liftNode Γ idx e x
    let liftF : Fact GadNode α → Fact (EncNode n) α := fun f =>
      Fact.mk (liftN f.tail) f.label (liftN f.head)
    ∀ (f : Fact GadNode α), f ∈ compDB C →
      (f = mainFact C ⟨0, by omega⟩ → liftF f = vertexFact Γ.a e.1) ∧
      (f = mainFact C ⟨C.k + 4, by omega⟩ → liftF f = vertexFact Γ.a e.2) ∧
      (f ∈ Γ.D → liftF f = liftFact Γ idx e f) ∧
      liftF f ∈ encodeGraph Γ n edges := by
  have hk := C.hk_ge
  let Γ := uniformPreGadget hch C
  let e := edges[idx]'hidx
  -- s_in and s_out never appear in Γ.D (unique groups 4 and 5!)
  have hs_in_ne_in : GadNode.main (mainId C (⟨0, by omega⟩, false)) ≠ Γ.t_in := by
    intro h
    have hg := glueEq_groupOf C ((mainId_eq_iff C _ _).mp (GadNode.main.inj h))
    unfold groupOf at hg; dsimp only at hg
    rw [groupOfVal_false_0, groupOfVal_true_0] at hg; omega
  have hs_in_ne_out : GadNode.main (mainId C (⟨0, by omega⟩, false)) ≠ Γ.t_out := by
    intro h
    have hg := glueEq_groupOf C ((mainId_eq_iff C _ _).mp (GadNode.main.inj h))
    unfold groupOf at hg; dsimp only at hg
    rw [groupOfVal_false_0, groupOfVal_true_k4] at hg; omega
  have hs_out_ne_in : GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)) ≠ Γ.t_in := by
    intro h
    have hg := glueEq_groupOf C ((mainId_eq_iff C _ _).mp (GadNode.main.inj h))
    unfold groupOf at hg; dsimp only at hg
    rw [groupOfVal_false_k4, groupOfVal_true_0] at hg; omega
  have hs_out_ne_out : GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)) ≠ Γ.t_out := by
    intro h
    have hg := glueEq_groupOf C ((mainId_eq_iff C _ _).mp (GadNode.main.inj h))
    unfold groupOf at hg; dsimp only at hg
    rw [groupOfVal_false_k4, groupOfVal_true_k4] at hg; omega
  have hs_in_ne_sout : GadNode.main (mainId C (⟨0, by omega⟩, false)) ≠
      GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)) := by
    intro h
    have hg := glueEq_groupOf C ((mainId_eq_iff C _ _).mp (GadNode.main.inj h))
    unfold groupOf at hg; dsimp only at hg
    rw [groupOfVal_false_0, groupOfVal_false_k4] at hg; omega
  have hD_no_s : ∀ f ∈ Γ.D,
      f.tail ≠ GadNode.main (mainId C (⟨0, by omega⟩, false)) ∧
      f.tail ≠ GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)) ∧
      f.head ≠ GadNode.main (mainId C (⟨0, by omega⟩, false)) ∧
      f.head ≠ GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)) := by
    intro f hf
    have hnot45 : ∀ (p : Fin (C.k + 5)) (b : Bool),
        groupOf C.k (p, b) ≠ 4 → groupOf C.k (p, b) ≠ 5 →
        GadNode.main (mainId C (p, b)) ≠ GadNode.main (mainId C (⟨0, by omega⟩, false)) ∧
        GadNode.main (mainId C (p, b)) ≠ GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)) := by
      intro p b h4 h5
      constructor <;> intro heq
      · have hg := glueEq_groupOf C ((mainId_eq_iff C _ _).mp (GadNode.main.inj heq))
        exact h4 (hg.trans (groupOfVal_false_0 C.k))
      · have hg := glueEq_groupOf C ((mainId_eq_iff C _ _).mp (GadNode.main.inj heq))
        exact h5 (hg.trans (groupOfVal_false_k4 C.k))
    simp only [Γ, uniformPreGadget, gadDB, gadMainFacts, allIntFacts, List.mem_append, List.mem_map,
      List.mem_flatMap] at hf
    rcases hf with ⟨i, _, rfl⟩ | ⟨pe, _, hpi⟩
    · have ht := hnot45 ⟨i.1 + 1, by omega⟩ false
        (by unfold groupOf; dsimp only
            rcases groupOfVal_false_cases (show i.1 + 1 < C.k + 5 by omega) with
              ⟨h, _⟩ | ⟨_, hg⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨h, _⟩ <;> try omega
            all_goals omega)
        (by unfold groupOf; dsimp only
            rcases groupOfVal_false_cases (show i.1 + 1 < C.k + 5 by omega) with
              ⟨h, _⟩ | ⟨_, hg⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨h, _⟩ <;> try omega
            all_goals omega)
      have hh := hnot45 ⟨i.1 + 1, by omega⟩ true
        (by unfold groupOf; dsimp only
            rcases groupOfVal_true_cases (show i.1 + 1 < C.k + 5 by omega) with
              ⟨h, _⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨h, _⟩ <;> try omega
            all_goals omega)
        (by unfold groupOf; dsimp only
            rcases groupOfVal_true_cases (show i.1 + 1 < C.k + 5 by omega) with
              ⟨h, _⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨h, _⟩ <;> try omega
            all_goals omega)
      exact ⟨ht.1, ht.2, hh.1, hh.2⟩
    · simp only [pairIntFacts, List.mem_map] at hpi
      rcases hpi with ⟨j, _, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_cases hj0 : j.1 = 0
        · simp only [hj0, ite_true]
          exact (hnot45 (pairFirst C pe) true
            (by unfold groupOf; dsimp only; rcases groupOfVal_true_cases (pairFirst C pe).2 with ⟨_, hg⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ <;> (rw [hg]; omega))
            (by unfold groupOf; dsimp only; rcases groupOfVal_true_cases (pairFirst C pe).2 with ⟨_, hg⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ <;> (rw [hg]; omega))).1
        · simp only [hj0, ite_false]; exact GadNode.noConfusion
      · by_cases hj0 : j.1 = 0
        · simp only [hj0, ite_true]
          exact (hnot45 (pairFirst C pe) true
            (by unfold groupOf; dsimp only; rcases groupOfVal_true_cases (pairFirst C pe).2 with ⟨_, hg⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ <;> (rw [hg]; omega))
            (by unfold groupOf; dsimp only; rcases groupOfVal_true_cases (pairFirst C pe).2 with ⟨_, hg⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ <;> (rw [hg]; omega))).2
        · simp only [hj0, ite_false]; exact GadNode.noConfusion
      · by_cases hjl : j.1 + 1 = (C.mid (edgeOfPair C pe)).length
        · simp only [hjl, ite_true]
          exact (hnot45 (pairLast C pe) false
            (by unfold groupOf; dsimp only
                have hne0 : (pairLast C pe).1 ≠ 0 := by
                  rcases pair_spec C pe with ⟨_, _, _, hl'⟩ | ⟨_, _, _, ⟨_, hl'⟩ | ⟨_, _, hl'⟩⟩ |
                    ⟨_, _, _, hl'⟩ | ⟨_, _, _, hl'⟩ | ⟨_, _, _, hl'⟩ | ⟨_, _, _, hl'⟩ <;> omega
                rcases groupOfVal_false_cases (pairLast C pe).2 with ⟨h, _⟩ | ⟨_, hg⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩
                · omega
                all_goals (rw [hg]; omega))
            (by unfold groupOf; dsimp only
                have hne4 : (pairLast C pe).1 ≠ C.k + 4 := by
                  rcases pair_spec C pe with ⟨_, _, _, hl'⟩ | ⟨_, _, _, ⟨_, hl'⟩ | ⟨_, _, hl'⟩⟩ |
                    ⟨_, _, _, hl'⟩ | ⟨_, _, _, hl'⟩ | ⟨_, _, _, hl'⟩ | ⟨_, _, _, hl'⟩ <;> omega
                rcases groupOfVal_false_cases (pairLast C pe).2 with ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨h, _⟩
                · rw [hg]; omega
                · rw [hg]; omega
                · rw [hg]; omega
                · rw [hg]; omega
                · rw [hg]; omega
                · omega)).1
        · simp only [hjl, ite_false]; exact GadNode.noConfusion
      · by_cases hjl : j.1 + 1 = (C.mid (edgeOfPair C pe)).length
        · simp only [hjl, ite_true]
          exact (hnot45 (pairLast C pe) false
            (by unfold groupOf; dsimp only
                have hne0 : (pairLast C pe).1 ≠ 0 := by
                  rcases pair_spec C pe with ⟨_, _, _, hl'⟩ | ⟨_, _, _, ⟨_, hl'⟩ | ⟨_, _, hl'⟩⟩ |
                    ⟨_, _, _, hl'⟩ | ⟨_, _, _, hl'⟩ | ⟨_, _, _, hl'⟩ | ⟨_, _, _, hl'⟩ <;> omega
                rcases groupOfVal_false_cases (pairLast C pe).2 with ⟨h, _⟩ | ⟨_, hg⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩
                · omega
                all_goals (rw [hg]; omega))
            (by unfold groupOf; dsimp only
                have hne4 : (pairLast C pe).1 ≠ C.k + 4 := by
                  rcases pair_spec C pe with ⟨_, _, _, hl'⟩ | ⟨_, _, _, ⟨_, hl'⟩ | ⟨_, _, hl'⟩⟩ |
                    ⟨_, _, _, hl'⟩ | ⟨_, _, _, hl'⟩ | ⟨_, _, _, hl'⟩ | ⟨_, _, _, hl'⟩ <;> omega
                rcases groupOfVal_false_cases (pairLast C pe).2 with ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨_, _, hg⟩ | ⟨_, hg⟩ | ⟨_, hg⟩ | ⟨h, _⟩
                · rw [hg]; omega
                · rw [hg]; omega
                · rw [hg]; omega
                · rw [hg]; omega
                · rw [hg]; omega
                · omega)).2
        · simp only [hjl, ite_false]; exact GadNode.noConfusion
  dsimp only
  intro f hf
  have h1 : f = mainFact C ⟨0, by omega⟩ →
      Fact.mk (if f.tail = GadNode.main (mainId C (⟨0, by omega⟩, false)) then Sum.inl (e.1, false)
               else if f.tail = GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)) then Sum.inl (e.2, false)
               else liftNode Γ idx e f.tail)
        f.label
        (if f.head = GadNode.main (mainId C (⟨0, by omega⟩, false)) then Sum.inl (e.1, false)
         else if f.head = GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)) then Sum.inl (e.2, false)
         else liftNode Γ idx e f.head) = vertexFact Γ.a e.1 := by
    rintro rfl
    have hlab : mainLabel C ⟨0, by omega⟩ = Γ.a := by
      unfold Γ uniformPreGadget mainLabel; simp [show 0 < C.k + 3 by omega, Nat.zero_mod]
    have hhd : GadNode.main (mainId C (⟨0, by omega⟩, true)) = Γ.t_in := rfl
    simp only [mainFact, vertexFact, hlab, hhd, ite_true, hs_in_ne_in.symm, hs_out_ne_in.symm,
      ite_false, liftNode]
  have h2 : f = mainFact C ⟨C.k + 4, by omega⟩ →
      Fact.mk (if f.tail = GadNode.main (mainId C (⟨0, by omega⟩, false)) then Sum.inl (e.1, false)
               else if f.tail = GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)) then Sum.inl (e.2, false)
               else liftNode Γ idx e f.tail)
        f.label
        (if f.head = GadNode.main (mainId C (⟨0, by omega⟩, false)) then Sum.inl (e.1, false)
         else if f.head = GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)) then Sum.inl (e.2, false)
         else liftNode Γ idx e f.head) = vertexFact Γ.a e.2 := by
    rintro rfl
    have hlab : mainLabel C ⟨C.k + 4, by omega⟩ = Γ.a := by
      unfold Γ uniformPreGadget mainLabel
      simp [show ¬ (C.k + 4 < C.k + 3) by omega, show C.k + 4 ≠ C.k + 3 by omega]
    have hhd : GadNode.main (mainId C (⟨C.k + 4, by omega⟩, true)) = Γ.t_out := rfl
    simp only [mainFact, vertexFact, hlab, hhd, ite_true, hs_in_ne_sout.symm, hs_in_ne_out.symm,
      hs_out_ne_out.symm, ite_false, liftNode, Γ.distinct.symm]
  have h3 : f ∈ Γ.D →
      Fact.mk (if f.tail = GadNode.main (mainId C (⟨0, by omega⟩, false)) then Sum.inl (e.1, false)
               else if f.tail = GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)) then Sum.inl (e.2, false)
               else liftNode Γ idx e f.tail)
        f.label
        (if f.head = GadNode.main (mainId C (⟨0, by omega⟩, false)) then Sum.inl (e.1, false)
         else if f.head = GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)) then Sum.inl (e.2, false)
         else liftNode Γ idx e f.head) = liftFact Γ idx e f := by
    intro hfD
    rcases hD_no_s f hfD with ⟨ht1, ht2, hh1, hh2⟩
    simp only [liftFact, ht1, ht2, hh1, hh2, ite_false]
  refine ⟨h1, h2, h3, ?_⟩
  rcases List.mem_cons.mp hf with rfl | hrest
  · rw [h1 rfl]; unfold encodeGraph; exact List.mem_append_left _ (List.mem_map.mpr ⟨e.1, List.mem_finRange _, rfl⟩)
  · rcases List.mem_cons.mp hrest with rfl | hfD
    · rw [h2 rfl]; unfold encodeGraph; exact List.mem_append_left _ (List.mem_map.mpr ⟨e.2, List.mem_finRange _, rfl⟩)
    · rw [h3 hfD]; unfold encodeGraph
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨(e, idx), ?_, List.mem_map.mpr ⟨f, hfD, rfl⟩⟩
      exact (mem_zipIdx_spec edges 0 e idx).mpr ⟨Nat.zero_le _, by simp [hidx], by simp [e]⟩

/-- **Walk Isolation (Claim 4.6)**: Every `L`-walk in `encodeGraph (uniformPreGadget hch C) n edges`
    projects back to an `L`-walk in `compDB C` for a single edge copy `idx < edges.length`. -/
theorem walk_isolation {α : Type} {L : List α → Prop}
    (hif : IsInfixFree L) (hch : IsChainLanguage L) (C : OrientedOddCycle L)
    (n : Nat) (edges : List (Fin n × Fin n)) (hloopless : ∀ e ∈ edges, e.1 ≠ e.2)
    {u v : EncNode n} {w : List α} {fs : List (Fact (EncNode n) α)}
    (hLw : L w) (hw : IsWalk (encodeGraph (uniformPreGadget hch C) n edges) u v w fs) :
    ∃ (idx : Nat) (hidx : idx < edges.length) (u' v' : GadNode) (fs' : List (Fact GadNode α)),
      IsWalk (compDB C) u' v' w fs' ∧
      ∀ f' ∈ fs',
        (f' = mainFact C ⟨0, by omega⟩ → vertexFact (uniformPreGadget hch C).a (edges[idx]'hidx).1 ∈ fs) ∧
        (f' = mainFact C ⟨C.k + 4, by omega⟩ → vertexFact (uniformPreGadget hch C).a (edges[idx]'hidx).2 ∈ fs) ∧
        (f' ∈ (uniformPreGadget hch C).D → liftFact (uniformPreGadget hch C) idx (edges[idx]'hidx) f' ∈ fs) := by
  have hk := C.hk_ge
  let Γ := uniformPreGadget hch C
  -- First, every fact in encodeGraph has label in InCycleAlphabet C, so w has length >= 2!
  have hlen_ge2 : 2 ≤ w.length := by
    have hsub : ∀ c ∈ w, InCycleAlphabet C c := by
      have aux : ∀ {a b : EncNode n} {w0 : List α} {fs0 : List (Fact (EncNode n) α)},
          IsWalk (encodeGraph Γ n edges) a b w0 fs0 → ∀ c ∈ w0, InCycleAlphabet C c := by
        intro a b w0 fs0 hwk
        induction hwk with
        | nil _ => intro c hc; simp at hc
        | cons hf _ ih =>
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hrest
          · unfold encodeGraph at hf
            rcases List.mem_append.mp hf with hv | he
            · rcases List.mem_map.mp hv with ⟨_, _, heq⟩
              have hlab : _ = Γ.a := (congrArg Fact.label heq).symm
              left; exact ⟨⟨0, by omega⟩, hlab⟩
            · rcases List.mem_flatMap.mp he with ⟨⟨e0, idx0⟩, _, hfm⟩
              rcases List.mem_map.mp hfm with ⟨f0, hf0, heq⟩
              have hlab : c = f0.label := (congrArg Fact.label heq).symm
              rw [hlab]
              exact compDB_label_in_cycleAlphabet C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf0))
          · exact ih c hrest
      exact aux hw
    rcases word_over_cycle_alphabet hif hch C hLw hsub with ⟨i, _, hw_eq⟩ | ⟨ia, ib, hw_eq, _⟩
    · rcases cycleWord_first_last C i with ⟨a, b, hwi, _⟩
      rw [hw_eq, hwi]; simp
    · rw [hw_eq]; simp
  -- Key structural lemma: any walk starting at Sum.inr (idx, x) stays entirely inside copy `idx`!
  have hstay : ∀ (idx : Nat) (hidx : idx < edges.length) {a b : EncNode n} {w0 : List α}
      {fs0 : List (Fact (EncNode n) α)} (x : GadNode),
      a = Sum.inr (idx, x) →
      IsWalk (encodeGraph Γ n edges) a b w0 fs0 →
      ∃ (y : GadNode) (fs' : List (Fact GadNode α)),
        IsWalk (compDB C) x y w0 fs' ∧
        ∀ f' ∈ fs', f' ∈ Γ.D ∧ liftFact Γ idx (edges[idx]'hidx) f' ∈ fs0 := by
    intro idx hidx a b w0 fs0 x ha hwk
    induction hwk generalizing x with
    | nil _ => exact ⟨x, [], IsWalk.nil x, fun _ h => by simp at h⟩
    | @cons u0 v0 z0 c w1 fs1 hf hrest ih =>
      subst ha
      -- hf ∈ encodeGraph has tail Sum.inr (idx, x), so it CANNOT be a vertexFact,
      -- and MUST be liftFact Γ idx (edges[idx]) f0 for some f0 ∈ Γ.D!
      unfold encodeGraph at hf
      rcases List.mem_append.mp hf with hv | he
      · exfalso; rcases List.mem_map.mp hv with ⟨_, _, heq⟩
        have ht := congrArg Fact.tail heq; cases ht
      · rcases List.mem_flatMap.mp he with ⟨⟨e0, idx0⟩, hzip, hfm⟩
        rcases List.mem_map.mp hfm with ⟨f0, hf0, heq⟩
        have ht : liftNode Γ idx0 e0 f0.tail = Sum.inr (idx, x) := congrArg Fact.tail heq
        have htail_cases : idx0 = idx ∧ f0.tail = x := by
          unfold liftNode at ht
          by_cases h1 : f0.tail = Γ.t_in
          · simp only [h1, ite_true] at ht; cases ht
          · simp only [h1, ite_false] at ht
            by_cases h2 : f0.tail = Γ.t_out
            · simp only [h2, ite_true] at ht; cases ht
            · simp only [h2, ite_false] at ht
              exact Prod.mk.inj (Sum.inr.inj ht)
        rcases htail_cases with ⟨hidx_eq, hx_eq⟩
        subst idx0
        have he0_eq : e0 = edges[idx]'hidx := by
          rcases (mem_zipIdx_spec edges 0 e0 idx).mp hzip with ⟨_, _, hget⟩
          simp only [Nat.sub_zero] at hget
          exact hget.symm
        subst he0_eq
        have hv0 : v0 = Sum.inr (idx, f0.head) := by
          have := congrArg Fact.head heq
          rw [liftFact_head_inr Γ idx _ hf0] at this
          exact this.symm
        have hlab : f0.label = c := congrArg Fact.label heq
        rcases ih f0.head hv0 with ⟨y, fs', hwk', hfs'⟩
        have hf0_comp : Fact.mk x c f0.head ∈ compDB C := by
          have : Fact.mk x c f0.head = f0 := by
            rcases f0 with ⟨ft, fl, fh⟩; dsimp only at hx_eq hlab; subst hx_eq; subst hlab; rfl
          rw [this]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf0)
        refine ⟨y, Fact.mk x c f0.head :: fs', IsWalk.cons hf0_comp hwk', ?_⟩
        intro f' hf'
        rcases List.mem_cons.mp hf' with rfl | htl
        · have hf0_eq : Fact.mk x c f0.head = f0 := by
            rcases f0 with ⟨ft, fl, fh⟩; dsimp only at hx_eq hlab; subst hx_eq; subst hlab; rfl
          rw [hf0_eq, heq]
          exact ⟨hf0, List.mem_cons_self⟩
        · rcases hfs' f' htl with ⟨hD, hmem⟩
          exact ⟨hD, List.mem_cons_of_mem _ hmem⟩
  -- Now inspect the first two edges of `hw` (possible since `w.length ≥ 2`)!
  cases hw with
  | nil _ => simp at hlen_ge2
  | @cons u0 v0 z0 c0 w1 fs1 hf0 hrest =>
    cases hrest with
    | nil _ => simp at hlen_ge2
    | @cons _ v1 _ c1 w2 fs2 hf1 hrest2 =>
      -- Check whether hf0 is a vertexFact or a lifted Γ.D fact!
      unfold encodeGraph at hf0
      rcases List.mem_append.mp hf0 with hv0 | he0
      · -- hf0 is vertexFact Γ.a u_v, so v0 = Sum.inl (u_v, true)!
        rcases List.mem_map.mp hv0 with ⟨uv, _, heq0⟩
        have hv0_eq : v0 = Sum.inl (uv, true) := (congrArg Fact.head heq0).symm
        have hc0_eq : c0 = Γ.a := (congrArg Fact.label heq0).symm
        -- hf1 has tail v0 = Sum.inl (uv, true), so hf1 CANNOT be a vertexFact (tail has false)!
        -- Hence hf1 = liftFact Γ idx (edges[idx]) f1 for some f1 ∈ Γ.D with f1.tail = Γ.t_in or Γ.t_out!
        unfold encodeGraph at hf1
        rcases List.mem_append.mp hf1 with hv1 | he1
        · exfalso; rcases List.mem_map.mp hv1 with ⟨_, _, heq1⟩
          have := congrArg Fact.tail heq1; rw [hv0_eq] at this
          exact Bool.noConfusion (congrArg Prod.snd (Sum.inl.inj this))
        · rcases List.mem_flatMap.mp he1 with ⟨⟨e1, idx⟩, hzip, hfm1⟩
          rcases List.mem_map.mp hfm1 with ⟨f1, hf1D, heq1⟩
          rcases (mem_zipIdx_spec edges 0 e1 idx).mp hzip with ⟨_, hidx, he1_eq⟩
          simp only [Nat.sub_zero] at hidx he1_eq
          subst he1_eq
          have htail1 : liftNode Γ idx (edges[idx]'hidx) f1.tail = Sum.inl (uv, true) := by
            rw [← hv0_eq]; exact congrArg Fact.tail heq1
          have hv1_eq : v1 = Sum.inr (idx, f1.head) := by
            have := congrArg Fact.head heq1
            rw [liftFact_head_inr Γ idx _ hf1D] at this
            exact this.symm
          have hc1_eq : f1.label = c1 := congrArg Fact.label heq1
          rcases hstay idx hidx f1.head hv1_eq hrest2 with ⟨y, fs', hwk', hfs'⟩
          -- Determine whether f1.tail = Γ.t_in (so uv = e1.1) or f1.tail = Γ.t_out (so uv = e1.2)!
          unfold liftNode at htail1
          by_cases htin : f1.tail = Γ.t_in
          · simp only [htin, ite_true] at htail1
            have huv : (edges[idx]'hidx).1 = uv := congrArg Prod.fst (Sum.inl.inj htail1)
            have hf0_comp : Fact.mk (GadNode.main (mainId C (⟨0, by omega⟩, false))) c0 Γ.t_in ∈ compDB C := by
              have : Fact.mk (GadNode.main (mainId C (⟨0, by omega⟩, false))) c0 Γ.t_in = mainFact C ⟨0, by omega⟩ := by
                unfold mainFact mainLabel; rw [hc0_eq]; simp [Γ, uniformPreGadget, gadTIn, show 0 < C.k + 3 by omega, Nat.zero_mod]
              rw [this]; exact List.mem_cons_self
            have hf1_comp : Fact.mk Γ.t_in c1 f1.head ∈ compDB C := by
              have : Fact.mk Γ.t_in c1 f1.head = f1 := by
                rcases f1 with ⟨ft, fl, fh⟩; dsimp only at htin hc1_eq; subst htin; subst hc1_eq; rfl
              rw [this]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf1D)
            refine ⟨idx, hidx, _, y, _, IsWalk.cons hf0_comp (IsWalk.cons hf1_comp hwk'), ?_⟩
            intro f' hf'
            rcases List.mem_cons.mp hf' with rfl | hrest'
            · refine ⟨fun _ => ?_, fun h => ?_, fun hD => ?_⟩
              · rw [huv, heq0]; exact List.mem_cons_self
              · exfalso
                have heq_f : mainFact C ⟨0, by omega⟩ = mainFact C ⟨C.k + 4, by omega⟩ := by
                  have h0 : Fact.mk (GadNode.main (mainId C (⟨0, by omega⟩, false))) c0 Γ.t_in = mainFact C ⟨0, by omega⟩ := by
                    unfold mainFact mainLabel; rw [hc0_eq]; simp [Γ, uniformPreGadget, gadTIn, show 0 < C.k + 3 by omega, Nat.zero_mod]
                  exact h0.symm.trans h
                have := congrArg Fin.val (mainFact_inj C heq_f); dsimp only at this; omega
              · exfalso
                have h0 : Fact.mk (GadNode.main (mainId C (⟨0, by omega⟩, false))) c0 Γ.t_in = mainFact C ⟨0, by omega⟩ := by
                  unfold mainFact mainLabel; rw [hc0_eq]; simp [Γ, uniformPreGadget, gadTIn, show 0 < C.k + 3 by omega, Nat.zero_mod]
                rw [h0] at hD
                exact (List.nodup_cons.mp (compDB_nodup hch C)).1 (List.mem_cons_of_mem _ hD)
            · rcases List.mem_cons.mp hrest' with rfl | htl'
              · have hf1_eq : Fact.mk Γ.t_in c1 f1.head = f1 := by
                  rcases f1 with ⟨ft, fl, fh⟩; dsimp only at htin hc1_eq; subst htin; subst hc1_eq; rfl
                refine ⟨fun h => ?_, fun h => ?_, fun _ => ?_⟩
                · exfalso; rw [hf1_eq] at h
                  exact (List.nodup_cons.mp (compDB_nodup hch C)).1 (List.mem_cons_of_mem _ (h ▸ hf1D))
                · exfalso; rw [hf1_eq] at h
                  exact (List.nodup_cons.mp (List.nodup_cons.mp (compDB_nodup hch C)).2).1 (h ▸ hf1D)
                · rw [hf1_eq, heq1]; exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases hfs' f' htl' with ⟨hD, hmem⟩
                refine ⟨fun h => ?_, fun h => ?_, fun _ => ?_⟩
                · exfalso; exact (List.nodup_cons.mp (compDB_nodup hch C)).1 (List.mem_cons_of_mem _ (h ▸ hD))
                · exfalso; exact (List.nodup_cons.mp (List.nodup_cons.mp (compDB_nodup hch C)).2).1 (h ▸ hD)
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)
          · simp only [htin, ite_false] at htail1
            by_cases htout : f1.tail = Γ.t_out
            · simp only [htout, ite_true] at htail1
              have huv : (edges[idx]'hidx).2 = uv := congrArg Prod.fst (Sum.inl.inj htail1)
              have hf0_comp : Fact.mk (GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false))) c0 Γ.t_out ∈ compDB C := by
                have : Fact.mk (GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false))) c0 Γ.t_out = mainFact C ⟨C.k + 4, by omega⟩ := by
                  unfold mainFact mainLabel; rw [hc0_eq]
                  simp [Γ, uniformPreGadget, gadTOut, show ¬ (C.k + 4 < C.k + 3) by omega, show C.k + 4 ≠ C.k + 3 by omega]
                rw [this]; exact List.mem_cons_of_mem _ List.mem_cons_self
              have hf1_comp : Fact.mk Γ.t_out c1 f1.head ∈ compDB C := by
                have : Fact.mk Γ.t_out c1 f1.head = f1 := by
                  rcases f1 with ⟨ft, fl, fh⟩; dsimp only at htout hc1_eq; subst htout; subst hc1_eq; rfl
                rw [this]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf1D)
              refine ⟨idx, hidx, _, y, _, IsWalk.cons hf0_comp (IsWalk.cons hf1_comp hwk'), ?_⟩
              intro f' hf'
              rcases List.mem_cons.mp hf' with rfl | hrest'
              · refine ⟨fun h => ?_, fun _ => ?_, fun hD => ?_⟩
                · exfalso
                  have h4 : Fact.mk (GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false))) c0 Γ.t_out = mainFact C ⟨C.k + 4, by omega⟩ := by
                    unfold mainFact mainLabel; rw [hc0_eq]
                    simp [Γ, uniformPreGadget, gadTOut, show ¬ (C.k + 4 < C.k + 3) by omega, show C.k + 4 ≠ C.k + 3 by omega]
                  have := congrArg Fin.val (mainFact_inj C (h4.symm.trans h)); dsimp only at this; omega
                · rw [huv, heq0]; exact List.mem_cons_self
                · exfalso
                  have h4 : Fact.mk (GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false))) c0 Γ.t_out = mainFact C ⟨C.k + 4, by omega⟩ := by
                    unfold mainFact mainLabel; rw [hc0_eq]
                    simp [Γ, uniformPreGadget, gadTOut, show ¬ (C.k + 4 < C.k + 3) by omega, show C.k + 4 ≠ C.k + 3 by omega]
                  rw [h4] at hD
                  exact (List.nodup_cons.mp (List.nodup_cons.mp (compDB_nodup hch C)).2).1 hD
              · rcases List.mem_cons.mp hrest' with rfl | htl'
                · have hf1_eq : Fact.mk Γ.t_out c1 f1.head = f1 := by
                    rcases f1 with ⟨ft, fl, fh⟩; dsimp only at htout hc1_eq; subst htout; subst hc1_eq; rfl
                  refine ⟨fun h => ?_, fun h => ?_, fun _ => ?_⟩
                  · exfalso; rw [hf1_eq] at h
                    exact (List.nodup_cons.mp (compDB_nodup hch C)).1 (List.mem_cons_of_mem _ (h ▸ hf1D))
                  · exfalso; rw [hf1_eq] at h
                    exact (List.nodup_cons.mp (List.nodup_cons.mp (compDB_nodup hch C)).2).1 (h ▸ hf1D)
                  · rw [hf1_eq, heq1]; exact List.mem_cons_of_mem _ List.mem_cons_self
                · rcases hfs' f' htl' with ⟨hD, hmem⟩
                  refine ⟨fun h => ?_, fun h => ?_, fun _ => ?_⟩
                  · exfalso; exact (List.nodup_cons.mp (compDB_nodup hch C)).1 (List.mem_cons_of_mem _ (h ▸ hD))
                  · exfalso; exact (List.nodup_cons.mp (List.nodup_cons.mp (compDB_nodup hch C)).2).1 (h ▸ hD)
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)
            · simp only [htout, ite_false] at htail1; cases htail1
      · -- hf0 is a lifted Γ.D fact! So v0 = Sum.inr (idx, f0.head) and the entire walk stays in copy idx!
        rcases List.mem_flatMap.mp he0 with ⟨⟨e0, idx⟩, hzip, hfm0⟩
        rcases List.mem_map.mp hfm0 with ⟨f0, hf0D, heq0⟩
        rcases (mem_zipIdx_spec edges 0 e0 idx).mp hzip with ⟨_, hidx, he0_eq⟩
        simp only [Nat.sub_zero] at hidx he0_eq
        subst he0_eq
        have hv0_eq : v0 = Sum.inr (idx, f0.head) := by
          have := congrArg Fact.head heq0
          rw [liftFact_head_inr Γ idx _ hf0D] at this
          exact this.symm
        have hc0_eq : f0.label = c0 := congrArg Fact.label heq0
        rcases hstay idx hidx f0.head hv0_eq (IsWalk.cons hf1 hrest2) with ⟨y, fs', hwk', hfs'⟩
        have hf0_comp : Fact.mk f0.tail c0 f0.head ∈ compDB C := by
          have : Fact.mk f0.tail c0 f0.head = f0 := by
            rcases f0 with ⟨ft, fl, fh⟩; dsimp only at hc0_eq; subst hc0_eq; rfl
          rw [this]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf0D)
        refine ⟨idx, hidx, f0.tail, y, Fact.mk f0.tail c0 f0.head :: fs', IsWalk.cons hf0_comp hwk', ?_⟩
        intro f' hf'
        rcases List.mem_cons.mp hf' with rfl | htl'
        · have hf0_eq : Fact.mk f0.tail c0 f0.head = f0 := by
            rcases f0 with ⟨ft, fl, fh⟩; dsimp only at hc0_eq; subst hc0_eq; rfl
          refine ⟨fun h => ?_, fun h => ?_, fun _ => ?_⟩
          · exfalso; rw [hf0_eq] at h
            exact (List.nodup_cons.mp (compDB_nodup hch C)).1 (List.mem_cons_of_mem _ (h ▸ hf0D))
          · exfalso; rw [hf0_eq] at h
            exact (List.nodup_cons.mp (List.nodup_cons.mp (compDB_nodup hch C)).2).1 (h ▸ hf0D)
          · rw [hf0_eq, heq0]; exact List.mem_cons_self
        · rcases hfs' f' htl' with ⟨hD, hmem⟩
          refine ⟨fun h => ?_, fun h => ?_, fun _ => ?_⟩
          · exfalso; exact (List.nodup_cons.mp (compDB_nodup hch C)).1 (List.mem_cons_of_mem _ (h ▸ hD))
          · exfalso; exact (List.nodup_cons.mp (List.nodup_cons.mp (compDB_nodup hch C)).2).1 (h ▸ hD)
          · exact List.mem_cons_of_mem _ hmem

/-- **Main Theorem (`conjecture_7_4`, Amarilli et al. Conjecture 7.4)**:
    For every finite alphabet `alphabet` over any type `α` and every infix-free chain
    language `L` over `alphabet` whose endpoint graph is not bipartite, there exists a
    fixed pre-gadget `Γ` and constant `c` (depending only on `L`) such that for every
    finite loopless undirected graph `G = (n, edges)` and threshold `r`:
    - `encodeGraph Γ n edges` is duplicate-free (`Nodup`) of linear size `n + |edges| * |Γ.D|`,
    - `HasVertexCover n edges r ↔ HasResilienceAtMost L (encodeGraph Γ n edges) (r + c * |edges|)`.
    This is a linear-time many-one reduction from Vertex Cover to `Res_set(L)` in data complexity. -/
theorem conjecture_7_4 {α : Type} [DecidableEq α]
    (alphabet : List α) (L : List α → Prop)
    (_hover : OverAlphabet alphabet L)
    (hif : IsInfixFree L)
    (hch : IsChainLanguage L)
    (hnb : ¬ IsBipartite alphabet L) :
    ∃ (Γ : PreGadget GadNode α) (c : Nat),
      ∀ (n : Nat) (edges : List (Fin n × Fin n)),
        (∀ e ∈ edges, e.1 ≠ e.2) →
        (encodeGraph Γ n edges).Nodup ∧
        (encodeGraph Γ n edges).length = n + edges.length * Γ.D.length ∧
        ∀ (r : Nat),
          HasVertexCover n edges r ↔
          HasResilienceAtMost L (encodeGraph Γ n edges) (r + c * edges.length) := by
  rcases exists_oriented_odd_cycle (alphabet := alphabet) hnb with ⟨C⟩
  have hk := C.hk_ge
  have hkodd := C.hk_odd
  let m := (C.k - 1) / 2
  have hkm : C.k = 2 * m + 1 := by omega
  let Γ := uniformPreGadget hch C
  refine ⟨Γ, m + 2, ?_⟩
  intro n edges hloopless
  refine ⟨encodeGraph_nodup Γ n edges hloopless, encodeGraph_length Γ n edges, ?_⟩
  intro r
  constructor
  · -- Forward direction: VertexCover of size ≤ r => Resilience contingency set of size ≤ r + (m + 2) * |edges|
    rintro ⟨VC, hVC_nd, hVC_len, hVC_cov⟩
    -- For each edge (idx, e), choose m+2 internal main facts hitting all intendedMatches:
    -- if e.1 ∈ VC, pick {2, 4, ..., 2m+4}; else (so e.2 ∈ VC) pick {1, 3, ..., 2m+3}.
    let edgeDel (e : Fin n × Fin n) (idx : Nat) : List (Fact (EncNode n) α) :=
      if e.1 ∈ VC then
        (List.finRange (m + 2)).map fun t =>
          liftFact Γ idx e (mainFact C ⟨2 * t.1 + 2, by omega⟩)
      else
        (List.finRange (m + 2)).map fun t =>
          liftFact Γ idx e (mainFact C ⟨2 * t.1 + 1, by omega⟩)
    let S_v : List (Fact (EncNode n) α) := VC.map (vertexFact Γ.a)
    let S_e : List (Fact (EncNode n) α) := (edges.zipIdx).flatMap fun ⟨e, idx⟩ => edgeDel e idx
    let S := S_v ++ S_e
    have hmain_in_D : ∀ p : Fin (C.k + 5), 1 ≤ p.1 → p.1 ≤ C.k + 3 → mainFact C p ∈ Γ.D := by
      intro p hp1 hp2
      simp only [Γ, uniformPreGadget, gadDB, gadMainFacts, List.mem_append, List.mem_map]
      left; refine ⟨⟨p.1 - 1, by omega⟩, List.mem_finRange _, ?_⟩
      congr 1; apply Fin.ext; dsimp only; omega
    have hedgeDel_sub : ∀ e idx, (e, idx) ∈ edges.zipIdx →
        ∀ f ∈ edgeDel e idx, f ∈ encodeGraph Γ n edges := by
      intro e idx hzip f hf
      unfold encodeGraph
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨(e, idx), hzip, ?_⟩
      unfold edgeDel at hf
      by_cases h1 : e.1 ∈ VC
      · simp only [h1, ite_true, List.mem_map] at hf
        rcases hf with ⟨t, _, rfl⟩
        exact List.mem_map.mpr ⟨_, hmain_in_D ⟨2 * t.1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega), rfl⟩
      · simp only [h1, ite_false, List.mem_map] at hf
        rcases hf with ⟨t, _, rfl⟩
        exact List.mem_map.mpr ⟨_, hmain_in_D ⟨2 * t.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega), rfl⟩
    have hS_sub : ∀ f ∈ S, f ∈ encodeGraph Γ n edges := by
      intro f hf
      rcases List.mem_append.mp hf with hv | he
      · rcases List.mem_map.mp hv with ⟨u, _, rfl⟩
        unfold encodeGraph; exact List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_finRange _, rfl⟩)
      · rcases List.mem_flatMap.mp he with ⟨⟨e, idx⟩, hzip, hfe⟩
        exact hedgeDel_sub e idx hzip f hfe
    have hS_nd : S.Nodup := by
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact nodup_map_of_inj (fun u v h => congrArg Prod.fst (Sum.inl.inj (congrArg Fact.tail h))) hVC_nd
      · have hzip_nd : (edges.zipIdx).Nodup := by
          have aux : ∀ (l : List (Fin n × Fin n)) (k : Nat), (l.zipIdx k).Nodup := by
            intro l; induction l with
            | nil => intro _; exact List.nodup_nil
            | cons x xs ih =>
              intro k; rw [List.zipIdx_cons, List.nodup_cons]
              exact ⟨fun hm => by have := ((mem_zipIdx_spec xs (k + 1) x k).mp hm).1; omega, ih (k + 1)⟩
          exact aux edges 0
        refine nodup_flatMap_of hzip_nd ?_ ?_
        · rintro ⟨e, idx⟩ hzip
          rcases (mem_zipIdx_spec edges 0 e idx).mp hzip with ⟨_, hlt, he_eq⟩
          simp only [Nat.sub_zero] at hlt he_eq
          have hne := hloopless e (he_eq ▸ List.getElem_mem hlt)
          have hlift_inj : ∀ f1 f2 : Fact GadNode α, liftFact Γ idx e f1 = liftFact Γ idx e f2 → f1 = f2 := by
            intro ⟨t1, l1, h1⟩ ⟨t2, l2, h2⟩ hf
            have ht := liftNode_inj Γ idx hne (congrArg Fact.tail hf)
            have hl := congrArg Fact.label hf
            have hh := liftNode_inj Γ idx hne (congrArg Fact.head hf)
            dsimp only [liftFact] at ht hl hh; subst ht; subst hl; subst hh; rfl
          unfold edgeDel
          by_cases h1 : e.1 ∈ VC
          · simp only [h1, ite_true]
            exact nodup_map_of_inj (fun a b hab => by
              have hval := congrArg Fin.val (mainFact_inj C (hlift_inj _ _ hab))
              dsimp only at hval; exact Fin.ext (by omega))
              (List.nodup_finRange _)
          · simp only [h1, ite_false]
            exact nodup_map_of_inj (fun a b hab => by
              have hval := congrArg Fin.val (mainFact_inj C (hlift_inj _ _ hab))
              dsimp only at hval; exact Fin.ext (by omega))
              (List.nodup_finRange _)
        · rintro ⟨e1, idx1⟩ hzip1 ⟨e2, idx2⟩ hzip2 hne z hz1 hz2
          have hex : ∀ e idx z, z ∈ edgeDel e idx → ∃ f0 ∈ Γ.D, z = liftFact Γ idx e f0 := by
            intro e idx z hz
            unfold edgeDel at hz
            by_cases h1 : e.1 ∈ VC
            · simp only [h1, ite_true, List.mem_map] at hz
              rcases hz with ⟨t, _, rfl⟩; exact ⟨_, hmain_in_D ⟨2 * t.1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega), rfl⟩
            · simp only [h1, ite_false, List.mem_map] at hz
              rcases hz with ⟨t, _, rfl⟩; exact ⟨_, hmain_in_D ⟨2 * t.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega), rfl⟩
          rcases hex e1 idx1 z hz1 with ⟨f1, hf1, rfl⟩
          rcases hex e2 idx2 _ hz2 with ⟨f2, hf2, heq⟩
          have hhead := congrArg Fact.head heq
          rw [liftFact_head_inr Γ idx1 e1 hf1, liftFact_head_inr Γ idx2 e2 hf2] at hhead
          have hidx : idx1 = idx2 := (Prod.mk.inj (Sum.inr.inj hhead)).1
          subst hidx
          rcases (mem_zipIdx_spec edges 0 e1 idx1).mp hzip1 with ⟨_, _, h1⟩
          rcases (mem_zipIdx_spec edges 0 e2 idx1).mp hzip2 with ⟨_, _, h2⟩
          simp only [Nat.sub_zero] at h1 h2
          exact hne (Prod.ext (h1.symm.trans h2) rfl)
      · intro f hf g hg heq; subst heq
        rcases List.mem_map.mp hf with ⟨u, _, rfl⟩
        rcases List.mem_flatMap.mp hg with ⟨⟨e, idx⟩, _, hge⟩
        unfold edgeDel at hge
        by_cases h1 : e.1 ∈ VC
        · simp only [h1, ite_true, List.mem_map] at hge
          rcases hge with ⟨t, _, heq'⟩
          have hh := congrArg Fact.head heq'
          rw [liftFact_head_inr Γ idx e (hmain_in_D ⟨2 * t.1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))] at hh
          cases hh
        · simp only [h1, ite_false, List.mem_map] at hge
          rcases hge with ⟨t, _, heq'⟩
          have hh := congrArg Fact.head heq'
          rw [liftFact_head_inr Γ idx e (hmain_in_D ⟨2 * t.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))] at hh
          cases hh
    have hS_len : S.length ≤ r + (m + 2) * edges.length := by
      have hlen_Se : S_e.length = (m + 2) * edges.length := by
        have haux : ∀ (l : List ((Fin n × Fin n) × Nat)),
            (l.flatMap fun ⟨e, idx⟩ => edgeDel e idx).length = l.length * (m + 2) := by
          intro l; induction l with
          | nil => simp
          | cons hd tl ih =>
            rcases hd with ⟨e, idx⟩
            have hed : (edgeDel e idx).length = m + 2 := by
              unfold edgeDel; split <;> simp
            simp [List.flatMap_cons, List.length_append, ih, hed, Nat.succ_mul, Nat.add_comm]
        rw [show S_e.length = (edges.zipIdx).length * (m + 2) from haux _, List.length_zipIdx, Nat.mul_comm]
      have hlen_Sv : S_v.length = VC.length := List.length_map _
      show (S_v ++ S_e).length ≤ r + (m + 2) * edges.length
      rw [List.length_append, hlen_Sv, hlen_Se]; omega
    refine ⟨S, hS_nd, hS_sub, hS_len, ?_⟩
    -- Show no L-walk survives in (encodeGraph Γ n edges).filter (· ∉ S)
    rintro ⟨u, v, w, fs, hLw, hwk_filt⟩
    have hwalk_sub : ∀ {D1 D2 : Database (EncNode n) α}, (∀ f ∈ D1, f ∈ D2) →
        ∀ {a b w0 fs0}, IsWalk D1 a b w0 fs0 → IsWalk D2 a b w0 fs0 ∧ ∀ f ∈ fs0, f ∈ D1 := by
      intro D1 D2 hsub a b w0 fs0 hwk
      induction hwk with
      | nil _ => exact ⟨IsWalk.nil _, fun _ h => by simp at h⟩
      | cons hf _ ih => exact ⟨IsWalk.cons (hsub _ hf) ih.1, fun f hmem => by
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact hf
          · exact ih.2 f htl⟩
    rcases hwalk_sub (fun f hf => (List.mem_filter.mp hf).1) hwk_filt with ⟨hwk_enc, hfs_filt⟩
    have hfs_notS : ∀ f ∈ fs, f ∉ S := fun f hf => of_decide_eq_true (List.mem_filter.mp (hfs_filt f hf)).2
    rcases walk_isolation hif hch C n edges hloopless hLw hwk_enc with ⟨idx, hidx, u', v', fs', hwk_comp, hproj⟩
    rcases walk_in_compDB_is_intended hif hch C hLw hwk_comp with ⟨pe, hpe⟩
    let e := edges[idx]'hidx
    have hzip_e : (e, idx) ∈ edges.zipIdx :=
      (mem_zipIdx_spec edges 0 e idx).mpr ⟨Nat.zero_le _, by simp [hidx], by simp [e]⟩
    -- Both mainFact C ⟨pe.1, _⟩ and mainFact C ⟨pe.1 + 1, _⟩ belong to fs'!
    have hmem_pe0 : mainFact C ⟨pe.1, by omega⟩ ∈ fs' := by
      rw [hpe]
      rcases pair_endpoints_eq_path C pe with ⟨hf, _⟩ | ⟨_, hl⟩
      · simp only [intendedMatch, List.mem_cons]
        left; exact congrArg (mainFact C) (Fin.ext (by dsimp only; omega))
      · simp only [intendedMatch, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        right; right; exact congrArg (mainFact C) (Fin.ext (by dsimp only; omega))
    have hmem_pe1 : mainFact C ⟨pe.1 + 1, by omega⟩ ∈ fs' := by
      rw [hpe]
      rcases pair_endpoints_eq_path C pe with ⟨_, hl⟩ | ⟨hf, _⟩
      · simp only [intendedMatch, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        right; right; exact congrArg (mainFact C) (Fin.ext (by dsimp only; omega))
      · simp only [intendedMatch, List.mem_cons]
        left; exact congrArg (mainFact C) (Fin.ext (by dsimp only; omega))
    by_cases he1 : e.1 ∈ VC
    · by_cases hpar : pe.1 % 2 = 0
      · by_cases hpe0 : pe.1 = 0
        · have h0 : mainFact C ⟨pe.1, by omega⟩ = mainFact C ⟨0, by omega⟩ := by congr 1; exact Fin.ext hpe0
          have hv_in_fs := (hproj _ hmem_pe0).1 h0
          have hv_in_S : vertexFact Γ.a e.1 ∈ S := List.mem_append_left _ (List.mem_map.mpr ⟨e.1, he1, rfl⟩)
          exact hfs_notS _ hv_in_fs hv_in_S
        · have hD : mainFact C ⟨pe.1, by omega⟩ ∈ Γ.D := hmain_in_D ⟨pe.1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have hlift_fs := (hproj _ hmem_pe0).2.2 hD
          have hlift_S : liftFact Γ idx e (mainFact C ⟨pe.1, by omega⟩) ∈ S := by
            apply List.mem_append_right
            refine List.mem_flatMap.mpr ⟨(e, idx), hzip_e, ?_⟩
            unfold edgeDel; simp only [he1, ite_true, List.mem_map]
            refine ⟨⟨(pe.1 - 2) / 2, by omega⟩, List.mem_finRange _, ?_⟩
            congr 1; congr 1; apply Fin.ext; dsimp only; omega
          exact hfs_notS _ hlift_fs hlift_S
      · have hD : mainFact C ⟨pe.1 + 1, by omega⟩ ∈ Γ.D := hmain_in_D ⟨pe.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hlift_fs := (hproj _ hmem_pe1).2.2 hD
        have hlift_S : liftFact Γ idx e (mainFact C ⟨pe.1 + 1, by omega⟩) ∈ S := by
          apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨(e, idx), hzip_e, ?_⟩
          unfold edgeDel; simp only [he1, ite_true, List.mem_map]
          refine ⟨⟨(pe.1 - 1) / 2, by omega⟩, List.mem_finRange _, ?_⟩
          congr 1; congr 1; apply Fin.ext; dsimp only; omega
        exact hfs_notS _ hlift_fs hlift_S
    · have he2 : e.2 ∈ VC := by
        rcases hVC_cov e (List.getElem_mem hidx) with h | h
        · exact absurd h he1
        · exact h
      by_cases hpar : pe.1 % 2 = 1
      · have hD : mainFact C ⟨pe.1, by omega⟩ ∈ Γ.D := hmain_in_D ⟨pe.1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hlift_fs := (hproj _ hmem_pe0).2.2 hD
        have hlift_S : liftFact Γ idx e (mainFact C ⟨pe.1, by omega⟩) ∈ S := by
          apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨(e, idx), hzip_e, ?_⟩
          unfold edgeDel; simp only [he1, ite_false, List.mem_map]
          refine ⟨⟨(pe.1 - 1) / 2, by omega⟩, List.mem_finRange _, ?_⟩
          congr 1; congr 1; apply Fin.ext; dsimp only; omega
        exact hfs_notS _ hlift_fs hlift_S
      · by_cases hlast : pe.1 + 1 = C.k + 4
        · have h4 : mainFact C ⟨pe.1 + 1, by omega⟩ = mainFact C ⟨C.k + 4, by omega⟩ := by congr 1; exact Fin.ext hlast
          have hv_in_fs := (hproj _ hmem_pe1).2.1 h4
          have hv_in_S : vertexFact Γ.a e.2 ∈ S := List.mem_append_left _ (List.mem_map.mpr ⟨e.2, he2, rfl⟩)
          exact hfs_notS _ hv_in_fs hv_in_S
        · have hD : mainFact C ⟨pe.1 + 1, by omega⟩ ∈ Γ.D := hmain_in_D ⟨pe.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have hlift_fs := (hproj _ hmem_pe1).2.2 hD
          have hlift_S : liftFact Γ idx e (mainFact C ⟨pe.1 + 1, by omega⟩) ∈ S := by
            apply List.mem_append_right
            refine List.mem_flatMap.mpr ⟨(e, idx), hzip_e, ?_⟩
            unfold edgeDel; simp only [he1, ite_false, List.mem_map]
            refine ⟨⟨pe.1 / 2, by omega⟩, List.mem_finRange _, ?_⟩
            congr 1; congr 1; apply Fin.ext; dsimp only; omega
          exact hfs_notS _ hlift_fs hlift_S
  · -- Backward direction: Resilience contingency set S of size ≤ r + (m + 2) * |edges| => VertexCover of size ≤ r
    rintro ⟨S, hS_nd, hS_sub, hS_len, hS_unsat⟩
    -- Partition S into vertex facts V_S and per-edge internal deletions I_idx!
    let V_S : List (Fin n) := (List.finRange n).filter (fun u => decide (vertexFact Γ.a u ∈ S))
    let I_edge (idx : Nat) : List (Fact (EncNode n) α) :=
      S.filter (fun f => match f.head with | Sum.inr (j, _) => decide (j = idx) | Sum.inl _ => false)
    -- Every edge copy idx has |I_edge idx| >= m + 2, and if neither endpoint is in V_S, |I_edge idx| >= m + 3!
    have hedge_hit : ∀ (idx : Nat) (hidx : idx < edges.length) (pe : Fin (C.k + 4)),
        let e := edges[idx]'hidx
        (∃ f ∈ intendedMatch C pe,
          (f = mainFact C ⟨0, by omega⟩ ∧ vertexFact Γ.a e.1 ∈ S) ∨
          (f = mainFact C ⟨C.k + 4, by omega⟩ ∧ vertexFact Γ.a e.2 ∈ S) ∨
          (f ∈ Γ.D ∧ liftFact Γ idx e f ∈ I_edge idx)) := by
      intro idx hidx pe
      -- Lift intendedMatch_isWalk C pe into encodeGraph; since S falsifies Q_L, some fact of the lifted walk must be in S!
      rcases intendedMatch_isWalk C pe with ⟨hLw, hwk⟩
      have hlift_all := lift_compDB_walk hch C n edges idx hidx
      let e := edges[idx]'hidx
      let liftN : GadNode → EncNode n := fun x =>
        if x = GadNode.main (mainId C (⟨0, by omega⟩, false)) then Sum.inl (e.1, false)
        else if x = GadNode.main (mainId C (⟨C.k + 4, by omega⟩, false)) then Sum.inl (e.2, false)
        else liftNode Γ idx e x
      let liftF : Fact GadNode α → Fact (EncNode n) α := fun f => Fact.mk (liftN f.tail) f.label (liftN f.head)
      apply Classical.byContradiction
      intro hno
      -- If no fact in intendedMatch C pe is hit, the lifted walk survives in D.filter (· ∉ S)!
      have hwalk_lift : ∀ {a b : GadNode} {w0 : List α} {fs0 : List (Fact GadNode α)},
          IsWalk (compDB C) a b w0 fs0 →
          (∀ f ∈ fs0, f ∈ intendedMatch C pe) →
          IsWalk ((encodeGraph Γ n edges).filter (fun f => decide (f ∉ S))) (liftN a) (liftN b) w0 (fs0.map liftF) := by
        intro a b w0 fs0 hwk0 hsub0
        induction hwk0 with
        | nil v => exact IsWalk.nil _
        | @cons a0 b0 c0 x0 w1 fs1 hf0 hrest ih =>
          have hmem_m : Fact.mk a0 x0 b0 ∈ intendedMatch C pe := hsub0 _ List.mem_cons_self
          have hl := hlift_all _ hf0
          have hnotS : liftF (Fact.mk a0 x0 b0) ∉ S := by
            intro hinS
            rcases List.mem_cons.mp hf0 with h0 | h1
            · exact hno ⟨_, hmem_m, Or.inl ⟨h0, (hl.1 h0) ▸ hinS⟩⟩
            · rcases List.mem_cons.mp h1 with h4 | hD
              · exact hno ⟨_, hmem_m, Or.inr (Or.inl ⟨h4, (hl.2.1 h4) ▸ hinS⟩)⟩
              · have hlf : liftF (Fact.mk a0 x0 b0) = liftFact Γ idx e (Fact.mk a0 x0 b0) := hl.2.2.1 hD
                have hinI : liftFact Γ idx e (Fact.mk a0 x0 b0) ∈ I_edge idx := by
                  refine List.mem_filter.mpr ⟨hlf ▸ hinS, ?_⟩
                  rw [liftFact_head_inr Γ idx e hD]; simp
                exact hno ⟨_, hmem_m, Or.inr (Or.inr ⟨hD, hinI⟩)⟩
          exact IsWalk.cons (List.mem_filter.mpr ⟨hl.2.2.2, decide_eq_true hnotS⟩)
            (ih (fun f hf => hsub0 f (List.mem_cons_of_mem _ hf)))
      exact hS_unsat ⟨_, _, _, _, hLw, hwalk_lift hwk (fun _ h => h)⟩
    -- Lower bound on |I_edge idx| via pigeonhole_disjoint_hit!
    have hedge_lb : ∀ (idx : Nat) (hidx : idx < edges.length),
        m + 2 ≤ (I_edge idx).length ∧
        (vertexFact Γ.a (edges[idx]'hidx).1 ∉ S → vertexFact Γ.a (edges[idx]'hidx).2 ∉ S →
          m + 3 ≤ (I_edge idx).length) := by
      intro idx hidx
      let e := edges[idx]'hidx
      have hI_nd : (I_edge idx).Nodup := nodup_filter _ hS_nd
      have hne_e : e.1 ≠ e.2 := hloopless e (List.getElem_mem hidx)
      have hlift_inj_f : ∀ f1 f2, liftFact Γ idx e f1 = liftFact Γ idx e f2 → f1 = f2 := by
        intro ⟨t1, l1, h1⟩ ⟨t2, l2, h2⟩ heq
        have ht := liftNode_inj Γ idx hne_e (congrArg Fact.tail heq)
        have hl := congrArg Fact.label heq
        have hh := liftNode_inj Γ idx hne_e (congrArg Fact.head heq)
        dsimp only [liftFact] at ht hl hh; subst ht; subst hl; subst hh; rfl
      constructor
      · -- Odd-indexed matches: pe = 2*t + 1 for t = 0 .. m + 1 (m + 2 disjoint sets, none using F_in or F_out!)
        let sets := (List.finRange (m + 2)).map fun t =>
          (intendedMatch C ⟨2 * t.1 + 1, by omega⟩).map (liftFact Γ idx e)
        have hlen : sets.length = m + 2 := by simp [sets]
        rw [← hlen]
        refine pigeonhole_disjoint_hit sets (I_edge idx) hI_nd ?_ ?_
        · intro i j hi hj hij x hxi hxj
          simp only [sets, List.getElem_map, List.getElem_finRange, Fin.val_cast, List.mem_map] at hxi hxj
          rcases hxi with ⟨f1, hf1, rfl⟩
          rcases hxj with ⟨f2, hf2, heq⟩
          have hf_eq := hlift_inj_f f2 f1 heq
          subst hf_eq
          by_cases hlt : i < j
          · exact intendedMatch_disjoint_of_gap hch C (e1 := ⟨2 * i + 1, by omega⟩) (e2 := ⟨2 * j + 1, by omega⟩)
              (by dsimp only; omega) hf1 hf2
          · exact intendedMatch_disjoint_of_gap hch C (e1 := ⟨2 * j + 1, by omega⟩) (e2 := ⟨2 * i + 1, by omega⟩)
              (by dsimp only; omega) hf2 hf1
        · intro s hs
          simp only [sets, List.mem_map] at hs
          rcases hs with ⟨t, _, rfl⟩
          rcases hedge_hit idx hidx ⟨2 * t.1 + 1, by omega⟩ with ⟨f, hfm, ⟨h0, _⟩ | ⟨h4, _⟩ | ⟨_, hI⟩⟩
          · exfalso
            have hp := pair_endpoints_eq_path C ⟨2 * t.1 + 1, by omega⟩
            simp only [intendedMatch, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hfm
            rcases hfm with rfl | hmid | rfl
            · have hval := congrArg Fin.val (mainFact_inj C h0); dsimp only at hval; rcases hp with ⟨a, b⟩ | ⟨a, b⟩ <;> (dsimp only at a b; omega)
            · simp only [pairIntFacts, List.mem_map] at hmid
              rcases hmid with ⟨j, _, heq⟩
              exact mainLabel_ne_mid hch C ⟨0, by omega⟩ _ (List.getElem_mem _) (congrArg Fact.label (h0.symm.trans heq.symm))
            · have hval := congrArg Fin.val (mainFact_inj C h0); dsimp only at hval; rcases hp with ⟨a, b⟩ | ⟨a, b⟩ <;> (dsimp only at a b; omega)
          · exfalso
            have hp := pair_endpoints_eq_path C ⟨2 * t.1 + 1, by omega⟩
            simp only [intendedMatch, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hfm
            rcases hfm with rfl | hmid | rfl
            · have hval := congrArg Fin.val (mainFact_inj C h4); dsimp only at hval; rcases hp with ⟨a, b⟩ | ⟨a, b⟩ <;> (dsimp only at a b; omega)
            · simp only [pairIntFacts, List.mem_map] at hmid
              rcases hmid with ⟨j, _, heq⟩
              exact mainLabel_ne_mid hch C ⟨C.k + 4, by omega⟩ _ (List.getElem_mem _) (congrArg Fact.label (h4.symm.trans heq.symm))
            · have hval := congrArg Fin.val (mainFact_inj C h4); dsimp only at hval; rcases hp with ⟨a, b⟩ | ⟨a, b⟩ <;> (dsimp only at a b; omega)
          · exact ⟨liftFact Γ idx e f, hI, List.mem_map.mpr ⟨f, hfm, rfl⟩⟩
      · -- Even-indexed matches: pe = 2*t for t = 0 .. m + 2 (m + 3 disjoint sets!)
        intro hnot1 hnot2
        let sets := (List.finRange (m + 3)).map fun t =>
          (intendedMatch C ⟨2 * t.1, by omega⟩).map (liftFact Γ idx e)
        have hlen : sets.length = m + 3 := by simp [sets]
        rw [← hlen]
        refine pigeonhole_disjoint_hit sets (I_edge idx) hI_nd ?_ ?_
        · intro i j hi hj hij x hxi hxj
          simp only [sets, List.getElem_map, List.getElem_finRange, Fin.val_cast, List.mem_map] at hxi hxj
          rcases hxi with ⟨f1, hf1, rfl⟩
          rcases hxj with ⟨f2, hf2, heq⟩
          have hf_eq := hlift_inj_f f2 f1 heq
          subst hf_eq
          by_cases hlt : i < j
          · exact intendedMatch_disjoint_of_gap hch C (e1 := ⟨2 * i, by omega⟩) (e2 := ⟨2 * j, by omega⟩)
              (by dsimp only; omega) hf1 hf2
          · exact intendedMatch_disjoint_of_gap hch C (e1 := ⟨2 * j, by omega⟩) (e2 := ⟨2 * i, by omega⟩)
              (by dsimp only; omega) hf2 hf1
        · intro s hs
          simp only [sets, List.mem_map] at hs
          rcases hs with ⟨t, _, rfl⟩
          rcases hedge_hit idx hidx ⟨2 * t.1, by omega⟩ with ⟨f, hfm, ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, hI⟩⟩
          · exact absurd h1 hnot1
          · exact absurd h2 hnot2
          · exact ⟨liftFact Γ idx e f, hI, List.mem_map.mpr ⟨f, hfm, rfl⟩⟩
    -- Sum |V_S| + ∑_{idx < |edges|} |I_edge idx| ≤ |S|!
    have hsum_le : V_S.length + ((List.finRange edges.length).map (fun idx => (I_edge idx.1).length)).sum ≤ S.length := by
      let S_v_filt := S.filter (fun f => match f.head with | Sum.inl _ => true | Sum.inr _ => false)
      have hVS_le : V_S.length ≤ S_v_filt.length := by
        have hmap_sub : ∀ f ∈ V_S.map (vertexFact Γ.a), f ∈ S_v_filt := by
          intro f hf
          rcases List.mem_map.mp hf with ⟨u, hu, rfl⟩
          exact List.mem_filter.mpr ⟨of_decide_eq_true (List.mem_filter.mp hu).2, rfl⟩
        have hmap_nd : (V_S.map (vertexFact Γ.a)).Nodup :=
          nodup_map_of_inj (fun a b h => congrArg Prod.fst (Sum.inl.inj (congrArg Fact.tail h)))
            (nodup_filter _ (List.nodup_finRange n))
        rw [← List.length_map (f := vertexFact Γ.a)]
        have hSvf_nd : S_v_filt.Nodup := nodup_filter _ hS_nd
        exact by
          have aux : ∀ (l1 l2 : List (Fact (EncNode n) α)), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
            intro l1; induction l1 with
            | nil => intro _ _ _; exact Nat.zero_le _
            | cons a as ih =>
              intro l2 hnd hsub
              have ha : a ∈ l2 := hsub a List.mem_cons_self
              let l2' := l2.filter (fun y => decide (y ≠ a))
              have hlt : l2'.length < l2.length := by
                have aux2 : ∀ (l : List (Fact (EncNode n) α)), a ∈ l → (l.filter (fun y => decide (y ≠ a))).length < l.length := by
                  intro l; induction l with
                  | nil => intro h; simp at h
                  | cons x xs ihx =>
                    intro hm
                    by_cases hxa : x = a
                    · subst hxa; simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, List.length_cons]
                      have hle := List.length_filter_le (fun y => decide (y ≠ x)) xs
                      have hlt2 : (List.filter (fun y => decide (y ≠ x)) xs).length < xs.length + 1 := by omega
                      exact hlt2
                    · simp only [List.filter_cons, decide_eq_true hxa, ite_true, List.length_cons]
                      have hm' : a ∈ xs := by rcases List.mem_cons.mp hm with rfl | h; exact absurd rfl hxa; exact h
                      have := ihx hm'; omega
                exact aux2 l2 ha
              have hsub' : ∀ x ∈ as, x ∈ l2' := fun x hx =>
                List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem _ hx),
                  decide_eq_true (fun h => (List.nodup_cons.mp hnd).1 (h ▸ hx))⟩
              have := ih l2' (List.nodup_cons.mp hnd).2 hsub'
              simp only [List.length_cons]; omega
          exact aux _ _ hmap_nd hmap_sub
      -- Partition S by head tag: S_v_filt and I_edge idx are pairwise disjoint subsets of S!
      have hdisj_sum : ∀ (l : List (Fact (EncNode n) α)),
          (l.filter (fun f => match f.head with | Sum.inl _ => true | Sum.inr _ => false)).length +
          ((List.finRange edges.length).map (fun idx =>
            (l.filter (fun f => match f.head with | Sum.inr (j, _) => decide (j = idx.1) | Sum.inl _ => false)).length)).sum ≤ l.length := by
        intro l
        induction l with
        | nil =>
          have hzero : ∀ (xs : List (Fin edges.length)), (xs.map fun _ => 0).sum = 0 := by
            intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [ih]
          simp [hzero]
        | cons hd tl ih =>
          cases hh : hd.head with
          | inl v =>
            have hsame : ((List.finRange edges.length).map (fun idx =>
                ((hd :: tl).filter (fun f => match f.head with | Sum.inr (j, _) => decide (j = idx.1) | Sum.inl _ => false)).length)) =
                ((List.finRange edges.length).map (fun idx =>
                (tl.filter (fun f => match f.head with | Sum.inr (j, _) => decide (j = idx.1) | Sum.inl _ => false)).length)) := by
              congr 1; funext idx; simp [hh]
            rw [hsame]
            have hfilt_hd : ((hd :: tl).filter (fun f => match f.head with | Sum.inl _ => true | Sum.inr _ => false)).length =
                (tl.filter (fun f => match f.head with | Sum.inl _ => true | Sum.inr _ => false)).length + 1 := by
              simp [hh]
            rw [hfilt_hd, List.length_cons]; omega
          | inr p =>
            rcases p with ⟨j, gn⟩
            have hstep : ∀ (xs : List (Fin edges.length)), xs.Nodup →
                (xs.map (fun idx =>
                  ((hd :: tl).filter (fun f => match f.head with | Sum.inr (j0, _) => decide (j0 = idx.1) | Sum.inl _ => false)).length)).sum ≤
                (xs.map (fun idx =>
                  (tl.filter (fun f => match f.head with | Sum.inr (j0, _) => decide (j0 = idx.1) | Sum.inl _ => false)).length)).sum + 1 := by
              intro xs
              induction xs with
              | nil => intro _; simp
              | cons a as iha =>
                intro hnd_xs
                rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
                by_cases hja : j = a.1
                · have hhd_len : ((hd :: tl).filter (fun f => match f.head with | Sum.inr (j0, _) => decide (j0 = a.1) | Sum.inl _ => false)).length =
                      (tl.filter (fun f => match f.head with | Sum.inr (j0, _) => decide (j0 = a.1) | Sum.inl _ => false)).length + 1 := by
                    simp [hh, hja]
                  have htail_eq : (as.map (fun idx =>
                      ((hd :: tl).filter (fun f => match f.head with | Sum.inr (j0, _) => decide (j0 = idx.1) | Sum.inl _ => false)).length)) =
                      (as.map (fun idx =>
                      (tl.filter (fun f => match f.head with | Sum.inr (j0, _) => decide (j0 = idx.1) | Sum.inl _ => false)).length)) := by
                    have aux_map : ∀ (ys : List (Fin edges.length)), (∀ b ∈ ys, j ≠ b.1) →
                        ys.map (fun idx => ((hd :: tl).filter (fun f => match f.head with | Sum.inr (j0, _) => decide (j0 = idx.1) | Sum.inl _ => false)).length) =
                        ys.map (fun idx => (tl.filter (fun f => match f.head with | Sum.inr (j0, _) => decide (j0 = idx.1) | Sum.inl _ => false)).length) := by
                      intro ys; induction ys with
                      | nil => intro _; rfl
                      | cons y ys' ihy =>
                        intro hne_y
                        have h1 : j ≠ y.1 := hne_y y List.mem_cons_self
                        rw [List.map_cons, List.map_cons, ihy (fun b hb => hne_y b (List.mem_cons_of_mem _ hb))]
                        congr 1
                        simp [hh, h1]
                    exact aux_map as (fun b hb hjb => (List.nodup_cons.mp hnd_xs).1 (Fin.ext (hja.symm.trans hjb) ▸ hb))
                  rw [hhd_len, htail_eq]; omega
                · have hhd_len : ((hd :: tl).filter (fun f => match f.head with | Sum.inr (j0, _) => decide (j0 = a.1) | Sum.inl _ => false)).length =
                      (tl.filter (fun f => match f.head with | Sum.inr (j0, _) => decide (j0 = a.1) | Sum.inl _ => false)).length := by
                    simp [hh, hja]
                  rw [hhd_len]
                  have hrec := iha (List.nodup_cons.mp hnd_xs).2
                  omega
            have hfilt_hd : ((hd :: tl).filter (fun f => match f.head with | Sum.inl _ => true | Sum.inr _ => false)).length =
                (tl.filter (fun f => match f.head with | Sum.inl _ => true | Sum.inr _ => false)).length := by
              simp [hh]
            rw [hfilt_hd, List.length_cons]
            have hst := hstep (List.finRange edges.length) (List.nodup_finRange _)
            omega
      have hds := hdisj_sum S
      change V_S.length + ((List.finRange edges.length).map (fun idx =>
        (S.filter (fun f => match f.head with | Sum.inr (j, _) => decide (j = idx.1) | Sum.inl _ => false)).length)).sum ≤ S.length
      change V_S.length ≤ (S.filter (fun f => match f.head with | Sum.inl _ => true | Sum.inr _ => false)).length at hVS_le
      omega
    -- Build VC by starting with V_S and adding e.1 for every uncovered edge e!
    let uncovIdxs := (List.finRange edges.length).filter (fun idx =>
      decide ((edges[idx.1]'idx.2).1 ∉ V_S ∧ (edges[idx.1]'idx.2).2 ∉ V_S))
    let addVerts := dedup (uncovIdxs.map (fun idx => (edges[idx.1]'idx.2).1))
    let VC := dedup (V_S ++ addVerts)
    have hVC_nd : VC.Nodup := nodup_dedup _
    have hVC_cov : ∀ e ∈ edges, e.1 ∈ VC ∨ e.2 ∈ VC := by
      intro e he
      rcases List.getElem_of_mem he with ⟨idx, hidx, rfl⟩
      by_cases h1 : (edges[idx]'hidx).1 ∈ V_S
      · left; exact mem_dedup.mpr (List.mem_append_left _ h1)
      · by_cases h2 : (edges[idx]'hidx).2 ∈ V_S
        · right; exact mem_dedup.mpr (List.mem_append_left _ h2)
        · left
          refine mem_dedup.mpr (List.mem_append_right _ (mem_dedup.mpr ?_))
          refine List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨h1, h2⟩⟩, rfl⟩
    -- Bound |VC| ≤ |V_S| + |uncovIdxs| ≤ r!
    have hsum_lb : (m + 2) * edges.length + uncovIdxs.length ≤
        ((List.finRange edges.length).map (fun idx => (I_edge idx.1).length)).sum := by
      have aux : ∀ (xs : List (Fin edges.length)),
          (m + 2) * xs.length + (xs.filter (fun idx => decide ((edges[idx.1]'idx.2).1 ∉ V_S ∧ (edges[idx.1]'idx.2).2 ∉ V_S))).length ≤
          (xs.map (fun idx => (I_edge idx.1).length)).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons a as ih =>
          have hlb := hedge_lb a.1 a.2
          simp only [List.length_cons, List.filter_cons, List.map_cons, List.sum_cons]
          by_cases hu : (edges[a.1]'a.2).1 ∉ V_S ∧ (edges[a.1]'a.2).2 ∉ V_S
          · simp only [decide_eq_true hu, ite_true, List.length_cons]
            have hnot1 : vertexFact Γ.a (edges[a.1]'a.2).1 ∉ S := fun hin =>
              hu.1 (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hin⟩)
            have hnot2 : vertexFact Γ.a (edges[a.1]'a.2).2 ∉ S := fun hin =>
              hu.2 (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hin⟩)
            have h3 := hlb.2 hnot1 hnot2
            have hmul : (m + 2) * (as.length + 1) = (m + 2) * as.length + (m + 2) := Nat.mul_succ _ _
            omega
          · simp only [decide_eq_false hu, Bool.false_eq_true, ite_false]
            have h2 := hlb.1
            have hmul : (m + 2) * (as.length + 1) = (m + 2) * as.length + (m + 2) := Nat.mul_succ _ _
            omega
      have h0 := aux (List.finRange edges.length)
      rw [List.length_finRange] at h0
      exact h0
    have hVC_len : VC.length ≤ r := by
      have h1 : VC.length ≤ (V_S ++ addVerts).length := length_dedup_le _
      have h2 : addVerts.length ≤ uncovIdxs.length := by
        have ha := length_dedup_le (uncovIdxs.map (fun idx => (edges[idx.1]'idx.2).1))
        rw [List.length_map] at ha; exact ha
      rw [List.length_append] at h1
      omega
    exact ⟨VC, hVC_nd, hVC_len, hVC_cov⟩

end VertexCoverReduction

/-! ## Section 6: Nonvacuity Witness & Executed Exhaustive Walk Enumeration for Finite Gadgets -/

section NonvacuityAndExhaustiveEnumeration

/-- Nonvacuity witness: `L = {ab, bc, ca}` over `[0, 1, 2]` satisfies all hypotheses
    of `exists_hardness_gadget` and `conjecture_7_4`. -/
theorem nonvacuity_witness :
    ∃ (alphabet : List Nat) (L : List Nat → Prop),
      OverAlphabet alphabet L ∧ IsInfixFree L ∧ IsChainLanguage L ∧ ¬ IsBipartite alphabet L := by
  refine ⟨[0, 1, 2], fun w => w = [0, 1] ∨ w = [1, 2] ∨ w = [2, 0], ?_, ?_, ?_, ?_⟩
  · intro w hw a ha
    rcases hw with rfl | rfl | rfl <;> simp at ha <;> rcases ha with rfl | rfl <;> simp
  · intro u w hu hw ⟨p, s, heq⟩
    have hlen : u.length = 2 ∧ w.length = 2 := by
      constructor <;> (rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> rfl)
    have hps : p.length + 2 + s.length = 2 := by
      have := congrArg List.length heq
      simp [hlen.1, hlen.2] at this; omega
    have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp; subst hs; simp at heq; exact heq.symm
  · constructor
    · intro w hw
      rcases hw with rfl | rfl | rfl <;> decide
    · intro w hw a b γ heq c hc _ _ _
      have hlen : w.length = 2 := by rcases hw with rfl | rfl | rfl <;> rfl
      have hlen2 := congrArg List.length heq
      rw [hlen] at hlen2
      simp only [List.length_cons, List.length_append, List.length_nil] at hlen2
      have hnil : γ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp at hc
  · rintro ⟨col, hcol⟩
    have h01 : EndpointAdj (fun w => w = [0, 1] ∨ w = [1, 2] ∨ w = [2, 0]) 0 1 :=
      ⟨by decide, [0, 1], Or.inl rfl, [], Or.inl rfl⟩
    have h12 : EndpointAdj (fun w => w = [0, 1] ∨ w = [1, 2] ∨ w = [2, 0]) 1 2 :=
      ⟨by decide, [1, 2], Or.inr (Or.inl rfl), [], Or.inl rfl⟩
    have h20 : EndpointAdj (fun w => w = [0, 1] ∨ w = [1, 2] ∨ w = [2, 0]) 2 0 :=
      ⟨by decide, [2, 0], Or.inr (Or.inr rfl), [], Or.inl rfl⟩
    have c01 := hcol 0 (by simp) 1 (by simp) h01
    have c12 := hcol 1 (by simp) 2 (by simp) h12
    have c20 := hcol 2 (by simp) 0 (by simp) h20
    cases h0 : col 0 <;> cases h1 : col 1 <;> cases h2 : col 2 <;> simp_all

/-- Executable exhaustive enumerator of all non-empty walks of length `len` in `D`. -/
def enumWalksOfLen (D : List (Fact Nat Nat)) : Nat → List (List (Fact Nat Nat))
  | 0 => []
  | 1 => D.map (fun f => [f])
  | n + 2 =>
    (enumWalksOfLen D (n + 1)).flatMap fun walk =>
      match walk.getLast? with
      | none => []
      | some lastF =>
        (D.filter (fun f => decide (f.tail = lastF.head))).map (fun f => walk ++ [f])

/-- Exhaustively enumerate all walks in `D` whose label lies in `Lwords`. -/
def enumMatches (D : List (Fact Nat Nat)) (Lwords : List (List Nat)) : List (List (Fact Nat Nat)) :=
  let maxLen := Lwords.foldl (fun acc w => Nat.max acc w.length) 0
  ((List.range maxLen).flatMap fun i => enumWalksOfLen D (i + 1)).filter fun walk =>
    Lwords.contains (walk.map Fact.label)

/-- Executable verifier that checks a finite completion database `D_comp` by
    exhaustive walk enumeration:
    1. `D_comp` is duplicate-free (`Nodup`);
    2. `pathFacts` has length `2 * m + 6` and is duplicate-free;
    3. Every enumerated `Lwords`-walk in `D_comp` contains `pathFacts[i]` and `pathFacts[i+1]`
       for a unique `i < 2 * m + 5` and no other `pathFacts[j]`;
    4. Every `i < 2 * m + 5` is realized by exactly one enumerated `Lwords`-walk. -/
def checkFiniteGadget (D_comp : List (Fact Nat Nat)) (Lwords : List (List Nat))
    (pathFacts : List (Fact Nat Nat)) : Bool :=
  let matches_ := enumMatches D_comp Lwords
  let nPairs := pathFacts.length - 1
  decide D_comp.Nodup &&
  decide pathFacts.Nodup &&
  decide (pathFacts.length ≥ 6) &&
  decide (pathFacts.length % 2 = 0) &&
  decide (matches_.length = nPairs) &&
  (List.range nPairs).all (fun i =>
    match pathFacts[i]?, pathFacts[i + 1]? with
    | some fi, some fi1 =>
      let hits := matches_.filter (fun M =>
        M.contains fi && M.contains fi1 &&
        (List.range pathFacts.length).all (fun j =>
          if j == i || j == i + 1 then true
          else match pathFacts[j]? with
            | some fj => !M.contains fj
            | none => true))
      hits.length == 1
    | _, _ => false)

/-- Soundness/completeness of `enumWalksOfLen`: every non-empty `IsWalk` in `D` of length `n`
    is enumerated by `enumWalksOfLen D n`. -/
theorem isWalk_mem_enumWalksOfLen {D : List (Fact Nat Nat)} {u v : Nat} {w : List Nat}
    {fs : List (Fact Nat Nat)} (hwk : IsWalk D u v w fs) (hne : fs ≠ []) :
    fs ∈ enumWalksOfLen D fs.length := by
  have aux : ∀ (k : Nat) (u0 v0 : Nat) (w0 : List Nat) (gs : List (Fact Nat Nat)),
      IsWalk D u0 v0 w0 gs → gs.length = k + 1 → gs ∈ enumWalksOfLen D (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro u0 v0 w0 gs hwk0 hlen0
      cases hwk0 with
      | nil _ => simp at hlen0
      | cons hf0 hrest0 =>
        cases hrest0 with
        | nil _ =>
          simp only [enumWalksOfLen, List.mem_map]
          exact ⟨_, hf0, rfl⟩
        | cons _ _ => simp at hlen0
    | succ k' ihk =>
      intro u0 v0 w0 gs hwk0 hlen0
      have hgs_ne : gs ≠ [] := by intro h; rw [h] at hlen0; simp at hlen0
      rcases list_eq_append_singleton gs hgs_ne with ⟨pref, lastF, hgs_eq⟩
      rw [hgs_eq] at hwk0 hlen0
      have hpref_len : pref.length = k' + 1 := by simp at hlen0; omega
      have hpref_ne : pref ≠ [] := by intro h; rw [h] at hpref_len; simp at hpref_len
      have hsplit : ∀ (p : List (Fact Nat Nat)) (a0 b0 : Nat) (w1 : List Nat),
          IsWalk D a0 b0 w1 (p ++ [lastF]) →
          p ≠ [] →
          ∃ w_p, IsWalk D a0 lastF.tail w_p p ∧ lastF ∈ D ∧
            match p.getLast? with | some pf => pf.head = lastF.tail | none => False := by
        intro p
        induction p with
        | nil => intro _ _ _ _ hne'; exact absurd rfl hne'
        | cons p0 ps ihp =>
          intro a0 b0 w1 hw1 _
          cases hw1 with
          | cons hp0 hrest1 =>
            cases ps with
            | nil =>
              cases hrest1 with
              | cons hlast hnil =>
                cases hnil with
                | nil _ =>
                  exact ⟨[_], IsWalk.cons hp0 (IsWalk.nil _), hlast, rfl⟩
            | cons p1 ps1 =>
              rcases ihp _ _ _ hrest1 (List.cons_ne_nil _ _) with ⟨wp, hwp, hlast, hgl⟩
              refine ⟨_ :: wp, IsWalk.cons hp0 hwp, hlast, ?_⟩
              simpa [List.getLast?_cons_cons] using hgl
      rcases hsplit pref u0 v0 w0 hwk0 hpref_ne with ⟨wp, hwp, hlastD, hgl⟩
      have hpref_mem := ihk u0 lastF.tail wp pref hwp hpref_len
      rw [hgs_eq]
      simp only [enumWalksOfLen, List.mem_flatMap]
      refine ⟨pref, hpref_mem, ?_⟩
      cases hlastp : pref.getLast? with
      | none => rw [hlastp] at hgl; exact False.elim hgl
      | some pf =>
        rw [hlastp] at hgl
        simp only [List.mem_map, List.mem_filter]
        exact ⟨lastF, ⟨hlastD, decide_eq_true hgl.symm⟩, rfl⟩
  cases hlen : fs.length with
  | zero => exact absurd (List.eq_nil_of_length_eq_zero hlen) hne
  | succ k => exact aux k u v w fs hwk hlen

/-- Concrete finite-gadget completions matching `uniformPreGadget` for representative
    non-bipartite infix-free chain languages:
    1. Cyclic triangle `ab|bc|ca` (`k = 3`, 8 main facts, 7 matches)
    2. Transitive triangle `ab|bc|ac` (`k = 3`, 8 main facts, 7 matches — primary blocking risk)
    3. Mixed triangle `ab|bdc|ca|ba|z` (`k = 3`, 8 main + 3 internal facts, parallel reversal + singleton, 7 matches)
    4. Alternating 5-cycle `ab|bc|cd|ed|ea` (`k = 5`, 10 main facts, 9 matches) -/
theorem finite_gadgets_exhaustive_walk_check :
    -- 1. Cyclic triangle L = {01, 12, 20}
    checkFiniteGadget
      [Fact.mk 0 0 1, Fact.mk 1 1 2, Fact.mk 2 2 3, Fact.mk 3 0 4,
       Fact.mk 4 1 5, Fact.mk 5 2 6, Fact.mk 7 1 5, Fact.mk 8 0 7]
      [[0, 1], [1, 2], [2, 0]]
      [Fact.mk 0 0 1, Fact.mk 1 1 2, Fact.mk 2 2 3, Fact.mk 3 0 4,
       Fact.mk 4 1 5, Fact.mk 5 2 6, Fact.mk 7 1 5, Fact.mk 8 0 7] = true ∧
    -- 2. Transitive triangle L = {01, 12, 02} (flagged orientation risk)
    checkFiniteGadget
      [Fact.mk 0 0 1, Fact.mk 1 1 2, Fact.mk 2 2 3, Fact.mk 4 0 2,
       Fact.mk 2 1 5, Fact.mk 5 2 6, Fact.mk 7 1 5, Fact.mk 8 0 7]
      [[0, 1], [1, 2], [0, 2]]
      [Fact.mk 0 0 1, Fact.mk 1 1 2, Fact.mk 2 2 3, Fact.mk 4 0 2,
       Fact.mk 2 1 5, Fact.mk 5 2 6, Fact.mk 7 1 5, Fact.mk 8 0 7] = true ∧
    -- 3. Mixed triangle L = {01, 132, 20, 10, 4} (1-letter internal path + parallel reversal + singleton)
    checkFiniteGadget
      [Fact.mk 0 0 1, Fact.mk 1 1 2, Fact.mk 3 2 4, Fact.mk 4 0 5,
       Fact.mk 5 1 6, Fact.mk 7 2 8, Fact.mk 9 1 10, Fact.mk 11 0 9,
       Fact.mk 2 3 3, Fact.mk 6 3 7, Fact.mk 10 3 7]
      [[0, 1], [1, 3, 2], [2, 0], [1, 0], [4]]
      [Fact.mk 0 0 1, Fact.mk 1 1 2, Fact.mk 3 2 4, Fact.mk 4 0 5,
       Fact.mk 5 1 6, Fact.mk 7 2 8, Fact.mk 9 1 10, Fact.mk 11 0 9] = true ∧
    -- 4. Alternating 5-cycle L = {01, 12, 23, 43, 40}
    checkFiniteGadget
      [Fact.mk 0 0 1, Fact.mk 1 1 2, Fact.mk 2 2 3, Fact.mk 3 3 4,
       Fact.mk 5 4 3, Fact.mk 3 0 6, Fact.mk 6 1 7, Fact.mk 7 2 8,
       Fact.mk 9 1 7, Fact.mk 10 0 9]
      [[0, 1], [1, 2], [2, 3], [4, 3], [4, 0]]
      [Fact.mk 0 0 1, Fact.mk 1 1 2, Fact.mk 2 2 3, Fact.mk 3 3 4,
       Fact.mk 5 4 3, Fact.mk 3 0 6, Fact.mk 6 1 7, Fact.mk 7 2 8,
       Fact.mk 9 1 7, Fact.mk 10 0 9] = true := by
  decide

end NonvacuityAndExhaustiveEnumeration

end ChainResilience
