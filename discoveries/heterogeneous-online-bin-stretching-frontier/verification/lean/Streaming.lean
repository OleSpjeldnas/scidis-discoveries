/- Streaming prefix and irrevocability interface. -/
import Online
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Window
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]

/-- The stream used by the batch driver. Call step once per job, carrying
    the returned state. Each output pairs this job with its destination. -/
def emit (gs : List (Cell K)) : List K → List (K × Option Nat)
  | [] => []
  | x::rest =>
    match step gs x with
    | none => (x,none)::emit gs rest
    | some (i,t) => (x,some i)::emit t rest

def batch (cs js : List K) := emit (init cs) js

def assigned (i : Nat) (out : List (K × Option Nat)) :=
  (out.filterMap (fun w => if w.2 = some i then some w.1 else none)).reverse

theorem emit_append (gs : List (Cell K)) (l r : List K) :
    emit gs (l ++ r) = emit gs l ++ emit (l.foldl advance gs) r := by
  induction l generalizing gs with
  | nil => simp [emit]
  | cons x l ih =>
    cases h : step gs x with
    | none => simp [emit,h,advance,ih]
    | some pair => obtain ⟨i,t⟩ := pair; simp [emit,h,advance,ih]

theorem batch_prefix (cs l r : List K) :
    batch cs (l ++ r) = batch cs l ++ emit (run cs l) r :=
  emit_append (init cs) l r

theorem batch_snoc (cs l : List K) (x : K) :
    batch cs (l ++ [x]) = batch cs l ++ [(x,dispatch cs l x)] := by
  rw [batch_prefix,dispatch]
  cases h : step (run cs l) x with
  | none => simp [emit,h]
  | some pair => obtain ⟨i,t⟩ := pair; simp [emit,h]

theorem batch_exact (cs js : List K) :
    (batch cs js).map Prod.fst = js ∧
    ∀ i, assigned i (batch cs js) = ledger cs js i := by
  suffices all : ∀ r : List K, (batch cs r.reverse).map Prod.fst = r.reverse ∧
      ∀ i, assigned i (batch cs r.reverse) = ledger cs r.reverse i by
    simpa only [List.reverse_reverse] using all js.reverse
  intro r
  induction r with
  | nil => simp [batch,emit,assigned,ledger,ledgerRev]
  | cons x r ih =>
    rw [List.reverse_cons,batch_snoc]
    constructor
    · simp [ih.1]
    · intro i
      rw [ledger_snoc,← ih.2 i]
      by_cases test : dispatch cs r.reverse x = some i <;> simp [assigned,test]

theorem streaming {cs js : List K} (hc : ∀ c ∈ cs, 0 < c) (hj : ∀ x ∈ js, 0 < x)
    (ok : Feasible cs js) :
    ∀ past future, js = past ++ future →
      (batch cs past).map Prod.fst = past ∧
      (∀ w ∈ batch cs past, ∃ i, w.2 = some i ∧ i < cs.length) ∧
      (∀ i c, cs[i]? = some c → 40*mass (assigned i (batch cs past)) ≤ 77*c) := by
  have g := explicit_stretch hc hj ok
  intro past future eq
  refine ⟨(batch_exact cs past).1,?_,?_⟩
  · suffices all : ∀ r tail : List K, js = r.reverse ++ tail →
        ∀ w ∈ batch cs r.reverse, ∃ i, w.2 = some i ∧ i < cs.length by
      simpa only [List.reverse_reverse] using all past.reverse future (by simp [eq])
    intro r
    induction r with
    | nil => simp [batch,emit]
    | cons x r ih =>
      intro tail h w mw
      rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
      rw [List.reverse_cons,batch_snoc] at mw
      rcases List.mem_append.mp mw with ml|mr
      · exact ih _ h w ml
      · rw [List.mem_singleton] at mr
        subst w
        exact g.1 _ _ _ h
  · intro i c m
    rw [(batch_exact cs past).2 i]
    exact g.2 past future eq i c m

#print axioms emit
#print axioms batch
#print axioms assigned
#print axioms batch_prefix
#print axioms batch_exact
#print axioms streaming

end Window
