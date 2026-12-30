import Policy
open Lean.Grind Std
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Window
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]

variable {gs l r : List (Book K)} {b : Book K} {x k : K} {i : Nat} {t : List (Cell K)}

structure Ready (gs : List (Book K)) : Prop where
  good : ∀ b ∈ gs, b.OK
  ordered : gs.Pairwise Book.Before

def Rejected (gs : List (Book K)) (x : K) := ∀ a ∈ gs, a.c.room < x

structure Chosen (gs : List (Book K)) (x k : K) (i : Nat) (t : List (Cell K)) : Prop where
  least : ∀ a ∈ gs, a.c.key x < k → a.c.room < x
  move : ∃ l b r, gs = l ++ b :: r ∧ k = b.c.key x ∧ i = b.c.i ∧
    t = (l ++ b.push x :: r).map Book.c ∧ x ≤ b.c.room ∧
    ∀ a ∈ l, a.c.key x ≤ b.c.key x → a.c.room < x

theorem front (fit : x ≤ b.c.room) (later : ∀ a ∈ gs, a.c.key x < b.c.key x → a.c.room < x) :
    Chosen (b::gs) x (b.c.key x) b.c.i (b.c.add x :: gs.map Book.c) := by
  refine ⟨?_,[],b,gs,rfl,rfl,rfl,by simp,fit,by simp⟩
  simp only [List.forall_mem_cons]; exact ⟨by grind,later⟩

theorem scan (gs : List (Book K)) (x : K) :
    match select x (gs.map Book.c) with
    | none => Rejected gs x
    | some (k,i,t) => Chosen gs x k i t := by
  induction gs with
  | nil => simp [select,Rejected]
  | cons a gs ih =>
    simp only [List.map_cons,select]
    cases e : select x (gs.map Book.c) with
    | none =>
      rw [e] at ih
      change Rejected gs x at ih
      by_cases ok : x ≤ a.c.room
      · simpa only [ite_eq_left ok] using
          (front (b:=a) (gs:=gs) ok (fun b m _ => ih b m))
      · simp only [ite_eq_right ok]
        exact fun b m => by rcases List.mem_cons.mp m with rfl|m; grind; exact ih _ m
    | some u =>
      obtain ⟨k,i,t⟩ := u
      rw [e] at ih
      change Chosen gs x k i t at ih
      by_cases ok : x ≤ a.c.room ∧ a.c.key x ≤ k
      · simp only [ite_eq_left ok]
        exact front ok.1 (fun b m h => ih.least _ m (by grind))
      · simp only [ite_eq_right ok]
        refine ⟨?_,?_⟩
        · simp only [List.forall_mem_cons]; exact ⟨by grind,ih.least⟩
        · obtain ⟨l,b,r,eq,hk,hi,ht,fit,earlier⟩ := ih.move
          refine ⟨a::l,b,r,by simp [eq],hk,hi,by simp [ht],fit,?_⟩
          simp only [List.forall_mem_cons]
          exact ⟨by grind,earlier⟩

theorem moving (ready : Ready (l ++ b::r)) (pos : 0 < x) (fit : x ≤ b.c.room)
    (left : ∀ a ∈ l, a.c.key x ≤ b.c.key x → a.c.room < x)
    (right : ∀ a ∈ r, a.c.key x < b.c.key x → a.c.room < x) :
    Ready (l ++ b.push x :: r) := by
  have g := ready.good
  have h := ready.ordered
  simp only [List.forall_mem_append,List.forall_mem_cons,List.pairwise_append,List.pairwise_cons] at g h
  constructor
  · simp only [List.forall_mem_append,List.forall_mem_cons]
    exact ⟨g.1,Book.update g.2.1 pos fit,g.2.2⟩
  · simp only [List.pairwise_append,List.pairwise_cons,List.forall_mem_cons]
    refine ⟨h.1,⟨?_,h.2.1.2⟩,?_⟩
    · exact fun a m => Book.left_update (h.2.1.1 a m) g.2.1 pos (right a m)
    · exact fun a m => ⟨Book.right_update (h.2.2 a m).1 (g.1 a m) g.2.1 pos (left a m),
        (h.2.2 a m).2⟩

theorem step_spec (ready : Ready gs) (pos : 0 < x) :
    match step (gs.map Book.c) x with
    | none => Rejected gs x
    | some (i,t) => ∃ l b r, gs = l ++ b::r ∧ i = b.c.i ∧
        t = (l ++ b.push x :: r).map Book.c ∧ Ready (l ++ b.push x :: r) := by
  have spec := scan gs x
  unfold step
  cases e : select x (gs.map Book.c) with
  | none => rw [e] at spec; exact spec
  | some u =>
    obtain ⟨k,i,t⟩ := u
    rw [e] at spec
    change Chosen gs x k i t at spec
    obtain ⟨l,b,r,rfl,rfl,hi,ht,fit,left⟩ := spec.move
    exact ⟨l,b,r,rfl,hi,ht,moving ready pos fit left
      (fun a m => spec.least a (by simp [m]))⟩

def blank (z : K × Nat) : Book K := ⟨base z,[],[]⟩
def start (cs : List K) := (ordered id cs.zipIdx).map blank

theorem start_ok {cs : List K} (hc : ∀ c ∈ cs, 0 < c) : Ready (start cs) := by
  constructor
  · intro b mb
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp mb
    have ma := (ordered_perm id _).mem_iff.mp m
    have ha : 0 < a.1 := hc _ (by
      rw [← List.zipIdx_map_fst (i:=0) (l:=cs)]
      exact List.mem_map.mpr ⟨a,ma,rfl⟩)
    constructor <;> simp [blank,base,Book.jobs,mass,tot] <;> grind
  · apply List.pairwise_map.mpr
    refine (ordered_le id cs.zipIdx).imp ?_
    intro a b h
    exact ⟨h,by simp [blank],⟨by simp [blank],by simp [blank]⟩,⟨by simp [blank],by simp [blank]⟩⟩

end Window
