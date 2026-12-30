import Std
open Lean.Grind Std
set_option maxHeartbeats 900000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Stretch
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]

/- Finite sums, deliberately using just the Lean standard library. -/
def tot {α : Type} (f : α → K) : List α → K
  | [] => 0
  | a :: l => f a + tot f l

variable {α β : Type}
theorem tot_app (f : α → K) (l r : List α) : tot f (l ++ r) = tot f l + tot f r := by
  induction l with
  | nil => simp only [List.nil_append, tot]; grind
  | cons a l ih => simp only [List.cons_append,tot, ih]; grind

theorem tot_map (f : β → K) (g : α → β) (l : List α) :
    tot f (l.map g) = tot (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,tot,ih]

theorem tot_flat (f : β → K) (g : α → List β) (l : List α) :
    tot f (l.flatMap g) = tot (fun x => tot f (g x)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, tot, tot_app, ih]

theorem tot_perm (f : α → K) {l r : List α} (h : l.Perm r) : tot f l = tot f r := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [tot,ih]
  | swap => simp only [tot]; grind
  | trans _ _ ih jh => exact ih.trans jh

theorem tot_nonneg {f : α → K} {l : List α} (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ tot f l := by
  induction l with
  | nil => simp only [tot]; grind
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    have := ih h.2
    simp only [tot]; grind

theorem tot_nonpos {f : α → K} {l : List α} (h : ∀ x ∈ l, f x ≤ 0) : tot f l ≤ 0 := by
  induction l with
  | nil => simp only [tot]; grind
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    have := ih h.2
    simp only [tot]; grind

theorem tot_le {f g : α → K} {l : List α} (h : ∀ x ∈ l, f x ≤ g x) :
    tot f l ≤ tot g l := by
  induction l with
  | nil => simp only [tot]; grind
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    have := ih h.2
    simp only [tot]; grind

theorem tot_ge_one {f : α → K} {l : List α} {x : α}
    (h : ∀ y ∈ l, 0 ≤ f y) (hx : x ∈ l) : f x ≤ tot f l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    simp only [List.mem_cons] at hx
    simp only [tot]
    rcases hx with hax|hx
    · have := tot_nonneg h.2; grind
    · have := ih h.2 hx; grind

abbrev mass (l : List K) := tot id l

structure Bin (K : Type) where
  s : K
  jobs : List K

structure Packed (caps items : List K) (off : List (Bin K)) : Prop where
  caps_eq : (off.map Bin.s).Perm caps
  jobs_eq : (off.flatMap Bin.jobs).Perm items
  fit : ∀ b ∈ off, mass b.jobs ≤ b.s
  nonneg : ∀ b ∈ off, ∀ x ∈ b.jobs, 0 ≤ x

/- Finite sum and Packed definitions for three-bin feasibility.
   Replacement interface for the missing Lower/Three imports follows. -/
namespace Lower

def Feasible (caps jobs : List K) := ∃ bs, Packed caps jobs bs

variable {cs js ks : List K} {x y a b c z p : K}
theorem Feasible.perm (f : Feasible cs js) (e : js.Perm ks) : Feasible cs ks := by
  obtain ⟨bs,h⟩ := f
  exact ⟨bs,{h with jobs_eq := h.jobs_eq.trans e}⟩

theorem Feasible.tail (f : Feasible cs (p::js)) : Feasible cs js := by
  obtain ⟨bs,h⟩ := f
  obtain ⟨v,mv,mp⟩ := List.mem_flatMap.mp (h.jobs_eq.mem_iff.mpr List.mem_cons_self)
  obtain ⟨l,r,ev⟩ := List.append_of_mem mv
  let t := l ++ r
  have e : bs.Perm (v::t) := by rw [ev]; exact List.perm_middle
  obtain ⟨i,j,ej⟩ := List.append_of_mem mp
  have ep : v.jobs.Perm (p::(i++j)) := by rw [ej]; exact List.perm_middle
  have nn := h.nonneg v mv
  have pos := nn p mp
  have ok := h.fit v mv
  have eq := tot_perm id ep
  have jobs := (e.flatMap_right Bin.jobs).symm.trans h.jobs_eq
  simp only [List.flatMap_cons] at jobs
  refine ⟨⟨v.s,i++j⟩::t, (e.map Bin.s).symm.trans h.caps_eq, ?_,?_,?_⟩
  · exact ((ep.append_right _).symm.trans jobs).cons_inv
  · intro d md
    rcases List.mem_cons.mp md with rfl|m
    · change mass (i++j) ≤ v.s
      change mass v.jobs = p + mass (i++j) at eq
      grind
    exact h.fit d (e.mem_iff.mpr (List.mem_cons_of_mem _ m))
  · intro d md
    rcases List.mem_cons.mp md with rfl|m
    · exact fun w mw => nn w (ep.mem_iff.mpr (List.mem_cons_of_mem _ mw))
    exact h.nonneg d (e.mem_iff.mpr (List.mem_cons_of_mem _ m))

theorem volume (f : Feasible cs js) : mass js ≤ mass cs := by
  obtain ⟨bs,h⟩ := f
  unfold mass
  rw [←tot_perm _ h.jobs_eq,←tot_perm _ h.caps_eq,tot_flat,tot_map]
  exact tot_le h.fit

def large (x p : K) := if x < p then p else 0

theorem forced_volume (f : Feasible cs js) (x : K) : tot (large x) js ≤ tot (large x) cs := by
  obtain ⟨bs,h⟩ := f
  rw [←tot_perm _ h.jobs_eq,←tot_perm _ h.caps_eq,tot_flat,tot_map]
  apply tot_le
  intro d m
  by_cases big : x < d.s
  · simp only [large,big,ite_true]
    refine Std.le_trans ?_ (h.fit d m)
    apply tot_le
    intro w mw
    have := h.nonneg d m w mw
    simp only [id,large]; grind
  · simp only [large,big,ite_false]
    apply tot_nonpos
    intro w mw
    have : w ≤ mass d.jobs := tot_ge_one (f:=id) (h.nonneg d m) mw
    have := h.fit d m
    unfold large; grind

theorem bounds (pb : 0 < b) (sq : b*b=2) : 14142/10000 ≤ b ∧ b ≤ 14143/10000 := by
  constructor
  · apply Classical.byContradiction; intro h
    have := OrderedRing.mul_le_mul_of_nonneg_left (show b ≤ 14142/10000 by grind) (show 0 ≤ b by grind)
    grind
  · apply Classical.byContradiction; intro h
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 14143/10000 ≤ b by grind) (show 0 ≤ b by grind)
    grind

inductive Lane where | right | left | fast deriving DecidableEq
open Lane
def speeds (a c : K) : Lane → K
  | right => a
  | left => 1
  | fast => c
def sent (d : Lane) (p : K) (i : Lane) := if d = i then p else 0

def load (A : List K → Lane) (past : List K) : List K → Lane → K
  | [], _ => 0
  | p::l, i => sent (A (past++[p])) p i + load A (past++[p]) l i

def cross (y x : K) : List K → Lane
  | [] => fast
  | p::l =>
    if x < p then if l.isEmpty then fast else cross y x l
    else if p ≤ y then if l.isEmpty then left else cross (y-p) x l
    else if l.isEmpty then right else fast

theorem finished {A : List K → Lane} {past : List K}
    (pos : ∀ w ∈ js, 0 < w) (e : ∀ w l, A (past++w::l)=fast) (i : Lane) :
    load A past js i = sent fast (mass js) i := by
  induction js generalizing past with
  | nil => simp [load,sent,mass,tot]
  | cons q l ih =>
    have h := ih (past:=past++[q]) (List.forall_mem_cons.mp pos).2
      (by intro w r; rw [List.append_assoc,List.singleton_append,e])
    rw [load,h,e]
    simp only [sent,mass,tot,id]; grind

theorem cross_ok {A : List K → Lane} {past : List K}
    (pos : ∀ w ∈ js, 0 < w) (e : ∀ w l, A (past++w::l)=cross y x (w::l))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (vol : mass js ≤ y+z) (big : tot (large x) js ≤ z)
    (i : Lane) : load A past js i ≤ (match i with | right => x | left => y | fast => z) := by
  induction js generalizing past y z with
  | nil =>
    simp only [tot] at big
    cases i <;> simp only [load] <;> grind
  | cons q l ih =>
    obtain ⟨pq,pl⟩ := List.forall_mem_cons.mp pos
    change q + mass l ≤ y+z at vol
    rw [tot,large] at big
    rw [load,e]
    by_cases gt : x < q
    · have h := ih (past:=past++[q]) (y:=y) (z:=z-q) pl
        (by intro w r; simp only [List.append_assoc,List.singleton_append,e,cross,gt,ite_true,
          List.isEmpty_cons,Bool.false_eq_true,ite_false]) hy (by grind) (by grind)
      cases i <;> simp [cross,gt,sent] at * <;> grind
    by_cases le : q ≤ y
    · have h := ih (past:=past++[q]) (y:=y-q) (z:=z) pl
        (by intro w r; simp only [List.append_assoc,List.singleton_append,e,cross,gt,le,ite_true,
          List.isEmpty_cons,Bool.false_eq_true,ite_false]) (by grind) (by grind) (by grind)
      cases i <;> simp [cross,gt,le,sent] at * <;> grind
    · have h := finished (past:=past++[q]) (A:=A) pl (by
        intro w r; simp [List.append_assoc,e,cross,gt,le]) i
      rw [h]
      cases i <;> simp [cross,gt,le,sent] <;> grind

theorem crossing_bound (pb : 0 < b) (ba : 1 ≤ b*a)
    (easy : a+1+c ≤ b+b*c) (big : tot (large (b*a)) [a,1,c] ≤ b*c)
    (l : List K) (pos : ∀ w ∈ l, 0 < w) (f : Feasible [a,1,c] l) (i : Lane) :
    load (cross b (b*a)) [] l i ≤ b*speeds a c i := by
  have h := volume f
  have v : mass l ≤ b+b*c := by simp only [mass,tot,id] at *; grind
  have lim := cross_ok (A:=cross b (b*a)) (past:=[]) pos (fun _ _ => rfl) (by grind)
    (by grind) v (Std.le_trans (forced_volume f _) big) i
  cases i <;> simp only [speeds] at * <;> grind

end Lower
end Stretch
