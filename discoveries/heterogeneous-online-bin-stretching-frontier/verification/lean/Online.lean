import Payment
import Fractional
open Lean.Grind Std
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Window
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]

/- External ledger and prefix interface.
   Book lists witness refinement. They never enter the executable policy. -/
variable {cs js : List K} {x : K} {gs l r : List (Book K)} {i : Nat} {b : Book K}

/-- Independent accounting from the public outputs alone, most recent first. -/
def ledgerRev (cs : List K) (i : Nat) : List K → List K
  | [] => []
  | x::r => if dispatch cs r.reverse x = some i then x::ledgerRev cs i r
            else ledgerRev cs i r

def ledger (cs js : List K) (i : Nat) := ledgerRev cs i js.reverse

theorem ledger_snoc (cs js : List K) (x : K) (i : Nat) :
    ledger cs (js ++ [x]) i =
      if dispatch cs js x = some i then x::ledger cs js i else ledger cs js i := by
  simp [ledger,ledgerRev]

theorem run_snoc (cs js : List K) (x : K) :
    run cs (js ++ [x]) = advance (run cs js) x := by
  simp [run,List.foldl_append]

structure Sound (cs js : List K) (gs : List (Book K)) : Prop where
  ready : Ready gs
  labels : (gs.map Book.name).Perm cs.zipIdx
  jobs : (gs.flatMap Book.jobs).Perm js
  recorded : ∀ b ∈ gs, b.jobs.Perm (ledger cs js b.c.i)
  actual : run cs js = gs.map Book.c

theorem start_sound (hc : ∀ c ∈ cs, 0 < c) : Sound cs [] (start cs) := by
  refine ⟨start_ok hc,?_,?_,?_,?_⟩
  · simpa [start,List.map_map,Function.comp_def,blank,Book.name,base] using
      (ordered_perm id cs.zipIdx)
  · simp [start,List.flatMap_map,blank,Book.jobs]
  · intro b m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    exact List.Perm.nil
  · simp [run,init,start,List.map_map,Function.comp_def,blank]

theorem Sound.next (s : Sound cs js gs) (hx : 0 < x) (ok : Dominates cs (js ++ [x])) :
    ∃ l b r, gs = l ++ b::r ∧ b.c.i < cs.length ∧
    step (run cs js) x = some (b.c.i,(l ++ b.push x :: r).map Book.c) ∧
    Ready (l ++ b.push x :: r) := by
  have spec := step_spec s.ready hx
  rw [s.actual]
  cases e : step (gs.map Book.c) x with
  | none =>
    rw [e] at spec
    apply False.elim
    apply no_failure s.ready hx spec
    have caps : (gs.map (fun b => b.c.s)).Perm cs := by
      have p := s.labels.map Prod.fst
      rw [List.zipIdx_map_fst,List.map_map] at p; exact p
    have perm : (x :: gs.flatMap Book.jobs).Perm (js ++ [x]) :=
      (List.Perm.cons x s.jobs).trans (List.perm_append_comm (l₁:=[x]) (l₂:=js))
    intro u hu test
    have check : Test cs u := by
      rcases test with z|⟨y,m,h⟩
      · exact .inl z
      exact .inr ⟨y,caps.mem_iff.mp m,h⟩
    rw [tot_perm _ perm,tot_perm _ caps]
    exact ok _ hu check
  | some u =>
    obtain ⟨i,t⟩ := u
    rw [e] at spec
    obtain ⟨l,b,r,eq,hi,ht,ready⟩ := spec
    have m : (b.c.s,b.c.i) ∈ cs.zipIdx := s.labels.mem_iff.mp
      (List.mem_map.mpr ⟨b,by simp [eq],rfl⟩)
    exact ⟨l,b,r,eq,by simpa only [Nat.zero_add] using (List.mem_zipIdx m).2.1,
      by rw [hi,ht],ready⟩

/- List permutation helper for flatMap. -/
theorem perm_flat {α β : Type} (f : α → List β) {l r : List α} (h : l.Perm r) :
    (l.flatMap f).Perm (r.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
  | swap a b l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih jh => exact ih.trans jh

theorem Sound.commit (s : Sound cs js (l ++ b::r))
    (act : step (run cs js) x = some (b.c.i,(l ++ b.push x::r).map Book.c))
    (ready : Ready (l ++ b.push x::r)) :
    Sound cs (js ++ [x]) (l ++ b.push x::r) := by
  have old : (b::(l++r)).Perm (l++b::r) := List.perm_middle.symm
  have ids := (old.map Book.name).trans s.labels
  refine ⟨ready,?_,?_,?_,by simp [run_snoc,advance,act]⟩
  · simpa only [List.map_append,List.map_cons,Book.push_name] using s.labels
  · have jobs := (perm_flat Book.jobs old).trans s.jobs
    rw [List.flatMap_cons] at jobs
    apply (perm_flat Book.jobs List.perm_middle).trans
    rw [List.flatMap_cons]
    apply ((b.push_jobs x).append_right _).trans
    exact (List.Perm.cons x jobs).trans (List.perm_append_comm (l₁:=[x]) (l₂:=js))
  · intro a m
    have out : dispatch cs js x = some b.c.i := by simp [dispatch,act]
    rw [ledger_snoc,out]
    rcases List.mem_cons.mp (List.perm_middle.mem_iff.mp m) with eq|rest
    · subst a
      rw [Book.push_c]
      change (b.push x).jobs.Perm (if some b.c.i = some b.c.i then _ else _)
      rw [ite_eq_left rfl]
      exact (b.push_jobs x).trans (List.Perm.cons x (s.recorded b (by simp)))
    · have indices := ids.map Prod.snd
      rw [List.zipIdx_map_snd] at indices
      have nd := indices.symm.nodup (List.nodup_range' 1)
      simp only [List.map_cons,List.nodup_cons] at nd
      have ne : some b.c.i ≠ some a.c.i := by
        intro eq
        apply nd.1
        exact List.mem_map.mpr ⟨a.name,List.mem_map.mpr ⟨a,rest,rfl⟩,(Option.some.inj eq).symm⟩
      rw [ite_eq_right ne]
      exact s.recorded _ (old.mem_iff.mp (List.mem_cons_of_mem _ rest))

theorem sound_run (hc : ∀ c ∈ cs, 0 < c) (hj : ∀ x ∈ js, 0 < x)
    (ok : Dominates cs js) : ∃ gs, Sound cs js gs := by
  suffices all : ∀ r : List K, (∀ x ∈ r.reverse, 0 < x) →
      Dominates cs r.reverse → ∃ gs, Sound cs r.reverse gs by
    simpa only [List.reverse_reverse] using all js.reverse (by simpa using hj) (by simpa using ok)
  intro r
  induction r with
  | nil => exact fun _ _ => ⟨_,start_sound hc⟩
  | cons a r ih =>
    rw [List.reverse_cons]
    intro pos tests
    obtain ⟨gs,s⟩ := ih (fun y m => pos y (List.mem_append_left _ m)) tests.prefix
    have ha : 0 < a := pos _ (by simp)
    obtain ⟨l,b,t,rfl,_,e,st⟩ := s.next ha tests
    exact ⟨_,s.commit e st⟩

theorem Sound.load (s : Sound cs js gs) {c : K} (atIndex : cs[i]? = some c) :
    40*mass (ledger cs js i) ≤ 77*c := by
  have hit : (c,i) ∈ gs.map Book.name :=
    s.labels.mem_iff.mpr (List.mem_zipIdx_iff_getElem?.mpr atIndex)
  obtain ⟨b,m,eq⟩ := List.mem_map.mp hit
  simp only [Book.name,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  rw [mass,← tot_perm id (s.recorded _ m)]
  have good := s.ready.good b m
  rw [← show b.c.load = tot id b.jobs from good.tally]
  exact good.safe

/-- Every arrival returns a valid fixed label. Every prefix respects
    every labeled capacity, using only the jobs actually sent to it. -/
def Guarantee (cs js : List K) : Prop :=
  (∀ past x future, js = past ++ x::future →
    ∃ i, dispatch cs past x = some i ∧ i < cs.length) ∧
  (∀ past future, js = past ++ future → ∀ i c, cs[i]? = some c →
    40*mass (ledger cs past i) ≤ 77*c)

theorem finite_tests (hc : ∀ c ∈ cs, 0 < c) (hj : ∀ x ∈ js, 0 < x)
    (ok : Dominates cs js) : Guarantee cs js := by
  constructor
  · intro past x future eq
    subst js
    obtain ⟨_,s⟩ := sound_run hc (fun y m => hj y (List.mem_append_left _ m)) ok.prefix
    have next : Dominates cs ((past ++ [x]) ++ future) := by
      simpa only [List.append_assoc,List.singleton_append] using ok
    obtain ⟨_,b,_,_,lt,e,_⟩ := s.next (hj x (by simp)) next.prefix
    exact ⟨b.c.i,by simp [dispatch,e],lt⟩
  · intro past future eq i c hit
    subst js
    obtain ⟨_,s⟩ := sound_run hc (fun y m => hj y (List.mem_append_left _ m)) ok.prefix
    exact s.load hit

theorem fractional (hc : ∀ c ∈ cs, 0 < c) (hj : ∀ x ∈ js, 0 < x)
    (ok : Fractional cs js) : Guarantee cs js := finite_tests hc hj ok.prices

theorem explicit_stretch (hc : ∀ c ∈ cs, 0 < c) (hj : ∀ x ∈ js, 0 < x)
    (ok : Feasible cs js) : Guarantee cs js := finite_tests hc hj ok.prices

#print Guarantee
#check explicit_stretch
#check explicit_stretch (K:=Rat)
#print axioms init
#print axioms step
#print axioms run
#print axioms dispatch
#print axioms ledger
#print axioms sound_run
#print axioms finite_tests
#print axioms fractional
#print axioms explicit_stretch

end Window
