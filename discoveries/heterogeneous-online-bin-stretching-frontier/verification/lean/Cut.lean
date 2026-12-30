import Scan
open Lean.Grind Std
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Window
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]

variable {gs : List (Book K)} {a b : Book K} {p t : K}

theorem Ready.cross (h : Ready gs) (ma : a ∈ gs) (mb : b ∈ gs) : b.Skipped a := by
  suffices cmp : a = b ∨ a.Before b ∨ b.Before a by
    rcases cmp with rfl|ab|ba
    · constructor
      · intro x m; have := (h.good _ ma).pos
        simp only [Cell.key,Cell.first]; grind
      · intro x m
        by_cases g : a.c.normal = true
        · simp only [Cell.key,ite_eq_left g]; grind
        · simp [((h.good _ ma).fresh (by grind)).1] at m
    · exact ab.right
    · exact ba.left
  have ord := h.ordered
  clear h
  induction gs with
  | nil => contradiction
  | cons c l ih =>
    simp only [List.pairwise_cons] at ord
    simp only [List.mem_cons] at ma mb
    rcases ma with rfl|ma
    · rcases mb with rfl|mb
      · exact .inl rfl
      · exact .inr (.inl (ord.1 _ mb))
    · rcases mb with rfl|mb
      · exact .inr (.inr (ord.1 _ ma))
      · exact ih ma mb ord.2

/-- A surviving barrier protects all jobs up to its level. -/
def Barrier (gs : List (Book K)) (t : K) : Prop :=
  t = 0 ∨ ∃ a ∈ gs, t ≤ a.c.room ∧
    (t = a.c.s ∨ (5*t = 4*a.c.s ∧ a.c.normal = false))

structure Cut (gs : List (Book K)) (t : K) : Prop where
  fromBarrier : Barrier gs t
  loose : ∀ a ∈ gs, a.c.s ≤ a.c.room → a.c.s ≤ t
  early : ∀ a ∈ gs, a.c.normal = false → 4*a.c.s ≤ 5*a.c.room → 4*a.c.s ≤ 5*t

theorem choose (gs : List (Book K)) : ∃ t, Cut gs t ∧ 0 ≤ t := by
  induction gs with
  | nil => exact ⟨0,⟨.inl rfl,by simp,by simp⟩,by grind⟩
  | cons b l ih =>
    obtain ⟨t,h,ht⟩ := ih
    have extend : Barrier (b::l) t := by
      rcases h.fromBarrier with z|⟨a,m,rest⟩
      · exact .inl z
      · exact .inr ⟨a,by simp [m],rest⟩
    have mk : ∀ u, Barrier (b::l) u → t ≤ u →
        (b.c.s ≤ b.c.room → b.c.s ≤ u) →
        (b.c.normal = false → 4*b.c.s ≤ 5*b.c.room → 4*b.c.s ≤ 5*u) →
        ∃ v, Cut (b::l) v ∧ 0 ≤ v := by
      intro u hu le f g
      refine ⟨u,⟨hu,?_,?_⟩,by grind⟩
      · simp only [List.forall_mem_cons]; refine ⟨f,?_⟩
        intro a m r; have := h.loose _ m r; grind
      · simp only [List.forall_mem_cons]; refine ⟨g,?_⟩
        intro a m r e; have := h.early _ m r e; grind
    by_cases big : b.c.s ≤ b.c.room ∧ t < b.c.s
    · exact mk b.c.s (.inr ⟨b,by simp,big.1,.inl rfl⟩) (by grind) (by grind) (by grind)
    by_cases small : b.c.normal = false ∧ 4*b.c.s ≤ 5*b.c.room ∧ 5*t < 4*b.c.s
    · exact mk (4*b.c.s/5) (.inr ⟨b,by simp,by grind,.inr ⟨by grind,small.1⟩⟩)
        (by grind) (by grind) (by grind)
    exact mk t extend (by grind) (by grind) (by grind)

theorem Cut.nn (cut : Cut gs t) (h : Ready gs) : 0 ≤ t := by
  rcases cut.fromBarrier with z|⟨a,m,r,e⟩
  · grind
  have := (h.good _ m).pos
  grind

theorem Cut.test (cut : Cut gs t) : Test (gs.map (fun b => b.c.s)) t := by
  rcases cut.fromBarrier with z|⟨a,m,r,e⟩
  · exact .inl z
  exact .inr ⟨a.c.s,List.mem_map.mpr ⟨a,m,rfl⟩,by grind⟩

theorem Cut.failed (cut : Cut gs t) (rej : Rejected gs p) (hp : 0 < p) : t < p := by
  rcases cut.fromBarrier with z|⟨a,m,r,e⟩
  · grind
  have := rej _ m
  grind

theorem Cut.protect (cut : Cut gs t) (h : Ready gs)
    (pos : 0 < p) {k : K} (high : 5*t < k)
    (skip : ∀ a ∈ gs, a.c.key p < k → a.c.room < p) : t < p := by
  rcases cut.fromBarrier with z|⟨a,m,r,e⟩
  · grind
  have := a.c.bounds (h.good _ m).pos p
  have := skip a m
  rcases e with e|⟨e,n⟩
  · grind
  · simp only [Cell.key,n,Bool.false_eq_true,ite_false,Cell.first] at *
    grind

theorem Cut.live (cut : Cut gs t) (h : Ready gs) (mb : b ∈ gs) (hi : 5*t < 4*b.c.s) :
    ∀ x ∈ b.jobs, t < x := by
  intro x mx
  have pos := (h.good _ mb).positive _ mx
  rcases List.mem_append.mp mx with mx|mx
  · apply cut.protect h pos (k:=Cell.first b.c.s x) (by
      have := (h.good _ mb).pos; unfold Cell.first; grind)
    exact fun a ma => (h.cross ma mb).pre _ mx
  · apply cut.protect h pos (k:=5*b.c.s) (by have := (h.good _ mb).pos; grind)
    exact fun a ma => (h.cross ma mb).reg _ mx

/-- A bin above the cut must have crossed 37s/40, either by a job that used
    its ordinary key after graduation, or by one larger than 4s/5. -/
theorem crossed (ok : b.OK) (high : b.c.room < b.c.s) :
    (b.c.normal = true ∧ ∃ z r, b.reg = z::r) ∨
    (b.c.normal = false ∧ ∃ x ∈ b.pre, 4*b.c.s < 5*x) := by
  have p := ok.pos
  unfold Cell.room at high
  by_cases n : b.c.normal = true
  · left; refine ⟨n,?_⟩
    cases e : b.reg with
    | nil =>
      have := ok.grad n; have eq := ok.tally
      simp only [Book.jobs,e,List.append_nil] at eq; grind
    | cons z r => exact ⟨z,r,rfl⟩
  · have f := ok.fresh (by grind)
    exact .inr ⟨by grind,by grind⟩

theorem Cut.token (cut : Cut gs t) (h : Ready gs) (mb : b ∈ gs) (hi : t < b.c.s) :
    ∃ x ∈ b.jobs, t < x := by
  have ok := h.good _ mb
  have above : b.c.room < b.c.s := by have := cut.loose _ mb; grind
  rcases crossed ok above with ⟨_,x,r,e⟩|⟨_,x,mx,big⟩
  · have m : x ∈ b.jobs := by simp [Book.jobs,e]
    exact ⟨x,m,cut.protect h (ok.positive _ m) (k:=5*b.c.s) (by grind)
      (fun a ma => (h.cross ma mb).reg _ (by simp [e]))⟩
  · have m : x ∈ b.jobs := List.mem_append_left _ mx
    exact ⟨x,m,cut.protect h (ok.positive _ m) (k:=Cell.first b.c.s x)
      (by unfold Cell.first; grind) (fun a ma => (h.cross ma mb).pre _ mx)⟩

end Window
