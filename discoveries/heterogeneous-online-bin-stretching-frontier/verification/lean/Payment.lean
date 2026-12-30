import Cut
open Lean.Grind Std
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Window
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]

variable {gs : List (Book K)} {b : Book K} {z x s t p : K}

def debt (t : K) (b : Book K) := w t b.c.s - tot (w t) b.jobs

/-- Single-job upgrade to the 4/5 volume estimate. -/
theorem extra {js : List K} (ht : 0 ≤ t) (live : ∀ x ∈ js, t < x) (m : x ∈ js)
    (hg : 5*t < 4*x) : 4*mass js + x ≤ 5*tot (w t) js := by
  induction js with
  | nil => contradiction
  | cons y l ih =>
    simp only [List.forall_mem_cons] at live
    rcases List.mem_cons.mp m with eq|m
    · have := full ht hg
      have := volume ht live.2
      simp only [mass,tot,id] at *; grind
    · have := charged ht live.1; have := ih live.2 m
      simp only [mass,tot,id] at *; grind

/-- Bins which jumped over the entire graduation interval pay in full. -/
theorem jump (ht : 0 ≤ t) (ok : b.OK) (live : ∀ x ∈ b.jobs, t < x)
    (closed : 5*b.c.room < 4*b.c.s) (m : x ∈ b.jobs) (big : 4*b.c.s < 5*x) :
    debt t b ≤ 0 := by
  have pos := ok.pos
  have cost := ceiling (x:=b.c.s) (by grind) t
  have eq := ok.tally
  unfold debt
  unfold Cell.room at closed
  by_cases fullPrice : 5*t < 4*x
  · have := extra ht live m fullPrice; grind
  cases h : b.jobs with
  | nil => simp [h] at m
  | cons y l =>
    cases l with
    | nil =>
      simp only [h,mass,tot,id] at eq
      have := mono ht (show b.c.s ≤ y by grind); simp only [tot]; grind
    | cons a l =>
      simp only [h,List.forall_mem_cons] at live
      have := charged ht live.1; have := charged ht live.2.1
      have := price_nn ht l
      simp only [tot]; grind

/-- The two cases for the last ordinary job. In the expensive case every
    unit of previous work contributes at least 2(4/5)-1 toward the gap.
    In the cheap case we use that *another* charged job exists. -/
theorem gap {v q : K} (ht : 0 ≤ t) (hz : t < z)
    (size : s ≤ 8*v) (rest : 4*v ≤ 5*q) (other : t ≤ q) (under : w t z+q < s) :
    40*z + 77*(s - (w t z + q)) ≤ 77*s - 40*(z+v) := by
  by_cases high : 5*t < 4*z
  · rw [full ht high] at *
    grind
  · have := charged ht hz; grind

theorem graduated (ht : 0 ≤ t) (ok : b.OK) (live : ∀ x ∈ b.jobs, t < x)
    (norm : b.c.normal = true) {r : List K} (reg : b.reg = z::r)
    (bad : 0 < debt t b) : 40*z + 77*debt t b ≤ 40*b.c.room := by
  have all : ∀ x ∈ z::(b.pre ++ r), t < x := by
    intro y my; apply live
    rw [Book.jobs,reg]; exact List.perm_middle.mem_iff.mpr my
  simp only [List.forall_mem_cons] at all
  have h := ok.grad norm
  have p := ok.pos
  have size : b.c.s ≤ 8*mass (b.pre ++ r) := by
    have hn : 0 ≤ mass r := by
      apply tot_nonneg (f:=id)
      intro y my
      have := all.2 y (List.mem_append_right _ my)
      simp only [id]; grind
    simp only [mass,tot_app] at *; grind
  have other : t ≤ tot (w t) (b.pre ++ r) := by
    have ne : b.pre ≠ [] := by
      intro e; simp only [e,mass,tot] at h; grind
    obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil b.pre ne
    have ma : a ∈ b.pre ++ r := List.mem_append_left _ m
    have := charged ht (all.2 _ ma)
    have := one ht ma
    grind
  have eq := ok.tally
  have cost := ceiling (x:=b.c.s) (by grind) t
  have perm : b.jobs.Perm (z::(b.pre ++ r)) := by rw [Book.jobs,reg]; exact List.perm_middle
  rw [mass,tot_perm id perm,tot] at eq
  unfold debt at bad ⊢
  rw [tot_perm _ perm,tot] at bad ⊢
  have := gap ht all.1 size (volume ht all.2) other (by grind)
  simp only [id,Cell.room,mass] at *; grind

theorem expense (h : Ready gs) (cut : Cut gs t) (mb : b ∈ gs) (bad : 0 < debt t b) :
    ∃ z ∈ b.reg, t < z ∧ 40*z + 77*debt t b ≤ 40*b.c.room := by
  have ht := cut.nn h
  have ok := h.good _ mb
  have hi : t < b.c.s := by
    have := price_nn ht b.jobs
    unfold debt at bad
    apply Classical.byContradiction
    intro falsehood
    rw [free (show b.c.s ≤ t by grind)] at bad; grind
  have beyond : 5*t < 4*b.c.s := by
    obtain ⟨x,m,gt⟩ := cut.token h mb hi
    have := charged ht gt; have := one ht m
    unfold debt at bad
    have : t < w t b.c.s := by grind
    unfold w at this; grind
  have live := cut.live h mb beyond
  have above : b.c.room < b.c.s := by have := cut.loose _ mb; grind
  rcases crossed ok above with ⟨n,z,r,e⟩|⟨n,x,m,big⟩
  · have mz : z ∈ b.reg := by simp [e]
    exact ⟨z,mz,live _ (List.mem_append_right _ mz),graduated ht ok live n e bad⟩
  · have cl : 5*b.c.room < 4*b.c.s := by have := cut.early _ mb n; grind
    have := jump ht ok live cl (List.mem_append_left _ m) big
    grind

/-- Telescoping in capacity order. The lower endpoint of each deficit
    interval is strictly above every previous residual. -/
theorem cascade {l : List (Book K)} (ord : l.Pairwise Book.Before)
    (exp : ∀ b ∈ l, 0 < debt t b → ∃ z ∈ b.reg, t < z ∧
      40*z + 77*debt t b ≤ 40*b.c.room)
    (rej : Rejected l p) {u : K} (up : u < p) (prev : ∀ b ∈ l, ∀ z ∈ b.reg, u < z) :
    77*tot (debt t) l < 40*(p-u) := by
  induction l generalizing u with
  | nil => simp only [tot]; grind
  | cons a l ih =>
    unfold Rejected at rej
    simp only [List.pairwise_cons,List.forall_mem_cons] at ord exp rej prev
    simp only [tot]
    by_cases pay : 0 < debt t a
    · obtain ⟨z,m,_,e⟩ := exp.1 pay
      have := prev.1 _ m
      have := ih ord.2 exp.2 rej.2 rej.1 (fun b mb => (ord.1 b mb).ties)
      grind
    · have := ih ord.2 exp.2 rej.2 up prev.2; grind

/-- A refusal violates one of the 2n+1 price tests. -/
theorem no_failure (h : Ready gs) (hp : 0 < p) (rej : Rejected gs p)
    (ok : Dominates (gs.map (fun b => b.c.s)) (p :: gs.flatMap Book.jobs)) : False := by
  obtain ⟨t,cut,ht⟩ := choose gs
  have gt := cut.failed rej hp
  have prior : ∀ b ∈ gs, ∀ z ∈ b.reg, 0 < z :=
    fun b mb z mz => (h.good _ mb).positive _ (List.mem_append_right _ mz)
  have debtBound := cascade h.ordered (fun _ mb => expense h cut mb) rej hp prior
  have pCost := charged ht gt
  have bound := ok t ht cut.test
  rw [tot,tot_flat,tot_map] at bound
  have sum : ∀ l : List (Book K), tot (debt t) l =
      tot (fun b => w t b.c.s) l - tot (fun b => tot (w t) b.jobs) l := by
    intro l; induction l with
    | nil => simp only [tot]; grind
    | cons a l ih => simp only [tot,debt] at *; grind
  rw [sum] at debtBound
  grind

end Window
