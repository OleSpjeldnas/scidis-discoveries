import Std
open Lean.Grind Std
set_option maxHeartbeats 900000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Window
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


/- Finite list arithmetic and Bin definitions above.
   The remainder specializes the setup to the single-plateau price. -/

variable {t x s : K} {js cs : List K}

/-- All prices are zero at the cutoff itself. -/
def w (t x : K) := if x ≤ t then 0 else if 4*x ≤ 5*t then t else x

theorem free (h : x ≤ t) : w t x = 0 := by simp [w,h]
theorem full (ht : 0 ≤ t) (h : 5*t < 4*x) : w t x = x := by unfold w; grind
theorem nonneg (ht : 0 ≤ t) (x : K) : 0 ≤ w t x := by unfold w; grind
theorem ceiling (hx : 0 ≤ x) (t : K) : w t x ≤ x := by unfold w; grind
theorem charged (ht : 0 ≤ t) (h : t < x) : t ≤ w t x ∧ 4*x ≤ 5*w t x := by
  unfold w; grind
theorem mono (ht : 0 ≤ t) (h : x ≤ s) : w t x ≤ w t s := by unfold w; grind
theorem price_nn (ht : 0 ≤ t) (l : List K) : 0 ≤ tot (w t) l :=
  tot_nonneg fun y _ => nonneg ht y
theorem one (ht : 0 ≤ t) (h : x ∈ js) : w t x ≤ tot (w t) js :=
  tot_ge_one (fun a _ => nonneg ht a) h
theorem volume (ht : 0 ≤ t) (h : ∀ x ∈ js, t < x) : 4*mass js ≤ 5*tot (w t) js := by
  induction js with
  | nil => simp only [mass,tot]; grind
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    have := charged ht h.1
    have := ih h.2
    simp only [mass,tot,id] at *; grind

/-- The actual integral promise, with multiplicity retained on both sides. -/
structure Packed (cs js : List K) (off : List (Bin K)) : Prop where
  caps_eq : (off.map Bin.s).Perm cs
  jobs_eq : (off.flatMap Bin.jobs).Perm js
  fit : ∀ b ∈ off, mass b.jobs ≤ b.s
  nonneg : ∀ b ∈ off, ∀ x ∈ b.jobs, 0 ≤ x

def Feasible (cs js : List K) : Prop := ∃ off, Packed cs js off

def Test (cs : List K) (t : K) : Prop :=
  t = 0 ∨ ∃ s ∈ cs, t = s ∨ 5*t = 4*s

def Dominates (cs js : List K) : Prop :=
  ∀ t : K, 0 ≤ t → Test cs t → tot (w t) js ≤ tot (w t) cs

theorem offline (ht : 0 ≤ t) (hp : ∀ x ∈ js, 0 ≤ x)
    (fit : mass js ≤ s) : tot (w t) js ≤ w t s := by
  by_cases big : 5*t < 4*s
  · rw [full ht big]
    exact Std.le_trans (tot_le (g:=id) fun x hx => ceiling (hp x hx) _) fit
  induction js with
  | nil => exact nonneg ht s
  | cons x l ih =>
    simp only [List.forall_mem_cons] at hp
    have hn : 0 ≤ mass l := tot_nonneg (f:=id) hp.2
    change x + mass l ≤ s at fit
    change w t x + tot (w t) l ≤ _
    by_cases live : t < x
    · have zero : tot (w t) l ≤ 0 := by
        apply tot_nonpos
        intro y hy
        have yy : y ≤ mass l := tot_ge_one (f:=id) hp.2 hy
        rw [free (show y ≤ t by grind)]
        grind
      have := mono ht (show x ≤ s by grind)
      grind
    · have := ih hp.2 (by grind)
      rw [free (show x ≤ t by grind)]
      grind

theorem Feasible.prices (h : Feasible cs js) : Dominates cs js := by
  obtain ⟨off,p⟩ := h
  intro t ht _
  rw [← tot_perm _ p.jobs_eq,← tot_perm _ p.caps_eq,tot_map,tot_flat]
  exact tot_le fun b mb => offline ht (p.nonneg b mb) (p.fit b mb)

theorem Dominates.prefix {tail : List K} (h : Dominates cs (js ++ tail)) : Dominates cs js := by
  intro t ht test
  have := h t ht test
  have := price_nn ht tail
  rw [tot_app] at *
  grind

end Window
