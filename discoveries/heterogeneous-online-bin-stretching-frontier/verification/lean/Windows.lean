import Credit
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Stretch
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
namespace Frontier
open Lower Lower.Lane

variable {d : Region K} {js : List K} {x y z p q t u v s h : K}

theorem hits_one (fit : possible d js) (h : hits t js < 2) (pt : 0 ≤ t) :
    tot (large t) js ≤ d.c := by
  have zero {l : List K} (low : hits t l < 1) : tot (large t) l ≤ 0 := by
    apply tot_nonpos
    intro a ma
    have h1 : hit t a ≤ hits t l :=
      tot_ge_one (f:=hit t) (by intro y _; unfold hit; grind) ma
    unfold hit large at *; grind
  induction js with
  | nil => have := d.basic; simp only [tot]; grind
  | cons a l ih =>
    have ba := fit.bound (show a ∈ a::l by simp)
    have lh := hits_ge t l
    have ih' := ih (Feasible.tail fit)
    change hit t a + hits t l < 2 at h
    rw [tot]
    by_cases big : t < a
    · have := zero (l:=l) (by unfold hit at h; grind)
      simp only [large] at *; grind
    · have := ih' (by unfold hit at h; grind)
      simp only [large] at *; grind

theorem less_three (pos : ∀ w ∈ js, 0 < w) (px : 0 < x) (vol : mass js ≤ 3*x) :
    hits x js < 3 := by
  by_cases any : ∃ y ∈ js, x < y
  · obtain ⟨y,my,hy⟩ := any
    obtain ⟨l,r,rfl⟩ := List.append_of_mem my
    have pm : (l++y::r).Perm (y::(l++r)) := List.perm_middle
    have eq : mass (l++y::r) = y+mass (l++r) := tot_perm id pm
    have pn : ∀ z ∈ l++r, 0 < z := fun z mz => pos z (pm.mem_iff.mpr (by simp [mz]))
    have := hits_vol pn (show 0 ≤ x by grind) 2
    unfold hits; rw [tot_perm _ pm,tot]
    simp only [hits,hit] at *; grind
  · have h : hits x js ≤ 0 := by
      apply tot_nonpos
      intro w mw
      have n : ¬ x < w := fun e => any ⟨w,mw,e⟩
      unfold hit; grind
    grind

theorem less_two (pos : ∀ w ∈ js, 0 < w) (px : 0 < x) (vol : mass js ≤ 2*x) :
    hits x js < 2 := by
  by_cases any : ∃ y ∈ js, x < y
  · obtain ⟨y,my,hy⟩ := any
    obtain ⟨l,r,rfl⟩ := List.append_of_mem my
    have pm : (l++y::r).Perm (y::(l++r)) := List.perm_middle
    have eq : mass (l++y::r) = y+mass (l++r) := tot_perm id pm
    have pn : ∀ z ∈ l++r, 0 < z := fun z mz => pos z (pm.mem_iff.mpr (by simp [mz]))
    have := hits_vol pn (show 0 ≤ x by grind) 1
    unfold hits; rw [tot_perm _ pm,tot]
    simp only [hits,hit] at *; grind
  · have h : hits x js ≤ 0 := by
      apply tot_nonpos
      intro w mw
      have n : ¬ x < w := fun e => any ⟨w,mw,e⟩
      unfold hit; grind
    grind

def threshold (U x : K) := if x ≤ U-x then U-x else x

def Armed (d : Region K) (x : K) (js : List K) :=
  ∃ q u v, d.U-x < q ∧ d.U-1 < u ∧ d.U-1 < v ∧ possible d (q::u::v::js)

def Light (d : Region K) (x : K) (js : List K) :=
  hits (d.U/2) js < 3 ∨ (x < 2-d.U ∧ hits (threshold d.U x) js < 3)

def Window (d : Region K) (flag : Bool) (x : K) (js : List K) :=
  if flag then Armed d x js else Light d x js

variable {flag : Bool}

theorem Window.skip (w : Window d flag x (p::js)) : Window d flag x js := by
  cases flag
  · simp only [Window,Bool.false_eq_true,ite_false,Light,hits,tot] at *
    have nonneg (t : K) : 0 ≤ hit t p := by unfold hit; grind
    have := nonneg (d.U/2); have := nonneg (threshold d.U x); grind
  · change Armed d x (p::js) at w
    obtain ⟨q,u,v,l,m,n,fit⟩ := w
    exact ⟨q,u,v,l,m,n,possible.skip (l:=[q,u,v]) fit⟩

theorem Window.count (w : Window d flag x js) (hx : x < 1) :
    hits (threshold d.U x) js < 3 := by
  have e : d.U ≤ 2*threshold d.U x ∧ x ≤ threshold d.U x := by unfold threshold; grind
  have := d.basic
  cases flag
  · change Light d x js at w
    have := hits_mono (show d.U/2 ≤ threshold d.U x by grind) js
    unfold Light at w; grind
  · change Armed d x js at w
    obtain ⟨q,u,v,l,m,n,fit⟩ := w
    have f : possible d (q::js) :=
      possible.skip (l:=[q]) (possible.skip (l:=[q]) fit)
    exact single (by grind) e.1 (by grind) f

theorem Window.refuse (w : Window d flag x (p::js)) (hx : x < 1)
    (big : d.U < x+p) (gt : x < p) (held : x ≤ t) (spent : d.U < x+t) :
    hits t js < 2 := by
  have lt : threshold d.U x < p ∧ threshold d.U x ≤ t := by unfold threshold; grind
  have n := w.count hx
  have le := hits_mono lt.2 js
  change hit (threshold d.U x) p + hits (threshold d.U x) js < 3 at n
  rw [hit,ite_eq_left lt.1] at n
  grind

theorem Window.keep (w : Window d true x (p::js)) (hx : x < 1)
    (big : d.U < x+p) (ha : d.a < x) (low : x-p ≤ 3*d.U-2-d.a) :
    hits x js < 2 := by
  change Armed d x (p::js) at w
  obtain ⟨q,u,v,l,m,n,fit⟩ := w
  exact carry ha hx (x:=p) (by grind) l m n low
    (Feasible.perm fit (List.perm_middle (l₁:=[q,u,v]) (a:=p)))

theorem Window.burn (fit : possible d (p::js)) (pos : ∀ a ∈ js, 0 < a)
    (w : Window d flag x (p::js)) (hx : x < 1) (big : d.U < x+p)
    (go : ¬(flag = true ∧ d.a < x ∧ x-p ≤ 3*d.U-2-d.a)) : Light d (x-p) js := by
  have := d.basic; have := d.floor; have := d.sum
  have ts : d.U ≤ 2*threshold d.U (x-p) ∧ d.U-(x-p) ≤ threshold d.U (x-p) ∧
      x-p ≤ threshold d.U (x-p) := by unfold threshold; grind
  cases flag
  · change Light d x (p::js) at w
    rcases w with few|⟨small,_⟩
    · left
      change hit (d.U/2) p + hits (d.U/2) js < 3 at few
      have hn : 0 ≤ hit (d.U/2) p := by unfold hit; grind
      grind
    · right
      exact ⟨by grind,single (by grind) ts.1 (by grind) fit⟩
  · change Armed d x (p::js) at w
    obtain ⟨q,u,v,l,m,n,past⟩ := w
    have f : possible d (p::q::u::v::js) :=
      Feasible.perm past (List.perm_middle (l₁:=[q,u,v]) (a:=p))
    by_cases ha : x ≤ d.a
    · exact .inl (four (by grind) (by grind) m n f)
    · right
      have vol := f.work
      simp only [mass,tot,id] at vol
      have high : 3*d.U-2-d.a < x-p := by grind
      have upper : mass js ≤ 3*(x-p) := by unfold mass; grind
      have n' := less_three pos (by grind) upper
      have := hits_mono ts.2.2 js
      grind

end Frontier
end Stretch
