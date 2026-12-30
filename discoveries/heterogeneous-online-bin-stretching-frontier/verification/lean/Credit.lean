import Coins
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

def possible (d : Region K) (l : List K) : Prop := Feasible [d.a,1,d.c] l

theorem possible.drop {l : List K} (fit : possible d (l ++ js)) : possible d js := by
  induction l with
  | nil => exact fit
  | cons _ l ih => exact ih (Feasible.tail fit)

theorem possible.skip {l : List K} (fit : possible d (l ++ p::js)) : possible d (l ++ js) :=
  Feasible.tail (Feasible.perm fit List.perm_middle)

theorem possible.bound (fit : possible d js) (m : x ∈ js) : x ≤ d.c := by
  obtain ⟨off,ok⟩ := fit
  obtain ⟨b,mb,hb⟩ := List.mem_flatMap.mp (ok.jobs_eq.mem_iff.mpr m)
  have sz := ok.caps_eq.mem_iff.mp (List.mem_map.mpr ⟨b,mb,rfl⟩)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sz
  have low : x ≤ mass b.jobs := tot_ge_one (f:=id) (ok.nonneg b mb) hb
  have := ok.fit b mb; have := d.basic; grind

theorem possible.work (fit : possible d js) : mass js ≤ d.a+1+d.c := by
  have h := volume fit
  simp only [mass,tot,id] at *; grind

theorem tickets (m s t : K) (js : List K) :
    20 * hits t js ≤ tot (ticket t m s) js := by
  induction js with
  | nil => simp only [tot,hits]; grind
  | cons a l ih =>
    simp only [tot,hits,hit,ticket] at *
    grind

theorem single (mx : d.U-1 < x) (ht : d.U ≤ 2*t) (hx : d.c-t < x)
    (fit : possible d (x::js)) : hits t js < 3 := by
  let s := if d.c-t ≤ d.U-1 then d.U-1 else d.c-t
  have := d.basic; have := d.floor
  have hs : d.U-1 ≤ s ∧ s < x ∧ d.c ≤ t+s := by dsimp [s]; grind
  have b (h : K) (hh : h ≤ d.c) : Budget (ticket t s s) h (20+0) :=
    ticket_budget (by grind) (by grind) (by grind) (by grind) (.inl ⟨rfl,by grind⟩)
  have pay := budget_sum fit (b _ (by grind)) (b _ (by grind)) (b _ (by grind))
  have cr := tickets s s t js
  simp only [tot,ticket] at pay cr
  grind

theorem double (hx : d.B-1 < x) (hy : d.B-1 < y)
    (fit : possible d (x::y::js)) : hits (d.U/2) js < 3 := by
  have := d.basic; have := d.floor; have := d.prior
  let s := d.B-1
  have hs : d.U-1 < s ∧ s < x ∧ s < y ∧ 1 ≤ d.U/2+s ∧ d.c ≤ d.U/2+2*s := by
    dsimp [s]; grind
  have b (h : K) (hh : h ≤ 1) : Budget (ticket (d.U/2) 2 s) h (20+0) :=
    ticket_budget (by dsimp [s]; grind) (by grind) (by grind) (by grind) (.inl ⟨rfl,by grind⟩)
  have bc : Budget (ticket (d.U/2) 2 s) d.c (20+1) :=
    ticket_budget (by dsimp [s]; grind) (by grind) (by grind) (by grind)
      (.inr (.inl ⟨rfl,by grind,by grind⟩))
  have pay := budget_sum fit (b _ (by grind)) (b _ (by grind)) bc
  have cr := tickets 2 s (d.U/2) js
  simp only [tot,ticket] at pay cr
  grind

theorem four (hx : d.U-d.a < x) (hy : d.U-d.a < y)
    (hu : d.U-1 < u) (hv : d.U-1 < v)
    (fit : possible d (x::y::u::v::js)) : hits (d.U/2) js < 3 := by
  have := d.basic; have := d.floor; have := d.sum
  let s := d.U-1
  let m := d.U-d.a
  have hs : s = d.U-1 ∧ m = d.U-d.a := ⟨rfl,rfl⟩
  by_cases sm : 4*d.a ≤ 3*d.U
  · have ba : Budget (ticket (d.U/2) m s) d.a (20+1) :=
      ticket_budget (by grind) (by grind) (by grind) (by grind)
        (.inr (.inl ⟨rfl,by grind,by grind⟩))
    have b (h : K) (hh : h ≤ d.c) : Budget (ticket (d.U/2) m s) h (20+2) :=
      ticket_budget (by grind) (by grind) (by grind) (by grind)
        (.inr (.inr ⟨rfl,by grind,by grind⟩))
    have pay := budget_sum fit ba (b _ (by grind)) (b _ (by grind))
    have cr := tickets m s (d.U/2) js
    simp only [tot,ticket] at pay cr
    grind
  · have b (h : K) (hh : h ≤ d.c) : Budget (ticket (d.U/2) 2 s) h (20+1) :=
      ticket_budget (by grind) (by grind) (by grind) (by grind)
        (.inr (.inl ⟨rfl,by grind,by grind⟩))
    have pay := budget_sum fit (b _ (by grind)) (b _ (by grind)) (b _ (by grind))
    have cr := tickets 2 s (d.U/2) js
    simp only [tot,ticket] at pay cr
    grind

def coin (t s x : K) : K := if t < x then 3 else if s < x then x else 0

theorem coin_le (h : ∀ x ∈ js, 0 ≤ x ∧ x ≤ t) : tot (coin t s) js ≤ mass js := by
  apply tot_le
  intro a ma
  have := h a ma; simp only [coin,id]; grind

theorem coin_budget (h1 : h ≤ t+s) (h2 : h ≤ 2*t) (h3 : h ≤ 3) : Budget (coin t s) h 3 := by
  intro l nn hl
  by_cases any : ∃ y ∈ l, t < y
  · obtain ⟨y,my,hy⟩ := any
    obtain ⟨l,r,rfl⟩ := List.append_of_mem my
    have p : (l++y::r).Perm (y::(l++r)) := List.perm_middle
    have eq : mass (l++y::r) = y+mass (l++r) := tot_perm id p
    have rest : tot (coin t s) (l++r) ≤ 0 := by
      apply tot_nonpos
      intro z mz
      have k : z ≤ mass (l++r) :=
        tot_ge_one (f:=id) (fun x mx => nn x (p.mem_iff.mpr (by simp [mx]))) mz
      unfold coin; grind
    rw [tot_perm _ p,tot]
    simp only [coin] at rest ⊢; grind
  · have le : tot (coin t s) l ≤ mass l := by
      apply coin_le
      intro x mx
      have := nn x mx
      have no : ¬t < x := fun big => any ⟨x,mx,big⟩
      grind
    grind

theorem carry (ha : d.a < t) (ht : t < 1)
    (hx : d.U-t < x) (hy : d.U-t < y) (hu : d.U-1 < u) (hv : d.U-1 < v)
    (low : t-x ≤ 3*d.U-2-d.a)
    (fit : possible d (x::y::u::v::js)) : hits t js < 2 := by
  have := d.basic; have := d.floor; have := d.tiny
  let f := coin t (d.U-1)
  have ba : Budget f d.a d.a := by
    intro l nn hl
    have h : tot f l ≤ mass l := by
      apply coin_le
      intro z mz
      have zle : z ≤ mass l := tot_ge_one (f:=id) nn mz
      have := nn z mz; grind
    grind
  have b (s : K) (h : s ≤ d.c) : Budget f s 3 :=
    coin_budget (by grind) (by grind) (by grind)
  have pay := budget_sum fit ba (b _ (by grind)) (b _ (by grind))
  have cr : 3*hits t js ≤ tot f js := by
    clear pay fit
    induction js with
    | nil => simp only [tot,hits]; grind
    | cons a l ih => simp only [tot,hits,hit,f,coin] at *; grind
  have one (w : K) (mw : w ∈ x::y::u::v::js) (hw : d.U-1 < w) : w ≤ f w := by
    have := fit.bound mw; dsimp [f,coin]; grind
  have := one x (by simp) (by grind)
  have := one y (by simp) (by grind)
  have := one u (by simp) (by grind)
  have := one v (by simp) (by grind)
  simp only [tot] at pay
  grind

end Frontier
end Stretch
