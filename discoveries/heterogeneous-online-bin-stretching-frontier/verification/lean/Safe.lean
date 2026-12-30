import Program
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

variable {o : Trio} {f : Lane → K} {m : Mark} {memo : Bool} {phase : Phase}

theorem noDebit (x : K) : x-0 = x := by grind

-- All three physical labels stay distinct through every permutation.
theorem initial_safe (fit : possible d (p::js))
    (ready : Ready d f o (.initial m) (p::js)) :
    After d f p js (beginStep d (f o.i) (f o.j) (f o.k) p o m) := by
  obtain ⟨⟨ij,ik,jk⟩,vol,_,_,_,hi,hj,hk,mem⟩ := ready
  have := d.basic
  have bp := fit.bound (show p ∈ p::js by simp)
  have fit' : possible d js := Feasible.tail fit
  change p + mass js ≤ _ at vol
  have ji : o.j ≠ o.i := Ne.symm ij
  have ki : o.k ≠ o.i := Ne.symm ik
  have kj : o.k ≠ o.j := Ne.symm jk
  unfold beginStep
  split
  · rename_i ex
    simp only [After,Ready,Trio.ok,debit,sent,ij,ik,ite_false,ite_true,noDebit]
    refine ⟨by grind,by grind,?_⟩
    split
    · exact cross_ok fit' ex (by grind) (by grind) hk
    · exact ⟨by grind,by grind,by grind,by grind,hj,hk,mem.skip⟩
  split
  · rename_i ey
    split
    · simp only [After,Ready,Trio.ok,Trio.xy,debit,sent,ji,jk,ite_false,ite_true,noDebit]
      exact ⟨by grind,by grind,cross_ok fit' ey (by grind) (by grind) hk⟩
    · simp only [After,Ready,Trio.ok,debit,sent,ji,jk,ite_false,ite_true,noDebit]
      refine ⟨by grind,by grind,?_⟩
      split
      · rename_i em
        subst m
        have e : f o.j = d.B ∧ f o.k = d.C := mem
        exact ⟨by grind,by grind,by grind,hi,by grind,hk,e.2,p,by grind,fit⟩
      · exact ⟨by grind,by grind,by grind,hi,by grind,hk,mem.add (by assumption) (by grind) _ _⟩
  split
  · rename_i ez
    split
    · simp only [After,Ready,Trio.ok,Trio.xz,debit,sent,ki,kj,ite_false,ite_true,noDebit]
      exact ⟨by grind,by grind,cross_ok fit' ez (by grind) (by grind) hi⟩
    · simp only [After,Ready,Trio.ok,debit,sent,ki,kj,ite_false,ite_true,noDebit]
      refine ⟨by grind,by grind,?_⟩
      split
      · rename_i em
        subst m
        have e : f o.j = d.B ∧ f o.k = d.C := mem
        exact ⟨by grind,by grind,by grind,hi,hj,by grind,e.1,p,by grind,fit⟩
      · exact ⟨by grind,by grind,by grind,hi,hj,by grind,mem.add (by assumption) (by grind) _ _⟩
  · simp only [After,Ready,Trio.ok,debit,sent,ij,ik,ite_false,ite_true,noDebit]
    exact ⟨by grind,by grind,by grind,by grind,by grind,by grind,hj,hk,
      mem.window fit hi (by grind) (by grind) (by grind)⟩

theorem watch_safe (fit : possible d (p::js)) (pos : ∀ x ∈ js, 0 < x)
    (ready : Ready d f o (.watch memo) (p::js)) (order : f o.k ≤ f o.j) :
    After d f p js (watchStep d (f o.i) (f o.j) p o memo) := by
  obtain ⟨⟨ij,ik,jk⟩,vol,px,_,_,lx,hj,hk,mem⟩ := ready
  have := d.basic
  have bp := fit.bound (show p ∈ p::js by simp)
  have fit' : possible d js := Feasible.tail fit
  change p + mass js ≤ _ at vol
  have ji : o.j ≠ o.i := Ne.symm ij
  unfold watchStep
  split
  · rename_i ey
    split
    · simp only [After,Ready,Trio.ok,Trio.xy,debit,sent,ji,jk,ite_false,ite_true,noDebit]
      exact ⟨by grind,by grind,cross_ok fit' ey (by grind) px hk⟩
    · simp only [After,Ready,Trio.ok,debit,sent,ji,jk,ite_false,ite_true,noDebit]
      exact ⟨by grind,by grind,px,by grind,by grind,lx,by grind,hk,mem.skip⟩
  split
  · simp only [After,Ready,Trio.ok,Good,debit,sent,ji,jk,ite_false,ite_true,noDebit]
    grind
  split
  · simp only [After,Ready,Trio.ok,Trio.xy,debit,sent,ji,jk,ite_false,ite_true,noDebit]
    exact ⟨by grind,by grind,cross_one fit' (by grind) (by grind) px hk
      (less_two pos (by grind) (by grind))⟩
  split
  · rename_i gt
    split
    · simp only [After,Ready,Trio.ok,Trio.xy,debit,sent,ji,jk,ite_false,ite_true,noDebit]
      exact ⟨by grind,by grind,cross_one fit' (by grind) (by grind) px hk
        (mem.refuse lx (by grind) gt (by grind) (by grind))⟩
    · simp only [After,Ready,Trio.ok,debit,sent,ji,jk,ite_false,ite_true,noDebit]
      exact ⟨by grind,by grind,cross_one fit' px (by grind) (by grind) hk
        (mem.refuse lx (by grind) gt (by grind) (by grind))⟩
  split
  · rename_i cond
    obtain ⟨rfl,ha,lo⟩ := cond
    simp only [After,Ready,Trio.ok,debit,sent,ji,jk,ite_false,ite_true,noDebit]
    exact ⟨by grind,by grind,cross_one fit' px (by grind) (by grind) hk
      (mem.keep lx (by grind) ha lo)⟩
  · rename_i go
    simp only [After,Ready,Trio.ok,debit,sent,ij,ik,ite_false,ite_true,noDebit]
    exact ⟨by grind,by grind,by grind,by grind,by grind,by grind,hj,hk,
      mem.burn fit pos lx (by grind) go⟩

theorem route_safe (fit : possible d (p::js)) (pos : ∀ x ∈ p::js, 0 < x)
    (ready : Ready d f o phase (p::js)) :
    After d f p js (route d f o phase p) := by
  obtain ⟨pp,pl⟩ := List.forall_mem_cons.mp pos
  cases phase with
  | initial m => exact initial_safe fit ready
  | watch memo =>
    simp only [route]
    split
    · exact watch_safe fit pl ready (by assumption)
    · have r : Ready d f o.yz (.watch memo) (p::js) := by
        simp only [Ready,Trio.ok,Trio.yz,Good] at ready ⊢
        grind
      exact watch_safe fit pl r (by simp only [Trio.yz]; grind)
  | rest =>
    obtain ⟨⟨ij,ik,jk⟩,vol,px,py,pz,low⟩ := ready
    have ki := Ne.symm ik
    have kj := Ne.symm jk
    change p + mass js ≤ _ at vol
    have nn : 0 ≤ mass js := tot_nonneg (f:=id) (by intro w mw; have := pl w mw; simp only [id]; grind)
    simp only [route,After,Ready,Trio.ok,Good,debit,sent,ki,kj,ite_false,ite_true,noDebit]
    grind
  | cross =>
    obtain ⟨⟨ij,ik,jk⟩,vol,px,py,pz,low,high⟩ := ready
    have ki := Ne.symm ik
    have kj := Ne.symm jk
    have ji := Ne.symm ij
    change p + mass js ≤ _ at vol
    have nn : 0 ≤ tot (large (f o.i)) js := by
      apply tot_nonneg
      intro w mw
      have := pl w mw; unfold large; grind
    rw [tot] at high
    simp only [route]
    split
    · simp only [After,Ready,Trio.ok,Good,debit,sent,ki,kj,ite_false,ite_true,noDebit]
      simp only [large] at *; grind
    split
    · simp only [After,Ready,Trio.ok,Good,debit,sent,ji,jk,ite_false,ite_true,noDebit]
      simp only [large] at *; grind
    · simp only [After,Ready,Trio.ok,Good,debit,sent,ij,ik,ite_false,ite_true,noDebit]
      grind

end Frontier
end Stretch
