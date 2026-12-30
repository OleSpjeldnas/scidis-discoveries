import Wait
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Stretch
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
namespace Frontier
open Lower Lower.Lane

namespace Extra

variable {a c x y z p q t u v F B C U : K} {js : List K} {f : Lane → K} {o : Trio}

variable {s : Sizes K}

theorem hold_ok (fit : Fits s (p::js)) (pp : 0 < p)
    (st : Sound s .hold f o (p::js)) :
    Next s f p js (holdStep s (f o.i) (f o.j) (f o.k) p o) := by
  obtain ⟨⟨ij,ik,jk⟩,vol,px,py,pz,y1,y2,y3,c2,cz,dz⟩ := st
  have := s.basic; have := fit.bound (show p ∈ p::js by simp)
  have fit' : Fits s js := Feasible.tail fit
  change p + mass js ≤ _ at vol
  have ji := Ne.symm ij
  have ki := Ne.symm ik
  have kj := Ne.symm jk
  have lim : ∀ w ∈ js, w ≤ s.c := fun _ m => fit'.bound m
  unfold holdStep
  split
  · have h := fit.after_giant (t:=f o.j) (by grind) (by grind) (by grind)
    simp only [Next,Sound,Case,Trio.ok,debit,sent,ki,kj,ite_true,ite_false,noDebit]
    grind
  split
  · simp only [Next,Sound,Case,Trio.ok,debit,sent,ji,jk,ite_true,ite_false,noDebit]
    grind
  split
  · simp only [Next,Sound,Case,Trio.ok,debit,sent,ji,jk,ite_true,ite_false,noDebit]
    grind
  · split
    · have h : ∀ w ∈ js, w ≤ f o.k-p := by intro w m; have := lim w m; grind
      simp only [Next,Sound,Case,Trio.ok,Trio.yz,debit,sent,ki,kj,ite_true,ite_false,noDebit]
      grind
    · simp only [Next,Sound,Case,Trio.ok,debit,sent,ki,kj,ite_true,ite_false,noDebit]
      grind

theorem thin_ok (fit : Fits s (p::js)) (pp : 0 < p)
    (st : Sound s .thin f o (p::js)) :
    Next s f p js (thinStep s (f o.i) (f o.j) (f o.k) p o) := by
  obtain ⟨⟨ij,ik,jk⟩,vol,px,py,pz,hb,hc,ha,c2,ad,y2,cz,dz,y3,y5,res⟩ := st
  have := s.basic; have := fit.bound (show p ∈ p::js by simp)
  have fit' : Fits s js := Feasible.tail fit
  change p + mass js ≤ _ at vol
  have ji := Ne.symm ij
  have ki := Ne.symm ik
  have kj := Ne.symm jk
  have lim : ∀ w ∈ js, w ≤ s.c := fun _ m => fit'.bound m
  rw [tot,large] at res
  simp only [thinStep]
  split
  · have h := fit.after_giant (t:=f o.j) (by grind) (by grind) (by grind)
    simp only [Next,Sound,Case,Trio.ok,debit,sent,ki,kj,ite_true,ite_false,noDebit]
    grind
  split
  · have h : tot (large (s.U-f o.i)) js ≤ tot (large s.a) js := by
      apply tot_le
      intro t mt
      have := s.basic
      simp only [large]; grind
    simp only [Next,Sound,Case,Trio.ok,debit,sent,ji,jk,ite_true,ite_false,noDebit]
    grind
  split
  · simp only [Next,Sound,Case,Trio.ok,debit,sent,ji,jk,ite_true,ite_false,noDebit]
    grind
  split
  · split
    · have h : ∀ w ∈ js, w ≤ f o.k := by intro w m; have := lim w m; grind
      simp only [Next,Sound,Case,Trio.ok,Trio.yz,debit,sent,ij,ik,ite_true,ite_false,noDebit]
      grind
    · simp only [Next,Sound,Case,Trio.ok,debit,sent,ij,ik,ite_true,ite_false,noDebit]
      grind
  · split
    · have h : ∀ w ∈ js, w ≤ f o.k-p := by intro w m; have := lim w m; grind
      simp only [Next,Sound,Case,Trio.ok,Trio.yz,debit,sent,ki,kj,ite_true,ite_false,noDebit]
      grind
    · simp only [Next,Sound,Case,Trio.ok,debit,sent,ki,kj,ite_true,ite_false,noDebit]
      grind

end Extra
end Frontier
end Stretch
