import Plans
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

theorem small_ok (fit : Fits s (p::js)) (pp : 0 < p)
    (st : Sound s .small f o (p::js)) :
    Next s f p js (smallStep s (f o.i) (f o.j) (f o.k) p o) := by
  obtain ⟨⟨ij,ik,jk⟩,vol,px,py,pz,nums,ex,hy,ez⟩ := st
  have := s.basic; have := fit.bound (show p ∈ p::js by simp)
  have fit' : Fits s js := Feasible.tail fit
  change p + mass js ≤ _ at vol
  have ji := Ne.symm ij
  have ki := Ne.symm ik
  have kj := Ne.symm jk
  unfold Sparse at nums
  unfold smallStep
  split
  · simp only [Next,Sound,Case,Sparse,Trio.ok,debit,sent,ij,ik,ite_true,ite_false,noDebit]
    grind
  split
  · have lim : ∀ w ∈ js, w ≤ f o.k - p := by
      intro w mw
      have := fit'.bound mw
      grind
    simp only [Next,Sound,Case,Trio.ok,Trio.yz,debit,sent,ki,kj,ite_true,ite_false,noDebit]
    grind
  split
  · simp only [Next,Sound,Case,Trio.ok,debit,sent,ji,jk,ite_true,ite_false,noDebit]
    grind
  split
  · have := fit.blocked (t:=f o.j-p) (by grind) (by grind) (by grind) (by grind)
    simp only [Next,Sound,Case,Trio.ok,Trio.xy,debit,sent,ji,jk,ite_true,ite_false,noDebit]
    grind
  · have eq : s.B - (f o.j - p) = p := by grind
    simp only [Next,Sound,Case,Sparse,Trio.ok,debit,sent,ji,jk,ite_true,ite_false,noDebit,eq]
    grind

theorem wait_ok (fit : Fits s (p::js)) (pp : 0 < p)
    (st : Sound s .wait f o (p::js)) :
    Next s f p js (waitStep s (f o.i) (f o.j) p o) := by
  obtain ⟨⟨ij,ik,jk⟩,vol,px,py,pz,nums,ex,hy,ez,big,past⟩ := st
  have := s.basic; have := fit.bound (show p ∈ p::js by simp)
  have fit' : Fits s ((s.B-f o.j)::js) :=
    Feasible.tail (Feasible.perm past (.swap _ _ _))
  change p + mass js ≤ _ at vol
  have ji := Ne.symm ij
  have ki := Ne.symm ik
  have kj := Ne.symm jk
  unfold Sparse at nums
  unfold waitStep
  split
  · simp only [Next,Sound,Case,Sparse,Trio.ok,debit,sent,ij,ik,ite_true,ite_false,noDebit]
    grind
  split
  · simp only [Next,Sound,Case,Trio.ok,Trio.yz,debit,sent,ki,kj,ite_true,ite_false,noDebit]
    grind
  split
  · have := fit'.blocked (t:=s.U-f o.i) (by grind) (by grind) (by grind) (by grind)
    simp only [Next,Sound,Case,Trio.ok,debit,sent,ji,jk,ite_true,ite_false,noDebit]
    grind
  · have h := past.large (t:=f o.i) (by grind) (by grind)
    rw [tot,large] at h
    simp only [Next,Sound,Case,Trio.ok,debit,sent,ji,jk,ite_true,ite_false,noDebit]
    grind

end Extra
end Frontier
end Stretch
