import Bridge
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

variable {s : Sizes K} {m : Mode}

theorem one_step (fit : Fits s (p::js)) (pos : ∀ r ∈ p::js, 0 < r)
    (st : Sound s m f o (p::js)) : Next s f p js (choose s f o m p) := by
  obtain ⟨pp,pl⟩ := List.forall_mem_cons.mp pos
  have nn : 0 ≤ mass js := tot_nonneg (f:=id) (by intro w mw; have := pl w mw; simp only [id]; grind)
  have ji := Ne.symm st.1.1
  have ki := Ne.symm st.1.2.1
  have kj := Ne.symm st.1.2.2
  cases m with
  | thin => exact thin_ok fit pp st
  | hold => exact hold_ok fit pp st
  | small => exact small_ok fit pp st
  | wait => exact wait_ok fit pp st
  | sweep =>
    obtain ⟨⟨ij,ik,jk⟩,vol,px,py,pz,low,high⟩ := st
    change p + mass js ≤ _ at vol
    have gn : 0 ≤ tot (large (s.U-f o.i)) js := by
      apply tot_nonneg
      intro w mw
      have := pl w mw; unfold large; grind
    rw [tot] at high
    simp only [choose]
    split
    · simp only [Next,Sound,Case,Trio.ok,debit,sent,ki,kj,ite_true,ite_false,noDebit]
      grind
    split
    · simp only [Next,Sound,Case,Trio.ok,debit,sent,ki,kj,ite_true,ite_false,noDebit]
      simp only [large] at *; grind
    · simp only [Next,Sound,Case,Trio.ok,debit,sent,ji,jk,ite_true,ite_false,noDebit]
      simp only [large] at *; grind
  | far => exact far_ok fit st
  | near =>
    simp only [choose]
    split
    · exact near_ok fit pl st (by assumption)
    · have st' : Sound s .near f o.yz (p::js) := by
        simp only [Sound,Case,Trio.ok,Trio.yz] at st ⊢; grind
      exact near_ok fit pl st' (by simp only [Trio.yz]; grind)
  | rest =>
    obtain ⟨⟨ij,ik,jk⟩,vol,px,py,pz,low⟩ := st
    simp only [Case] at low
    change p + mass js ≤ _ at vol
    simp only [choose,Next,Sound,Case,Trio.ok,debit,sent,ki,kj,ite_true,ite_false,noDebit]
    grind
  | cross =>
    obtain ⟨⟨ij,ik,jk⟩,vol,px,py,pz,low,high⟩ := st
    change p + mass js ≤ _ at vol
    have gn : 0 ≤ tot (large (f o.i)) js := by
      apply tot_nonneg
      intro w mw
      have := pl w mw; unfold large; grind
    rw [tot] at high
    simp only [choose]
    split
    · simp only [Next,Sound,Case,Trio.ok,debit,sent,ki,kj,ite_true,ite_false,noDebit]
      simp only [large] at *; grind
    split
    · simp only [Next,Sound,Case,Trio.ok,debit,sent,ji,jk,ite_true,ite_false,noDebit]
      simp only [large] at *; grind
    · simp only [Next,Sound,Case,Trio.ok,debit,sent,ij,ik,ite_true,ite_false,noDebit]
      grind
  | fill =>
    obtain ⟨⟨ij,ik,jk⟩,vol,px,py,pz,low,high⟩ := st
    change p + mass js ≤ _ at vol
    have gn : 0 ≤ tot (large 1) js := by
      apply tot_nonneg
      intro w mw
      have := pl w mw; unfold large; grind
    rw [tot] at high
    simp only [choose]
    split
    · simp only [Next,Sound,Case,Trio.ok,debit,sent,ki,kj,ite_true,ite_false,noDebit]
      grind
    split
    · simp only [Next,Sound,Case,Trio.ok,debit,sent,ki,kj,ite_true,ite_false,noDebit]
      simp only [large] at *; grind
    · simp only [Next,Sound,Case,Trio.ok,debit,sent,ji,jk,ite_true,ite_false,noDebit]
      simp only [large] at *; grind
  | half =>
    obtain ⟨⟨ij,ik,jk⟩,vol,px,py,pz,low,high⟩ := st
    change p + mass js ≤ _ at vol
    obtain ⟨bp,bj⟩ := List.forall_mem_cons.mp high
    simp only [choose]
    split
    · simp only [Next,Sound,Case,Trio.ok,Trio.yz,debit,sent,ji,jk,ite_true,ite_false,noDebit]
      grind
    split
    · simp only [Next,Sound,Case,Trio.ok,debit,sent,ji,jk,ite_true,ite_false,noDebit]
      grind
    · simp only [Next,Sound,Case,Trio.ok,debit,sent,ki,kj,ite_true,ite_false,noDebit]
      grind

end Extra
end Frontier
end Stretch
