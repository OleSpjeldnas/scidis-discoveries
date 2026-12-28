import ScalarMpc.Binary
import ScalarMpc.SuccessBit
namespace ScalarMpc.Register
noncomputable section

/-- The solver can be partial away from the binary encodings of promised data. -/
def Solver (f : ℕ →. Bool) := Partrec f ∧ ∀ (k : ℕ) (D : MPCInstance) (T : Vec3 → Vec3),
  Presents k D → D.Realizes T → ∃ b, b ∈ f k ∧ (b = true ↔ IsGAS T)

namespace Machine
variable {S A I J : Type} [Fintype A] [Fintype S] [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (M : Machine S A I J)

theorem reduction :
    ∃ (g : ℕ → ℕ) (m : ℕ), Primrec g ∧ ∀ n,
      ∃ (D : MPCInstance) (T : Vec3 → Vec3), Presents (g n) D ∧ D.m = m ∧
        D.Realizes T ∧ (∀ i, D.h i = 0) ∧ (∀ i, D.d i = -1) ∧ D.b = ![0,0,1] ∧
        (IsGAS T ↔ ¬ Orbit (M.Step n)) := by
  obtain ⟨N,T,vp,k,s,lam,h⟩ := M.uniformMPC
  let l := fun n => dataRows (T.atN vp A n) k s lam
  have hl : Series RowOK l := T.effectiveRows vp A k s lam
  have hn (n : ℕ) : l n ≠ [] := ((T.atN vp A n).translate k).allRows_ne s lam
  obtain ⟨g,hg,hD⟩ := hl.binary hn
  refine ⟨g,(l 0).length,hg,fun n => ?_⟩
  obtain ⟨_,hr,he⟩ := h n
  exact ⟨_,_,hD n,hl.length_const n,hr,fun _ => rfl,fun _ => rfl,rfl,he⟩

theorem solver_consequence {f : ℕ →. Bool} (hf : Solver f) :
    ComputablePred (fun n => ¬ Orbit (M.Step n)) := by
  classical
  obtain ⟨g,_,hg,h⟩ := M.reduction
  refine ⟨Classical.decPred _,?_⟩
  apply (hf.1.comp hg.to_comp).of_eq
  intro n
  obtain ⟨D,T,hp,_,hr,_,_,_,he⟩ := h n
  obtain ⟨b,hb,hb'⟩ := hf.2 _ D T hp hr
  have e := hb'.trans he
  refine (Part.eq_some_iff.mpr hb).trans ?_
  congr 1
  cases b <;> simp_all

/-- The outstanding source obligation is precisely the table property below. -/
theorem no_solver_of_table (hs : ∀ e, ¬ Orbit (M.Step (e+1)) ↔ Source.Reports e) :
    ¬ ∃ f, Solver f := by
  rintro ⟨f,hf⟩
  obtain ⟨g,_,hg,h⟩ := M.reduction
  apply Source.diagonal hf.1 (hg.to_comp.comp Primrec.succ.to_comp)
  intro e
  obtain ⟨D,T,hp,_,hr,_,_,_,he⟩ := h (e+1)
  obtain ⟨b,hb,hb'⟩ := hf.2 _ D T hp hr
  exact ⟨b,hb,hb'.trans (he.trans (hs e))⟩

end Machine
end
end ScalarMpc.Register
