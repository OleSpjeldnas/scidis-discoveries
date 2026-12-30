import Streaming

namespace Window.Example

def cs : List Rat := [40,41]
def js : List Rat := [37,40]

theorem fits : Feasible cs js := by
  refine ⟨[⟨40,[37]⟩,⟨41,[40]⟩],.refl _,.refl _,?_,?_⟩
  · simp
    decide +kernel
  · simp
    decide +kernel

theorem reaches : batch cs js = [(37,some 0),(40,some 0)] ∧
    mass (assigned 0 (batch cs js)) = 77 := by
  decide +kernel

/-- Equality at the lower window boundary, and equality of keys across
    different capacities. Original labels run opposite to capacity order. -/
theorem boundaries :
    batch ([50,40] : List Rat) [5,1] = [(5,some 1),(1,some 1)] ∧
    batch ([40,40] : List Rat) [5,1] = [(5,some 0),(1,some 1)] ∧
    batch ([40,40] : List Rat) [38,1] = [(38,some 0),(1,some 0)] ∧
    batch ([40,40] : List Rat) [37,32] = [(37,some 0),(32,some 1)] := by
  decide +kernel

#print axioms fits
#print axioms reaches
#print axioms boundaries
end Window.Example
