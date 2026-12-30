import Adversary
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace Stretch.Trap
open Lower Lower.Lane
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
variable {a b c x y z p q t u v w A B C U : K} {d e f g h k : K} {past js : List K}


def Data (a b C d e f g h k : K) :=
  d=b-1 ∧ e=1+b-C ∧ 415 ≤ 1000*d ∧ 1000*d ≤ 418 ∧
  410 ≤ 1000*e ∧ 1000*e ≤ 413 ∧ a=4*d-3*e ∧
  2*f=3*d-2*e ∧ 2*g=2*e-d ∧ h=3*g ∧ k=d+f

-- Repeated labels refer to equal job sizes. Each explicit permutation maps
-- concatenated offline bins to chronological arrivals.
theorem slow (w : Data a b C d e f g h k) :
    Doom a b [f] (h-f) b C := by
  unfold Data at w
  apply force (p:=a) (by grind)
  · apply pair (p:=1) (q:=b-f) _ <;> try grind
    apply pack3 (l:=[a]) (r:=[1]) (t:=[f,b-f]) (by simp) _ _ <;>
      try (simp [mass,tot]; grind)
    exact List.perm_middle (a:=f) (l₁:=[a,1]) (l₂:=[b-f])
  apply force (p:=k) (by grind)
  · apply pair (p:=1-f) (q:=b-k) _ <;> try grind
    apply pack3 (l:=[a]) (r:=[f,1-f]) (t:=[k,b-k]) (by simp) _ _ <;>
      try (simp [mass,tot]; grind)
    exact (List.Perm.swap f a _).trans (.cons f (.cons a (.swap k (1-f) _)))
  apply single (p:=b) _ <;> try grind
  apply pack3 (l:=[a]) (r:=[f,k]) (t:=[b]) (by simp) _ _ <;>
    try (simp [mass,tot]; grind)
  exact .swap _ _ _

theorem deep (w : Data a b C d e f g h k) :
    Doom a b [f,g] (h-g) (b-f) C := by
  unfold Data at w
  apply force (p:=e) (by grind)
  · apply pair (p:=1) (q:=b-e) _ <;> try grind
    apply pack3 (l:=[f,g]) (r:=[1]) (t:=[e,b-e]) (by simp) _ _ <;>
      try (simp [mass,tot]; grind)
    exact .cons f (.cons g (.swap _ _ _))
  apply force (p:=2*g) (by grind)
  · apply pair (p:=1-g) (q:=b-f-2*g) _ <;> try grind
    apply pack3 (l:=[e]) (r:=[g,1-g]) (t:=[f,2*g,b-f-2*g]) (by simp) _ _ <;>
      try (simp [mass,tot]; grind)
    have pm : [e,g,1-g,f,2*g,b-f-2*g].Perm [f,e,g,1-g,2*g,b-f-2*g] :=
      List.perm_middle (a:=f) (l₁:=[e,g,1-g]) (l₂:=[2*g,b-f-2*g])
    exact pm.trans (.cons f ((List.Perm.swap g e _).trans (.cons g (.cons e (.swap _ _ _)))))
  apply single (p:=b) _ <;> try grind
  apply pack3 (l:=[f,g]) (r:=[e,2*g]) (t:=[b]) (by simp) _ _ <;>
    try (simp [mass,tot]; grind)
  exact .refl _

theorem middle (w : Data a b C d e f g h k) :
    Doom a b [f] h (b-f) C := by
  have core := deep w
  unfold Data at w
  apply branch (p:=g) core
  · apply pair (p:=1) (q:=b) _ <;> try grind
    apply pack3 (l:=[f,g]) (r:=[1]) (t:=[b]) (by simp) _ _ <;>
      try (simp [mass,tot]; grind)
    exact .refl _
  apply force (p:=h) (by grind)
  · apply pair (p:=1) (q:=b-h) _ <;> try grind
    apply pack3 (l:=[f,g]) (r:=[1]) (t:=[h,b-h]) (by simp) _ _ <;>
      try (simp [mass,tot]; grind)
    exact .cons f (.cons g (.swap _ _ _))
  apply single (p:=b) _ <;> try grind
  apply pack3 (l:=[f,g]) (r:=[h]) (t:=[b]) (by simp) _ _ <;>
    try (simp [mass,tot]; grind)
  exact .refl _

theorem rapid (w : Data a b C d e f g h k) :
    Doom a b [f] h b (C-f) := by
  unfold Data at w
  apply force (p:=h) (by grind)
  · apply pair (p:=1) (q:=b-h) _ <;> try grind
    apply pack3 (l:=[f]) (r:=[1]) (t:=[h,b-h]) (by simp) _ _ <;>
      try (simp [mass,tot]; grind)
    exact .cons f (.swap _ _ _)
  apply single (p:=b) _ <;> try grind
  apply pack3 (l:=[f]) (r:=[h]) (t:=[b]) (by simp) _ _ <;>
    try (simp [mass,tot]; grind)
  exact .refl _

theorem tree (w : Data a b C d e f g h k) :
    Doom a b [] h b C := branch (p:=f) (slow w) (middle w) (rapid w)

#print axioms tree
end Stretch.Trap
