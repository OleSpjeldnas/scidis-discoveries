/- Sharp threshold analysis for the local payment inequality. The second witness need not turn the bit on
   precisely at the bottom of the interval. Only local data are modeled.
   There is no assertion of a realizable cutoff, refusal or lower bound. -/
import Limit
open Lean.Grind Std Window.Limit
set_option maxHeartbeats 2000000
set_option autoImplicit false
namespace Review
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K]
variable {a g R : K}

/-- A unit bin gets a first cheap-key job in the window, then one ordinary
    job. Both are charged and the bin has full price, a positive deficit
    and no room strictly above the ordinary job. -/
def Trapped (a g R : K) : Prop :=
  ∃ t y z : K, 0 < t ∧ t < y ∧ t < z ∧ t < a ∧ g ≤ y ∧ y ≤ R-1 ∧ y ≤ a ∧
    y+z ≤ R ∧ R-(y+z) < 1 ∧ R-(y+z) = z ∧ plate a t 1 = 1 ∧
    plate a t y + plate a t z < 1

theorem low (ha : 1 ≤ 2*a) (hg : 0 < g) (win : g+a ≤ R-1) (lt : R < 2)
    (short : (2*a-1)*g < 2-R) : Trapped a g R := by
  have pa : 0 < a := by grind
  have pg := OrderedRing.mul_pos pa hg
  have small : a*g < g := by
    have := OrderedRing.mul_lt_mul_of_pos_right (show a < 1 by grind) hg
    grind
  let z := (R-g)/2
  have hz : 2*z = R-g := by unfold z; grind
  have cz : plate a (a*g) z ≤ z := by unfold plate; grind
  have cg : plate a (a*g) g = a*g := by unfold plate; grind
  have c1 : plate a (a*g) 1 = 1 := by unfold plate; grind
  exact ⟨a*g,g,z,by grind⟩

theorem fixed (hg : 0 < g) (win : g+(4:K)/5 ≤ R-1) (lt : 40*R < 77) :
    Trapped ((4:K)/5) g R := by
  apply low (by grind) hg win (by grind)
  grind

/-- With arbitrary a and g the local obstruction extends to all R below
    3(1+sqrt(17))/8. The second example has both jobs exactly at t/a. -/
theorem two_cases (ha : 1 ≤ 2*a) (hg : 0 < g) (win : g+a ≤ R-1) (lt : R < 2)
    (below : 4*R*R < 3*R+9) : Trapped a g R := by
  by_cases short : (2*a-1)*g < 2-R
  · exact low ha hg win lt short
  have m := OrderedRing.mul_le_mul_of_nonneg_left (show g ≤ R-1-a by grind)
    (show 0 ≤ 2*a-1 by grind)
  have condition : 1 ≤ 2*a*R-2*a*a-a := by grind
  let v := R/3
  have triple : 3*v = R := by unfold v; grind
  have square : 4*v*v-v < 1 := by unfold v; grind
  have pos : 0 < (a-v)*(4*v-1-2*a) := by
    have := congrArg (fun r => a*r) triple
    grind
  have left : v < a := by
    by_cases h : v < a
    · exact h
    have := OrderedRing.mul_nonneg (show 0 ≤ v-a by grind) (show 0 ≤ 4*v-1-2*a by grind)
    grind
  have right : 2*a < 4*v-1 := by
    by_cases h : 2*a < 4*v-1
    · exact h
    have := OrderedRing.mul_nonneg (show 0 ≤ a-v by grind) (show 0 ≤ 2*a-4*v+1 by grind)
    grind
  have pv : 0 < v := by grind
  have pa : 0 < a := by grind
  have av := OrderedRing.mul_pos pa pv
  have sm : a*v < v := by
    have := OrderedRing.mul_lt_mul_of_pos_right (show a < 1 by grind) pv
    grind
  have charge : 2*(a*v) < 1 := by
    have := OrderedRing.mul_lt_mul_of_pos_right right pv
    grind
  have cp : plate a (a*v) v = a*v := by unfold plate; grind
  have c1 : plate a (a*v) 1 = 1 := by unfold plate; grind
  exact ⟨a*v,v,v,by grind⟩

/-- Converse for the local inequality only, normalized to s=1.
    These two constraints suffice even for the full R times deficit. -/
theorem local_gap (ha : 1 ≤ 2*a) (lt : R < 2)
    (one : 2-R ≤ (2*a-1)*g) (two : 3 ≤ 2*a*R)
    {t z v q : K} (ht : 0 ≤ t) (hz : t < z) (size : g ≤ v)
    (rest : a*v ≤ q) (other : t ≤ q) (under : plate a t z+q < 1) :
    z + R*(1 - (plate a t z + q)) ≤ R-(z+v) := by
  by_cases cheap : a*z ≤ t
  · have eq : plate a t z = t := by unfold plate; grind
    have h := OrderedRing.mul_le_mul_of_nonneg_right two (show 0 ≤ t+q by grind)
    by_cases suff : 2*z+v ≤ R*(t+q)
    · grind
    have := OrderedRing.mul_lt_mul_of_pos_left (show R*(t+q) < 2*z+v by grind)
      (show 0 < a by grind)
    grind
  · have eq : plate a t z = z := by unfold plate; grind
    have h := OrderedRing.mul_le_mul_of_nonneg_left size (show 0 ≤ 2*a-1 by grind)
    have := OrderedRing.mul_lt_mul_of_pos_left (show z+q < 1 by grind)
      (show 0 < 2-R by grind)
    grind

omit [DecidableLE K] in
/-- v=(1+sqrt(17))/8 over the reals. These are the two exact local
    equalities, together with admissibility of the window. -/
theorem endpoint {v : K} (root : 4*v*v = v+1) (lo : 1 < 2*v) (hi : 3*v < 2) :
    let a := 2*v-1/2
    let g := v-1/2
    let R := 3*v
    1 ≤ 2*a ∧ 0 < g ∧ g+a = R-1 ∧ R < 2 ∧
      2-R = (2*a-1)*g ∧ 3 = 2*a*R := by
  dsimp
  grind


/-- Normalized hypotheses of the local payment step. -/
def Pays (a g R h : K) : Prop :=
  ∀ t z v q : K, 0 ≤ t → t < z → g ≤ v → a*v ≤ q → t ≤ q →
    plate a t z + q < 1 → z+h*(1-(plate a t z+q)) ≤ R-(z+v)

theorem no_margin (small : a < 1) (trap : Trapped a g R) {h : K} (ph : 0 < h) : ¬Pays a g R h := by
  obtain ⟨t,y,z,pt,ty,tz,_,gy,_,_,_,_,eq,_,under⟩ := trap
  intro good
  have yp : a*y ≤ plate a t y := by
    have := OrderedRing.mul_le_mul_of_nonneg_right (show a ≤ 1 by grind) (show 0 ≤ y by grind)
    unfold plate; grind
  have tq : t ≤ plate a t y := by unfold plate; grind
  have cost := good t z y (plate a t y) (by grind) tz gy yp tq (by grind)
  have pos := OrderedRing.mul_pos ph (show 0 < 1-(plate a t z+plate a t y) by grind)
  grind

theorem at_endpoint {v : K} (root : 4*v*v = v+1) (lo : 1 < 2*v) (hi : 3*v < 2) :
    Pays (2*v-1/2) (v-1/2) (3*v) (3*v) := by
  obtain ⟨ha,_,_,lt,one,two⟩ := endpoint root lo hi
  exact fun _ _ _ _ => local_gap ha lt (g:=v-1/2) (by grind) (by grind)

#print axioms fixed
#print axioms two_cases
#print axioms local_gap
#print axioms no_margin
#print axioms at_endpoint
end Review
