import UnaryPinwheelScheduling.Polynomial
import UnaryPinwheelScheduling.PolyReverse

open UnaryPinwheel
noncomputable section
namespace PolyBridge
open Win Cal Free
open scoped Classical
set_option maxHeartbeats 900000
def size (c : PrescribedCalendar) := c.M + c.rowSize + c.width

def qMax (c : PrescribedCalendar) := limit (bound c + 1 + Fintype.card (L c))
def qMaxW (c : PrescribedCalendar) := limit (T c + 1 + Fintype.card (Links c))
def oldMax (c : PrescribedCalendar) := 2*c.M + 2*c.M*qMax c
def guardMax (c : PrescribedCalendar) := U c * T c * qMaxW c
def joint (c : PrescribedCalendar) := U c * oldMax c + U c + guardMax c
def lastPrime (c : PrescribedCalendar) := limit (cap c + 1 + (W c+2))

section
variable (c : PrescribedCalendar)
lemma q_le (l : L c) : q c l ≤ qMax c :=
  (prime_bound ..).trans <| limit_mono (Nat.add_le_add_left (Canon.rank _ l).isLt.le _)
lemma qW_le (l : Links c) : qW c l ≤ qMaxW c :=
  (prime_bound ..).trans <| limit_mono (Nat.add_le_add_left (Canon.rank _ l).isLt.le _)
lemma old_le (j : O c) : (oldF c).b j ≤ oldMax c := by
  rcases j with j|⟨l,b⟩
  · exact (Nat.le_of_dvd (board c).hm ((board c).div j)).trans (Nat.le_add_right (2*c.M) _)
  · exact (Nat.mul_le_mul_left (2*c.M) (q_le c l)).trans (Nat.le_add_left ..)
lemma th_le : th c ≤ U c + oldMax c :=
  Nat.add_le_add_left (Finset.sup_le fun j _ => old_le c j) _
lemma cap_le : cap c ≤ joint c + joint c := by
  have a : U c * oldMax c ≤ joint c :=
    (Nat.le_add_right _ (U c)).trans (Nat.le_add_right ..)
  have b : U c ≤ joint c :=
    (Nat.le_add_left _ (U c * oldMax c)).trans (Nat.le_add_right ..)
  have d (l : Links c) : U c * T c * qW c l ≤ joint c :=
    (Nat.mul_le_mul_left _ (qW_le c l)).trans (Nat.le_add_left ..)
  apply Nat.add_le_add
  · apply Finset.sup_le
    rintro ((j|i)|(x|⟨l,y⟩)) _
    · exact (Nat.mul_le_mul_left _ (old_le c j)).trans a
    · exact b
    · exact b
    · exact d l
  · apply Finset.sup_le
    rintro (_|(l|l)) _
    · exact (Nat.mul_le_mul_left _ (Nat.le_add_right (2*c.M) _)).trans a
    · exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left (2*c.M) (q_le c l)).trans
        (Nat.le_add_left ..))).trans a
    · exact d l

lemma span_le (j : All c) :
    span j ≤ lastPrime c * (lastPrime c * lastPrime c) * (cap c + 1) := by
  have hp (x : Name c) : P c x ≤ lastPrime c :=
    (prime_bound ..).trans (limit_mono (Nat.add_le_add_left (Nat.add_le_add_right x.isLt.le 2) _))
  have hy : Y c ≤ lastPrime c :=
    (prime_bound ..).trans (limit_mono (Nat.add_le_add_left (by omega : 1 ≤ W c+2) _))
  have hxy : XY c ≤ lastPrime c * lastPrime c :=
    Nat.mul_le_mul ((xy c).le.trans hy) hy
  have ha {x : Name c} (z : Z c x) : axis z ≤ lastPrime c * lastPrime c :=
    (Nat.le_of_dvd (bigpos c) (axis_dvd z)).trans hxy
  have pos : 0 < lastPrime c := (yp c).pos.trans_le hy
  rcases j with j|⟨x,z,i|b|⟨r,u⟩⟩
  · exact Nat.mul_le_mul (hxy.trans (Nat.le_mul_of_pos_left _ pos))
      (Nat.le_succ_of_le (cap_b c j.val))
  · exact (Nat.mul_le_mul (hp x) (ha z)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · exact Nat.mul_le_mul (Nat.mul_le_mul (hp x) (ha z))
      (Nat.le_succ_of_le (cap_b c b.val.val))
  · exact Nat.mul_le_mul (Nat.mul_le_mul (hp x) hxy) (Nat.le_succ_of_le (cap_f c u.val))
end

structure DomainBounds : Prop where
  names : Small size W
  layers : Small size U
  oldLinks : Small size (fun c => Fintype.card (L c))
  newLinks : Small size (fun c => Fintype.card (Links c))
  oldPrimes : Small size qMax
  auxPrime : Small size T
  newPrimes : Small size qMaxW
  strideBound : Small size cap
  finalPrimes : Small size lastPrime
  spanBound : Small size (fun c => peak (ordinary c))

theorem domains : DomainBounds := by
  have m : Small size (fun c => c.M) := (Small.self size).mono (by intro c; unfold size;omega)
  have r : Small size (fun c => c.rowSize) := (Small.self size).mono (by intro c;unfold size;omega)
  have w : Small size (fun c => c.width) := (Small.self size).mono (by intro c;unfold size;omega)
  have a := Small.const (s:=size) 1
  have b := Small.const (s:=size) 2
  have d : Small size D := w.add a
  have h : Small size high := (((b.mul d).add (m.mul d)).add d).add a
  have nc : Small size n := by
    apply ((h.add a).add (m.mul (r.add a))).mono
    intro c
    simp [n,C,I,A]
  have lc : Small size (fun c => Fintype.card (L c)) := by
    apply (m.mul ((r.add a).add a)).mono
    intro c
    simp [L,G,A,I]
  have q0 : Small size qMax := ((((nc.add b).add (b.mul m)).add a).add lc).lim
  have o : Small size oldMax := (b.mul m).add ((b.mul m).mul q0)
  have u : Small size U := nc.add b
  have t : Small size T := by
    have ht : Small size th := (u.add o).mono th_le
    exact ((ht.add a).add (Small.const 0)).lim.mono (fun c => prime_bound (th c) 0)
  have links : Small size (fun c => Fintype.card (Links c)) := by
    apply ((nc.add a).mul t).mono
    intro c
    unfold Links Index Subr K
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have qw : Small size qMaxW := ((t.add a).add links).lim
  have j : Small size joint := ((u.mul o).add u).add ((u.mul t).mul qw)
  have f : Small size cap := (j.add j).mono cap_le
  have width : Small size W := (b.mul nc).add a
  have p : Small size lastPrime := ((f.add a).add (width.add b)).lim
  refine ⟨width,u,lc,links,q0,t,qw,f,p,?_⟩
  exact ((p.mul (p.mul p)).mul (f.add a)).mono fun c =>
    Finset.sup_le fun i _ => span_le c (enum c i)

theorem word_bound : Small size (fun c => (word c).length) :=
  small_word ordinary domains.names domains.spanBound
end PolyBridge
#print axioms PolyBridge.word_bound
