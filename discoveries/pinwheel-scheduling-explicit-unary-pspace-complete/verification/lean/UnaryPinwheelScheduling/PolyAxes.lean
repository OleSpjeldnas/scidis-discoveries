import UnaryPinwheelScheduling.PolyPieces
noncomputable section
open UnaryPinwheel
namespace PolyBridge.Free
open Win
open scoped Classical
set_option maxHeartbeats 800000
variable (c : PrescribedCalendar)

def cap := Finset.univ.sup (daily c).b + Finset.univ.sup (stride (c:=c))
def X := primesAfter (cap c) 0
def Y := primesAfter (cap c) 1
def P (x : Name c) := primesAfter (cap c) (x.val+2)
def XY := X c * Y c
lemma xp : (X c).Prime := ((primesAfter_spec _).2 _).2
lemma yp : (Y c).Prime := ((primesAfter_spec _).2 _).2
lemma pp (x : Name c) : (P c x).Prime := ((primesAfter_spec _).2 _).2
lemma xy : X c < Y c := (primesAfter_spec _).1 (show 0 < 1 by decide)
lemma yp_lt (x : Name c) : Y c < P c x :=
  (primesAfter_spec _).1 (show 1 < x.val+2 by omega)
lemma cap_lt : cap c < X c := ((primesAfter_spec _).2 _).1
lemma xpyp : (X c).Coprime (Y c) := cop_lt (yp c) (xp c).pos (xy c) |>.symm
lemma bigpos : 0 < XY c := Nat.mul_pos (xp c).pos (yp c).pos
lemma cap_b (j : Job c) : (daily c).b j ≤ cap c :=
  le_trans (Finset.le_sup (f:=(daily c).b) (Finset.mem_univ j)) (Nat.le_add_right ..)
lemma cap_f (u : Piece c) : period u ≤ cap c :=
  le_trans (Finset.le_sup (f:=stride (c:=c)) (Finset.mem_univ u.2.1)) (Nat.le_add_left ..)
lemma cop_small {m : ℕ} (hm : 0 < m) (h : m ≤ cap c) : (XY c).Coprime m :=
  (cop_lt (xp c) hm (h.trans_lt (cap_lt c))).mul_left
    (cop_lt (yp c) hm (h.trans_lt ((cap_lt c).trans (xy c))))

def Lcm := ∏ m ∈ Finset.Icc 1 (cap c), m
lemma lpos : 0 < Lcm c := Nat.pos_of_ne_zero (by
  intro h
  obtain ⟨m,hm,he⟩ := Finset.prod_eq_zero_iff.mp h
  have := (Finset.mem_Icc.mp hm).1;omega)
lemma lc : (XY c).Coprime (Lcm c) := by
  have aux (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 (cap c)) : (XY c).Coprime (∏ m ∈ s,m) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      obtain ⟨hp,hb⟩ := Finset.mem_Icc.mp (hs (Finset.mem_insert_self ..))
      exact (cop_small c hp hb).mul_right (ih ((Finset.subset_insert ..).trans hs))
  exact aux _ (Finset.Subset.refl _)

def logical (t : ℤ) : ℤ :=
  if (XY c:ℤ) ∣ t then t / XY c else
    (crt_two_int (bigpos c) (lpos c) (lc c) 0 t).choose / XY c
lemma logical_mul (k : ℤ) : logical c (XY c*k) = k := by
  have h : (XY c:ℤ) ≠ 0 := by exact_mod_cast (bigpos c).ne'
  rw [logical,ite_eq_left (dvd_mul_right ..),Int.mul_ediv_cancel_left _ h]
lemma logical_mod {m : ℕ} (hm : 0 < m) (h : m ≤ cap c) (t r : ℤ) :
    t ≡ XY c*r [ZMOD (m:ℤ)] ↔ logical c t ≡ r [ZMOD (m:ℤ)] := by
  have h0 : (XY c:ℤ)*logical c t ≡ t [ZMOD (m:ℤ)] := by
    rw [logical];split
    · rename_i hd;rw [Int.mul_ediv_cancel' hd]
    obtain ⟨hz,ht⟩ := (crt_two_int (bigpos c) (lpos c) (lc c) 0 t).choose_spec
    have hh : (XY c:ℤ) ∣ (crt_two_int (bigpos c) (lpos c) (lc c) 0 t).choose := by
      simpa using Int.modEq_iff_dvd.mp (Int.ModEq.symm hz)
    have hd : m ∣ Lcm c := Finset.dvd_prod_of_mem (fun x => x) (Finset.mem_Icc.mpr ⟨hm,h⟩)
    rw [Int.mul_ediv_cancel' hh];exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hd) ht
  constructor
  · intro ht
    have hd := Int.modEq_iff_dvd.mp (h0.trans ht)
    rw [← mul_sub,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hd
    exact Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr ((cop_small c hm h).symm.dvd_of_dvd_mul_left hd))
  · exact fun hd => h0.symm.trans (hd.mul_left _)

abbrev Z (x : Name c) := Fin (P c x)
variable {c}
def axis {x : Name c} (z : Z c x) := if z.val = 0 then X c else Y c
def other {x : Name c} (z : Z c x) := if z.val = 0 then Y c else X c
lemma axes {x : Name c} (z : Z c x) : axis z * other z = XY c := by
  unfold axis other XY;split <;> first | rfl | exact mul_comm ..
lemma ap {x : Name c} (z : Z c x) : 0 < axis z := by
  unfold axis;split <;> first | exact (xp c).pos | exact (yp c).pos
lemma op {x : Name c} (z : Z c x) : 0 < other z := by
  unfold other;split <;> first | exact (xp c).pos | exact (yp c).pos
lemma ac {x : Name c} (z : Z c x) : (axis z).Coprime (other z) := by
  unfold axis other;split <;> first | exact xpyp _ | exact (xpyp _).symm
lemma pc (x : Name c) : (P c x).Coprime (XY c) :=
  (cop_lt (pp c x) (xp c).pos ((xy c).trans (yp_lt c x))).mul_right
    (cop_lt (pp c x) (yp c).pos (yp_lt c x))
lemma axis_dvd {x : Name c} (z : Z c x) : axis z ∣ XY c := ⟨_,(axes z).symm⟩

abbrev BAt (x : Name c) := {j : Block c // name j = x}
abbrev FAt (x : Name c) := {u : Piece c // col u = x}
abbrev Line {x : Name c} (z : Z c x) :=
  Fin (axis z - 1) ⊕ BAt x ⊕ (Fin (other z - 1) × FAt x)
abbrev Hard (c : PrescribedCalendar) := Σ x : Name c, Σ z : Z c x, Line z
abbrev All (c : PrescribedCalendar) := App c ⊕ Hard c

def len {x : Name c} {z : Z c x} : Line z → ℕ
  | .inl _ => P c x * axis z
  | .inr (.inl j) => P c x * axis z * (daily c).b j.val.val
  | .inr (.inr (_,u)) => P c x * XY c * period u.val
def span : All c → ℕ
  | .inl j => XY c * (daily c).b j.val
  | .inr ⟨_,z,l⟩ => len (z:=z) l
def delta : All c → ℕ
  | .inl j => (daily c).d j.val
  | .inr _ => 0
lemma span_pos (j : All c) : 0 < span j := by
  rcases j with j|⟨x,z,i|b|⟨r,u⟩⟩
  · exact Nat.mul_pos (bigpos c) ((daily c).hb j.val)
  · exact Nat.mul_pos (pp c x).pos (ap z)
  · exact Nat.mul_pos (Nat.mul_pos (pp c x).pos (ap z)) ((daily c).hb _)
  · exact Nat.mul_pos (Nat.mul_pos (pp c x).pos (bigpos c)) (stride_pos _)
lemma delta_lt (j : All c) : delta j < W c := by
  cases j with
  | inl j => exact (Win.app j.2).2.trans_lt (by unfold W;omega)
  | inr j => exact (show 0 < W c by unfold W;omega)

def plus {m : ℕ} (i : Fin (m-1)) : Fin m := ⟨i.val+1,by omega⟩
def first {m : ℕ} (h : 0 < m) : Fin m := ⟨0,h⟩
lemma plus_ne {m : ℕ} (h : 0 < m) (i : Fin (m-1)) : plus i ≠ first h := by
  intro he;have := congrArg Fin.val he;simp [plus,first] at this
lemma plus_inj {m : ℕ} : Function.Injective (plus (m:=m)) := by
  intro i j h;exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
lemma split_fin {m : ℕ} (h : 0 < m) (v : Fin m) :
    v = first h ∨ ∃ i : Fin (m-1), v = plus i := by
  by_cases he : v.val = 0
  · exact .inl (Fin.ext he)
  · exact .inr ⟨⟨v.val-1,by omega⟩,Fin.ext (by simp only [plus];omega)⟩
lemma first_iff {m : ℕ} (h : 0 < m) (t : ℤ) :
    res h t = first h ↔ (m:ℤ) ∣ t := by
  rw [← res_fin h (first h),res_eq,Int.modEq_iff_dvd];simp [first]

def patternAt {x : Name c} (z : Z c x) (t : ℤ) : Line z → Prop
  | .inl i => res (ap z) t = plus i
  | .inr (.inl j) => res (ap z) t = first (ap z) ∧ (guide c).Due (logical c t) j.val.val
  | .inr (.inr (i,u)) => res (ap z) t = first (ap z) ∧ res (op z) t = plus i ∧
      active u.val (logical c t)
def live (t : ℤ) : All c → Prop
  | .inl j => (XY c:ℤ) ∣ t ∧ (guide c).Due (logical c t) j.val
  | .inr ⟨x,z,l⟩ => res (pp c x).pos t = z ∧ patternAt z t l

lemma two {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b)
    (i : Fin a) (j : Fin b) :
    ∃ s : ℤ, ∀ t : ℤ, t ≡ s [ZMOD ((a*b:ℕ):ℤ)] ↔ res ha t = i ∧ res hb t = j := by
  obtain ⟨s,u,v⟩ := crt_two_int ha hb h i.val j.val
  have a' := ((res_eq ha).2 u).trans (res_fin ..)
  have b' := ((res_eq hb).2 v).trans (res_fin ..)
  exact ⟨s,fun t => by rw [mod_prod h,←res_eq ha,←res_eq hb,a',b']⟩

lemma attach {a b : ℕ} {R : ℤ → Prop} (ha : 0 < a) (hb : 0 < b)
    (h : a.Coprime b) (hs : b ≤ cap c)
    (hr : ∃ u : ℤ, ∀ t : ℤ, t ≡ u [ZMOD (a:ℤ)] ↔ R t) (r : ℤ) :
    ∃ s : ℤ, ∀ t : ℤ, t ≡ s [ZMOD ((a*b:ℕ):ℤ)] ↔ R t ∧ logical c t ≡ r [ZMOD (b:ℤ)] := by
  obtain ⟨u,hu⟩ := hr
  obtain ⟨s,h1,h2⟩ := crt_two_int ha hb h u (XY c*r)
  refine ⟨s,fun t => ?_⟩
  rw [mod_prod h,←hu,← logical_mod c hb hs]
  exact and_congr ⟨fun g => g.trans h1,fun g => g.trans (Int.ModEq.symm h1)⟩
    ⟨fun g => g.trans h2,fun g => g.trans (Int.ModEq.symm h2)⟩

lemma priv_small (x : Name c) {m : ℕ} (hm : 0 < m) (hs : m ≤ cap c) :
    (P c x).Coprime m := cop_lt (pp c x) hm
      (hs.trans_lt (((cap_lt c).trans (xy c)).trans (yp_lt c x)))

lemma realize (j : All c) :
    ∃ s : ℤ, ∀ t : ℤ, t ≡ s [ZMOD (span j:ℤ)] ↔ live t j := by
  rcases j with j|⟨x,z,l⟩
  · exact attach (R:=fun t => (XY c:ℤ) ∣ t) (bigpos c) ((daily c).hb j.val)
      (cop_small c ((daily c).hb j.val) (cap_b c _)) (cap_b c _)
      ⟨0,fun t => by rw [Int.modEq_iff_dvd];simp⟩ ((guide c).ph j.val)
  have hc := Nat.Coprime.of_dvd_right (axis_dvd z) (pc x)
  rcases l with i|b|⟨i,u⟩
  · exact two (pp c x).pos (ap z) hc z (plus i)
  · have hb := (daily c).hb b.val.val
    have hs := cap_b c b.val.val
    obtain ⟨s,h⟩ := attach (c:=c) (Nat.mul_pos (pp c x).pos (ap z)) hb
      ((priv_small x hb hs).mul_left (Nat.Coprime.of_dvd_left (axis_dvd z) (cop_small c hb hs)))
      hs (two (pp c x).pos (ap z) hc z (first (ap z))) ((guide c).ph b.val.val)
    exact ⟨s,fun t => (h t).trans and_assoc⟩
  · have hb : 0 < period u.val := stride_pos _
    have hs := cap_f c u.val
    obtain ⟨v,hv⟩ := two (ap z) (op z) (ac z) (first (ap z)) (plus i)
    rw [axes z] at hv
    obtain ⟨w,hw⟩ := two (pp c x).pos (bigpos c) (pc x) z (res (bigpos c) v)
    have hw' (t : ℤ) : t ≡ w [ZMOD ((P c x*XY c:ℕ):ℤ)] ↔
        res (pp c x).pos t = z ∧ res (ap z) t = first (ap z) ∧ res (op z) t = plus i := by
      rw [hw,res_eq (bigpos c),hv]
    obtain ⟨s,h⟩ := attach (c:=c) (Nat.mul_pos (pp c x).pos (bigpos c)) hb
      ((priv_small x hb hs).mul_left (cop_small c hb hs)) hs ⟨w,hw'⟩ (residue u.val)
    exact ⟨s,fun t => (h t).trans (by simp only [and_assoc,live,patternAt,active])⟩

def ph (j : All c) := (realize j).choose
lemma live_iff (t : ℤ) (j : All c) : t ≡ ph j [ZMOD (span j:ℤ)] ↔ live t j :=
  (realize j).choose_spec t
end PolyBridge.Free
#print axioms PolyBridge.Free.realize
