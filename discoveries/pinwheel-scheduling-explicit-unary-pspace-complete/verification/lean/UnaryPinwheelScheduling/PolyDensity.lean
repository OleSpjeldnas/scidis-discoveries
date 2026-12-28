import UnaryPinwheelScheduling.PolyAxes
noncomputable section
open UnaryPinwheel
namespace PolyBridge.Free
open Win
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
instance instApp (c : PrescribedCalendar) : Fintype (App c) := by unfold App; infer_instance
instance instBlock (c : PrescribedCalendar) : Fintype (Block c) := by unfold Block; infer_instance
instance instPiece (c : PrescribedCalendar) : Fintype (Piece c) := by unfold Piece; infer_instance
instance instBAt {c : PrescribedCalendar} (x : Name c) : Fintype (BAt x) := by unfold BAt; infer_instance
instance instFAt {c : PrescribedCalendar} (x : Name c) : Fintype (FAt x) := by unfold FAt; infer_instance
instance instLine {c : PrescribedCalendar} {x : Name c} (z : Z c x) : Fintype (Line z) := by unfold Line; infer_instance
instance instHard (c : PrescribedCalendar) : Fintype (Hard c) := by unfold Hard; infer_instance
instance instAll (c : PrescribedCalendar) : Fintype (All c) := by unfold All; infer_instance

-- Counting argument adapted from the supplied ShortClockRigidity module.
lemma density {I : Type} [Fintype I] {w : ℕ} (b : I → ℕ) (hb : ∀ i, 1 ≤ b i) (p : I → ℤ)
    (lo : ∀ i, 0 ≤ p i) (hi : ∀ i, p i < b i)
    (full : ∀ t : ℤ, ∑ i, (if t % (b i:ℤ) = p i then (1:ℕ) else 0) = w) :
    ∑ i, (1:ℚ) / b i = w := by
  let z : ℤ := 0
  let J : ℕ := ∏ i : I, b i
  have hJ_pos : 1 ≤ J := Nat.pos_of_ne_zero fun h0 => by
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
    have := hb i; omega
  have hbdvd : ∀ i : I, b i ∣ J :=
    fun i => Finset.dvd_prod_of_mem b (Finset.mem_univ i)
  -- For each i, exactly J / b_i days in [z, z + J) have z' % b_i = phase i.
  have hcount_i : ∀ i : I,
      countPred (fun t : ℤ => t % (b i : ℤ) = p i) z J = J / b i := by
    intro i
    obtain ⟨q, hq⟩ := hbdvd i
    have hq_eq : J / b i = q := by
      rw [hq, Nat.mul_div_cancel_left q (hb i)]
    rw [hq_eq, hq, mul_comm (b i) q, countPred_mul]
    calc
      ∑ j ∈ Finset.range q, countPred (fun t : ℤ => t % (b i : ℤ) = p i)
          (z + j * b i) (b i)
          = ∑ _j ∈ Finset.range q, 1 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [countPred_eq_one_iff]
              let s := z + j * b i
              have hb_pos : (0 : ℤ) < b i := by have := hb i; omega
              let r := (p i - s) % (b i : ℤ)
              have hr_lo : 0 ≤ r := Int.emod_nonneg _ (by omega)
              have hr_hi : r < b i := Int.emod_lt_of_pos _ hb_pos
              refine ⟨r.toNat, ⟨by omega, ?_⟩, ?_⟩
              · change (s + ↑r.toNat) % (b i : ℤ) = p i
                have hreq : s + ↑r.toNat = s + r := by omega
                rw [hreq]
                have hmod : (s + (p i - s) % (b i : ℤ)) % (b i : ℤ) =
                    p i % (b i : ℤ) := by
                  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
                  simp
                rw [hmod, Int.emod_eq_of_lt (lo i) (hi i)]
              · intro a ⟨ha_lt, ha_P⟩
                change (s + ↑a) % (b i : ℤ) = p i at ha_P
                have h1 : (s + ↑a - s) % (b i : ℤ) = (p i - s) % (b i : ℤ) := by
                  rw [Int.sub_emod (s + ↑a) s, ha_P]
                  conv_rhs => rw [Int.sub_emod (p i) s]
                  rw [Int.emod_eq_of_lt (lo i) (hi i)]
                have h2 : (s + ↑a - s) % (b i : ℤ) = ↑a := by
                  have : s + ↑a - s = ↑a := by ring
                  rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
                rw [h2] at h1
                omega
      _ = q := by simp
  have hs : (∑ i, J / b i) = J*w := by
    simp_rw [← hcount_i,countPred]
    rw [Finset.sum_comm];simp [full]
  have he : (∑ i, ((J / b i : ℕ):ℚ)) = (J:ℚ) * w := by exact_mod_cast hs
  apply mul_left_cancel₀ (show (J:ℚ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hJ_pos)
  rw [Finset.mul_sum,←he]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨q,hq⟩ := hbdvd i
  have h : (b i:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hb i)
  rw [hq,Nat.mul_div_cancel_left q (hb i),Nat.cast_mul];field_simp

variable {c : PrescribedCalendar}
lemma blocked_uniq {i j : Block c} {t : ℤ} (h : (guide c).Due t i.val)
    (g : (guide c).Due t j.val) (he : name i = name j) : i = j :=
  Subtype.ext ((guide c).clash (fixed i) ((fixed j).trans (congrArg some he.symm)) h g)

lemma line_uniq {x : Name c} {z : Z c x} {t : ℤ} {l k : Line z}
    (h : patternAt z t l) (g : patternAt z t k) : l = k := by
  rcases l with i|b|⟨r,u⟩ <;> rcases k with j|a|⟨s,v⟩ <;> simp only [patternAt] at h g
  · rw [plus_inj (h.symm.trans g)]
  · exact (plus_ne _ _ (h.symm.trans g.1)).elim
  · exact (plus_ne _ _ (h.symm.trans g.1)).elim
  · exact (plus_ne _ _ (g.symm.trans h.1)).elim
  · rw [show b = a from Subtype.ext (blocked_uniq h.2 g.2 (b.2.trans a.2.symm))]
  · exact (no_mix v.val b.val g.2.2 h.2 (v.2.trans b.2.symm)).elim
  · exact (plus_ne _ _ (g.symm.trans h.1)).elim
  · exact (no_mix u.val a.val h.2.2 g.2 (u.2.trans a.2.symm)).elim
  · rw [plus_inj (h.2.1.symm.trans g.2.1),
      show u = v from Subtype.ext (piece_inj h.2.2 g.2.2 (u.2.trans v.2.symm))]

lemma hard_uniq {i j : Hard c} {t : ℤ} (h : live t (.inr i)) (g : live t (.inr j))
    (he : i.1 = j.1) : i = j := by
  obtain ⟨x,z,l⟩ := i;obtain ⟨y,w,k⟩ := j
  change x = y at he;subst y
  have hz : z = w := h.1.symm.trans g.1
  subst w;rw [line_uniq h.2 g.2]

lemma hard_on {i : Hard c} {t : ℤ} (h : live t (.inr i)) (ht : (XY c:ℤ) ∣ t) :
    ∃ b : Block c, (guide c).Due (logical c t) b.val ∧ name b = i.1 := by
  obtain ⟨x,z,l⟩ := i
  have ha := (first_iff (ap z) t).2 ((Int.natCast_dvd_natCast.mpr (axis_dvd z)).trans ht)
  have ho := (first_iff (op z) t).2 ((Int.natCast_dvd_natCast.mpr
    (show other z ∣ XY c by rw [← axes z];exact dvd_mul_left ..)).trans ht)
  rcases l with j|b|⟨s,u⟩
  · exact (plus_ne _ _ (h.2.symm.trans ha)).elim
  · exact ⟨b.val,h.2.2,b.2⟩
  · exact (plus_ne _ _ (h.2.2.1.symm.trans ho)).elim

lemma load (t : ℤ) (x : Name c) :
    (∃ i : Hard c, live t (.inr i) ∧ i.1 = x) ∨
    (∃ j : App c, live t (.inl j) ∧ (guide c).atC j.val (logical c t) = x) := by
  let z := res (pp c x).pos t
  rcases split_fin (ap z) (res (ap z) t) with ha|⟨i,hi⟩
  · rcases partition x (logical c t) with ⟨b,h,g⟩|⟨u,h,g⟩
    · exact .inl ⟨⟨x,z,.inr (.inl ⟨b,g⟩)⟩,⟨rfl,ha,h⟩,rfl⟩
    rcases split_fin (op z) (res (op z) t) with ho|⟨i,hi⟩
    · have hd : (XY c:ℤ) ∣ t := by
        rw [←axes z,Int.natCast_dvd]
        exact (ac z).mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp ((first_iff _ _).1 ha))
          (Int.natCast_dvd.mp ((first_iff _ _).1 ho))
      exact .inr ⟨u.1,⟨hd,(hit h).1⟩,(hit h).2.2.trans g⟩
    exact .inl ⟨⟨x,z,.inr (.inr (i,⟨u,g⟩))⟩,⟨rfl,ha,hi,h⟩,rfl⟩
  · exact .inl ⟨⟨x,z,.inl i⟩,⟨rfl,hi⟩,rfl⟩

variable {p : Name c → ℕ} (R : (daily c).Run p)
def put : All c → ℤ → Name c
  | .inl j,t => R.atC j.val (logical c t)
  | .inr i,_ => i.1
def Matches := ∀ j t, R.Due t j ↔ (guide c).Due t j

lemma disjoint {j : App c} {i : Hard c} {t : ℤ}
    (hr : Matches R) (h : live t (.inl j)) (g : live t (.inr i)) :
    R.atC j.val (logical c t) ≠ i.1 := by
  obtain ⟨b,hb,he⟩ := hard_on g h.1
  intro hx
  have hn := R.inj _ _ _ ((hr _ _).2 h.2) ((hr _ _).2 hb)
    (hx.trans (he.symm.trans (R.fixed _ _ (fixed b) _).symm))
  cases (j.2.symm.trans ((congrArg (daily c).fixed hn).trans (fixed b)))

lemma put_inj (hr : Matches R) (t : ℤ) {i j : All c} (h : live t i) (g : live t j)
    (he : put R i t = put R j t) : i = j := by
  rcases i with a|b <;> rcases j with d|e
  · exact congrArg Sum.inl (Subtype.ext (R.inj _ _ _ ((hr _ _).2 h.2) ((hr _ _).2 g.2) he))
  · exact (disjoint R hr h g he).elim
  · exact (disjoint R hr g h he.symm).elim
  · exact congrArg Sum.inr (hard_uniq h g he)

lemma fill_count (c : PrescribedCalendar) (t : ℤ) :
    ∑ i : All c, (if t % (span i:ℤ) = ph i % (span i:ℤ) then (1:ℕ) else 0) = W c := by
  rw [← Finset.card_filter]
  let A := Finset.univ.filter (fun i : All c => t % (span i:ℤ) = ph i % (span i:ℤ))
  let f := fun i => put (guide c) i t
  have hi : Set.InjOn f A := fun i a j b he => put_inj _ (fun _ _ => Iff.rfl) t
    ((live_iff _ _).1 (Finset.mem_filter.mp a).2) ((live_iff _ _).1 (Finset.mem_filter.mp b).2) he
  have he : A.image f = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rcases load t x with ⟨i,h,g⟩|⟨j,h,g⟩
    · exact Finset.mem_image.mpr ⟨.inr i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (live_iff _ _).2 h⟩,g⟩
    · exact Finset.mem_image.mpr ⟨.inl j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (live_iff _ _).2 h⟩,g⟩
  exact (Finset.card_image_of_injOn hi).symm.trans ((congrArg Finset.card he).trans
    (Finset.card_univ.trans (Fintype.card_fin _)))

lemma rate (c : PrescribedCalendar) : ∑ j : All c, (1:ℚ) / span j = W c :=
  density span span_pos (fun j => ph j % (span j:ℤ))
    (fun j => Int.emod_nonneg _ (by have := span_pos j;omega))
    (fun j => Int.emod_lt_of_pos _ (by have := span_pos j;omega)) (fill_count c)

set_option maxHeartbeats 4000000 in
def enum (c : PrescribedCalendar) := (Canon.rank (All c)).symm
def ordinary (c : PrescribedCalendar) : OrdinaryDaily where
  w := W c
  hw := by unfold W;omega
  m := Fintype.card (All c)
  b := fun i => span (enum c i)
  d := fun i => delta (enum c i)
  hb := fun _ => span_pos _
  hd := fun _ => delta_lt _
  hsat := (Fintype.sum_equiv (enum c) _ (fun j => (1:ℚ)/span j) (fun _ => rfl)).trans (rate c)
end PolyBridge.Free
#print axioms PolyBridge.Free.rate
#print axioms PolyBridge.Free.ordinary
