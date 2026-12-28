import UnaryPinwheelScheduling.PolyCut
noncomputable section
namespace PolyBridge.Free.Recovery
open UnaryPinwheel Win Solid
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {c : PrescribedCalendar} (R : Recovery c)

lemma exists_coloring : ∃ f, R.coloring f := by
  have h (x : Name c) : ∃ r, ∀ t, R.clear x t → tint c t = r := by
    by_cases g : ∃ t, R.clear x t
    · obtain ⟨s,hs⟩ := g
      exact ⟨_,fun _ ht => R.oneHue ht hs⟩
    · exact ⟨first (bigpos c),fun t ht => (g ⟨t,ht⟩).elim⟩
  exact Classical.axiomOfChoice h

lemma app_color {f : Name c → Hue c} (hf : R.coloring f) (j : App c) (x : Name c) :
    R.tintApp j = f x := by
  let t := R.S.phase (.inl j)
  have h := R.capacity t
  have ha : 0 < Fintype.card {i // R.S.apps t i} :=
    Fintype.card_pos_iff.mpr ⟨⟨j,Int.ModEq.refl _⟩⟩
  obtain ⟨⟨y,hy⟩⟩ := Fintype.card_pos_iff.mp (ha.trans_le h)
  exact (hf y t hy).trans ((R.constant hf y).trans (R.constant hf x).symm)

def a0 (c : PrescribedCalendar) : App c :=
  ⟨Win.new c ⟨0,by have := kp c;omega⟩,rfl⟩
def hue := R.tintApp (a0 c)
lemma common_app (j : App c) : R.tintApp j = R.hue := by
  obtain ⟨f,hf⟩ := R.exists_coloring
  exact (R.app_color hf j (mid c)).trans (R.app_color hf (a0 c) (mid c)).symm

theorem all_admissible (x : Name c) : R.admissible x R.hue := by
  obtain ⟨f,hf⟩ := R.exists_coloring
  by_contra hn
  have hg : ∀ s, ¬ R.clear x s := fun s h =>
    hn ⟨s,h,(hf x s h).trans (R.app_color hf (a0 c) x).symm⟩
  have many : 2 ≤ XY c := (xp c).two_le.trans (Nat.le_mul_of_pos_right _ (yp c).pos)
  obtain ⟨r,hr⟩ : ∃ r : Hue c, R.hue ≠ r := by
    by_cases h : R.hue.val = 0
    · exact ⟨⟨1,by omega⟩,fun e => by have : R.hue.val = 1 := congrArg Fin.val e;omega⟩
    · exact ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e)⟩
  let g := Function.update f x r
  have hh : R.coloring g := by
    intro y t hy
    have h : y ≠ x := fun e => hg t (e ▸ hy)
    rw [show g y = f y from Function.update_of_ne h _ _]
    exact hf y t hy
  exact hr ((R.app_color hh (a0 c) x).trans (Function.update_self ..))

lemma common_coloring : R.coloring (fun _ => R.hue) := by
  intro x t ht
  obtain ⟨s,hs,he⟩ := R.all_admissible x
  exact (R.oneHue ht hs).trans he

lemma exact_quantity (x : Name c) (t : ℤ) :
    R.quantity x t + P c x * R.vacant x R.hue t = P c x :=
  R.exact_at (total_lcm c) (lpos c) (R.all_admissible x) t
    (R.exact_supply (total_lcm c) R.common_coloring x t)

lemma occupied {x : Name c} {t : ℤ} (ht : tint c t = R.hue)
    {a : Copy x} (ha : R.hitAt a t) :
    ∃ b : Copy x, t ≡ R.S.θ (rigidJob b) [ZMOD (per (rigidJob b):ℤ)] := by
  have hq := R.exact_quantity x t
  have hv : ¬R.clear x (sample R.hue t) :=
    fun h => R.no_clear h ((R.hit_sample R.hue t a).mpr ha)
  rw [vacant,unmarked hv,mul_zero,add_zero,quantity_card] at hq
  have hs := ((Fintype.bijective_iff_injective_and_card (R.privateMap x t)).2
    ⟨R.privateMap_inj (R.all_admissible x) t,hq.trans (Fintype.card_fin _).symm⟩).2
  obtain ⟨b,hb⟩ := hs (res (pp c x).pos t)
  exact ⟨b.val,R.force (by rw [ht];exact R.all_admissible x) (a:=b.val) (t:=t)
    b.2 (Int.ModEq.refl _) hb.symm⟩

lemma cannot_place {x : Name c} {t : ℤ} {j : App c} (hj : R.S.apps t j)
    {a : Copy x} (ha : R.hitAt a t) : R.S.app j t ≠ R.f x := by
  have ht : tint c t = R.hue :=
    ((res_eq (bigpos c)).mpr (restrict_lay (b:=(daily c).b j.val) hj)).trans (R.common_app j)
  obtain ⟨b,hb⟩ := R.occupied ht ha
  intro h
  cases R.S.inj t (.inl j) (.inr (rigidJob b)) hj hb (h.trans (R.blockers ..).symm)
end PolyBridge.Free.Recovery

#print axioms PolyBridge.Free.Recovery.all_admissible
#print axioms PolyBridge.Free.Recovery.cannot_place
