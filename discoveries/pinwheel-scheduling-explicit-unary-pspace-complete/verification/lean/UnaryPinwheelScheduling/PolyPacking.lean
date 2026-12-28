import UnaryPinwheelScheduling.PolyWindow
noncomputable section
open UnaryPinwheel
namespace PolyBridge.Win
open Cal
open scoped Classical
set_option maxHeartbeats 800000

lemma mul_mod {u b : ℕ} {s t : ℤ} (hu : 0 < u) (x : ℤ) :
    x + u*s ≡ x + u*t [ZMOD ((u*b : ℕ) : ℤ)] ↔ s ≡ t [ZMOD (b : ℤ)] := by
  rw [Nat.cast_mul]
  exact ⟨fun h => Int.ModEq.mul_left_cancel' (by omega : (u : ℤ) ≠ 0)
    (Int.ModEq.add_left_cancel' x h),fun h => Int.ModEq.add_left x h.mul_left'⟩

lemma lift_day {u : ℕ} {s t : ℤ} (h : s ≡ t [ZMOD (u : ℤ)]) :
    ∃ d : ℤ, t = s + u*d := by
  obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨d,by omega⟩

lemma scaledCRT {u a b : ℕ} {s t : ℤ} (hu : 0 < u) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (h : s ≡ t [ZMOD (u : ℤ)]) :
    ∃ z : ℤ, z ≡ s [ZMOD ((u*a : ℕ) : ℤ)] ∧ z ≡ t [ZMOD ((u*b : ℕ) : ℤ)] := by
  obtain ⟨d,rfl⟩ := lift_day h
  obtain ⟨v,hv,hd⟩ := crt_two_int ha hb hc 0 d
  exact ⟨s+u*v, by simpa using (mul_mod hu s).2 hv,(mul_mod hu s).2 hd⟩

lemma rigid {α β : Type} [Fintype α] [Fintype β] (R : α → β → Prop)
    (h : Fintype.card α = Fintype.card β) (toR : ∀ a, ∃ b, R a b)
    (inj : ∀ a a' b, R a b → R a' b → a = a') :
    (∀ b, ∃ a, R a b) ∧ ∀ a b b', R a b → R a b' → b = b' := by
  choose f hf using toR
  have hsur := ((Fintype.bijective_iff_injective_and_card f).2
    ⟨fun a a' e => inj _ _ _ (e ▸ hf a) (hf a'),h⟩).2
  have unique (a b) (hab : R a b) : f a = b := by
    obtain ⟨a',rfl⟩ := hsur b
    rw [inj _ _ _ hab (hf a')]
  constructor
  · intro b;obtain ⟨a,rfl⟩ := hsur b;exact ⟨a,hf a⟩
  exact fun a b b' i j => (unique _ _ i).symm.trans (unique _ _ j)

variable (c : PrescribedCalendar)
def lay := res (up c)
def sub := res (tp c)
abbrev Pair := Layer c × Subr c
def pair (t : ℤ) : Pair c := (lay c t,sub c t)
lemma pair_eq {s t : ℤ} : pair c s = pair c t ↔ s ≡ t [ZMOD ((U c*T c : ℕ) : ℤ)] := by
  rw [mod_prod (cop_ut c)]
  simp only [pair,lay,sub,Prod.mk.injEq,res_eq]

abbrev Slot := ((C c ⊕ Gap c) × Subr c) ⊕ (Links c × Index c)
abbrev Cell := Name c × Pair c
lemma slot_card : Fintype.card (Slot c) = Fintype.card (Cell c) := by
  change Fintype.card (((C c ⊕ Gap c) × Subr c) ⊕ (Links c × Index c)) = _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod]
  change (n c + Fintype.card (Gap c))*Fintype.card (Subr c) + _ = _
  simp only [Subr,Index,Cell,Name,Pair,Layer,Fintype.card_prod,Fintype.card_fin]
  have h := congrArg (· * T c) (gap_card c)
  linarith

lemma hasW (l : Links c) (e : Index c) : Nonempty (Fin ((link c l).blockerCount e)) := by
  have h := (link c l).hk;have g := (link c l).hk_lt_q
  exact ⟨⟨0,by unfold LinkSpec.blockerCount; split <;> omega⟩⟩

variable {c} {p : Name c → ℕ} (S : (daily c).Run p)
def claim : Slot c → Cell c → Prop
  | .inl (.inl x,r), z => ∃ j, (oldF c).fixed j = some x ∧
      z = (old c x,lay c (S.ph (orig c j)),r)
  | .inl (.inr a,r), z => z = (a.val.1,lay c (S.ph (pad c a)),r)
  | .inr (l,e), z => ∃ b, z = (win c l.1 e,pair c (S.ph (guard c l ⟨e,b⟩)))

lemma claim_total : ∀ s, ∃ z, claim S s z := by
  rintro (⟨x|a,r⟩|⟨l,e⟩)
  · obtain ⟨j,h⟩ := old_exists c x; exact ⟨_,j,h,rfl⟩
  · exact ⟨_,rfl⟩
  · exact ⟨_,Classical.choice (hasW c l e),rfl⟩

lemma fixed_orig {j : O c} {x : C c} (h : (oldF c).fixed j = some x) :
    (daily c).fixed (orig c j) = some (old c x) := congrArg (Option.map (old c)) h

lemma pad_excl {j : Job c} {a : Gap c} (h : (daily c).fixed j = some a.val.1)
    (g : lay c (S.ph j) = lay c (S.ph (pad c a))) : j = pad c a :=
  S.clash h (show (daily c).fixed (pad c a) = some a.val.1 from rfl)
    (z:=S.ph j) (Int.ModEq.refl _) ((res_eq _).1 g)

lemma old_excl {j : O c} {x : C c} {l : Links c} {b : WB c l}
    (h : (oldF c).fixed j = some x) (e : old c x = win c l.1 b.1)
    (g : lay c (S.ph (orig c j)) = lay c (S.ph (guard c l b))) : False := by
  have hc := (cop_lt (tPrime c) ((oldF c).hb j) (tb c j)).symm.mul_right
    (cop_lt (qs c l).2 ((oldF c).hb j) ((tb c j).trans (qs c l).1)).symm
  obtain ⟨z,hz,hb⟩ := scaledCRT (up c) ((oldF c).hb j) (Nat.mul_pos (tp c) (qs c l).2.pos)
    hc ((res_eq _).1 g)
  rw [← Nat.mul_assoc] at hb
  have he := S.clash ((fixed_orig h).trans (congrArg some e)) ((bundle c l).on b) (z:=z) hz hb
  cases he

lemma win_excl {l k : Links c} {b : WB c l} {d : WB c k}
    (e : win c l.1 b.1 = win c k.1 d.1)
    (g : pair c (S.ph (guard c l b)) = pair c (S.ph (guard c k d))) : l = k := by
  by_contra hn
  obtain ⟨z,hz,hb⟩ := scaledCRT (link c l).hm (qs c l).2.pos (qs c k).2.pos (qq c hn)
    ((pair_eq c).1 g)
  have he := S.clash (((bundle c l).on b).trans (congrArg some e)) ((bundle c k).on d) (z:=z) hz hb
  exact hn (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj he))).1

lemma claim_disjoint : ∀ s t z, claim S s z → claim S t z → s = t := by
  rintro (⟨x|a,r⟩|⟨l,e⟩) (⟨y|d,v⟩|⟨k,f⟩) z <;> simp only [claim]
  · rintro ⟨j,h,rfl⟩ ⟨i,g,he⟩
    rw [old_inj c (congrArg Prod.fst he),show r = v from congrArg (fun p => p.2.2) he]
  · rintro ⟨j,h,rfl⟩ he
    have bad := pad_excl S (a:=d) ((fixed_orig h).trans (congrArg some (congrArg Prod.fst he)))
      (congrArg (fun p => p.2.1) he)
    cases bad
  · rintro ⟨j,h,rfl⟩ ⟨b,he⟩
    exact (old_excl S (l:=k) (b:=⟨f,b⟩) h (congrArg Prod.fst he)
      (congrArg (fun p => p.2.1) he)).elim
  · rintro rfl ⟨j,h,he⟩
    have bad := pad_excl S (a:=a) ((fixed_orig h).trans (congrArg some (congrArg Prod.fst he.symm)))
      (congrArg (fun p => p.2.1) he.symm)
    cases bad
  · rintro rfl he
    have h := pad_excl S (j:=pad c a) (a:=d) (congrArg some (show a.val.1 = d.val.1 from congrArg (fun p => p.1) he))
      (congrArg (fun p => p.2.1) he)
    rw [Sum.inl.inj (Sum.inr.inj h),show r = v from congrArg (fun p => p.2.2) he]
  · rintro rfl ⟨b,he⟩
    have bad := pad_excl S (a:=a) (((bundle c k).on ⟨f,b⟩).trans
      (congrArg some (congrArg Prod.fst he.symm))) (congrArg (fun p => p.2.1) he.symm)
    cases bad
  · rintro ⟨b,rfl⟩ ⟨j,h,he⟩
    exact (old_excl S (l:=l) (b:=⟨e,b⟩) h (congrArg Prod.fst he.symm)
      (congrArg (fun p => p.2.1) he.symm)).elim
  · rintro ⟨b,rfl⟩ he
    have bad := pad_excl S (a:=d) (((bundle c l).on ⟨e,b⟩).trans
      (congrArg some (congrArg Prod.fst he))) (congrArg (fun p => p.2.1) he)
    cases bad
  · rintro ⟨b,rfl⟩ ⟨a,he⟩
    have h := win_excl S (l:=l) (k:=k) (b:=⟨e,b⟩) (d:=⟨f,a⟩) (congrArg Prod.fst he)
      (congrArg Prod.snd he)
    subst k;rw [win_inj c _ (congrArg Prod.fst he)]

lemma covered (z : Cell c) : ∃ s, claim S s z :=
  (rigid (claim S) (slot_card c) (claim_total S) (claim_disjoint S)).1 z
lemma unique {s : Slot c} {z w} (h : claim S s z) (g : claim S s w) : z = w :=
  (rigid (claim S) (slot_card c) (claim_total S) (claim_disjoint S)).2 s z w h g

def reserve (x : C c) := lay c (S.ph (orig c (old_exists c x).choose))
lemma reserved {j : O c} {x} (h : (oldF c).fixed j = some x) :
    lay c (S.ph (orig c j)) = reserve S x := by
  let r : Subr c := ⟨0,tp c⟩
  have h₁ : claim S (.inl (.inl x,r)) (old c x,lay c (S.ph (orig c j)),r) := ⟨j,h,rfl⟩
  have h₂ : claim S (.inl (.inl x,r)) (old c x,reserve S x,r) :=
    ⟨_,(old_exists c x).choose_spec,rfl⟩
  exact congrArg (fun p => p.2.1) (unique S h₁ h₂)

def main := reserve S (lo c)
lemma all_reserve (x : C c) : reserve S x = main S := by
  apply connected c
  rintro i g _ _ ⟨e,rfl⟩ ⟨f,rfl⟩
  let l := (i,g)
  let B := oldBundle c l
  apply projected_sync (S.place B) (fun r => lay c r.val)
    (fun u => reserve S (endpoint c l u)) _ _ e f
  · exact fun r => (S.place B).countAt_dvd_of_const_due r (S.const_bundle B (sat c) r)
  intro b
  refine Eq.trans ?_ (reserved S (j:=.inr ⟨l,b⟩) (x:=endpoint c l b.1) rfl)
  apply (res_eq _).2
  apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right (U c) (spec c l).m))
  exact (res_eq (scaled c l).hm).1 (res_fin ..)

lemma sync (l : Links c) : ∃ r, ∀ x, (S.place (bundle c l)).basePhase x = r := by
  let B := bundle c l
  apply (S.place B).sync_of_single_residue
  · exact fun r => (S.place B).countAt_dvd_of_const_due r (S.const_bundle B (sat c) r)
  intro e
  let i := Classical.choice (hasW c l e)
  refine ⟨(S.place B).basePhase ⟨e,i⟩, fun j => ?_⟩
  have h (b : Fin ((link c l).blockerCount e)) : claim S (.inr (l,e))
      (win c l.1 e,pair c (S.ph (guard c l ⟨e,b⟩))) := ⟨b,rfl⟩
  exact (res_eq (link c l).hm).2 ((pair_eq c).1 (congrArg Prod.snd (unique S (h j) (h i))))
def base (l : Links c) := (sync S l).choose
def pos (l : Links c) := pair c (base S l).val
lemma base_eq (l : Links c) (x : WB c l) :
    (S.place (bundle c l)).basePhase x = base S l := (sync S l).choose_spec x
lemma guard_pair (l : Links c) (x : WB c l) : pair c (S.ph (guard c l x)) = pos S l :=
  (pair_eq c).2 ((res_eq (link c l).hm).1 ((base_eq S l x).trans (res_fin ..).symm))
lemma window_claim (l : Links c) (e : Index c) : claim S (.inr (l,e)) (win c l.1 e,pos S l) := by
  let i := Classical.choice (hasW c l e)
  exact ⟨i,congrArg (Prod.mk _) (guard_pair S l ⟨e,i⟩).symm⟩
lemma old_claim (x : C c) (r : Subr c) : claim S (.inl (.inl x,r)) (old c x,main S,r) := by
  rw [← all_reserve S x];exact ⟨_,(old_exists c x).choose_spec,rfl⟩

lemma away (l : Links c) : (pos S l).1 ≠ main S := by
  obtain ⟨e,h⟩ := win_mid c l.1
  obtain ⟨x,g⟩ := mid_old c
  intro he
  have hc := old_claim S x (pos S l).2
  rw [g,← he,← h] at hc
  cases claim_disjoint S _ _ _ hc (window_claim S l e)
lemma pos_inj : Function.Injective (pos S) := by
  intro l k h
  obtain ⟨e,he⟩ := win_mid c l.1
  obtain ⟨f,hf⟩ := win_mid c k.1
  have hc := window_claim S l e
  rw [he,← hf,h] at hc
  exact (Prod.mk.inj (Sum.inr.inj (claim_disjoint S _ _ _ hc (window_claim S k f)))).1
lemma pos_surj (z : Pair c) (hz : z.1 ≠ main S) : ∃ l, pos S l = z := by
  let f : Links c ⊕ Subr c → Pair c := Sum.elim (pos S) (fun v => (main S,v))
  have hi : Function.Injective f := by
    rintro (l|v) (k|w) h
    · exact congrArg Sum.inl (pos_inj S h)
    · exact (away S l (congrArg Prod.fst h)).elim
    · exact (away S k (congrArg Prod.fst h.symm)).elim
    · exact congrArg Sum.inr (congrArg Prod.snd h)
  have hc : Fintype.card (Links c ⊕ Subr c) = Fintype.card (Pair c) := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod]
    simp only [Subr,Index,Layer,Fintype.card_fin]
    unfold K U
    ring
  obtain ⟨l|v,h⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hi,hc⟩).2 z
  · exact ⟨l,h⟩
  · exact (hz (congrArg Prod.fst h.symm)).elim

lemma fixed_layer {j : O c} {x : C c} (h : (oldF c).fixed j = some x) :
    lay c (S.ph (orig c j)) = main S := (reserved S h).trans (all_reserve S x)
lemma restrict_lay {u b : ℕ} {t s : ℤ} (h : t ≡ s [ZMOD ((u*b : ℕ) : ℤ)]) :
    t ≡ s [ZMOD (u : ℤ)] :=
  Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right ..)) h
lemma orig_lay {j : O c} {t : ℤ} (h : S.Due t (orig c j)) :
    lay c t = lay c (S.ph (orig c j)) :=
  (res_eq (up c)).2 (restrict_lay (b:=(oldF c).b j) h)
lemma guard_pos {l : Links c} {x : WB c l} {t : ℤ} (h : S.Due t (guard c l x)) :
    pair c t = pos S l :=
  ((pair_eq c).2 (restrict_lay (b:=qW c l) h)).trans (guard_pair S l x)

lemma room {j : Job c} {t : ℤ} (h : S.Due t j) (hn : ∀ a, j ≠ pad c a) :
    (∃ x, S.atC j t = old c x ∧ lay c t = main S) ∨
    ∃ l e, S.atC j t = win c l.1 e ∧ pair c t = pos S l := by
  obtain ⟨⟨x|a,v⟩|⟨l,e⟩,hc⟩ := covered S (S.atC j t,pair c t)
  · obtain ⟨k,hk,hg⟩ := hc
    exact .inl ⟨x,congrArg Prod.fst hg,
      (show lay c t = lay c (S.ph (orig c k)) from congrArg (fun z => z.2.1) hg).trans
        (fixed_layer S hk)⟩
  · have hl : lay c t = lay c (S.ph (pad c a)) := congrArg (fun z => z.2.1) hc
    have he : S.atC j t = a.val.1 := congrArg Prod.fst hc
    exact (hn a (S.inj t _ _ h ((res_eq (up c)).1 hl)
      (he.trans (S.fixed (pad c a) _ rfl t).symm))).elim
  · obtain ⟨b,hg⟩ := hc
    exact .inr ⟨l,e,congrArg Prod.fst hg,(congrArg Prod.snd hg).trans (guard_pair S l ⟨e,b⟩)⟩
lemma at_old {j : O c} {t : ℤ} (h : S.Due t (orig c j)) (ht : lay c t = main S) :
    ∃ x, S.atC (orig c j) t = old c x := by
  rcases room S h (by intro a e;cases e) with ⟨x,e,_⟩|⟨l,_,_,hl⟩
  · exact ⟨x,e⟩
  · exact (away S l ((congrArg Prod.fst hl.symm).trans ht)).elim
lemma at_win {j : Job c} {t : ℤ} {l : Links c} (h : S.Due t j) (hf : (daily c).fixed j = none)
    (ht : pair c t = pos S l) : ∃ e, S.atC j t = win c l.1 e := by
  rcases room S h (by intro a e;subst j;cases hf) with ⟨x,_,hx⟩|⟨k,e,g,hk⟩
  · exact (away S l ((congrArg Prod.fst ht.symm).trans hx)).elim
  · rw [pos_inj S (ht.symm.trans hk)];exact ⟨e,g⟩

end PolyBridge.Win
#print axioms PolyBridge.Win.all_reserve
#print axioms PolyBridge.Win.pos_surj
#print axioms PolyBridge.Win.at_win
