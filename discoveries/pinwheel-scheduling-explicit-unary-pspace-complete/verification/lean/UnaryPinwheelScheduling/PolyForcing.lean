import UnaryPinwheelScheduling.PolyPacking
noncomputable section
open UnaryPinwheel
namespace PolyBridge.Win
open Cal
open scoped Classical
set_option maxHeartbeats 800000

variable {c : PrescribedCalendar} {p : Name c → ℕ} (S : (daily c).Run p)

lemma app {j : Job c} (hf : (daily c).fixed j = none) :
    (∃ b, 0 < b ∧ b < T c ∧ (daily c).b j = U c*b) ∧ (daily c).d j ≤ n c := by
  rcases j with ((j|i)|(a|⟨l,e⟩))
  · exact ⟨⟨_,(oldF c).hb j,tb c j,rfl⟩,(old_d c j).le⟩
  · exact ⟨⟨1,by decide,(tPrime c).one_lt,(Nat.mul_one _).symm⟩,le_rfl⟩
  · cases hf
  · cases hf

lemma base_iff (l : Links c) (t : ℤ) :
    pair c t = pos S l ↔ res (link c l).hm t = base S l := by
  unfold pos; rw [pair_eq];change _ ≡ _ [ZMOD ((link c l).m : ℤ)] ↔ _
  rw [← res_eq (link c l).hm,res_fin]

def priv (l : Links c) := res (qs c l).2.pos

lemma vacancy (l : Links c) (e : Index c) :
    ∃ v : Fin (qW c l), (∀ t, pair c t = pos S l → priv l t = v →
      ∀ b, ¬ S.Due t (guard c l ⟨e,b⟩)) ∧
      (∀ t, pair c t = pos S l → priv l t = v →
      ∀ j, S.Due t j → (daily c).fixed j = none → S.atC j t = win c l.1 e) := by
  let B := bundle c l
  obtain ⟨v,h,g⟩ := (S.place B).exists_unique_vacancy (base S l) (base_eq S l)
    (S.const_bundle B (sat c) _) e
  refine ⟨v,?_,?_⟩
  · intro t _ hv b hd
    exact h b (((S.place_due B t ⟨e,b⟩).mp hd).2.trans hv)
  intro t ht hv j hd hf
  obtain ⟨f,he⟩ := at_win S hd hf ht
  by_cases he' : f = e
  · rwa [← he']
  obtain ⟨b,hb⟩ := g f he'
  have hguard := (S.place_due B t ⟨f,b⟩).2
    ⟨(base_eq S _ _).trans ((base_iff S l t).1 ht).symm,hb.trans hv.symm⟩
  have hj := S.inj _ _ _ hd hguard (he.trans (S.fixed _ _ (B.on ⟨f,b⟩) t).symm)
  rw [hj,B.on] at hf
  cases hf

lemma app_here (l : Links c) :
    ∃ t j, pair c t = pos S l ∧ S.Due t j ∧ (daily c).fixed j = none := by
  let e := (link c l).desig
  obtain ⟨v,h,_⟩ := vacancy S l e
  obtain ⟨t,ht,hv⟩ := crt_two_int (link c l).hm (qs c l).2.pos (link c l).hq_cop_m
    (base S l).val v.val
  have hp : pair c t = pos S l := (base_iff S l _).2
    (((res_eq (link c l).hm).2 ht).trans (res_fin ..))
  have hq : priv l t = v := ((res_eq (qs c l).2.pos).2 hv).trans (res_fin ..)
  obtain ⟨j,hj,he⟩ := S.filled (sat c) t (win c l.1 e)
  refine ⟨t,j,hp,hj,?_⟩
  rcases j with ((j|i)|(a|⟨k,⟨f,b⟩⟩))
  · change Option.map _ ((oldF c).fixed j) = none
    cases hg : (oldF c).fixed j with
    | none => rfl
    | some x =>
      exact (away S l ((congrArg Prod.fst hp.symm).trans
        ((orig_lay S hj).trans (fixed_layer S hg)))).elim
  · rfl
  · have hx : a.val.1 = win c l.1 e := (S.fixed (pad c a) _ rfl t).symm.trans he
    have hy : lay c t = lay c (S.ph (pad c a)) := (res_eq (up c)).2 hj
    have hc : claim S (.inl (.inr a,sub c t)) (win c l.1 e,pos S l) := by
      rw [← hx,← hp];exact congrArg (fun z => (a.val.1,z,sub c t)) hy
    cases claim_disjoint S _ _ _ hc (window_claim S l e)
  · have hk : k = l := pos_inj S ((guard_pos S hj).symm.trans hp)
    subst k
    have he' : f = e := win_inj c l.1 ((S.fixed _ _ ((bundle c l).on ⟨f,b⟩) t).symm.trans he)
    subst f; exact (h t hp hq b hj).elim

lemma shift_pair {j : Job c} (hf : (daily c).fixed j = none) (t : ℤ) :
    lay c (t+(daily c).b j) = lay c t ∧ pair c (t+(daily c).b j) ≠ pair c t := by
  obtain ⟨b,hb,hs,he⟩ := (app hf).1
  rw [he]
  constructor
  · apply (res_eq (up c)).2
    rw [Int.modEq_iff_dvd];exact ⟨-(b:ℤ),by push_cast;ring⟩
  intro h
  have hd := Int.modEq_iff_dvd.mp ((pair_eq c).1 h.symm)
  rw [add_sub_cancel_left,Int.natCast_dvd_natCast] at hd
  exact hs.not_ge (Nat.le_of_dvd hb (Nat.dvd_of_mul_dvd_mul_left (up c) hd))

lemma crt3 {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hab : a.Coprime b) (had : a.Coprime d) (hbd : b.Coprime d) (x y z : ℤ) :
    ∃ t : ℤ, t ≡ x [ZMOD (a:ℤ)] ∧ t ≡ y [ZMOD (b:ℤ)] ∧ t ≡ z [ZMOD (d:ℤ)] := by
  obtain ⟨v,hv,hw⟩ := crt_two_int hb hd hbd y z
  obtain ⟨t,ht,hg⟩ := crt_two_int ha (Nat.mul_pos hb hd) (hab.mul_right had) x v
  obtain ⟨h,g⟩ := (mod_prod hbd t v).1 hg
  exact ⟨t,ht,h.trans hv,g.trans hw⟩

lemma forced_step {j : Job c} {t : ℤ} {l k : Links c}
    (hf : (daily c).fixed j = none) (hd : S.Due t j)
    (hl : pair c t = pos S l) (hk : pair c (t+(daily c).b j) = pos S k)
    (e f : Index c) : p (win c k.1 f) ≤ p (win c l.1 e) + (daily c).d j := by
  have hn : l ≠ k := by intro h;subst k;exact (shift_pair hf t).2 (hk.trans hl.symm)
  obtain ⟨v,_,hv⟩ := vacancy S l e
  obtain ⟨w,_,hw⟩ := vacancy S k f
  let b := (daily c).b j
  have hc (i : Links c) : (b*T c).Coprime (qW c i) := by
    apply Nat.Coprime.mul_left _ (qt c i).symm
    exact ((bundle c i).fresh j (by rintro ⟨x,rfl⟩;cases hf)).symm
  obtain ⟨z,hz,hv',hw'⟩ := crt3 (Nat.mul_pos ((daily c).hb j) (tp c))
    (qs c l).2.pos (qs c k).2.pos (hc l) (hc k) (qq c hn) t v.val (w.val - (b : ℤ))
  have hdz : S.Due z j := (restrict_lay hz).trans hd
  have hz' : z ≡ t [ZMOD ((U c*T c:ℕ) : ℤ)] := by
    obtain ⟨a,_,_,ha⟩ := (app hf).1
    exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr
      (mul_dvd_mul_right (show U c ∣ b from ⟨a,ha⟩) (T c))) hz
  have hvz := hv z (((pair_eq c).2 hz').trans hl)
    (((res_eq (qs c l).2.pos).2 hv').trans (res_fin ..)) j hdz hf
  have hwz := hw (z+b) (((pair_eq c).2 (hz'.add_right _)).trans hk)
    (((res_eq (qs c k).2.pos).2 (by simpa using (hw'.add_right (b : ℤ)))).trans (res_fin ..))
    j (by
      apply Int.ModEq.trans _ hdz
      rw [Int.modEq_iff_dvd];exact ⟨-1,by ring⟩) hf
  rw [← hvz,← hwz]
  exact S.asc j z hdz

def places (p : Name c → ℕ) (i : Index c) : Finset ℕ := Finset.univ.image (p ∘ win c i)
lemma mem_places {i : Index c} {z : ℕ} : z ∈ places p i ↔ ∃ e, p (win c i e) = z := by
  simp [places]
lemma size (hi : Function.Injective p) (i : Index c) : (places p i).card = K c := by
  rw [places,Finset.card_image_of_injective _ (hi.comp (win_inj c i)),Finset.card_univ,Fintype.card_fin]
lemma pne (p : Name c → ℕ) (i : Index c) : (places p i).Nonempty :=
  ⟨_,mem_places.mpr ⟨i,rfl⟩⟩

lemma orbit {j : Job c} {t : ℤ} {l : Links c}
    (hi : Function.Injective p) (hf : (daily c).fixed j = none) (hd : S.Due t j)
    (hl : pair c t = pos S l) :
    (daily c).d j = n c ∧ ∃ a b, places p l.1 = Finset.Icc a b := by
  let b := (daily c).b j
  let d (i : Subr c) := t + (b:ℤ)*i.val
  have visit (i : Subr c) : S.Due (d i) j := by
    apply Int.ModEq.trans _ hd
    rw [Int.modEq_iff_dvd];exact ⟨-(i.val:ℤ),by unfold d b;ring⟩
  have off (i : Subr c) : (pair c (d i)).1 ≠ main S := by
    obtain ⟨a,_,_,ha⟩ := (app hf).1
    have h : lay c (d i) = lay c t := by
      apply (res_eq (up c)).2
      apply restrict_lay (b:=a)
      rw [← ha]
      exact (show d i ≡ S.ph j [ZMOD ((daily c).b j:ℤ)] from visit i).trans
        (Int.ModEq.symm hd)
    exact fun g => away S l ((congrArg Prod.fst hl.symm).trans (h.symm.trans g))
  choose linkAt hat using (fun i => pos_surj S _ (off i))
  let V (i : Subr c) := places p (linkAt i).1
  have hn (i) : (V i).Nonempty := pne _ _
  have step (i : Subr c) :
      (V ⟨(i.val+1)%T c,Nat.mod_lt _ (tp c)⟩).max' (hn _) ≤
        (V i).min' (hn i) + (daily c).d j := by
    let k : Subr c := ⟨(i.val+1)%T c,Nat.mod_lt _ (tp c)⟩
    have hx : pair c (d i+b) = pair c (d k) := by
      apply (pair_eq c).2
      have hn' : i.val + 1 < T c ∨ i.val + 1 = T c := by have := i.isLt;omega
      rcases hn' with h|h
      · have he : (k.val:ℤ) = i.val + (1:ℤ) := by simp [k,Nat.mod_eq_of_lt h]
        rw [show d i + b = d k by unfold d;rw [he];ring]
      have he : k.val = 0 := by simp [k,h]
      obtain ⟨a,_,_,ha⟩ := (app hf).1
      rw [Int.modEq_iff_dvd]
      refine ⟨-(a:ℤ),?_⟩
      unfold d b; rw [he,ha,congrArg (fun z => U c * z) h.symm];push_cast;ring
    obtain ⟨e,he⟩ := mem_places.mp (Finset.min'_mem _ (hn i))
    obtain ⟨f,hg⟩ := mem_places.mp (Finset.max'_mem _ (hn k))
    exact hg ▸ he ▸ forced_step S hf (visit i) (hat i).symm (hx.trans (hat k).symm) e f
  have hK := kp c
  obtain ⟨he,hw⟩ := windows_all_contiguous (tp c) (show 1 ≤ K c by omega)
    (show (daily c).d j ≤ K c - 1 by simpa [K] using (app hf).2)
    V (fun i => size hi _) hn step
  let z : Subr c := ⟨0,tp c⟩
  have h0 : linkAt z = l := pos_inj S ((hat z).trans (by simpa [d,z] using hl))
  refine ⟨by simpa [K] using he,?_⟩
  rw [← h0]; exact ⟨_,_,hw z⟩

lemma old_layer (hi : Function.Injective p) (j : O c) :
    lay c (S.ph (orig c j)) = main S := by
  cases h : (oldF c).fixed j with
  | some x => exact fixed_layer S h
  | none =>
    by_contra hn
    obtain ⟨l,hg⟩ := pos_surj S (pair c (S.ph (orig c j))) hn
    have hf : (daily c).fixed (orig c j) = none := by
      change Option.map _ ((oldF c).fixed j) = none; rw [h];rfl
    exact (old_d c j).ne (orbit S hi hf (Int.ModEq.refl _) hg.symm).1

include S in
lemma intervals (hi : Function.Injective p) (i : Index c) : ∃ a b, places p i = Finset.Icc a b := by
  let l : Links c := (i,⟨0,tp c⟩)
  obtain ⟨t,j,hl,hd,hf⟩ := app_here S l
  exact (orbit S hi hf hd hl).2
end PolyBridge.Win
#print axioms PolyBridge.Win.old_layer
#print axioms PolyBridge.Win.intervals
