import UnaryPinwheelScheduling.PolyPlace
noncomputable section
open UnaryPinwheel
namespace PolyBridge
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

structure Flat (C J : Type) where
  b : J → ℕ
  d : J → ℕ
  hb : ∀ j, 0 < b j
  fixed : J → Option C

namespace Flat
variable {C J : Type} (F : Flat C J)

structure Run (loc : C → ℕ) where
  ph : J → ℤ
  atC : J → ℤ → C
  fixed : ∀ j c, F.fixed j = some c → ∀ z, atC j z = c
  asc : ∀ j z, z ≡ ph j [ZMOD (F.b j : ℤ)] →
    loc (atC j (z + F.b j)) ≤ loc (atC j z) + F.d j
  inj : ∀ z i j, z ≡ ph i [ZMOD (F.b i : ℤ)] → z ≡ ph j [ZMOD (F.b j : ℤ)] →
    atC i z = atC j z → i = j

def Sat [Fintype C] [Fintype J] := ∑ j, (1 : ℚ) / F.b j = Fintype.card C

structure Bundle (D : LinkSpec) where
  job : D.BlockerIdx → J
  inj : Function.Injective job
  name : Fin D.k → C
  on : ∀ x, F.fixed (job x) = some (name x.1)
  period : ∀ x, F.b (job x) = D.m * D.q
  fresh : ∀ j, j ∉ Set.range job → D.q.Coprime (F.b j)

namespace Run
variable {F} {loc : C → ℕ} (S : F.Run loc)

def Due (z : ℤ) (j : J) := z ≡ S.ph j [ZMOD (F.b j : ℤ)]

lemma clash {i j : J} {x : C} (hi : F.fixed i = some x) (hj : F.fixed j = some x)
    {z : ℤ} (h : S.Due z i) (g : S.Due z j) : i = j :=
  S.inj z i j h g ((S.fixed i x hi z).trans (S.fixed j x hj z).symm)

theorem full [Fintype C] [Fintype J] [Nonempty C] (sat : F.Sat) (t : ℤ) :
    (Finset.univ.filter (S.Due t)).card = Fintype.card C := by
  let e := (Fintype.equivFin J).symm
  have hw := Fintype.card_pos (α := C)
  let I : OrdinaryDaily := {
    w := Fintype.card C
    hw := hw
    m := Fintype.card J
    b := fun i => F.b (e i)
    hb := fun i => F.hb _
    d := fun _ => Fintype.card C - 1
    hd := fun _ => by omega
    hsat := (Fintype.sum_equiv e _ (fun j => (1 : ℚ) / F.b j) (fun _ => rfl)).trans sat }
  let f := Fintype.equivFin C
  let U : OrdinaryDailySchedule I := {
    phase := fun i => S.ph (e i) % (I.b i : ℤ)
    hphase_lo := fun i => Int.emod_nonneg _ (by have := I.hb i; omega)
    hphase_hi := fun i => Int.emod_lt_of_pos _ (by have := I.hb i; omega)
    hour := fun i z => f (S.atC (e i) z)
    hdistinct := fun z i j hi hj he => e.injective <| S.inj z _ _ hi hj (f.injective he)
    hascent := fun i z _ => by
      have := (f (S.atC (e i) (z + I.b i))).isLt
      change (f (S.atC (e i) (z + I.b i))).val ≤ _ + (Fintype.card C - 1)
      omega }
  rw [Finset.card_filter]
  refine Eq.trans ?_ (ordinaryDailySchedule_due_count_eq_w I U t)
  symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  exact if_congr Iff.rfl rfl rfl

lemma filled [Fintype C] [Fintype J] [Nonempty C] (sat : F.Sat) (t : ℤ) (x : C) :
    ∃ j, S.Due t j ∧ S.atC j t = x := by
  let a := Finset.univ.filter (S.Due t)
  have h : Set.InjOn (fun j => S.atC j t) a :=
    fun i hi j hj he => S.inj _ _ _ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 he
  have e := Finset.eq_univ_of_card (a.image (fun j => S.atC j t))
    ((Finset.card_image_of_injOn h).trans (S.full sat t))
  have h' := Finset.mem_image.mp (e.symm ▸ Finset.mem_univ x :
    x ∈ a.image (fun j => S.atC j t))
  obtain ⟨j,hj,he⟩ := h'
  exact ⟨j,(Finset.mem_filter.mp hj).2,he⟩

variable {D : LinkSpec} (B : F.Bundle D)

lemma due_bundle (x : D.BlockerIdx) (t : ℤ) :
    S.Due t (B.job x) ↔ res D.hm (S.ph (B.job x)) = res D.hm t ∧
      res D.hq_prime.pos (S.ph (B.job x)) = res D.hq_prime.pos t := by
  rw [Due,B.period,res_eq,res_eq,← mod_prod D.hq_cop_m]
  exact ⟨Int.ModEq.symm, Int.ModEq.symm⟩

def place : LinkPlacement D where
  basePhase x := res D.hm (S.ph (B.job x))
  privPhase x := res D.hq_prime.pos (S.ph (B.job x))
  hdisj := by
    intro e i j hb hq
    have he := S.clash (B.on ⟨e,i⟩) (B.on ⟨e,j⟩)
      (z:=S.ph (B.job ⟨e,j⟩)) ((S.due_bundle B _ _).mpr ⟨hb,hq⟩) (Int.ModEq.refl _)
    exact eq_of_heq (Sigma.mk.inj (B.inj he)).2

lemma place_due (t : ℤ) (x : D.BlockerIdx) :
    S.Due t (B.job x) ↔ (S.place B).basePhase x = res D.hm t ∧
      (S.place B).privPhase x = res D.hq_prime.pos t := S.due_bundle B x t

lemma const_bundle [Fintype C] [Fintype J] [Nonempty C] (sat : F.Sat) (r : Fin D.m)
    (v w : Fin D.q) :
    (S.place B).dueCountAt r v = (S.place B).dueCountAt r w := by
  let E := Finset.univ.filter (fun j => j ∉ Set.range B.job)
  let N := D.m * ∏ j ∈ E, F.b j
  have hN : 0 < N := Nat.mul_pos D.hm (Nat.pos_of_ne_zero fun h => by
    obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp h
    exact (F.hb j).ne' hj)
  have auxC (A : Finset J) (hA : A ⊆ E) : D.q.Coprime (∏ j ∈ A, F.b j) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert j a hj ih =>
      rw [Finset.prod_insert hj]
      exact (B.fresh j (Finset.mem_filter.mp (hA (Finset.mem_insert_self ..))).2).mul_right
        (ih ((Finset.subset_insert ..).trans hA))
  have hc : D.q.Coprime N := D.hq_cop_m.symm.mul_right (auxC E (Finset.Subset.refl E))
  have aux (a : Fin D.q) : (S.place B).dueCountAt r a + (E.filter (S.Due r.val)).card =
      Fintype.card C := by
    obtain ⟨t,ht,hu⟩ := crt_two_int hN D.hq_prime.pos hc.symm r.val a.val
    have hm : res D.hm t = r := ((res_eq _).mpr (Int.ModEq.of_dvd
      (Int.natCast_dvd_natCast.mpr (dvd_mul_right ..)) ht)).trans (res_fin ..)
    have hq : res D.hq_prime.pos t = a := ((res_eq _).mpr hu).trans (res_fin ..)
    let V := Finset.univ.filter (S.Due t)
    have h1 : (S.place B).dueCountAt r a = (V.filter (fun j => j ∈ Set.range B.job)).card := by
      apply Finset.card_bij (fun x _ => B.job x)
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (S.place_due B _ _).mpr (by rwa [hm,hq])⟩,x,rfl⟩
      · exact fun _ _ _ _ h => B.inj h
      · intro j hj
        obtain ⟨hd,x,rfl⟩ := Finset.mem_filter.mp hj
        have h := (S.place_due B _ _).mp (Finset.mem_filter.mp hd).2
        rw [hm,hq] at h
        exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    have h2 : E.filter (S.Due r.val) = V.filter (fun j => j ∉ Set.range B.job) := by
      ext j
      simp only [E,V,Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases hj : j ∈ Set.range B.job
      · simp [hj]
      have hd : F.b j ∣ N := (Finset.dvd_prod_of_mem F.b
        (show j ∈ E from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)).trans (dvd_mul_left ..)
      have h : t ≡ r.val [ZMOD (F.b j : ℤ)] := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hd) ht
      unfold Int.ModEq at h
      simp only [hj,not_false_eq_true,true_and,and_true,Due,Int.ModEq,h]
    rw [h1,h2,Finset.card_filter_add_card_filter_not]
    exact S.full sat t
  exact Nat.add_right_cancel ((aux v).trans (aux w).symm)

end Run
end Flat

namespace Board
variable {C J L : Type} (B : Board C J L)

def flat : Flat C B.Jobs where
  b := B.period
  hb := B.pos
  d := B.shift
  fixed
    | .inl j => B.fixed j
    | .inr ⟨l,x⟩ => some (B.col l x.1)

def bundle (l : L) : B.flat.Bundle (B.spec l) where
  job x := .inr ⟨l,x⟩
  inj := fun _ _ he => eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2
  name := B.col l
  on _ := rfl
  period _ := rfl
  fresh := by
    have h : (B.spec l).q.Coprime B.m := by rw [← B.base l]; exact (B.spec l).hq_cop_m.symm
    rintro (j | ⟨k,x⟩) hn
    · exact Nat.Coprime.of_dvd_right (B.div j) h
    · have he : l ≠ k := by intro e; subst k; exact hn ⟨x,rfl⟩
      exact (show (B.spec l).q.Coprime (B.spec k).m by rw [B.base]; exact h).mul_right (B.cop he)

variable {B} {loc : C → ℕ}
def toFlat [Fintype C] [Fintype J] [Fintype L] (S : B.Schedule loc) : B.flat.Run loc where
  ph := S.allPhase
  atC := S.allPut
  inj := S.noClash
  fixed := by
    rintro (j|⟨l,x⟩) c h t
    · exact S.atName _ _ h t
    · exact Option.some.inj h
  asc := by
    rintro (j|⟨l,x⟩) t ht
    · exact S.ascent _ _ ht
    · exact le_rfl

def fromFlat (S : B.flat.Run loc) : B.Schedule loc where
  phase j := S.ph (.inl j)
  put j := S.atC (.inl j)
  atName j := S.fixed (.inl j)
  ascent j := S.asc (.inl j)
  distinct t i j h g e := Sum.inl.inj (S.inj t (.inl i) (.inl j) h g e)
  P l := S.place (B.bundle l)
  avoid := by
    intro t j l x hj h g e
    have he := S.inj t (.inl j) (.inr ⟨l,x⟩) hj ((S.place_due (B.bundle l) _ _).mpr ⟨h,g⟩)
      (e.trans (S.fixed (.inr ⟨l,x⟩) _ rfl t).symm)
    cases he
  separate := by
    intro l k hn x y e h
    obtain ⟨t,a,b,d,g⟩ := (B.cross_iff (fun i => S.place (B.bundle i)) l k hn x y).mp h
    have he := S.clash ((B.bundle l).on x) (((B.bundle k).on y).trans (congrArg some e.symm))
      ((S.place_due _ t x).mpr ⟨a,b⟩) ((S.place_due _ t y).mpr ⟨d,g⟩)
    exact hn (Sigma.mk.inj (Sum.inr.inj he)).1
end Board
end PolyBridge
#print axioms PolyBridge.Flat.Run.const_bundle
#print axioms PolyBridge.Board.fromFlat

namespace PolyBridge
open scoped Classical
lemma projected_sync {D : LinkSpec} (P : LinkPlacement D) {α : Type}
    (f : Fin D.m → α) (g : Fin D.k → α)
    (hd : ∀ r, D.q ∣ P.countAt r)
    (single : ∀ x, f (P.basePhase x) = g x.1) (e u : Fin D.k) : g e = g u := by
  let E := Finset.univ.filter (fun i => g i = g e)
  let R := Finset.univ.filter (fun r => f r = g e)
  have h : D.q ∣ ∑ r ∈ R, P.countAt r := Finset.dvd_sum (fun r _ => hd r)
  have counts (i : Fin D.k) : ∑ r ∈ R, P.endpointCountAt i r =
      if g i = g e then D.blockerCount i else 0 := by
    simp only [LinkPlacement.endpointCountAt,Finset.card_filter]
    rw [Finset.sum_comm]
    simp [R, single,Finset.sum_ite_eq]
  unfold LinkPlacement.countAt at h
  rw [Finset.sum_comm] at h
  simp only [counts,← Finset.sum_filter] at h
  by_contra hn
  have hn' : E ≠ Finset.univ := fun hh => hn (Finset.mem_filter.mp
    (show u ∈ E by rw [hh]; exact Finset.mem_univ _)).2.symm
  apply proper_subsum_not_dvd_prime (desig:=D.desig) D.hq_prime D.hk D.hk_lt_q E
    ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩ hn'
  have hc := Int.natCast_dvd_natCast.mpr h
  simpa [E, LinkSpec.blockerCount, apply_ite Nat.cast] using hc
end PolyBridge
