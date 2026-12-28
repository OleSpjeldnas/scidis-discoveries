import UnaryPinwheelScheduling.Canonical
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Option

noncomputable section
open UnaryPinwheel
namespace PolyBridge
open scoped Classical
set_option linter.unusedSectionVars false

def res {m : ℕ} (h : 0 < m) (t : ℤ) : Fin m :=
  ⟨(t % (m : ℤ)).toNat, by
    have := Int.emod_lt_of_pos t (show (0 : ℤ) < m by omega)
    omega⟩

@[simp] lemma res_cast {m : ℕ} (h : 0 < m) (t : ℤ) :
    ((res h t).val : ℤ) = t % m := by
  have := Int.emod_nonneg t (by omega : (m : ℤ) ≠ 0)
  simp [res, Int.toNat_of_nonneg this]

@[simp] lemma res_fin {m : ℕ} (h : 0 < m) (i : Fin m) : res h i.val = i := by
  apply Fin.ext
  rw [← Int.ofNat_inj, res_cast, Int.emod_eq_of_lt (by omega) (by omega)]

lemma res_eq {m : ℕ} (h : 0 < m) {s t : ℤ} :
    res h s = res h t ↔ s ≡ t [ZMOD (m : ℤ)] := by
  rw [Fin.ext_iff, ← Int.ofNat_inj, res_cast, res_cast]; rfl

lemma mod_prod {a b : ℕ} (hc : a.Coprime b) (s t : ℤ) :
    s ≡ t [ZMOD ((a*b : ℕ) : ℤ)] ↔ s ≡ t [ZMOD (a : ℤ)] ∧ s ≡ t [ZMOD (b : ℤ)] := by
  simp only [Int.modEq_iff_dvd, Int.natCast_dvd]
  exact ⟨fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩,
    fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

/-- A list indexed by a finite type of ordinary jobs and a separate family of
    bundles of named blockers. The bundles have no shared phase constraint. -/
structure Board (C J L : Type) where
  m : ℕ
  hm : 0 < m
  b : J → ℕ
  hb : ∀ j, 0 < b j
  div : ∀ j, b j ∣ m
  d : J → ℕ
  fixed : J → Option C
  spec : L → LinkSpec
  base : ∀ l, (spec l).m = m
  cop : Pairwise (fun l k => (spec l).q.Coprime (spec k).q)
  col : ∀ l, Fin (spec l).k → C
  inj : ∀ l, Function.Injective (col l)

namespace Board
variable {C J L : Type} (B : Board C J L)
abbrev Jobs := J ⊕ (Σ l, (B.spec l).BlockerIdx)
def period : B.Jobs → ℕ
  | .inl j => B.b j
  | .inr ⟨l,_⟩ => (B.spec l).m * (B.spec l).q

def shift : B.Jobs → ℕ
  | .inl j => B.d j
  | .inr _ => 0

lemma pos : ∀ j, 0 < B.period j
  | .inl j => B.hb j
  | .inr ⟨l,_⟩ => Nat.mul_pos (B.spec l).hm (B.spec l).hq_prime.pos

def R (l : L) := res (B.spec l).hm
def V (l : L) := res (B.spec l).hq_prime.pos

/-- Only ordinary phases, integer-day visits and collision and ascent constraints.
    Base and private residues are two coordinates of one unrestricted phase. -/
structure Schedule (loc : C → ℕ) where
  phase : J → ℤ
  put : J → ℤ → C
  atName : ∀ j c, B.fixed j = some c → ∀ t, put j t = c
  ascent : ∀ j t, t ≡ phase j [ZMOD (B.b j : ℤ)] →
    loc (put j (t + B.b j)) ≤ loc (put j t) + B.d j
  distinct : ∀ t j k, t ≡ phase j [ZMOD (B.b j : ℤ)] →
    t ≡ phase k [ZMOD (B.b k : ℤ)] → put j t = put k t → j = k
  P : ∀ l, LinkPlacement (B.spec l)
  avoid : ∀ t j l (x : (B.spec l).BlockerIdx), t ≡ phase j [ZMOD (B.b j : ℤ)] →
    (P l).basePhase x = B.R l t → (P l).privPhase x = B.V l t →
    put j t ≠ B.col l x.1
  separate : ∀ l k, l ≠ k → ∀ (x : (B.spec l).BlockerIdx) (y : (B.spec k).BlockerIdx),
    B.col l x.1 = B.col k y.1 →
    ((P l).basePhase x).val ≠ ((P k).basePhase y).val

-- The final field can be stated with simultaneous due days instead, by CRT.
lemma cross_iff (P : ∀ l, LinkPlacement (B.spec l)) (l k : L)
    (hne : l ≠ k) (x : (B.spec l).BlockerIdx) (y : (B.spec k).BlockerIdx) :
    ((P l).basePhase x).val = ((P k).basePhase y).val ↔
    ∃ t, (P l).basePhase x = B.R l t ∧ (P l).privPhase x = B.V l t ∧
         (P k).basePhase y = B.R k t ∧ (P k).privPhase y = B.V k t := by
  constructor
  · intro h
    have he := (B.base k).trans (B.base l).symm
    obtain ⟨t, ht, hv, hw⟩ := same_base_disjoint_of_coprime (B.spec l).hm
      (B.spec l).hq_prime.pos (B.spec k).hq_prime.pos (B.cop hne)
      (B.spec l).hq_cop_m (by rw [← he]; exact (B.spec k).hq_cop_m)
      ((P l).basePhase x).val ((P l).privPhase x).val ((P k).privPhase y).val
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · exact ((res_eq _).mpr ht |>.trans (res_fin ..)).symm
    · exact ((res_eq _).mpr hv |>.trans (res_fin ..)).symm
    · rw [h, ← he] at ht
      exact ((res_eq _).mpr ht |>.trans (res_fin ..)).symm
    · exact ((res_eq _).mpr hw |>.trans (res_fin ..)).symm
  · rintro ⟨t,h,_,g,_⟩
    rw [h,g]; simp [R,res,B.base]

variable [Fintype C] [Fintype J] [Fintype L]
def Saturated : Prop := ∑ j, (1 : ℚ) / B.period j = Fintype.card C

theorem rate :
    ∑ j, (1 : ℚ) / B.period j = (∑ j, (1 : ℚ) / B.b j) +
      ∑ l, (((B.spec l).k : ℚ) - 1) / B.m := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [period, Finset.sum_const, Finset.card_univ, LinkSpec.card_blockerIdx, nsmul_eq_mul]
  rw [Nat.cast_mul, Nat.cast_sub (by have := (B.spec l).hk; omega), Nat.cast_one,
    Nat.cast_mul, B.base]
  have hm : (B.m : ℚ) ≠ 0 := by exact_mod_cast B.hm.ne'
  have hq : ((B.spec l).q : ℚ) ≠ 0 := by exact_mod_cast (B.spec l).hq_prime.ne_zero
  field_simp

namespace Schedule
variable {B} {loc : C → ℕ} (S : B.Schedule loc)
include S
lemma linkPhase (l : L) (x : (B.spec l).BlockerIdx) : ∃ a : ℤ, ∀ t : ℤ,
    t ≡ a [ZMOD (↑((B.spec l).m * (B.spec l).q : ℕ) : ℤ)] ↔
    (S.P l).basePhase x = B.R l t ∧ (S.P l).privPhase x = B.V l t := by
  obtain ⟨a,h,g⟩ := crt_two_int (B.spec l).hm (B.spec l).hq_prime.pos (B.spec l).hq_cop_m
    ((S.P l).basePhase x).val ((S.P l).privPhase x).val
  refine ⟨a, fun t => ?_⟩
  have h1 : B.R l a = (S.P l).basePhase x := ((res_eq _).mpr h).trans (res_fin ..)
  have h2 : B.V l a = (S.P l).privPhase x := ((res_eq _).mpr g).trans (res_fin ..)
  rw [mod_prod (B.spec l).hq_cop_m, ← h1, ← h2, @eq_comm _ (B.R l a), @eq_comm _ (B.V l a)]
  simp only [R,V,res_eq]

def allPut : B.Jobs → ℤ → C
  | .inl j => S.put j
  | .inr ⟨l,x⟩ => fun _ => B.col l x.1

def allPhase : B.Jobs → ℤ
  | .inl j => S.phase j
  | .inr ⟨l,x⟩ => (S.linkPhase l x).choose

lemma noClash (t : ℤ) (i j : B.Jobs)
    (hi : t ≡ S.allPhase i [ZMOD (B.period i : ℤ)])
    (hj : t ≡ S.allPhase j [ZMOD (B.period j : ℤ)])
    (he : S.allPut i t = S.allPut j t) : i = j := by
  rcases i with i | ⟨l,x⟩ <;> rcases j with j | ⟨k,y⟩
  · exact congrArg Sum.inl (S.distinct _ _ _ hi hj he)
  · obtain ⟨a,b⟩ := (S.linkPhase k y).choose_spec t |>.mp hj
    exact (S.avoid t i k y hi a b he).elim
  · obtain ⟨a,b⟩ := (S.linkPhase l x).choose_spec t |>.mp hi
    exact (S.avoid t j l x hj a b he.symm).elim
  · obtain ⟨a,b⟩ := (S.linkPhase l x).choose_spec t |>.mp hi
    obtain ⟨c,d⟩ := (S.linkPhase k y).choose_spec t |>.mp hj
    by_cases h : l = k
    · subst k
      rcases x with ⟨e,i⟩; rcases y with ⟨f,j⟩
      have hf : e = f := B.inj l he
      subst f
      rw [(S.P l).hdisj e i j (a.trans c.symm) (b.trans d.symm)]
    · exact (S.separate l k h x y he ((B.cross_iff S.P l k h x y).mpr ⟨t,a,b,c,d⟩)).elim

lemma full [Nonempty C] (sat : B.Saturated) (t : ℤ) :
    (∑ j, if t % (B.b j : ℤ) = S.phase j % B.b j then 1 else 0) +
    (∑ l, (S.P l).dueCountAt (B.R l t) (B.V l t)) = Fintype.card C := by
  let e := (Fintype.equivFin B.Jobs).symm
  have hw := Fintype.card_pos (α := C)
  let I : OrdinaryDaily := {
    w := Fintype.card C
    hw := hw
    m := Fintype.card B.Jobs
    b := fun i => B.period (e i)
    hb := fun i => B.pos _
    d := fun _ => Fintype.card C - 1
    hd := fun _ => by omega
    hsat := (Fintype.sum_equiv e _ (fun j => (1 : ℚ) / B.period j) (fun _ => rfl)).trans sat }
  let f := Fintype.equivFin C
  let U : OrdinaryDailySchedule I := {
    phase := fun i => S.allPhase (e i) % (I.b i : ℤ)
    hphase_lo := fun i => Int.emod_nonneg _ (by have := I.hb i; omega)
    hphase_hi := fun i => Int.emod_lt_of_pos _ (by have := I.hb i; omega)
    hour := fun i z => f (S.allPut (e i) z)
    hdistinct := fun z i j hi hj he => e.injective <| S.noClash z _ _ hi hj (f.injective he)
    hascent := fun i z _ => by
      have := (f (S.allPut (e i) (z + I.b i))).isLt
      change (f (S.allPut (e i) (z + I.b i))).val ≤ _ + (Fintype.card C - 1)
      omega }
  let v := fun j => if t % (B.period j : ℤ) = S.allPhase j % B.period j then 1 else 0
  have aux : ∑ j, v j = Fintype.card C :=
    (Fintype.sum_equiv e (fun i => v (e i)) v (fun _ => rfl)).symm.trans
      (ordinaryDailySchedule_due_count_eq_w I U t)
  rw [Fintype.sum_sum_type, Fintype.sum_sigma] at aux
  refine Eq.trans ?_ aux
  apply congrArg (_ + ·)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinkPlacement.dueCountAt, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact if_congr ((S.linkPhase l x).choose_spec t).symm rfl rfl

lemma simultaneous (r : ℤ) (v : L → ℤ) :
    ∃ t : ℤ, t ≡ r [ZMOD (B.m : ℤ)] ∧ ∀ l, t ≡ v l [ZMOD ((B.spec l).q : ℤ)] := by
  let m : Option L → ℕ := fun o => o.elim B.m (fun l => (B.spec l).q)
  let a : Option L → ℤ := fun o => o.elim r v
  have hc (l : L) : B.m.Coprime (B.spec l).q := B.base l ▸ (B.spec l).hq_cop_m
  obtain ⟨t,h⟩ := crt_list_int Finset.univ m a (by
    rintro (_ | l) _
    · exact B.hm
    · exact (B.spec l).hq_prime.pos) (by
    rintro (_ | l) _ (_ | k) _ ne
    · exact (ne rfl).elim
    · exact hc k
    · exact (hc l).symm
    · exact B.cop (fun h => ne (congrArg some h)))
  exact ⟨t,h none (Finset.mem_univ _),fun l => h (some l) (Finset.mem_univ _)⟩

lemma constDue [Nonempty C] (sat : B.Saturated) (l : L) (r : Fin (B.spec l).m)
    (v w : Fin (B.spec l).q) :
    (S.P l).dueCountAt r v = (S.P l).dueCountAt r w := by
  let a := (r.val : ℤ)
  have aux (u : Fin (B.spec l).q) :
      (∑ j, if a % (B.b j : ℤ) = S.phase j % B.b j then 1 else 0) +
        ((S.P l).dueCountAt r u +
        ∑ k ∈ Finset.univ.erase l, (S.P k).dueCountAt (B.R k a) (B.V k 0)) =
      Fintype.card C := by
    obtain ⟨t,ht,hk⟩ := S.simultaneous a (fun k => if k = l then u.val else 0)
    have hb (k : L) : B.R k t = B.R k a :=
      (res_eq _).mpr (Int.ModEq.of_dvd (by rw [B.base]) ht)
    have hd (j : J) : t % (B.b j : ℤ) = a % (B.b j : ℤ) :=
      Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (B.div j)) ht
    have ht1 : B.V l t = u := by
      have h := hk l
      rw [ite_eq_left rfl] at h
      exact ((res_eq _).mpr h).trans (res_fin ..)
    have ht2 : B.R l a = r := res_fin ..
    have h := S.full sat t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at h
    simp only [hd,hb,ht1,ht2] at h
    refine Eq.trans ?_ h
    refine congrArg (_ + ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun k hk' => ?_))
    have hk0 := hk k
    rw [ite_eq_right (Finset.ne_of_mem_erase hk')] at hk0
    rw [show B.V k t = B.V k 0 from (res_eq _).mpr hk0]
  have := aux v
  have := aux w
  omega
end Schedule
end Board
end PolyBridge
