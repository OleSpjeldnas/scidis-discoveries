import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MenuSquare
abbrev Q := {q : ℚ // 0 < q}
def v (x : Q) : ℝ := x.val
lemma vp (x : Q) : 0 < v x := by unfold v; exact_mod_cast x.property
lemma between {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ x : Q, a < v x ∧ v x < b := by
  obtain ⟨q,hq,hb⟩ := exists_rat_btwn h
  exact ⟨⟨q, by exact_mod_cast ha.trans_lt hq⟩,hq,hb⟩

abbrev Row (m : ℕ) := Fin m → Q
abbrev B (m : ℕ) := Finset (Fin m)
variable {m : ℕ}
def load (x : Row m) (S : B m) := ∑ i ∈ S, v (x i)
def cost (x y : Row m) (S : B m) := max (load x S) (load y Sᶜ)
lemma nn (x : Row m) (S : B m) : 0 ≤ load x S :=
  sum_nonneg fun i _ => (vp (x i)).le
lemma one_le {x : Row m} {S : B m} {i : Fin m} (h : i ∈ S) : v (x i) ≤ load x S :=
  single_le_sum (f := fun j => v (x j)) (fun j _ => (vp (x j)).le) h
lemma cap (x : Row m) (S : B m) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ S, v (x i) ≤ t) : load x S ≤ m * t := by
  calc
    _ ≤ ∑ _i ∈ S, t := sum_le_sum h
    _ = (S.card : ℝ) * t := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin m)) ht
lemma addJob (x : Row m) {S : B m} {j : Fin m} (h : j ∉ S) :
    load x (insert j S) = v (x j) + load x S := sum_insert h

structure Rule (m : ℕ) where
  a : Row m → Row m → B m
  p : Row m → Row m → ℝ
  q : Row m → Row m → ℝ
  ds1 : ∀ x y z, p x y - load x (a x y) ≥ p z y - load x (a z y)
  ds2 : ∀ x y z, q x y - load y (a x y)ᶜ ≥ q x z - load y (a x z)ᶜ

namespace Rule
variable (r : Rule m)
lemma wm (x y z : Row m) :
    load y (r.a x z) - load y (r.a x y) ≤ load z (r.a x z) - load z (r.a x y) := by
  have h (w : Row m) (S : B m) : load w S + load w Sᶜ = load w univ :=
    sum_add_sum_compl _ _
  linarith [r.ds2 x y z, r.ds2 x z y, h y (r.a x y), h y (r.a x z),
    h z (r.a x y), h z (r.a x z)]

def Full := ∀ y S, ∃ x, r.a x y = S
open Classical in
def price (y : Row m) (S : B m) :=
  if h : ∃ x, r.a x y = S then r.p h.choose y else 0
def D (y : Row m) (S : B m) (j : Fin m) := r.price y (insert j S) - r.price y S
lemma best (hf : r.Full) (x y : Row m) (S : B m) :
    r.price y S - load x S ≤ r.price y (r.a x y) - load x (r.a x y) := by
  have b := hf y (r.a x y)
  have c := hf y S
  have h := r.ds1 x y c.choose
  have k := r.ds1 b.choose y x
  rw [c.choose_spec] at h
  rw [b.choose_spec] at k
  unfold price
  rw [dite_eq_left c, dite_eq_left b]
  linarith
lemma yes (hf : r.Full) {x y : Row m} {j : Fin m} (h : j ∈ r.a x y) :
    v (x j) ≤ r.D y ((r.a x y).erase j) j := by
  have b := r.best hf x y ((r.a x y).erase j)
  unfold D
  rw [insert_erase h]
  unfold load at b
  linarith [sum_erase_add (r.a x y) (fun i => v (x i)) h]
lemma no (hf : r.Full) {x y : Row m} {j : Fin m} (h : j ∉ r.a x y) :
    r.D y (r.a x y) j ≤ v (x j) := by
  have b := r.best hf x y (insert j (r.a x y))
  rw [addJob x h] at b
  unfold D
  linarith
lemma pos (hf : r.Full) (y : Row m) {S : B m} {j : Fin m} (hj : j ∉ S) :
    0 < r.D y S j := by
  obtain ⟨x,hx⟩ := hf y (insert j S)
  have h := r.yes hf (x := x) (y := y) (j := j) (by simp [hx])
  rw [hx, erase_insert hj] at h
  exact (vp _).trans_le h


lemma order (hf : r.Full) (y z : Row m) (S : B m) (j : Fin m)
    (hj : j ∉ S) (hlt : v (y j) < v (z j)) : r.D y S j ≤ r.D z S j := by
  by_contra! h
  obtain ⟨q,hq,hq'⟩ := between (r.pos hf z hj).le h
  have pick (i : Fin m) : ∃ t : Q, ∀ w ∈ ({y,z} : Finset (Row m)), ∀ U : B m,
      i ∉ U → (if i ∈ S then v t < r.D w U i else r.D w U i < v t) := by
    let A := ({y,z} : Finset (Row m)) ×ˢ (univ.filter fun U : B m => i ∉ U)
    have ne : A.Nonempty := ⟨(y,∅), by simp [A]⟩
    let f := fun a : Row m × B m => r.D a.1 a.2 i
    by_cases hi : i ∈ S
    · obtain ⟨a,ha,hm⟩ := exists_min_image A f ne
      have hp : 0 < f a := r.pos hf _ (mem_filter.mp (mem_product.mp ha).2).2
      obtain ⟨t,_,ht⟩ := between le_rfl hp
      refine ⟨t, fun w hw U hu => ?_⟩
      rw [ite_eq_left hi]
      exact ht.trans_le (hm (w,U) (mem_product.mpr ⟨hw,mem_filter.mpr ⟨mem_univ _,hu⟩⟩))
    · obtain ⟨a,ha,hm⟩ := exists_max_image A f ne
      have hp : 0 < f a := r.pos hf _ (mem_filter.mp (mem_product.mp ha).2).2
      obtain ⟨t,ht,_⟩ := between hp.le (lt_add_one (f a))
      refine ⟨t, fun w hw U hu => ?_⟩
      rw [ite_eq_right hi]
      exact (hm (w,U) (mem_product.mpr ⟨hw,mem_filter.mpr ⟨mem_univ _,hu⟩⟩)).trans_lt ht
  choose t ht using pick
  let x : Row m := Function.update t j q
  have hx : x j = q := by simp [x]
  have shape (w : Row m) (hw : w ∈ ({y,z} : Finset (Row m))) :
      r.a x w = S ∨ r.a x w = insert j S := by
    have away (i : Fin m) (hi : i ≠ j) : i ∈ r.a x w ↔ i ∈ S := by
      have he : x i = t i := Function.update_of_ne hi _ _
      constructor
      · intro ha
        by_contra hb
        have hh := ht i w hw ((r.a x w).erase i) (notMem_erase _ _)
        rw [ite_eq_right hb, ← he] at hh
        exact hh.not_ge (r.yes hf ha)
      · intro hb
        by_contra ha
        have hh := ht i w hw _ ha
        rw [ite_eq_left hb, ← he] at hh
        exact hh.not_ge (r.no hf ha)
    by_cases b : j ∈ r.a x w
    · right; ext i; by_cases hi : i = j
      · simp [hi,b]
      · simp [hi,away i hi]
    · left; ext i; by_cases hi : i = j
      · simp [hi,b,hj]
      · exact away i hi
  rcases shape y (by simp) with hy|hy
  · have b := r.no hf (x:=x) (y:=y) (j:=j) (by rwa [hy])
    rw [hy,hx] at b
    exact hq'.not_ge b
  rcases shape z (by simp) with hz|hz
  · have b := r.wm x y z
    rw [hy,hz,addJob y hj,addJob z hj] at b
    linarith
  · have b := r.yes hf (x:=x) (y:=z) (j:=j) (by simp [hz])
    rw [hz,erase_insert hj,hx] at b
    exact hq.not_ge b

def Small := ∀ e : Q, ∃ y, ∀ S j, j ∉ S → r.D y S j ≤ v e

lemma cross (hf : r.Full) (hs : r.Small) (j : Fin m) (S : B m) (hj : j ∉ S) :
    ∀ y z : Row m, v (y j) < v (z j) →
    r.D y S j ≤ r.D z ∅ j ∧ r.D y ∅ j ≤ r.D z S j := by
  induction S using Finset.induction_on with
  | empty => exact fun y z h => ⟨r.order hf y z _ j hj h,r.order hf y z _ j hj h⟩
  | @insert k S hk ih =>
    simp only [mem_insert,not_or] at hj
    intro y z h
    obtain ⟨b,hb,hb'⟩ := between (vp _).le h
    have approx (e : Q) : ∃ w : Row m, v (w j) = v b ∧
        r.D w (insert k S) j ≤ r.D w S j + v e ∧
        r.D w S j ≤ r.D w (insert k S) j + v e := by
      obtain ⟨u,hu⟩ := hs e
      obtain ⟨a,_,ha⟩ := between le_rfl (vp (u k))
      let w : Row m := fun i => if i = j then b else a
      have hw : v (w k) < v (u k) := by simpa [w,Ne.symm hj.1] using ha
      have hn : k ∉ insert j S := by simp [Ne.symm hj.1,hk]
      have H (T : B m) (ht : k ∉ T) := (r.order hf w u T k ht hw).trans (hu T k ht)
      have I : r.D w (insert k S) j - r.D w S j =
          r.D w (insert j S) k - r.D w S k := by
        unfold D
        rw [insert_comm]
        ring
      refine ⟨w, by simp [w], ?_⟩
      constructor <;> linarith [H S hk,H _ hn,r.pos hf w hk,r.pos hf w hn]
    have hn : j ∉ insert k S := by simp [hj]
    constructor
    · by_contra! bad
      obtain ⟨e,_,he⟩ := between le_rfl (sub_pos.mpr bad)
      obtain ⟨w,hw,hw',_⟩ := approx e
      linarith [r.order hf y w _ j hn (by rwa [hw]), (ih hj.2 w z (by rwa [hw])).1]
    · by_contra! bad
      obtain ⟨e,_,he⟩ := between le_rfl (sub_pos.mpr bad)
      obtain ⟨w,hw,_,hw'⟩ := approx e
      linarith [r.order hf w z _ j hn (by rwa [hw]), (ih hj.2 y w (by rwa [hw])).2]


def cuts (j : Fin m) (c : Q) : Set ℝ :=
  {a | ∃ w, v (w j) < v c ∧ a = r.D w ∅ j}
def threshold (j : Fin m) (c : Q) := sSup (r.cuts j c)
lemma nonempty (j : Fin m) (c : Q) : (r.cuts j c).Nonempty := by
  obtain ⟨t,_,ht⟩ := between le_rfl (vp c)
  exact ⟨_,fun _ => t,ht,rfl⟩
lemma bounded (hf : r.Full) (j : Fin m) (c : Q) : BddAbove (r.cuts j c) := by
  refine ⟨r.D (fun _ => c) ∅ j, ?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact r.order hf _ _ _ _ (notMem_empty _) hw
lemma mono (hf : r.Full) (j : Fin m) (c d : Q) (h : v c ≤ v d) :
    r.threshold j c ≤ r.threshold j d := by
  apply csSup_le_csSup (r.bounded hf j d) (r.nonempty j c)
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w, hw.trans_le h, rfl⟩
open Classical in
def table (x y : Row m) := univ.filter fun j => v (x j) < r.threshold j (y j)
lemma entry (x y : Row m) (j : Fin m) :
    j ∈ r.table x y ↔ v (x j) < r.threshold j (y j) := by simp [table]

lemma stable (hf : r.Full) (hs : r.Small) (j : Fin m) (x y : Q)
    (X Y : ℕ → Row m) (hx : ∀ n, v x < v (X n j)) (hy : ∀ n, v (Y n j) < v y)
    (tx : Tendsto (fun n => v (X n j)) atTop (𝓝 (v x)))
    (ty : Tendsto (fun n => v (Y n j)) atTop (𝓝 (v y))) :
    ∀ᶠ n in atTop, j ∈ r.a (X n) (Y n) ↔ v x < r.threshold j y := by
  by_cases h : v x < r.threshold j y
  · obtain ⟨_,⟨w,hw,rfl⟩,hd⟩ := exists_lt_of_lt_csSup (r.nonempty j y) h
    filter_upwards [tx.eventually (gt_mem_nhds hd),ty.eventually (lt_mem_nhds hw)] with n hn hn'
    refine iff_of_true ?_ h
    by_contra bad
    exact hn.not_ge (((r.cross hf hs j _ bad w (Y n) hn').2).trans (r.no hf bad))
  · filter_upwards with n
    refine iff_of_false (fun a => ?_) h
    obtain ⟨b,hb,hb'⟩ := between (vp _).le (hy n)
    have u := (r.cross hf hs j _ (notMem_erase j (r.a (X n) (Y n))) (Y n) (fun _ => b) hb).1
    exact h ((hx n).trans_le (((r.yes hf a).trans u).trans
      (le_csSup (r.bounded hf j y) ⟨fun _ => b,hb',rfl⟩)))
end Rule

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M : Ω → Rule m} {R : ℝ}
def bill (M : Ω → Rule m) (x y : Row m) (ω : Ω) := cost x y ((M ω).a x y)

/-- On a finite allocation space, integrability of all real observables is
equivalent to measurability of the allocation up to completion. -/
structure Guarantee (μ : Measure Ω) (M : Ω → Rule m) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  obs : ∀ x y (f : B m → ℝ), Integrable (fun ω => f ((M ω).a x y)) μ
  bound : ∀ x y S, (∫ ω, bill M x y ω ∂μ) ≤ R * cost x y S

lemma cheap {ι : Type} [Countable ι] (f : ι → Ω → ℝ)
    (hi : ∀ i, Integrable (f i) μ) (hp : ∀ i ω, 0 ≤ f i ω)
    (hb : ∀ e : ℝ, 0 < e → ∃ i, (∫ ω, f i ω ∂μ) < e) :
    ∀ᵐ ω ∂μ, ∃ i, f i ω < 1 := by
  let g := fun i => (hi i).aestronglyMeasurable.mk (f i)
  have he : ∀ᵐ ω ∂μ, ∀ i, f i ω = g i ω :=
    ae_all_iff.mpr fun i => (hi i).aestronglyMeasurable.ae_eq_mk
  let s := {ω | ∀ i, 1 ≤ g i ω}
  have hs : MeasurableSet s := by
    simp only [s, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
      (hi i).aestronglyMeasurable.measurable_mk
  have hz : μ s = 0 := by
    by_contra bad
    obtain ⟨i,hi'⟩ := hb (μ.real s) (ENNReal.toReal_pos bad (measure_ne_top _ _))
    apply hi'.not_ge
    rw [← integral_indicator_one hs]
    apply integral_mono_ae ((integrable_const (1:ℝ)).indicator hs) (hi i)
    filter_upwards [he] with ω hw
    by_cases h : ω ∈ s
    · rw [Set.indicator_of_mem h, hw i]; exact h i
    · rw [Set.indicator_of_notMem h]; exact hp i ω
  filter_upwards [he, show ∀ᵐ ω ∂μ, ω ∉ s from by simpa [ae_iff] using hz] with ω hw hh
  by_contra! bad
  exact hh fun i => by rw [← hw i]; exact bad i

omit [MeasurableSpace Ω] in
lemma bill_nn (M : Ω → Rule m) (x y : Row m) (ω : Ω) : 0 ≤ bill M x y ω :=
  (nn _ _).trans (le_max_left _ _)

omit [IsProbabilityMeasure μ] in
lemma bi (H : Guarantee μ M R) (x y : Row m) : Integrable (bill M x y) μ := H.obs x y (cost x y)

lemma attainable (H : Guarantee μ M R) (y : Row m) (S : B m) :
    ∀ᵐ ω ∂μ, ∃ x, (M ω).a x y = S := by
  obtain ⟨k,hk⟩ : ∃ k : Q, ∀ i, v k < v (y i) := by
    obtain ⟨i,_,hi⟩ := exists_min_image (insert (⟨1,by decide⟩ : Q) (univ.image y)) v
      (insert_nonempty _ _)
    obtain ⟨k,_,hk⟩ := between le_rfl (vp i)
    exact ⟨k,fun j => hk.trans_le (hi _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))))⟩
  let x (p : Q × {b : Q // v k ≤ v b}) : Row m := fun i => if i ∈ S then p.1 else p.2.val
  let z (p : Q × {b : Q // v k ≤ v b}) : Row m := fun i => if i ∈ S then k else p.1
  let f (p : Q × {b : Q // v k ≤ v b}) (ω : Ω) := bill M (x p) y ω / v p.2.val + bill M (x p) (z p) ω / v k
  have good : ∀ᵐ ω ∂μ, ∃ p, f p ω < 1 := by
    apply cheap
    · exact fun p => ((bi H (x p) y).div_const _).add
        ((bi H (x p) (z p)).div_const _)
    · exact fun p ω => add_nonneg (div_nonneg (bill_nn ..) (vp _).le)
        (div_nonneg (bill_nn ..) (vp _).le)
    intro e he
    let L := R * cost (fun _ => k) y ∅
    obtain ⟨a,_,ha⟩ := between le_rfl (show 0 < e / 2 * v k / (R * m + 1) from
      div_pos (mul_pos (half_pos he) (vp k)) (by have := H.nonneg; positivity))
    obtain ⟨b,hb,_⟩ := between ((vp k).le.trans (le_max_left _ (L / (e/2)))) (lt_add_one _)
    let p : Q × {b : Q // v k ≤ v b} := (a,⟨b,(le_max_left _ _).trans hb.le⟩)
    refine ⟨p, ?_⟩
    unfold f
    rw [integral_add ((bi H (x p) y).div_const _)
      ((bi H (x p) (z p)).div_const _), integral_div, integral_div]
    rw [← add_halves e]
    apply add_lt_add
    · apply (div_lt_iff₀ (vp b)).mpr
      have hh := (div_lt_iff₀ (half_pos he)).mp ((le_max_right _ _).trans_lt hb)
      have hl : cost (x p) y ∅ = cost (fun _ => k) y ∅ := by simp [cost,load]
      rw [mul_comm]
      exact (H.bound _ _ ∅).trans_lt (by rw [hl]; exact hh)
    · apply (div_lt_iff₀ (vp k)).mpr
      have hc : cost (x p) (z p) S ≤ m * v a := by
        apply max_le
        · apply cap _ _ (vp a).le; intro i hi; simp [x,p,hi]
        · apply cap _ _ (vp a).le; intro i hi; simp [z,p,mem_compl.mp hi]
      have h := (lt_div_iff₀ (show 0 < R * m + 1 by have := H.nonneg; positivity)).mp ha
      exact ((H.bound _ _ S).trans (mul_le_mul_of_nonneg_left hc H.nonneg)).trans_lt
        (by linarith [vp a])
  filter_upwards [good] with ω h
  obtain ⟨p,hp⟩ := h
  let r := M ω
  have h1 : cost (x p) y (r.a (x p) y) < v p.2.val :=
    (div_lt_one (vp _)).mp (lt_of_le_of_lt (le_add_of_nonneg_right
      (div_nonneg (bill_nn ..) (vp _).le)) hp)
  have h2 : cost (x p) (z p) (r.a (x p) (z p)) < v k :=
    (div_lt_one (vp _)).mp (lt_of_le_of_lt (le_add_of_nonneg_left
      (div_nonneg (bill_nn ..) (vp _).le)) hp)
  have sub : r.a (x p) y ⊆ S := by
    intro i hi
    by_contra hn
    have hh := (one_le (x:=x p) hi).trans_lt ((max_lt_iff.mp h1).1)
    simp [x,hn] at hh
  have sup : S ⊆ r.a (x p) (z p) := by
    intro i hi
    by_contra hn
    have hh := (one_le (x:=z p) (mem_compl.mpr hn)).trans_lt ((max_lt_iff.mp h2).2)
    simp [z,hi] at hh
  refine ⟨x p, Subset.antisymm sub ?_⟩
  intro i hi
  by_contra miss
  -- Outside S, the second test must also exclude expensive first-row entries.
  have out : r.a (x p) (z p) ⊆ S := by
    intro j hj
    by_contra hj'
    have hh := (one_le (x:=x p) hj).trans_lt ((max_lt_iff.mp h2).1)
    simp [x,hj'] at hh
    exact hh.not_ge p.2.property
  have w := r.wm (x p) y (z p)
  rw [Subset.antisymm out sup] at w
  have lt : ∑ j ∈ S \ r.a (x p) y, v (z p j) < ∑ j ∈ S \ r.a (x p) y, v (y j) := by
    have l (j) (h : j ∈ S \ r.a (x p) y) : v (z p j) < v (y j) := by
      simpa [z,(mem_sdiff.mp h).1] using hk j
    exact sum_lt_sum (fun j h => (l j h).le) ⟨i,mem_sdiff.mpr ⟨hi,miss⟩,l i (mem_sdiff.mpr ⟨hi,miss⟩)⟩
  unfold load at w
  linarith [sum_sdiff sub (f:=fun j => v (y j)),sum_sdiff sub (f:=fun j => v (z p j))]

lemma vanishing (H : Guarantee μ M R) (e : Q) :
    ∀ᵐ ω ∂μ, ∃ x y : Row m, (M ω).a x y = ∅ ∧ load x univ ≤ v e := by
  obtain ⟨a,_,ha⟩ := between le_rfl (div_pos (vp e) (show 0 < (m:ℝ)+1 by positivity))
  let x : Row m := fun _ => a
  let y := fun b : Q => (fun _ : Fin m => b)
  have h : ∀ᵐ ω ∂μ, ∃ b, bill M x (y b) ω / v a < 1 := by
    apply cheap _ (fun b => (bi H x (y b)).div_const _) (fun _ _ =>
      div_nonneg (bill_nn ..) (vp a).le)
    intro t ht
    have hp : 0 < R*m+1 := by have := H.nonneg; positivity
    obtain ⟨b,_,hb⟩ := between le_rfl (div_pos (mul_pos ht (vp a)) hp)
    refine ⟨b,?_⟩
    rw [integral_div, div_lt_iff₀ (vp a)]
    have hc : cost x (y b) ∅ ≤ m * v b := by
      apply max_le
      · simp [load]; exact mul_nonneg (Nat.cast_nonneg _) (vp b).le
      · exact cap _ _ (vp b).le fun _ _ => le_rfl
    apply ((H.bound _ _ ∅).trans (mul_le_mul_of_nonneg_left hc H.nonneg)).trans_lt
    linarith [(lt_div_iff₀ hp).mp hb,vp b]
  filter_upwards [h] with ω hw
  obtain ⟨b,hb⟩ := hw
  refine ⟨x,y b,?_,(cap x _ (vp a).le (fun _ _ => le_rfl)).trans ?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact ((div_lt_one (vp a)).mp hb).not_ge
      ((one_le (x:=x) hi).trans (le_max_left _ _))
  · linarith [(lt_div_iff₀ (by positivity : 0 < (m:ℝ)+1)).mp ha,vp a]

lemma good (H : Guarantee μ M R) : ∀ᵐ ω ∂μ, (M ω).Full ∧ (M ω).Small := by
  have hf : ∀ᵐ ω ∂μ, (M ω).Full :=
    ae_all_iff.mpr fun y => ae_all_iff.mpr fun S => attainable H y S
  filter_upwards [hf, ae_all_iff.mpr (vanishing H)] with ω hw hv
  refine ⟨hw, fun e => ?_⟩
  obtain ⟨x,y,hx,he⟩ := hv e
  refine ⟨y, fun S j _ => ?_⟩
  obtain ⟨z,hz⟩ := hw y S
  have h := (M ω).best hw z y ∅
  have k := (M ω).best hw x y (insert j S)
  rw [hz] at h
  rw [hx] at k
  have c : load x (insert j S) ≤ load x univ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (vp (x i)).le
  have l (t : Row m) : load t ∅ = 0 := by simp [load]
  unfold Rule.D
  linarith [l x,l z,nn z S]

def eps (n : ℕ) : Q := ⟨1 / ((n:ℚ)+1),by positivity⟩
lemma elim_eps : Tendsto (fun n => v (eps n)) atTop (𝓝 0) := by
  simpa [v,eps] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
def up (n : ℕ) (x : Q) : Q := ⟨x.val + (eps n).val, add_pos x.property (eps n).property⟩
def down (n : ℕ) (y : Q) : Q := ⟨y.val / (1 + (eps n).val),
  div_pos y.property (add_pos zero_lt_one (eps n).property)⟩
lemma vu (n : ℕ) (x : Q) : v (up n x) = v x + v (eps n) := by simp [v,up]
lemma vd (n : ℕ) (x : Q) : v (down n x) = v x / (1 + v (eps n)) := by simp [v,down]
lemma dl (n : ℕ) (x : Q) : v (down n x) < v x := by
  rw [vd]; exact div_lt_self (vp x) (lt_add_of_pos_right _ (vp _))

theorem locality (H : Guarantee μ M R) :
    ∀ᵐ ω ∂μ, (∀ j c d, v c ≤ v d → (M ω).threshold j c ≤ (M ω).threshold j d) ∧
      ∀ x y : Row m, ∀ᶠ n in atTop,
        (M ω).a (up n ∘ x) (down n ∘ y) = (M ω).table x y := by
  filter_upwards [good H] with ω h
  refine ⟨(M ω).mono h.1,fun x y => ?_⟩
  have all (j : Fin m) : ∀ᶠ n in atTop,
      j ∈ (M ω).a (up n ∘ x) (down n ∘ y) ↔ j ∈ (M ω).table x y := by
    simp only [Rule.entry]
    apply (M ω).stable h.1 h.2
    · intro n; simp [vu,vp]
    · exact fun n => dl n _
    · simpa [vu] using (tendsto_const_nhds (x:=v (x j))).add elim_eps
    · simpa [vd, Pi.div_def, Pi.add_def] using (tendsto_const_nhds (x:=v (y j))).div
        ((tendsto_const_nhds (x:=(1:ℝ))).add elim_eps) (by norm_num)
  filter_upwards [eventually_all.mpr all] with n hn
  exact Finset.ext hn

lemma transfer (H : Guarantee μ M R) (x y : Row m) (f : B m → ℝ) :
    Integrable (fun ω => f ((M ω).table x y)) μ ∧
    Tendsto (fun n => ∫ ω, f ((M ω).a (up n ∘ x) (down n ∘ y)) ∂μ)
      atTop (𝓝 (∫ ω, f ((M ω).table x y) ∂μ)) := by
  let F (n : ℕ) (ω : Ω) := f ((M ω).a (up n ∘ x) (down n ∘ y))
  let g (ω : Ω) := f ((M ω).table x y)
  obtain ⟨s,_,hs⟩ := exists_max_image (univ : Finset (B m)) (fun S => ‖f S‖) univ_nonempty
  have hm (n) : AEStronglyMeasurable (F n) μ :=
    (H.obs (up n ∘ x) (down n ∘ y) f).aestronglyMeasurable
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [locality H] with ω h
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [h.2 x y] with n hn
    exact congrArg f hn
  exact ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae _ hm ht) (‖f s‖)
      (Eventually.of_forall fun _ => hs _ (mem_univ _)),
    tendsto_integral_of_dominated_convergence (fun _ => ‖f s‖) hm (integrable_const _)
      (fun _ => Eventually.of_forall fun _ => hs _ (mem_univ _)) ht⟩

lemma tableBound (H : Guarantee μ M R) (x y : Row m) (T : B m) :
    (∫ ω, cost x y ((M ω).table x y) ∂μ) ≤ R * cost x y T := by
  have tl := (transfer H x y (cost x y)).2
  have tr : Tendsto (fun n => (1+v (eps n)) * (R * (cost x y T + m*v (eps n))))
      atTop (𝓝 (R * cost x y T)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add elim_eps).mul
      (((tendsto_const_nhds (x:=(cost x y T))).add (elim_eps.const_mul (m:ℝ))).const_mul R)
  apply le_of_tendsto_of_tendsto tl tr
  filter_upwards with n
  let X := up n ∘ x
  let Y := down n ∘ y
  let e := v (eps n)
  have he : 0 < e := vp _
  have hp : 1 ≤ 1+e := by linarith
  have A (S : B m) : load X S = load x S + S.card*e := by simp [X,load,vu,sum_add_distrib,e]
  have B' (S : B m) : load Y S = load y S / (1+e) := by simp [Y,load,vd,sum_div,e]
  have c : cost X Y T ≤ cost x y T + m*e := by
    apply max_le
    · rw [A]; exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (card_le_univ T).trans_eq (Fintype.card_fin m)) he.le)
    · rw [B']; exact (div_le_self (nn ..) hp).trans ((le_max_right _ _).trans
        (le_add_of_nonneg_right (by positivity)))
  refine le_trans (b := (1+e)*(∫ ω, bill M X Y ω ∂μ)) ?_
    (mul_le_mul_of_nonneg_left ((H.bound _ _ T).trans
      (mul_le_mul_of_nonneg_left c H.nonneg)) (by positivity))
  rw [← integral_const_mul]
  apply integral_mono (H.obs X Y (cost x y)) ((bi H X Y).const_mul _)
  intro ω
  let S := (M ω).a X Y
  change cost x y S ≤ (1+e)*cost X Y S
  apply max_le
  · exact le_trans (by rw [A]; exact le_add_of_nonneg_right (by positivity) : load x S ≤ load X S)
      ((le_max_left _ _).trans (le_mul_of_one_le_left ((nn ..).trans (le_max_left _ _)) hp))
  · rw [← div_le_iff₀' (by positivity : 0 < 1+e),← B']
    exact le_max_right _ _

def pad (i j : Fin m) (a b e : Q) : Row m := fun k =>
  if k = i then a else if k = j then b else e
def two (i j : Fin m) (a b : Q) (S : B m) : ℝ :=
  (if i ∈ S then v a else 0) + (if j ∈ S then v b else 0)
lemma padding {i j : Fin m} (h : i ≠ j) (a b e : Q) (S : B m) :
    two i j a b S ≤ load (pad i j a b e) S ∧
    load (pad i j a b e) S ≤ two i j a b S + m * v e := by
  have eq : load (pad i j a b e) S =
      two i j a b S + load (pad i j a b e) (S \ {i,j}) := by
    have aux : load (pad i j a b e) (S ∩ {i,j}) = two i j a b S := by
      rw [inter_comm, ← filter_mem_eq_inter]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [load,two,filter_insert,filter_singleton,hi,hj,h,h.symm,pad]
    rw [← aux]
    exact (sum_inter_add_sum_sdiff S {i,j} (fun k => v (pad i j a b e k))).symm
  rw [eq]
  refine ⟨le_add_of_nonneg_right (nn ..),add_le_add le_rfl (cap _ _ (vp e).le ?_)⟩
  intro k hk
  have hh := (mem_sdiff.mp hk).2
  simp only [mem_insert,mem_singleton,not_or] at hh
  simp [pad,hh.1,hh.2]

def pair (i j : Fin m) (a b c d : Q) (S : B m) :=
  max (two i j a b S) (two i j c d Sᶜ)
def test (r : Rule m) (i j : Fin m) (a b c d e : Q) :=
  pair i j a b c d (r.table (pad i j a b e) (pad i j c d e))

lemma pairBound (H : Guarantee μ M R) {i j : Fin m} (h : i ≠ j)
    (a b c d : Q) (T : B m) (f : Ω → ℝ)
    (hf : ∀ ω e, f ω = test (M ω) i j a b c d e) :
    Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ R * pair i j a b c d T := by
  have hi : Integrable f μ := by
    rw [show f = fun ω => test (M ω) i j a b c d a from funext (fun ω => hf ω a)]
    exact (transfer H _ _ _).1
  refine ⟨hi, ?_⟩
  have ht : Tendsto (fun n => R*(pair i j a b c d T + m*v (eps n))) atTop
      (𝓝 (R*pair i j a b c d T)) := by
    simpa using (((tendsto_const_nhds (x:=pair i j a b c d T)).add
      (elim_eps.const_mul (m:ℝ))).const_mul R)
  apply ge_of_tendsto ht
  filter_upwards with n
  let x := pad i j a b (eps n)
  let y := pad i j c d (eps n)
  apply le_trans _ ((tableBound H x y T).trans (mul_le_mul_of_nonneg_left _ H.nonneg))
  · apply integral_mono hi (transfer H x y (cost x y)).1
    intro ω
    rw [hf ω (eps n)]
    exact max_le_max (padding h ..).1 (padding h ..).1
  · unfold pair
    rw [← max_add_add_right]
    exact max_le_max (padding h ..).2 (padding h ..).2

def D : Q := ⟨1,by decide⟩
def X : Q := ⟨6/5,by norm_num⟩
def bit (r : Rule m) (i : Fin m) (a b : Q) : ℝ :=
  if v a < r.threshold i b then 1 else 0
def route (r : Rule m) (s : Bool) (i : Fin m) (a : Q) : ℝ :=
  if s then 1 - bit r i D a else bit r i a D
lemma binary (r : Rule m) (s : Bool) (i : Fin m) (a : Q) :
    route r s i a = 0 ∨ route r s i a = 1 := by
  cases s
  · by_cases H : v a < r.threshold i D <;> simp [route,bit,H]
  · by_cases H : v D < r.threshold i a <;> simp [route,bit,H]

def poly (a b : Q) (u w : ℝ) :=
  2 + (v a - 2)*u + (v b - 2)*w + 2*u*w

lemma costs (H : Guarantee μ M R) {i j : Fin m} (h : i ≠ j)
    (a b : Q) (ha : 1 ≤ v a) (hb : 1 ≤ v b) (s : Bool) :
    let f := fun ω => poly a b (route (M ω) s i a) (route (M ω) s j b)
    Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ R * v a := by
  have hd : v D = 1 := by norm_num [D,v]
  cases s
  · have he : pair i j a b D D {i} = v a := by
      simp [pair,two,hd,h.symm,max_eq_left ha]
    rw [← he]
    apply pairBound H h
    intro ω e
    simp only [test,pair,two,mem_compl,Rule.entry,route,bit,poly,pad,
      Bool.false_eq_true, h.symm, ↓reduceIte, hd]
    split_ifs <;> rw [max_def] <;> split <;> linarith
  · have he : pair i j D D a b {j} = v a := by
      simp [pair,two,hd,h,max_eq_right ha]
    rw [← he]
    apply pairBound H h
    intro ω e
    simp only [test,pair,two,mem_compl,Rule.entry,route,bit,poly,pad,
      h.symm, ↓reduceIte, hd]
    split_ifs <;> rw [max_def] <;> split <;> linarith


def score (r : Rule m) (s : Bool) (i j : Fin m) : ℝ :=
  40 * poly D D (route r s i D) (route r s j D) +
  20 * poly D X (route r s i D) (route r s j X) +
  (5/2) * poly X X (route r s i X) (route r s j X)

def charge (r : Rule m) (s : Bool) (i j : Fin m) : ℝ :=
  if i = j then 130 else score r s i j

lemma diagonal (r : Rule m) (s : Bool) (i j : Fin m) :
    score r s i j ≤ charge r s i j := by
  by_cases h : i = j
  · subst j
    unfold charge score poly
    rw [ite_eq_left rfl]
    rcases binary r s i D with hd|hd <;> rcases binary r s i X with hx|hx <;>
      rw [hd,hx] <;> norm_num [D,X,v]
  · simp [charge,h]

lemma chargeBound (H : Guarantee μ M R) (s : Bool) (i j : Fin m) :
    Integrable (fun ω => charge (M ω) s i j) μ ∧
    (∫ ω, charge (M ω) s i j ∂μ) ≤ (if i = j then 130 else 63*R) := by
  by_cases h : i = j
  · simp [charge,h]
  have hd : v D = 1 := by norm_num [D,v]
  have hx : v X = 6/5 := by norm_num [X,v]
  have hb : 1 ≤ v X := by rw [hx]; norm_num
  obtain ⟨ai,aa⟩ := costs H h D D hd.ge hd.ge s
  obtain ⟨bi',bb⟩ := costs H h D X hd.ge hb s
  obtain ⟨ci,cc⟩ := costs H h X X hb hb s
  simp only [charge,h,↓reduceIte,score]
  have p := ai.const_mul (40:ℝ)
  have q := bi'.const_mul (20:ℝ)
  have t := ci.const_mul (5/2:ℝ)
  refine ⟨(p.add q).add t,?_⟩
  have e := integral_add (p.add q) t
  simp only [Pi.add_apply, integral_add p q, integral_const_mul] at e
  rw [e]
  rw [hd] at aa bb
  rw [hx] at cc
  linarith

lemma square (r : Rule m) (s : Bool) :
    let d := ∑ i, route r s i D
    let p := ∑ i, route r s i X
    (∑ i, ∑ j, score r s i j) =
      95*(m:ℝ)^2 - 20*m*(d-m/2) + 5*(4*(d-m/2)+p)^2 := by
  have hd : v D = 1 := by norm_num [D,v]
  have hx : v X = 6/5 := by norm_num [X,v]
  dsimp only
  simp only [score,poly,hd,hx,sum_add_distrib,← mul_sum,← sum_mul,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def total (r : Rule m) (s : Bool) := ∑ i, ∑ j, charge r s i j

lemma pointwise (r : Rule m) : 190*(m:ℝ)^2 ≤ total r false + total r true := by
  have a (s : Bool) : 95*(m:ℝ)^2 - 20*m*((∑ i,route r s i D)-m/2) ≤ total r s := by
    refine le_trans (b:=∑ i,∑ j,score r s i j) ?_
      (sum_le_sum fun i _ => sum_le_sum fun j _ => diagonal r s i j)
    rw [square]
    exact le_add_of_nonneg_right (by positivity)
  have u : (∑ i, route r true i D) = m - ∑ i, route r false i D := by
    simp [route,sum_sub_distrib]
  have ht := a true
  rw [u] at ht
  linarith [a false]

omit [IsProbabilityMeasure μ] in
lemma addBounds {ι : Type} [Fintype ι] (f : ι → Ω → ℝ) (b : ι → ℝ)
    (h : ∀ i, Integrable (f i) μ ∧ (∫ ω, f i ω ∂μ) ≤ b i) :
    Integrable (fun ω => ∑ i, f i ω) μ ∧ (∫ ω, ∑ i, f i ω ∂μ) ≤ ∑ i, b i := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact sum_le_sum fun i _ => (h i).2

lemma totalBound (H : Guarantee μ M R) (s : Bool) :
    Integrable (fun ω => total (M ω) s) μ ∧
    (∫ ω, total (M ω) s ∂μ) ≤ m*(130+((m:ℝ)-1)*(63*R)) := by
  let b (i j : Fin m) := if i = j then (130:ℝ) else 63*R
  have eq (i : Fin m) : ∑ j, b i j = 130+((m:ℝ)-1)*(63*R) := by
    have e (j) : b i j = (if i = j then 130 - 63*R else 0) + 63*R := by
      unfold b; split <;> ring
    simp only [e,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    ring
  have hi (i : Fin m) := addBounds (μ:=μ) (fun j ω => charge (M ω) s i j)
    (b i) (chargeBound H s i)
  have h := addBounds (μ:=μ) (fun i ω => ∑ j, charge (M ω) s i j)
    (fun i => ∑ j, b i j) hi
  simpa [eq,total,mul_add] using h

theorem fixedBound (H : Guarantee μ M R) (hm : 2 ≤ m) :
    95*(m:ℝ)-130 ≤ 63*((m:ℝ)-1)*R := by
  obtain ⟨a,ha⟩ := totalBound H false
  obtain ⟨b,hb⟩ := totalBound H true
  have he := integral_mono (μ:=μ) (integrable_const (190*(m:ℝ)^2)) (a.add b)
    (fun ω => pointwise (M ω))
  simp only [Pi.add_apply, integral_add a b,integral_const,probReal_univ,one_smul] at he
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  apply le_of_mul_le_mul_left _ hp
  linarith

/-- The original domain. S is machine one's bundle, its complement goes to two. -/
abbrev Report (m : ℕ) := Fin m → {x : ℝ // 0 ≤ x}
def work (x : Report m) (S : B m) := ∑ i ∈ S, (x i).val
def span (x y : Report m) (S : B m) := max (work x S) (work y Sᶜ)
structure Mechanism (m : ℕ) where
  assign : Report m → Report m → B m
  pay1 : Report m → Report m → ℝ
  pay2 : Report m → Report m → ℝ
  truthful1 : ∀ x y z, pay1 x y - work x (assign x y) ≥ pay1 z y - work x (assign z y)
  truthful2 : ∀ x y z, pay2 x y - work y (assign x y)ᶜ ≥ pay2 x z - work y (assign x z)ᶜ

def embed (x : Row m) : Report m := fun i => ⟨v (x i),(vp _).le⟩
def restrictRule (A : Mechanism m) : Rule m where
  a x y := A.assign (embed x) (embed y)
  p x y := A.pay1 (embed x) (embed y)
  q x y := A.pay2 (embed x) (embed y)
  ds1 x y z := A.truthful1 (embed x) (embed y) (embed z)
  ds2 x y z := A.truthful2 (embed x) (embed y) (embed z)

structure Achieves (μ : Measure Ω) (A : Ω → Mechanism m) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  measurable : ∀ (x y : Row m) (S : B m),
    MeasurableSet {ω | (A ω).assign (embed x) (embed y) = S}
  defined : ∀ x y, Integrable (fun ω => span x y ((A ω).assign x y)) μ
  expected : ∀ (x y : Report m) (S : B m),
    (∫ ω, span x y ((A ω).assign x y) ∂μ) ≤ R * span x y S

lemma restriction {A : Ω → Mechanism m} (h : Achieves μ A R) :
    Guarantee μ (restrictRule ∘ A) R := by
  refine ⟨h.nonneg,?_,fun x y S => h.expected (embed x) (embed y) S⟩
  intro x y f
  let a := fun ω => (A ω).assign (embed x) (embed y)
  let F (S : B m) := {ω | a ω = S}.indicator (fun _ => f S)
  have eq : (fun ω => f (a ω)) = fun ω => ∑ S, F S ω := by
    funext ω
    rw [sum_eq_single (a ω)]
    · simp [F]
    · intro S _ hs; simp [F,Ne.symm hs]
    · simp
  change Integrable (fun ω => f (a ω)) μ
  rw [eq]
  exact integrable_finsetSum _ fun S _ => (integrable_const _).indicator (h.measurable x y S)

universe u
def feasible (m : ℕ) (R : ℝ) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (A : Ω → Mechanism m), Achieves μ A R

theorem jobBound (h : feasible.{u} m R) (hm : 2 ≤ m) :
    (95*(m:ℝ)-130)/(63*((m:ℝ)-1)) ≤ R := by
  obtain ⟨Ω,inst,μ,prob,A,H⟩ := h
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [div_le_iff₀' (by linarith : (0:ℝ) < 63*((m:ℝ)-1))]
  exact fixedBound (restriction H) hm

def uniform (R : ℝ) : Prop := ∀ m : ℕ, 1 ≤ m → feasible.{u} m R
theorem uniformBound (h : uniform.{u} R) : 95/63 ≤ R := by
  by_contra! bad
  have hp : 0 < 95-63*R := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((130-63*R)/(95-63*R))
  obtain ⟨Ω,inst,μ,prob,M,H⟩ := h (n+2) (by omega)
  have b := fixedBound (restriction H) (by omega)
  push_cast at b
  linarith [(div_lt_iff₀ hp).mp hn]

theorem separation {U Rstar : ℝ} (hu : IsGLB {r : ℝ | uniform.{u} r} U)
    (li : Rstar < 15059957054363210457/10000000000000000000) :
    95/63 ≤ U ∧ Rstar < 95/63 := by
  exact ⟨hu.2 (fun _ h => uniformBound h),li.trans (by norm_num)⟩
end MenuSquare
