import ScalarMpc.Stack

/-! Finite, two-stack window machines. The input windows are fixed-length and
the simultaneous rewrite preserves their total length. Unequal output lengths
implement head movement. A missing transition uses the excluded state none. -/
namespace ScalarMpc.Register
open Stack
noncomputable section

structure Read (I A : Type) where
  word : I → List A
  inj : Function.Injective word
  width : ∀ i j, (word i).length = (word j).length

structure Write (S A : Type) where
  next : S
  left : List A
  right : List A

structure Machine (S A I J : Type) [Fintype A] where
  l : Read I A
  r : Read J A
  transition : S → I → J → Option (Write S A)
  balance : ∀ s i j w, transition s i j = some w →
    w.left.length+w.right.length = (l.word i).length+(r.word j).length
  blank : A
  hblank : label blank = 0
  observeL : S
  observeR : S

structure Conf (S A : Type) where
  state : S
  left : Stream' A
  right : Stream' A

namespace Machine
variable {S A I J : Type} [Fintype A] (M : Machine S A I J)

def Step (n : ℕ) (x y : Conf S A) : Prop :=
  (x.state = M.observeL → ¬ report M.blank n x.left) ∧
  (x.state = M.observeR → ¬ report M.blank n x.right) ∧
  ∃ i j w u v, M.transition x.state i j = some w ∧
    x.left = cat (M.l.word i) u ∧ x.right = cat (M.r.word j) v ∧
    y = ⟨w.next,cat w.left u,cat w.right v⟩

variable [Fintype S]

def off (s : Option S) := offset 2 s
def pair (s : Option S) (x y : ℝ) : Pt := (x+off s,y)
def boxS (s : Option S) : Band := Band.shift ⟨0,1,by norm_num⟩ (off s)

lemma in_box (s : Option S) {x : ℝ} (h : unit x) : (boxS s).has (x+off s) := by
  apply Band.shift_has
  simpa [Band.has,unit] using h

lemma box_sep : Separated (boxS (S := S)) := by
  intro i j hij
  have hn : label i ≠ label j := fun h => hij (label_inj h)
  simp only [boxS,Band.shift,off]
  rcases lt_or_gt_of_ne hn with h|h
  · left; linarith [offset_lt (by norm_num : (0:ℚ)<2) h]
  · right; linarith [offset_lt (by norm_num : (0:ℚ)<2) h]

lemma pair_eq {s t : Option S} {x y a b : ℝ} (hx : unit x) (ha : unit a)
    (h : pair s x y = pair t a b) : s = t ∧ x = a ∧ y = b := by
  have e := Band.unique box_sep (in_box s hx) ((congrArg Prod.fst h).symm ▸
    (show (boxS t).has (pair t a b).1 from in_box t ha))
  subst t
  simpa [pair] using h

def lb (i : S × I) : Band := (cylinder (M.l.word i.2)).shift (off (some i.1))
def rb (j : J) : Band := cylinder (M.r.word j)

lemma word_bound (l : List A) : -(2:ℚ) ≤ (cylinder l).lo ∧ (cylinder l).hi ≤ 2 := by
  have hl := (pack_unit l (show unit 0 from ⟨le_rfl,zero_le_one⟩)).1
  have hu := (pack_unit l (show unit 1 from ⟨zero_le_one,le_rfl⟩)).2
  simp only [cylinder]
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp
    rw [pack_cast,Rat.cast_zero]; push_cast; linarith
  · apply (Rat.cast_le (K := ℝ)).mp
    rw [pack_cast,Rat.cast_one]; push_cast; linarith

lemma lb_sep : Separated M.lb := by
  have h : Separated (fun i => cylinder (M.l.word i)) :=
    fun i j hij => cylinder_sep (M.l.width i j) (fun e => hij (M.l.inj e))
  have hh := separateBlocks (ι := Option S) _ h (by norm_num : (0:ℚ)<2)
    (fun i => word_bound (M.l.word i))
  rintro ⟨s,i⟩ ⟨t,j⟩ hn
  exact hh (some s,i) (some t,j) (by simpa using hn)

omit [Fintype S] in
lemma rb_sep : Separated M.rb :=
  fun i j hij => cylinder_sep (M.r.width i j) (fun e => hij (M.r.inj e))

lemma input {s : S} {i : I} {j : J} {p : Pt} :
    p ∈ dom M.lb M.rb ((s,i),j) ↔
      ∃ x y, unit x ∧ unit y ∧
        p = pair (some s) (pack (M.l.word i) x) (pack (M.r.word j) y) := by
  constructor
  · rintro ⟨hl,hr⟩
    have hl' : (cylinder (M.l.word i)).has (p.1 - off (some s)) := by
      simp only [Band.has,Band.shift,lb,Rat.cast_add] at hl
      exact ⟨by linarith [hl.1], by linarith [hl.2]⟩
    obtain ⟨x,hx,ex⟩ := unpack hl'
    obtain ⟨y,hy,ey⟩ := unpack hr
    exact ⟨x,y,hx,hy,Prod.ext (sub_eq_iff_eq_add.mp ex) ey⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact ⟨Band.shift_has (pack_mem _ hx) _,pack_mem _ hy⟩

def rewrite (s : S) (i : I) (j : J) : Option S × List A × List A :=
  match M.transition s i j with
  | none => (none,M.l.word i,M.r.word j)
  | some w => (some w.next,w.left,w.right)

omit [Fintype S] in
lemma lengths (s : S) (i : I) (j : J) :
    (M.rewrite s i j).2.1.length + (M.rewrite s i j).2.2.length =
      (M.l.word i).length + (M.r.word j).length := by
  unfold rewrite
  split
  · rfl
  · exact M.balance _ _ _ _ (by assumption)

def table (z : (S × I) × J) : Branch :=
  let s := z.1.1
  let i := z.1.2
  let j := z.2
  let t := M.rewrite s i j
  let a := factor (M.l.word i)/factor t.2.1
  ⟨a,packQ t.2.1 0 + off t.1 - a*(packQ (M.l.word i) 0+off (some s)),
    packQ t.2.2 0 - a⁻¹*packQ (M.r.word j) 0,
    (div_pos (factor_pos _) (factor_pos _)).ne'⟩

lemma table_eq (s : S) (i : I) (j : J) (x y : ℝ) :
    (M.table ((s,i),j)).apply (pair (some s) (pack (M.l.word i) x) (pack (M.r.word j) y)) =
      pair (M.rewrite s i j).1 (pack (M.rewrite s i j).2.1 x) (pack (M.rewrite s i j).2.2 y) := by
  let t := M.rewrite s i j
  have hf : factor t.2.1 * factor t.2.2 = factor (M.l.word i) * factor (M.r.word j) := by
    simp only [factor,← pow_add]; rw [show t.2.1.length+t.2.2.length = _ from M.lengths s i j]
  have hm : (factor (M.l.word i) / factor t.2.1)⁻¹ = factor (M.r.word j) / factor t.2.2 := by
    rw [inv_div,div_eq_div_iff (factor_pos _).ne' (factor_pos _).ne',hf,mul_comm]
  have hp (l : List A) : (factor l:ℝ) ≠ 0 := by exact_mod_cast (factor_pos l).ne'
  simp only [table,Branch.apply,pair,Prod.mk.injEq,pack_linear]
  simp only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,← Rat.cast_inv]
  rw [hm]
  push_cast
  constructor <;> field_simp [hp] <;> ring

def permit (b : A) (n : ℕ) (s : S) (x : ℝ) :=
  x ≤ ((low b n + off (some s):ℚ):ℝ) ∨ ((high b n + off (some s):ℚ):ℝ) ≤ x

lemma permit_iff (b : A) (n : ℕ) (s t : S) {x : ℝ} (hx : unit x) :
    permit b n t (x+off (some s)) ↔ (s=t → ¬ hit b n x) := by
  by_cases h : s=t
  · subst t; simp [permit,hit,imp_iff_not_or]
  · have hn : ¬ hit b n (x+off (some s)-off (some t)) := by
      intro e
      have he := in_box (some t) (hit_unit e)
      rw [sub_add_cancel] at he
      exact h (Option.some.inj (Band.unique box_sep (in_box _ hx) he))
    simp only [permit,Rat.cast_add,h,false_implies,iff_true]
    unfold hit at hn
    push Not at hn
    rcases le_or_gt (x + (off (some s):ℝ)) ((low b n:ℝ) + off (some t)) with ht|ht
    · exact Or.inl ht
    · right; linarith [hn (by linarith)]
