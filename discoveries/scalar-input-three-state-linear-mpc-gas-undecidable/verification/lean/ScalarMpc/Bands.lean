import ScalarMpc.Shear
import ScalarMpc.Cycle

/-! Rational interval tests and simultaneous interpolation, without ordering the
index type. A tapered affine function for each interval vanishes on every other
interval, so these functions may be added in any order. -/
namespace ScalarMpc.Register
open Clock ClockBridge
noncomputable section

structure Band where
  lo : ℚ
  hi : ℚ
  good : lo ≤ hi

def Band.has (b : Band) (x : ℝ) := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)
def Band.shift (b : Band) (c : ℚ) : Band := ⟨b.lo+c,b.hi+c,by linarith [b.good]⟩
lemma Band.shift_has {b : Band} {x : ℝ} (h : b.has x) (c : ℚ) :
    (b.shift c).has (x+c) := by
  simp [Band.has, Band.shift, h.1, h.2]

variable {ι : Type} [Fintype ι]

def Separated (b : ι → Band) : Prop :=
  ∀ i j, i ≠ j → (b i).hi < (b j).lo ∨ (b j).hi < (b i).lo

lemma testAll {α : Type} [Fintype α] (P : α → ℝ → Prop)
    (h : ∀ i, Builds (testR (P i))) : Builds (testR (fun x => ∀ i, P i x)) := by
  classical
  suffices ∀ s : Finset α, Builds (testR (fun x => ∀ i ∈ s, P i x)) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have he : testR (fun x => ∀ i ∈ (∅ : Finset α), P i x) = skip := by
      apply equal <;> simp [testR, skip, total]
    rw [he]; exact buildSkip
  | @insert i s _ ih => simpa using buildAnd (h i) ih

lemma testUnion [Nonempty ι] (b : ι → Band) :
    Builds (testR (fun x => ∃ i, (b i).has x)) := by
  classical
  obtain ⟨l,_,hl⟩ := Finset.exists_min_image Finset.univ (fun i => (b i).lo) Finset.univ_nonempty
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ (fun i => (b i).hi) Finset.univ_nonempty
  let P (s : Finset ι) (x : ℝ) := (∃ i ∈ s, x ≤ ((b i).hi : ℝ)) ∨
      ∃ i ∈ sᶜ, ((b i).lo : ℝ) ≤ x
  have h : ∀ s : Finset ι, Builds (testR (fun x =>
      (((b l).lo:ℝ) ≤ x ∧ x ≤ ((b u).hi:ℝ)) ∧ P s x)) := by
    intro s
    have hi := buildInterval (b l).lo (b u).hi
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi',hm⟩ := Finset.exists_max_image s (fun i => (b i).hi) hs
      by_cases ht : sᶜ.Nonempty
      · obtain ⟨j,hj',hn⟩ := Finset.exists_min_image sᶜ (fun j => (b j).lo) ht
        have he : P s = fun x => x ≤ ((b i).hi:ℝ) ∨ ((b j).lo:ℝ) ≤ x := by
          funext x; apply propext
          constructor
          · rintro (⟨k,hk,hx⟩|⟨k,hk,hx⟩)
            · exact Or.inl (hx.trans (by exact_mod_cast hm k hk))
            · exact Or.inr (le_trans (by exact_mod_cast hn k hk) hx)
          · exact Or.imp (fun hx => ⟨_,hi',hx⟩) (fun hx => ⟨_,hj',hx⟩)
        rw [he]; exact buildAnd hi (buildGap _ _)
      · have hsub : ∀ x : ℝ, x ≤ ((b u).hi:ℝ) → P s x := by
          intro x hx
          exact Or.inl ⟨u,by by_contra h; exact ht ⟨u,Finset.mem_compl.mpr h⟩,hx⟩
        convert hi using 2
        funext x; exact propext (and_iff_left_of_imp (fun h => hsub x h.2))
    · have hsub : ∀ x : ℝ, ((b l).lo:ℝ) ≤ x → P s x := by
        intro x hx
        exact Or.inr ⟨l,Finset.mem_compl.mpr (fun h => hs ⟨l,h⟩),hx⟩
      convert hi using 2
      funext x; exact propext (and_iff_left_of_imp (fun h => hsub x h.1))
  have he : (fun x => ∃ i, (b i).has x) = fun x =>
      ∀ s, (((b l).lo:ℝ) ≤ x ∧ x ≤ ((b u).hi:ℝ)) ∧ P s x := by
    funext x; apply propext
    constructor
    · rintro ⟨i,h1,h2⟩ s
      refine ⟨⟨le_trans (by exact_mod_cast hl i (Finset.mem_univ _)) h1,
        h2.trans (by exact_mod_cast hu i (Finset.mem_univ _))⟩, ?_⟩
      by_cases h : i ∈ s
      · exact Or.inl ⟨i,h,h2⟩
      · exact Or.inr ⟨i,Finset.mem_compl.mpr h,h1⟩
    · intro hx
      let s := Finset.univ.filter fun i => ((b i).lo:ℝ) ≤ x
      rcases (hx s).2 with ⟨i,hi,hx⟩ | ⟨i,hi,hx⟩
      · exact ⟨i,(Finset.mem_filter.mp hi).2,hx⟩
      · exact False.elim ((Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))
  rw [he]; exact testAll _ h

def rise (a : Line) (l u : ℚ) (x : ℝ) :=
  let t : ℚ := (a.m*u+a.b)/(u-l)
  (t:ℝ) * max (x-l) 0 + ((a.m-t:ℚ):ℝ) * max (x-u) 0

lemma buildRise (a : Line) (l u : ℚ) : Builds (U (rise a l u)) := by
  have hh (c : ℚ) : Builds (U (fun x => max (x-(c:ℝ)) 0)) := by
    simpa [Line.atR, sub_eq_add_neg] using buildMax ⟨1,-c⟩ ⟨0,0⟩
  exact buildAdd (buildCoeff (hh l) _) (buildCoeff (hh u) _)

lemma rise_before {a : Line} {l u : ℚ} (h : l < u) {x : ℝ} (hx : x ≤ l) :
    rise a l u x = 0 := by
  have hu : x ≤ (u:ℝ) := hx.trans (by exact_mod_cast h.le)
  simp [rise, max_eq_right (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr hu)]

lemma rise_after {a : Line} {l u : ℚ} (h : l < u) {x : ℝ} (hx : (u:ℝ) ≤ x) :
    rise a l u x = a.atR x := by
  have hl : (l:ℝ) ≤ x := le_trans (by exact_mod_cast h.le) hx
  have hn : (u:ℝ) - l ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  simp only [rise, max_eq_left (sub_nonneg.mpr hx), max_eq_left (sub_nonneg.mpr hl), Line.atR]
  push_cast
  field_simp
  ring

lemma taper (b : ι → Band) (hs : Separated b) (a : ι → Line) (i : ι) :
    ∃ f : ℝ → ℝ, Builds (U f) ∧ (∀ x, (b i).has x → f x = (a i).atR x) ∧
      ∀ j, i ≠ j → ∀ x, (b j).has x → f x = 0 := by
  let gap j := if (b i).hi < (b j).lo then (b j).lo - (b i).hi
               else if (b j).hi < (b i).lo then (b i).lo - (b j).hi else 1
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ gap ⟨i,Finset.mem_univ _⟩
  have hpos : 0 < gap k := by unfold gap; split_ifs <;> linarith
  let l := (b i).lo
  let u := (b i).hi
  have hlu : l ≤ u := (b i).good
  have hl : l-gap k < l := by linarith
  have hu : u < u+gap k := by linarith
  refine ⟨fun x => rise (a i) (l-gap k) l x + ((-1:ℚ):ℝ)*rise (a i) u (u+gap k) x,
    buildAdd (buildRise _ _ _) (buildCoeff (buildRise _ _ _) _), ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [rise_after hl hx.1,rise_before hu hx.2]; ring
  · intro j hj x hx
    dsimp only
    have hd := hk j (Finset.mem_univ _)
    rcases hs i j hj with hr | hr
    · have hj' : u+gap k ≤ (b j).lo := by
        have he : gap j = (b j).lo-u := by simp [gap,hr,u]
        linarith
      have hx' : ((u+gap k:ℚ):ℝ) ≤ x := le_trans (by exact_mod_cast hj') hx.1
      rw [rise_after hu hx',rise_after hl (le_trans (by exact_mod_cast (hlu.trans hu.le)) hx')]
      push_cast; ring
    · have hj' : (b j).hi ≤ l-gap k := by
        have he : gap j = l-(b j).hi := by
          simp [gap,hr,l,show ¬ (b i).hi < (b j).lo by linarith [(b i).good,(b j).good]]
        linarith
      have hx' : x ≤ ((l-gap k:ℚ):ℝ) := hx.2.trans (by exact_mod_cast hj')
      rw [rise_before hl hx',rise_before hu (hx'.trans (by exact_mod_cast (hl.le.trans hlu)))]
      ring

theorem interpolate (b : ι → Band) (hs : Separated b) (a : ι → Line) :
    ∃ f : ℝ → ℝ, Builds (U f) ∧ ∀ i x, (b i).has x → f x = (a i).atR x := by
  classical
  choose f hf hgood hoff using taper b hs a
  have aux (s : Finset ι) : Builds (U (fun x => ∑ i ∈ s, f i x)) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : Line.atR ⟨0,0⟩ = fun _ => 0 := by funext; simp [Line.atR]
      simpa [he] using buildLine ⟨0,0⟩
    | @insert i s hi ih => simpa [Finset.sum_insert hi] using buildAdd (hf i) ih
  refine ⟨_,aux Finset.univ,?_⟩
  intro i x hx
  rw [Finset.sum_eq_single i, hgood i x hx]
  · exact fun j _ hji => hoff j i hji x hx
  · simp

lemma Band.compact (b : Band) : IsCompact {x | b.has x} :=
  isCompact_Icc (a := (b.lo:ℝ)) (b := (b.hi:ℝ))

lemma Band.unique {b : ι → Band} (hs : Separated b) {i j : ι} {x : ℝ}
    (hi : (b i).has x) (hj : (b j).has x) : i = j := by
  by_contra h
  rcases hs i j h with e|e
  · exact (not_le.mpr (show ((b i).hi:ℝ) < (b j).lo by exact_mod_cast e)) (hj.1.trans hi.2)
  · exact (not_le.mpr (show ((b j).hi:ℝ) < (b i).lo by exact_mod_cast e)) (hi.1.trans hj.2)

def label (i : ι) : ℕ := (Fintype.equivFin ι i).val
lemma label_inj : Function.Injective (label (ι := ι)) :=
  fun _ _ h => (Fintype.equivFin ι).injective (Fin.ext h)

def offset (R : ℚ) (i : ι) := 4*R*(label i:ℚ)
lemma offset_lt {R : ℚ} (hR : 0 < R) {i j : ι} (h : label i < label j) :
    R + offset R i < -R + offset R j := by
  unfold offset
  have ht : (label i:ℚ)+1 ≤ (label j:ℚ) := by exact_mod_cast h
  nlinarith

lemma separateBlocks {κ : Type} (b : κ → Band) (hs : Separated b)
    {R : ℚ} (hR : 0 < R) (hb : ∀ i, -R ≤ (b i).lo ∧ (b i).hi ≤ R) :
    Separated (fun z : ι × κ => (b z.2).shift (offset R z.1)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ hn
  simp only [Band.shift]
  rcases lt_trichotomy (label i) (label k) with h|h|h
  · left; linarith [offset_lt hR h, (hb j).2, (hb l).1]
  · have e := label_inj h
    subst k
    simpa using hs j l (by intro h; exact hn (by rw [h]))
  · right; linarith [offset_lt hR h, (hb l).2, (hb j).1]

lemma bandBound (b : ι → Band) : ∃ R : ℚ, 0 < R ∧ ∀ i, -R ≤ (b i).lo ∧ (b i).hi ≤ R := by
  obtain ⟨m,hm⟩ := Set.finite_range (fun i => max (-(b i).lo) (b i).hi) |>.bddAbove
  refine ⟨max 1 m,by positivity,fun i => ?_⟩
  have h := max_le_iff.mp (hm (Set.mem_range_self i))
  constructor <;> linarith [le_max_right (1:ℚ) m,h.1,h.2]

end
end ScalarMpc.Register
