import ScalarMpc.Bands

/-! Bidirectional register routing, including arbitrary overlaps of target
rectangles. The fold repeatedly removes one copy offset of size 4R. -/
namespace ScalarMpc.Register
noncomputable section

variable {ι : Type} [Fintype ι]

abbrev Coord (ι : Type) := ι → Pt → ℝ

def place (x : Coord ι) (c : ι → ℚ) : Coord ι := fun i p => x i p + c i

def Located (D : ι → Set Pt) (x : Coord ι) : Prop :=
  ∃ b : ι → Band, Separated b ∧ ∀ i p, p ∈ D i → (b i).has (x i p)

def Route (D : ι → Set Pt) (x y u v : Coord ι) : Prop :=
  ∃ a : Act, Builds a ∧ ∀ i p, p ∈ D i →
    a.ok (x i p, y i p) ∧ a.go (x i p, y i p) = (u i p, v i p)

variable {D : ι → Set Pt} {x y u v z w : Coord ι}

omit [Fintype ι] in
lemma Route.trans (f : Route D x y u v) (g : Route D u v z w) : Route D x y z w := by
  obtain ⟨a,ha,hf⟩ := f
  obtain ⟨b,hb,hg⟩ := g
  refine ⟨_,ha.comp hb,fun i p hp => ?_⟩
  obtain ⟨ho,he⟩ := hf i p hp
  simpa [comp, ho, he] using hg i p hp

omit [Fintype ι] in
lemma Route.flip (f : Route D x y u v) : Route D y x v u := by
  obtain ⟨a,ha,hf⟩ := f
  refine ⟨_,buildSwap.comp (ha.comp buildSwap),fun i p hp => ?_⟩
  obtain ⟨ho,he⟩ := hf i p hp
  simp [comp, swap, total, ho, he]

lemma updateQ (h : Located D y) (a : ι → Line)
    (he : ∀ i p, x i p + (a i).atR (y i p) = u i p) : Route D x y u y := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨f,hf,hg⟩ := interpolate b hb a
  exact ⟨_,hf, fun i p hp => ⟨trivial,Prod.ext (by
    change x i p + f (y i p) = u i p
    rw [hg i _ (h i p hp), he]) rfl⟩⟩

lemma moveQ (h : Located D y) (c d : ι → ℚ) :
    Route D (place x c) y (place x d) y := by
  apply updateQ h (fun i => ⟨0,d i-c i⟩)
  intro i p
  simp [place,Line.atR]


lemma shiftQ (b c d m : ι → ℚ) (h : Located D (place y b))
    (he : ∀ i p, x i p + m i*y i p = u i p) :
    Route D (place x c) (place y b) (place u d) (place y b) := by
  apply updateQ h (fun i => ⟨m i,d i-c i-m i*b i⟩)
  intro i p
  simp only [Line.atR, place, ← he]
  push_cast; ring

lemma radius (hc : ∀ i, IsCompact (D i)) (hx : ∀ i, Continuous (x i)) :
    ∃ R : ℚ, 0 < R ∧ ∀ i p, p ∈ D i → |x i p| ≤ (R:ℝ) := by
  choose B hB using fun i => (hc i).exists_bound_of_continuousOn (hx i).continuousOn
  obtain ⟨m,hm⟩ := (Set.finite_range B).bddAbove
  obtain ⟨r,hr⟩ := exists_nat_gt (max 0 m)
  refine ⟨r,by exact_mod_cast ((le_max_left _ _).trans_lt hr : (0:ℝ) < r),fun i p hp => ?_⟩
  have hi := (hB i p hp).trans (hm (Set.mem_range_self i))
  simpa using hi.trans ((le_max_right _ _).trans hr.le)

lemma locate {R : ℚ} (hR : 0 < R) (hb : ∀ i p, p ∈ D i → |x i p| ≤ (R:ℝ)) :
    Located D (place x (offset R)) := by
  let b : Band := ⟨-R,R,by linarith⟩
  refine ⟨fun i => b.shift (offset R i), ?_,fun i p hp => ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (label_inj h)) with h|h
    · exact Or.inl (offset_lt hR h)
    · exact Or.inr (offset_lt hR h)
  · apply Band.shift_has
    simpa [Band.has,b,abs_le] using hb i p hp

lemma relocatable (hc : ∀ i, IsCompact (D i)) (hx : ∀ i, Continuous (x i)) :
    ∃ c : ι → ℚ, Located D (place x c) := by
  obtain ⟨R,hR,hb⟩ := radius hc hx
  exact ⟨_,locate hR hb⟩

def crease (R : ℚ) := U (Line.atR ⟨0,-(2*R)⟩) ⋙ᵣ absQ

lemma buildCrease (R : ℚ) : Builds (crease R) := (buildLine _).comp buildAbs

def folds (R : ℚ) : ℕ → Act
  | 0 => skip
  | n+1 => crease R ⋙ᵣ crease R ⋙ᵣ folds R n

lemma buildFolds (R : ℚ) (n : ℕ) : Builds (folds R n) := by
  induction n with
  | zero => exact buildSkip
  | succ n ih => exact (buildCrease R).comp ((buildCrease R).comp ih)

lemma folds_eval (R : ℚ) (n k : ℕ) (hk : k ≤ n) (x r : ℝ)
    (hx : 0 ≤ x) (hu : x ≤ 2*R) :
    let q := x + 4*R*(k:ℝ)
    (folds R n).ok (q,r) ∧ (folds R n).go (q,r) = (x,r) := by
  have hR : 0 ≤ (R:ℝ) := by linarith
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    simp [this,folds,skip,total]
  | succ n ih =>
    cases k with
    | zero =>
      have h : abs (|x + -(2*(R:ℝ))| + -(2*R)) = x := by
        rw [abs_of_nonpos (by linarith : x + -(2*(R:ℝ)) ≤ 0),abs_of_nonpos (by linarith)]
        ring
      simpa [folds,comp,crease,U,absQ,total,Line.atR,h] using ih 0 (by omega)
    | succ k =>
      have ht : 0 ≤ (R:ℝ)*k := by positivity
      have h : abs (|x+4*(R:ℝ)*((k:ℝ)+1) + -(2*R)| + -(2*R)) = x+4*R*(k:ℝ) := by
        rw [abs_of_nonneg (by linarith : 0 ≤ x+4*(R:ℝ)*((k:ℝ)+1) + -(2*R)),
          abs_of_nonneg (by linarith)]
        ring
      simpa [folds,comp,crease,U,absQ,total,Line.atR,h] using ih k (by omega)

lemma forget {R : ℚ} (hb : ∀ i p, p ∈ D i → |x i p| ≤ (R:ℝ)) :
    Route D (place x (offset R)) y x y := by
  refine ⟨_, (buildLine ⟨0,R⟩).comp ((buildFolds R (Fintype.card ι)).comp
    (buildLine ⟨0,-R⟩)),fun i p hp => ?_⟩
  obtain ⟨hl,hu⟩ := abs_le.mp (hb i p hp)
  have hn : label i ≤ Fintype.card ι := (Fintype.equivFin ι i).isLt.le
  obtain ⟨ho,he⟩ := folds_eval R _ _ hn (x i p+R) (y i p) (by linarith) (by linarith)
  have hx : place x (offset R) i p + (R:ℝ) = x i p+R + 4*R*(label i:ℝ) := by
    simp [place,offset]; ring
  simp [comp,U,total,Line.atR,hx,ho,he]

end
end ScalarMpc.Register
