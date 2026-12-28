import ScalarMpc.Compile
namespace ScalarMpc.Register
open Clock ClockBridge Filter
noncomputable section

structure Line where
  m : ℚ
  b : ℚ

def Line.atR (a : Line) (r : ℝ) := (a.m : ℝ)*r + a.b

def attenuate (p : ℕ) : ℚ := ((3/2)^p)⁻¹
def piece (p : ℕ) (a : Line) : QPiece := ⟨1,attenuate p*a.m,attenuate p*a.b⟩

lemma small (a : Line) : ∀ᶠ p in atTop, legal (size p) (piece p a) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1 : ℝ) < 3/2)).mul_const (2000*|(a.m : ℝ)|)
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)), size_large]
    with p hp hs
  right
  refine ⟨rfl, ?_⟩
  have hs' : 0 < (size p : ℚ) := by exact_mod_cast (show 0 < size p by omega)
  rw [le_div_iff₀ (by positivity)]
  change (p : ℝ)^2 / (3/2)^p * (2000*|(a.m : ℝ)|) < 1 at hp
  have hq : (p : ℚ)^2 / (3/2)^p * (2000*|a.m|) < 1 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast; exact hp
  simp only [piece, attenuate, abs_mul, abs_of_pos (by positivity : (0:ℚ) < ((3/2)^p)⁻¹),
    size, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  convert hq.le using 1
  ring

def shearRow (a b c : Line) : Act :=
  ⟨fun x => c.atR x.2 ≤ max (a.atR x.2) (b.atR x.2),
   fun x => (x.1 + max (a.atR x.2) (b.atR x.2), x.2)⟩

lemma row_eq (p : ℕ) (a b c : Line) :
    mulQ (attenuate p) ⋙ᵣ rowAct (piece p a) (piece p b) (piece p c) ⋙ᵣ mulQ ((3/2)^p)
      = shearRow a b c := by
  have h : 0 < (attenuate p : ℝ) := by unfold attenuate; positivity
  have he : ∀ (x : Pt) (d : Line), eval ((mulQ (attenuate p)).go x) (piece p d) =
      (attenuate p : ℝ) * (x.1 + d.atR x.2) := by
    intros
    simp [mulQ, total, eval, piece, Line.atR]; ring
  apply equal
  · intro x
    simp only [comp, rowAct, he, shearRow, ← mul_max_of_nonneg _ _ h.le, ← add_max,
      mul_le_mul_iff_right₀ h, add_le_add_iff_left]
    simp [mulQ, total]
  · intro x
    simp only [comp, rowAct, he, shearRow, ← mul_max_of_nonneg _ _ h.le, ← add_max]
    simp [mulQ, total, attenuate]

lemma buildRow (a b c : Line) : Builds (shearRow a b c) := by
  refine ⟨62, ?_⟩
  filter_upwards [size_large, small a, small b, small c, eventually_ge_atTop 1]
    with p hp ha hb hc hp' j hj
  have hx : 0 < attenuate p := by unfold attenuate; positivity
  have hy : attenuate p ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  obtain ⟨u,hu,hl,hr⟩ := row_code hp (size_even p)
    (by omega : j+17+12 ≤ size p-2) ha hb hc
  obtain ⟨ht,htl,htr⟩ := boost_info p hp
  refine ⟨M (attenuate p) ++ (u ++ boost p),
    ordinary_append (M_adm hp (by linarith) (by linarith)) (ordinary_append hu ht), ?_, ?_⟩
  · simp only [List.length_append, show (M (attenuate p)).length = 17 by rfl, htl]
    omega
  · rw [run_append, M_run, show (M (attenuate p)).length = 17 by rfl, run_append,
      hr, htr, row_eq]

def U (f : ℝ → ℝ) := total (fun x => (x.1 + f x.2, x.2))
def V (f : ℝ → ℝ) := total (fun x => (x.1, x.2 + f x.1))
def testR (P : ℝ → Prop) : Act := ⟨fun x => P x.2, id⟩
def testQ (P : ℝ → Prop) : Act := ⟨fun x => P x.1, id⟩
def swap := total (fun x => (x.2, x.1))

lemma buildMax (a b : Line) : Builds (U (fun r => max (a.atR r) (b.atR r))) := by
  have h : shearRow a b a = U (fun r => max (a.atR r) (b.atR r)) := by
    apply equal
    · simp [shearRow, U, total]
    · intro x; rfl
  exact h ▸ buildRow a b a

lemma buildLine (a : Line) : Builds (U a.atR) := by simpa using buildMax a a

lemma buildAdd {f g : ℝ → ℝ} (hf : Builds (U f)) (hg : Builds (U g)) :
    Builds (U (fun r => f r + g r)) := by
  have h : U f ⋙ᵣ U g = U (fun r => f r + g r) := by
    apply equal <;> simp [comp, U, total, add_assoc]
  exact h ▸ hf.comp hg

lemma buildCoeff {f : ℝ → ℝ} (hf : Builds (U f)) (a : ℚ) :
    Builds (U (fun r => (a : ℝ)*f r)) := by
  by_cases h : a = 0
  · subst a
    have he : U (fun r => ((0:ℚ) : ℝ)*f r) = skip := by
      apply equal <;> simp [U, total, skip]
    rw [he]; exact buildSkip
  have he : mulQ a⁻¹ ⋙ᵣ U f ⋙ᵣ mulQ a = U (fun r => (a : ℝ)*f r) := by
    apply equal <;> simp [comp, U, total, mulQ, mul_add, h]
  rw [← he]
  exact (buildMul _).comp (hf.comp (buildMul _))

lemma buildSwap : Builds swap := by
  have he : mulQ (-1) ⋙ᵣ U (Line.atR ⟨1,0⟩) ⋙ᵣ lower (-1) ⋙ᵣ U (Line.atR ⟨1,0⟩) = swap := by
    apply equal
    · simp [comp, mulQ, U, lower, total, swap]
    · intro x
      simp [comp, mulQ, U, lower, total, swap, Line.atR]

  rw [← he]
  exact buildNeg.comp ((buildLine _).comp ((buildL _ (by norm_num)).comp (buildLine _)))

lemma buildV {f : ℝ → ℝ} (hf : Builds (U f)) : Builds (V f) := by
  have he : swap ⋙ᵣ U f ⋙ᵣ swap = V f := by
    apply equal <;> simp [comp, U, V, swap, total]
  rw [← he]
  exact buildSwap.comp (hf.comp buildSwap)

lemma buildTestQ {P : ℝ → Prop} (h : Builds (testR P)) : Builds (testQ P) := by
  have he : swap ⋙ᵣ testR P ⋙ᵣ swap = testQ P := by
    apply equal <;> simp [comp, testR, testQ, swap, total]
  rw [← he]
  exact buildSwap.comp (h.comp buildSwap)

lemma buildTest (a b c : Line) :
    Builds (testR (fun r => c.atR r ≤ max (a.atR r) (b.atR r))) := by
  have he : shearRow a b c ⋙ᵣ U (fun r => ((-1:ℚ):ℝ) * max (a.atR r) (b.atR r))
      = testR (fun r => c.atR r ≤ max (a.atR r) (b.atR r)) := by
    apply equal <;> simp [comp, U, shearRow, testR, total]
  rw [← he]
  exact (buildRow _ _ _).comp (buildCoeff (buildMax _ _) _)

lemma buildAnd {P Q : ℝ → Prop} (h : Builds (testR P)) (g : Builds (testR Q)) :
    Builds (testR (fun r => P r ∧ Q r)) := h.comp g

lemma buildInterval (l u : ℚ) :
    Builds (testR (fun r => (l:ℝ) ≤ r ∧ r ≤ (u:ℝ))) := by
  apply buildAnd
  · simpa [Line.atR] using buildTest ⟨1,0⟩ ⟨1,0⟩ ⟨0,l⟩
  · simpa [Line.atR] using buildTest ⟨0,u⟩ ⟨0,u⟩ ⟨1,0⟩

lemma buildGap (l u : ℚ) :
    Builds (testR (fun r => r ≤ (l:ℝ) ∨ (u:ℝ) ≤ r)) := by
  have h := buildTest ⟨-1,l⟩ ⟨1,-u⟩ ⟨0,0⟩
  have he : (fun r => Line.atR ⟨0,0⟩ r ≤ max (Line.atR ⟨-1,l⟩ r) (Line.atR ⟨1,-u⟩ r)) =
      (fun r => r ≤ (l:ℝ) ∨ (u:ℝ) ≤ r) := by
    funext r
    apply propext
    simp only [Line.atR, le_max_iff]
    push_cast
    constructor <;> rintro (e|e)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
  rwa [he] at h

end
end ScalarMpc.Register
