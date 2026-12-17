import C3ChoiTester.C3Defs

namespace C3

/-! ### Part 1: Elementary `𝔽_2` linear algebra and `deltaQ` -/

lemma vec_eq_sum_single {n : ℕ} (x : Vec n) :
    x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma additive_eq_dotProduct {n : ℕ} (f : Vec n → ZMod 2)
    (hf : ∀ x y, f (x + y) = f x + f y) :
    ∃ u : Vec n, ∀ x, f x = dotProduct u x := by
  have hf0 : f 0 = 0 := by
    have h := hf 0 0
    rw [add_zero, zmod2_add_self] at h
    exact h
  have hsmul : ∀ (c : ZMod 2) (v : Vec n), f (c • v) = c * f v := by
    intro c v
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [hf0]
  have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → Vec n),
      f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [hf0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hf, ih]
  refine ⟨fun i => f (Pi.single i 1), fun x => ?_⟩
  conv_lhs => rw [vec_eq_sum_single x]
  rw [hsum]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsmul, mul_comm]

lemma dotProduct_mulVec_eq {n : ℕ} (A : Mat n) (x y : Vec n) :
    dotProduct x (A.mulVec y) = dotProduct (A.transpose.mulVec x) y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma dotProduct_mulVec_left {n : ℕ} (A : Mat n) (x y : Vec n) :
    dotProduct (A.mulVec x) y = dotProduct x (A.transpose.mulVec y) := by
  rw [dotProduct_comm, dotProduct_mulVec_eq, dotProduct_comm]

lemma vec_eq_iff_add_eq_zero {n : ℕ} (x y : Vec n) : x = y ↔ x + y = 0 := by
  constructor
  · rintro rfl; exact vec_add_self x
  · intro h
    funext i
    exact (zmod2_eq_iff_add_eq_zero (x i) (y i)).mpr (congrFun h i)

lemma quadForm_single {n : ℕ} (Q : Mat n) (k : Fin n) :
    quadForm Q (Pi.single k 1) = 0 := by
  unfold quadForm
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hlt
  · by_cases hi : i = k
    · subst hi
      have hne : j ≠ i := ne_of_gt hlt
      simp [hne]
    · simp [Pi.single_apply, hi]
  · rfl

def deltaQ {n : ℕ} (Q A : Mat n) : Vec n :=
  fun j => quadForm Q (A.mulVec (Pi.single j 1))

lemma quadForm_add_comp_eq_dot_deltaQ {n : ℕ} {Q A : Mat n}
    (hQ : IsPolarSymZeroDiag Q) (hA : A.transpose * Q * A = Q) (y : Vec n) :
    quadForm Q (A.mulVec y) + quadForm Q y = dotProduct (deltaQ Q A) y := by
  let f : Vec n → ZMod 2 := fun x => quadForm Q (A.mulVec x) + quadForm Q x
  have hf : ∀ x z, f (x + z) = f x + f z := by
    intro x z
    dsimp only [f]
    rw [Matrix.mulVec_add, quadForm_add hQ, quadForm_add hQ]
    have hbilin : dotProduct (A.mulVec x) (Q.mulVec (A.mulVec z)) = dotProduct x (Q.mulVec z) := by
      rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA]
    rw [hbilin]
    have hring :
        (quadForm Q (A.mulVec x) + quadForm Q (A.mulVec z) + dotProduct x (Q.mulVec z)) +
          (quadForm Q x + quadForm Q z + dotProduct x (Q.mulVec z)) =
        (quadForm Q (A.mulVec x) + quadForm Q x) + (quadForm Q (A.mulVec z) + quadForm Q z) +
          (dotProduct x (Q.mulVec z) + dotProduct x (Q.mulVec z)) := by ring
    rw [hring, zmod2_add_self, add_zero]
  obtain ⟨u, hu⟩ := additive_eq_dotProduct f hf
  have hu_eq : u = deltaQ Q A := by
    funext j
    have hj := hu (Pi.single j 1)
    rw [dotProduct_single_right] at hj
    dsimp only [f] at hj
    rw [quadForm_single, add_zero] at hj
    exact hj.symm
  rw [← hu_eq]
  exact hu y

lemma isPolarSymZeroDiag_of_self_dot_zero {n : ℕ} {M : Mat n}
    (hM : ∀ x : Vec n, dotProduct x (M.mulVec x) = 0) :
    IsPolarSymZeroDiag M := by
  have hdiag : ∀ i, M i i = 0 := by
    intro i
    have hi := hM (Pi.single i 1)
    simpa [Matrix.mulVec, dotProduct_single_left, dotProduct_single_right] using hi
  refine ⟨fun i j => ?_, hdiag⟩
  have hij := hM (Pi.single i 1 + Pi.single j 1)
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add] at hij
  simp only [Matrix.mulVec, dotProduct_single_left, dotProduct_single_right, hdiag,
    zero_add, add_zero] at hij
  exact (zmod2_eq_iff_add_eq_zero _ _).mpr hij

lemma hasDegLe0_iff_linear_zero {n : ℕ} (v : Vec n) (c : ZMod 2) :
    HasDegLe0 (fun y => dotProduct v y + c) ↔ v = 0 := by
  constructor
  · rintro ⟨d, hd⟩
    have hc : c = d := by
      have h0 := hd 0
      simpa using h0
    apply vec_eq_of_dotProduct_eq
    intro y
    have hy := hd y
    rw [← hc] at hy
    have hadd : dotProduct v y + c + c = c + c := congrArg (· + c) hy
    rw [zmod2_add_cancel_right, zmod2_add_self] at hadd
    simpa using hadd
  · rintro rfl
    exact ⟨c, fun y => by simp⟩

lemma hasDegLe1_of_quad_eq {n : ℕ} {Q : Mat n} (hQ : IsPolarSymZeroDiag Q)
    (h : HasDegLe1 (quadForm Q)) : Q = 0 := by
  rcases h with ⟨v, c, hv⟩
  have hc : c = 0 := by
    have h0 := hv 0
    simpa [quadForm_zero] using h0.symm
  subst hc
  apply mat_eq_of_bilinear_eq
  intro x y
  have hxy := hv (x + y)
  rw [quadForm_add hQ, hv x, hv y, dotProduct_add] at hxy
  simp only [add_zero] at hxy
  have hadd : (dotProduct v x + dotProduct v y) + (dotProduct v x + dotProduct v y + dotProduct x (Q.mulVec y)) =
      (dotProduct v x + dotProduct v y) + (dotProduct v x + dotProduct v y) :=
    congrArg ((dotProduct v x + dotProduct v y) + ·) hxy
  rw [zmod2_add_cancel_left, zmod2_add_self] at hadd
  simpa using hadd

lemma polar_invariant_of_degLe1 {n : ℕ} {Q : Mat n} {A : Mat n} {b ℓ : Vec n} {c : ZMod 2}
    (hQ : IsPolarSymZeroDiag Q)
    (hdeg : HasDegLe1 (fun y =>
      (quadForm Q y + dotProduct ℓ y + c) +
      (quadForm Q (A.mulVec y + b) + dotProduct ℓ (A.mulVec y + b) + c))) :
    A.transpose * Q * A = Q := by
  -- Subtract the affine parts; the remaining function has `HasDegLe1`, hence its bilinear polar vanishes.
  have hquad : HasDegLe1 (fun y => quadForm Q y + quadForm Q (A.mulVec y)) := by
    have hlin : HasDegLe1 (fun y =>
        dotProduct ℓ y + dotProduct ℓ (A.mulVec y + b) +
        quadForm Q b + dotProduct (A.mulVec y) (Q.mulVec b)) := by
      refine ⟨ℓ + A.transpose.mulVec ℓ + A.transpose.mulVec (Q.mulVec b),
        dotProduct ℓ b + quadForm Q b, fun y => ?_⟩
      dsimp only
      rw [dotProduct_add, dotProduct_mulVec_eq A, dotProduct_mulVec_left A, dotProduct_comm y]
      simp only [add_dotProduct]
      ring
    have hsum := hdeg.add hlin
    convert hsum using 1
    funext y
    rw [quadForm_add hQ (A.mulVec y) b]
    have hcancel :
        (quadForm Q y + dotProduct ℓ y + c +
          (quadForm Q (A.mulVec y) + quadForm Q b + dotProduct (A.mulVec y) (Q.mulVec b) +
            dotProduct ℓ (A.mulVec y + b) + c)) +
        (dotProduct ℓ y + dotProduct ℓ (A.mulVec y + b) + quadForm Q b +
          dotProduct (A.mulVec y) (Q.mulVec b)) =
        quadForm Q y + quadForm Q (A.mulVec y) +
          (dotProduct ℓ y + dotProduct ℓ y) +
          (dotProduct ℓ (A.mulVec y + b) + dotProduct ℓ (A.mulVec y + b)) +
          (quadForm Q b + quadForm Q b) +
          (dotProduct (A.mulVec y) (Q.mulVec b) + dotProduct (A.mulVec y) (Q.mulVec b)) +
          (c + c) := by ring
    rw [hcancel, zmod2_add_self, zmod2_add_self, zmod2_add_self, zmod2_add_self, zmod2_add_self]
    simp
  rcases hquad with ⟨v, d, hv⟩
  have hd : d = 0 := by
    have h0 := hv 0
    simpa [quadForm_zero] using h0.symm
  subst hd
  apply mat_eq_of_bilinear_eq
  intro x y
  have hxy := hv (x + y)
  have hx := hv x
  have hy := hv y
  dsimp only at hx hy hxy
  rw [Matrix.mulVec_add, quadForm_add hQ x y, quadForm_add hQ (A.mulVec x) (A.mulVec y),
    dotProduct_add] at hxy
  simp only [add_zero] at hx hy hxy
  have hcomb :
      (quadForm Q x + quadForm Q (A.mulVec x)) + (quadForm Q y + quadForm Q (A.mulVec y)) +
        dotProduct x (Q.mulVec y) + dotProduct (A.mulVec x) (Q.mulVec (A.mulVec y)) =
      dotProduct v x + dotProduct v y := by
    have hr :
        (quadForm Q x + quadForm Q (A.mulVec x)) + (quadForm Q y + quadForm Q (A.mulVec y)) +
          dotProduct x (Q.mulVec y) + dotProduct (A.mulVec x) (Q.mulVec (A.mulVec y)) =
        (quadForm Q x + quadForm Q y + dotProduct x (Q.mulVec y)) +
          (quadForm Q (A.mulVec x) + quadForm Q (A.mulVec y) +
            dotProduct (A.mulVec x) (Q.mulVec (A.mulVec y))) := by ring
    rw [hr, hxy]
  rw [hx, hy] at hcomb
  have hcancel :
      (dotProduct v x + dotProduct v y) +
        ((dotProduct v x + dotProduct v y) + dotProduct x (Q.mulVec y) +
          dotProduct (A.mulVec x) (Q.mulVec (A.mulVec y))) =
      (dotProduct v x + dotProduct v y) + (dotProduct v x + dotProduct v y) := by
    rw [hcomb]
  have hr2 :
      (dotProduct v x + dotProduct v y) +
        ((dotProduct v x + dotProduct v y) + dotProduct x (Q.mulVec y) +
          dotProduct (A.mulVec x) (Q.mulVec (A.mulVec y))) =
      ((dotProduct v x + dotProduct v y) + (dotProduct v x + dotProduct v y)) +
        (dotProduct x (Q.mulVec y) + dotProduct (A.mulVec x) (Q.mulVec (A.mulVec y))) := by ring
  rw [hr2, zmod2_add_self, zero_add] at hcancel
  have hbilin : dotProduct (A.mulVec x) (Q.mulVec (A.mulVec y)) =
      dotProduct x ((A.transpose * Q * A).mulVec y) := by
    rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hbilin, add_comm] at hcancel
  exact (zmod2_eq_iff_add_eq_zero _ _).mpr hcancel

/-! ### Part 2: Common left eigenvector for commuting involutions -/

lemma exists_fixed_vec_comm_involutions {n m : ℕ} (B : Fin m → Mat (n + 1))
    (hinv : ∀ i, B i * B i = 1) (hcomm : ∀ i j, B i * B j = B j * B i) :
    ∃ w : Vec (n + 1), w ≠ 0 ∧ ∀ i, (B i).mulVec w = w := by
  induction m with
  | zero =>
    refine ⟨Pi.single 0 1, ?_, fun i => Fin.elim0 i⟩
    intro h0
    have h := congrFun h0 0
    simp at h
  | succ m ih =>
    obtain ⟨v, hv0, hvfix⟩ := ih (fun i => B i.castSucc)
      (fun i => hinv i.castSucc) (fun i j => hcomm i.castSucc j.castSucc)
    by_cases hlast : (B (Fin.last m)).mulVec v = v
    · refine ⟨v, hv0, fun i => ?_⟩
      refine Fin.lastCases hlast (fun j => hvfix j) i
    · refine ⟨v + (B (Fin.last m)).mulVec v, ?_, fun i => ?_⟩
      · intro hzero
        apply hlast
        calc
          (B (Fin.last m)).mulVec v
              = v + (v + (B (Fin.last m)).mulVec v) := (vec_add_cancel_left _ _).symm
          _ = v + 0 := by rw [hzero]
          _ = v := add_zero _
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
          exact add_comm _ _
        · rw [Matrix.mulVec_add, hvfix j, Matrix.mulVec_mulVec, hcomm,
            ← Matrix.mulVec_mulVec, hvfix j]

lemma exists_common_left_eigenvector {n : ℕ} (G : AbelianAffineExp2 (n + 1)) :
    ∃ w : Vec (n + 1), w ≠ 0 ∧ ∀ a : Vec (n + 1), (G.A a).transpose.mulVec w = w := by
  let B : Fin (n + 1) → Mat (n + 1) := fun i => (G.A (Pi.single i 1)).transpose
  have hinv : ∀ i, B i * B i = 1 := by
    intro i
    dsimp only [B]
    rw [← Matrix.transpose_mul, G.A_mul_self, Matrix.transpose_one]
  have hcomm : ∀ i j, B i * B j = B j * B i := by
    intro i j
    dsimp only [B]
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, G.A_comm]
  obtain ⟨w, hw0, hwfix⟩ := exists_fixed_vec_comm_involutions B hinv hcomm
  refine ⟨w, hw0, fun a => ?_⟩
  have hsum : ∀ (s : Finset (Fin (n + 1))),
      (G.A (∑ i ∈ s, a i • Pi.single i 1)).transpose.mulVec w = w := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [G.A_zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ← G.A_add, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      have hterm : (G.A (a i • Pi.single i 1)).transpose.mulVec w = w := by
        rcases zmod2_eq_zero_or_one (a i) with h | h
        · simp [h, G.A_zero]
        · simp [h]
          exact hwfix i
      rw [hterm, ih]
  conv_lhs => rw [vec_eq_sum_single a]
  exact hsum Finset.univ

/-! ### Part 3: Normalized coordinate split `NormSplit` -/

structure NormSplit (n : ℕ) (G : AbelianAffineExp2 (n + 1)) where
  w : Vec (n + 1)
  hw_ne : w ≠ 0
  hw_fix : ∀ a, (G.A a).transpose.mulVec w = w
  i₀ : Fin (n + 1)
  hw_i₀ : w i₀ = 1
  u : Vec (n + 1)
  hlam : ∀ a, dotProduct w (G.b a) = dotProduct u a
  i₁ : Fin (n + 1)
  hu_i₁ : u i₁ = 1

namespace NormSplit

noncomputable def mkOf {n : ℕ} (G : AbelianAffineExp2 (n + 1)) : NormSplit n G := by
  classical
  have hex := exists_common_left_eigenvector G
  let w := Classical.choose hex
  have hw := Classical.choose_spec hex
  have hw_ne : w ≠ 0 := hw.1
  have hw_fix : ∀ a, (G.A a).transpose.mulVec w = w := hw.2
  have hi₀_ex : ∃ i : Fin (n + 1), w i = 1 := by
    by_contra hall
    push Not at hall
    apply hw_ne
    funext i
    rcases zmod2_eq_zero_or_one (w i) with h | h
    · exact h
    · exact (hall i h).elim
  let i₀ := Classical.choose hi₀_ex
  have hw_i₀ : w i₀ = 1 := Classical.choose_spec hi₀_ex
  have hlam_add : ∀ a c, dotProduct w (G.b (a + c)) = dotProduct w (G.b a) + dotProduct w (G.b c) := by
    intro a c
    rw [← G.b_add, dotProduct_add, dotProduct_mulVec_eq, hw_fix a, add_comm]
  have hu_ex := additive_eq_dotProduct (fun a => dotProduct w (G.b a)) hlam_add
  let u := Classical.choose hu_ex
  have hlam : ∀ a, dotProduct w (G.b a) = dotProduct u a := Classical.choose_spec hu_ex
  have hi₁_ex : ∃ i : Fin (n + 1), u i = 1 := by
    by_contra hall
    push Not at hall
    have hu0 : u = 0 := by
      funext i
      rcases zmod2_eq_zero_or_one (u i) with h | h
      · exact h
      · exact (hall i h).elim
    obtain ⟨a, ha⟩ := G.b_bijective.2 (Pi.single i₀ 1)
    have h1 := hlam a
    rw [ha, dotProduct_single_right, hw_i₀, hu0, zero_dotProduct] at h1
    exact one_ne_zero h1
  let i₁ := Classical.choose hi₁_ex
  have hu_i₁ : u i₁ = 1 := Classical.choose_spec hi₁_ex
  exact ⟨w, hw_ne, hw_fix, i₀, hw_i₀, u, hlam, i₁, hu_i₁⟩

variable {n : ℕ} {G : AbelianAffineExp2 (n + 1)} (S : NormSplit n G)

def lam (a : Vec (n + 1)) : ZMod 2 := dotProduct S.w (G.b a)

def aStar : Vec (n + 1) := Pi.single S.i₁ 1

lemma lam_aStar : S.lam S.aStar = 1 := by
  simp [lam, aStar, S.hlam, S.hu_i₁]

lemma lam_add (a c : Vec (n + 1)) : S.lam (a + c) = S.lam a + S.lam c := by
  simp [lam, S.hlam, dotProduct_add]

def v₀ : Vec (n + 1) := G.b S.aStar

lemma dot_w_v₀ : dotProduct S.w S.v₀ = 1 := S.lam_aStar

def ι (k : Vec n) : Vec (n + 1) :=
  S.i₁.insertNth (∑ j : Fin n, S.u (S.i₁.succAbove j) * k j) k

lemma lam_ι (k : Vec n) : S.lam (S.ι k) = 0 := by
  rw [lam, S.hlam]
  simp only [dotProduct, ι]
  rw [Fin.sum_univ_succAbove _ S.i₁]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, S.hu_i₁, one_mul]
  exact zmod2_add_self _

lemma ι_add (k l : Vec n) : S.ι (k + l) = S.ι k + S.ι l := by
  funext j
  refine Fin.succAboveCases S.i₁ ?_ (fun r => ?_) j
  · simp only [ι, Fin.insertNth_apply_same, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · simp only [ι, Fin.insertNth_apply_succAbove, Pi.add_apply]

lemma ι_zero : S.ι 0 = 0 := by
  funext j
  refine Fin.succAboveCases S.i₁ ?_ (fun r => ?_) j <;> simp [ι]

lemma ι_injective : Function.Injective S.ι := by
  intro k l h
  funext j
  have hj := congrFun h (S.i₁.succAbove j)
  simpa [ι] using hj

lemma mem_range_ι_iff (a : Vec (n + 1)) : (∃ k, S.ι k = a) ↔ S.lam a = 0 := by
  constructor
  · rintro ⟨k, rfl⟩; exact S.lam_ι k
  · intro ha
    refine ⟨fun j => a (S.i₁.succAbove j), ?_⟩
    funext j
    refine Fin.succAboveCases S.i₁ ?_ (fun r => ?_) j
    · simp only [ι, Fin.insertNth_apply_same]
      rw [lam, S.hlam] at ha
      simp only [dotProduct] at ha
      rw [Fin.sum_univ_succAbove _ S.i₁, S.hu_i₁, one_mul] at ha
      exact ((zmod2_eq_iff_add_eq_zero _ _).mpr ha).symm
    · simp [ι]

/-- Explicit linear equivalence `Vec (n + 1) ≃ ZMod 2 × Vec n` sending `v₀ = G.b aStar ↦ (1, 0)`
    and `y ↦ (w · y, (y + (w · y) • v₀) ∘ i₀.succAbove)`. -/
def eTo (y : Vec (n + 1)) : ZMod 2 × Vec n :=
  (dotProduct S.w y, fun j => (y + dotProduct S.w y • S.v₀) (S.i₀.succAbove j))

def eInv (p : ZMod 2 × Vec n) : Vec (n + 1) :=
  p.1 • S.v₀ + S.i₀.insertNth (∑ j : Fin n, S.w (S.i₀.succAbove j) * p.2 j) p.2

lemma dot_w_insertNth (y' : Vec n) :
    dotProduct S.w (S.i₀.insertNth (∑ j : Fin n, S.w (S.i₀.succAbove j) * y' j) y') = 0 := by
  simp only [dotProduct]
  rw [Fin.sum_univ_succAbove _ S.i₀]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, S.hw_i₀, one_mul]
  exact zmod2_add_self _

lemma eTo_eInv (p : ZMod 2 × Vec n) : S.eTo (S.eInv p) = p := by
  rcases p with ⟨y₁, y'⟩
  have hdot : dotProduct S.w (S.eInv (y₁, y')) = y₁ := by
    simp only [eInv, dotProduct_add, dotProduct_smul, smul_eq_mul, S.dot_w_v₀,
      S.dot_w_insertNth, mul_one, add_zero]
  ext
  · exact hdot
  · rename_i j
    dsimp only [eTo]
    rw [hdot]
    dsimp only [eInv]
    rw [add_comm (y₁ • S.v₀), vec_add_cancel_right]
    simp

lemma eInv_eTo (y : Vec (n + 1)) : S.eInv (S.eTo y) = y := by
  let z : Vec (n + 1) := y + dotProduct S.w y • S.v₀
  have hdz : dotProduct S.w z = 0 := by
    simp only [z, dotProduct_add, dotProduct_smul, smul_eq_mul, S.dot_w_v₀, mul_one]
    exact zmod2_add_self _
  have hz_eq : S.i₀.insertNth (∑ j : Fin n, S.w (S.i₀.succAbove j) * z (S.i₀.succAbove j))
      (fun j => z (S.i₀.succAbove j)) = z := by
    funext j
    refine Fin.succAboveCases S.i₀ ?_ (fun r => ?_) j
    · simp only [Fin.insertNth_apply_same]
      simp only [dotProduct] at hdz
      rw [Fin.sum_univ_succAbove _ S.i₀, S.hw_i₀, one_mul] at hdz
      exact ((zmod2_eq_iff_add_eq_zero _ _).mpr hdz).symm
    · simp
  simp only [eInv, eTo]
  change dotProduct S.w y • S.v₀ +
    S.i₀.insertNth (∑ j : Fin n, S.w (S.i₀.succAbove j) * z (S.i₀.succAbove j))
      (fun j => z (S.i₀.succAbove j)) = y
  rw [hz_eq]
  dsimp only [z]
  rw [add_comm y, vec_add_cancel_left]

def e : Vec (n + 1) ≃ ZMod 2 × Vec n where
  toFun := S.eTo
  invFun := S.eInv
  left_inv := S.eInv_eTo
  right_inv := S.eTo_eInv

lemma eTo_add (x y : Vec (n + 1)) : S.eTo (x + y) = (S.eTo x + S.eTo y) := by
  ext
  · simp [eTo, dotProduct_add]
  · rename_i j
    simp [eTo, dotProduct_add, add_smul]
    ring

lemma eTo_zero : S.eTo 0 = (0, 0) := by
  ext <;> simp [eTo]

lemma eInv_add (p q : ZMod 2 × Vec n) : S.eInv (p + q) = S.eInv p + S.eInv q := by
  apply S.e.injective
  change S.eTo (S.eInv (p + q)) = S.eTo (S.eInv p + S.eInv q)
  rw [S.eTo_add, S.eTo_eInv, S.eTo_eInv, S.eTo_eInv]

lemma eInv_zero : S.eInv (0, 0) = 0 := by
  apply S.e.injective
  change S.eTo (S.eInv (0, 0)) = S.eTo 0
  rw [S.eTo_eInv, S.eTo_zero]

lemma eTo_v₀ : S.eTo S.v₀ = (1, 0) := by
  ext
  · exact S.dot_w_v₀
  · rename_i j
    simp [eTo, S.dot_w_v₀, zmod2_add_self]

lemma eInv_one_zero : S.eInv (1, 0) = S.v₀ := by
  rw [← S.eTo_v₀, S.eInv_eTo]

/-- Induced `n × n` linear action `A' a` on the `H₀` fiber `(0, y')`. -/
def A' (a : Vec (n + 1)) : Mat n :=
  fun i j => (S.eTo ((G.A a).mulVec (S.eInv (0, Pi.single j 1)))).2 i

/-- Induced `n`-vector shift `d a` from the `y₁` coordinate: `(A a) v₀ = (1, d a)`. -/
def d (a : Vec (n + 1)) : Vec n :=
  (S.eTo ((G.A a).mulVec S.v₀)).2

/-- Induced `n`-vector translation `b' a`: `G.b a = (lam a, b' a)`. -/
def b' (a : Vec (n + 1)) : Vec n :=
  (S.eTo (G.b a)).2

lemma eTo_A_eInv_zero (a : Vec (n + 1)) (y' : Vec n) :
    S.eTo ((G.A a).mulVec (S.eInv (0, y'))) = (0, (S.A' a).mulVec y') := by
  have h1 : (S.eTo ((G.A a).mulVec (S.eInv (0, y')))).1 = 0 := by
    simp only [eTo, dotProduct_mulVec_eq, S.hw_fix a]
    have h0 := congrArg Prod.fst (S.eTo_eInv (0, y'))
    simpa [eTo] using h0
  ext
  · exact h1
  · rename_i i
    -- Prove additivity of `y' ↦ (S.eTo ((G.A a).mulVec (S.eInv (0, y')))).2 i`
    let f : Vec n → ZMod 2 := fun z => (S.eTo ((G.A a).mulVec (S.eInv (0, z)))).2 i
    have hf : ∀ x z, f (x + z) = f x + f z := by
      intro x z
      dsimp only [f]
      have hpair : ((0 : ZMod 2), x + z) = (0, x) + (0, z) := by ext <;> simp
      rw [hpair, S.eInv_add, Matrix.mulVec_add, S.eTo_add]
      rfl
    obtain ⟨r, hr⟩ := additive_eq_dotProduct f hf
    have hr_eq : r = fun j => S.A' a i j := by
      funext j
      have hj := hr (Pi.single j 1)
      rw [dotProduct_single_right] at hj
      exact hj.symm
    change f y' = dotProduct (fun j => S.A' a i j) y'
    rw [← hr_eq]
    exact hr y'

lemma eTo_A_v₀ (a : Vec (n + 1)) :
    S.eTo ((G.A a).mulVec S.v₀) = (1, S.d a) := by
  ext
  · simp [eTo, dotProduct_mulVec_eq, S.hw_fix a, S.dot_w_v₀]
  · rfl

lemma eTo_b (a : Vec (n + 1)) :
    S.eTo (G.b a) = (S.lam a, S.b' a) := rfl

lemma eTo_apply (a : Vec (n + 1)) (y₁ : ZMod 2) (y' : Vec n) :
    S.eTo (G.apply a (S.eInv (y₁, y'))) =
      (y₁ + S.lam a, (S.A' a).mulVec y' + y₁ • S.d a + S.b' a) := by
  have hsplit : (y₁, y') = (y₁, 0) + (0, y') := by ext <;> simp
  have hv1 : S.eInv (y₁, 0) = y₁ • S.v₀ := by
    rcases zmod2_eq_zero_or_one y₁ with rfl | rfl
    · simp [S.eInv_zero]
    · simp [S.eInv_one_zero]
  rw [AbelianAffineExp2.apply, hsplit, S.eInv_add, hv1, Matrix.mulVec_add,
    Matrix.mulVec_smul, S.eTo_add, S.eTo_add, S.eTo_A_eInv_zero, S.eTo_b]
  rcases zmod2_eq_zero_or_one y₁ with rfl | rfl
  · simp [S.eTo_zero]
  · simp only [one_smul, S.eTo_A_v₀]
    ext
    · simp [add_comm]
    · rename_i i
      simp [add_comm]

lemma apply_eInv (a : Vec (n + 1)) (y₁ : ZMod 2) (y' : Vec n) :
    G.apply a (S.eInv (y₁, y')) =
      S.eInv (y₁ + S.lam a, (S.A' a).mulVec y' + y₁ • S.d a + S.b' a) := by
  apply S.e.injective
  change S.eTo _ = S.eTo _
  rw [S.eTo_apply, S.eTo_eInv]

lemma b'_aStar : S.b' S.aStar = 0 := by
  have h := S.eTo_v₀
  simpa [v₀, b'] using congrArg Prod.snd h

lemma d_aStar : S.d S.aStar = 0 := by
  have h : (G.A S.aStar).mulVec S.v₀ = S.v₀ := G.A_mulVec_b_self S.aStar
  have h2 := congrArg (fun x => (S.eTo x).2) h
  simpa [d, S.eTo_v₀] using h2

lemma A'_zero : S.A' 0 = 1 := by
  apply mat_eq_of_mulVec_eq
  intro y'
  have h := S.eTo_A_eInv_zero 0 y'
  rw [G.A_zero, Matrix.one_mulVec, S.eTo_eInv] at h
  simpa using (congrArg Prod.snd h).symm

lemma A'_add (a c : Vec (n + 1)) : S.A' a * S.A' c = S.A' (a + c) := by
  apply mat_eq_of_mulVec_eq
  intro y'
  have h1 := S.eTo_A_eInv_zero (a + c) y'
  rw [← G.A_add, ← Matrix.mulVec_mulVec] at h1
  have h2 : (G.A c).mulVec (S.eInv (0, y')) = S.eInv (0, (S.A' c).mulVec y') := by
    apply S.e.injective
    change S.eTo _ = S.eTo _
    rw [S.eTo_A_eInv_zero, S.eTo_eInv]
  rw [h2, S.eTo_A_eInv_zero] at h1
  have h3 := congrArg Prod.snd h1
  simpa [Matrix.mulVec_mulVec] using h3

lemma A'_mul_self (a : Vec (n + 1)) : S.A' a * S.A' a = 1 := by
  rw [S.A'_add, vec_add_self, S.A'_zero]

lemma A'_comm (a c : Vec (n + 1)) : S.A' a * S.A' c = S.A' c * S.A' a := by
  rw [S.A'_add, S.A'_add, add_comm]

lemma b'_add (a c : Vec (n + 1)) :
    (S.A' a).mulVec (S.b' c) + S.lam c • S.d a + S.b' a = S.b' (a + c) := by
  have h := congrArg (fun x => (S.eTo x).2) (G.b_add a c)
  have hbc : G.b c = S.eInv (S.lam c, S.b' c) := by
    apply S.e.injective
    change S.eTo _ = S.eTo _
    rw [S.eTo_b, S.eTo_eInv]
  have happ : (G.A a).mulVec (G.b c) + G.b a = G.apply a (S.eInv (S.lam c, S.b' c)) := by
    rw [← hbc]; rfl
  rw [happ, S.eTo_apply] at h
  exact h

lemma d_eq_of_lam_zero {a : Vec (n + 1)} (ha : S.lam a = 0) :
    S.d a = (1 + S.A' S.aStar).mulVec (S.b' a) := by
  have h1 := S.b'_add a S.aStar
  have h2 := S.b'_add S.aStar a
  rw [add_comm S.aStar a] at h2
  rw [← h2] at h1
  simp only [S.lam_aStar, S.b'_aStar, S.d_aStar, ha, Matrix.mulVec_zero, zero_smul, one_smul,
    zero_add, add_zero] at h1
  -- h1 : S.d a + S.b' a = (S.A' S.aStar).mulVec (S.b' a)
  calc
    S.d a = (S.d a + S.b' a) + S.b' a := (vec_add_cancel_right _ _).symm
    _ = (S.A' S.aStar).mulVec (S.b' a) + S.b' a := by rw [h1]
    _ = S.b' a + (S.A' S.aStar).mulVec (S.b' a) := add_comm _ _
    _ = (1 + S.A' S.aStar).mulVec (S.b' a) := by simp [Matrix.add_mulVec]

lemma d_add_b'_of_lam_zero {a : Vec (n + 1)} (ha : S.lam a = 0) :
    S.d a + S.b' a = (S.A' S.aStar).mulVec (S.b' a) := by
  rw [S.d_eq_of_lam_zero ha, Matrix.add_mulVec, Matrix.one_mulVec, add_comm (S.b' a),
    vec_add_cancel_right]

/-- Induced `AbelianAffineExp2 n` action on the `y₁ = 0` fiber `H₀`. -/
def restrictH0 : AbelianAffineExp2 n where
  A k := S.A' (S.ι k)
  b k := S.b' (S.ι k)
  A_zero := by rw [S.ι_zero, S.A'_zero]
  b_zero := by simp [b', S.ι_zero, G.b_zero, S.eTo_zero]
  A_add k l := by rw [S.A'_add, S.ι_add]
  b_add k l := by
    have h := S.b'_add (S.ι k) (S.ι l)
    rw [S.lam_ι, zero_smul, add_zero, ← S.ι_add] at h
    exact h
  b_bijective := by
    constructor
    · intro k l h
      dsimp only at h
      have hb : G.b (S.ι k) = G.b (S.ι l) := by
        apply S.e.injective
        change S.eTo (G.b (S.ι k)) = S.eTo (G.b (S.ι l))
        rw [S.eTo_b, S.eTo_b, S.lam_ι, S.lam_ι, h]
      exact S.ι_injective (G.b_bijective.1 hb)
    · intro y'
      obtain ⟨a, ha⟩ := G.b_bijective.2 (S.eInv (0, y'))
      have hlam : S.lam a = 0 := by
        have h := congrArg (fun x => (S.eTo x).1) ha
        rw [S.eTo_b, S.eTo_eInv] at h
        exact h
      obtain ⟨k, rfl⟩ := (S.mem_range_ι_iff a).mpr hlam
      refine ⟨k, ?_⟩
      have h := congrArg (fun x => (S.eTo x).2) ha
      rw [S.eTo_b, S.eTo_eInv] at h
      exact h

/-! ### Degree-splitting helpers across `S.e : Vec (n + 1) ≃ ZMod 2 × Vec n` -/

lemma hasDegLe1_split {f : Vec (n + 1) → ZMod 2} (hf : HasDegLe1 f) :
    HasDegLe1 (fun y' => f (S.eInv (0, y'))) ∧
    HasDegLe1 (fun y' => f (S.eInv (1, y'))) ∧
    HasDegLe0 (fun y' => f (S.eInv (0, y')) + f (S.eInv (1, y'))) := by
  rcases hf with ⟨v, c, hv⟩
  let u : Vec n := fun j => dotProduct v (S.eInv (0, Pi.single j 1))
  have hlin : ∀ y' : Vec n, dotProduct v (S.eInv (0, y')) = dotProduct u y' := by
    let φ : Vec n → ZMod 2 := fun y' => dotProduct v (S.eInv (0, y'))
    have hφ : ∀ x y, φ (x + y) = φ x + φ y := by
      intro x y
      dsimp only [φ]
      have hpair : ((0 : ZMod 2), x + y) = (0, x) + (0, y) := by ext <;> simp
      rw [hpair, S.eInv_add, dotProduct_add]
    obtain ⟨r, hr⟩ := additive_eq_dotProduct φ hφ
    have hr_eq : r = u := by
      funext j
      have hj := hr (Pi.single j 1)
      rw [dotProduct_single_right] at hj
      exact hj.symm
    rw [← hr_eq]
    exact hr
  have h1 : ∀ y' : Vec n, S.eInv (1, y') = S.v₀ + S.eInv (0, y') := by
    intro y'
    have hpair : ((1 : ZMod 2), y') = (1, 0) + (0, y') := by ext <;> simp
    rw [hpair, S.eInv_add, S.eInv_one_zero]
  refine ⟨⟨u, c, fun y' => by dsimp only; rw [hv, hlin]⟩,
    ⟨u, dotProduct v S.v₀ + c, fun y' => by
      dsimp only; rw [hv, h1, dotProduct_add, hlin]; ring⟩,
    ⟨dotProduct v S.v₀, fun y' => by
      dsimp only; rw [hv, hv, h1, dotProduct_add, hlin]
      have hr : (dotProduct u y' + c) + (dotProduct v S.v₀ + dotProduct u y' + c) =
          dotProduct v S.v₀ + (dotProduct u y' + dotProduct u y') + (c + c) := by ring
      rw [hr, zmod2_add_self, zmod2_add_self]
      simp⟩⟩

lemma hasDegLe1_of_split {f : Vec (n + 1) → ZMod 2}
    (h0 : HasDegLe1 (fun y' => f (S.eInv (0, y'))))
    (hdiff : HasDegLe0 (fun y' => f (S.eInv (0, y')) + f (S.eInv (1, y')))) :
    HasDegLe1 f := by
  rcases h0 with ⟨u, c, hu⟩
  rcases hdiff with ⟨d, hd⟩
  -- `f y = d * (S.eTo y).1 + dotProduct u (S.eTo y).2 + c`, which is affine in `y`.
  let φ : Vec (n + 1) → ZMod 2 := fun y => d * (S.eTo y).1 + dotProduct u (S.eTo y).2
  have hφ : ∀ x y, φ (x + y) = φ x + φ y := by
    intro x y
    dsimp only [φ]
    rw [S.eTo_add]
    simp only [Prod.fst_add, Prod.snd_add, mul_add, dotProduct_add]
    ring
  obtain ⟨v, hv⟩ := additive_eq_dotProduct φ hφ
  refine ⟨v, c, fun y => ?_⟩
  rw [← hv y]
  dsimp only [φ]
  have hy : y = S.eInv (S.eTo y) := (S.eInv_eTo y).symm
  conv_lhs => rw [hy]
  rcases h : S.eTo y with ⟨y₁, y'⟩
  rcases zmod2_eq_zero_or_one y₁ with rfl | rfl
  · have hhu := hu y'
    dsimp only at hhu
    rw [hhu]; simp
  · have hdd := hd y'
    have hhu := hu y'
    dsimp only at hdd hhu
    calc
      f (S.eInv (1, y'))
          = f (S.eInv (0, y')) + (f (S.eInv (0, y')) + f (S.eInv (1, y'))) :=
            (zmod2_add_cancel_left _ _).symm
      _ = (dotProduct u y' + c) + d := by rw [hdd, hhu]
      _ = d * 1 + dotProduct u y' + c := by ring

lemma hasDegLe2_of_split {f : Vec (n + 1) → ZMod 2}
    (h0 : HasDegLe2 (fun y' => f (S.eInv (0, y'))))
    (hdiff : HasDegLe1 (fun y' => f (S.eInv (0, y')) + f (S.eInv (1, y')))) :
    HasDegLe2 f := by
  -- Express `S.eTo y` as `(L₁ y, L₂ y)` with `L₁ : Vec (n+1) → ZMod 2` and `L₂ : Vec (n+1) → Vec n` linear.
  -- Show any product of two linear functionals has `HasDegLe2`, and sum them.
  have hprod : ∀ (a b : Vec (n + 1)), HasDegLe2 (fun y => dotProduct a y * dotProduct b y) := by
    intro a b
    let Q : Mat (n + 1) := fun i j => if i = j then 0 else a i * b j + a j * b i
    let ℓ : Vec (n + 1) := fun i => a i * b i
    refine ⟨Q, ℓ, 0, ⟨?_, ?_⟩, fun y => ?_⟩
    · intro i j
      by_cases hij : i = j
      · subst hij; simp [Q]
      · have hji : j ≠ i := Ne.symm hij
        simp only [Q, hij, hji, ↓reduceIte]
        ring
    · intro i; simp [Q]
    · simp only [add_zero]
      have hexp : dotProduct a y * dotProduct b y =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), a i * b j * y i * y j := by
        simp only [dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hexp]
      have hsplit : ∀ i j : Fin (n + 1),
          a i * b j * y i * y j =
            (if i < j then a i * b j * y i * y j else 0) +
            (if j < i then a i * b j * y i * y j else 0) +
            (if i = j then a i * b j * y i * y j else 0) := by
        intro i j
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt, not_lt.mpr (le_of_lt hlt), ne_of_lt hlt]
        · simp
        · simp [hgt, not_lt.mpr (le_of_lt hgt), ne_of_gt hgt]
      calc
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), a i * b j * y i * y j
            = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                ((if i < j then a i * b j * y i * y j else 0) +
                 (if j < i then a i * b j * y i * y j else 0) +
                 (if i = j then a i * b j * y i * y j else 0)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
        _ = (∑ i, ∑ j, if i < j then a i * b j * y i * y j else 0) +
            (∑ i, ∑ j, if j < i then a i * b j * y i * y j else 0) +
            (∑ i, ∑ j, if i = j then a i * b j * y i * y j else 0) := by
              simp_rw [Finset.sum_add_distrib]
        _ = quadForm Q y + dotProduct ℓ y := by
              congr 1
              · have hswap :
                    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                      if j < i then a i * b j * y i * y j else 0) =
                    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
                      if i < j then a j * b i * y i * y j else 0) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                  split_ifs <;> ring
                rw [hswap, ← Finset.sum_add_distrib]
                simp_rw [← Finset.sum_add_distrib]
                unfold quadForm
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                split_ifs with hlt
                · have hne : i ≠ j := ne_of_lt hlt
                  simp only [Q, hne, ↓reduceIte]; ring
                · simp
              · simp only [dotProduct, ℓ]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_ite_eq Finset.univ i]
                simp only [Finset.mem_univ, ↓reduceIte]
                have hy2 : y i * y i = y i := zmod2_mul_self (y i)
                calc
                  a i * b i * y i * y i = a i * b i * (y i * y i) := by ring
                  _ = a i * b i * y i := by rw [hy2]
  -- Extract linear coordinate vectors `L₂ j : Vec (n + 1)` for `(S.eTo y).2 j`.
  have hL₂_ex : ∀ j : Fin n, ∃ r : Vec (n + 1), ∀ y, (S.eTo y).2 j = dotProduct r y := by
    intro j
    apply additive_eq_dotProduct (fun y => (S.eTo y).2 j)
    intro x y
    rw [S.eTo_add]; rfl
  classical
  let L₂ : Fin n → Vec (n + 1) := fun j => Classical.choose (hL₂_ex j)
  have hL₂ : ∀ j y, (S.eTo y).2 j = dotProduct (L₂ j) y :=
    fun j => Classical.choose_spec (hL₂_ex j)
  rcases h0 with ⟨Q₀, ℓ₀, c₀, hQ₀, hf0⟩
  rcases hdiff with ⟨u, d, hfd⟩
  -- `f y = quadForm Q₀ (S.eTo y).2 + dotProduct ℓ₀ (S.eTo y).2 + c₀ + (S.eTo y).1 * (dotProduct u (S.eTo y).2 + d)`
  have hdecomp : ∀ y : Vec (n + 1),
      f y = quadForm Q₀ (S.eTo y).2 +
            (dotProduct ℓ₀ (S.eTo y).2 + c₀ + d * (S.eTo y).1) +
            (S.eTo y).1 * dotProduct u (S.eTo y).2 := by
    intro y
    have hy : y = S.eInv (S.eTo y) := (S.eInv_eTo y).symm
    conv_lhs => rw [hy]
    rcases h : S.eTo y with ⟨y₁, y'⟩
    rcases zmod2_eq_zero_or_one y₁ with rfl | rfl
    · have h0y := hf0 y'
      dsimp only at h0y
      rw [h0y]
      simp [add_assoc]
    · have h0y := hf0 y'
      have hdy := hfd y'
      dsimp only at h0y hdy
      calc
        f (S.eInv (1, y'))
            = f (S.eInv (0, y')) + (f (S.eInv (0, y')) + f (S.eInv (1, y'))) :=
              (zmod2_add_cancel_left _ _).symm
        _ = (quadForm Q₀ y' + dotProduct ℓ₀ y' + c₀) + (dotProduct u y' + d) := by rw [hdy, h0y]
        _ = quadForm Q₀ y' + (dotProduct ℓ₀ y' + c₀ + d * 1) + 1 * dotProduct u y' := by ring
  -- Part A: `y ↦ quadForm Q₀ (S.eTo y).2` has `HasDegLe2`.
  have hA : HasDegLe2 (fun y => quadForm Q₀ (S.eTo y).2) := by
    have hsum_deg : ∀ (s : Finset (Fin n × Fin n)),
        HasDegLe2 (fun y => ∑ p ∈ s,
          if p.1 < p.2 then Q₀ p.1 p.2 * (S.eTo y).2 p.1 * (S.eTo y).2 p.2 else 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        exact (HasDegLe0.toDegLe1 ⟨0, fun _ => rfl⟩).toDegLe2
      | @insert p s hp ih =>
        have hterm : HasDegLe2 (fun y =>
            if p.1 < p.2 then Q₀ p.1 p.2 * (S.eTo y).2 p.1 * (S.eTo y).2 p.2 else 0) := by
          split_ifs
          · rcases zmod2_eq_zero_or_one (Q₀ p.1 p.2) with hq | hq
            · simp only [hq, zero_mul]
              exact (HasDegLe0.toDegLe1 ⟨0, fun _ => rfl⟩).toDegLe2
            · simp only [hq, one_mul, hL₂]
              exact hprod (L₂ p.1) (L₂ p.2)
          · exact (HasDegLe0.toDegLe1 ⟨0, fun _ => rfl⟩).toDegLe2
        have hadd := hterm.add ih
        convert hadd using 1
        funext y
        rw [Finset.sum_insert hp]
    convert hsum_deg Finset.univ using 1
    funext y
    unfold quadForm
    rw [Fintype.sum_prod_type]
  -- Part B: affine part has `HasDegLe2`.
  have hB : HasDegLe2 (fun y => dotProduct ℓ₀ (S.eTo y).2 + c₀ + d * (S.eTo y).1) := by
    apply HasDegLe1.toDegLe2
    have hadd : ∀ x y,
        (dotProduct ℓ₀ (S.eTo (x + y)).2 + d * (S.eTo (x + y)).1) =
        (dotProduct ℓ₀ (S.eTo x).2 + d * (S.eTo x).1) +
        (dotProduct ℓ₀ (S.eTo y).2 + d * (S.eTo y).1) := by
      intro x y
      rw [S.eTo_add]
      simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, mul_add]
      ring
    obtain ⟨v, hv⟩ := additive_eq_dotProduct
      (fun y => dotProduct ℓ₀ (S.eTo y).2 + d * (S.eTo y).1) hadd
    refine ⟨v, c₀, fun y => ?_⟩
    rw [← hv y]; ring
  -- Part C: `(S.eTo y).1 * dotProduct u (S.eTo y).2` has `HasDegLe2`.
  have hC : HasDegLe2 (fun y => (S.eTo y).1 * dotProduct u (S.eTo y).2) := by
    have hadd : ∀ x y, dotProduct u (S.eTo (x + y)).2 =
        dotProduct u (S.eTo x).2 + dotProduct u (S.eTo y).2 := by
      intro x y; rw [S.eTo_add]; simp [dotProduct_add]
    obtain ⟨r, hr⟩ := additive_eq_dotProduct (fun y => dotProduct u (S.eTo y).2) hadd
    have hEq : (fun y => (S.eTo y).1 * dotProduct u (S.eTo y).2) =
        (fun y => dotProduct S.w y * dotProduct r y) := by
      funext y; rw [hr y]; rfl
    rw [hEq]
    exact hprod S.w r
  have htot := (hA.add hB).add hC
  convert htot using 1
  funext y
  exact hdecomp y

end NormSplit

/-! ### Part 4: Sublemma 4b -/

theorem sublemma_4b :
    ∀ {n : ℕ} (G : AbelianAffineExp2 n) (g : Vec n → ZMod 2),
      (∀ a : Vec n, HasDegLe1 (fun y => g y + g (G.apply a y))) →
      HasDegLe2 g
  | 0, _, g, _ => hasDegLe2_of_le2 (by omega) g
  | n + 1, G, g, hg => by
    let S := NormSplit.mkOf G
    let AStar : Mat n := S.A' S.aStar
    let g₀ : Vec n → ZMod 2 := fun y' => g (S.eInv (0, y'))
    let g₁ : Vec n → ZMod 2 := fun y' => g (S.eInv (1, y'))
    -- Step 2: By IH on `S.restrictH0`, `g₀` has `HasDegLe2`.
    have hg₀_diff : ∀ k : Vec n, HasDegLe1 (fun y' => g₀ y' + g₀ (S.restrictH0.apply k y')) := by
      intro k
      have hsp := (S.hasDegLe1_split (hg (S.ι k))).1
      convert hsp using 1
      funext y'
      change g (S.eInv (0, y')) + g (S.eInv (0, (S.A' (S.ι k)).mulVec y' + S.b' (S.ι k))) =
        g (S.eInv (0, y')) + g (G.apply (S.ι k) (S.eInv (0, y')))
      rw [S.apply_eInv, S.lam_ι, zero_add, zero_smul, add_zero]
    have hg₀_deg2 : HasDegLe2 g₀ := sublemma_4b S.restrictH0 g₀ hg₀_diff
    rcases hg₀_deg2 with ⟨Q₀, ℓ₀, c₀, hQ₀, hg₀_eq⟩
    -- Step 3: `Q₀` is invariant under `A_k := S.A' (S.ι k)`.
    have hAQ₀ : ∀ k : Vec n, (S.A' (S.ι k)).transpose * Q₀ * S.A' (S.ι k) = Q₀ := by
      intro k
      apply polar_invariant_of_degLe1 (ℓ := ℓ₀) (c := c₀) (b := S.b' (S.ι k)) hQ₀
      have h := hg₀_diff k
      convert h using 1
      funext y'
      dsimp only [AbelianAffineExp2.apply, NormSplit.restrictH0]
      rw [hg₀_eq y', hg₀_eq]
    -- Step 4: Express `g₁` via `g₀` using `hg S.aStar`.
    have hgstar : HasDegLe1 (fun y' => g₀ y' + g₁ (AStar.mulVec y')) := by
      have hsp := (S.hasDegLe1_split (hg S.aStar)).1
      convert hsp using 1
      funext y'
      dsimp only [g₀, g₁, AStar]
      rw [S.apply_eInv, S.lam_aStar, zero_add, zero_smul, add_zero, S.b'_aStar, add_zero]
    rcases hgstar with ⟨vStar, cStar, hvStar⟩
    have hg₁_eq : ∀ y' : Vec n,
        g₁ y' = g₀ (AStar.mulVec y') + dotProduct (AStar.transpose.mulVec vStar) y' + cStar := by
      intro y'
      have h := hvStar (AStar.mulVec y')
      dsimp only at h
      rw [Matrix.mulVec_mulVec, S.A'_mul_self, Matrix.one_mulVec] at h
      calc
        g₁ y' = g₀ (AStar.mulVec y') + (g₀ (AStar.mulVec y') + g₁ y') :=
          (zmod2_add_cancel_left _ _).symm
        _ = g₀ (AStar.mulVec y') + (dotProduct vStar (AStar.mulVec y') + cStar) := by rw [h]
        _ = g₀ (AStar.mulVec y') + dotProduct (AStar.transpose.mulVec vStar) y' + cStar := by
          rw [dotProduct_mulVec_eq, add_assoc]
    -- Step 5: Compute the linear vector of `Δ_{ι k} g (0, y') + Δ_{ι k} g (1, y')`, which is 0.
    let ℓStar : Vec n := AStar.transpose.mulVec vStar
    let M : Mat n := (1 + AStar.transpose) * Q₀
    let r : Vec n := ℓStar + (1 + AStar.transpose).mulVec ℓ₀
    have hkey : ∀ k : Vec n,
        (1 + AStar.transpose).mulVec (deltaQ Q₀ (S.A' (S.ι k))) + M.mulVec (S.b' (S.ι k)) =
          (1 + (S.A' (S.ι k)).transpose).mulVec r := by
      intro k
      let Ak := S.A' (S.ι k)
      let bk := S.b' (S.ι k)
      let uk : Vec n := deltaQ Q₀ Ak + Q₀.mulVec bk + (1 + Ak.transpose).mulVec ℓ₀
      have hΔ0 : ∀ y' : Vec n,
          g (S.eInv (0, y')) + g (G.apply (S.ι k) (S.eInv (0, y'))) =
            dotProduct uk y' + (quadForm Q₀ bk + dotProduct ℓ₀ bk) := by
        intro y'
        rw [S.apply_eInv, S.lam_ι, zero_add, zero_smul, add_zero]
        change g₀ y' + g₀ (Ak.mulVec y' + bk) = _
        rw [hg₀_eq y', hg₀_eq (Ak.mulVec y' + bk), quadForm_add hQ₀ (Ak.mulVec y') bk]
        have hq := quadForm_add_comp_eq_dot_deltaQ hQ₀ (hAQ₀ k) y'
        have hcross : dotProduct (Ak.mulVec y') (Q₀.mulVec bk) =
            dotProduct (Q₀.mulVec bk) y' := by
          have hAkbk : Ak.mulVec bk = bk := S.restrictH0.A_mulVec_b_self k
          have hAQ : Ak.transpose * Q₀ = Q₀ * Ak := by
            calc
              Ak.transpose * Q₀ = (Ak.transpose * Q₀ * Ak) * Ak := by
                rw [Matrix.mul_assoc, S.A'_mul_self, Matrix.mul_one]
              _ = Q₀ * Ak := by rw [hAQ₀ k]
          rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, hAQ, ← Matrix.mulVec_mulVec,
            hAkbk, dotProduct_comm]
        have hlin : dotProduct ℓ₀ y' + dotProduct ℓ₀ (Ak.mulVec y' + bk) =
            dotProduct ((1 + Ak.transpose).mulVec ℓ₀) y' + dotProduct ℓ₀ bk := by
          rw [dotProduct_add, dotProduct_mulVec_eq, Matrix.add_mulVec, Matrix.one_mulVec,
            add_dotProduct, add_assoc]
        have hstep :
            (quadForm Q₀ y' + dotProduct ℓ₀ y' + c₀) +
              (quadForm Q₀ (Ak.mulVec y') + quadForm Q₀ bk + dotProduct (Ak.mulVec y') (Q₀.mulVec bk) +
                dotProduct ℓ₀ (Ak.mulVec y' + bk) + c₀) =
            (quadForm Q₀ (Ak.mulVec y') + quadForm Q₀ y') +
              dotProduct (Ak.mulVec y') (Q₀.mulVec bk) +
              (dotProduct ℓ₀ y' + dotProduct ℓ₀ (Ak.mulVec y' + bk)) +
              quadForm Q₀ bk + (c₀ + c₀) := by ring
        rw [hstep, zmod2_add_self, add_zero, hq, hcross, hlin]
        simp only [uk, add_dotProduct]
        ring
      have hΔ1 : ∀ y' : Vec n,
          g (S.eInv (1, y')) + g (G.apply (S.ι k) (S.eInv (1, y'))) =
            dotProduct (AStar.transpose.mulVec uk + (1 + Ak.transpose).mulVec ℓStar) y' +
              (quadForm Q₀ bk + dotProduct ℓ₀ bk + dotProduct ℓStar (AStar.mulVec bk)) := by
        intro y'
        rw [S.apply_eInv, S.lam_ι, add_zero, one_smul, add_assoc (Ak.mulVec y'),
          S.d_add_b'_of_lam_zero (S.lam_ι k)]
        change g₁ y' + g₁ (Ak.mulVec y' + AStar.mulVec bk) = _
        rw [hg₁_eq y', hg₁_eq (Ak.mulVec y' + AStar.mulVec bk)]
        have hcomm_vec : AStar.mulVec (Ak.mulVec y' + AStar.mulVec bk) =
            Ak.mulVec (AStar.mulVec y') + bk := by
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            S.A'_mul_self, Matrix.one_mulVec, S.A'_comm]
          rw [← Matrix.mulVec_mulVec]
        rw [hcomm_vec]
        have h0apply := hΔ0 (AStar.mulVec y')
        rw [S.apply_eInv, S.lam_ι, zero_add, zero_smul, add_zero] at h0apply
        change g₀ (AStar.mulVec y') + g₀ (Ak.mulVec (AStar.mulVec y') + bk) = _ at h0apply
        have hstep :
            (g₀ (AStar.mulVec y') + dotProduct ℓStar y' + cStar) +
              (g₀ (Ak.mulVec (AStar.mulVec y') + bk) +
                dotProduct ℓStar (Ak.mulVec y' + AStar.mulVec bk) + cStar) =
            (g₀ (AStar.mulVec y') + g₀ (Ak.mulVec (AStar.mulVec y') + bk)) +
              (dotProduct ℓStar y' + dotProduct ℓStar (Ak.mulVec y')) +
              dotProduct ℓStar (AStar.mulVec bk) + (cStar + cStar) := by
          rw [dotProduct_add]; ring
        rw [hstep, zmod2_add_self, add_zero, h0apply, dotProduct_mulVec_eq]
        have hlin : dotProduct ℓStar y' + dotProduct ℓStar (Ak.mulVec y') =
            dotProduct ((1 + Ak.transpose).mulVec ℓStar) y' := by
          rw [dotProduct_mulVec_eq, Matrix.add_mulVec, Matrix.one_mulVec, add_dotProduct]
        rw [hlin, add_dotProduct]
        ring
      have hdeg0 := (S.hasDegLe1_split (hg (S.ι k))).2.2
      have hcomb : ∀ y' : Vec n,
          (g (S.eInv (0, y')) + g (G.apply (S.ι k) (S.eInv (0, y')))) +
          (g (S.eInv (1, y')) + g (G.apply (S.ι k) (S.eInv (1, y')))) =
            dotProduct ((1 + AStar.transpose).mulVec uk + (1 + Ak.transpose).mulVec ℓStar) y' +
              dotProduct ℓStar (AStar.mulVec bk) := by
        intro y'
        rw [hΔ0 y', hΔ1 y']
        have hring :
            (dotProduct uk y' + (quadForm Q₀ bk + dotProduct ℓ₀ bk)) +
              (dotProduct (AStar.transpose.mulVec uk + (1 + Ak.transpose).mulVec ℓStar) y' +
                (quadForm Q₀ bk + dotProduct ℓ₀ bk + dotProduct ℓStar (AStar.mulVec bk))) =
            (dotProduct uk y' + dotProduct (AStar.transpose.mulVec uk) y') +
              dotProduct ((1 + Ak.transpose).mulVec ℓStar) y' +
              dotProduct ℓStar (AStar.mulVec bk) +
              ((quadForm Q₀ bk + dotProduct ℓ₀ bk) + (quadForm Q₀ bk + dotProduct ℓ₀ bk)) := by
          rw [add_dotProduct (AStar.transpose.mulVec uk)]; ring
        rw [hring, zmod2_add_self, add_zero]
        have h1 : dotProduct uk y' + dotProduct (AStar.transpose.mulVec uk) y' =
            dotProduct ((1 + AStar.transpose).mulVec uk) y' := by
          rw [Matrix.add_mulVec, Matrix.one_mulVec]
          exact (add_dotProduct uk (AStar.transpose.mulVec uk) y').symm
        rw [h1, add_dotProduct ((1 + AStar.transpose).mulVec uk)]
      have hdeg0' : HasDegLe0 (fun y' =>
          dotProduct ((1 + AStar.transpose).mulVec uk + (1 + Ak.transpose).mulVec ℓStar) y' +
            dotProduct ℓStar (AStar.mulVec bk)) := by
        convert hdeg0 using 1
        funext y'
        exact (hcomb y').symm
      have hv0 := (hasDegLe0_iff_linear_zero _ _).mp hdeg0'
      -- Expand `uk` in `hv0` and rearrange using `AStar.transpose * Ak.transpose = Ak.transpose * AStar.transpose`.
      have hcommT : (1 + AStar.transpose) * (1 + Ak.transpose) =
          (1 + Ak.transpose) * (1 + AStar.transpose) := by
        have hAT : AStar.transpose * Ak.transpose = Ak.transpose * AStar.transpose := by
          rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, S.A'_comm]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hAT]
        abel
      have hexp_uk : (1 + AStar.transpose).mulVec uk =
          (1 + AStar.transpose).mulVec (deltaQ Q₀ Ak) + M.mulVec bk +
          (1 + Ak.transpose).mulVec ((1 + AStar.transpose).mulVec ℓ₀) := by
        simp only [uk, Matrix.mulVec_add, M, Matrix.mulVec_mulVec]
        rw [hcommT, ← Matrix.mulVec_mulVec]
      rw [hexp_uk] at hv0
      have hsum_r : (1 + Ak.transpose).mulVec ((1 + AStar.transpose).mulVec ℓ₀) +
          (1 + Ak.transpose).mulVec ℓStar = (1 + Ak.transpose).mulVec r := by
        rw [← Matrix.mulVec_add, add_comm ((1 + AStar.transpose).mulVec ℓ₀) ℓStar]
      rw [add_assoc, hsum_r] at hv0
      exact (vec_eq_iff_add_eq_zero _ _).mpr hv0
    -- Step 6: Take `dotProduct bk` of `hkey k` to get `∀ x, dotProduct x (M.mulVec x) = 0`.
    have hM_self : ∀ x : Vec n, dotProduct x (M.mulVec x) = 0 := by
      intro x
      obtain ⟨k, rfl⟩ := S.restrictH0.b_bijective.2 x
      let Ak := S.A' (S.ι k)
      let bk := S.b' (S.ι k)
      have hAkbk : Ak.mulVec bk = bk := S.restrictH0.A_mulVec_b_self k
      have hdot := congrArg (dotProduct bk) (hkey k)
      rw [dotProduct_add] at hdot
      have hterm1 : dotProduct bk ((1 + AStar.transpose).mulVec (deltaQ Q₀ Ak)) = 0 := by
        rw [dotProduct_mulVec_eq, Matrix.transpose_add, Matrix.transpose_one,
          Matrix.transpose_transpose, dotProduct_comm]
        rw [← quadForm_add_comp_eq_dot_deltaQ hQ₀ (hAQ₀ k)]
        have hfix : Ak.mulVec ((1 + AStar).mulVec bk) = (1 + AStar).mulVec bk := by
          rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, hAkbk,
            Matrix.mulVec_mulVec, S.A'_comm, ← Matrix.mulVec_mulVec, hAkbk]
        rw [hfix, zmod2_add_self]
      have hterm2 : dotProduct bk ((1 + Ak.transpose).mulVec r) = 0 := by
        rw [dotProduct_mulVec_eq, Matrix.transpose_add, Matrix.transpose_one,
          Matrix.transpose_transpose, Matrix.add_mulVec, Matrix.one_mulVec, hAkbk,
          vec_add_self, zero_dotProduct]
      rw [hterm1, hterm2, zero_add] at hdot
      exact hdot
    -- Step 7: `M` is symmetric, hence `AStar.transpose * Q₀ * AStar = Q₀`, hence `g₀ + g₁` has `HasDegLe1`.
    have hM_sym : M.transpose = M := (isPolarSymZeroDiag_of_self_dot_zero hM_self).transpose_eq
    have hAStarQ₀ : AStar.transpose * Q₀ * AStar = Q₀ := by
      have h1 : Q₀ * (1 + AStar) = (1 + AStar.transpose) * Q₀ := by
        simpa [M, Matrix.transpose_mul, Matrix.transpose_add, hQ₀.transpose_eq] using hM_sym
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul] at h1
      have h2 : Q₀ * AStar = AStar.transpose * Q₀ := by
        calc
          Q₀ * AStar = Q₀ + (Q₀ + Q₀ * AStar) := by rw [← add_assoc, mat_add_self, zero_add]
          _ = Q₀ + (Q₀ + AStar.transpose * Q₀) := by rw [h1]
          _ = AStar.transpose * Q₀ := by rw [← add_assoc, mat_add_self, zero_add]
      calc
        AStar.transpose * Q₀ * AStar = (Q₀ * AStar) * AStar := by rw [← h2]
        _ = Q₀ * (AStar * AStar) := Matrix.mul_assoc _ _ _
        _ = Q₀ := by rw [S.A'_mul_self, Matrix.mul_one]
    have hdiff_deg1 : HasDegLe1 (fun y' => g₀ y' + g₁ y') := by
      refine ⟨deltaQ Q₀ AStar + (1 + AStar.transpose).mulVec ℓ₀ + ℓStar, cStar, fun y' => ?_⟩
      dsimp only
      rw [hg₁_eq y', hg₀_eq y', hg₀_eq (AStar.mulVec y')]
      have hq := quadForm_add_comp_eq_dot_deltaQ hQ₀ hAStarQ₀ y'
      have hlin : dotProduct ℓ₀ y' + dotProduct ℓ₀ (AStar.mulVec y') =
          dotProduct ((1 + AStar.transpose).mulVec ℓ₀) y' := by
        rw [dotProduct_mulVec_eq, Matrix.add_mulVec, Matrix.one_mulVec, add_dotProduct]
      have hring :
          (quadForm Q₀ y' + dotProduct ℓ₀ y' + c₀) +
            (quadForm Q₀ (AStar.mulVec y') + dotProduct ℓ₀ (AStar.mulVec y') + c₀ +
              dotProduct ℓStar y' + cStar) =
          (quadForm Q₀ (AStar.mulVec y') + quadForm Q₀ y') +
            (dotProduct ℓ₀ y' + dotProduct ℓ₀ (AStar.mulVec y')) +
            dotProduct ℓStar y' + cStar + (c₀ + c₀) := by ring
      rw [hring, zmod2_add_self, add_zero, hq, hlin]
      simp only [add_dotProduct]
    exact S.hasDegLe2_of_split ⟨Q₀, ℓ₀, c₀, hQ₀, hg₀_eq⟩ hdiff_deg1

/-! ### Part 5: Sublemma 4a -/

theorem sublemma_4a :
    ∀ {n : ℕ} (G : AbelianAffineExp2 n) (p s γ : Vec n → ZMod 2),
      (∀ a y, p y + p (G.apply a y) = γ a) →
      (∀ a, HasDegLe1 (fun y => s y + s (G.apply a y) + γ a * p y)) →
      HasDegLe1 p
  | 0, _, p, _, _, _, _ => hasDegLe1_of_le1 (by omega) p
  | n + 1, G, p, s, γ, hp, hs => by
    let S := NormSplit.mkOf G
    let AStar : Mat n := S.A' S.aStar
    let p₀ : Vec n → ZMod 2 := fun y' => p (S.eInv (0, y'))
    let p₁ : Vec n → ZMod 2 := fun y' => p (S.eInv (1, y'))
    let s₀ : Vec n → ZMod 2 := fun y' => s (S.eInv (0, y'))
    let s₁ : Vec n → ZMod 2 := fun y' => s (S.eInv (1, y'))
    -- Step 2: Apply IH on `S.restrictH0` to `(p₀, s₀, γ ∘ S.ι)`.
    have hp₀_diff : ∀ k y', p₀ y' + p₀ (S.restrictH0.apply k y') = γ (S.ι k) := by
      intro k y'
      have h := hp (S.ι k) (S.eInv (0, y'))
      rw [S.apply_eInv, S.lam_ι, zero_add, zero_smul, add_zero] at h
      exact h
    have hs₀_diff : ∀ k, HasDegLe1 (fun y' =>
        s₀ y' + s₀ (S.restrictH0.apply k y') + γ (S.ι k) * p₀ y') := by
      intro k
      have hsp := (S.hasDegLe1_split (hs (S.ι k))).1
      convert hsp using 1
      funext y'
      change s (S.eInv (0, y')) + s (S.eInv (0, (S.A' (S.ι k)).mulVec y' + S.b' (S.ι k))) +
          γ (S.ι k) * p (S.eInv (0, y')) =
        s (S.eInv (0, y')) + s (G.apply (S.ι k) (S.eInv (0, y'))) + γ (S.ι k) * p (S.eInv (0, y'))
      rw [S.apply_eInv, S.lam_ι, zero_add, zero_smul, add_zero]
    have hp₀_deg1 : HasDegLe1 p₀ := sublemma_4a S.restrictH0 p₀ s₀ (fun k => γ (S.ι k)) hp₀_diff hs₀_diff
    rcases hp₀_deg1 with ⟨v₀, cp₀, hp₀_eq⟩
    -- Step 3: From `hp₀_diff`, `v₀` is fixed by `(S.A' (S.ι k))ᵀ` and `γ (S.ι k) = v₀ · b' (S.ι k)`.
    have hv₀_and_γ : ∀ k : Vec n,
        (S.A' (S.ι k)).transpose.mulVec v₀ = v₀ ∧ γ (S.ι k) = dotProduct v₀ (S.b' (S.ι k)) := by
      intro k
      have h0 : ∀ y' : Vec n,
          dotProduct ((1 + (S.A' (S.ι k)).transpose).mulVec v₀) y' +
            dotProduct v₀ (S.b' (S.ι k)) = γ (S.ι k) := by
        intro y'
        have h := hp₀_diff k y'
        dsimp only [AbelianAffineExp2.apply, NormSplit.restrictH0] at h
        rw [hp₀_eq y', hp₀_eq, dotProduct_add, dotProduct_mulVec_eq] at h
        rw [Matrix.add_mulVec, Matrix.one_mulVec, add_dotProduct]
        have hr :
            (dotProduct v₀ y' + cp₀) +
              (dotProduct ((S.A' (S.ι k)).transpose.mulVec v₀) y' + dotProduct v₀ (S.b' (S.ι k)) + cp₀) =
            (dotProduct v₀ y' + dotProduct ((S.A' (S.ι k)).transpose.mulVec v₀) y') +
              dotProduct v₀ (S.b' (S.ι k)) + (cp₀ + cp₀) := by ring
        rw [hr, zmod2_add_self, add_zero] at h
        exact h
      have hdeg0 : HasDegLe0 (fun y' =>
          dotProduct ((1 + (S.A' (S.ι k)).transpose).mulVec v₀) y' +
            dotProduct v₀ (S.b' (S.ι k))) := ⟨γ (S.ι k), h0⟩
      have hzero := (hasDegLe0_iff_linear_zero _ _).mp hdeg0
      have hfix : (S.A' (S.ι k)).transpose.mulVec v₀ = v₀ := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec] at hzero
        exact ((vec_eq_iff_add_eq_zero _ _).mpr hzero).symm
      have hγ : γ (S.ι k) = dotProduct v₀ (S.b' (S.ι k)) := by
        have h := h0 0
        simpa using h.symm
      exact ⟨hfix, hγ⟩
    -- Step 4: Express `p₁` via `p₀` using `hp S.aStar`: `p₁ y' = (AStarᵀ v₀) · y' + (cp₀ + γ aStar)`.
    let v₁ : Vec n := (1 + AStar.transpose).mulVec v₀
    have hp₁_eq : ∀ y' : Vec n,
        p₁ y' = dotProduct (v₀ + v₁) y' + (cp₀ + γ S.aStar) := by
      intro y'
      have h := hp S.aStar (S.eInv (0, AStar.mulVec y'))
      rw [S.apply_eInv, S.lam_aStar, zero_add, zero_smul, add_zero, S.b'_aStar, add_zero,
        Matrix.mulVec_mulVec, S.A'_mul_self, Matrix.one_mulVec] at h
      change p₀ (AStar.mulVec y') + p₁ y' = γ S.aStar at h
      rw [hp₀_eq, dotProduct_mulVec_eq] at h
      have hv01 : v₀ + v₁ = AStar.transpose.mulVec v₀ := by
        dsimp only [v₁]
        rw [Matrix.add_mulVec, Matrix.one_mulVec, vec_add_cancel_left]
      rw [hv01]
      calc
        p₁ y' = (dotProduct (AStar.transpose.mulVec v₀) y' + cp₀) +
                ((dotProduct (AStar.transpose.mulVec v₀) y' + cp₀) + p₁ y') :=
                (zmod2_add_cancel_left _ _).symm
        _ = (dotProduct (AStar.transpose.mulVec v₀) y' + cp₀) + γ S.aStar := by rw [h]
        _ = dotProduct (AStar.transpose.mulVec v₀) y' + (cp₀ + γ S.aStar) := by ring
    have hv₁_kill : (1 + AStar.transpose).mulVec v₁ = 0 := by
      dsimp only [v₁]
      rw [Matrix.mulVec_mulVec]
      have hsq : (1 + AStar.transpose) * (1 + AStar.transpose) = 0 := by
        have hA2 : AStar.transpose * AStar.transpose = 1 := by
          rw [← Matrix.transpose_mul, S.A'_mul_self, Matrix.transpose_one]
        calc
          (1 + AStar.transpose) * (1 + AStar.transpose)
              = 1 + AStar.transpose + AStar.transpose + AStar.transpose * AStar.transpose := by
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
          _ = (1 + 1) + (AStar.transpose + AStar.transpose) := by rw [hA2]; abel
          _ = 0 := by rw [mat_add_self, mat_add_self, add_zero]
      rw [hsq, Matrix.zero_mulVec]
    -- Step 5: Apply `sublemma_4b` to `s₀` on `S.restrictH0`.
    have hs₀_deg1 : ∀ k : Vec n, HasDegLe1 (fun y' => s₀ y' + s₀ (S.restrictH0.apply k y')) := by
      intro k
      have h1 := hs₀_diff k
      have h2 : HasDegLe1 (fun y' => γ (S.ι k) * p₀ y') := by
        refine ⟨γ (S.ι k) • v₀, γ (S.ι k) * cp₀, fun y' => ?_⟩
        dsimp only
        rw [hp₀_eq, mul_add, smul_dotProduct, smul_eq_mul]
      have hsum := h1.add h2
      convert hsum using 1
      funext y'
      rw [zmod2_add_cancel_right]
    have hs₀_deg2 : HasDegLe2 s₀ := sublemma_4b S.restrictH0 s₀ hs₀_deg1
    rcases hs₀_deg2 with ⟨Q₀, ℓ₀, c₀, hQ₀, hs₀_eq⟩
    have hAQ₀ : ∀ k : Vec n, (S.A' (S.ι k)).transpose * Q₀ * S.A' (S.ι k) = Q₀ := by
      intro k
      apply polar_invariant_of_degLe1 (ℓ := ℓ₀) (c := c₀) (b := S.b' (S.ι k)) hQ₀
      have h := hs₀_deg1 k
      convert h using 1
      funext y'
      dsimp only [AbelianAffineExp2.apply, NormSplit.restrictH0]
      rw [hs₀_eq y', hs₀_eq]
    -- Step 6: Express `s₁` via `s₀` using `hs S.aStar`.
    have hsstar : HasDegLe1 (fun y' => s₀ y' + s₁ (AStar.mulVec y')) := by
      have hsp := (S.hasDegLe1_split (hs S.aStar)).1
      have h2 : HasDegLe1 (fun y' => γ S.aStar * p₀ y') := by
        refine ⟨γ S.aStar • v₀, γ S.aStar * cp₀, fun y' => ?_⟩
        dsimp only
        rw [hp₀_eq, mul_add, smul_dotProduct, smul_eq_mul]
      have hsum := hsp.add h2
      convert hsum using 1
      funext y'
      dsimp only [s₀, s₁, p₀, AStar]
      rw [S.apply_eInv, S.lam_aStar, zero_add, zero_smul, add_zero, S.b'_aStar, add_zero,
        zmod2_add_cancel_right]
    rcases hsstar with ⟨vStar, cStar, hvStar⟩
    let ℓStar : Vec n := AStar.transpose.mulVec vStar
    have hs₁_eq : ∀ y' : Vec n,
        s₁ y' = s₀ (AStar.mulVec y') + dotProduct ℓStar y' + cStar := by
      intro y'
      have h := hvStar (AStar.mulVec y')
      dsimp only at h
      rw [Matrix.mulVec_mulVec, S.A'_mul_self, Matrix.one_mulVec] at h
      calc
        s₁ y' = s₀ (AStar.mulVec y') + (s₀ (AStar.mulVec y') + s₁ y') :=
          (zmod2_add_cancel_left _ _).symm
        _ = s₀ (AStar.mulVec y') + (dotProduct vStar (AStar.mulVec y') + cStar) := by rw [h]
        _ = s₀ (AStar.mulVec y') + dotProduct ℓStar y' + cStar := by
          rw [dotProduct_mulVec_eq, add_assoc]
    -- Step 7: Key identity for `M := (1 + AStarᵀ) * Q₀ + outer(v₁, v₀)`.
    let V10 : Mat n := Matrix.of fun i j => v₁ i * v₀ j
    let M : Mat n := (1 + AStar.transpose) * Q₀ + V10
    let r : Vec n := ℓStar + (1 + AStar.transpose).mulVec ℓ₀
    have hV10_mulVec : ∀ x : Vec n, V10.mulVec x = dotProduct v₀ x • v₁ := by
      intro x
      funext i
      simp only [V10, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hkey : ∀ k : Vec n,
        (1 + AStar.transpose).mulVec (deltaQ Q₀ (S.A' (S.ι k))) + M.mulVec (S.b' (S.ι k)) =
          (1 + (S.A' (S.ι k)).transpose).mulVec r := by
      intro k
      let Ak := S.A' (S.ι k)
      let bk := S.b' (S.ι k)
      let uk : Vec n := deltaQ Q₀ Ak + Q₀.mulVec bk + (1 + Ak.transpose).mulVec ℓ₀
      have hΔ0 : ∀ y' : Vec n,
          s (S.eInv (0, y')) + s (G.apply (S.ι k) (S.eInv (0, y'))) =
            dotProduct uk y' + (quadForm Q₀ bk + dotProduct ℓ₀ bk) := by
        intro y'
        rw [S.apply_eInv, S.lam_ι, zero_add, zero_smul, add_zero]
        change s₀ y' + s₀ (Ak.mulVec y' + bk) = _
        rw [hs₀_eq y', hs₀_eq (Ak.mulVec y' + bk), quadForm_add hQ₀ (Ak.mulVec y') bk]
        have hq := quadForm_add_comp_eq_dot_deltaQ hQ₀ (hAQ₀ k) y'
        have hcross : dotProduct (Ak.mulVec y') (Q₀.mulVec bk) =
            dotProduct (Q₀.mulVec bk) y' := by
          have hAkbk : Ak.mulVec bk = bk := S.restrictH0.A_mulVec_b_self k
          have hAQ : Ak.transpose * Q₀ = Q₀ * Ak := by
            calc
              Ak.transpose * Q₀ = (Ak.transpose * Q₀ * Ak) * Ak := by
                rw [Matrix.mul_assoc, S.A'_mul_self, Matrix.mul_one]
              _ = Q₀ * Ak := by rw [hAQ₀ k]
          rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, hAQ, ← Matrix.mulVec_mulVec,
            hAkbk, dotProduct_comm]
        have hlin : dotProduct ℓ₀ y' + dotProduct ℓ₀ (Ak.mulVec y' + bk) =
            dotProduct ((1 + Ak.transpose).mulVec ℓ₀) y' + dotProduct ℓ₀ bk := by
          rw [dotProduct_add, dotProduct_mulVec_eq, Matrix.add_mulVec, Matrix.one_mulVec,
            add_dotProduct, add_assoc]
        have hstep :
            (quadForm Q₀ y' + dotProduct ℓ₀ y' + c₀) +
              (quadForm Q₀ (Ak.mulVec y') + quadForm Q₀ bk + dotProduct (Ak.mulVec y') (Q₀.mulVec bk) +
                dotProduct ℓ₀ (Ak.mulVec y' + bk) + c₀) =
            (quadForm Q₀ (Ak.mulVec y') + quadForm Q₀ y') +
              dotProduct (Ak.mulVec y') (Q₀.mulVec bk) +
              (dotProduct ℓ₀ y' + dotProduct ℓ₀ (Ak.mulVec y' + bk)) +
              quadForm Q₀ bk + (c₀ + c₀) := by ring
        rw [hstep, zmod2_add_self, add_zero, hq, hcross, hlin]
        simp only [uk, add_dotProduct]
        ring
      have hΔ1 : ∀ y' : Vec n,
          s (S.eInv (1, y')) + s (G.apply (S.ι k) (S.eInv (1, y'))) =
            dotProduct (AStar.transpose.mulVec uk + (1 + Ak.transpose).mulVec ℓStar) y' +
              (quadForm Q₀ bk + dotProduct ℓ₀ bk + dotProduct ℓStar (AStar.mulVec bk)) := by
        intro y'
        rw [S.apply_eInv, S.lam_ι, add_zero, one_smul, add_assoc (Ak.mulVec y'),
          S.d_add_b'_of_lam_zero (S.lam_ι k)]
        change s₁ y' + s₁ (Ak.mulVec y' + AStar.mulVec bk) = _
        rw [hs₁_eq y', hs₁_eq (Ak.mulVec y' + AStar.mulVec bk)]
        have hcomm_vec : AStar.mulVec (Ak.mulVec y' + AStar.mulVec bk) =
            Ak.mulVec (AStar.mulVec y') + bk := by
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            S.A'_mul_self, Matrix.one_mulVec, S.A'_comm, ← Matrix.mulVec_mulVec]
        rw [hcomm_vec]
        have h0apply := hΔ0 (AStar.mulVec y')
        rw [S.apply_eInv, S.lam_ι, zero_add, zero_smul, add_zero] at h0apply
        change s₀ (AStar.mulVec y') + s₀ (Ak.mulVec (AStar.mulVec y') + bk) = _ at h0apply
        have hstep :
            (s₀ (AStar.mulVec y') + dotProduct ℓStar y' + cStar) +
              (s₀ (Ak.mulVec (AStar.mulVec y') + bk) +
                dotProduct ℓStar (Ak.mulVec y' + AStar.mulVec bk) + cStar) =
            (s₀ (AStar.mulVec y') + s₀ (Ak.mulVec (AStar.mulVec y') + bk)) +
              (dotProduct ℓStar y' + dotProduct ℓStar (Ak.mulVec y')) +
              dotProduct ℓStar (AStar.mulVec bk) + (cStar + cStar) := by
          rw [dotProduct_add]; ring
        rw [hstep, zmod2_add_self, add_zero, h0apply, dotProduct_mulVec_eq]
        have hlin : dotProduct ℓStar y' + dotProduct ℓStar (Ak.mulVec y') =
            dotProduct ((1 + Ak.transpose).mulVec ℓStar) y' := by
          rw [dotProduct_mulVec_eq, Matrix.add_mulVec, Matrix.one_mulVec, add_dotProduct]
        rw [hlin, add_dotProduct]
        ring
      have hpdiff : ∀ y' : Vec n,
          γ (S.ι k) * p₀ y' + γ (S.ι k) * p₁ y' =
            dotProduct (V10.mulVec bk) y' + γ (S.ι k) * γ S.aStar := by
        intro y'
        rw [hp₀_eq, hp₁_eq, add_dotProduct]
        have hcancel :
            γ (S.ι k) * (dotProduct v₀ y' + cp₀) +
              γ (S.ι k) * (dotProduct v₀ y' + dotProduct v₁ y' + (cp₀ + γ S.aStar)) =
            γ (S.ι k) * dotProduct v₁ y' + γ (S.ι k) * γ S.aStar +
              (γ (S.ι k) * dotProduct v₀ y' + γ (S.ι k) * dotProduct v₀ y') +
              (γ (S.ι k) * cp₀ + γ (S.ι k) * cp₀) := by ring
        rw [hcancel, zmod2_add_self, zmod2_add_self, add_zero, add_zero]
        rw [(hv₀_and_γ k).2, hV10_mulVec, smul_dotProduct, smul_eq_mul]
      have hdeg0 := (S.hasDegLe1_split (hs (S.ι k))).2.2
      have hdeg0' : HasDegLe0 (fun y' =>
          dotProduct ((1 + AStar.transpose).mulVec uk + (1 + Ak.transpose).mulVec ℓStar +
            V10.mulVec bk) y' +
            (dotProduct ℓStar (AStar.mulVec bk) + γ (S.ι k) * γ S.aStar)) := by
        convert hdeg0 using 1
        funext y'
        have h0 := hΔ0 y'
        have h1 := hΔ1 y'
        have hp' := hpdiff y'
        dsimp only [p₀, p₁] at hp'
        have hring :
            (s (S.eInv (0, y')) + s (G.apply (S.ι k) (S.eInv (0, y'))) + γ (S.ι k) * p (S.eInv (0, y'))) +
            (s (S.eInv (1, y')) + s (G.apply (S.ι k) (S.eInv (1, y'))) + γ (S.ι k) * p (S.eInv (1, y'))) =
            (s (S.eInv (0, y')) + s (G.apply (S.ι k) (S.eInv (0, y')))) +
            (s (S.eInv (1, y')) + s (G.apply (S.ι k) (S.eInv (1, y')))) +
            (γ (S.ι k) * p (S.eInv (0, y')) + γ (S.ι k) * p (S.eInv (1, y'))) := by ring
        rw [hring, h0, h1, hp']
        have hring2 :
            (dotProduct uk y' + (quadForm Q₀ bk + dotProduct ℓ₀ bk)) +
              (dotProduct (AStar.transpose.mulVec uk + (1 + Ak.transpose).mulVec ℓStar) y' +
                (quadForm Q₀ bk + dotProduct ℓ₀ bk + dotProduct ℓStar (AStar.mulVec bk))) +
              (dotProduct (V10.mulVec bk) y' + γ (S.ι k) * γ S.aStar) =
            (dotProduct uk y' + dotProduct (AStar.transpose.mulVec uk) y') +
              dotProduct ((1 + Ak.transpose).mulVec ℓStar) y' +
              dotProduct (V10.mulVec bk) y' +
              (dotProduct ℓStar (AStar.mulVec bk) + γ (S.ι k) * γ S.aStar) +
              ((quadForm Q₀ bk + dotProduct ℓ₀ bk) + (quadForm Q₀ bk + dotProduct ℓ₀ bk)) := by
          rw [add_dotProduct (AStar.transpose.mulVec uk)]; ring
        rw [hring2, zmod2_add_self, add_zero]
        have h1' : dotProduct uk y' + dotProduct (AStar.transpose.mulVec uk) y' =
            dotProduct ((1 + AStar.transpose).mulVec uk) y' := by
          rw [Matrix.add_mulVec, Matrix.one_mulVec]
          exact (add_dotProduct uk (AStar.transpose.mulVec uk) y').symm
        rw [h1', add_dotProduct ((1 + AStar.transpose).mulVec uk + (1 + Ak.transpose).mulVec ℓStar),
          add_dotProduct ((1 + AStar.transpose).mulVec uk)]
      have hv0 := (hasDegLe0_iff_linear_zero _ _).mp hdeg0'
      have hcommT : (1 + AStar.transpose) * (1 + Ak.transpose) =
          (1 + Ak.transpose) * (1 + AStar.transpose) := by
        have hAT : AStar.transpose * Ak.transpose = Ak.transpose * AStar.transpose := by
          rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, S.A'_comm]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hAT]
        abel
      have hexp_uk : (1 + AStar.transpose).mulVec uk =
          (1 + AStar.transpose).mulVec (deltaQ Q₀ Ak) + ((1 + AStar.transpose) * Q₀).mulVec bk +
          (1 + Ak.transpose).mulVec ((1 + AStar.transpose).mulVec ℓ₀) := by
        simp only [uk, Matrix.mulVec_add, Matrix.mulVec_mulVec]
        rw [hcommT, ← Matrix.mulVec_mulVec]
      rw [hexp_uk] at hv0
      have hrearr :
          (1 + AStar.transpose).mulVec (deltaQ Q₀ Ak) + ((1 + AStar.transpose) * Q₀).mulVec bk +
            (1 + Ak.transpose).mulVec ((1 + AStar.transpose).mulVec ℓ₀) +
            (1 + Ak.transpose).mulVec ℓStar + V10.mulVec bk =
          ((1 + AStar.transpose).mulVec (deltaQ Q₀ Ak) + M.mulVec bk) +
            (1 + Ak.transpose).mulVec r := by
        simp only [M, r, Matrix.add_mulVec, Matrix.mulVec_add]
        abel
      rw [hrearr] at hv0
      exact (vec_eq_iff_add_eq_zero _ _).mpr hv0
    -- Step 8: Take `dotProduct bk` of `hkey k` to get `M.transpose = M`.
    have hM_self : ∀ x : Vec n, dotProduct x (M.mulVec x) = 0 := by
      intro x
      obtain ⟨k, rfl⟩ := S.restrictH0.b_bijective.2 x
      let Ak := S.A' (S.ι k)
      let bk := S.b' (S.ι k)
      have hAkbk : Ak.mulVec bk = bk := S.restrictH0.A_mulVec_b_self k
      have hdot := congrArg (dotProduct bk) (hkey k)
      rw [dotProduct_add] at hdot
      have hterm1 : dotProduct bk ((1 + AStar.transpose).mulVec (deltaQ Q₀ Ak)) = 0 := by
        rw [dotProduct_mulVec_eq, Matrix.transpose_add, Matrix.transpose_one,
          Matrix.transpose_transpose, dotProduct_comm]
        rw [← quadForm_add_comp_eq_dot_deltaQ hQ₀ (hAQ₀ k)]
        have hfix : Ak.mulVec ((1 + AStar).mulVec bk) = (1 + AStar).mulVec bk := by
          rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, hAkbk,
            Matrix.mulVec_mulVec, S.A'_comm, ← Matrix.mulVec_mulVec, hAkbk]
        rw [hfix, zmod2_add_self]
      have hterm2 : dotProduct bk ((1 + Ak.transpose).mulVec r) = 0 := by
        rw [dotProduct_mulVec_eq, Matrix.transpose_add, Matrix.transpose_one,
          Matrix.transpose_transpose, Matrix.add_mulVec, Matrix.one_mulVec, hAkbk,
          vec_add_self, zero_dotProduct]
      rw [hterm1, hterm2, zero_add] at hdot
      exact hdot
    have hM_sym : M.transpose = M := (isPolarSymZeroDiag_of_self_dot_zero hM_self).transpose_eq
    -- Step 9: Multiply `M.transpose = M` on the left by `1 + AStarᵀ` to deduce `v₁ = 0`.
    have hv₁_zero : v₁ = 0 := by
      apply vec_eq_of_dotProduct_eq
      intro x
      have hsq : (1 + AStar.transpose) * (1 + AStar.transpose) = 0 := by
        have hA2 : AStar.transpose * AStar.transpose = 1 := by
          rw [← Matrix.transpose_mul, S.A'_mul_self, Matrix.transpose_one]
        calc
          (1 + AStar.transpose) * (1 + AStar.transpose)
              = 1 + AStar.transpose + AStar.transpose + AStar.transpose * AStar.transpose := by
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
          _ = (1 + 1) + (AStar.transpose + AStar.transpose) := by rw [hA2]; abel
          _ = 0 := by rw [mat_add_self, mat_add_self, add_zero]
      have hmul : (1 + AStar.transpose) * M.transpose = (1 + AStar.transpose) * M :=
        congrArg ((1 + AStar.transpose) * ·) hM_sym
      have hR : (1 + AStar.transpose) * M = 0 := by
        dsimp only [M]
        rw [Matrix.mul_add, ← Matrix.mul_assoc, hsq, Matrix.zero_mul, zero_add]
        apply mat_eq_of_mulVec_eq
        intro y
        rw [← Matrix.mulVec_mulVec, hV10_mulVec, Matrix.mulVec_smul, hv₁_kill, smul_zero,
          Matrix.zero_mulVec]
      have hL : (1 + AStar.transpose) * M.transpose =
          (1 + AStar.transpose) * Q₀ * (1 + AStar) + (1 + AStar.transpose) * V10.transpose := by
        simp only [M, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one,
          Matrix.transpose_transpose, hQ₀.transpose_eq, Matrix.mul_add, Matrix.mul_assoc]
      rw [hL, hR] at hmul
      have hdot := congrArg (fun N : Mat n => dotProduct x (N.mulVec x)) hmul
      simp only [Matrix.add_mulVec, dotProduct_add, Matrix.zero_mulVec, dotProduct_zero] at hdot
      have hQterm : dotProduct x (((1 + AStar.transpose) * Q₀ * (1 + AStar)).mulVec x) = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq,
          Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_transpose,
          ← Matrix.mulVec_mulVec]
        exact hQ₀.self_dot_mulVec ((1 + AStar).mulVec x)
      have hVterm : dotProduct x (((1 + AStar.transpose) * V10.transpose).mulVec x) =
          dotProduct v₁ x := by
        have hVt : V10.transpose.mulVec x = dotProduct v₁ x • v₀ := by
          funext i
          simp only [V10, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
            Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [← Matrix.mulVec_mulVec, hVt, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        change dotProduct v₁ x * dotProduct x v₁ = dotProduct v₁ x
        rw [dotProduct_comm x v₁, zmod2_mul_self]
      rw [hQterm, zero_add, hVterm] at hdot
      simpa using hdot
    -- Step 10: `v₁ = 0` implies `p₀ + p₁` is constant, so `p` has `HasDegLe1`.
    have hdiff_deg0 : HasDegLe0 (fun y' => p₀ y' + p₁ y') := by
      refine ⟨γ S.aStar, fun y' => ?_⟩
      dsimp only
      rw [hp₀_eq y', hp₁_eq y', hv₁_zero, add_zero]
      have hring : (dotProduct v₀ y' + cp₀) + (dotProduct v₀ y' + (cp₀ + γ S.aStar)) =
          γ S.aStar + (dotProduct v₀ y' + dotProduct v₀ y') + (cp₀ + cp₀) := by ring
      rw [hring, zmod2_add_self, zmod2_add_self]
      simp
    exact S.hasDegLe1_of_split ⟨v₀, cp₀, hp₀_eq⟩ hdiff_deg0

/-! ### Part 6: Monomial `C3` diagonal square lies in `D2` -/

private lemma complex_mul_star_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  change z * starRingEnd ℂ z = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private lemma complex_star_mul_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm]
  exact complex_mul_star_of_norm_one hz

private lemma complex_eq_one_or_neg_one_of_sq_eq_one {z : ℂ} (h : z * z = 1) :
    z = 1 ∨ z = -1 := by
  have hfac : (z - 1) * (z + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; linear_combination h1
  · right; linear_combination h2

private lemma exists_zmod2Sign_of_sq_eq_one {z : ℂ} (h : z * z = 1) :
    ∃ b : ZMod 2, z = zmod2Sign b := by
  rcases complex_eq_one_or_neg_one_of_sq_eq_one h with rfl | rfl
  · exact ⟨0, by simp [zmod2Sign]⟩
  · exact ⟨1, by simp [zmod2Sign]⟩

private lemma exists_zmod2I_zmod2Sign_of_pow_four_eq_one {z : ℂ} (h : z ^ 4 = 1) :
    ∃ p s : ZMod 2, z = zmod2I p * zmod2Sign s := by
  have h2 : (z * z) * (z * z) = 1 := by linear_combination h
  rcases complex_eq_one_or_neg_one_of_sq_eq_one h2 with hsq | hsq
  · rcases complex_eq_one_or_neg_one_of_sq_eq_one hsq with rfl | rfl
    · exact ⟨0, 0, by simp [zmod2I, zmod2Sign]⟩
    · exact ⟨0, 1, by simp [zmod2I, zmod2Sign]⟩
  · have hfac : (z - Complex.I) * (z + Complex.I) = 0 := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination hsq - hI
    rcases mul_eq_zero.mp hfac with h1 | h2
    · refine ⟨1, 0, ?_⟩
      simp only [zmod2I_one, zmod2Sign_zero, mul_one]
      linear_combination h1
    · refine ⟨1, 1, ?_⟩
      simp only [zmod2I_one, zmod2Sign_one, mul_neg, mul_one]
      linear_combination h2

private lemma zmod2Sign_injective : Function.Injective zmod2Sign := by
  intro x y h
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
  simp only [zmod2Sign_zero, zmod2Sign_one] at h
  · rfl
  · norm_num at h
  · norm_num at h
  · rfl

private lemma zmod2I_mul_star_zmod2I (x y : ZMod 2) :
    zmod2I x * star (zmod2I y) = star (zmod2I (x + y)) * zmod2Sign ((x + y) * x) := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
  simp [zmod2I, zmod2Sign, zmod2_one_add_one]

private lemma star_zmod2I_mul_zmod2Sign_eq_iff (p₁ s₁ p₂ s₂ : ZMod 2) :
    star (zmod2I p₁) * zmod2Sign s₁ = star (zmod2I p₂) * zmod2Sign s₂ ↔
      p₁ = p₂ ∧ s₁ = s₂ := by
  constructor
  · intro h
    have hsq : star (zmod2I p₁) * star (zmod2I p₁) = star (zmod2I p₂) * star (zmod2I p₂) := by
      have h1 := congrArg (fun z : ℂ => z * z) h
      have hs1 : zmod2Sign s₁ * zmod2Sign s₁ = 1 := zmod2Sign_mul_self s₁
      have hs2 : zmod2Sign s₂ * zmod2Sign s₂ = 1 := zmod2Sign_mul_self s₂
      calc
        star (zmod2I p₁) * star (zmod2I p₁)
            = (star (zmod2I p₁) * zmod2Sign s₁) * (star (zmod2I p₁) * zmod2Sign s₁) := by
              rw [show (star (zmod2I p₁) * zmod2Sign s₁) * (star (zmod2I p₁) * zmod2Sign s₁) =
                  (star (zmod2I p₁) * star (zmod2I p₁)) * (zmod2Sign s₁ * zmod2Sign s₁) by ring,
                hs1, mul_one]
        _ = (star (zmod2I p₂) * zmod2Sign s₂) * (star (zmod2I p₂) * zmod2Sign s₂) := h1
        _ = star (zmod2I p₂) * star (zmod2I p₂) := by
              rw [show (star (zmod2I p₂) * zmod2Sign s₂) * (star (zmod2I p₂) * zmod2Sign s₂) =
                  (star (zmod2I p₂) * star (zmod2I p₂)) * (zmod2Sign s₂ * zmod2Sign s₂) by ring,
                hs2, mul_one]
    have hp : p₁ = p₂ := by
      apply zmod2Sign_injective
      have hst : ∀ x : ZMod 2, star (zmod2I x) * star (zmod2I x) = zmod2Sign x := by
        intro x
        rw [← star_mul, zmod2I_sq, star_zmod2Sign]
      rwa [hst p₁, hst p₂] at hsq
    subst hp
    have hne : star (zmod2I p₁) ≠ 0 := by
      intro hz
      have hn : ‖star (zmod2I p₁)‖ = 1 := by rw [norm_star, norm_zmod2I]
      rw [hz, norm_zero] at hn
      exact zero_ne_one hn
    have hs : zmod2Sign s₁ = zmod2Sign s₂ := mul_left_cancel₀ hne h
    exact ⟨rfl, zmod2Sign_injective hs⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma pauliOp_apply {n : ℕ} (a b y z : Vec n) :
    pauliOp a b y z =
      if z = y + a then zmod2I (dotProduct a b) * zmod2Sign (dotProduct b z) else 0 := by
  simp only [pauliOp, Matrix.smul_apply, Matrix.mul_apply, pauliX, pauliZ, Matrix.diagonal_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single (y + a)]
  · simp only [↓reduceIte, one_mul]
    by_cases hz : z = y + a
    · subst hz; simp
    · have hne : y + a ≠ z := Ne.symm hz
      simp [hz, hne]
  · intro x _ hx
    simp [hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma monomial_apply {n : ℕ} (d : Vec n → ℂ) (π : Equiv.Perm (Vec n)) (y x : Vec n) :
    (Matrix.diagonal d * permMatrix π) y x = if x = π.symm y then d y else 0 := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, permMatrix]
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte]
    by_cases h : x = π.symm y
    · subst h; simp
    · have hne : y ≠ π x := by
        intro hy; apply h
        rw [hy, Equiv.symm_apply_apply]
      simp [h, hne]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma monomial_conj_pauliX_eq {n : ℕ} (d : Vec n → ℂ) (π : Equiv.Perm (Vec n))
    (a : Vec n) :
    let f : Equiv.Perm (Vec n) :=
      { toFun := fun y => π (π.symm y + a)
        invFun := fun y => π (π.symm y + a)
        left_inv := fun y => by simp [vec_add_cancel_right]
        right_inv := fun y => by simp [vec_add_cancel_right] }
    let D : Vec n → ℂ := fun y => d y * star (d (f y))
    (Matrix.diagonal d * permMatrix π) * pauliOp a 0 * (Matrix.diagonal d * permMatrix π).conjTranspose =
      Matrix.diagonal D * permMatrix f := by
  intro f D
  ext y z
  have h1 : ((Matrix.diagonal d * permMatrix π) * pauliOp a 0) y (π.symm z) =
      if π.symm z = π.symm y + a then d y else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm y)]
    · rw [monomial_apply, pauliOp_apply]
      simp [dotProduct_zero, zero_dotProduct, zmod2I_zero, zmod2Sign_zero]
    · intro u _ hu
      rw [monomial_apply]
      simp [hu]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hLHS : ((Matrix.diagonal d * permMatrix π) * pauliOp a 0 *
      (Matrix.diagonal d * permMatrix π).conjTranspose) y z =
      if π.symm z = π.symm y + a then d y * star (d z) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm z)]
    · rw [Matrix.conjTranspose_apply, monomial_apply, h1]
      simp only [↓reduceIte]
      split_ifs <;> simp
    · intro v _ hv
      rw [Matrix.conjTranspose_apply, monomial_apply]
      simp [hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hLHS, monomial_apply]
  have hiff : z = f.symm y ↔ π.symm z = π.symm y + a := by
    change z = π (π.symm y + a) ↔ π.symm z = π.symm y + a
    constructor
    · intro h; rw [h, Equiv.symm_apply_apply]
    · intro h; rw [← h, Equiv.apply_symm_apply]
  by_cases hz : z = f.symm y
  · have hz' : π.symm z = π.symm y + a := hiff.mp hz
    have hfy : f y = z := by rw [hz]; rfl
    split_ifs
    dsimp only [D]; rw [hfy]
  · have hz' : π.symm z ≠ π.symm y + a := fun h => hz (hiff.mpr h)
    split_ifs <;> first | rfl | contradiction

private lemma monomial_conj_pauliZ_apply {n : ℕ} (D : Vec n → ℂ) (f : Equiv.Perm (Vec n))
    (hD : ∀ y, ‖D y‖ = 1) (b y z : Vec n) :
    ((Matrix.diagonal D * permMatrix f) * pauliOp 0 b *
      (Matrix.diagonal D * permMatrix f).conjTranspose) y z =
      if y = z then zmod2Sign (dotProduct b (f.symm y)) else 0 := by
  have h1 : ∀ v, ((Matrix.diagonal D * permMatrix f) * pauliOp 0 b) y v =
      if v = f.symm y then D y * zmod2Sign (dotProduct b v) else 0 := by
    intro v
    rw [Matrix.mul_apply, Finset.sum_eq_single (f.symm y)]
    · rw [monomial_apply, pauliOp_apply]
      simp only [↓reduceIte, zero_dotProduct, zmod2I_zero, one_mul, add_zero]
      split_ifs <;> simp
    · intro u _ hu
      rw [monomial_apply]
      simp [hu]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [Matrix.mul_apply, Finset.sum_eq_single (f.symm z)]
  · rw [Matrix.conjTranspose_apply, monomial_apply, h1]
    simp only [↓reduceIte]
    by_cases hyz : y = z
    · subst hyz
      simp only [↓reduceIte]
      calc
        D y * zmod2Sign (dotProduct b (f.symm y)) * star (D y)
            = (D y * star (D y)) * zmod2Sign (dotProduct b (f.symm y)) := by ring
        _ = zmod2Sign (dotProduct b (f.symm y)) := by
            rw [complex_mul_star_of_norm_one (hD y), one_mul]
    · have hne : f.symm z ≠ f.symm y := fun h => hyz (f.symm.injective h).symm
      simp [hyz, hne]
  · intro v _ hv
    rw [Matrix.conjTranspose_apply, monomial_apply]
    simp [hv]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma monomial_in_c2_involutive {n : ℕ} (D : Vec n → ℂ) (f : Equiv.Perm (Vec n))
    (hD : ∀ y, ‖D y‖ = 1) (hinv : ∀ y, f (f y) = y)
    (hC2 : InC2 (Matrix.diagonal D * permMatrix f)) :
    (∃ (A : Mat n) (b : Vec n), ∀ y, f y = A.mulVec y + b) ∧
    (∃ r : Vec n, ∀ y, D y * D y = (D 0 * D 0) * zmod2Sign (dotProduct r y)) := by
  have hfsymm : ∀ y, f.symm y = f y := by
    intro y
    apply f.injective
    rw [Equiv.apply_symm_apply, hinv]
  -- Part 1: `f` is affine.
  have hcoord : ∀ i : Fin n, ∃ c : Vec n, ∀ y, f y i = dotProduct c y + f 0 i := by
    intro i
    obtain ⟨α, a', c', hα, hEq⟩ := hC2.2 0 (Pi.single i 1)
    have ha0 : a' = 0 := by
      by_contra hne
      have h0a := congrArg (fun M : QubitMat n => M 0 a') hEq
      rw [monomial_conj_pauliZ_apply D f hD] at h0a
      simp only [Matrix.smul_apply, pauliOp_apply, zero_add, ↓reduceIte, smul_eq_mul] at h0a
      have h0ne : (0 : Vec n) ≠ a' := Ne.symm hne
      simp only [h0ne, ↓reduceIte] at h0a
      have hn : ‖α * (zmod2I (dotProduct a' c') * zmod2Sign (dotProduct c' a'))‖ = 1 := by
        rw [norm_mul, norm_mul, hα, norm_zmod2I, norm_zmod2Sign, mul_one, mul_one]
      rw [← h0a, norm_zero] at hn
      exact zero_ne_one hn
    subst ha0
    have hdiag : ∀ y : Vec n, zmod2Sign (f y i) = α * zmod2Sign (dotProduct c' y) := by
      intro y
      have hy := congrArg (fun M : QubitMat n => M y y) hEq
      rw [monomial_conj_pauliZ_apply D f hD] at hy
      simpa [pauliOp_apply, hfsymm, dotProduct_single_left, zmod2I_zero] using hy
    have hα_val : α = zmod2Sign (f 0 i) := by
      have h0 := hdiag 0
      simpa [dotProduct_zero, zmod2Sign_zero] using h0.symm
    refine ⟨c', fun y => ?_⟩
    apply zmod2Sign_injective
    rw [hdiag y, hα_val, zmod2Sign_add, mul_comm]
  classical
  let A : Mat n := fun i => Classical.choose (hcoord i)
  let b : Vec n := f 0
  have hf_aff : ∀ y : Vec n, f y = A.mulVec y + b := by
    intro y
    funext i
    exact Classical.choose_spec (hcoord i) y
  -- Part 2: `D(y)^2 = D(0)^2 * zmod2Sign (r · y)`.
  have hA_surj : Function.Surjective (fun u : Vec n => A.mulVec u) := by
    intro z
    obtain ⟨u, hu⟩ := f.surjective (z + b)
    refine ⟨u, ?_⟩
    rw [hf_aff u] at hu
    calc
      A.mulVec u = (A.mulVec u + b) + b := (vec_add_cancel_right _ _).symm
      _ = (z + b) + b := by rw [hu]
      _ = z := vec_add_cancel_right _ _
  have hconst_ratio : ∀ z y : Vec n,
      (D y * D y) * star (D (y + z) * D (y + z)) = (D 0 * D 0) * star (D z * D z) := by
    intro z y
    obtain ⟨u, rfl⟩ := hA_surj z
    obtain ⟨α, a', b', hα, hEq⟩ := hC2.2 u 0
    have hconj : ∀ x : Vec n,
        ((Matrix.diagonal D * permMatrix f) * pauliOp u 0 *
          (Matrix.diagonal D * permMatrix f).conjTranspose) x (x + A.mulVec u) =
          D x * star (D (x + A.mulVec u)) := by
      intro x
      rw [monomial_conj_pauliX_eq]
      have hfx : f (f.symm x + u) = x + A.mulVec u := by
        rw [hfsymm, hf_aff (f x + u), Matrix.mulVec_add, add_comm (A.mulVec (f x)),
          add_assoc, ← hf_aff (f x), hinv x, add_comm]
      rw [monomial_apply]
      have hsymm : x + A.mulVec u = f (f.symm x + u) := hfx.symm
      simp [hsymm]
    have ha'_eq : a' = A.mulVec u := by
      by_contra hne
      have h0 := congrArg (fun M : QubitMat n => M 0 (A.mulVec u)) hEq
      have hc0 := hconj 0
      rw [zero_add] at hc0
      rw [hc0] at h0
      simp only [Matrix.smul_apply, pauliOp_apply, zero_add, smul_eq_mul] at h0
      have hne' : A.mulVec u ≠ a' := Ne.symm hne
      simp only [hne', ↓reduceIte, mul_zero] at h0
      have hn : ‖D 0 * star (D (A.mulVec u))‖ = 1 := by
        rw [norm_mul, norm_star, hD 0, hD (A.mulVec u), mul_one]
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    subst ha'_eq
    have hsq_eq : ∀ x : Vec n,
        (D x * D x) * star (D (x + A.mulVec u) * D (x + A.mulVec u)) =
          (α * zmod2I (dotProduct (A.mulVec u) b')) * (α * zmod2I (dotProduct (A.mulVec u) b')) := by
      intro x
      have hx := congrArg (fun M : QubitMat n => M x (x + A.mulVec u)) hEq
      rw [hconj x] at hx
      simp only [Matrix.smul_apply, pauliOp_apply, ↓reduceIte, smul_eq_mul] at hx
      have hx2 := congrArg (fun w : ℂ => w * w) hx
      have hL : (D x * star (D (x + A.mulVec u))) * (D x * star (D (x + A.mulVec u))) =
          (D x * D x) * star (D (x + A.mulVec u) * D (x + A.mulVec u)) := by
        rw [star_mul]; ring
      have hR : (α * (zmod2I (dotProduct (A.mulVec u) b') * zmod2Sign (dotProduct b' (x + A.mulVec u)))) *
          (α * (zmod2I (dotProduct (A.mulVec u) b') * zmod2Sign (dotProduct b' (x + A.mulVec u)))) =
          (α * zmod2I (dotProduct (A.mulVec u) b')) * (α * zmod2I (dotProduct (A.mulVec u) b')) := by
        have hs := zmod2Sign_mul_self (dotProduct b' (x + A.mulVec u))
        calc
          _ = ((α * zmod2I (dotProduct (A.mulVec u) b')) * (α * zmod2I (dotProduct (A.mulVec u) b'))) *
                (zmod2Sign (dotProduct b' (x + A.mulVec u)) * zmod2Sign (dotProduct b' (x + A.mulVec u))) := by ring
          _ = _ := by rw [hs, mul_one]
      rwa [hL, hR] at hx2
    rw [hsq_eq y, ← hsq_eq 0, zero_add]
  let χ : Vec n → ℂ := fun y => (D y * D y) * star (D 0 * D 0)
  have hD2_norm : ∀ y, ‖D y * D y‖ = 1 := fun y => by rw [norm_mul, hD y, mul_one]
  have hχ_mul : ∀ y z : Vec n, χ (y + z) = χ y * χ z := by
    intro y z
    have hr := hconst_ratio z y
    have hmul := congrArg (fun w : ℂ =>
      w * (D (y + z) * D (y + z)) * (D z * D z) * star (D 0 * D 0) * star (D 0 * D 0)) hr
    have h1 : ∀ w : ℂ, ‖w‖ = 1 → star w * w = 1 := fun w hw => complex_star_mul_of_norm_one hw
    have h2 : ∀ w : ℂ, ‖w‖ = 1 → w * star w = 1 := fun w hw => complex_mul_star_of_norm_one hw
    have hL : (D y * D y) * star (D (y + z) * D (y + z)) * (D (y + z) * D (y + z)) *
        (D z * D z) * star (D 0 * D 0) * star (D 0 * D 0) = χ y * χ z := by
      calc
        _ = (D y * D y) * (star (D (y + z) * D (y + z)) * (D (y + z) * D (y + z))) *
            (D z * D z) * star (D 0 * D 0) * star (D 0 * D 0) := by ring
        _ = (D y * D y) * 1 * (D z * D z) * star (D 0 * D 0) * star (D 0 * D 0) := by
            rw [h1 _ (hD2_norm (y + z))]
        _ = χ y * χ z := by dsimp only [χ]; ring
    have hR : (D 0 * D 0) * star (D z * D z) * (D (y + z) * D (y + z)) *
        (D z * D z) * star (D 0 * D 0) * star (D 0 * D 0) = χ (y + z) := by
      calc
        _ = ((D 0 * D 0) * star (D 0 * D 0)) * (star (D z * D z) * (D z * D z)) *
            ((D (y + z) * D (y + z)) * star (D 0 * D 0)) := by ring
        _ = 1 * 1 * χ (y + z) := by
            rw [h2 _ (hD2_norm 0), h1 _ (hD2_norm z)]
        _ = χ (y + z) := by ring
    rw [hL, hR] at hmul
    exact hmul.symm
  have hχ0 : χ 0 = 1 := complex_mul_star_of_norm_one (hD2_norm 0)
  have hχ_sq : ∀ y, χ y * χ y = 1 := by
    intro y
    rw [← hχ_mul, vec_add_self, hχ0]
  have hφ_ex : ∀ y, ∃ b : ZMod 2, χ y = zmod2Sign b :=
    fun y => exists_zmod2Sign_of_sq_eq_one (hχ_sq y)
  let φ : Vec n → ZMod 2 := fun y => Classical.choose (hφ_ex y)
  have hφ : ∀ y, χ y = zmod2Sign (φ y) := fun y => Classical.choose_spec (hφ_ex y)
  have hφ_add : ∀ y z, φ (y + z) = φ y + φ z := by
    intro y z
    apply zmod2Sign_injective
    rw [zmod2Sign_add, ← hφ, ← hφ, ← hφ, hχ_mul]
  obtain ⟨r, hr⟩ := additive_eq_dotProduct φ hφ_add
  refine ⟨⟨A, b, hf_aff⟩, ⟨r, fun y => ?_⟩⟩
  have hy := hφ y
  rw [hr y] at hy
  calc
    D y * D y = (D 0 * D 0) * ((D y * D y) * star (D 0 * D 0)) := by
      rw [show (D 0 * D 0) * ((D y * D y) * star (D 0 * D 0)) =
          ((D 0 * D 0) * star (D 0 * D 0)) * (D y * D y) by ring,
        complex_mul_star_of_norm_one (hD2_norm 0), one_mul]
    _ = (D 0 * D 0) * zmod2Sign (dotProduct r y) := by rw [← hy]

theorem monomial_c3_diagonal_square_in_d2 {n : ℕ}
    (d : Vec n → ℂ) (π : Equiv.Perm (Vec n))
    (hd : ∀ y, ‖d y‖ = 1)
    (hV : InC3 (Matrix.diagonal d * permMatrix π)) :
    InD2 (Matrix.diagonal (fun y => d y * d y)) := by
  classical
  let f : Vec n → Equiv.Perm (Vec n) := fun a =>
    { toFun := fun y => π (π.symm y + a)
      invFun := fun y => π (π.symm y + a)
      left_inv := fun y => by simp [vec_add_cancel_right]
      right_inv := fun y => by simp [vec_add_cancel_right] }
  let D : Vec n → Vec n → ℂ := fun a y => d y * star (d (f a y))
  have hD_norm : ∀ a y, ‖D a y‖ = 1 := fun a y => by
    simp only [D, norm_mul, norm_star, hd, mul_one]
  have hC2 : ∀ a : Vec n, InC2 (Matrix.diagonal (D a) * permMatrix (f a)) := by
    intro a
    have h := hV.2 a 0
    rw [monomial_conj_pauliX_eq] at h
    exact h
  have hstruct : ∀ a : Vec n,
      (∃ (A : Mat n) (b : Vec n), ∀ y, f a y = A.mulVec y + b) ∧
      (∃ r : Vec n, ∀ y, D a y * D a y = (D a 0 * D a 0) * zmod2Sign (dotProduct r y)) :=
    fun a => monomial_in_c2_involutive (D a) (f a) (hD_norm a) (fun y => (f a).left_inv y) (hC2 a)
  let A : Vec n → Mat n := fun a => Classical.choose (hstruct a).1
  let b : Vec n → Vec n := fun a => Classical.choose (Classical.choose_spec (hstruct a).1)
  have hf_eq : ∀ a y, f a y = (A a).mulVec y + b a :=
    fun a => Classical.choose_spec (Classical.choose_spec (hstruct a).1)
  let r : Vec n → Vec n := fun a => Classical.choose (hstruct a).2
  have hD2_eq : ∀ a y, D a y * D a y = (D a 0 * D a 0) * zmod2Sign (dotProduct (r a) y) :=
    fun a => Classical.choose_spec (hstruct a).2
  -- Build `G : AbelianAffineExp2 n` from `(A, b)`.
  have hb_eq : ∀ a, b a = π (π.symm 0 + a) := by
    intro a
    have h0 := hf_eq a 0
    simpa [f] using h0.symm
  have hb_zero : b 0 = 0 := by simp [hb_eq]
  have hA_zero : A 0 = 1 := by
    apply mat_eq_of_mulVec_eq
    intro y
    have h := hf_eq 0 y
    simp only [f, Equiv.coe_fn_mk, add_zero, Equiv.apply_symm_apply, hb_zero] at h
    simpa using h.symm
  have hf_comp : ∀ a c y, f a (f c y) = f (a + c) y := by
    intro a c y
    simp only [f, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    congr 1
    rw [add_assoc, add_comm c a]
  have hb_add : ∀ a c, (A a).mulVec (b c) + b a = b (a + c) := by
    intro a c
    have h := hf_comp a c 0
    rw [hf_eq c 0, Matrix.mulVec_zero, zero_add, hf_eq a (b c), hf_eq (a + c) 0,
      Matrix.mulVec_zero, zero_add] at h
    exact h
  have hA_add : ∀ a c, A a * A c = A (a + c) := by
    intro a c
    apply mat_eq_of_mulVec_eq
    intro y
    have h := hf_comp a c y
    rw [hf_eq c y, hf_eq a, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc, hb_add,
      hf_eq (a + c) y] at h
    calc
      (A a * A c).mulVec y = ((A a * A c).mulVec y + b (a + c)) + b (a + c) :=
        (vec_add_cancel_right _ _).symm
      _ = ((A (a + c)).mulVec y + b (a + c)) + b (a + c) := by rw [h]
      _ = (A (a + c)).mulVec y := vec_add_cancel_right _ _
  have hb_bij : Function.Bijective b := by
    have hfun : b = fun a => π (π.symm 0 + a) := funext hb_eq
    rw [hfun]
    refine π.bijective.comp ⟨fun a₁ a₂ h => ?_, fun z => ⟨π.symm 0 + z, vec_add_cancel_left _ _⟩⟩
    calc
      a₁ = π.symm 0 + (π.symm 0 + a₁) := (vec_add_cancel_left _ _).symm
      _ = π.symm 0 + (π.symm 0 + a₂) := by rw [h]
      _ = a₂ := vec_add_cancel_left _ _
  let G : AbelianAffineExp2 n :=
    { A := A
      b := b
      A_zero := hA_zero
      b_zero := hb_zero
      A_add := hA_add
      b_add := hb_add
      b_bijective := hb_bij }
  have hG_apply : ∀ a y, G.apply a y = f a y := fun a y => (hf_eq a y).symm
  -- Define `w y := (d y * star (d 0))^2` and show `w y ^ 4 = 1`.
  let w : Vec n → ℂ := fun y => (d y * star (d 0)) * (d y * star (d 0))
  have hw0 : w 0 = 1 := by
    simp only [w, complex_mul_star_of_norm_one (hd 0), mul_one]
  have hD2_w : ∀ a y, D a y * D a y = w y * star (w (G.apply a y)) := by
    intro a y
    have h0 := complex_mul_star_of_norm_one (hd 0)
    dsimp only [D, w]
    rw [hG_apply a y, star_mul, star_mul, star_star]
    calc
      d y * star (d (f a y)) * (d y * star (d (f a y)))
          = d y * star (d (f a y)) * (d y * star (d (f a y))) * ((d 0 * star (d 0)) * (d 0 * star (d 0))) := by
            rw [h0, mul_one, mul_one]
      _ = d y * star (d 0) * (d y * star (d 0)) *
          (d 0 * star (d (f a y)) * (d 0 * star (d (f a y)))) := by ring
  have hw_pow4 : ∀ y : Vec n, w y ^ 4 = 1 := by
    intro y
    obtain ⟨a, ha⟩ := G.b_bijective.2 y
    have hba : G.apply a (G.b a) = 0 := by
      have h := G.apply_involutive a 0
      simpa [AbelianAffineExp2.apply] using h
    have hD0_ba : D a 0 * D a (G.b a) = 1 := by
      dsimp only [D]
      rw [← hG_apply a 0, ← hG_apply a (G.b a), hba]
      have hG0 : G.apply a 0 = G.b a := by simp [AbelianAffineExp2.apply]
      rw [hG0]
      calc
        d 0 * star (d (G.b a)) * (d (G.b a) * star (d 0))
            = (d 0 * star (d 0)) * (star (d (G.b a)) * d (G.b a)) := by ring
        _ = 1 := by rw [complex_mul_star_of_norm_one (hd 0), complex_star_mul_of_norm_one (hd (G.b a)), mul_one]
    have hD2_prod : (D a 0 * D a 0) * (D a (G.b a) * D a (G.b a)) = 1 := by
      calc
        (D a 0 * D a 0) * (D a (G.b a) * D a (G.b a))
            = (D a 0 * D a (G.b a)) * (D a 0 * D a (G.b a)) := by ring
        _ = 1 := by rw [hD0_ba, mul_one]
    rw [hD2_eq a (G.b a)] at hD2_prod
    have hD0_4 : ((D a 0 * D a 0) * (D a 0 * D a 0)) *
        ((D a 0 * D a 0) * (D a 0 * D a 0)) = 1 := by
      have hsq : (D a 0 * D a 0) * (D a 0 * D a 0) = zmod2Sign (dotProduct (r a) (G.b a)) := by
        calc
          (D a 0 * D a 0) * (D a 0 * D a 0)
              = ((D a 0 * D a 0) * ((D a 0 * D a 0) * zmod2Sign (dotProduct (r a) (G.b a)))) *
                zmod2Sign (dotProduct (r a) (G.b a)) := by
                  rw [show ((D a 0 * D a 0) * ((D a 0 * D a 0) * zmod2Sign (dotProduct (r a) (G.b a)))) *
                      zmod2Sign (dotProduct (r a) (G.b a)) =
                      ((D a 0 * D a 0) * (D a 0 * D a 0)) *
                      (zmod2Sign (dotProduct (r a) (G.b a)) * zmod2Sign (dotProduct (r a) (G.b a))) by ring,
                    zmod2Sign_mul_self, mul_one]
          _ = 1 * zmod2Sign (dotProduct (r a) (G.b a)) := by rw [hD2_prod]
          _ = zmod2Sign (dotProduct (r a) (G.b a)) := one_mul _
      rw [hsq, zmod2Sign_mul_self]
    have hD0_star : D a 0 * D a 0 = star (w y) := by
      rw [hD2_w a 0, hw0, one_mul]
      have hG0 : G.apply a 0 = y := by simpa [AbelianAffineExp2.apply] using ha
      rw [hG0]
    rw [hD0_star] at hD0_4
    have hst4 : star (w y ^ 4) = 1 := by
      rw [star_pow]
      calc
        star (w y) ^ 4 = (star (w y) * star (w y)) * (star (w y) * star (w y)) := by ring
        _ = 1 := hD0_4
    have hst := congrArg star hst4
    simpa using hst
  -- Extract `p, s : Vec n → ZMod 2` with `w y = zmod2I (p y) * zmod2Sign (s y)`.
  have hps_ex : ∀ y : Vec n, ∃ p s : ZMod 2, w y = zmod2I p * zmod2Sign s :=
    fun y => exists_zmod2I_zmod2Sign_of_pow_four_eq_one (hw_pow4 y)
  let p : Vec n → ZMod 2 := fun y => Classical.choose (hps_ex y)
  let s : Vec n → ZMod 2 := fun y => Classical.choose (Classical.choose_spec (hps_ex y))
  have hw_eq : ∀ y : Vec n, w y = zmod2I (p y) * zmod2Sign (s y) :=
    fun y => Classical.choose_spec (Classical.choose_spec (hps_ex y))
  let γ : Vec n → ZMod 2 := fun a => p (G.b a)
  -- Compare `w y * star (w (G.apply a y))` with `(D a 0)^2 * zmod2Sign (r a · y)`.
  have hps_rel : ∀ a y : Vec n,
      p y + p (G.apply a y) = γ a ∧
      s y + s (G.apply a y) + γ a * p y = dotProduct (r a) y + s (G.b a) := by
    intro a y
    have h := hD2_eq a y
    rw [hD2_w a y, hD2_w a 0, hw0, one_mul] at h
    have hG0 : G.apply a 0 = G.b a := by simp [AbelianAffineExp2.apply]
    rw [hG0, hw_eq y, hw_eq (G.apply a y), hw_eq (G.b a), star_mul, star_mul,
      star_zmod2Sign, star_zmod2Sign] at h
    have hL : (zmod2I (p y) * zmod2Sign (s y)) * (star (zmod2I (p (G.apply a y))) * zmod2Sign (s (G.apply a y))) =
        star (zmod2I (p y + p (G.apply a y))) *
          zmod2Sign (s y + s (G.apply a y) + (p y + p (G.apply a y)) * p y) := by
      calc
        _ = (zmod2I (p y) * star (zmod2I (p (G.apply a y)))) *
            (zmod2Sign (s y) * zmod2Sign (s (G.apply a y))) := by ring
        _ = (star (zmod2I (p y + p (G.apply a y))) * zmod2Sign ((p y + p (G.apply a y)) * p y)) *
            zmod2Sign (s y + s (G.apply a y)) := by rw [zmod2I_mul_star_zmod2I, zmod2Sign_add]
        _ = star (zmod2I (p y + p (G.apply a y))) *
            (zmod2Sign (s y + s (G.apply a y)) * zmod2Sign ((p y + p (G.apply a y)) * p y)) := by ring
        _ = star (zmod2I (p y + p (G.apply a y))) *
            zmod2Sign (s y + s (G.apply a y) + (p y + p (G.apply a y)) * p y) := by
            rw [← zmod2Sign_add]
    have hR : (star (zmod2I (p (G.b a))) * zmod2Sign (s (G.b a))) * zmod2Sign (dotProduct (r a) y) =
        star (zmod2I (γ a)) * zmod2Sign (dotProduct (r a) y + s (G.b a)) := by
      rw [mul_assoc, ← zmod2Sign_add, add_comm (s (G.b a))]
    rw [mul_comm (zmod2Sign (s (G.apply a y))), mul_comm (zmod2Sign (s (G.b a)))] at h
    rw [hL, hR] at h
    rcases (star_zmod2I_mul_zmod2Sign_eq_iff _ _ _ _).mp h with ⟨hp, hs⟩
    rw [hp] at hs
    exact ⟨hp, hs⟩
  have hp_deg1 : HasDegLe1 p :=
    sublemma_4a G p s γ (fun a y => (hps_rel a y).1)
      (fun a => ⟨r a, s (G.b a), fun y => (hps_rel a y).2⟩)
  have hs_diff : ∀ a : Vec n, HasDegLe1 (fun y => s y + s (G.apply a y)) := by
    intro a
    rcases hp_deg1 with ⟨vp, cp, hvp⟩
    have h1 : HasDegLe1 (fun y => s y + s (G.apply a y) + γ a * p y) :=
      ⟨r a, s (G.b a), fun y => (hps_rel a y).2⟩
    have h2 : HasDegLe1 (fun y => γ a * p y) := by
      refine ⟨γ a • vp, γ a * cp, fun y => ?_⟩
      dsimp only
      rw [hvp y, mul_add, smul_dotProduct, smul_eq_mul]
    have hsum := h1.add h2
    convert hsum using 1
    funext y
    rw [zmod2_add_cancel_right]
  have hs_deg2 : HasDegLe2 s := sublemma_4b G s hs_diff
  refine ⟨d 0 * d 0, p, s, by rw [norm_mul, hd 0, mul_one], hp_deg1, hs_deg2, ?_⟩
  congr 1
  funext y
  have h0 := complex_mul_star_of_norm_one (hd 0)
  have hdy : d y * d y = (d 0 * d 0) * w y := by
    dsimp only [w]
    calc
      d y * d y = (d y * d y) * ((d 0 * star (d 0)) * (d 0 * star (d 0))) := by
        rw [h0, mul_one, mul_one]
      _ = (d 0 * d 0) * (d y * star (d 0) * (d y * star (d 0))) := by ring
  rw [hdy, hw_eq y]
  ring

end C3
