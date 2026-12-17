import SingleHeadAttentionLB.AnalyticField
import SingleHeadAttentionLB.TaylorExtraction

namespace SingleHeadAttentionLB
open scoped Matrix

/-!
# Circuit Specialization and Derivative-Closed Subring (Step 2)

Given a `DefinedEverywhere` `ExpLogCircuit` `C` computing `singleHeadAttention N m`
for `N ≥ 4, m ≥ 5`, this file:
1. Constructs the specialized circuit `specCircuit hN hm C` on `(A, B)` of the exact same
   size `C.size`, with `DefinedEverywhere`.
2. Constructs the derivative-closed subalgebra `R ⊂ Cω (2*N'*m' + N' + 1)` containing all
   embedded gate outputs of `C`, hence `p_{ij} = ∂_{c_j} ∂_v F_{i, 2*m'} ∈ R`.
3. Specializes via `ev₀` at `(c, v) = (0, 0)` to conclude that for every `i, j : Fin N'`,
   `exp((ABᵀ)_{ij})` lies in the subfield `K_t ⊂ Mω (2*N'*m')` generated over `ℂ(A, B)`
   by the gate outputs of `specCircuit hN hm C`.
-/

section Specialization

variable {N m : ℕ}

/-- Map an input index of `packAttention` to an operand of `specCircuit` (at `c = 0, v = 0`). -/
def specInputOp (_hN : 4 ≤ N) (_hm : 5 ≤ m) {k : ℕ}
    (idx : Fin (N * m + (m * m + (m * m + m * m)))) :
    Operand ((N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)) k :=
  let N' := N / 2
  let m' := (m - 1) / 2
  match finSumFinEquiv.symm idx with
  | .inl p =>
    let q := finProdFinEquiv.symm p
    if hi : q.1.1 < N' then
      if hq : q.2.1 < m' then
        .inp (finSumFinEquiv (.inl (finProdFinEquiv (⟨q.1.1, hi⟩, ⟨q.2.1, hq⟩))))
      else .const 0
    else if hi2 : q.1.1 < 2 * N' then
      if hq1 : m' ≤ q.2.1 ∧ q.2.1 < 2 * m' then
        .inp (finSumFinEquiv (.inr (finProdFinEquiv (⟨q.1.1 - N', by omega⟩, ⟨q.2.1 - m', by omega⟩))))
      else .const 0
    else .const 0
  | .inr idx1 =>
    match finSumFinEquiv.symm idx1 with
    | .inl p =>
      let q := finProdFinEquiv.symm p
      if q.1.1 < m' ∧ q.1.1 = q.2.1 then .const 1 else .const 0
    | .inr idx2 =>
      match finSumFinEquiv.symm idx2 with
      | .inl p =>
        let q := finProdFinEquiv.symm p
        if m' ≤ q.1.1 ∧ q.1.1 < 2 * m' ∧ q.1.1 - m' = q.2.1 then .const 1 else .const 0
      | .inr _ => .const 0

/-- Remap an operand of `C` to an operand of `specCircuit`. -/
def specOp (hN : 4 ≤ N) (hm : 5 ≤ m) {k : ℕ} :
    Operand (N * m + (m * m + (m * m + m * m))) k →
    Operand ((N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)) k
  | .inp idx => specInputOp hN hm idx
  | .const c => .const c
  | .wire j => .wire j

/-- Remap a gate of `C` to a gate of `specCircuit`. -/
def specGate (hN : 4 ≤ N) (hm : 5 ≤ m) {k : ℕ} :
    ExpLogGate (N * m + (m * m + (m * m + m * m))) k →
    ExpLogGate ((N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)) k
  | .add u v => .add (specOp hN hm u) (specOp hN hm v)
  | .sub u v => .sub (specOp hN hm u) (specOp hN hm v)
  | .mul u v => .mul (specOp hN hm u) (specOp hN hm v)
  | .div u v => .div (specOp hN hm u) (specOp hN hm v)
  | .exp u => .exp (specOp hN hm u)
  | .log u => .log (specOp hN hm u)

/-- Specialized circuit on `(A, B)` obtained by setting `(c, v) = (0, 0)` in `embedX/Q/K/V`.
Has the exact same size `C.size`. -/
def specCircuit (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m)))) :
    ExpLogCircuit (N * m) ((N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)) where
  size := C.size
  gates k := specGate hN hm (C.gates k)
  outputs o := specOp hN hm (C.outputs o)

lemma evalOp_specOp (hN : 4 ≤ N) (hm : 5 ≤ m) {k : ℕ}
    (A B : Matrix (Fin (N / 2)) (Fin ((m - 1) / 2)) ℝ) (prev : Fin k → ℝ)
    (u : Operand (N * m + (m * m + (m * m + m * m))) k) :
    ArithCircuit.evalOp (packAB A B) prev (specOp hN hm u) =
      ArithCircuit.evalOp
        (packAttention (embedX hN hm A B 0) (embedQ m) (embedK m) (embedV m 0)) prev u := by
  cases u with
  | const c => rfl
  | wire j => rfl
  | inp idx =>
    simp only [specOp, specInputOp, ArithCircuit.evalOp, packAttention]
    cases h0 : finSumFinEquiv.symm idx with
    | inl p =>
      simp only [embedX]
      split_ifs <;> simp only [packAB, Equiv.symm_apply_apply, Pi.zero_apply]
    | inr idx1 =>
      cases h1 : finSumFinEquiv.symm idx1 with
      | inl p =>
        simp only [h1, embedQ]
        split_ifs <;> rfl
      | inr idx2 =>
        cases h2 : finSumFinEquiv.symm idx2 with
        | inl p =>
          simp only [h1, h2, embedK]
          split_ifs <;> rfl
        | inr p =>
          simp only [h1, h2, embedV, ite_self]

lemma specCircuit_evalPrefix (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (A B : Matrix (Fin (N / 2)) (Fin ((m - 1) / 2)) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ C.size) (j : Fin k),
      (specCircuit hN hm C).evalPrefix (packAB A B) k hk j =
        C.evalPrefix (packAttention (embedX hN hm A B 0) (embedQ m) (embedK m) (embedV m 0)) k hk j := by
  intro k
  induction k with
  | zero => intro _ j; exact Fin.elim0 j
  | succ k ih =>
    intro hk j
    simp only [ExpLogCircuit.evalPrefix]
    have hprev : (specCircuit hN hm C).evalPrefix (packAB A B) k (Nat.le_of_succ_le hk) =
        C.evalPrefix (packAttention (embedX hN hm A B 0) (embedQ m) (embedK m) (embedV m 0))
          k (Nat.le_of_succ_le hk) := by
      funext j'; exact ih (Nat.le_of_succ_le hk) j'
    split_ifs with hlt
    · exact congrFun hprev ⟨j.1, hlt⟩
    · rw [hprev]
      change _ = _
      simp only [specCircuit, specGate]
      cases h : C.gates ⟨k, hk⟩ <;> simp [evalOp_specOp]

lemma specCircuit_definedEverywhere (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) :
    (specCircuit hN hm C).DefinedEverywhere := by
  intro x k
  let N' := N / 2
  let m' := (m - 1) / 2
  let A : Matrix (Fin N') (Fin m') ℝ := fun p q => x (finSumFinEquiv (.inl (finProdFinEquiv (p, q))))
  let B : Matrix (Fin N') (Fin m') ℝ := fun p q => x (finSumFinEquiv (.inr (finProdFinEquiv (p, q))))
  have hx : x = packAB A B := by
    ext idx
    simp only [packAB, A, B]
    cases h : finSumFinEquiv.symm idx with
    | inl p =>
      have : idx = finSumFinEquiv (.inl p) := (Equiv.apply_symm_apply _ _).symm.trans (by rw [h])
      rw [this]
      simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    | inr p =>
      have : idx = finSumFinEquiv (.inr p) := (Equiv.apply_symm_apply _ _).symm.trans (by rw [h])
      rw [this]
      simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  rw [hx]
  have hprev : (specCircuit hN hm C).evalPrefix (packAB A B) k.1 (Nat.le_of_lt k.2) =
      C.evalPrefix (packAttention (embedX hN hm A B 0) (embedQ m) (embedK m) (embedV m 0))
        k.1 (Nat.le_of_lt k.2) := by
    funext j; exact specCircuit_evalPrefix hN hm C A B k.1 (Nat.le_of_lt k.2) j
  have hd := hdef (packAttention (embedX hN hm A B 0) (embedQ m) (embedK m) (embedV m 0)) k
  dsimp only [specCircuit, specGate] at *
  rw [hprev]
  cases hg : C.gates k with
  | add _ _ => trivial
  | sub _ _ => trivial
  | mul _ _ => trivial
  | exp _ => trivial
  | div u v =>
    rw [hg] at hd
    simpa [evalOp_specOp] using hd
  | log u =>
    rw [hg] at hd
    simpa [evalOp_specOp] using hd

/-! ## Section 2: Full Embedding `(A, B, c, v)` and Derivative-Closed Subring `R` -/

/-- Total number of variables in `(A, B, c, v)`: `((N'*m' + N'*m') + N') + 1`. -/
abbrev fullDim (N m : ℕ) : ℕ :=
  (((N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)) + (N / 2)) + 1

/-- Unpack `(A, B, c, v)` from a vector `z : Fin (fullDim N m) → ℝ`. -/
def unpackAB (z : Fin (fullDim N m) → ℝ) :
    Fin ((N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)) → ℝ :=
  fun idx => z (finSumFinEquiv (.inl (finSumFinEquiv (.inl idx))))

def unpackA (z : Fin (fullDim N m) → ℝ) : Matrix (Fin (N / 2)) (Fin ((m - 1) / 2)) ℝ :=
  fun p q => unpackAB z (finSumFinEquiv (.inl (finProdFinEquiv (p, q))))

def unpackB (z : Fin (fullDim N m) → ℝ) : Matrix (Fin (N / 2)) (Fin ((m - 1) / 2)) ℝ :=
  fun p q => unpackAB z (finSumFinEquiv (.inr (finProdFinEquiv (p, q))))

def unpackC (z : Fin (fullDim N m) → ℝ) : Fin (N / 2) → ℝ :=
  fun j => z (finSumFinEquiv (.inl (finSumFinEquiv (.inr j))))

def unpackV (z : Fin (fullDim N m) → ℝ) : ℝ :=
  z (finSumFinEquiv (.inr (0 : Fin 1)))

/-- Index of `c j` in `Fin (fullDim N m)`. -/
def idxC (j : Fin (N / 2)) : Fin (fullDim N m) :=
  finSumFinEquiv (.inl (finSumFinEquiv (.inr j)))

/-- Index of `v` in `Fin (fullDim N m)`. -/
def idxV (N m : ℕ) : Fin (fullDim N m) :=
  finSumFinEquiv (.inr (0 : Fin 1))

/-- Restriction map `(A, B) ↦ (A, B, 0, 0)` from `ℝ^(2N'm')` to `ℝ^(fullDim N m)`. -/
def zeroCV (x : Fin ((N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)) → ℝ) :
    Fin (fullDim N m) → ℝ :=
  fun idx =>
    match finSumFinEquiv.symm idx with
    | .inl idx1 =>
      match finSumFinEquiv.symm idx1 with
      | .inl idx2 => x idx2
      | .inr _ => 0
    | .inr _ => 0

lemma analyticOnNhd_zeroCV :
    AnalyticOnNhd ℝ (zeroCV (N := N) (m := m)) Set.univ := by
  -- zeroCV is a continuous linear map
  let L : (Fin ((N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)) → ℝ) →L[ℝ]
      (Fin (fullDim N m) → ℝ) :=
    ContinuousLinearMap.pi fun idx =>
      match finSumFinEquiv.symm idx with
      | .inl idx1 =>
        match finSumFinEquiv.symm idx1 with
        | .inl idx2 => ContinuousLinearMap.proj (R := ℝ) idx2
        | .inr _ => 0
      | .inr _ => 0
  have hL : (zeroCV (N := N) (m := m)) = L := by
    funext x idx
    simp only [zeroCV, L, ContinuousLinearMap.pi_apply]
    cases h0 : finSumFinEquiv.symm idx with
    | inl idx1 =>
      dsimp only
      cases h1 : finSumFinEquiv.symm idx1 <;> rfl
    | inr _ => rfl
  rw [hL]
  exact L.analyticOnNhd Set.univ

/-- The full affine embedding `ℝ^(fullDim N m) → ℝ^(N*m + 3*m^2)`. -/
def fullEmbed (hN : 4 ≤ N) (hm : 5 ≤ m) (z : Fin (fullDim N m) → ℝ) :
    Fin (N * m + (m * m + (m * m + m * m))) → ℝ :=
  packAttention (embedX hN hm (unpackA z) (unpackB z) (unpackC z))
    (embedQ m) (embedK m) (embedV m (unpackV z))

lemma fullEmbed_zeroCV (hN : 4 ≤ N) (hm : 5 ≤ m)
    (A B : Matrix (Fin (N / 2)) (Fin ((m - 1) / 2)) ℝ) :
    fullEmbed hN hm (zeroCV (packAB A B)) =
      packAttention (embedX hN hm A B 0) (embedQ m) (embedK m) (embedV m 0) := by
  have hA : unpackA (zeroCV (packAB A B)) = A := by
    ext p q; simp only [unpackA, unpackAB, zeroCV, packAB, Equiv.symm_apply_apply]
  have hB : unpackB (zeroCV (packAB A B)) = B := by
    ext p q; simp only [unpackB, unpackAB, zeroCV, packAB, Equiv.symm_apply_apply]
  have hC : unpackC (zeroCV (packAB A B)) = 0 := by
    ext j; simp only [unpackC, zeroCV, Equiv.symm_apply_apply, Pi.zero_apply]
  have hV : unpackV (zeroCV (packAB A B)) = 0 := by
    simp only [unpackV, zeroCV, Equiv.symm_apply_apply]
  simp [fullEmbed, hA, hB, hC, hV]

/-- Each coordinate of `fullEmbed` is either a constant or a single coordinate projection of `z`. -/
private lemma fullEmbed_coord_const_or_proj (hN : 4 ≤ N) (hm : 5 ≤ m)
    (idx : Fin (N * m + (m * m + (m * m + m * m)))) :
    (∃ c : ℝ, ∀ z, fullEmbed hN hm z idx = c) ∨
    (∃ r : Fin (fullDim N m), ∀ z, fullEmbed hN hm z idx = z r) := by
  cases h0 : finSumFinEquiv.symm idx with
  | inl p =>
    have hval : ∀ z, fullEmbed hN hm z idx =
        embedX hN hm (unpackA z) (unpackB z) (unpackC z) (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
      intro z; simp only [fullEmbed, packAttention, h0]
    simp only [hval, embedX]
    split_ifs
    · right; exact ⟨_, fun _ => rfl⟩
    · left; exact ⟨0, fun _ => rfl⟩
    · right; exact ⟨_, fun _ => rfl⟩
    · right; exact ⟨_, fun _ => rfl⟩
    · left; exact ⟨0, fun _ => rfl⟩
    · left; exact ⟨0, fun _ => rfl⟩
  | inr idx1 =>
    cases h1 : finSumFinEquiv.symm idx1 with
    | inl p =>
      left
      exact ⟨embedQ m (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2,
        fun z => by simp only [fullEmbed, packAttention, h0, h1]⟩
    | inr idx2 =>
      cases h2 : finSumFinEquiv.symm idx2 with
      | inl p =>
        left
        exact ⟨embedK m (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2,
          fun z => by simp only [fullEmbed, packAttention, h0, h1, h2]⟩
      | inr p =>
        have hval : ∀ z, fullEmbed hN hm z idx =
            embedV m (unpackV z) (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
          intro z; simp only [fullEmbed, packAttention, h0, h1, h2]
        simp only [hval, embedV]
        split_ifs
        · right; exact ⟨_, fun _ => rfl⟩
        · left; exact ⟨0, fun _ => rfl⟩

/-- Each coordinate of `fullEmbed` is a constant `0`/`1` or a single coordinate of `z`, hence
real-analytic on `Set.univ`. -/
lemma analyticOnNhd_fullEmbed_coord (hN : 4 ≤ N) (hm : 5 ≤ m)
    (idx : Fin (N * m + (m * m + (m * m + m * m)))) :
    AnalyticOnNhd ℝ (fun z => fullEmbed hN hm z idx) Set.univ := by
  rcases fullEmbed_coord_const_or_proj hN hm idx with ⟨c, hc⟩ | ⟨r, hr⟩
  · have : (fun z => fullEmbed hN hm z idx) = fun _ => c := funext hc
    rw [this]; exact analyticOnNhd_const
  · have : (fun z => fullEmbed hN hm z idx) = fun z => z r := funext hr
    rw [this]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (fullDim N m) => ℝ) r).analyticOnNhd Set.univ

/-- Every prefix gate of `C` composed with `fullEmbed` is real-analytic on `Set.univ`. -/
lemma analyticOnNhd_evalPrefix_fullEmbed (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) :
    ∀ (k : ℕ) (hk : k ≤ C.size) (j : Fin k),
      AnalyticOnNhd ℝ (fun z => C.evalPrefix (fullEmbed hN hm z) k hk j) Set.univ := by
  intro k
  induction k with
  | zero => intro _ j; exact Fin.elim0 j
  | succ k ih =>
    intro hk j
    have hop : ∀ u : Operand _ k,
        AnalyticOnNhd ℝ (fun z => ArithCircuit.evalOp (fullEmbed hN hm z)
          (C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_succ_le hk)) u) Set.univ := by
      intro u
      cases u with
      | inp idx => exact analyticOnNhd_fullEmbed_coord hN hm idx
      | const c => exact analyticOnNhd_const
      | wire j' => exact ih (Nat.le_of_succ_le hk) j'
    have hstep : (fun z => C.evalPrefix (fullEmbed hN hm z) (k + 1) hk j) =
        if h : j.1 < k then
          fun z => C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_succ_le hk) ⟨j.1, h⟩
        else
          fun z => match C.gates ⟨k, hk⟩ with
            | .add u v => ArithCircuit.evalOp (fullEmbed hN hm z)
                (C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_succ_le hk)) u +
              ArithCircuit.evalOp (fullEmbed hN hm z)
                (C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_succ_le hk)) v
            | .sub u v => ArithCircuit.evalOp (fullEmbed hN hm z)
                (C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_succ_le hk)) u -
              ArithCircuit.evalOp (fullEmbed hN hm z)
                (C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_succ_le hk)) v
            | .mul u v => ArithCircuit.evalOp (fullEmbed hN hm z)
                (C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_succ_le hk)) u *
              ArithCircuit.evalOp (fullEmbed hN hm z)
                (C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_succ_le hk)) v
            | .div u v => ArithCircuit.evalOp (fullEmbed hN hm z)
                (C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_succ_le hk)) u /
              ArithCircuit.evalOp (fullEmbed hN hm z)
                (C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_succ_le hk)) v
            | .exp u => Real.exp (ArithCircuit.evalOp (fullEmbed hN hm z)
                (C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_succ_le hk)) u)
            | .log u => Real.log (ArithCircuit.evalOp (fullEmbed hN hm z)
                (C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_succ_le hk)) u) := by
      funext z
      simp only [ExpLogCircuit.evalPrefix]
      split_ifs
      · rfl
      · cases C.gates ⟨k, hk⟩ <;> rfl
    rw [hstep]
    split_ifs with hlt
    · exact ih (Nat.le_of_succ_le hk) ⟨j.1, hlt⟩
    · cases hg : C.gates ⟨k, hk⟩ with
      | add u v => exact (hop u).add (hop v)
      | sub u v => exact (hop u).sub (hop v)
      | mul u v => exact (hop u).mul (hop v)
      | div u v =>
        refine (hop u).div (hop v) fun z _ => ?_
        have hd := hdef (fullEmbed hN hm z) ⟨k, hk⟩
        rw [hg] at hd
        exact hd
      | exp u =>
        intro z hz
        exact analyticAt_rexp.comp ((hop u) z hz)
      | log u =>
        intro z hz
        have hd := hdef (fullEmbed hN hm z) ⟨k, hk⟩
        rw [hg] at hd
        exact AnalyticAt.comp (g := Real.log)
          (f := fun z => ArithCircuit.evalOp (fullEmbed hN hm z)
            (C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_succ_le hk)) u)
          (Cω.real_analyticAt_log hd) ((hop u) z hz)

/-- The `k`-th gate of `C` composed with `fullEmbed` as an element of `Cω (fullDim N m)`. -/
noncomputable def gateFull (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) (k : Fin C.size) : Cω (fullDim N m) :=
  Cω.ofReal (fun z => C.evalPrefix (fullEmbed hN hm z) C.size le_rfl k)
    (analyticOnNhd_evalPrefix_fullEmbed hN hm C hdef C.size le_rfl k)

/-- The `k`-th gate of `specCircuit hN hm C` as an element of `Cω (2*N'*m')`. -/
noncomputable def gateSpec (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) (k : Fin C.size) :
    Cω ((N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)) :=
  Cω.pullback (zeroCV (N := N) (m := m)) analyticOnNhd_zeroCV (gateFull hN hm C hdef k)

/-- Helper: evaluate an operand in `Cω (fullDim N m)`. -/
noncomputable def opFull (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) {k : ℕ} (hk : k ≤ C.size)
    (u : Operand (N * m + (m * m + (m * m + m * m))) k) : Cω (fullDim N m) :=
  match u with
  | .inp idx => Cω.ofReal (fun z => fullEmbed hN hm z idx) (analyticOnNhd_fullEmbed_coord hN hm idx)
  | .const c => algebraMap ℂ _ (c : ℂ)
  | .wire j => gateFull hN hm C hdef ⟨j.1, lt_of_lt_of_le j.2 hk⟩

/-- `evalPrefix` prefix-invariance for `ExpLogCircuit`. -/
lemma evalPrefix_mono {nOut nIn : ℕ} (C : ExpLogCircuit nOut nIn) (x : Fin nIn → ℝ) :
    ∀ {m₁ m₂ : ℕ} (h₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ C.size) (j : Fin m₁),
      C.evalPrefix x m₁ (le_trans h₁ hm₂) j = C.evalPrefix x m₂ hm₂ ⟨j.1, lt_of_lt_of_le j.2 h₁⟩ := by
  intro m₁ m₂ h₁
  induction h₁ with
  | refl => intro _ _; rfl
  | step _ ih =>
    intro hm₂ j
    rw [ih (Nat.le_of_succ_le hm₂) j]
    simp only [ExpLogCircuit.evalPrefix]
    have hj : j.1 < _ := lt_of_lt_of_le j.2 ‹_›
    simp [hj]

/-- Every `opFull` evaluates pointwise to `ArithCircuit.evalOp`. -/
lemma opFull_apply (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) {k : ℕ} (hk : k ≤ C.size)
    (u : Operand (N * m + (m * m + (m * m + m * m))) k) (z : Fin (fullDim N m) → ℝ) :
    opFull hN hm C hdef hk u z =
      (ArithCircuit.evalOp (fullEmbed hN hm z)
        (C.evalPrefix (fullEmbed hN hm z) k hk) u : ℂ) := by
  cases u with
  | inp idx => rfl
  | const c => rfl
  | wire j =>
    simp only [opFull, gateFull, Cω.ofReal, ArithCircuit.evalOp]
    congr 1
    exact (evalPrefix_mono C (fullEmbed hN hm z) hk le_rfl j).symm

/-- Subfield `K_t ⊂ Mω (2*N'*m')` generated over `ℂ` by coordinates and all `gateSpec k`. -/
noncomputable def specField (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) :
    Subfield (Mω ((N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2))) :=
  let d := (N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)
  Subfield.closure
    (Set.range (algebraMap ℂ (Mω d)) ∪
      Set.range (fun idx : Fin d => algebraMap (Cω d) (Mω d) (Cω.coord idx)) ∪
      Set.range (fun k : Fin C.size => algebraMap (Cω d) (Mω d) (gateSpec hN hm C hdef k)))

private lemma opFull_inp_const_or_coord (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) {k : ℕ} (hk : k ≤ C.size)
    (idx : Fin (N * m + (m * m + (m * m + m * m)))) :
    (∃ c : ℂ, opFull hN hm C hdef hk (.inp idx) = algebraMap ℂ (Cω (fullDim N m)) c) ∨
    (∃ r : Fin (fullDim N m), opFull hN hm C hdef hk (.inp idx) = Cω.coord r) := by
  rcases fullEmbed_coord_const_or_proj hN hm idx with ⟨c, hc⟩ | ⟨r, hr⟩
  · left; exact ⟨(c : ℂ), Cω.ext fun z => by simp [opFull, Cω.ofReal, hc z]⟩
  · right; exact ⟨r, Cω.ext fun z => by simp [opFull, Cω.coord, Cω.ofReal, hr z]⟩

private lemma ev0_coord_cases (s : Fin (fullDim N m)) :
    let d := (N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)
    Cω.pullback (zeroCV (N := N) (m := m)) analyticOnNhd_zeroCV (Cω.coord s) = 0 ∨
    ∃ r : Fin d, Cω.pullback (zeroCV (N := N) (m := m)) analyticOnNhd_zeroCV (Cω.coord s) = Cω.coord r := by
  intro d
  cases hs : finSumFinEquiv.symm s with
  | inl s1 =>
    cases hs1 : finSumFinEquiv.symm s1 with
    | inl s2 =>
      right
      refine ⟨s2, Cω.ext fun x => ?_⟩
      change ((zeroCV x s : ℝ) : ℂ) = ↑(x s2)
      simp only [zeroCV, hs, hs1]
    | inr _ =>
      left
      refine Cω.ext fun x => ?_
      change ((zeroCV x s : ℝ) : ℂ) = 0
      simp only [zeroCV, hs, hs1, Complex.ofReal_zero]
  | inr _ =>
    left
    refine Cω.ext fun x => ?_
    change ((zeroCV x s : ℝ) : ℂ) = 0
    simp only [zeroCV, hs, Complex.ofReal_zero]

private lemma Cω_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Cω d) (x : Fin d → ℝ) :
    (∑ r ∈ s, f r) x = ∑ r ∈ s, f r x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma unpackA_add_single_idxV (z : Fin (fullDim N m) → ℝ) (t : ℝ) :
    unpackA (z + t • Pi.single (idxV N m) (1 : ℝ)) = unpackA z := by
  ext p q
  simp only [unpackA, unpackAB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hne : finSumFinEquiv (.inl (finSumFinEquiv (.inl (finSumFinEquiv (.inl (finProdFinEquiv (p, q))))))) ≠
      idxV N m := by
    intro h
    have := finSumFinEquiv.injective h
    exact Sum.inl_ne_inr this
  rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]

private lemma unpackB_add_single_idxV (z : Fin (fullDim N m) → ℝ) (t : ℝ) :
    unpackB (z + t • Pi.single (idxV N m) (1 : ℝ)) = unpackB z := by
  ext p q
  simp only [unpackB, unpackAB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hne : finSumFinEquiv (.inl (finSumFinEquiv (.inl (finSumFinEquiv (.inr (finProdFinEquiv (p, q))))))) ≠
      idxV N m := by
    intro h
    have := finSumFinEquiv.injective h
    exact Sum.inl_ne_inr this
  rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]

private lemma unpackC_add_single_idxV (z : Fin (fullDim N m) → ℝ) (t : ℝ) :
    unpackC (z + t • Pi.single (idxV N m) (1 : ℝ)) = unpackC z := by
  ext s
  simp only [unpackC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hne : finSumFinEquiv (.inl (finSumFinEquiv (.inr s))) ≠ idxV N m := by
    intro h
    have := finSumFinEquiv.injective h
    exact Sum.inl_ne_inr this
  rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]

private lemma unpackV_add_single_idxV (z : Fin (fullDim N m) → ℝ) (t : ℝ) :
    unpackV (z + t • Pi.single (idxV N m) (1 : ℝ)) = unpackV z + t := by
  simp only [unpackV, idxV, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]

private lemma unpackA_add_single_idxC (z : Fin (fullDim N m) → ℝ) (r : Fin (N / 2)) (t : ℝ) :
    unpackA (z + t • Pi.single (idxC (N := N) (m := m) r) (1 : ℝ)) = unpackA z := by
  ext p q
  simp only [unpackA, unpackAB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hne : finSumFinEquiv (.inl (finSumFinEquiv (.inl (finSumFinEquiv (.inl (finProdFinEquiv (p, q))))))) ≠
      idxC (N := N) (m := m) r := by
    intro h
    have h1 := Sum.inl.inj (finSumFinEquiv.injective h)
    have h2 := finSumFinEquiv.injective h1
    exact Sum.inl_ne_inr h2
  rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]

private lemma unpackB_add_single_idxC (z : Fin (fullDim N m) → ℝ) (r : Fin (N / 2)) (t : ℝ) :
    unpackB (z + t • Pi.single (idxC (N := N) (m := m) r) (1 : ℝ)) = unpackB z := by
  ext p q
  simp only [unpackB, unpackAB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hne : finSumFinEquiv (.inl (finSumFinEquiv (.inl (finSumFinEquiv (.inr (finProdFinEquiv (p, q))))))) ≠
      idxC (N := N) (m := m) r := by
    intro h
    have h1 := Sum.inl.inj (finSumFinEquiv.injective h)
    have h2 := finSumFinEquiv.injective h1
    exact Sum.inl_ne_inr h2
  rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]

private lemma unpackC_add_single_idxC (z : Fin (fullDim N m) → ℝ) (r s : Fin (N / 2)) (t : ℝ) :
    unpackC (z + t • Pi.single (idxC (N := N) (m := m) r) (1 : ℝ)) s =
      unpackC z s + if s = r then t else 0 := by
  simp only [unpackC, idxC, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hs : s = r
  · subst hs; simp
  · have hne : finSumFinEquiv (m := ((N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)) + (N / 2)) (n := 1)
        (.inl (finSumFinEquiv (.inr s))) ≠
        finSumFinEquiv (.inl (finSumFinEquiv (.inr r))) := by
      intro h
      have h1 := Sum.inl.inj (finSumFinEquiv.injective h)
      have h2 := Sum.inr.inj (finSumFinEquiv.injective h1)
      exact hs h2
    rw [Pi.single_eq_of_ne hne]
    simp [hs]

/-- Any iterated partial derivative of an output operand `opFull` specializes under `ev₀` into `specField`. -/
private lemma ev0_second_partialDeriv_opFull_mem_specField (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere)
    (u : Operand (N * m + (m * m + (m * m + m * m))) C.size)
    (r₁ r₂ : Fin (fullDim N m)) :
    let d := (N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)
    algebraMap (Cω d) (Mω d)
      (Cω.pullback (zeroCV (N := N) (m := m)) analyticOnNhd_zeroCV
        (Cω.partialDeriv r₂ (Cω.partialDeriv r₁ (opFull hN hm C hdef le_rfl u)))) ∈
      specField hN hm C hdef := by
  intro d
  -- Define the generator set of the derivative-closed subalgebra R ⊂ Cω (fullDim N m):
  -- coordinates, gateFull k, and reciprocals of all div denominators and log arguments.
  let denomInv : Fin C.size → Cω (fullDim N m) := fun k =>
    match hg : C.gates k with
    | .div _ v =>
      Cω.invOfNeZero (opFull hN hm C hdef (Nat.le_of_lt k.2) v) fun z => by
        rw [opFull_apply]
        have hd := hdef (fullEmbed hN hm z) k
        rw [hg] at hd
        exact Complex.ofReal_ne_zero.mpr hd
    | .log u =>
      Cω.invOfNeZero (opFull hN hm C hdef (Nat.le_of_lt k.2) u) fun z => by
        rw [opFull_apply]
        have hd := hdef (fullEmbed hN hm z) k
        rw [hg] at hd
        exact Complex.ofReal_ne_zero.mpr hd.ne'
    | _ => 1
  let R : Subalgebra ℂ (Cω (fullDim N m)) :=
    Algebra.adjoin ℂ
      (Set.range (Cω.coord (n := fullDim N m)) ∪
       Set.range (gateFull hN hm C hdef) ∪
       Set.range denomInv)
  -- Helper: every opFull lies in R
  have hop_mem : ∀ {k : ℕ} (hk : k ≤ C.size) (u : Operand _ k),
      opFull hN hm C hdef hk u ∈ R := by
    intro k hk u
    cases u with
    | const c => exact R.algebraMap_mem (c : ℂ)
    | wire j' =>
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨⟨j'.1, lt_of_lt_of_le j'.2 hk⟩, rfl⟩))
    | inp idx =>
      rcases opFull_inp_const_or_coord hN hm C hdef hk idx with ⟨c, hc⟩ | ⟨r, hr⟩
      · rw [hc]; exact R.algebraMap_mem c
      · rw [hr]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨r, rfl⟩))
  -- Helper: partialDeriv r of opFull (.inp idx) lies in R
  have hinp_deriv : ∀ {k : ℕ} (hk : k ≤ C.size) (idx : Fin _) (r : Fin (fullDim N m)),
      Cω.partialDeriv r (opFull hN hm C hdef hk (.inp idx)) ∈ R := by
    intro k hk idx r
    rcases opFull_inp_const_or_coord hN hm C hdef hk idx with ⟨c, hc⟩ | ⟨s, hs⟩
    · rw [hc, Derivation.map_algebraMap]; exact R.zero_mem
    · rw [hs, Cω.partialDeriv_coord]; split_ifs; exact R.one_mem; exact R.zero_mem
  -- Prove by strong induction on k that partialDeriv r (gateFull k) ∈ R for all r
  have hgate_deriv : ∀ (k : Fin C.size) (r : Fin (fullDim N m)),
      Cω.partialDeriv r (gateFull hN hm C hdef k) ∈ R := by
    intro ⟨k, hk⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro r
      have hop_deriv : ∀ u : Operand _ k,
          Cω.partialDeriv r (opFull hN hm C hdef (Nat.le_of_lt hk) u) ∈ R := by
        intro u
        cases u with
        | const c =>
          change Cω.partialDeriv r (algebraMap ℂ _ (c : ℂ)) ∈ R
          rw [Derivation.map_algebraMap]
          exact R.zero_mem
        | wire j' => exact ih j'.1 j'.2 (lt_trans j'.2 hk) r
        | inp idx => exact hinp_deriv (Nat.le_of_lt hk) idx r
      -- Express gateFull ⟨k, hk⟩ in terms of opFull
      have hgate_eq : ∀ z, gateFull hN hm C hdef ⟨k, hk⟩ z =
          match C.gates ⟨k, hk⟩ with
          | .add u v => opFull hN hm C hdef (Nat.le_of_lt hk) u z +
              opFull hN hm C hdef (Nat.le_of_lt hk) v z
          | .sub u v => opFull hN hm C hdef (Nat.le_of_lt hk) u z -
              opFull hN hm C hdef (Nat.le_of_lt hk) v z
          | .mul u v => opFull hN hm C hdef (Nat.le_of_lt hk) u z *
              opFull hN hm C hdef (Nat.le_of_lt hk) v z
          | .div u v => opFull hN hm C hdef (Nat.le_of_lt hk) u z /
              opFull hN hm C hdef (Nat.le_of_lt hk) v z
          | .exp u => Complex.exp (opFull hN hm C hdef (Nat.le_of_lt hk) u z)
          | .log u => (Real.log (ArithCircuit.evalOp (fullEmbed hN hm z)
              (C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_lt hk)) u) : ℂ) := by
        intro z
        simp only [gateFull, Cω.ofReal]
        have h1 : C.evalPrefix (fullEmbed hN hm z) C.size le_rfl ⟨k, hk⟩ =
            C.evalPrefix (fullEmbed hN hm z) (k + 1) hk ⟨k, Nat.lt_succ_self k⟩ :=
          (evalPrefix_mono C (fullEmbed hN hm z) hk le_rfl ⟨k, Nat.lt_succ_self k⟩).symm
        rw [h1]
        simp only [ExpLogCircuit.evalPrefix, lt_irrefl, ↓reduceDIte]
        cases C.gates ⟨k, hk⟩ <;> simp [opFull_apply, Complex.ofReal_exp]
      cases hg : C.gates ⟨k, hk⟩ with
      | add u v =>
        have heq : gateFull hN hm C hdef ⟨k, hk⟩ =
            opFull hN hm C hdef (Nat.le_of_lt hk) u + opFull hN hm C hdef (Nat.le_of_lt hk) v :=
          Cω.ext fun z => by simpa [hg] using hgate_eq z
        rw [heq, map_add]
        exact R.add_mem (hop_deriv u) (hop_deriv v)
      | sub u v =>
        have heq : gateFull hN hm C hdef ⟨k, hk⟩ =
            opFull hN hm C hdef (Nat.le_of_lt hk) u - opFull hN hm C hdef (Nat.le_of_lt hk) v :=
          Cω.ext fun z => by simpa [hg] using hgate_eq z
        rw [heq, map_sub]
        exact R.sub_mem (hop_deriv u) (hop_deriv v)
      | mul u v =>
        have heq : gateFull hN hm C hdef ⟨k, hk⟩ =
            opFull hN hm C hdef (Nat.le_of_lt hk) u * opFull hN hm C hdef (Nat.le_of_lt hk) v :=
          Cω.ext fun z => by simpa [hg] using hgate_eq z
        rw [heq, Derivation.leibniz]
        exact R.add_mem (R.mul_mem (hop_mem _ u) (hop_deriv v))
          (R.mul_mem (hop_mem _ v) (hop_deriv u))
      | div u v =>
        have hinv_eq : denomInv ⟨k, hk⟩ = Cω.invOfNeZero (opFull hN hm C hdef (Nat.le_of_lt hk) v)
            (fun z => by
              rw [opFull_apply]; have hd := hdef (fullEmbed hN hm z) ⟨k, hk⟩
              rw [hg] at hd; exact Complex.ofReal_ne_zero.mpr hd) := by
          dsimp only [denomInv]
          split
          · next u' v' heq => rw [hg] at heq; cases heq; rfl
          · next u' heq => rw [hg] at heq; cases heq
          · simp_all
        have heq : gateFull hN hm C hdef ⟨k, hk⟩ =
            opFull hN hm C hdef (Nat.le_of_lt hk) u * denomInv ⟨k, hk⟩ :=
          Cω.ext fun z => by
            have := hgate_eq z; rw [hg] at this
            rw [this, hinv_eq]; exact div_eq_mul_inv _ _
        rw [heq, Derivation.leibniz, hinv_eq, Cω.partialDeriv_invOfNeZero, ← hinv_eq]
        have hinv_mem : denomInv ⟨k, hk⟩ ∈ R := Algebra.subset_adjoin (Or.inr ⟨⟨k, hk⟩, rfl⟩)
        exact R.add_mem
          (R.mul_mem (hop_mem _ u) (R.mul_mem (R.mul_mem (R.neg_mem (hop_deriv v)) hinv_mem) hinv_mem))
          (R.mul_mem hinv_mem (hop_deriv u))
      | exp u =>
        have heq : gateFull hN hm C hdef ⟨k, hk⟩ =
            Cω.cexp (opFull hN hm C hdef (Nat.le_of_lt hk) u) :=
          Cω.ext fun z => by simpa [hg, Cω.cexp] using hgate_eq z
        rw [heq, Cω.partialDeriv_cexp, ← heq]
        exact R.mul_mem (hop_deriv u) (Algebra.subset_adjoin (Or.inl (Or.inr ⟨⟨k, hk⟩, rfl⟩)))
      | log u =>
        have hinv_eq : denomInv ⟨k, hk⟩ = Cω.invOfNeZero (opFull hN hm C hdef (Nat.le_of_lt hk) u)
            (fun z => by
              rw [opFull_apply]; have hd := hdef (fullEmbed hN hm z) ⟨k, hk⟩
              rw [hg] at hd; exact Complex.ofReal_ne_zero.mpr hd.ne') := by
          dsimp only [denomInv]
          split
          · next u' v' heq => rw [hg] at heq; cases heq
          · next u' heq => rw [hg] at heq; cases heq; rfl
          · simp_all
        have hpos : ∀ z, 0 < ArithCircuit.evalOp (fullEmbed hN hm z)
            (C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_lt hk)) u := fun z => by
          have hd := hdef (fullEmbed hN hm z) ⟨k, hk⟩; rw [hg] at hd; exact hd
        have hu_an : AnalyticOnNhd ℝ (fun z => ArithCircuit.evalOp (fullEmbed hN hm z)
            (C.evalPrefix (fullEmbed hN hm z) k (Nat.le_of_lt hk)) u) Set.univ := by
          cases u with
          | inp idx => exact analyticOnNhd_fullEmbed_coord hN hm idx
          | const c => exact analyticOnNhd_const
          | wire j' => exact analyticOnNhd_evalPrefix_fullEmbed hN hm C hdef k (Nat.le_of_lt hk) j'
        have heq : gateFull hN hm C hdef ⟨k, hk⟩ = Cω.rlog _ hu_an hpos :=
          Cω.ext fun z => by simpa [hg, Cω.rlog, Cω.ofReal] using hgate_eq z
        have hu_eq : Cω.ofReal _ hu_an = opFull hN hm C hdef (Nat.le_of_lt hk) u :=
          Cω.ext fun z => (opFull_apply hN hm C hdef (Nat.le_of_lt hk) u z).symm
        rw [heq, Cω.partialDeriv_rlog]
        have h1 : Cω.partialDeriv r (Cω.ofReal _ hu_an) =
            Cω.partialDeriv r (opFull hN hm C hdef (Nat.le_of_lt hk) u) := by rw [hu_eq]
        have h2 : Cω.invOfNeZero (Cω.ofReal _ hu_an)
            (fun z => Complex.ofReal_ne_zero.mpr (hpos z).ne') = denomInv ⟨k, hk⟩ := by
          rw [hinv_eq]; ext z; simp [Cω.invOfNeZero, hu_eq]
        rw [h1, h2]
        exact R.mul_mem (hop_deriv u) (Algebra.subset_adjoin (Or.inr ⟨⟨k, hk⟩, rfl⟩))
  -- Helper: partialDeriv r of any opFull lies in R
  have hop_deriv_all : ∀ {k : ℕ} (hk : k ≤ C.size) (u : Operand _ k) (r : Fin (fullDim N m)),
      Cω.partialDeriv r (opFull hN hm C hdef hk u) ∈ R := by
    intro k hk u r
    cases u with
    | const c =>
      change Cω.partialDeriv r (algebraMap ℂ _ (c : ℂ)) ∈ R
      rw [Derivation.map_algebraMap]; exact R.zero_mem
    | wire j' => exact hgate_deriv ⟨j'.1, lt_of_lt_of_le j'.2 hk⟩ r
    | inp idx => exact hinp_deriv hk idx r
  -- Therefore R is closed under every partialDeriv r
  have hR_deriv : ∀ r : Fin (fullDim N m), ∀ f ∈ R, Cω.partialDeriv r f ∈ R := by
    intro r f hf
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
    · intro x hx
      rcases hx with (⟨s, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩
      · rw [Cω.partialDeriv_coord]; split_ifs; exact R.one_mem; exact R.zero_mem
      · exact hgate_deriv k r
      · have hinv_mem : denomInv k ∈ R := Algebra.subset_adjoin (Or.inr ⟨k, rfl⟩)
        revert hinv_mem
        dsimp only [denomInv]
        split
        · rename_i _ v _
          intro hinv_mem
          rw [Cω.partialDeriv_invOfNeZero]
          exact R.mul_mem (R.mul_mem (R.neg_mem (hop_deriv_all (Nat.le_of_lt k.2) v r)) hinv_mem) hinv_mem
        · rename_i u _
          intro hinv_mem
          rw [Cω.partialDeriv_invOfNeZero]
          exact R.mul_mem (R.mul_mem (R.neg_mem (hop_deriv_all (Nat.le_of_lt k.2) u r)) hinv_mem) hinv_mem
        · intro _
          rw [Derivation.map_one_eq_zero]; exact R.zero_mem
    · intro c; rw [Derivation.map_algebraMap]; exact R.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact R.add_mem hx hy
    · intro x y hx hy hdx hdy; rw [Derivation.leibniz]
      exact R.add_mem (R.mul_mem hx hdy) (R.mul_mem hy hdx)
  -- Every element of R maps under ev₀ = Cω.pullback zeroCV into specField
  let ev₀ : Cω (fullDim N m) →+* Cω d := Cω.pullback (zeroCV (N := N) (m := m)) analyticOnNhd_zeroCV
  have hev₀_coord : ∀ s : Fin (fullDim N m),
      algebraMap (Cω d) (Mω d) (ev₀ (Cω.coord s)) ∈ specField hN hm C hdef := by
    intro s
    rcases ev0_coord_cases (N := N) (m := m) s with h0 | ⟨r, hr⟩
    · rw [show ev₀ (Cω.coord s) = 0 from h0, map_zero]; exact (specField hN hm C hdef).zero_mem
    · rw [show ev₀ (Cω.coord s) = Cω.coord r from hr]
      exact Subfield.subset_closure (Or.inl (Or.inr ⟨r, rfl⟩))
  have hop_ev : ∀ {k' : ℕ} (hk' : k' ≤ C.size) (u : Operand _ k'),
      algebraMap (Cω d) (Mω d) (ev₀ (opFull hN hm C hdef hk' u)) ∈ specField hN hm C hdef := by
    intro k' hk' u
    cases u with
    | const c => exact Subfield.subset_closure (Or.inl (Or.inl ⟨(c : ℂ), rfl⟩))
    | wire j' => exact Subfield.subset_closure (Or.inr ⟨⟨j'.1, lt_of_lt_of_le j'.2 hk'⟩, rfl⟩)
    | inp idx =>
      rcases opFull_inp_const_or_coord hN hm C hdef hk' idx with ⟨c, hc⟩ | ⟨s, hs⟩
      · rw [hc]
        exact Subfield.subset_closure (Or.inl (Or.inl ⟨c, rfl⟩))
      · rw [hs]; exact hev₀_coord s
  have hev₀_mem : ∀ f ∈ R, algebraMap (Cω d) (Mω d) (ev₀ f) ∈ specField hN hm C hdef := by
    intro f hf
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
    · intro x hx
      rcases hx with (⟨s, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩
      · exact hev₀_coord s
      · exact Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
      · dsimp only [denomInv]
        split
        · rename_i _ v hg
          have hvne : ∀ z, (opFull hN hm C hdef (Nat.le_of_lt k.2) v).toFun z ≠ 0 := fun z => by
            rw [opFull_apply]; have hd := hdef (fullEmbed hN hm z) k; rw [hg] at hd
            exact Complex.ofReal_ne_zero.mpr hd
          have hmul : ev₀ (opFull hN hm C hdef (Nat.le_of_lt k.2) v) *
              ev₀ (Cω.invOfNeZero (opFull hN hm C hdef (Nat.le_of_lt k.2) v) hvne) = 1 := by
            rw [← map_mul, Cω.mul_invOfNeZero, map_one]
          have hinv_eq : algebraMap (Cω d) (Mω d)
              (ev₀ (Cω.invOfNeZero (opFull hN hm C hdef (Nat.le_of_lt k.2) v) hvne)) =
              (algebraMap (Cω d) (Mω d) (ev₀ (opFull hN hm C hdef (Nat.le_of_lt k.2) v)))⁻¹ :=
            eq_inv_of_mul_eq_one_right (by rw [← map_mul, hmul, map_one])
          rw [hinv_eq]
          exact (specField hN hm C hdef).inv_mem (hop_ev (Nat.le_of_lt k.2) v)
        · rename_i u hg
          have hune : ∀ z, (opFull hN hm C hdef (Nat.le_of_lt k.2) u).toFun z ≠ 0 := fun z => by
            rw [opFull_apply]; have hd := hdef (fullEmbed hN hm z) k; rw [hg] at hd
            exact Complex.ofReal_ne_zero.mpr hd.ne'
          have hmul : ev₀ (opFull hN hm C hdef (Nat.le_of_lt k.2) u) *
              ev₀ (Cω.invOfNeZero (opFull hN hm C hdef (Nat.le_of_lt k.2) u) hune) = 1 := by
            rw [← map_mul, Cω.mul_invOfNeZero, map_one]
          have hinv_eq : algebraMap (Cω d) (Mω d)
              (ev₀ (Cω.invOfNeZero (opFull hN hm C hdef (Nat.le_of_lt k.2) u) hune)) =
              (algebraMap (Cω d) (Mω d) (ev₀ (opFull hN hm C hdef (Nat.le_of_lt k.2) u)))⁻¹ :=
            eq_inv_of_mul_eq_one_right (by rw [← map_mul, hmul, map_one])
          rw [hinv_eq]
          exact (specField hN hm C hdef).inv_mem (hop_ev (Nat.le_of_lt k.2) u)
        · rw [map_one, map_one]; exact (specField hN hm C hdef).one_mem
    · intro c; exact Subfield.subset_closure (Or.inl (Or.inl ⟨c, rfl⟩))
    · intro x y _ _ hx hy; rw [map_add, map_add]; exact (specField hN hm C hdef).add_mem hx hy
    · intro x y _ _ hx hy; rw [map_mul, map_mul]; exact (specField hN hm C hdef).mul_mem hx hy
  exact hev₀_mem _ (hR_deriv r₂ _ (hR_deriv r₁ _ (hop_mem le_rfl u)))

/-- Explicit identity `p_{i, r} * denomC = exp((A * Bᵀ)_{i, r})` in `Cω d`. -/
private lemma pFun_mul_denomC_eq (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) (hcomp : AttentionComputes N m C)
    (i r : Fin (N / 2)) :
    let d := (N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)
    let N' := N / 2
    let m' := (m - 1) / 2
    let ev₀ : Cω (fullDim N m) →+* Cω d := Cω.pullback (zeroCV (N := N) (m := m)) analyticOnNhd_zeroCV
    let F_i : Cω (fullDim N m) :=
      opFull hN hm C hdef le_rfl (C.outputs (finProdFinEquiv (⟨i.1, by omega⟩, ⟨2 * m', by omega⟩)))
    let pFun : Fin N' → Cω d := fun r =>
      ev₀ (Cω.partialDeriv (idxC r) (Cω.partialDeriv (idxV N m) F_i))
    let denomC : Cω d :=
      algebraMap ℂ (Cω d) ((N - N' : ℕ) : ℂ) +
        ∑ s : Fin N', Cω.cexp (∑ q : Fin m',
          Cω.coord (finSumFinEquiv (.inl (finProdFinEquiv (i, q)))) *
          Cω.coord (finSumFinEquiv (.inr (finProdFinEquiv (s, q)))))
    pFun r * denomC =
      Cω.cexp (∑ q : Fin m',
        Cω.coord (finSumFinEquiv (.inl (finProdFinEquiv (i, q)))) *
        Cω.coord (finSumFinEquiv (.inr (finProdFinEquiv (r, q))))) := by
  intro d N' m' ev₀ F_i pFun denomC
  ext x
  -- Unpack x as packAB A B
  let A : Matrix (Fin N') (Fin m') ℝ := fun p q => x (finSumFinEquiv (.inl (finProdFinEquiv (p, q))))
  let B : Matrix (Fin N') (Fin m') ℝ := fun p q => x (finSumFinEquiv (.inr (finProdFinEquiv (p, q))))
  -- Show F_i z = (v * ∑ s, p_{i, s}(A, B) * c_s : ℂ)
  have hFi_val : ∀ z : Fin (fullDim N m) → ℝ,
      F_i z = ((unpackV z * ∑ s : Fin N',
        (Real.exp ((unpackA z * (unpackB z)ᵀ) i s) /
          (((N - N' : ℕ) : ℝ) + ∑ t : Fin N', Real.exp ((unpackA z * (unpackB z)ᵀ) i t))) *
        unpackC z s : ℝ) : ℂ) := by
    intro z
    rw [opFull_apply]
    congr 1
    have hc := hcomp (embedX hN hm (unpackA z) (unpackB z) (unpackC z))
      (embedQ m) (embedK m) (embedV m (unpackV z)) ⟨i.1, by omega⟩ ⟨2 * m', by omega⟩
    simpa [ExpLogCircuit.eval, fullEmbed] using
      hc.trans (singleHeadAttention_embed_eq hN hm (unpackA z) (unpackB z) (unpackC z) (unpackV z) i)
  -- Compute ∂_v F_i at any z
  have hdv : ∀ z : Fin (fullDim N m) → ℝ,
      Cω.partialDeriv (idxV N m) F_i z =
        ((∑ s : Fin N',
          (Real.exp ((unpackA z * (unpackB z)ᵀ) i s) /
            (((N - N' : ℕ) : ℝ) + ∑ t : Fin N', Real.exp ((unpackA z * (unpackB z)ᵀ) i t))) *
          unpackC z s : ℝ) : ℂ) := by
    intro z
    rw [Cω.partialDeriv_apply]
    have hline : HasDerivAt (fun t : ℝ => F_i (z + t • Pi.single (idxV N m) 1))
        (fderiv ℝ F_i.toFun z (Pi.single (idxV N m) 1)) 0 := by
      have h1 : HasFDerivAt F_i.toFun (fderiv ℝ F_i.toFun z) (z + (0 : ℝ) • Pi.single (idxV N m) 1) := by
        simpa using (F_i.analytic z (Set.mem_univ z)).differentiableAt.hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => z + t • Pi.single (idxV N m) 1) (Pi.single (idxV N m) 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (idxV N m) (1 : ℝ))).const_add z
      exact h1.comp_hasDerivAt 0 h2
    have hline2 : (fun t : ℝ => F_i (z + t • Pi.single (idxV N m) 1)) =
        fun t : ℝ => (((unpackV z + t) * ∑ s : Fin N',
          (Real.exp ((unpackA z * (unpackB z)ᵀ) i s) /
            (((N - N' : ℕ) : ℝ) + ∑ t' : Fin N', Real.exp ((unpackA z * (unpackB z)ᵀ) i t'))) *
          unpackC z s : ℝ) : ℂ) := by
      funext t
      rw [hFi_val, unpackA_add_single_idxV, unpackB_add_single_idxV, unpackC_add_single_idxV,
        unpackV_add_single_idxV]
    have hderiv2 : HasDerivAt (fun t : ℝ => (((unpackV z + t) * ∑ s : Fin N',
          (Real.exp ((unpackA z * (unpackB z)ᵀ) i s) /
            (((N - N' : ℕ) : ℝ) + ∑ t' : Fin N', Real.exp ((unpackA z * (unpackB z)ᵀ) i t'))) *
          unpackC z s : ℝ) : ℂ))
        (((∑ s : Fin N',
          (Real.exp ((unpackA z * (unpackB z)ᵀ) i s) /
            (((N - N' : ℕ) : ℝ) + ∑ t' : Fin N', Real.exp ((unpackA z * (unpackB z)ᵀ) i t'))) *
          unpackC z s : ℝ) : ℂ)) 0 := by
      have hreal : HasDerivAt (fun t : ℝ => (unpackV z + t) * ∑ s : Fin N',
          (Real.exp ((unpackA z * (unpackB z)ᵀ) i s) /
            (((N - N' : ℕ) : ℝ) + ∑ t' : Fin N', Real.exp ((unpackA z * (unpackB z)ᵀ) i t'))) *
          unpackC z s)
        (1 * ∑ s : Fin N',
          (Real.exp ((unpackA z * (unpackB z)ᵀ) i s) /
            (((N - N' : ℕ) : ℝ) + ∑ t' : Fin N', Real.exp ((unpackA z * (unpackB z)ᵀ) i t'))) *
          unpackC z s) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add (unpackV z)).mul_const _
      have hcompC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hreal
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, one_mul] using hcompC
    rw [hline2] at hline
    exact hline.unique hderiv2
  -- Compute ∂_{c_r} (∂_v F_i) at z = zeroCV x
  have hdc : pFun r x =
      ((Real.exp ((A * Bᵀ) i r) /
        (((N - N' : ℕ) : ℝ) + ∑ t : Fin N', Real.exp ((A * Bᵀ) i t)) : ℝ) : ℂ) := by
    change (Cω.partialDeriv (idxC r) (Cω.partialDeriv (idxV N m) F_i)) (zeroCV x) = _
    rw [Cω.partialDeriv_apply]
    let z0 := zeroCV (N := N) (m := m) x
    have hline : HasDerivAt (fun t : ℝ => (Cω.partialDeriv (idxV N m) F_i) (z0 + t • Pi.single (idxC r) 1))
        (fderiv ℝ (Cω.partialDeriv (idxV N m) F_i).toFun z0 (Pi.single (idxC r) 1)) 0 := by
      have h1 : HasFDerivAt (Cω.partialDeriv (idxV N m) F_i).toFun
          (fderiv ℝ (Cω.partialDeriv (idxV N m) F_i).toFun z0)
          (z0 + (0 : ℝ) • Pi.single (idxC r) 1) := by
        simpa using ((Cω.partialDeriv (idxV N m) F_i).analytic z0 (Set.mem_univ z0)).differentiableAt.hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => z0 + t • Pi.single (idxC r) 1) (Pi.single (idxC r) 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (idxC r) (1 : ℝ))).const_add z0
      exact h1.comp_hasDerivAt 0 h2
    have hA0 : unpackA z0 = A := by
      ext p q; simp only [z0, unpackA, unpackAB, zeroCV, A, Equiv.symm_apply_apply]
    have hB0 : unpackB z0 = B := by
      ext p q; simp only [z0, unpackB, unpackAB, zeroCV, B, Equiv.symm_apply_apply]
    have hC0 : unpackC z0 = 0 := by
      ext s; simp only [z0, unpackC, zeroCV, Equiv.symm_apply_apply, Pi.zero_apply]
    have hline2 : (fun t : ℝ => (Cω.partialDeriv (idxV N m) F_i) (z0 + t • Pi.single (idxC r) 1)) =
        fun t : ℝ => (((Real.exp ((A * Bᵀ) i r) /
          (((N - N' : ℕ) : ℝ) + ∑ t' : Fin N', Real.exp ((A * Bᵀ) i t'))) * t : ℝ) : ℂ) := by
      funext t
      rw [hdv, unpackA_add_single_idxC, unpackB_add_single_idxC, hA0, hB0]
      congr 1
      have hC : ∀ s, unpackC (z0 + t • Pi.single (idxC (N := N) (m := m) r) 1) s =
          if s = r then t else 0 := by
        intro s
        rw [unpackC_add_single_idxC, congrFun hC0 s, Pi.zero_apply, zero_add]
      simp_rw [hC]
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hsr; simp [hsr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hderiv2 : HasDerivAt (fun t : ℝ => (((Real.exp ((A * Bᵀ) i r) /
          (((N - N' : ℕ) : ℝ) + ∑ t' : Fin N', Real.exp ((A * Bᵀ) i t'))) * t : ℝ) : ℂ))
        (((Real.exp ((A * Bᵀ) i r) /
          (((N - N' : ℕ) : ℝ) + ∑ t' : Fin N', Real.exp ((A * Bᵀ) i t')) : ℝ) : ℂ)) 0 := by
      have hreal : HasDerivAt (fun t : ℝ => (Real.exp ((A * Bᵀ) i r) /
          (((N - N' : ℕ) : ℝ) + ∑ t' : Fin N', Real.exp ((A * Bᵀ) i t'))) * t)
        ((Real.exp ((A * Bᵀ) i r) /
          (((N - N' : ℕ) : ℝ) + ∑ t' : Fin N', Real.exp ((A * Bᵀ) i t'))) * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul _
      have hcompC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hreal
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, mul_one] using hcompC
    rw [hline2] at hline
    exact hline.unique hderiv2
  -- Multiply by denomC x
  have hsum_eval : ∀ r' : Fin N',
      ((∑ q : Fin m',
        Cω.coord (finSumFinEquiv (.inl (finProdFinEquiv (i, q)))) *
        Cω.coord (finSumFinEquiv (.inr (finProdFinEquiv (r', q))))) : Cω d) x =
      (((A * Bᵀ) i r' : ℝ) : ℂ) := by
    intro r'
    rw [Cω_sum_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    rfl
  have hden_eval : denomC x =
      ((((N - N' : ℕ) : ℝ) + ∑ t : Fin N', Real.exp ((A * Bᵀ) i t) : ℝ) : ℂ) := by
    simp only [denomC, Cω.add_apply, Cω.algebraMap_apply,
      Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_exp]
    rw [Cω_sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun r' _ => ?_
    change Complex.exp (((∑ q : Fin m',
      Cω.coord (finSumFinEquiv (.inl (finProdFinEquiv (i, q)))) *
      Cω.coord (finSumFinEquiv (.inr (finProdFinEquiv (r', q))))) : Cω d) x) = _
    rw [hsum_eval r']
  simp only [Cω.mul_apply, hdc, hden_eval]
  change (((Real.exp ((A * Bᵀ) i r) /
      (((N - N' : ℕ) : ℝ) + ∑ t : Fin N', Real.exp ((A * Bᵀ) i t)) : ℝ) : ℂ) *
    ((((N - N' : ℕ) : ℝ) + ∑ t : Fin N', Real.exp ((A * Bᵀ) i t) : ℝ) : ℂ)) =
    Complex.exp (((∑ q : Fin m',
      Cω.coord (finSumFinEquiv (.inl (finProdFinEquiv (i, q)))) *
      Cω.coord (finSumFinEquiv (.inr (finProdFinEquiv (r, q))))) : Cω d) x)
  rw [hsum_eval r, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 1
  have hpos : 0 < ((N - N' : ℕ) : ℝ) + ∑ t : Fin N', Real.exp ((A * Bᵀ) i t) := by
    have h1 : (0 : ℝ) < ((N - N' : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : 0 ≤ ∑ t : Fin N', Real.exp ((A * Bᵀ) i t) :=
      Finset.sum_nonneg fun t _ => (Real.exp_pos _).le
    linarith
  exact div_mul_cancel₀ _ hpos.ne'

/-- Main Step 2 Theorem: for every `i, j : Fin (N / 2)`, `exp((A * Bᵀ) i j)` lies in `specField`. -/
theorem exp_matMul_mem_specField (hN : 4 ≤ N) (hm : 5 ≤ m)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m))))
    (hdef : C.DefinedEverywhere) (hcomp : AttentionComputes N m C)
    (i j : Fin (N / 2)) :
    let d := (N / 2) * ((m - 1) / 2) + (N / 2) * ((m - 1) / 2)
    let ab : Cω d := ∑ q : Fin ((m - 1) / 2),
      Cω.coord (finSumFinEquiv (.inl (finProdFinEquiv (i, q)))) *
      Cω.coord (finSumFinEquiv (.inr (finProdFinEquiv (j, q))))
    algebraMap (Cω d) (Mω d) (Cω.cexp ab) ∈ specField hN hm C hdef := by
  intro d ab
  let N' := N / 2
  let m' := (m - 1) / 2
  let ev₀ : Cω (fullDim N m) →+* Cω d := Cω.pullback (zeroCV (N := N) (m := m)) analyticOnNhd_zeroCV
  -- Extract p_{i, r} ∈ specField for every r : Fin N' via ∂_{c_r} ∂_v F_{i, 2*m'}
  let F_i : Cω (fullDim N m) :=
    opFull hN hm C hdef le_rfl (C.outputs (finProdFinEquiv (⟨i.1, by omega⟩, ⟨2 * m', by omega⟩)))
  have hp_mem : ∀ r : Fin N',
      algebraMap (Cω d) (Mω d) (ev₀ (Cω.partialDeriv (idxC r) (Cω.partialDeriv (idxV N m) F_i))) ∈
        specField hN hm C hdef := fun r =>
    ev0_second_partialDeriv_opFull_mem_specField hN hm C hdef _ (idxV N m) (idxC r)
  -- Compute ev₀ (∂_{c_r} ∂_v F_i) explicitly as p_{i, r}
  let pFun : Fin N' → Cω d := fun r =>
    ev₀ (Cω.partialDeriv (idxC r) (Cω.partialDeriv (idxV N m) F_i))
  let denomC : Cω d :=
    algebraMap ℂ (Cω d) ((N - N' : ℕ) : ℂ) +
      ∑ r : Fin N', Cω.cexp (∑ q : Fin m',
        Cω.coord (finSumFinEquiv (.inl (finProdFinEquiv (i, q)))) *
        Cω.coord (finSumFinEquiv (.inr (finProdFinEquiv (r, q)))))
  have hpFun_eq : ∀ (r : Fin N'), pFun r * denomC =
      Cω.cexp (∑ q : Fin m',
        Cω.coord (finSumFinEquiv (.inl (finProdFinEquiv (i, q)))) *
        Cω.coord (finSumFinEquiv (.inr (finProdFinEquiv (r, q))))) :=
    fun r => pFun_mul_denomC_eq hN hm C hdef hcomp i r
  -- Now 1 - ∑ r, pFun r = (N - N') / denomC, so exp((ABᵀ)_{ij}) = (N - N') * pFun j / (1 - ∑ r, pFun r)
  have hone_sub : (1 - ∑ r : Fin N', pFun r) * denomC = algebraMap ℂ (Cω d) ((N - N' : ℕ) : ℂ) := by
    rw [sub_mul, one_mul, Finset.sum_mul]
    simp_rw [hpFun_eq]
    simp only [denomC]
    ring
  have hden_ne : algebraMap (Cω d) (Mω d) denomC ≠ 0 := by
    intro h0
    have h0' : denomC = 0 := IsFractionRing.injective (Cω d) (Mω d) (by simpa using h0)
    have h1 : denomC 0 = 0 := congrArg (fun f : Cω d => f 0) h0'
    have hpos : (0 : ℝ) < ((N - N' : ℕ) : ℝ) + ∑ r : Fin N', Real.exp 0 := by
      have : (0 : ℝ) < ((N - N' : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have : (0 : ℝ) ≤ ∑ r : Fin N', Real.exp 0 := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
      linarith
    have hval : denomC 0 = (((N - N' : ℕ) : ℝ) + ∑ r : Fin N', Real.exp 0 : ℝ) := by
      simp only [denomC, Cω.add_apply, Cω.algebraMap_apply,
        Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_exp]
      rw [Cω_sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun r' _ => ?_
      change Complex.exp (((∑ q : Fin m',
        Cω.coord (finSumFinEquiv (.inl (finProdFinEquiv (i, q)))) *
        Cω.coord (finSumFinEquiv (.inr (finProdFinEquiv (r', q))))) : Cω d) 0) = Complex.exp 0
      congr 1
      rw [Cω_sum_apply]
      exact Finset.sum_eq_zero fun q _ => by
        simp only [Cω.mul_apply, Cω.coord, Cω.ofReal, Pi.zero_apply, Complex.ofReal_zero, mul_zero]
    rw [hval] at h1
    exact hpos.ne' (Complex.ofReal_eq_zero.mp h1)
  have h1sub_ne : algebraMap (Cω d) (Mω d) (1 - ∑ r : Fin N', pFun r) ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap (Cω d) (Mω d)) hone_sub
    rw [map_mul, h0, zero_mul] at h1
    have hNN' : ((N - N' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : algebraMap ℂ (Mω d) ((N - N' : ℕ) : ℂ) = 0 := h1.symm
    have h3 : ((N - N' : ℕ) : ℂ) = 0 :=
      (RingHom.injective (algebraMap ℂ (Mω d))) (by simpa using h2)
    exact hNN' h3
  have hexp_eq : algebraMap (Cω d) (Mω d) (Cω.cexp ab) =
      algebraMap ℂ (Mω d) ((N - N' : ℕ) : ℂ) *
        algebraMap (Cω d) (Mω d) (pFun j) /
        algebraMap (Cω d) (Mω d) (1 - ∑ r : Fin N', pFun r) := by
    rw [eq_div_iff h1sub_ne]
    have h1 := congrArg (algebraMap (Cω d) (Mω d)) (hpFun_eq j)
    have h2 := congrArg (algebraMap (Cω d) (Mω d)) hone_sub
    simp only [map_mul] at h1 h2
    have hmul : algebraMap (Cω d) (Mω d) (Cω.cexp ab) *
        algebraMap (Cω d) (Mω d) (1 - ∑ r : Fin N', pFun r) *
        algebraMap (Cω d) (Mω d) denomC =
        algebraMap ℂ (Mω d) ((N - N' : ℕ) : ℂ) *
        algebraMap (Cω d) (Mω d) (pFun j) *
        algebraMap (Cω d) (Mω d) denomC := by
      calc algebraMap (Cω d) (Mω d) (Cω.cexp ab) *
            algebraMap (Cω d) (Mω d) (1 - ∑ r : Fin N', pFun r) *
            algebraMap (Cω d) (Mω d) denomC
          = algebraMap (Cω d) (Mω d) (Cω.cexp ab) *
            (algebraMap (Cω d) (Mω d) (1 - ∑ r : Fin N', pFun r) *
              algebraMap (Cω d) (Mω d) denomC) := by ring
        _ = algebraMap (Cω d) (Mω d) (Cω.cexp ab) *
            algebraMap ℂ (Mω d) ((N - N' : ℕ) : ℂ) := by rw [h2]; rfl
        _ = (algebraMap (Cω d) (Mω d) (pFun j) * algebraMap (Cω d) (Mω d) denomC) *
            algebraMap ℂ (Mω d) ((N - N' : ℕ) : ℂ) := by rw [← h1]
        _ = algebraMap ℂ (Mω d) ((N - N' : ℕ) : ℂ) *
            algebraMap (Cω d) (Mω d) (pFun j) *
            algebraMap (Cω d) (Mω d) denomC := by ring
    exact mul_right_cancel₀ hden_ne hmul
  rw [hexp_eq]
  refine (specField hN hm C hdef).div_mem
    ((specField hN hm C hdef).mul_mem
      (Subfield.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩)))
      (hp_mem j)) ?_
  rw [map_sub, map_one, map_sum]
  exact (specField hN hm C hdef).sub_mem (specField hN hm C hdef).one_mem
    ((specField hN hm C hdef).sum_mem fun r _ => hp_mem r)

end Specialization

end SingleHeadAttentionLB
