import ScalarMpc.RegisterCore

/-! Compilation with an explicit linear bound on code length, at a quadratic
clock size. The shear coefficients are attenuated exponentially. -/
namespace ScalarMpc.Register
open Clock ClockBridge Filter
noncomputable section

def size (p : ℕ) := 2*p^2

def Builds (a : Act) : Prop :=
  ∃ C : ℕ, ∀ᶠ p : ℕ in atTop, ∀ j : ℕ, j + C*p ≤ size p - 2 →
    ∃ L : Code, Ordinary (size p) L ∧ L.length ≤ C*p ∧ run (size p) j L = a

lemma Builds.comp {a b : Act} (ha : Builds a) (hb : Builds b) : Builds (a ⋙ᵣ b) := by
  obtain ⟨C,hC⟩ := ha
  obtain ⟨D,hD⟩ := hb
  refine ⟨C+D, ?_⟩
  filter_upwards [hC, hD] with p h k j hj
  rw [add_mul] at hj
  obtain ⟨u,hu,hul,hur⟩ := h j (by omega)
  obtain ⟨v,hv,hvl,hvr⟩ := k (j+u.length) (by omega)
  refine ⟨u++v, ordinary_append hu hv, ?_, by rw [run_append, hur, hvr]⟩
  rw [List.length_append, add_mul]; omega

lemma size_large : ∀ᶠ p : ℕ in atTop, 10 ≤ size p := by
  filter_upwards [eventually_ge_atTop 3] with p hp
  unfold size
  nlinarith

lemma fixed {a : Act} (u : Code) (had : ∀ N, 10 ≤ N → Ordinary N u)
    (hrun : ∀ N j, run N j u = a) : Builds a := by
  refine ⟨u.length, ?_⟩
  filter_upwards [size_large, eventually_ge_atTop 1] with p hp hp' j _
  exact ⟨u, had _ hp, Nat.le_mul_of_pos_right _ hp', hrun _ _⟩

lemma buildSkip : Builds skip :=
  fixed [] (by simp [Ordinary]) (by simp [run])

lemma buildM (l : ℚ) (hl : -1/3 ≤ l) (hu : l ≤ 3/2) : Builds (mulQ l) :=
  fixed (M l) (fun _ h => M_adm h hl hu) (fun _ _ => M_run _ _ _)

lemma buildL (s : ℚ) (hs : |s| ≤ 1) : Builds (lower s) :=
  fixed (L s) (fun _ h => L_adm h hs) (fun _ _ => L_run _ _ _)

lemma mul_comp (a b : ℚ) : mulQ a ⋙ᵣ mulQ b = mulQ (b*a) := by
  apply equal
  · simp [comp, mulQ, total]
  · intro x; simp [comp, mulQ, total, mul_assoc]

def boost : ℕ → Code
  | 0 => []
  | p+1 => M (3/2) ++ boost p

lemma boost_info (p : ℕ) {N : ℕ} (hN : 10 ≤ N) :
    Ordinary N (boost p) ∧ (boost p).length = 17*p ∧
    ∀ j, run N j (boost p) = mulQ ((3/2)^p) := by
  induction p with
  | zero =>
    simp [boost, run, Ordinary, skip, mulQ, total]; rfl
  | succ p ih =>
    refine ⟨ordinary_append (M_adm hN (by norm_num) (by norm_num)) ih.1, ?_, ?_⟩
    · rw [boost, List.length_append, ih.2.1, show (M (3/2)).length = 17 by rfl]
      omega
    · intro j
      rw [boost, run_append, M_run, ih.2.2, mul_comp, pow_succ]

lemma buildNeg : Builds (mulQ (-1)) := by
  have h := buildM (-8/27) (by norm_num) (by norm_num)
  have k := buildM (3/2) (by norm_num) (by norm_num)
  have t := ((h.comp k).comp k).comp k
  norm_num [mul_comp] at t
  exact t

lemma buildMul (a : ℚ) : Builds (mulQ a) := by
  suffices pos : ∀ b : ℚ, 0 ≤ b → Builds (mulQ b) by
    rcases le_total 0 a with h|h
    · exact pos _ h
    · simpa [mul_comp] using (pos (-a) (by linarith)).comp buildNeg
  intro b hb
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℚ)<3/2)
  have hb' : Builds (mulQ ((3/2)^n)) := by
    clear hn
    induction n with
    | zero => simpa using buildM 1 (by norm_num) (by norm_num)
    | succ n ih =>
      rw [pow_succ, mul_comm, ← mul_comp]
      exact ih.comp (buildM _ (by norm_num) (by norm_num))
  have h : b / (3/2)^n < 1 := (div_lt_one (by positivity)).mpr hn
  have h' : 0 ≤ b / (3/2)^n := by positivity
  have t := (buildM (b / (3/2)^n) (by linarith) (by linarith)).comp hb'
  rwa [mul_comp, mul_div_cancel₀ _ (by positivity)] at t

/-- Leave a positive B at the output of the following instruction.
Only the two consecutive padding choices 10 and 11 are needed. -/
lemma align {N j : ℕ} (hN : 10 ≤ N) (he : Even N) (hj : j+12 ≤ N-2) :
    ∃ u : Code, Ordinary N u ∧ u.length ≤ 11 ∧ run N j u = skip ∧
      0 < Bval N 1 (j+u.length+1) := by
  obtain ⟨ha,hl,hr⟩ := pad_info hN (show 10 ≤ 10 by omega)
  by_cases h : 0 < Bval N 1 (j+10+1)
  · exact ⟨pad 10, ha, by omega, hr j, by rwa [hl]⟩
  obtain ⟨ha',hl',hr'⟩ := pad_info hN (show 10 ≤ 11 by omega)
  refine ⟨pad 11, ha', by omega, hr' j, ?_⟩
  have hn := PhaseSpec.Bval_ne_zero hN he (by norm_num : (0:ℚ)<1) (j+10+1) (by omega)
  have hb := lt_of_le_of_ne (le_of_not_gt h) hn
  rw [hl', show j+11 = j+10+1 by omega, Bval]
  apply mul_pos_of_neg_of_neg _ hb
  rw [show Dval N (j+10+1) = Dord N (j+10+1) by
    simp [Dval, show j+10+1 ≠ N by omega, show j+10+1 ≠ N-2 by omega]]
  linarith [(Dord_bounds hN (show j+10+1 < N by omega)).2]

lemma size_even (p : ℕ) : Even (size p) := ⟨p^2, by simp [size, two_mul]⟩

/-- An aligned positive maximum, with the beta drift removed. -/
def rowAct (a b c : QPiece) : Act :=
  ⟨fun x => eval x c ≤ max (eval x a) (eval x b),
    fun x => (max (eval x a) (eval x b), x.2)⟩
def row (a b c : QPiece) : LocalPhase := ⟨2/5,[a,b],[c],by simp⟩

def legal (N : ℕ) (a : QPiece) : Prop :=
  (-1/3 ≤ a.l ∧ a.l ≤ 3/2 ∧ a.k = 0) ∨ (a.l = 1 ∧ |a.k| ≤ 1/(1000*N))

lemma row_adm {N : ℕ} (hN : 10 ≤ N) {a b c : QPiece}
    (ha : legal N a) (hb : legal N b) (hc : legal N c) :
    (row a b c).Admissible N 0 := by
  refine ⟨by norm_num [row], by norm_num [row], ?_⟩
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  intro p hp
  refine Or.inl ⟨rfl, ?_⟩
  simp [row] at hp
  rcases hp with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

lemma row_run {N j : ℕ} (h : 0 < Bval N 1 (j+1)) (a b c : QPiece) :
    run N j (row a b c :: L (2/5)) = rowAct a b c := by
  rw [run, L_run]
  apply equal
  · intro x
    simp only [comp, single, row, extremum, ite_eq_left h, List.cons_append, List.nil_append, listMax, lower, total, rowAct, and_true]
    rw [← max_assoc, max_eq_left_iff]
  · intro x
    simp [comp, single, row, extremum, h, listMax, lower, total, rowAct]

lemma row_code {N j : ℕ} (hN : 10 ≤ N) (he : Even N) (hj : j+12 ≤ N-2)
    {a b c : QPiece} (ha : legal N a) (hb : legal N b) (hc : legal N c) :
    ∃ u : Code, Ordinary N u ∧ u.length ≤ 28 ∧ run N j u = rowAct a b c := by
  obtain ⟨u,hu,hl,hr,h⟩ := align hN he hj
  refine ⟨u ++ (row a b c :: L (2/5)), ordinary_append hu ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact row_adm hN ha hb hc
    · exact L_adm hN (by norm_num : |(2/5:ℚ)| ≤ 1) p hp
  · rw [List.length_append, List.length_cons, show (L (2/5)).length = 16 by rfl]; omega
  · rw [run_append, hr, skip_comp, row_run h]

def absQ := total (fun x => (|x.1|, x.2))

lemma buildAbs : Builds absQ := by
  let a : QPiece := ⟨1/4,0,0⟩
  let b : QPiece := ⟨-1/4,0,0⟩
  have h : Builds (rowAct a b a) := by
    refine ⟨28, ?_⟩
    filter_upwards [size_large, eventually_ge_atTop 1] with p hp hp' j hj
    obtain ⟨u,hu,hl,hr⟩ := row_code hp (size_even p) (by omega : j+12 ≤ size p-2)
      (show legal (size p) a by norm_num [legal,a])
      (show legal (size p) b by norm_num [legal,b])
      (show legal (size p) a by norm_num [legal,a])
    exact ⟨u,hu,by omega,hr⟩
  have heq : rowAct a b a ⋙ᵣ mulQ 4 = absQ := by
    apply equal
    · simp [comp, rowAct, mulQ, total, absQ]
    · intro x
      simp [comp, rowAct, mulQ, total, absQ, eval, a, b]
      rw [abs_eq_max_neg]
      simp only [max_def]; split_ifs <;> linarith
  rw [← heq]
  exact h.comp (buildMul _)
