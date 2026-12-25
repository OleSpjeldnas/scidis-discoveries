import QFnnReachPaper

/-!
# Table input encoding, polynomial size, short constants
-/

namespace QFnnReach

/-! ## Standard input encoding: adjacency tables -/

/-- A tiling instance in the standard encoding: `T` tiles, unary size parameter `n`
(the grid is `2^n × 2^n`), `T × T` adjacency tables and a first-row prefix. -/
structure TilingTab where
  T : Nat
  n : Nat
  H : List (List Bool)
  V : List (List Bool)
  init : List Nat

/-- Table lookup (missing entries read as `false`). -/
def tabLookup (tbl : List (List Bool)) (a b : Nat) : Bool := (tbl.getD a []).getD b false

def TilingTab.toInst (X : TilingTab) : TilingInst :=
  ⟨X.T, X.n, tabLookup X.H, tabLookup X.V, X.init⟩

def TilingTab.wf (X : TilingTab) : Prop := X.init.length ≤ 2 ^ X.n ∧ ∀ t ∈ X.init, t < X.T

def TilingTab.Solvable (X : TilingTab) : Prop :=
  ∃ τ : Nat → Nat → Nat, (∀ r c, r < 2 ^ X.n → c < 2 ^ X.n → τ r c < X.T) ∧
    (∀ c (h : c < X.init.length), τ 0 c = X.init[c]) ∧
    (∀ r c, r < 2 ^ X.n → c + 1 < 2 ^ X.n →
      (X.H.getD (τ r c) []).getD (τ r (c + 1)) false = true) ∧
    (∀ r c, r + 1 < 2 ^ X.n → c < 2 ^ X.n →
      (X.V.getD (τ r c) []).getD (τ (r + 1) c) false = true)

theorem reduction_correct_tab (X : TilingTab) (hX : X.wf)
    (A : Arith (reduce X.toInst).p (reduce X.toInst).E) :
    (reduce X.toInst).Sat A ↔ X.Solvable :=
  reduction_correct X.toInst hX A

theorem reduction_correct_tab_paper (X : TilingTab) (hX : X.wf)
    (R : PaperArith (reduce X.toInst).p (reduce X.toInst).E) :
    (reduce X.toInst).SatPaper R ↔ X.Solvable :=
  reduction_correct_paper X.toInst hX R

/-! ## Size measures -/

/-- Size of a term: one per node, plus `log2 c + 1` bits per constant `c` and per variable
index `v` (so the bound below also accounts for variable names). -/
def Term.size : Term → Nat
  | .var v => Nat.log2 v + 2
  | .const c => Nat.log2 c + 2
  | .not t => t.size + 1
  | .and a b => a.size + b.size + 1
  | .or a b => a.size + b.size + 1

def Fml.size : Fml → Nat
  | .eq a b => a.size + b.size + 1
  | .neg f => f.size + 1
  | .conj f g => f.size + g.size + 1

def Term.nodes : Term → Nat
  | .var _ => 1
  | .const _ => 1
  | .not t => t.nodes + 1
  | .and a b => a.nodes + b.nodes + 1
  | .or a b => a.nodes + b.nodes + 1

def Fml.nodes : Fml → Nat
  | .eq a b => a.nodes + b.nodes + 1
  | .neg f => f.nodes + 1
  | .conj f g => f.nodes + g.nodes + 1

/-- All variable indices are `< Bv` and all constants are `< 2^Bc`. -/
def Term.ok (Bv Bc : Nat) : Term → Prop
  | .var v => v < Bv
  | .const c => c < 2 ^ Bc
  | .not t => t.ok Bv Bc
  | .and a b => a.ok Bv Bc ∧ b.ok Bv Bc
  | .or a b => a.ok Bv Bc ∧ b.ok Bv Bc

def Fml.ok (Bv Bc : Nat) : Fml → Prop
  | .eq a b => a.ok Bv Bc ∧ b.ok Bv Bc
  | .neg f => f.ok Bv Bc
  | .conj f g => f.ok Bv Bc ∧ g.ok Bv Bc

def Term.consts : Term → List Nat
  | .var _ => []
  | .const c => [c]
  | .not t => t.consts
  | .and a b => a.consts ++ b.consts
  | .or a b => a.consts ++ b.consts

def Fml.consts : Fml → List Nat
  | .eq a b => a.consts ++ b.consts
  | .neg f => f.consts
  | .conj f g => f.consts ++ g.consts

theorem log2_le_of_lt {c k : Nat} (h : c < 2 ^ k) : Nat.log2 c ≤ k := by
  by_cases hc : c = 0
  · subst hc; simp [Nat.log2_zero]
  · exact Nat.le_of_lt ((Nat.log2_lt hc).mpr h)

theorem Term.size_le {Bv Bc : Nat} : ∀ t : Term, t.ok Bv Bc → t.size ≤ t.nodes * (Bv + Bc + 2)
  | .var v, h => by
    have := log2_le_of_lt (k := v) Nat.lt_two_pow_self
    simp only [Term.size, Term.nodes, Term.ok] at *; omega
  | .const c, h => by
    have := log2_le_of_lt (k := Bc) h
    simp only [Term.size, Term.nodes]; omega
  | .not t, h => by
    have := Term.size_le t h
    simp only [Term.size, Term.nodes]; rw [Nat.add_mul, Nat.one_mul]; omega
  | .and a b, h => by
    have := Term.size_le a h.1; have := Term.size_le b h.2
    simp only [Term.size, Term.nodes]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .or a b, h => by
    have := Term.size_le a h.1; have := Term.size_le b h.2
    simp only [Term.size, Term.nodes]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

theorem Fml.size_le {Bv Bc : Nat} : ∀ f : Fml, f.ok Bv Bc → f.size ≤ f.nodes * (Bv + Bc + 2)
  | .eq a b, h => by
    have := Term.size_le a h.1; have := Term.size_le b h.2
    simp only [Fml.size, Fml.nodes]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .neg f, h => by
    have := Fml.size_le f h
    simp only [Fml.size, Fml.nodes]; rw [Nat.add_mul, Nat.one_mul]; omega
  | .conj f g, h => by
    have := Fml.size_le f h.1; have := Fml.size_le g h.2
    simp only [Fml.size, Fml.nodes]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

theorem Term.ok_consts {Bv Bc : Nat} : ∀ t : Term, t.ok Bv Bc → ∀ c ∈ t.consts, c < 2 ^ Bc
  | .var _, _ => by simp [Term.consts]
  | .const c, h => by simpa [Term.consts, Term.ok] using h
  | .not t, h => Term.ok_consts t h
  | .and a b, h => by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact Term.ok_consts a h.1 c hc
    · exact Term.ok_consts b h.2 c hc
  | .or a b, h => by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact Term.ok_consts a h.1 c hc
    · exact Term.ok_consts b h.2 c hc

theorem Fml.ok_consts {Bv Bc : Nat} : ∀ f : Fml, f.ok Bv Bc → ∀ c ∈ f.consts, c < 2 ^ Bc
  | .eq a b, h => by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact Term.ok_consts a h.1 c hc
    · exact Term.ok_consts b h.2 c hc
  | .neg f, h => Fml.ok_consts f h
  | .conj f g, h => by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact Fml.ok_consts f h.1 c hc
    · exact Fml.ok_consts g h.2 c hc

/-! ### Big conjunctions / disjunctions -/

theorem all_nodes (B : Nat) : ∀ l : List Fml, (∀ g ∈ l, g.nodes ≤ B) →
    (Fml.all l).nodes ≤ l.length * (B + 1) + 3
  | [], _ => by simp [Fml.all, trueF, Fml.nodes, Term.nodes]
  | g :: l, h => by
    have h1 := h g (by simp)
    have h2 := all_nodes B l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [Fml.all, Fml.nodes, List.length_cons]; rw [Nat.add_mul, Nat.one_mul]; omega

theorem allRange_nodes (n B : Nat) (f : Nat → Fml) (h : ∀ i, i < n → (f i).nodes ≤ B) :
    (allRange n f).nodes ≤ n * (B + 1) + 3 := by
  have := all_nodes B ((List.range n).map f) (by
    intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; exact h i (List.mem_range.mp hi))
  simpa [allRange] using this

theorem orAll_nodes (B : Nat) : ∀ l : List Term, (∀ g ∈ l, g.nodes ≤ B) →
    (Term.orAll l).nodes ≤ l.length * (B + 1) + 1
  | [], _ => by simp [Term.orAll, Term.nodes]
  | g :: l, h => by
    have h1 := h g (by simp)
    have h2 := orAll_nodes B l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [Term.orAll, Term.nodes, List.length_cons]; rw [Nat.add_mul, Nat.one_mul]; omega

theorem orRange_nodes (n B : Nat) (f : Nat → Term) (h : ∀ i, i < n → (f i).nodes ≤ B) :
    (orRange n f).nodes ≤ n * (B + 1) + 1 := by
  have := orAll_nodes B ((List.range n).map f) (by
    intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; exact h i (List.mem_range.mp hi))
  simpa [orRange] using this

theorem all_ok {Bv Bc : Nat} : ∀ l : List Fml, (Fml.all l).ok Bv Bc ↔ ∀ g ∈ l, g.ok Bv Bc
  | [] => by simp [Fml.all, trueF, Fml.ok, Term.ok, Nat.two_pow_pos]
  | g :: l => by simp [Fml.all, Fml.ok, all_ok l]

theorem allRange_ok {Bv Bc n : Nat} {f : Nat → Fml} :
    (allRange n f).ok Bv Bc ↔ ∀ i, i < n → (f i).ok Bv Bc := by
  simp [allRange, all_ok]

theorem orAll_ok {Bv Bc : Nat} : ∀ l : List Term, (Term.orAll l).ok Bv Bc ↔ ∀ g ∈ l, g.ok Bv Bc
  | [] => by simp [Term.orAll, Term.ok, Nat.two_pow_pos]
  | g :: l => by simp [Term.orAll, Term.ok, orAll_ok l]

theorem orRange_ok {Bv Bc n : Nat} {f : Nat → Term} :
    (orRange n f).ok Bv Bc ↔ ∀ i, i < n → (f i).ok Bv Bc := by
  simp [orRange, orAll_ok]

theorem ite_ok {Bv Bc : Nat} {c : Prop} [Decidable c] {f : Fml} :
    (if c then trueF else f).ok Bv Bc ↔ (¬ c → f.ok Bv Bc) := by
  split <;> simp_all [trueF, Fml.ok, Term.ok, Nat.two_pow_pos]

theorem ite_nodes {c : Prop} [Decidable c] {f : Fml} :
    (if c then trueF else f).nodes ≤ f.nodes + 3 := by
  split <;> simp [trueF, Fml.nodes, Term.nodes]

theorem LOW_lt (E : Nat) : LOW E < 2 ^ (E + 1) := by
  have := Nat.two_pow_pos (E + 1); unfold LOW; omega

/-! ### `phi2F` with named pieces (definitionally equal) -/

def colT (s : Nat) : Term := .var (7 + 3 * s)

def tbF (E D Z t : Nat) : Fml :=
  .conj (eqM E (.and (.var (7 + 3 * t)) (.var 3)) (.const 0))
    (.conj (spF E (7 + 3 * t) (8 + 3 * t) (Z + 3 + 2 * t) (.var (D + 0)) (.var (D + 3)))
           (spF E (7 + 3 * t) (9 + 3 * t) (Z + 4 + 2 * t) (.var 1) (.var 3)))

def prF2 (E : Nat) (H V : Nat → Nat → Bool) (t s : Nat) : Fml :=
  .conj (if t = s then trueF else eqM E (.and (.var (7 + 3 * t)) (.var (7 + 3 * s))) (.const 0))
    (.conj (if H t s = true then trueF else
              eqM E (.and (.and (.var (7 + 3 * t)) (.var (8 + 3 * s))) (.not (.var 5))) (.const 0))
           (if V t s = true then trueF else
              eqM E (.and (.var (7 + 3 * t)) (.var (9 + 3 * s))) (.const 0)))

def prF (E T : Nat) (H V : Nat → Nat → Bool) (t : Nat) : Fml := allRange T (prF2 E H V t)

def iniF (E D : Nat) (init : List Nat) (c : Nat) : Fml :=
  eqM E (.and (.var (7 + 3 * init.getD c 0)) (.var (D + (4 + c)))) (.var (D + (4 + c)))

def phi2Alt (T E D Z : Nat) (H V : Nat → Nat → Bool) (init : List Nat) : Fml :=
  .conj (.conj (spF E 1 2 Z (.var (D + 0)) (.var (D + 3)))
    (eqM E (Term.xor (.var 1) (.var 2)) (.var (D + 1))))
  (.conj (.conj (spF E 3 4 (Z + 1) (.var (D + 0)) (.var (D + 3)))
    (eqM E (Term.xor (.var 3) (.var 4)) (Term.xor (.var (D + 2)) (.var (D + 3)))))
  (.conj (.conj (spF E 5 6 (Z + 2) (.var 1) (.var 3))
    (.conj (eqM E (.var 5) (.or (.var 6) (.var (D + 2)))) (eqM E (.and (.var 5) (.var 3)) (.const 0))))
  (.conj (eqM E (.or (orRange T colT) (.var 3)) (.not (.const 0)))
  (.conj (allRange T (tbF E D Z))
  (.conj (allRange T (prF E T H V))
  (allRange init.length (iniF E D init)))))))

theorem phi2F_eq (T E D Z : Nat) (H V : Nat → Nat → Bool) (init : List Nat) :
    phi2F T E D Z H V init = phi2Alt T E D Z H V init := rfl

/-! ### Node counts -/

theorem phi1_nodes (T M E : Nat) (ex : Nat → Nat) :
    (phi1F T M E ex).nodes ≤ 18 * T + 4 * M + 50 := by
  have h1 := allRange_nodes (6 + 3 * T) 5
    (fun u => .eq (.and (.var (u + 1)) (.const (LOW E))) (.const 0))
    (fun _ _ => by simp [Fml.nodes, Term.nodes])
  have h2 := allRange_nodes M 3 (fun i => .eq (.var (7 + 3 * T + i)) (.const (2 * ex i)))
    (fun _ _ => by simp [Fml.nodes, Term.nodes])
  simp only [phi1F, Fml.nodes, Term.nodes]
  omega

theorem phi2_nodes (T E D Z : Nat) (H V : Nat → Nat → Bool) (init : List Nat) :
    (phi2F T E D Z H V init).nodes ≤ 46 * (T * T) + 80 * T + 10 * init.length + 200 := by
  rw [phi2F_eq]
  have h0 := orRange_nodes T 1 colT (fun _ _ => by simp [colT, Term.nodes])
  have h1 := allRange_nodes T 60 (tbF E D Z)
    (fun _ _ => by simp [tbF, spF, eqM, Fml.nodes, Term.nodes])
  have h2 := allRange_nodes T (T * 46 + 3) (prF E T H V) (fun t _ => by
    apply allRange_nodes T 45 (prF2 E H V t)
    intro s _
    simp only [prF2]
    repeat' split
    all_goals simp [trueF, eqM, Fml.nodes, Term.nodes])
  have h3 := allRange_nodes init.length 9 (iniF E D init)
    (fun _ _ => by simp [iniF, eqM, Fml.nodes, Term.nodes])
  simp only [phi2Alt, spF, eqM, Term.xor, Fml.nodes, Term.nodes]
  rw [Nat.mul_add, Nat.mul_add] at h2
  have : T * (T * 46) = 46 * (T * T) := by rw [Nat.mul_comm 46, Nat.mul_assoc]
  omega

/-! ### Variable indices and constants -/

theorem mkExp_lt (n m i : Nat) (hm : m ≤ 2 ^ n) (hi : i < m + 4) : mkExp n i < 2 ^ (2 * n + 2) := by
  have h1 := p_lt_two_pow_E n
  have h2 : 2 ^ n ≤ 4 ^ n := by rw [four_pow]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos n)
  have h3 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  unfold mkExp
  repeat' split
  all_goals omega

theorem phi1_ok (T M E : Nat) (ex : Nat → Nat) (Bv : Nat) (hB : 7 + 3 * T + M ≤ Bv)
    (hex : ∀ i, i < M → ex i < 2 ^ E) : (phi1F T M E ex).ok Bv (E + 1) := by
  simp only [phi1F, Fml.ok, Term.ok, allRange_ok, LOW_lt, Nat.two_pow_pos]
  refine ⟨⟨by omega, trivial⟩, fun u hu => ⟨⟨by omega, trivial⟩, trivial⟩, fun i hi => ⟨by omega, ?_⟩⟩
  have := hex i hi
  rw [Nat.pow_succ]; omega

theorem phi2_ok (T E M : Nat) (H V : Nat → Nat → Bool) (init : List Nat)
    (hM : init.length + 4 ≤ M) (hT : ∀ t ∈ init, t < T) :
    (phi2F T E (7 + 3 * T + M) (7 + 3 * T + M + M) H V init).ok
      (7 + 3 * T + M + M + 3 + 2 * T) (E + 1) := by
  rw [phi2F_eq]
  simp only [phi2Alt, spF, eqM, Term.xor, Fml.ok, Term.ok, allRange_ok, orRange_ok, colT, tbF,
    prF, prF2, iniF, ite_ok, LOW_lt, Nat.two_pow_pos, and_true, true_and]
  refine ⟨by omega, by omega, by omega, ⟨fun i hi => by omega, by omega⟩, fun t ht => by omega,
    fun t ht s hs => by omega, fun c hc => ?_⟩
  have hg : init.getD c 0 < T := by
    have : init.getD c 0 = init[c] := by simp [List.getD_eq_getElem?_getD, hc]
    rw [this]; exact hT _ (List.getElem_mem hc)
  omega

/-! ## The bounds for `reduce` -/

theorem reduce_E (I : TilingInst) : (reduce I).E = 2 * I.n + 2 := rfl

theorem reduce_log2_p (I : TilingInst) : Nat.log2 (reduce I).p ≤ 2 * I.n + 1 := by
  have h := (Nat.log2_lt (n := (reduce I).p) (k := 2 * I.n + 2)
    (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (Nat.two_pow_pos I.n)
      (Nat.le_add_left (2 ^ I.n) (4 ^ I.n))))).mpr (p_lt_two_pow_E I.n)
  omega

theorem reduce_phi1_ok (I : TilingInst) (hI : I.wf) :
    (reduce I).phi1.ok (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4) + 3 + 2 * I.T)
      ((reduce I).E + 1) :=
  phi1_ok _ _ _ _ _ (by omega) (fun i hi => mkExp_lt I.n I.init.length i hI.1 hi)

theorem reduce_phi2_ok (I : TilingInst) (hI : I.wf) :
    (reduce I).phi2.ok (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4) + 3 + 2 * I.T)
      ((reduce I).E + 1) :=
  phi2_ok _ _ _ _ _ _ (Nat.le_refl _) hI.2

/-- **Short constants.** Every constant in `phi1`/`phi2` is `< 2^(E+1)` (an `O(n)`-bit constant). -/
theorem reduce_consts (I : TilingInst) (hI : I.wf) :
    ∀ c ∈ (reduce I).phi1.consts ++ (reduce I).phi2.consts, c < 2 ^ ((reduce I).E + 1) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact Fml.ok_consts _ (reduce_phi1_ok I hI) c hc
  · exact Fml.ok_consts _ (reduce_phi2_ok I hI) c hc

theorem reduce_net_length (I : TilingInst) :
    (reduce I).net.length = 7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4) + 3 + 2 * I.T := by
  simp [reduce, netL]

/-- **Polynomial size** of the produced instance (in `T`, `|init|` and the unary
`n`), counting `log2 + 1` bits for every constant and every variable index. -/
theorem reduce_size (I : TilingInst) (hI : I.wf) :
    (reduce I).phi1.size + (reduce I).phi2.size + (reduce I).net.length ≤
      12000 * (I.T + I.init.length + I.n + 1) ^ 3 := by
  have s1 := Fml.size_le _ (reduce_phi1_ok I hI)
  have s2 := Fml.size_le _ (reduce_phi2_ok I hI)
  have n1 := phi1_nodes I.T (I.init.length + 4) (2 * I.n + 2) (mkExp I.n)
  have n2 := phi2_nodes I.T (2 * I.n + 2) (7 + 3 * I.T + (I.init.length + 4))
    (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4)) I.H I.V I.init
  rw [reduce_net_length]
  simp only [reduce] at s1 s2 ⊢
  generalize hK : I.T + I.init.length + I.n + 1 = K
  have hTK : I.T ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hTT : I.T * I.T ≤ K * K := Nat.mul_le_mul hTK hTK
  have hKK : K ≤ K * K := Nat.le_mul_of_pos_left K hK1
  generalize hS : 7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4) + 3 + 2 * I.T +
    (2 * I.n + 2 + 1) + 2 = S at s1 s2
  have hS23 : S ≤ 23 * K := by omega
  have hN : (phi1F I.T (I.init.length + 4) (2 * I.n + 2) (mkExp I.n)).nodes +
      (phi2F I.T (2 * I.n + 2) (7 + 3 * I.T + (I.init.length + 4))
        (7 + 3 * I.T + (I.init.length + 4) + (I.init.length + 4)) I.H I.V I.init).nodes ≤
      500 * (K * K) := by omega
  have hP := Nat.mul_le_mul hN hS23
  have hK3 : K ^ 3 = K * K * K := by simp [Nat.pow_succ]
  have hE : 500 * (K * K) * (23 * K) = 11500 * (K * K * K) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [Nat.add_mul] at hP
  rw [hK3]
  have : K ≤ K * K * K := Nat.le_trans hKK (Nat.le_mul_of_pos_right _ hK1)
  omega

end QFnnReach

#print axioms QFnnReach.reduction_correct_tab
#print axioms QFnnReach.reduce_size
#print axioms QFnnReach.reduce_consts
