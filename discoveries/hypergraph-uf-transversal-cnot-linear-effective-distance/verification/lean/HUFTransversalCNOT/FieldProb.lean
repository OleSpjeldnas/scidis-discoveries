namespace HUFTransversalCNOT

class LinearOrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : R, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_antisymm : ∀ a b : R, le a b → le b a → a = b
  le_total : ∀ a b : R, le a b ∨ le b a
  lt_iff : ∀ a b : R, lt a b ↔ le a b ∧ a ≠ b
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)
  zero_lt_one : lt zero one

section FieldLemmas
variable {R : Type} [F : LinearOrderedField R]

def fAdd (a b : R) : R := F.add a b
def fMul (a b : R) : R := F.mul a b
def fSub (a b : R) : R := F.add a (F.neg b)
def fDiv (a b : R) : R := F.mul a (F.inv b)

def natCast : Nat → R
  | 0 => F.zero
  | n + 1 => F.add (natCast n) F.one

def fPow (a : R) : Nat → R
  | 0 => F.one
  | n + 1 => F.mul (fPow a n) a

theorem add_zero (a : R) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem mul_one (a : R) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : R) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem mul_zero (a : R) : F.mul a F.zero = F.zero := by
  have h1 : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h2 : F.add (F.add (F.mul a F.zero) (F.mul a F.zero)) (F.neg (F.mul a F.zero))
      = F.add (F.mul a F.zero) (F.neg (F.mul a F.zero)) := congrArg (fun x => F.add x _) h1
  rw [F.add_assoc, F.add_neg, add_zero] at h2
  exact h2

theorem zero_mul (a : R) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

theorem add_le_add_right {a b : R} (c : R) (h : F.le a b) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans _ _ _ (add_le_add_right c h1) (F.add_le_add_left c d b h2)

theorem le_of_lt {a b : R} (h : F.lt a b) : F.le a b := (F.lt_iff a b).mp h |>.1
theorem ne_of_lt {a b : R} (h : F.lt a b) : a ≠ b := (F.lt_iff a b).mp h |>.2

theorem neg_le_neg {a b : R} (h : F.le a b) : F.le (F.neg b) (F.neg a) := by
  have h1 := F.add_le_add_left a b (F.neg a) h
  rw [F.add_comm (F.neg a) a, F.add_neg] at h1
  have h2 := add_le_add_right (F.neg b) h1
  rw [F.zero_add, F.add_assoc, F.add_neg, add_zero] at h2
  exact h2

theorem sub_nonneg_of_le {a b : R} (h : F.le a b) : F.le F.zero (fSub b a) := by
  have h1 := add_le_add_right (F.neg a) h
  rw [F.add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : F.le F.zero (fSub b a)) : F.le a b := by
  have h1 := add_le_add_right a h
  rw [F.zero_add] at h1
  unfold fSub at h1
  rw [F.add_assoc, F.add_comm (F.neg a) a, F.add_neg, add_zero] at h1
  exact h1

theorem mul_neg (a b : R) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h1 : F.add (F.mul a b) (F.mul a (F.neg b)) = F.zero := by
    rw [← F.left_distrib, F.add_neg, mul_zero]
  have h2 : F.add (F.neg (F.mul a b)) (F.add (F.mul a b) (F.mul a (F.neg b)))
      = F.add (F.neg (F.mul a b)) F.zero := congrArg (F.add _) h1
  rw [← F.add_assoc, F.add_comm (F.neg _) _, F.add_neg, F.zero_add, add_zero] at h2
  exact h2

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul c a) (F.mul c b) := by
  apply le_of_sub_nonneg
  have hsub : fSub (F.mul c b) (F.mul c a) = F.mul c (fSub b a) := by
    unfold fSub
    rw [F.left_distrib, mul_neg]
  rw [hsub]
  exact F.mul_nonneg c (fSub b a) hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul {a b c d : R} (h1 : F.le a b) (h2 : F.le c d)
    (hc : F.le F.zero c) (hb : F.le F.zero b) :
    F.le (F.mul a c) (F.mul b d) :=
  F.le_trans _ _ _ (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_left h2 hb)

theorem natCast_nonneg (n : Nat) : F.le F.zero (natCast (R := R) n) := by
  induction n with
  | zero => exact F.le_refl _
  | succ k ih =>
    simpa [natCast, F.zero_add] using add_le_add ih (le_of_lt F.zero_lt_one)

theorem natCast_add (m n : Nat) :
    natCast (R := R) (m + n) = F.add (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, natCast, ih, natCast, F.add_assoc]

theorem natCast_mul (m n : Nat) :
    natCast (R := R) (m * n) = F.mul (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCast_add, ih, natCast, F.left_distrib, mul_one]

theorem natCast_pow (m n : Nat) :
    natCast (R := R) (m ^ n) = fPow (natCast m) n := by
  induction n with
  | zero => simp [natCast, fPow, F.zero_add]
  | succ k ih =>
    rw [Nat.pow_succ, natCast_mul, ih, fPow]

theorem natCast_le_natCast {m n : Nat} (h : m ≤ n) :
    F.le (natCast (R := R) m) (natCast (R := R) n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [natCast_add]
  have := F.add_le_add_left F.zero (natCast k) (natCast m) (natCast_nonneg k)
  rwa [add_zero] at this

theorem natCast_pos {n : Nat} (h : 0 < n) : F.lt F.zero (natCast (R := R) n) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [F.lt_iff]
    refine ⟨natCast_nonneg (k + 1), ?_⟩
    intro heq
    have h1 : F.le F.one (natCast (R := R) (k + 1)) := by
      have := natCast_le_natCast (R := R) (Nat.succ_le_succ (Nat.zero_le k))
      simpa [natCast, F.zero_add] using this
    rw [← heq] at h1
    exact F.zero_ne_one (F.le_antisymm _ _ (le_of_lt F.zero_lt_one) h1)

theorem inv_pos {a : R} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  have hne : a ≠ F.zero := (ne_of_lt ha).symm
  have hmul : F.mul a (F.inv a) = F.one := F.mul_inv_cancel a hne
  rcases F.le_total F.zero (F.inv a) with hge | hle
  · rw [F.lt_iff]
    refine ⟨hge, ?_⟩
    intro h0
    rw [← h0, mul_zero] at hmul
    exact F.zero_ne_one hmul
  · exfalso
    have hneg : F.le F.zero (F.neg (F.inv a)) := by
      have := neg_le_neg hle
      have h0 : F.neg F.zero = F.zero := by
        have := F.add_neg (F.zero : R)
        rwa [F.zero_add] at this
      rwa [h0] at this
    have hprod := F.mul_nonneg a (F.neg (F.inv a)) (le_of_lt ha) hneg
    rw [mul_neg, hmul] at hprod
    have h1 := add_le_add_right F.one hprod
    rw [F.zero_add, F.add_comm (F.neg F.one) F.one, F.add_neg] at h1
    exact F.zero_ne_one (F.le_antisymm _ _ (le_of_lt F.zero_lt_one) h1)

theorem inv_inv_cancel {a : R} (ha : F.lt F.zero a) : F.inv (F.inv a) = a := by
  have hne1 : a ≠ F.zero := (ne_of_lt ha).symm
  have hne2 : F.inv a ≠ F.zero := (ne_of_lt (inv_pos ha)).symm
  have h1 := F.mul_inv_cancel (F.inv a) hne2
  have h2 := congrArg (F.mul a) h1
  rw [← F.mul_assoc, F.mul_inv_cancel a hne1, F.one_mul, mul_one] at h2
  exact h2

theorem fPow_nonneg {a : R} (ha : F.le F.zero a) (n : Nat) : F.le F.zero (fPow a n) := by
  induction n with
  | zero => exact le_of_lt F.zero_lt_one
  | succ k ih => exact F.mul_nonneg _ _ ih ha

theorem fPow_add (a : R) (m n : Nat) : fPow a (m + n) = F.mul (fPow a m) (fPow a n) := by
  induction n with
  | zero => simp [fPow, mul_one]
  | succ k ih => rw [Nat.add_succ, fPow, ih, fPow, F.mul_assoc]

theorem fPow_mul_base (a b : R) (n : Nat) : fPow (F.mul a b) n = F.mul (fPow a n) (fPow b n) := by
  induction n with
  | zero => simp [fPow, F.one_mul]
  | succ k ih =>
    rw [fPow, ih, fPow, fPow]
    rw [F.mul_assoc, F.mul_comm (fPow b k) (F.mul a b), F.mul_assoc a b (fPow b k)]
    rw [← F.mul_assoc (fPow a k) a _, F.mul_comm b (fPow b k)]

theorem fPow_pow (a : R) (m n : Nat) : fPow (fPow a m) n = fPow a (m * n) := by
  induction n with
  | zero => simp [fPow]
  | succ k ih => rw [Nat.mul_succ, fPow, ih, fPow_add]

theorem fPow_le_fPow_of_le_left {a b : R} (ha : F.le F.zero a) (hab : F.le a b) (n : Nat) :
    F.le (fPow a n) (fPow b n) := by
  have hb : F.le F.zero b := F.le_trans _ _ _ ha hab
  induction n with
  | zero => exact F.le_refl _
  | succ k ih => exact mul_le_mul ih hab ha (fPow_nonneg hb k)

theorem fPow_le_fPow_of_le_one {a : R} (ha0 : F.le F.zero a) (ha1 : F.le a F.one)
    {m n : Nat} (hmn : m ≤ n) : F.le (fPow a n) (fPow a m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [fPow_add]
  have hk : F.le (fPow a k) F.one := by
    have hpow := fPow_le_fPow_of_le_left ha0 ha1 k
    have h1 : ∀ j : Nat, fPow (F.one : R) j = F.one := by
      intro j
      induction j with
      | zero => rfl
      | succ j' ihj => rw [fPow, ihj, mul_one]
    rwa [h1 k] at hpow
  have := mul_le_mul_of_nonneg_left hk (fPow_nonneg ha0 m)
  rwa [mul_one] at this

def sumList {α : Type} (l : List α) (f : α → R) : R :=
  l.foldl (fun acc x => F.add acc (f x)) F.zero

theorem sumList_foldl_shift {α : Type} (l : List α) (f : α → R) (init : R) :
    l.foldl (fun acc x => F.add acc (f x)) init = F.add init (sumList l f) := by
  induction l generalizing init with
  | nil => simp [sumList, add_zero]
  | cons a t ih =>
    simp only [List.foldl, sumList]
    rw [ih (F.add init (f a)), ih (F.add F.zero (f a)), F.zero_add, F.add_assoc]

theorem sumList_nil {α : Type} (f : α → R) : sumList ([] : List α) f = F.zero := rfl

theorem sumList_cons {α : Type} (a : α) (t : List α) (f : α → R) :
    sumList (a :: t) f = F.add (f a) (sumList t f) := by
  simp only [sumList, List.foldl, F.zero_add]
  exact sumList_foldl_shift t f (f a)

theorem sumList_append {α : Type} (l₁ l₂ : List α) (f : α → R) :
    sumList (l₁ ++ l₂) f = F.add (sumList l₁ f) (sumList l₂ f) := by
  induction l₁ with
  | nil => simp [sumList_nil, F.zero_add]
  | cons a t ih => rw [List.cons_append, sumList_cons, sumList_cons, ih, F.add_assoc]

theorem sumList_nonneg {α : Type} (l : List α) (f : α → R) (hf : ∀ x ∈ l, F.le F.zero (f x)) :
    F.le F.zero (sumList l f) := by
  induction l with
  | nil => exact F.le_refl _
  | cons a t ih =>
    rw [sumList_cons]
    have h := add_le_add (hf a (by simp)) (ih (fun x hx => hf x (by simp [hx])))
    rwa [F.zero_add] at h

theorem sumList_le_sumList {α : Type} (l : List α) (f g : α → R)
    (h : ∀ x ∈ l, F.le (f x) (g x)) : F.le (sumList l f) (sumList l g) := by
  induction l with
  | nil => exact F.le_refl _
  | cons a t ih =>
    rw [sumList_cons, sumList_cons]
    exact add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem sumList_const {α : Type} (l : List α) (c : R) :
    sumList l (fun _ => c) = F.mul (natCast l.length) c := by
  induction l with
  | nil => simp [sumList_nil, natCast, zero_mul]
  | cons a t ih =>
    rw [sumList_cons, ih, List.length_cons, natCast, right_distrib, F.one_mul, F.add_comm]

theorem sumList_mul_left {α : Type} (l : List α) (c : R) (f : α → R) :
    sumList l (fun x => F.mul c (f x)) = F.mul c (sumList l f) := by
  induction l with
  | nil => simp [sumList_nil, mul_zero]
  | cons a t ih => rw [sumList_cons, sumList_cons, ih, F.left_distrib]

theorem sumList_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → R) :
    sumList l₁ (fun a => sumList l₂ (fun b => f a b))
      = sumList l₂ (fun b => sumList l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    rw [sumList_nil]
    induction l₂ with
    | nil => rfl
    | cons b t ih => rw [sumList_cons, sumList_nil, ← ih, F.zero_add]
  | cons a t ih =>
    rw [sumList_cons, ih]
    have hadd : ∀ (l : List β) (g₁ g₂ : β → R),
        sumList l (fun b => F.add (g₁ b) (g₂ b)) = F.add (sumList l g₁) (sumList l g₂) := by
      intro l g₁ g₂
      induction l with
      | nil => simp [sumList_nil, F.zero_add]
      | cons b tb ihb =>
        rw [sumList_cons, sumList_cons, sumList_cons, ihb]
        rw [F.add_assoc, ← F.add_assoc (g₂ b), F.add_comm (g₂ b) (sumList tb g₁),
            F.add_assoc, ← F.add_assoc]
    have hcons : (fun b => sumList (a :: t) (fun a => f a b))
        = (fun b => F.add (f a b) (sumList t (fun a => f a b))) :=
      funext (fun b => sumList_cons a t (fun a => f a b))
    rw [hcons, hadd]

theorem sumList_le_const {α : Type} (l : List α) (f : α → R) (c : R)
    (h : ∀ x ∈ l, F.le (f x) c) : F.le (sumList l f) (F.mul (natCast l.length) c) := by
  rw [← sumList_const l c]
  exact sumList_le_sumList l f (fun _ => c) h

theorem geom_series_bound {r : R} (hr0 : F.le F.zero r)
    (hrhalf : F.le (F.mul (natCast 2) r) F.one) (q₀ n : Nat) :
    F.le (sumList (List.range n) (fun j => fPow r (q₀ + j)))
         (F.mul (natCast 2) (fPow r q₀)) := by
  have hbase : F.le (sumList (List.range n) (fun j => fPow r j)) (natCast 2) := by
    induction n with
    | zero =>
      rw [List.range_zero, sumList_nil]
      exact natCast_nonneg 2
    | succ k ih =>
      have hsplit : sumList (List.range (k + 1)) (fun j => fPow r j)
          = F.add F.one (F.mul r (sumList (List.range k) (fun j => fPow r j))) := by
        have hr : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
          clear ih
          induction k with
          | zero => rfl
          | succ m ihm =>
            calc List.range (m + 1 + 1)
                = List.range (m + 1) ++ [m + 1] := List.range_succ
              _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ihm]
              _ = 0 :: ((List.range m).map (· + 1) ++ [m + 1]) := rfl
              _ = 0 :: (List.range m ++ [m]).map (· + 1) := by simp
              _ = 0 :: (List.range (m + 1)).map (· + 1) := by rw [List.range_succ]
        rw [hr, sumList_cons, fPow]
        congr 1
        clear hr ih
        induction (List.range k) with
        | nil => simp [sumList_nil, mul_zero]
        | cons a t iht =>
          rw [List.map_cons, sumList_cons, sumList_cons, iht, F.left_distrib, fPow, F.mul_comm]
      rw [hsplit]
      have h1 : F.le (F.mul r (sumList (List.range k) (fun j => fPow r j))) (F.mul r (natCast 2)) :=
        mul_le_mul_of_nonneg_left ih hr0
      have h2 : F.le (F.mul r (natCast 2)) F.one := by rwa [F.mul_comm]
      have h3 := F.add_le_add_left _ _ F.one (F.le_trans _ _ _ h1 h2)
      have htwo : F.add F.one F.one = natCast (R := R) 2 := by simp [natCast, F.zero_add]
      rwa [htwo] at h3
  have hfactor : sumList (List.range n) (fun j => fPow r (q₀ + j))
      = F.mul (fPow r q₀) (sumList (List.range n) (fun j => fPow r j)) := by
    rw [← sumList_mul_left]
    congr 1
    funext j
    exact fPow_add r q₀ j
  rw [hfactor, F.mul_comm (natCast 2) (fPow r q₀)]
  exact mul_le_mul_of_nonneg_left hbase (fPow_nonneg hr0 q₀)

structure FinProb (Ω : Type) (R : Type) [LinearOrderedField R] where
  support : List Ω
  weight : Ω → R
  weight_nonneg : ∀ ω ∈ support, LinearOrderedField.le LinearOrderedField.zero (weight ω)

def prob {Ω : Type} (μ : FinProb Ω R) (E : Ω → Prop) [DecidablePred E] : R :=
  sumList μ.support (fun ω => if E ω then μ.weight ω else F.zero)

theorem prob_nonneg {Ω : Type} (μ : FinProb Ω R) (E : Ω → Prop) [DecidablePred E] :
    F.le F.zero (prob μ E) := by
  apply sumList_nonneg
  intro ω hω
  split
  · exact μ.weight_nonneg ω hω
  · exact F.le_refl _

theorem prob_mono {Ω : Type} (μ : FinProb Ω R) (E₁ E₂ : Ω → Prop)
    [DecidablePred E₁] [DecidablePred E₂] (h : ∀ ω ∈ μ.support, E₁ ω → E₂ ω) :
    F.le (prob μ E₁) (prob μ E₂) := by
  apply sumList_le_sumList
  intro ω hω
  split
  · rename_i h1
    rw [ite_eq_left (h ω hω h1)]
    exact F.le_refl _
  · split
    · exact μ.weight_nonneg ω hω
    · exact F.le_refl _

theorem prob_union_bound {Ω ι : Type} (μ : FinProb Ω R) (idx : List ι)
    (E : Ω → Prop) [DecidablePred E]
    (A : ι → Ω → Prop) [∀ i, DecidablePred (A i)]
    (hcover : ∀ ω ∈ μ.support, E ω → ∃ i ∈ idx, A i ω) :
    F.le (prob μ E) (sumList idx (fun i => prob μ (A i))) := by
  unfold prob
  rw [sumList_swap]
  apply sumList_le_sumList
  intro ω hω
  split
  · rename_i hE
    obtain ⟨i, hi, hAi⟩ := hcover ω hω hE
    clear hcover hE
    induction idx with
    | nil => cases hi
    | cons a t ih =>
      rw [sumList_cons]
      rcases List.mem_cons.mp hi with rfl | ht
      · rw [ite_eq_left hAi]
        have hrest : F.le F.zero (sumList t (fun j => if A j ω then μ.weight ω else F.zero)) := by
          apply sumList_nonneg
          intro j _
          split
          · exact μ.weight_nonneg ω hω
          · exact F.le_refl _
        have := F.add_le_add_left _ _ (μ.weight ω) hrest
        rwa [add_zero] at this
      · have hhead : F.le F.zero (if A a ω then μ.weight ω else F.zero) := by
          split
          · exact μ.weight_nonneg ω hω
          · exact F.le_refl _
        have := add_le_add hhead (ih ht)
        rwa [F.zero_add] at this
  · apply sumList_nonneg
    intro i _
    split
    · exact μ.weight_nonneg ω hω
    · exact F.le_refl _

structure CircuitFaultMap (L E : Nat) where
  phi : Fin L → List (Fin E)
  K : Nat
  M : Nat
  K_pos : 0 < K
  M_pos : 0 < M
  phi_card_le : ∀ ℓ : Fin L, (phi ℓ).length ≤ K
  preimage_card_le : ∀ e : Fin E,
    ((List.finRange L).filter (fun ℓ => (phi ℓ).contains e)).length ≤ M

def preimage {L E : Nat} (cm : CircuitFaultMap L E) (e : Fin E) : List (Fin L) :=
  (List.finRange L).filter (fun ℓ => (cm.phi ℓ).contains e)

def inducedEdge {L E : Nat} (cm : CircuitFaultMap L E) (F : Fin L → Bool) (e : Fin E) : Bool :=
  (List.finRange L).any (fun ℓ => F ℓ && (cm.phi ℓ).contains e)

def choiceLists {L E : Nat} (cm : CircuitFaultMap L E) : List (Fin E) → List (List (Fin L))
  | [] => [[]]
  | e :: rest =>
    (preimage cm e).flatMap (fun ℓ => (choiceLists cm rest).map (fun s => ℓ :: s))

theorem choiceLists_length_le {L E : Nat} (cm : CircuitFaultMap L E) (R : List (Fin E)) :
    (choiceLists cm R).length ≤ cm.M ^ R.length := by
  induction R with
  | nil => simp [choiceLists]
  | cons e rest ih =>
    simp only [choiceLists, List.length_cons, Nat.pow_succ, Nat.mul_comm _ cm.M]
    have hflat : ∀ (xs : List (Fin L)) (ys : List (List (Fin L))),
        (xs.flatMap (fun ℓ => ys.map (fun s => ℓ :: s))).length = xs.length * ys.length := by
      intro xs ys
      induction xs with
      | nil => simp
      | cons x xt ihx =>
        simp [List.flatMap_cons, ihx, Nat.succ_mul, Nat.add_comm]
    rw [hflat]
    exact Nat.mul_le_mul (cm.preimage_card_le e) ih

theorem mem_choiceLists_cover {L E : Nat} (cm : CircuitFaultMap L E)
    (F : Fin L → Bool) (R : List (Fin E))
    (h : ∀ e ∈ R, inducedEdge cm F e = true) :
    ∃ s ∈ choiceLists cm R, ∀ ℓ ∈ s, F ℓ = true := by
  induction R with
  | nil => exact ⟨[], by simp [choiceLists], fun _ h => by cases h⟩
  | cons e rest ih =>
    have he := h e (by simp)
    simp only [inducedEdge, List.any_eq_true, Bool.and_eq_true] at he
    obtain ⟨ℓ, hℓ_range, hFℓ, hcont⟩ := he
    have hℓ_pre : ℓ ∈ preimage cm e := by
      simp [preimage, hℓ_range, List.contains_iff_mem.mp hcont]
    obtain ⟨s, hs_mem, hs_F⟩ := ih (fun e' he' => h e' (by simp [he']))
    refine ⟨ℓ :: s, ?_, ?_⟩
    · simp only [choiceLists, List.mem_flatMap, List.mem_map]
      exact ⟨ℓ, hℓ_pre, s, hs_mem, rfl⟩
    · intro ℓ' hℓ'
      rcases List.mem_cons.mp hℓ' with rfl | hmem
      · exact hFℓ
      · exact hs_F ℓ' hmem

theorem mem_choiceLists_hits {L E : Nat} (cm : CircuitFaultMap L E)
    (R : List (Fin E)) (s : List (Fin L)) (hs : s ∈ choiceLists cm R) :
    ∀ e ∈ R, ∃ ℓ ∈ s, (cm.phi ℓ).contains e = true := by
  induction R generalizing s with
  | nil => intro e he; cases he
  | cons e rest ih =>
    simp only [choiceLists, List.mem_flatMap, List.mem_map] at hs
    obtain ⟨ℓ, hℓ_pre, s', hs', rfl⟩ := hs
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | hmem
    · simp only [preimage, List.mem_filter] at hℓ_pre
      exact ⟨ℓ, by simp, hℓ_pre.2⟩
    · obtain ⟨ℓ', hℓ's', hcont⟩ := ih s' hs' e' hmem
      exact ⟨ℓ', by simp [hℓ's'], hcont⟩

def dedupFin {L : Nat} : List (Fin L) → List (Fin L)
  | [] => []
  | x :: xs => if xs.contains x then dedupFin xs else x :: dedupFin xs

theorem mem_dedupFin {L : Nat} (xs : List (Fin L)) (x : Fin L) :
    x ∈ dedupFin xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupFin]
  | cons a t ih =>
    simp only [dedupFin]
    split
    · rename_i hcont
      rw [ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem a hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | ht
        · exact List.contains_iff_mem.mp hcont
        · exact ht
    · simp [ih]

theorem nodup_dedupFin {L : Nat} (xs : List (Fin L)) : (dedupFin xs).Nodup := by
  induction xs with
  | nil => simp [dedupFin]
  | cons a t ih =>
    simp only [dedupFin]
    split
    · exact ih
    · rename_i hnot
      rw [List.nodup_cons]
      refine ⟨?_, ih⟩
      intro ha
      rw [mem_dedupFin] at ha
      exact hnot (List.contains_iff_mem.mpr ha)

theorem length_subset_le {α : Type} [DecidableEq α] (l₁ l₂ : List α)
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (by simp)
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have := ih (l₂.erase a) hnd.2 hsub'
    simp only [List.length_cons]
    omega

theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (K : Nat)
    (hf : ∀ x ∈ l, (f x).length ≤ K) : (l.flatMap f).length ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have ha := hf a (by simp)
    have ht := ih (fun x hx => hf x (by simp [hx]))
    omega

theorem circuit_to_hypergraph_local_stochastic {Ω : Type} {L E : Nat} (cm : CircuitFaultMap L E)
    (μ : FinProb Ω R) (locFault : Ω → Fin L → Bool) (p : R)
    (hp0 : F.le F.zero p) (hp1 : F.le p F.one)
    (hloc : ∀ S : List (Fin L), S.Nodup →
      F.le (prob μ (fun ω => ∀ ℓ ∈ S, locFault ω ℓ = true)) (fPow p S.length))
    (R_edges : List (Fin E)) (hR_nd : R_edges.Nodup) :
    F.le (prob μ (fun ω => ∀ e ∈ R_edges, inducedEdge cm (locFault ω) e = true))
         (F.mul (fPow (natCast cm.M) R_edges.length)
                (fPow p ((R_edges.length + cm.K - 1) / cm.K))) := by
  have hcov : ∀ ω ∈ μ.support,
      (∀ e ∈ R_edges, inducedEdge cm (locFault ω) e = true) →
      ∃ s ∈ choiceLists cm R_edges, ∀ ℓ ∈ dedupFin s, locFault ω ℓ = true := by
    intro ω _ hω
    obtain ⟨s, hs, hF⟩ := mem_choiceLists_cover cm (locFault ω) R_edges hω
    refine ⟨s, hs, fun ℓ hℓ => hF ℓ ((mem_dedupFin s ℓ).mp hℓ)⟩
  have hunion := prob_union_bound μ (choiceLists cm R_edges)
    (fun ω => ∀ e ∈ R_edges, inducedEdge cm (locFault ω) e = true)
    (fun s ω => ∀ ℓ ∈ dedupFin s, locFault ω ℓ = true) hcov
  refine F.le_trans _ _ _ hunion ?_
  have hterm : ∀ s ∈ choiceLists cm R_edges,
      F.le (prob μ (fun ω => ∀ ℓ ∈ dedupFin s, locFault ω ℓ = true))
           (fPow p ((R_edges.length + cm.K - 1) / cm.K)) := by
    intro s hs
    have hloc_s := hloc (dedupFin s) (nodup_dedupFin s)
    refine F.le_trans _ _ _ hloc_s ?_
    apply fPow_le_fPow_of_le_one hp0 hp1
    have hhits := mem_choiceLists_hits cm R_edges s hs
    have hsub : ∀ e ∈ R_edges, e ∈ (dedupFin s).flatMap cm.phi := by
      intro e he
      obtain ⟨ℓ, hℓs, hcont⟩ := hhits e he
      rw [List.mem_flatMap]
      exact ⟨ℓ, (mem_dedupFin s ℓ).mpr hℓs, List.contains_iff_mem.mp hcont⟩
    have hlen1 := length_subset_le R_edges ((dedupFin s).flatMap cm.phi) hR_nd hsub
    have hlen2 := flatMap_length_le (dedupFin s) cm.phi cm.K (fun ℓ _ => cm.phi_card_le ℓ)
    have hle : R_edges.length ≤ (dedupFin s).length * cm.K := Nat.le_trans hlen1 hlen2
    have hKpos := cm.K_pos
    have hlt : (R_edges.length + cm.K - 1) / cm.K < (dedupFin s).length + 1 := by
      rw [Nat.div_lt_iff_lt_mul hKpos, Nat.succ_mul]
      omega
    omega
  have hsum := sumList_le_const (choiceLists cm R_edges) _ _ hterm
  refine F.le_trans _ _ _ hsum ?_
  have hlen_le : F.le (natCast (R := R) (choiceLists cm R_edges).length)
      (fPow (natCast cm.M) R_edges.length) := by
    rw [← natCast_pow]
    exact natCast_le_natCast (choiceLists_length_le cm R_edges)
  exact mul_le_mul_of_nonneg_right hlen_le (fPow_nonneg hp0 _)

end FieldLemmas
end HUFTransversalCNOT
