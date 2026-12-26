namespace UFEffectiveDistance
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
private theorem add_zero (a : R) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]
private theorem mul_one (a : R) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]
private theorem right_distrib (a b c : R) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
private theorem mul_zero (a : R) : F.mul a F.zero = F.zero := by
  have h1 : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h2 : F.add (F.add (F.mul a F.zero) (F.mul a F.zero)) (F.neg (F.mul a F.zero))
      = F.add (F.mul a F.zero) (F.neg (F.mul a F.zero)) := congrArg (fun x => F.add x _) h1
  rw [F.add_assoc, F.add_neg, add_zero] at h2
  exact h2
private theorem zero_mul (a : R) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]
private theorem add_le_add_right {a b : R} (c : R) (h : F.le a b) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h
private theorem add_le_add {a b c d : R} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans _ _ _ (add_le_add_right c h1) (F.add_le_add_left c d b h2)
private theorem le_of_lt {a b : R} (h : F.lt a b) : F.le a b := (F.lt_iff a b).mp h |>.1
private theorem ne_of_lt {a b : R} (h : F.lt a b) : a ≠ b := (F.lt_iff a b).mp h |>.2
private theorem neg_le_neg {a b : R} (h : F.le a b) : F.le (F.neg b) (F.neg a) := by
  have h1 := F.add_le_add_left a b (F.neg a) h
  rw [F.add_comm (F.neg a) a, F.add_neg] at h1
  have h2 := add_le_add_right (F.neg b) h1
  rw [F.zero_add, F.add_assoc, F.add_neg, add_zero] at h2
  exact h2
private theorem sub_nonneg_of_le {a b : R} (h : F.le a b) : F.le F.zero (fSub b a) := by
  have h1 := add_le_add_right (F.neg a) h
  rw [F.add_neg] at h1
  exact h1
private theorem le_of_sub_nonneg {a b : R} (h : F.le F.zero (fSub b a)) : F.le a b := by
  have h1 := add_le_add_right a h
  rw [F.zero_add] at h1
  unfold fSub at h1
  rw [F.add_assoc, F.add_comm (F.neg a) a, F.add_neg, add_zero] at h1
  exact h1
private theorem mul_neg (a b : R) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h1 : F.add (F.mul a b) (F.mul a (F.neg b)) = F.zero := by
    rw [← F.left_distrib, F.add_neg, mul_zero]
  have h2 : F.add (F.neg (F.mul a b)) (F.add (F.mul a b) (F.mul a (F.neg b)))
      = F.add (F.neg (F.mul a b)) F.zero := congrArg (F.add _) h1
  rw [← F.add_assoc, F.add_comm (F.neg _) _, F.add_neg, F.zero_add, add_zero] at h2
  exact h2
private theorem mul_le_mul_of_nonneg_left {a b c : R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul c a) (F.mul c b) := by
  apply le_of_sub_nonneg
  have hsub : fSub (F.mul c b) (F.mul c a) = F.mul c (fSub b a) := by
    unfold fSub
    rw [F.left_distrib, mul_neg]
  rw [hsub]
  exact F.mul_nonneg c (fSub b a) hc (sub_nonneg_of_le h)
private theorem mul_le_mul_of_nonneg_right {a b c : R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc
private theorem mul_le_mul {a b c d : R} (h1 : F.le a b) (h2 : F.le c d)
    (hc : F.le F.zero c) (hb : F.le F.zero b) :
    F.le (F.mul a c) (F.mul b d) :=
  F.le_trans _ _ _ (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_left h2 hb)
private theorem natCast_nonneg (n : Nat) : F.le F.zero (natCast (R := R) n) := by
  induction n with
  | zero => exact F.le_refl _
  | succ k ih =>
    simpa [natCast, F.zero_add] using add_le_add ih (le_of_lt F.zero_lt_one)
private theorem natCast_add (m n : Nat) :
    natCast (R := R) (m + n) = F.add (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, natCast, ih, natCast, F.add_assoc]
private theorem natCast_mul (m n : Nat) :
    natCast (R := R) (m * n) = F.mul (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCast_add, ih, natCast, F.left_distrib, mul_one]
private theorem natCast_pow (m n : Nat) :
    natCast (R := R) (m ^ n) = fPow (natCast m) n := by
  induction n with
  | zero => simp [natCast, fPow, F.zero_add]
  | succ k ih =>
    rw [Nat.pow_succ, natCast_mul, ih, fPow]
private theorem natCast_le_natCast {m n : Nat} (h : m ≤ n) :
    F.le (natCast (R := R) m) (natCast (R := R) n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [natCast_add]
  have := F.add_le_add_left F.zero (natCast k) (natCast m) (natCast_nonneg k)
  rwa [add_zero] at this
private theorem natCast_pos {n : Nat} (h : 0 < n) : F.lt F.zero (natCast (R := R) n) := by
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
private theorem inv_pos {a : R} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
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
private theorem fPow_nonneg {a : R} (ha : F.le F.zero a) (n : Nat) : F.le F.zero (fPow a n) := by
  induction n with
  | zero => exact le_of_lt F.zero_lt_one
  | succ k ih => exact F.mul_nonneg _ _ ih ha
private theorem fPow_add (a : R) (m n : Nat) : fPow a (m + n) = F.mul (fPow a m) (fPow a n) := by
  induction n with
  | zero => simp [fPow, mul_one]
  | succ k ih => rw [Nat.add_succ, fPow, ih, fPow, F.mul_assoc]
private theorem fPow_mul_base (a b : R) (n : Nat) : fPow (F.mul a b) n = F.mul (fPow a n) (fPow b n) := by
  induction n with
  | zero => simp [fPow, F.one_mul]
  | succ k ih =>
    rw [fPow, ih, fPow, fPow]
    rw [F.mul_assoc, F.mul_comm (fPow b k) (F.mul a b), F.mul_assoc a b (fPow b k)]
    rw [← F.mul_assoc (fPow a k) a _, F.mul_comm b (fPow b k)]
private theorem fPow_pow (a : R) (m n : Nat) : fPow (fPow a m) n = fPow a (m * n) := by
  induction n with
  | zero => simp [fPow]
  | succ k ih => rw [Nat.mul_succ, fPow, ih, fPow_add]
private theorem fPow_le_fPow_of_le_left {a b : R} (ha : F.le F.zero a) (hab : F.le a b) (n : Nat) :
    F.le (fPow a n) (fPow b n) := by
  have hb : F.le F.zero b := F.le_trans _ _ _ ha hab
  induction n with
  | zero => exact F.le_refl _
  | succ k ih => exact mul_le_mul ih hab ha (fPow_nonneg hb k)
private theorem fPow_le_fPow_of_le_one {a : R} (ha0 : F.le F.zero a) (ha1 : F.le a F.one)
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
private theorem sumList_foldl_shift {α : Type} (l : List α) (f : α → R) (init : R) :
    l.foldl (fun acc x => F.add acc (f x)) init = F.add init (sumList l f) := by
  induction l generalizing init with
  | nil => simp [sumList, add_zero]
  | cons a t ih =>
    simp only [List.foldl, sumList]
    rw [ih (F.add init (f a)), ih (F.add F.zero (f a)), F.zero_add, F.add_assoc]
private theorem sumList_nil {α : Type} (f : α → R) : sumList ([] : List α) f = F.zero := rfl
private theorem sumList_cons {α : Type} (a : α) (t : List α) (f : α → R) :
    sumList (a :: t) f = F.add (f a) (sumList t f) := by
  simp only [sumList, List.foldl, F.zero_add]
  exact sumList_foldl_shift t f (f a)
private theorem sumList_append {α : Type} (l₁ l₂ : List α) (f : α → R) :
    sumList (l₁ ++ l₂) f = F.add (sumList l₁ f) (sumList l₂ f) := by
  induction l₁ with
  | nil => simp [sumList_nil, F.zero_add]
  | cons a t ih => rw [List.cons_append, sumList_cons, sumList_cons, ih, F.add_assoc]
private theorem sumList_nonneg {α : Type} (l : List α) (f : α → R) (hf : ∀ x ∈ l, F.le F.zero (f x)) :
    F.le F.zero (sumList l f) := by
  induction l with
  | nil => exact F.le_refl _
  | cons a t ih =>
    rw [sumList_cons]
    have h := add_le_add (hf a (by simp)) (ih (fun x hx => hf x (by simp [hx])))
    rwa [F.zero_add] at h
private theorem sumList_le_sumList {α : Type} (l : List α) (f g : α → R)
    (h : ∀ x ∈ l, F.le (f x) (g x)) : F.le (sumList l f) (sumList l g) := by
  induction l with
  | nil => exact F.le_refl _
  | cons a t ih =>
    rw [sumList_cons, sumList_cons]
    exact add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))
private theorem sumList_const {α : Type} (l : List α) (c : R) :
    sumList l (fun _ => c) = F.mul (natCast l.length) c := by
  induction l with
  | nil => simp [sumList_nil, natCast, zero_mul]
  | cons a t ih =>
    rw [sumList_cons, ih, List.length_cons, natCast, right_distrib, F.one_mul, F.add_comm]
private theorem sumList_mul_left {α : Type} (l : List α) (c : R) (f : α → R) :
    sumList l (fun x => F.mul c (f x)) = F.mul c (sumList l f) := by
  induction l with
  | nil => simp [sumList_nil, mul_zero]
  | cons a t ih => rw [sumList_cons, sumList_cons, ih, F.left_distrib]
private theorem sumList_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → R) :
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
private theorem sumList_le_const {α : Type} (l : List α) (f : α → R) (c : R)
    (h : ∀ x ∈ l, F.le (f x) c) : F.le (sumList l f) (F.mul (natCast l.length) c) := by
  rw [← sumList_const l c]
  exact sumList_le_sumList l f (fun _ => c) h
private theorem geom_series_bound {r : R} (hr0 : F.le F.zero r)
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
      have h2 : F.le (F.mul r (natCast 2)) F.one := by
        rwa [F.mul_comm]
      have h3 := F.add_le_add_left _ _ F.one (F.le_trans _ _ _ h1 h2)
      have htwo : F.add F.one F.one = natCast (R := R) 2 := by
        simp [natCast, F.zero_add]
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
private theorem prob_nonneg {Ω : Type} (μ : FinProb Ω R) (E : Ω → Prop) [DecidablePred E] :
    F.le F.zero (prob μ E) := by
  apply sumList_nonneg
  intro ω hω
  split
  · exact μ.weight_nonneg ω hω
  · exact F.le_refl _
private theorem prob_mono {Ω : Type} (μ : FinProb Ω R) (E₁ E₂ : Ω → Prop)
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
private theorem prob_union_bound {Ω ι : Type} (μ : FinProb Ω R) (idx : List ι)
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
private theorem choiceLists_length_le {L E : Nat} (cm : CircuitFaultMap L E) (R : List (Fin E)) :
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
private theorem mem_choiceLists_cover {L E : Nat} (cm : CircuitFaultMap L E)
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
private theorem mem_choiceLists_hits {L E : Nat} (cm : CircuitFaultMap L E)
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
private theorem mem_dedupFin {L : Nat} (xs : List (Fin L)) (x : Fin L) :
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
private theorem nodup_dedupFin {L : Nat} (xs : List (Fin L)) : (dedupFin xs).Nodup := by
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
private theorem length_subset_le {α : Type} [DecidableEq α] (l₁ l₂ : List α)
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
private theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (K : Nat)
    (hf : ∀ x ∈ l, (f x).length ≤ K) : (l.flatMap f).length ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have ha := hf a (by simp)
    have ht := ih (fun x hx => hf x (by simp [hx]))
    omega
/-- **Lemma 1 (Circuit-to-Detector-Graph Local Stochastic Reduction)**:
    If circuit faults `F` are local stochastic with parameter `p ∈ [0, 1]`,
    then the induced edge-error set `N` on the detector graph satisfies
    `P[N ⊇ R] ≤ M^|R| * p^(⌈|R|/K⌉)` for every nodup edge set `R`. -/
theorem circuit_to_graph_local_stochastic {Ω : Type} {L E : Nat} (cm : CircuitFaultMap L E)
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
end UFEffectiveDistance
namespace UFEffectiveDistance
structure FinGraph (n E : Nat) where
  ep : Fin E → Fin n × Fin n
  ep_ne : ∀ e : Fin E, (ep e).1 ≠ (ep e).2
def uEp {n E : Nat} (G : FinGraph n E) (e : Fin E) : Fin n := (G.ep e).1
def vEp {n E : Nat} (G : FinGraph n E) (e : Fin E) : Fin n := (G.ep e).2
def incEdges {n E : Nat} (G : FinGraph n E) (v : Fin n) : List (Fin E) :=
  (List.finRange E).filter (fun e => uEp G e == v || vEp G e == v)
def cardV {n : Nat} (U : Fin n → Bool) : Nat :=
  (List.finRange n).countP U
def cardE {E : Nat} (S : Fin E → Bool) : Nat :=
  (List.finRange E).countP S
def degE {n E : Nat} (G : FinGraph n E) (S : Fin E → Bool) (v : Fin n) : Nat :=
  (List.finRange E).countP (fun e => S e && (uEp G e == v || vEp G e == v))
def syndrome {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (N : Fin E → Bool) (v : Fin n) : Bool :=
  !B v && (degE G N v % 2 == 1)
def errIncident {n E : Nat} (G : FinGraph n E) (N : Fin E → Bool) (U : Fin n → Bool) (e : Fin E) : Bool :=
  N e && (U (uEp G e) || U (vEp G e))
def nonErr {E : Nat} (N : Fin E → Bool) (S : Fin E → Bool) (e : Fin E) : Bool :=
  S e && !N e
def isWalk {n E : Nat} (G : FinGraph n E) (Eset : Fin E → Bool) :
    Fin n → Fin n → List (Fin E) → Prop
  | a, b, [] => a = b
  | a, b, e :: rest =>
      Eset e = true ∧
      ((uEp G e = a ∧ isWalk G Eset (vEp G e) b rest) ∨
       (vEp G e = a ∧ isWalk G Eset (uEp G e) b rest))
private theorem isWalk_append {n E : Nat} (G : FinGraph n E) (Eset : Fin E → Bool)
    {a b c : Fin n} {w₁ w₂ : List (Fin E)}
    (h1 : isWalk G Eset a b w₁) (h2 : isWalk G Eset b c w₂) :
    isWalk G Eset a c (w₁ ++ w₂) := by
  induction w₁ generalizing a with
  | nil => cases h1; exact h2
  | cons e rest ih =>
    rcases h1 with ⟨he, ⟨hu, hw⟩ | ⟨hv, hw⟩⟩
    · exact ⟨he, Or.inl ⟨hu, ih hw⟩⟩
    · exact ⟨he, Or.inr ⟨hv, ih hw⟩⟩
private theorem isWalk_reverse {n E : Nat} (G : FinGraph n E) (Eset : Fin E → Bool)
    {a b : Fin n} {w : List (Fin E)} (h : isWalk G Eset a b w) :
    isWalk G Eset b a w.reverse := by
  induction w generalizing a with
  | nil => cases h; exact rfl
  | cons e rest ih =>
    rw [List.reverse_cons]
    rcases h with ⟨he, ⟨hu, hw⟩ | ⟨hv, hw⟩⟩
    · exact isWalk_append G Eset (ih hw) ⟨he, Or.inr ⟨rfl, hu⟩⟩
    · exact isWalk_append G Eset (ih hw) ⟨he, Or.inl ⟨rfl, hv⟩⟩
private theorem isWalk_mono {n E : Nat} (G : FinGraph n E) {E₁ E₂ : Fin E → Bool}
    (hsub : ∀ e, E₁ e = true → E₂ e = true) {a b : Fin n} {w : List (Fin E)}
    (hw : isWalk G E₁ a b w) : isWalk G E₂ a b w := by
  induction w generalizing a with
  | nil => exact hw
  | cons e rest ih =>
    rcases hw with ⟨he, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
    · exact ⟨hsub e he, Or.inl ⟨hu, ih hr⟩⟩
    · exact ⟨hsub e he, Or.inr ⟨hv, ih hr⟩⟩
private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl]
    rw [ih (init + f a), ih (0 + f a)]
    omega
private theorem foldl_add_cons {α : Type} (a : α) (t : List α) (f : α → Nat) :
    (a :: t).foldl (fun acc x => acc + f x) 0 = f a + t.foldl (fun acc x => acc + f x) 0 := by
  simp only [List.foldl, Nat.zero_add]
  exact foldl_add_shift t f (f a)
private theorem foldl_add_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    (l₁ ++ l₂).foldl (fun acc x => acc + f x) 0
      = l₁.foldl (fun acc x => acc + f x) 0 + l₂.foldl (fun acc x => acc + f x) 0 := by
  induction l₁ with
  | nil => simp
  | cons a t ih => rw [List.cons_append, foldl_add_cons, foldl_add_cons, ih]; omega
private theorem foldl_add_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    l.foldl (fun acc x => acc + f x) 0 ≤ l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [foldl_add_cons, foldl_add_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    omega
private theorem foldl_add_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    l₁.foldl (fun acc a => acc + l₂.foldl (fun acc' b => acc' + f a b) 0) 0
      = l₂.foldl (fun acc b => acc + l₁.foldl (fun acc' a => acc' + f a b) 0) 0 := by
  induction l₁ with
  | nil =>
    simp only [List.foldl]
    induction l₂ with
    | nil => rfl
    | cons b t ih => rw [foldl_add_cons, ← ih]
  | cons a t ih =>
    rw [foldl_add_cons, ih]
    have hadd : ∀ (l : List β) (g₁ g₂ : β → Nat),
        l.foldl (fun acc b => acc + (g₁ b + g₂ b)) 0
          = l.foldl (fun acc b => acc + g₁ b) 0 + l.foldl (fun acc b => acc + g₂ b) 0 := by
      intro l g₁ g₂
      induction l with
      | nil => simp
      | cons b tb ihb => rw [foldl_add_cons, foldl_add_cons, foldl_add_cons, ihb]; omega
    have hstep : l₂.foldl (fun acc b => acc + (a :: t).foldl (fun acc' x => acc' + f x b) 0) 0
        = l₂.foldl (fun acc b => acc + (f a b + t.foldl (fun acc' x => acc' + f x b) 0)) 0 := by
      apply congrArg (fun g => l₂.foldl g 0)
      funext acc b
      rw [foldl_add_cons]
    rw [hstep, hadd]
private theorem countP_eq_foldl {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = l.foldl (fun acc x => acc + if p x then 1 else 0) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, foldl_add_cons, ih]
    cases p a <;> simp <;> omega
structure UFTrace {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (N : Fin E → Bool) where
  comp : Nat → Fin n → Fin n → Bool
  comp_zero : ∀ x y, comp 0 x y = (x == y)
  comp_refl : ∀ t x, comp t x x = true
  comp_symm : ∀ t x y, comp t x y = comp t y x
  comp_trans : ∀ t x y z, comp t x y = true → comp t y z = true → comp t x z = true
  comp_mono : ∀ t x y, comp t x y = true → comp (t + 1) x y = true
  g : Nat → Fin E → Nat
  g_zero : ∀ e, g 0 e = 0
  F : Nat → Fin E → Bool
  F_zero : ∀ e, F 0 e = false
  F_mono : ∀ t e, F t e = true → F (t + 1) e = true
  F_full : ∀ t e, F t e = true → g t e = 2
  full_merged : ∀ t e, g t e = 2 → comp t (uEp G e) (vEp G e) = true
  F_in_comp : ∀ t e, F t e = true → comp t (uEp G e) (vEp G e) = true
  T : Nat
def ufActive {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t : Nat) (v : Fin n) : Bool :=
  (List.finRange n).all (fun w => !tr.comp t v w || !B w) &&
  (cardV (fun w => tr.comp t v w && syndrome G B N w) % 2 == 1)
def ufDeltaG {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t : Nat) (e : Fin E) : Nat :=
  if tr.comp t (uEp G e) (vEp G e) then 0
  else (if ufActive tr t (uEp G e) then 1 else 0) +
       (if ufActive tr t (vEp G e) then 1 else 0)
def ufValidTrace {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) : Prop :=
  (∀ t e, tr.g (t + 1) e = min 2 (tr.g t e + ufDeltaG tr t e)) ∧
  (∀ v, ufActive tr tr.T v = false)
def hStep {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t' : Nat) (v : Fin n) : Nat :=
  (List.finRange E).countP (fun e =>
    N e && (uEp G e == v || vEp G e == v) &&
    ufActive tr t' v && !tr.comp t' (uEp G e) (vEp G e))
def hCredit {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t : Nat) (v : Fin n) : Nat :=
  (List.range t).foldl (fun acc t' => acc + hStep tr t' v) 0
def HCredit {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t : Nat) (U : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun acc v => acc + if U v then hCredit tr t v else 0) 0
private theorem HCredit_additive {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t : Nat) (U₁ U₂ : Fin n → Bool)
    (hdisj : ∀ v, !(U₁ v && U₂ v) = true) :
    HCredit tr t (fun v => U₁ v || U₂ v) = HCredit tr t U₁ + HCredit tr t U₂ := by
  unfold HCredit
  have hgen : ∀ (l : List (Fin n)),
      l.foldl (fun acc v => acc + if (U₁ v || U₂ v) then hCredit tr t v else 0) 0
        = l.foldl (fun acc v => acc + if U₁ v then hCredit tr t v else 0) 0 +
          l.foldl (fun acc v => acc + if U₂ v then hCredit tr t v else 0) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a tail ih =>
      rw [foldl_add_cons, foldl_add_cons, foldl_add_cons, ih]
      have hd := hdisj a
      cases h1 : U₁ a <;> cases h2 : U₂ a <;> simp_all <;> omega
  exact hgen (List.finRange n)
private theorem hCredit_mono {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (v : Fin n) :
    hCredit tr t₁ v ≤ hCredit tr t₂ v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  unfold hCredit
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, List.range_succ, foldl_add_append, foldl_add_cons]
    omega
private theorem HCredit_mono {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (U : Fin n → Bool) :
    HCredit tr t₁ U ≤ HCredit tr t₂ U := by
  unfold HCredit
  apply foldl_add_le
  intro v _
  cases U v
  · exact Nat.le_refl 0
  · exact hCredit_mono tr hle v
private theorem hCredit_coverage_inc {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t' : Nat) (v : Fin n) (e : Fin E)
    (heN : N e = true) (hinc : uEp G e = v ∨ vEp G e = v)
    (hact : ufActive tr t' v = true) (hcross : tr.comp t' (uEp G e) (vEp G e) = false) :
    hCredit tr t' v + 1 ≤ hCredit tr (t' + 1) v := by
  unfold hCredit
  rw [List.range_succ, foldl_add_append, foldl_add_cons]
  simp only [List.foldl, Nat.add_zero]
  have hstep_pos : 1 ≤ hStep tr t' v := by
    unfold hStep
    rw [countP_eq_foldl]
    have hmem : e ∈ List.finRange E := List.mem_finRange e
    have hpred : (N e && (uEp G e == v || vEp G e == v) &&
        ufActive tr t' v && !tr.comp t' (uEp G e) (vEp G e)) = true := by
      rcases hinc with hu | hv
      · rw [heN, hact, hcross, hu]; simp
      · rw [heN, hact, hcross, hv]; simp
    clear hinc heN hact hcross
    generalize List.finRange E = l at hmem ⊢
    induction l with
    | nil => cases hmem
    | cons a tail ih =>
      rw [foldl_add_cons]
      rcases List.mem_cons.mp hmem with rfl | ht
      · rw [hpred]; simp
      · have := ih ht; omega
  omega
private theorem edge_growth_sum_le_three {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (hval : ufValidTrace tr) (t : Nat) (e : Fin E) :
    (List.range t).foldl (fun acc t' => acc + ufDeltaG tr t' e) 0 ≤
      if tr.g t e = 0 then 0 else if tr.g t e = 1 then 1 else 3 := by
  induction t with
  | zero => simp [tr.g_zero e]
  | succ k ih =>
    rw [List.range_succ, foldl_add_append, foldl_add_cons]
    simp only [List.foldl, Nat.add_zero]
    have hg_step := hval.1 k e
    have hdg_le : ufDeltaG tr k e ≤ 2 := by
      unfold ufDeltaG
      split
      · omega
      · split <;> split <;> omega
    by_cases hg2 : tr.g k e = 2
    · have hcomp : tr.comp k (uEp G e) (vEp G e) = true := tr.full_merged k e hg2
      have hdg0 : ufDeltaG tr k e = 0 := by simp [ufDeltaG, hcomp]
      rw [hg2] at ih hg_step
      rw [hdg0] at hg_step ⊢
      simp at ih hg_step ⊢
      rw [hg_step]
      simp
      omega
    · by_cases hg1 : tr.g k e = 1
      · rw [hg1] at ih hg_step
        simp at ih
        rw [hg_step]
        have hcases : ufDeltaG tr k e = 0 ∨ ufDeltaG tr k e = 1 ∨ ufDeltaG tr k e = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · rw [h0]; simp; omega
        · rw [h1]; simp; omega
        · rw [h2]; simp; omega
      · by_cases hg0 : tr.g k e = 0
        · rw [hg0] at ih hg_step
          simp at ih
          rw [hg_step]
          have hcases : ufDeltaG tr k e = 0 ∨ ufDeltaG tr k e = 1 ∨ ufDeltaG tr k e = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · rw [h0]; simp; omega
          · rw [h1]; simp; omega
          · rw [h2]; simp; omega
        · -- g k e ≥ 3 is impossible (since g ≤ 2 by induction, wait: let's prove g ≤ 2!)
          have hg_le2 : tr.g k e ≤ 2 := by
            cases k with
            | zero => rw [tr.g_zero e]; omega
            | succ k' => rw [hval.1 k' e]; exact Nat.min_le_left _ _
          omega
/-- **Lemma 2(3) (Exact Error-Edge Upper Bound)**:
    `H_t(U) ≤ 3 * |N(U)|` for every vertex subset `U` and half-step `t`. -/
theorem HCredit_le_three_N {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (hval : ufValidTrace tr) (t : Nat) (U : Fin n → Bool) :
    HCredit tr t U ≤ 3 * cardE (errIncident G N U) := by
  unfold HCredit hCredit hStep
  have h1 : (List.finRange n).foldl (fun acc v => acc +
      if U v then (List.range t).foldl (fun acc' t' => acc' +
        (List.finRange E).countP (fun e =>
          N e && (uEp G e == v || vEp G e == v) &&
          ufActive tr t' v && !tr.comp t' (uEp G e) (vEp G e))) 0 else 0) 0
      = (List.finRange n).foldl (fun acc v => acc +
          (List.range t).foldl (fun acc' t' => acc' +
            (List.finRange E).foldl (fun acc'' e => acc'' +
              if U v && N e && (uEp G e == v || vEp G e == v) &&
                 ufActive tr t' v && !tr.comp t' (uEp G e) (vEp G e)
              then 1 else 0) 0) 0) 0 := by
    congr 1
    funext acc v
    congr 1
    cases hUv : U v
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      have hzero : ∀ (lt : List Nat),
          lt.foldl (fun acc' t' => acc' +
            (List.finRange E).foldl (fun acc'' e => acc'' + 0) 0) 0 = 0 := by
        intro lt
        induction lt with
        | nil => rfl
        | cons a ta ih =>
          rw [foldl_add_cons, ih]
          have hzE : ∀ (le : List (Fin E)), le.foldl (fun acc'' e => acc'' + 0) 0 = 0 := by
            intro le; induction le with | nil => rfl | cons x tx ihx => rw [foldl_add_cons, ihx]
          rw [hzE]
      exact (hzero (List.range t)).symm
    · simp only [↓reduceIte, Bool.true_and]
      congr 1
      funext acc' t'
      congr 1
      exact countP_eq_foldl (List.finRange E) _
  rw [h1]
  rw [foldl_add_swap (List.finRange n) (List.range t)]
  have hswap2 : (List.range t).foldl (fun acc t' => acc +
      (List.finRange n).foldl (fun acc' v => acc' +
        (List.finRange E).foldl (fun acc'' e => acc'' +
          if U v && N e && (uEp G e == v || vEp G e == v) &&
             ufActive tr t' v && !tr.comp t' (uEp G e) (vEp G e)
          then 1 else 0) 0) 0) 0
      = (List.finRange E).foldl (fun acc e => acc +
          (List.range t).foldl (fun acc' t' => acc' +
            (List.finRange n).foldl (fun acc'' v => acc'' +
              if U v && N e && (uEp G e == v || vEp G e == v) &&
                 ufActive tr t' v && !tr.comp t' (uEp G e) (vEp G e)
              then 1 else 0) 0) 0) 0 := by
    have hinner : ∀ t',
        (List.finRange n).foldl (fun acc' v => acc' +
          (List.finRange E).foldl (fun acc'' e => acc'' +
            if U v && N e && (uEp G e == v || vEp G e == v) &&
               ufActive tr t' v && !tr.comp t' (uEp G e) (vEp G e)
            then 1 else 0) 0) 0
        = (List.finRange E).foldl (fun acc'' e => acc'' +
            (List.finRange n).foldl (fun acc' v => acc' +
              if U v && N e && (uEp G e == v || vEp G e == v) &&
                 ufActive tr t' v && !tr.comp t' (uEp G e) (vEp G e)
              then 1 else 0) 0) 0 :=
      fun t' => foldl_add_swap (List.finRange n) (List.finRange E) _
    have hrew : (fun t' => (List.finRange n).foldl (fun acc' v => acc' +
          (List.finRange E).foldl (fun acc'' e => acc'' +
            if U v && N e && (uEp G e == v || vEp G e == v) &&
               ufActive tr t' v && !tr.comp t' (uEp G e) (vEp G e)
            then 1 else 0) 0) 0)
        = (fun t' => (List.finRange E).foldl (fun acc'' e => acc'' +
            (List.finRange n).foldl (fun acc' v => acc' +
              if U v && N e && (uEp G e == v || vEp G e == v) &&
                 ufActive tr t' v && !tr.comp t' (uEp G e) (vEp G e)
              then 1 else 0) 0) 0) := funext hinner
    have hrew2 : (List.range t).foldl (fun acc t' => acc +
          (List.finRange n).foldl (fun acc' v => acc' +
            (List.finRange E).foldl (fun acc'' e => acc'' +
              if U v && N e && (uEp G e == v || vEp G e == v) &&
                 ufActive tr t' v && !tr.comp t' (uEp G e) (vEp G e)
              then 1 else 0) 0) 0) 0
        = (List.range t).foldl (fun acc t' => acc +
            (List.finRange E).foldl (fun acc'' e => acc'' +
              (List.finRange n).foldl (fun acc' v => acc' +
                if U v && N e && (uEp G e == v || vEp G e == v) &&
                   ufActive tr t' v && !tr.comp t' (uEp G e) (vEp G e)
                then 1 else 0) 0) 0) 0 := by
      congr 1; funext acc t'; rw [hinner t']
    rw [hrew2, foldl_add_swap (List.range t) (List.finRange E)]
  rw [hswap2]
  have hcard : 3 * cardE (errIncident G N U)
      = (List.finRange E).foldl (fun acc e => acc + if errIncident G N U e then 3 else 0) 0 := by
    unfold cardE
    rw [countP_eq_foldl]
    generalize List.finRange E = le
    induction le with
    | nil => simp
    | cons e te ih =>
      rw [foldl_add_cons, foldl_add_cons]
      cases errIncident G N U e <;> simp <;> omega
  rw [hcard]
  apply foldl_add_le
  intro e _
  by_cases herr : errIncident G N U e = true
  · simp only [herr, ↓reduceIte]
    have hsum_le : (List.range t).foldl (fun acc' t' => acc' +
        (List.finRange n).foldl (fun acc'' v => acc'' +
          if U v && N e && (uEp G e == v || vEp G e == v) &&
             ufActive tr t' v && !tr.comp t' (uEp G e) (vEp G e)
          then 1 else 0) 0) 0
        ≤ (List.range t).foldl (fun acc' t' => acc' + ufDeltaG tr t' e) 0 := by
      apply foldl_add_le
      intro t' _
      have hne : uEp G e ≠ vEp G e := G.ep_ne e
      have hnd : (List.finRange n).Nodup := List.nodup_finRange n
      by_cases hcomp : tr.comp t' (uEp G e) (vEp G e) = true
      · simp only [ufDeltaG, hcomp, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true]
        have hz : ∀ (l : List (Fin n)), l.foldl (fun acc'' _ => acc'' + 0) 0 = 0 := by
          intro l; induction l with | nil => rfl | cons x tx ihx => rw [foldl_add_cons, ihx]
        rw [hz]; omega
      · have hcomp_f : tr.comp t' (uEp G e) (vEp G e) = false := by
          cases hc : tr.comp t' (uEp G e) (vEp G e)
          · rfl
          · exact absurd hc hcomp
        simp only [ufDeltaG, hcomp_f, Bool.false_eq_true, ↓reduceIte]
        have hsum_v : ∀ (l : List (Fin n)), l.Nodup →
            l.foldl (fun acc'' v => acc'' +
              if U v && N e && (uEp G e == v || vEp G e == v) &&
                 ufActive tr t' v && !false
              then 1 else 0) 0
            ≤ (if uEp G e ∈ l ∧ ufActive tr t' (uEp G e) = true then 1 else 0) +
              (if vEp G e ∈ l ∧ ufActive tr t' (vEp G e) = true then 1 else 0) := by
          intro l hnd_l
          induction l with
          | nil => simp
          | cons v tv ihv =>
            rw [List.nodup_cons] at hnd_l
            rw [foldl_add_cons]
            have hrest := ihv hnd_l.2
            by_cases hvu : uEp G e = v
            · have hvv : vEp G e ≠ v := fun h => hne (hvu.trans h.symm)
              have hv_not_tv : v ∉ tv := hnd_l.1
              have hbv : (if U v && N e && (uEp G e == v || vEp G e == v) &&
                  ufActive tr t' v && !false then 1 else 0)
                  ≤ (if ufActive tr t' v = true then 1 else 0) := by
                cases ufActive tr t' v <;> simp <;> split <;> omega
              simp only [hvu, hvv, List.mem_cons, true_or, false_or, true_and, hv_not_tv, false_and, ↓reduceIte, Nat.zero_add] at hrest hbv ⊢
              omega
            · by_cases hvv : vEp G e = v
              · have hv_not_tv : v ∉ tv := hnd_l.1
                have hbv : (if U v && N e && (uEp G e == v || vEp G e == v) &&
                    ufActive tr t' v && !false then 1 else 0)
                    ≤ (if ufActive tr t' v = true then 1 else 0) := by
                  cases ufActive tr t' v <;> simp <;> split <;> omega
                simp only [hvv, hvu, List.mem_cons, true_or, false_or, true_and, hv_not_tv, false_and, ↓reduceIte, Nat.add_zero] at hrest hbv ⊢
                omega
              · have h0 : (uEp G e == v || vEp G e == v) = false := by
                  simp [beq_eq_false_iff_ne.mpr hvu, beq_eq_false_iff_ne.mpr hvv]
                simp [h0, hvu, hvv] at hrest ⊢
                omega
        have hfin := hsum_v (List.finRange n) hnd
        simp only [List.mem_finRange, true_and] at hfin
        exact hfin
    have h3 := edge_growth_sum_le_three tr hval t e
    split at h3
    · omega
    · split at h3 <;> omega
  · have herr_f : errIncident G N U e = false := by
      cases h : errIncident G N U e
      · rfl
      · exact absurd h herr
    simp only [herr]
    have hzero_e : ∀ (lt : List Nat),
        lt.foldl (fun acc' t' => acc' +
          (List.finRange n).foldl (fun acc'' v => acc'' +
            if U v && N e && (uEp G e == v || vEp G e == v) &&
               ufActive tr t' v && !tr.comp t' (uEp G e) (vEp G e)
            then 1 else 0) 0) 0 = 0 := by
      intro lt
      induction lt with
      | nil => rfl
      | cons t' tt iht =>
        rw [foldl_add_cons, iht]
        have hzV : ∀ (lv : List (Fin n)),
            lv.foldl (fun acc'' v => acc'' +
              if U v && N e && (uEp G e == v || vEp G e == v) &&
                 ufActive tr t' v && !tr.comp t' (uEp G e) (vEp G e)
              then 1 else 0) 0 = 0 := by
          intro lv
          induction lv with
          | nil => rfl
          | cons v tv ihv =>
            rw [foldl_add_cons, ihv]
            have hfalse : (U v && N e && (uEp G e == v || vEp G e == v)) = false := by
              unfold errIncident at herr_f
              by_cases hUv : U v = true
              · by_cases hNe : N e = true
                · by_cases hu : uEp G e = v
                  · simp [hNe, hu, hUv] at herr_f
                  · by_cases hv : vEp G e = v
                    · simp [hNe, hv, hUv] at herr_f
                    · simp [beq_eq_false_iff_ne.mpr hu, beq_eq_false_iff_ne.mpr hv]
                · simp [Bool.eq_false_iff.mpr hNe]
              · simp [Bool.eq_false_iff.mpr hUv]
            simp [hfalse]
        rw [hzV]
    rw [hzero_e]
    omega
/-- A subgraph of `G` given by vertex and edge indicator functions, with every edge's endpoints in `V`. -/
structure Subgraph {n E : Nat} (G : FinGraph n E) where
  V : Fin n → Bool
  Eset : Fin E → Bool
  ep_in_V : ∀ e, Eset e = true → V (uEp G e) = true ∧ V (vEp G e) = true
/-- Number of non-error edges in `H`. -/
def nonErrCount {n E : Nat} {G : FinGraph n E} (H : Subgraph G) (N : Fin E → Bool) : Nat :=
  cardE (fun e => H.Eset e && !N e)
/-- Union of two subgraphs. -/
def subUnion {n E : Nat} {G : FinGraph n E} (H₁ H₂ : Subgraph G) : Subgraph G where
  V := fun v => H₁.V v || H₂.V v
  Eset := fun e => H₁.Eset e || H₂.Eset e
  ep_in_V := by
    intro e he
    rcases Bool.or_eq_true_iff.mp he with h1 | h2
    · have ⟨hu, hv⟩ := H₁.ep_in_V e h1
      exact ⟨by simp [hu], by simp [hv]⟩
    · have ⟨hu, hv⟩ := H₂.ep_in_V e h2
      exact ⟨by simp [hu], by simp [hv]⟩
private theorem nonErrCount_union_le {n E : Nat} {G : FinGraph n E}
    (H₁ H₂ : Subgraph G) (N : Fin E → Bool) :
    nonErrCount (subUnion H₁ H₂) N ≤ nonErrCount H₁ N + nonErrCount H₂ N := by
  unfold nonErrCount cardE subUnion
  simp only [countP_eq_foldl]
  have hgen : ∀ (l : List (Fin E)),
      l.foldl (fun acc e => acc + if ((H₁.Eset e || H₂.Eset e) && !N e) = true then 1 else 0) 0
        ≤ l.foldl (fun acc e => acc + if (H₁.Eset e && !N e) = true then 1 else 0) 0 +
          l.foldl (fun acc e => acc + if (H₂.Eset e && !N e) = true then 1 else 0) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [foldl_add_cons, foldl_add_cons, foldl_add_cons]
      cases H₁.Eset a <;> cases H₂.Eset a <;> cases N a <;>
        simp only [Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and,
          Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;> omega
  exact hgen (List.finRange E)
/-- A subgraph `H` is connected if every pair of vertices in `H.V` is joined by a walk in `H.Eset`. -/
def subConnected {n E : Nat} {G : FinGraph n E} (H : Subgraph G) : Prop :=
  ∀ x y, H.V x = true → H.V y = true → ∃ w, isWalk G H.Eset x y w
/-- Every vertex in `H.V` is connected in `H.Eset` to some vertex in `W`. -/
def subCompMeets {n E : Nat} {G : FinGraph n E} (H : Subgraph G) (W : Fin n → Bool) : Prop :=
  ∀ x, H.V x = true → ∃ y w, W y = true ∧ isWalk G H.Eset x y w
private theorem subConnected_union {n E : Nat} {G : FinGraph n E}
    (H₁ H₂ : Subgraph G) (hc₁ : subConnected H₁) (hc₂ : subConnected H₂)
    (v₀ : Fin n) (hv₁ : H₁.V v₀ = true) (hv₂ : H₂.V v₀ = true) :
    subConnected (subUnion H₁ H₂) := by
  intro x y hx hy
  have hsub₁ : ∀ e, H₁.Eset e = true → (subUnion H₁ H₂).Eset e = true := fun e h => by simp [subUnion, h]
  have hsub₂ : ∀ e, H₂.Eset e = true → (subUnion H₁ H₂).Eset e = true := fun e h => by simp [subUnion, h]
  have hx0 : ∃ w, isWalk G (subUnion H₁ H₂).Eset x v₀ w := by
    rcases Bool.or_eq_true_iff.mp hx with h1 | h2
    · obtain ⟨w, hw⟩ := hc₁ x v₀ h1 hv₁; exact ⟨w, isWalk_mono G hsub₁ hw⟩
    · obtain ⟨w, hw⟩ := hc₂ x v₀ h2 hv₂; exact ⟨w, isWalk_mono G hsub₂ hw⟩
  have h0y : ∃ w, isWalk G (subUnion H₁ H₂).Eset v₀ y w := by
    rcases Bool.or_eq_true_iff.mp hy with h1 | h2
    · obtain ⟨w, hw⟩ := hc₁ v₀ y hv₁ h1; exact ⟨w, isWalk_mono G hsub₁ hw⟩
    · obtain ⟨w, hw⟩ := hc₂ v₀ y hv₂ h2; exact ⟨w, isWalk_mono G hsub₂ hw⟩
  obtain ⟨w₁, hw₁⟩ := hx0
  obtain ⟨w₂, hw₂⟩ := h0y
  exact ⟨w₁ ++ w₂, isWalk_append G _ hw₁ hw₂⟩
private theorem subCompMeets_union {n E : Nat} {G : FinGraph n E}
    (H₁ H₂ : Subgraph G) (W : Fin n → Bool)
    (hm₁ : subCompMeets H₁ W) (hm₂ : subCompMeets H₂ H₁.V) :
    subCompMeets (subUnion H₁ H₂) W := by
  intro x hx
  have hsub₁ : ∀ e, H₁.Eset e = true → (subUnion H₁ H₂).Eset e = true := fun e h => by simp [subUnion, h]
  have hsub₂ : ∀ e, H₂.Eset e = true → (subUnion H₁ H₂).Eset e = true := fun e h => by simp [subUnion, h]
  rcases Bool.or_eq_true_iff.mp hx with h1 | h2
  · obtain ⟨y, w, hy, hw⟩ := hm₁ x h1
    exact ⟨y, w, hy, isWalk_mono G hsub₁ hw⟩
  · obtain ⟨z, w₂, hz, hw₂⟩ := hm₂ x h2
    obtain ⟨y, w₁, hy, hw₁⟩ := hm₁ z hz
    exact ⟨y, w₂ ++ w₁, hy, isWalk_append G _ (isWalk_mono G hsub₂ hw₂) (isWalk_mono G hsub₁ hw₁)⟩
/-- Adding a single edge `e` (with at least one endpoint in `H.V`) to `H`. -/
def subAddEdge {n E : Nat} {G : FinGraph n E} (H : Subgraph G) (e : Fin E) : Subgraph G where
  V := fun v => H.V v || (v == uEp G e) || (v == vEp G e)
  Eset := fun e' => H.Eset e' || (e' == e)
  ep_in_V := by
    intro e' he'
    rcases Bool.or_eq_true_iff.mp he' with h1 | h2
    · have ⟨hu, hv⟩ := H.ep_in_V e' h1
      exact ⟨by simp [hu], by simp [hv]⟩
    · have heq : e' = e := eq_of_beq h2
      subst heq
      exact ⟨by simp, by simp⟩
private theorem HCredit_le_of_sub {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t : Nat) {U₁ U₂ : Fin n → Bool}
    (hsub : ∀ v, U₁ v = true → U₂ v = true) :
    HCredit tr t U₁ ≤ HCredit tr t U₂ := by
  unfold HCredit
  apply foldl_add_le
  intro v _
  cases h1 : U₁ v
  · exact Nat.zero_le _
  · rw [hsub v h1]; exact Nat.le_refl _
private theorem handshaking_mod2 {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (N : Fin E → Bool)
    (U : Fin n → Bool) (hint : ∀ v, U v = true → B v = false)
    (hodd : cardV (fun v => U v && syndrome G B N v) % 2 = 1) :
    ∃ e : Fin E, N e = true ∧
      ((U (uEp G e) = true ∧ U (vEp G e) = false) ∨
       (U (uEp G e) = false ∧ U (vEp G e) = true)) := by
  have hsum_odd : (List.finRange n).foldl (fun acc v => acc + if U v then degE G N v else 0) 0 % 2 = 1 := by
    have hmod : ∀ (l : List (Fin n)),
        l.foldl (fun acc v => acc + if U v then degE G N v else 0) 0 % 2
          = l.countP (fun v => U v && syndrome G B N v) % 2 := by
      intro l
      induction l with
      | nil => simp
      | cons v tv ih =>
        rw [foldl_add_cons, List.countP_cons]
        cases huv : U v
        · simp; exact ih
        · have hbv : B v = false := hint v huv
          have hsyn : syndrome G B N v = (degE G N v % 2 == 1) := by simp [syndrome, hbv]
          simp only [↓reduceIte, Bool.true_and, hsyn]
          cases hpar : (degE G N v % 2 == 1)
          · have hev : degE G N v % 2 = 0 := by
              have : degE G N v % 2 ≠ 1 := by intro h; simp [h] at hpar
              omega
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            omega
          · have hod : degE G N v % 2 = 1 := beq_iff_eq.mp hpar
            simp only [↓reduceIte]
            omega
    rw [hmod (List.finRange n)]
    exact hodd
  have hswap : (List.finRange n).foldl (fun acc v => acc + if U v then degE G N v else 0) 0
      = (List.finRange E).foldl (fun acc e => acc +
          if N e then (if U (uEp G e) then 1 else 0) + (if U (vEp G e) then 1 else 0) else 0) 0 := by
    have h1 : (List.finRange n).foldl (fun acc v => acc + if U v then degE G N v else 0) 0
        = (List.finRange n).foldl (fun acc v => acc +
            (List.finRange E).foldl (fun acc' e => acc' +
              if U v && N e && (uEp G e == v || vEp G e == v) then 1 else 0) 0) 0 := by
      apply congrArg (fun f => (List.finRange n).foldl f 0)
      funext acc v
      congr 1
      cases huv : U v
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        have hz : ∀ (l : List (Fin E)), l.foldl (fun acc' _ => acc' + 0) 0 = 0 := by
          intro l; induction l with | nil => rfl | cons _ _ ih => rw [foldl_add_cons, ih]
        exact (hz (List.finRange E)).symm
      · simp only [↓reduceIte, Bool.true_and, degE, countP_eq_foldl]
    rw [h1, foldl_add_swap]
    apply congrArg (fun f => (List.finRange E).foldl f 0)
    funext acc e
    congr 1
    have hne : uEp G e ≠ vEp G e := G.ep_ne e
    have hnd : (List.finRange n).Nodup := List.nodup_finRange n
    cases hne_e : N e
    · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hz : ∀ (l : List (Fin n)), l.foldl (fun acc' _ => acc' + 0) 0 = 0 := by
        intro l; induction l with | nil => rfl | cons _ _ ih => rw [foldl_add_cons, ih]
      exact hz (List.finRange n)
    · simp only [Bool.and_true, ↓reduceIte]
      have hsum_v : ∀ (l : List (Fin n)), l.Nodup →
          l.foldl (fun acc' v => acc' + if U v && (uEp G e == v || vEp G e == v) then 1 else 0) 0
            = (if uEp G e ∈ l ∧ U (uEp G e) = true then 1 else 0) +
              (if vEp G e ∈ l ∧ U (vEp G e) = true then 1 else 0) := by
        intro l hnd_l
        induction l with
        | nil => simp
        | cons v tv ihv =>
          rw [List.nodup_cons] at hnd_l
          rw [foldl_add_cons, ihv hnd_l.2]
          by_cases hvu : uEp G e = v
          · have hvv : vEp G e ≠ v := fun h => hne (hvu.trans h.symm)
            have hv_not : v ∉ tv := hnd_l.1
            simp only [hvu, hvv, beq_self_eq_true, Bool.true_or, Bool.and_true,
              List.mem_cons, true_or, false_or, true_and, hv_not, false_and, ↓reduceIte, Nat.zero_add]
          · by_cases hvv : vEp G e = v
            · have hv_not : v ∉ tv := hnd_l.1
              simp only [hvv, hvu, beq_self_eq_true, Bool.or_true, Bool.and_true,
                List.mem_cons, true_or, false_or, true_and, hv_not, false_and, ↓reduceIte, Nat.add_zero]
              omega
            · have h0 : (uEp G e == v || vEp G e == v) = false := by
                simp [beq_eq_false_iff_ne.mpr hvu, beq_eq_false_iff_ne.mpr hvv]
              simp only [h0, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                List.mem_cons, hvu, hvv, false_or, Nat.zero_add]
      have hfin := hsum_v (List.finRange n) hnd
      simp only [List.mem_finRange, true_and] at hfin
      exact hfin
  rw [hswap] at hsum_odd
  apply Classical.byContradiction
  intro hno
  have hall_even : ∀ (l : List (Fin E)),
      l.foldl (fun acc e => acc +
        if N e then (if U (uEp G e) then 1 else 0) + (if U (vEp G e) then 1 else 0) else 0) 0 % 2 = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons e te ih =>
      rw [foldl_add_cons]
      cases hne_e : N e
      · simp; exact ih
      · have hsame : U (uEp G e) = U (vEp G e) := by
          cases hu : U (uEp G e) <;> cases hv : U (vEp G e)
          · rfl
          · exact absurd ⟨e, hne_e, Or.inr ⟨hu, hv⟩⟩ hno
          · exact absurd ⟨e, hne_e, Or.inl ⟨hu, hv⟩⟩ hno
          · rfl
        rw [hsame]
        cases U (vEp G e) <;> simp <;> omega
  have hev := hall_even (List.finRange E)
  omega
private theorem cardV_or_disj {n : Nat} (U₁ U₂ : Fin n → Bool) (hdisj : ∀ v, !(U₁ v && U₂ v) = true) :
    cardV (fun v => U₁ v || U₂ v) = cardV U₁ + cardV U₂ := by
  unfold cardV
  simp only [countP_eq_foldl]
  have hgen : ∀ (l : List (Fin n)),
      l.foldl (fun acc v => acc + if (U₁ v || U₂ v) = true then 1 else 0) 0
        = l.foldl (fun acc v => acc + if U₁ v = true then 1 else 0) 0 +
          l.foldl (fun acc v => acc + if U₂ v = true then 1 else 0) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons v tv ih =>
      rw [foldl_add_cons, foldl_add_cons, foldl_add_cons, ih]
      have hd := hdisj v
      cases h1 : U₁ v <;> cases h2 : U₂ v <;> simp_all <;> omega
  exact hgen (List.finRange n)
/-- **Chronological Coverage Subroutine**:
    Assuming Part 1 holds at half-step `t' - 1` (for `t' ≥ 1`), given an active cluster `A = C_{t'-1}(v_A)`
    intersecting `H.V`, we can extend `H` inside `A` to a subgraph `H'` such that:
    1. `H.V ⊆ H'.V`, `H.Eset ⊆ H'.Eset`, and all new vertices lie in `A`;
    2. every connected component of `H'` meets `H.V` (so if `H` is connected, `H'` is connected);
    3. `nonErrCount H' N + 2 * HCredit tr (t' - 1) H.V ≤ nonErrCount H N + 2 * HCredit tr (t' - 1) H'.V`;
    4. `HCredit tr (t' - 1) H'.V + 1 ≤ HCredit tr t' H'.V` (some vertex in `H'.V ∩ A` receives credit at `t' - 1`). -/
def Part1At {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t : Nat) : Prop :=
  ∀ (vC : Fin n) (W : Fin n → Bool),
    (∀ w, tr.comp t vC w = true → B w = false) →
    (∃ w, tr.comp t vC w = true ∧ W w = true) →
    cardV (fun w => tr.comp t vC w && !W w && syndrome G B N w) % 2 = 1 →
    ∃ H' : Subgraph G,
      (∀ w, H'.V w = true → tr.comp t vC w = true) ∧
      (∀ e, H'.Eset e = true → tr.F t e = true ∨ N e = true) ∧
      (∃ w, H'.V w = true ∧ W w = false) ∧
      subCompMeets H' (fun w => tr.comp t vC w && W w) ∧
      nonErrCount H' N ≤ 2 * HCredit tr t (fun w => H'.V w && !W w)
private theorem chronological_coverage_step {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t₀ : Nat)
    (hp1 : t₀ = 0 ∨ Part1At tr t₀)
    (vA : Fin n) (hact : ufActive tr t₀ vA = true)
    (H : Subgraph G) (hinter : ∃ w, tr.comp t₀ vA w = true ∧ H.V w = true) :
    ∃ H' : Subgraph G,
      (∀ v, H.V v = true → H'.V v = true) ∧
      (∀ e, H.Eset e = true → H'.Eset e = true) ∧
      (∀ v, H'.V v = true → H.V v = false → tr.comp t₀ vA v = true) ∧
      (∀ e, H'.Eset e = true → H.Eset e = false → tr.F t₀ e = true ∨ N e = true) ∧
      subCompMeets H' H.V ∧
      nonErrCount H' N + 2 * HCredit tr t₀ H.V ≤ nonErrCount H N + 2 * HCredit tr t₀ H'.V ∧
      HCredit tr t₀ (fun w => H'.V w && tr.comp t₀ vA w) + 1 ≤
        HCredit tr (t₀ + 1) (fun w => H'.V w && tr.comp t₀ vA w) := by
  have hA_int : ∀ w, tr.comp t₀ vA w = true → B w = false := by
    intro w hw
    have hall := (Bool.and_eq_true_iff.mp hact).1
    have hmem : w ∈ List.finRange n := List.mem_finRange w
    have hbw := List.all_eq_true.mp hall w hmem
    simp [hw] at hbw
    exact hbw
  have hA_odd : cardV (fun w => tr.comp t₀ vA w && syndrome G B N w) % 2 = 1 := by
    have hmod := (Bool.and_eq_true_iff.mp hact).2
    exact beq_iff_eq.mp hmod
  suffices hstrong : ∀ k (Hcur : Subgraph G),
      cardV (fun w => tr.comp t₀ vA w && !Hcur.V w) ≤ k →
      (∃ w, tr.comp t₀ vA w = true ∧ Hcur.V w = true) →
      ∃ H' : Subgraph G,
        (∀ v, Hcur.V v = true → H'.V v = true) ∧
        (∀ e, Hcur.Eset e = true → H'.Eset e = true) ∧
        (∀ v, H'.V v = true → Hcur.V v = false → tr.comp t₀ vA v = true) ∧
        (∀ e, H'.Eset e = true → Hcur.Eset e = false → tr.F t₀ e = true ∨ N e = true) ∧
        subCompMeets H' Hcur.V ∧
        nonErrCount H' N + 2 * HCredit tr t₀ Hcur.V ≤ nonErrCount Hcur N + 2 * HCredit tr t₀ H'.V ∧
        HCredit tr t₀ (fun w => H'.V w && tr.comp t₀ vA w) + 1 ≤
          HCredit tr (t₀ + 1) (fun w => H'.V w && tr.comp t₀ vA w) by
    exact hstrong (cardV (fun w => tr.comp t₀ vA w && !H.V w)) H (Nat.le_refl _) hinter
  intro k
  induction k with
  | zero =>
    intro Hcur hk hinter_cur
    have hA_sub : ∀ w, tr.comp t₀ vA w = true → Hcur.V w = true := by
      intro w hw
      apply Classical.byContradiction
      intro hnw
      have hnw_f : Hcur.V w = false := by cases h : Hcur.V w; rfl; exact absurd h hnw
      have hpos : 1 ≤ cardV (fun u => tr.comp t₀ vA u && !Hcur.V u) := by
        unfold cardV; rw [countP_eq_foldl]
        have hmem := List.mem_finRange w
        have hp : (tr.comp t₀ vA w && !Hcur.V w) = true := by simp [hw, hnw_f]
        generalize List.finRange n = l at hmem ⊢
        induction l with
        | nil => cases hmem
        | cons a ta iha =>
          rw [foldl_add_cons]
          rcases List.mem_cons.mp hmem with rfl | ht
          · rw [hp]; simp
          · have := iha ht; omega
      omega
    obtain ⟨e, heN, hcross⟩ := handshaking_mod2 G B N (fun w => tr.comp t₀ vA w) hA_int hA_odd
    have hinc_v : ∃ v, Hcur.V v = true ∧ tr.comp t₀ vA v = true ∧
        (uEp G e = v ∨ vEp G e = v) ∧ tr.comp t₀ (uEp G e) (vEp G e) = false := by
      rcases hcross with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · refine ⟨uEp G e, hA_sub _ hu, hu, Or.inl rfl, ?_⟩
        cases hc : tr.comp t₀ (uEp G e) (vEp G e)
        · rfl
        · have := tr.comp_trans t₀ vA (uEp G e) (vEp G e) hu hc; rw [hv] at this; cases this
      · refine ⟨vEp G e, hA_sub _ hv, hv, Or.inr rfl, ?_⟩
        cases hc : tr.comp t₀ (uEp G e) (vEp G e)
        · rfl
        · have hc' : tr.comp t₀ (vEp G e) (uEp G e) = true := by rw [tr.comp_symm]; exact hc
          have := tr.comp_trans t₀ vA (vEp G e) (uEp G e) hv hc'; rw [hu] at this; cases this
    obtain ⟨v, hvH, hvA, hinc, hnc⟩ := hinc_v
    have hact_v : ufActive tr t₀ v = true := by
      have heq_comp : ∀ w, tr.comp t₀ v w = tr.comp t₀ vA w := by
        intro w
        cases h1 : tr.comp t₀ vA w
        · cases h2 : tr.comp t₀ v w
          · rfl
          · have := tr.comp_trans t₀ vA v w hvA h2; rw [h1] at this; cases this
        · have hvA' : tr.comp t₀ v vA = true := by rw [tr.comp_symm]; exact hvA
          exact tr.comp_trans t₀ v vA w hvA' h1
      unfold ufActive at hact ⊢
      have h1 : (List.finRange n).all (fun w => !tr.comp t₀ v w || !B w)
          = (List.finRange n).all (fun w => !tr.comp t₀ vA w || !B w) := by
        congr 1; funext w; rw [heq_comp w]
      have h2 : cardV (fun w => tr.comp t₀ v w && syndrome G B N w)
          = cardV (fun w => tr.comp t₀ vA w && syndrome G B N w) := by
        unfold cardV; congr 1; funext w; rw [heq_comp w]
      rw [h1, h2]; exact hact
    have hcov := hCredit_coverage_inc tr t₀ v e heN hinc hact_v hnc
    have hHinc : HCredit tr t₀ (fun w => Hcur.V w && tr.comp t₀ vA w) + 1 ≤
        HCredit tr (t₀ + 1) (fun w => Hcur.V w && tr.comp t₀ vA w) := by
      unfold HCredit
      have hmem := List.mem_finRange v
      have hmono := fun w => hCredit_mono tr (Nat.le_succ t₀) w
      generalize List.finRange n = l at hmem ⊢
      induction l with
      | nil => cases hmem
      | cons a ta iha =>
        rw [foldl_add_cons, foldl_add_cons]
        rcases List.mem_cons.mp hmem with rfl | ht
        · dsimp only
          simp only [hvH, hvA, Bool.and_true, ↓reduceIte]
          have htail : ta.foldl (fun acc w => acc + if (Hcur.V w && tr.comp t₀ vA w) then hCredit tr t₀ w else 0) 0
              ≤ ta.foldl (fun acc w => acc + if (Hcur.V w && tr.comp t₀ vA w) then hCredit tr (t₀ + 1) w else 0) 0 := by
            apply foldl_add_le; intro w _; cases (Hcur.V w && tr.comp t₀ vA w); exact Nat.le_refl 0; exact hmono w
          omega
        · have hta := iha ht
          dsimp only at hta ⊢
          have ha : (if (Hcur.V a && tr.comp t₀ vA a) then hCredit tr t₀ a else 0)
              ≤ (if (Hcur.V a && tr.comp t₀ vA a) then hCredit tr (t₀ + 1) a else 0) := by
            cases (Hcur.V a && tr.comp t₀ vA a); exact Nat.le_refl 0; exact hmono a
          omega
    exact ⟨Hcur, fun _ h => h, fun _ h => h, (fun _ h1 h2 => by rw [h1] at h2; cases h2),
      (fun _ h1 h2 => by rw [h1] at h2; cases h2),
      fun x hx => ⟨x, [], hx, rfl⟩, Nat.le_refl _, hHinc⟩
  | succ k' ih =>
    intro Hcur hk hinter_cur
    by_cases hdone : ∃ e : Fin E, N e = true ∧
        ((Hcur.V (uEp G e) = true ∧ tr.comp t₀ vA (uEp G e) = true ∧ tr.comp t₀ vA (vEp G e) = false) ∨
         (Hcur.V (vEp G e) = true ∧ tr.comp t₀ vA (vEp G e) = true ∧ tr.comp t₀ vA (uEp G e) = false))
    · obtain ⟨e, heN, hcase⟩ := hdone
      have hinc_v : ∃ v, Hcur.V v = true ∧ tr.comp t₀ vA v = true ∧
          (uEp G e = v ∨ vEp G e = v) ∧ tr.comp t₀ (uEp G e) (vEp G e) = false := by
        rcases hcase with ⟨huH, huA, hvA⟩ | ⟨hvH, hvA, huA⟩
        · refine ⟨uEp G e, huH, huA, Or.inl rfl, ?_⟩
          cases hc : tr.comp t₀ (uEp G e) (vEp G e)
          · rfl
          · have := tr.comp_trans t₀ vA (uEp G e) (vEp G e) huA hc; rw [hvA] at this; cases this
        · refine ⟨vEp G e, hvH, hvA, Or.inr rfl, ?_⟩
          cases hc : tr.comp t₀ (uEp G e) (vEp G e)
          · rfl
          · have hc' : tr.comp t₀ (vEp G e) (uEp G e) = true := by rw [tr.comp_symm]; exact hc
            have := tr.comp_trans t₀ vA (vEp G e) (uEp G e) hvA hc'; rw [huA] at this; cases this
      obtain ⟨v, hvH, hvA, hinc, hnc⟩ := hinc_v
      have hact_v : ufActive tr t₀ v = true := by
        have heq_comp : ∀ w, tr.comp t₀ v w = tr.comp t₀ vA w := by
          intro w
          cases h1 : tr.comp t₀ vA w
          · cases h2 : tr.comp t₀ v w
            · rfl
            · have := tr.comp_trans t₀ vA v w hvA h2; rw [h1] at this; cases this
          · have hvA' : tr.comp t₀ v vA = true := by rw [tr.comp_symm]; exact hvA
            exact tr.comp_trans t₀ v vA w hvA' h1
        unfold ufActive at hact ⊢
        have h1 : (List.finRange n).all (fun w => !tr.comp t₀ v w || !B w)
            = (List.finRange n).all (fun w => !tr.comp t₀ vA w || !B w) := by
          congr 1; funext w; rw [heq_comp w]
        have h2 : cardV (fun w => tr.comp t₀ v w && syndrome G B N w)
            = cardV (fun w => tr.comp t₀ vA w && syndrome G B N w) := by
          unfold cardV; congr 1; funext w; rw [heq_comp w]
        rw [h1, h2]; exact hact
      have hcov := hCredit_coverage_inc tr t₀ v e heN hinc hact_v hnc
      have hHinc : HCredit tr t₀ (fun w => Hcur.V w && tr.comp t₀ vA w) + 1 ≤
          HCredit tr (t₀ + 1) (fun w => Hcur.V w && tr.comp t₀ vA w) := by
        unfold HCredit
        have hmem := List.mem_finRange v
        have hmono := fun w => hCredit_mono tr (Nat.le_succ t₀) w
        generalize List.finRange n = l at hmem ⊢
        induction l with
        | nil => cases hmem
        | cons a ta iha =>
          rw [foldl_add_cons, foldl_add_cons]
          rcases List.mem_cons.mp hmem with rfl | ht
          · dsimp only
            simp only [hvH, hvA, Bool.and_true, ↓reduceIte]
            have htail : ta.foldl (fun acc w => acc + if (Hcur.V w && tr.comp t₀ vA w) then hCredit tr t₀ w else 0) 0
                ≤ ta.foldl (fun acc w => acc + if (Hcur.V w && tr.comp t₀ vA w) then hCredit tr (t₀ + 1) w else 0) 0 := by
              apply foldl_add_le; intro w _; cases (Hcur.V w && tr.comp t₀ vA w); exact Nat.le_refl 0; exact hmono w
            omega
          · have hta := iha ht
            dsimp only at hta ⊢
            have ha : (if (Hcur.V a && tr.comp t₀ vA a) then hCredit tr t₀ a else 0)
                ≤ (if (Hcur.V a && tr.comp t₀ vA a) then hCredit tr (t₀ + 1) a else 0) := by
              cases (Hcur.V a && tr.comp t₀ vA a); exact Nat.le_refl 0; exact hmono a
            omega
      exact ⟨Hcur, fun _ h => h, fun _ h => h, (fun _ h1 h2 => by rw [h1] at h2; cases h2),
        (fun _ h1 h2 => by rw [h1] at h2; cases h2),
        fun x hx => ⟨x, [], hx, rfl⟩, Nat.le_refl _, hHinc⟩
    · -- Check Step (i): is there an error edge e ∈ N with one endpoint in Hcur.V ∩ A and the other in A \ Hcur.V?
      by_cases hstep1 : ∃ e : Fin E, N e = true ∧
          ((Hcur.V (uEp G e) = true ∧ tr.comp t₀ vA (uEp G e) = true ∧
            tr.comp t₀ vA (vEp G e) = true ∧ Hcur.V (vEp G e) = false) ∨
           (Hcur.V (vEp G e) = true ∧ tr.comp t₀ vA (vEp G e) = true ∧
            tr.comp t₀ vA (uEp G e) = true ∧ Hcur.V (uEp G e) = false))
      · obtain ⟨e, heN, hcase⟩ := hstep1
        let H1 := subAddEdge Hcur e
        have hVsub : ∀ v, Hcur.V v = true → H1.V v = true := fun v h => by simp [H1, subAddEdge, h]
        have hEsub : ∀ e', Hcur.Eset e' = true → H1.Eset e' = true := fun e' h => by simp [H1, subAddEdge, h]
        have hVnew : ∀ v, H1.V v = true → Hcur.V v = false → tr.comp t₀ vA v = true := by
          intro v hv1 hv0
          simp only [H1, subAddEdge, hv0, Bool.false_or] at hv1
          rcases Bool.or_eq_true_iff.mp hv1 with hu | hv
          · have hq := eq_of_beq hu; subst hq
            rcases hcase with ⟨_, h, _, _⟩ | ⟨_, _, h, _⟩ <;> exact h
          · have hq := eq_of_beq hv; subst hq
            rcases hcase with ⟨_, _, h, _⟩ | ⟨_, h, _, _⟩ <;> exact h
        have hEnew : ∀ e', H1.Eset e' = true → Hcur.Eset e' = false → tr.F t₀ e' = true ∨ N e' = true := by
          intro e' he1 he0
          simp only [H1, subAddEdge, he0, Bool.false_or] at he1
          have hq := eq_of_beq he1; subst hq; exact Or.inr heN
        have hmeets1 : subCompMeets H1 Hcur.V := by
          intro x hx
          cases hx0 : Hcur.V x
          · simp only [H1, subAddEdge, hx0, Bool.false_or] at hx
            rcases Bool.or_eq_true_iff.mp hx with hu | hv
            · have hq := eq_of_beq hu; subst hq
              rcases hcase with ⟨hu0, _, _, _⟩ | ⟨hv0, _, _, _⟩
              · rw [hx0] at hu0; cases hu0
              · exact ⟨vEp G e, [e], hv0, ⟨by simp [H1, subAddEdge], Or.inl ⟨rfl, rfl⟩⟩⟩
            · have hq := eq_of_beq hv; subst hq
              rcases hcase with ⟨hu0, _, _, _⟩ | ⟨hv0, _, _, _⟩
              · exact ⟨uEp G e, [e], hu0, ⟨by simp [H1, subAddEdge], Or.inr ⟨rfl, rfl⟩⟩⟩
              · rw [hx0] at hv0; cases hv0
          · exact ⟨x, [], hx0, rfl⟩
        have hnonerr1 : nonErrCount H1 N ≤ nonErrCount Hcur N := by
          unfold nonErrCount cardE; simp only [countP_eq_foldl]
          apply foldl_add_le; intro e' _
          simp only [H1, subAddEdge]
          by_cases heq : e' = e
          · subst heq; simp [heN]
          · simp [beq_eq_false_iff_ne.mpr heq]
        have hHC1 : HCredit tr t₀ Hcur.V ≤ HCredit tr t₀ H1.V := HCredit_le_of_sub tr t₀ hVsub
        have hdec : cardV (fun w => tr.comp t₀ vA w && !H1.V w) + 1
            ≤ cardV (fun w => tr.comp t₀ vA w && !Hcur.V w) := by
          have hw_new : ∃ w, tr.comp t₀ vA w = true ∧ Hcur.V w = false ∧ H1.V w = true := by
            rcases hcase with ⟨_, _, hvA, hv0⟩ | ⟨_, _, huA, hu0⟩
            · exact ⟨vEp G e, hvA, hv0, by simp [H1, subAddEdge]⟩
            · exact ⟨uEp G e, huA, hu0, by simp [H1, subAddEdge]⟩
          obtain ⟨w, hwA, hw0, hw1⟩ := hw_new
          unfold cardV; simp only [countP_eq_foldl]
          have hmem := List.mem_finRange w
          generalize List.finRange n = l at hmem ⊢
          induction l with
          | nil => cases hmem
          | cons a ta iha =>
            rw [foldl_add_cons, foldl_add_cons]
            rcases List.mem_cons.mp hmem with rfl | ht
            · simp only [hwA, hw0, hw1, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
                ↓reduceIte, Bool.false_eq_true]
              have htail : ta.foldl (fun acc x => acc + if (tr.comp t₀ vA x && !H1.V x) = true then 1 else 0) 0
                  ≤ ta.foldl (fun acc x => acc + if (tr.comp t₀ vA x && !Hcur.V x) = true then 1 else 0) 0 := by
                apply foldl_add_le; intro x _
                cases hxc : Hcur.V x
                · cases tr.comp t₀ vA x <;> cases H1.V x <;> simp
                · rw [hVsub x hxc]; simp
              omega
            · have hta := iha ht
              have ha : (if (tr.comp t₀ vA a && !H1.V a) = true then 1 else 0)
                  ≤ (if (tr.comp t₀ vA a && !Hcur.V a) = true then 1 else 0) := by
                cases hac : Hcur.V a
                · cases tr.comp t₀ vA a <;> cases H1.V a <;> simp
                · rw [hVsub a hac]; simp
              omega
        have hinter1 : ∃ w, tr.comp t₀ vA w = true ∧ H1.V w = true := by
          obtain ⟨w, hwA, hwH⟩ := hinter_cur
          exact ⟨w, hwA, hVsub w hwH⟩
        obtain ⟨H', hV', hE', hVnew', hEnew', hmeets', hbal', hinc'⟩ := ih H1 (by omega) hinter1
        refine ⟨H', fun v hv => hV' v (hVsub v hv), fun e' he' => hE' e' (hEsub e' he'), ?_, ?_, ?_, ?_, hinc'⟩
        · intro v hv1 hv0
          cases hvH1 : H1.V v
          · exact hVnew' v hv1 hvH1
          · exact hVnew v hvH1 hv0
        · intro e' he1 he0
          cases heH1 : H1.Eset e'
          · exact hEnew' e' he1 heH1
          · exact hEnew e' heH1 he0
        · intro x hx
          obtain ⟨z, w2, hz, hw2⟩ := hmeets' x hx
          obtain ⟨y, w1, hy, hw1⟩ := hmeets1 z hz
          exact ⟨y, w2 ++ w1, hy, isWalk_append G _ hw2 (isWalk_mono G hE' hw1)⟩
        · omega
      · -- Step (ii): NO error edge crosses δ(A ∩ Hcur.V) at all!
        have hAU_even : cardV (fun w => (tr.comp t₀ vA w && Hcur.V w) && syndrome G B N w) % 2 = 0 := by
          apply Classical.byContradiction
          intro hnot0
          have hodd_AU : cardV (fun w => (tr.comp t₀ vA w && Hcur.V w) && syndrome G B N w) % 2 = 1 := by omega
          have hint_AU : ∀ w, (tr.comp t₀ vA w && Hcur.V w) = true → B w = false := fun w hw =>
            hA_int w (Bool.and_eq_true_iff.mp hw).1
          obtain ⟨e, heN, hcr⟩ := handshaking_mod2 G B N (fun w => tr.comp t₀ vA w && Hcur.V w) hint_AU hodd_AU
          rcases hcr with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · have ⟨huA, huH⟩ := Bool.and_eq_true_iff.mp hu
            cases hvA : tr.comp t₀ vA (vEp G e)
            · exact hdone ⟨e, heN, Or.inl ⟨huH, huA, hvA⟩⟩
            · have hvH : Hcur.V (vEp G e) = false := by
                cases h : Hcur.V (vEp G e)
                · rfl
                · rw [hvA, h] at hv; cases hv
              exact hstep1 ⟨e, heN, Or.inl ⟨huH, huA, hvA, hvH⟩⟩
          · have ⟨hvA, hvH⟩ := Bool.and_eq_true_iff.mp hv
            cases huA : tr.comp t₀ vA (uEp G e)
            · exact hdone ⟨e, heN, Or.inr ⟨hvH, hvA, huA⟩⟩
            · have huH : Hcur.V (uEp G e) = false := by
                cases h : Hcur.V (uEp G e)
                · rfl
                · rw [huA, h] at hu; cases hu
              exact hstep1 ⟨e, heN, Or.inr ⟨hvH, hvA, huA, huH⟩⟩
        have hrem_odd : cardV (fun w => tr.comp t₀ vA w && !Hcur.V w && syndrome G B N w) % 2 = 1 := by
          have hsplit := cardV_or_disj
            (fun w => (tr.comp t₀ vA w && Hcur.V w) && syndrome G B N w)
            (fun w => tr.comp t₀ vA w && !Hcur.V w && syndrome G B N w)
            (fun w => by cases Hcur.V w <;> simp)
          have heq : (fun w => ((tr.comp t₀ vA w && Hcur.V w) && syndrome G B N w) ||
              (tr.comp t₀ vA w && !Hcur.V w && syndrome G B N w))
              = (fun w => tr.comp t₀ vA w && syndrome G B N w) := by
            funext w; cases tr.comp t₀ vA w <;> cases Hcur.V w <;> cases syndrome G B N w <;> rfl
          rw [heq] at hsplit
          omega
        rcases hp1 with rfl | hp1_t0
        · obtain ⟨w₀, hw₀A, hw₀H⟩ := hinter_cur
          have hw₀_eq : vA = w₀ := by rw [tr.comp_zero] at hw₀A; exact eq_of_beq hw₀A
          subst hw₀_eq
          have hzero : cardV (fun w => tr.comp 0 vA w && !Hcur.V w && syndrome G B N w) = 0 := by
            unfold cardV; rw [countP_eq_foldl]
            have hz : ∀ (l : List (Fin n)),
                l.foldl (fun acc w => acc + if (tr.comp 0 vA w && !Hcur.V w && syndrome G B N w) = true then 1 else 0) 0 = 0 := by
              intro l
              induction l with
              | nil => rfl
              | cons a ta iha =>
                rw [foldl_add_cons, iha]
                by_cases ha : vA = a
                · subst ha; simp [hw₀H]
                · have hc0 : tr.comp 0 vA a = false := by rw [tr.comp_zero]; exact beq_eq_false_iff_ne.mpr ha
                  simp [hc0]
            exact hz (List.finRange n)
          omega
        · -- Apply Part 1 at t₀ to (vA, Hcur.V)
          obtain ⟨HA, hHA_inA, hHA_E, ⟨wnew, hwnew_V, hwnew_nH⟩, hHA_meets, hHA_bal⟩ :=
            hp1_t0 vA Hcur.V hA_int hinter_cur hrem_odd
          let H1 := subUnion Hcur HA
          have hVsub : ∀ v, Hcur.V v = true → H1.V v = true := fun v h => by simp [H1, subUnion, h]
          have hEsub : ∀ e', Hcur.Eset e' = true → H1.Eset e' = true := fun e' h => by simp [H1, subUnion, h]
          have hVnew : ∀ v, H1.V v = true → Hcur.V v = false → tr.comp t₀ vA v = true := by
            intro v hv1 hv0
            simp only [H1, subUnion, hv0, Bool.false_or] at hv1
            exact hHA_inA v hv1
          have hEnew : ∀ e', H1.Eset e' = true → Hcur.Eset e' = false → tr.F t₀ e' = true ∨ N e' = true := by
            intro e' he1 he0
            simp only [H1, subUnion, he0, Bool.false_or] at he1
            exact hHA_E e' he1
          have hmeets1 : subCompMeets H1 Hcur.V := by
            apply subCompMeets_union Hcur HA Hcur.V
            · intro x hx; exact ⟨x, [], hx, rfl⟩
            · intro x hx
              obtain ⟨y, w, hy, hw⟩ := hHA_meets x hx
              exact ⟨y, w, (Bool.and_eq_true_iff.mp hy).2, hw⟩
          have hHC_eq : HCredit tr t₀ H1.V = HCredit tr t₀ Hcur.V + HCredit tr t₀ (fun w => HA.V w && !Hcur.V w) := by
            have heq : H1.V = (fun w => Hcur.V w || (HA.V w && !Hcur.V w)) := by
              funext w; simp [H1, subUnion]; cases Hcur.V w <;> cases HA.V w <;> rfl
            rw [heq]
            exact HCredit_additive tr t₀ Hcur.V (fun w => HA.V w && !Hcur.V w)
              (fun w => by cases Hcur.V w <;> simp)
          have hnonerr1 := nonErrCount_union_le Hcur HA N
          have hdec : cardV (fun w => tr.comp t₀ vA w && !H1.V w) + 1
              ≤ cardV (fun w => tr.comp t₀ vA w && !Hcur.V w) := by
            have hwA : tr.comp t₀ vA wnew = true := hHA_inA wnew hwnew_V
            have hw1 : H1.V wnew = true := by simp [H1, subUnion, hwnew_V]
            unfold cardV; simp only [countP_eq_foldl]
            have hmem := List.mem_finRange wnew
            generalize List.finRange n = l at hmem ⊢
            induction l with
            | nil => cases hmem
            | cons a ta iha =>
              rw [foldl_add_cons, foldl_add_cons]
              rcases List.mem_cons.mp hmem with rfl | ht
              · simp only [hwA, hwnew_nH, hw1, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
                  ↓reduceIte, Bool.false_eq_true]
                have htail : ta.foldl (fun acc x => acc + if (tr.comp t₀ vA x && !H1.V x) = true then 1 else 0) 0
                    ≤ ta.foldl (fun acc x => acc + if (tr.comp t₀ vA x && !Hcur.V x) = true then 1 else 0) 0 := by
                  apply foldl_add_le; intro x _
                  cases hxc : Hcur.V x
                  · cases tr.comp t₀ vA x <;> cases H1.V x <;> simp
                  · rw [hVsub x hxc]; simp
                omega
              · have hta := iha ht
                have ha : (if (tr.comp t₀ vA a && !H1.V a) = true then 1 else 0)
                    ≤ (if (tr.comp t₀ vA a && !Hcur.V a) = true then 1 else 0) := by
                  cases hac : Hcur.V a
                  · cases tr.comp t₀ vA a <;> cases H1.V a <;> simp
                  · rw [hVsub a hac]; simp
                omega
          have hinter1 : ∃ w, tr.comp t₀ vA w = true ∧ H1.V w = true := by
            obtain ⟨w, hwA, hwH⟩ := hinter_cur
            exact ⟨w, hwA, hVsub w hwH⟩
          obtain ⟨H', hV', hE', hVnew', hEnew', hmeets', hbal', hinc'⟩ := ih H1 (by omega) hinter1
          refine ⟨H', fun v hv => hV' v (hVsub v hv), fun e' he' => hE' e' (hEsub e' he'), ?_, ?_, ?_, ?_, hinc'⟩
          · intro v hv1 hv0
            cases hvH1 : H1.V v
            · exact hVnew' v hv1 hvH1
            · exact hVnew v hvH1 hv0
          · intro e' he1 he0
            cases heH1 : H1.Eset e'
            · exact hEnew' e' he1 heH1
            · exact hEnew e' heH1 he0
          · intro x hx
            obtain ⟨z, w2, hz, hw2⟩ := hmeets' x hx
            obtain ⟨y, w1, hy, hw1⟩ := hmeets1 z hz
            exact ⟨y, w2 ++ w1, hy, isWalk_append G _ hw2 (isWalk_mono G hE' hw1)⟩
          · change nonErrCount H1 N ≤ nonErrCount Hcur N + nonErrCount HA N at hnonerr1
            omega
/-- Step vertex along edge `e` from `x` (assuming `x` is an endpoint of `e`). -/
def edgeOther {n E : Nat} (G : FinGraph n E) (e : Fin E) (x : Fin n) : Fin n :=
  if uEp G e == x then vEp G e else uEp G e
private theorem edgeOther_uEp {n E : Nat} (G : FinGraph n E) (e : Fin E) {a : Fin n} (hu : uEp G e = a) :
    edgeOther G e a = vEp G e := by
  simp [edgeOther, hu]
private theorem edgeOther_vEp {n E : Nat} (G : FinGraph n E) (e : Fin E) {a : Fin n} (hv : vEp G e = a) :
    edgeOther G e a = uEp G e := by
  have hne : uEp G e ≠ vEp G e := G.ep_ne e
  rw [hv] at hne
  simp [edgeOther, beq_eq_false_iff_ne.mpr hne]
/-- List of vertices visited by a walk `w` starting at `x` (length `w.length + 1`). -/
def walkVerts {n E : Nat} (G : FinGraph n E) (x : Fin n) : List (Fin E) → List (Fin n)
  | [] => [x]
  | e :: rest => x :: walkVerts G (edgeOther G e x) rest
/-- A simple walk in `Eset` from `a` to `b`: valid walk with no repeated vertices. -/
def isSimpleWalk {n E : Nat} (G : FinGraph n E) (Eset : Fin E → Bool)
    (a b : Fin n) (w : List (Fin E)) : Prop :=
  isWalk G Eset a b w ∧ (walkVerts G a w).Nodup
private theorem walkVerts_head {n E : Nat} (G : FinGraph n E) (x : Fin n) (w : List (Fin E)) :
    x ∈ walkVerts G x w := by
  cases w <;> simp [walkVerts]
private theorem walkVerts_end {n E : Nat} (G : FinGraph n E) (Eset : Fin E → Bool)
    {a b : Fin n} {w : List (Fin E)} (hw : isWalk G Eset a b w) :
    b ∈ walkVerts G a w := by
  induction w generalizing a with
  | nil => simp only [isWalk] at hw; subst hw; simp [walkVerts]
  | cons e rest ih =>
    rcases hw with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
    · simp only [walkVerts, edgeOther_uEp G e hu]
      exact List.mem_cons_of_mem _ (ih hr)
    · simp only [walkVerts, edgeOther_vEp G e hv]
      exact List.mem_cons_of_mem _ (ih hr)
private theorem walkVerts_append {n E : Nat} (G : FinGraph n E) (Eset : Fin E → Bool)
    {a b : Fin n} {w₁ w₂ : List (Fin E)}
    (h1 : isWalk G Eset a b w₁) :
    walkVerts G a (w₁ ++ w₂) = (walkVerts G a w₁).dropLast ++ walkVerts G b w₂ := by
  induction w₁ generalizing a with
  | nil => simp only [isWalk] at h1; subst h1; simp [walkVerts]
  | cons e rest ih =>
    rcases h1 with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
    · simp only [List.cons_append, walkVerts, edgeOther_uEp G e hu]
      have hne : walkVerts G (vEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
      rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ih hr]
    · simp only [List.cons_append, walkVerts, edgeOther_vEp G e hv]
      have hne : walkVerts G (uEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
      rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ih hr]
private theorem walk_split_at {n E : Nat} (G : FinGraph n E) (Eset : Fin E → Bool)
    {a b v : Fin n} {w : List (Fin E)}
    (hw : isWalk G Eset a b w) (hv : v ∈ walkVerts G a w) :
    ∃ w₁ w₂, w = w₁ ++ w₂ ∧ isWalk G Eset a v w₁ ∧ isWalk G Eset v b w₂ := by
  induction w generalizing a with
  | nil =>
    simp only [isWalk] at hw; subst hw
    simp only [walkVerts, List.mem_singleton] at hv; subst hv
    exact ⟨[], [], rfl, rfl, rfl⟩
  | cons e rest ih =>
    rcases hw with ⟨he, ⟨hu, hr⟩ | ⟨hve, hr⟩⟩
    · simp only [walkVerts, edgeOther_uEp G e hu, List.mem_cons] at hv
      rcases hv with rfl | hrest
      · exact ⟨[], e :: rest, rfl, rfl, ⟨he, Or.inl ⟨hu, hr⟩⟩⟩
      · obtain ⟨w₁, w₂, heq, h1, h2⟩ := ih hr hrest
        exact ⟨e :: w₁, w₂, by rw [heq]; rfl, ⟨he, Or.inl ⟨hu, h1⟩⟩, h2⟩
    · simp only [walkVerts, edgeOther_vEp G e hve, List.mem_cons] at hv
      rcases hv with rfl | hrest
      · exact ⟨[], e :: rest, rfl, rfl, ⟨he, Or.inr ⟨hve, hr⟩⟩⟩
      · obtain ⟨w₁, w₂, heq, h1, h2⟩ := ih hr hrest
        exact ⟨e :: w₁, w₂, by rw [heq]; rfl, ⟨he, Or.inr ⟨hve, h1⟩⟩, h2⟩
private theorem exists_simpleWalk_of_walk {n E : Nat} (G : FinGraph n E) (Eset : Fin E → Bool)
    {a b : Fin n} {w : List (Fin E)} (hw : isWalk G Eset a b w) :
    ∃ p, isSimpleWalk G Eset a b p ∧ p.length ≤ w.length ∧
      (∀ e, e ∈ p → e ∈ w) ∧ (∀ v, v ∈ walkVerts G a p → v ∈ walkVerts G a w) := by
  suffices hstrong : ∀ k (a : Fin n) (w : List (Fin E)),
      w.length ≤ k → isWalk G Eset a b w →
      ∃ p, isSimpleWalk G Eset a b p ∧ p.length ≤ w.length ∧
        (∀ e, e ∈ p → e ∈ w) ∧ (∀ v, v ∈ walkVerts G a p → v ∈ walkVerts G a w) by
    exact hstrong w.length a w (Nat.le_refl _) hw
  intro k
  induction k with
  | zero =>
    intro a w hlen hw
    cases w with
    | nil => exact ⟨[], ⟨hw, by simp [walkVerts]⟩, Nat.le_refl _, fun _ h => h, fun _ h => h⟩
    | cons _ _ => simp at hlen
  | succ k' ih =>
    intro a w hlen hw
    cases w with
    | nil => exact ⟨[], ⟨hw, by simp [walkVerts]⟩, Nat.le_refl _, fun _ h => h, fun _ h => h⟩
    | cons e rest =>
      have hrest_len : rest.length ≤ k' := by simp at hlen; omega
      rcases hw with ⟨he, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
      · obtain ⟨p', ⟨hp'w, hp'nd⟩, hp'len, hp'e, hp'v⟩ := ih (vEp G e) rest hrest_len hr
        by_cases ha_in : a ∈ walkVerts G (vEp G e) p'
        · obtain ⟨w₁, w₂, heq, h1, h2⟩ := walk_split_at G Eset hp'w ha_in
          have hw₂_len : w₂.length ≤ k' := by
            have : p'.length = w₁.length + w₂.length := by rw [heq, List.length_append]
            omega
          obtain ⟨p, hp, hplen, hpe, hpv⟩ := ih a w₂ hw₂_len h2
          have hw₂_le_rest : w₂.length ≤ rest.length := by
            have : p'.length = w₁.length + w₂.length := by rw [heq, List.length_append]
            omega
          refine ⟨p, hp, by simp; omega, ?_, ?_⟩
          · intro e' he'
            exact List.mem_cons_of_mem e (hp'e e' (by rw [heq]; exact List.mem_append_right _ (hpe e' he')))
          · intro v hv'
            have hv_p' : v ∈ walkVerts G (vEp G e) p' := by
              rw [heq, walkVerts_append G Eset h1]
              exact List.mem_append_right _ (hpv v hv')
            simp only [walkVerts, edgeOther_uEp G e hu]
            exact List.mem_cons_of_mem a (hp'v v hv_p')
        · refine ⟨e :: p', ⟨⟨he, Or.inl ⟨hu, hp'w⟩⟩, ?_⟩, by simp; omega, ?_, ?_⟩
          · simp only [walkVerts, edgeOther_uEp G e hu]
            exact List.nodup_cons.mpr ⟨ha_in, hp'nd⟩
          · intro e' he'
            rcases List.mem_cons.mp he' with rfl | ht
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem e (hp'e e' ht)
          · intro v hv'
            simp only [walkVerts, edgeOther_uEp G e hu, List.mem_cons] at hv' ⊢
            rcases hv' with rfl | ht
            · exact Or.inl rfl
            · exact Or.inr (hp'v v ht)
      · obtain ⟨p', ⟨hp'w, hp'nd⟩, hp'len, hp'e, hp'v⟩ := ih (uEp G e) rest hrest_len hr
        by_cases ha_in : a ∈ walkVerts G (uEp G e) p'
        · obtain ⟨w₁, w₂, heq, h1, h2⟩ := walk_split_at G Eset hp'w ha_in
          have hw₂_len : w₂.length ≤ k' := by
            have : p'.length = w₁.length + w₂.length := by rw [heq, List.length_append]
            omega
          obtain ⟨p, hp, hplen, hpe, hpv⟩ := ih a w₂ hw₂_len h2
          have hw₂_le_rest : w₂.length ≤ rest.length := by
            have : p'.length = w₁.length + w₂.length := by rw [heq, List.length_append]
            omega
          refine ⟨p, hp, by simp; omega, ?_, ?_⟩
          · intro e' he'
            exact List.mem_cons_of_mem e (hp'e e' (by rw [heq]; exact List.mem_append_right _ (hpe e' he')))
          · intro v hv'
            have hv_p' : v ∈ walkVerts G (uEp G e) p' := by
              rw [heq, walkVerts_append G Eset h1]
              exact List.mem_append_right _ (hpv v hv')
            simp only [walkVerts, edgeOther_vEp G e hv]
            exact List.mem_cons_of_mem a (hp'v v hv_p')
        · refine ⟨e :: p', ⟨⟨he, Or.inr ⟨hv, hp'w⟩⟩, ?_⟩, by simp; omega, ?_, ?_⟩
          · simp only [walkVerts, edgeOther_vEp G e hv]
            exact List.nodup_cons.mpr ⟨ha_in, hp'nd⟩
          · intro e' he'
            rcases List.mem_cons.mp he' with rfl | ht
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem e (hp'e e' ht)
          · intro v hv'
            simp only [walkVerts, edgeOther_vEp G e hv, List.mem_cons] at hv' ⊢
            rcases hv' with rfl | ht
            · exact Or.inl rfl
            · exact Or.inr (hp'v v ht)
/-- Complete validity of a Delfosse–Nickerson UF trace `tr`:
    1. `ufValidTrace tr` (half-edge growth rule & halting with no active clusters);
    2. `comp t` is exact connectivity of the merge forest `F t`;
    3. `F t` is acyclic (unique simple walks between any two vertices). -/
def ufForestValid {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) : Prop :=
  ufValidTrace tr ∧
  (∀ t x y, tr.comp t x y = true ↔ ∃ w, isWalk G (tr.F t) x y w) ∧
  (∀ t x y p₁ p₂, isSimpleWalk G (tr.F t) x y p₁ → isSimpleWalk G (tr.F t) x y p₂ → p₁ = p₂)
private theorem F_mono_le {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (e : Fin E) :
    tr.F t₁ e = true → tr.F t₂ e = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => exact id
  | succ j ih => intro h; exact tr.F_mono _ e (ih h)
private theorem comp_mono_le {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (x y : Fin n) :
    tr.comp t₁ x y = true → tr.comp t₂ x y = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => exact id
  | succ j ih => intro h; exact tr.comp_mono _ x y (ih h)
/-- A predicate `P : Fin n → Bool` is **contiguous** along a walk `w` starting at `x`
    if once `P` becomes `true` and then `false`, it never becomes `true` again. -/
def walkContiguous {n E : Nat} (G : FinGraph n E) (P : Fin n → Bool) (x : Fin n) (w : List (Fin E)) : Prop :=
  ∀ w₁ w₂ w₃ u v, w = w₁ ++ w₂ ++ w₃ →
    isWalk G (fun _ => true) x u w₁ →
    isWalk G (fun _ => true) u v w₂ →
    P u = true → P v = true →
    ∀ z, z ∈ walkVerts G u w₂ → P z = true
private theorem forest_cluster_contiguity {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (hf : ufForestValid tr) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (vA : Fin n) {a b : Fin n} {p : List (Fin E)}
    (hp : isSimpleWalk G (tr.F t₂) a b p) :
    walkContiguous G (fun v => tr.comp t₁ vA v) a p := by
  intro w₁ w₂ w₃ u v heq h1 h2 hu hv z hz
  have hsplit : ∀ {x y : Fin n} {l₁ l₂ : List (Fin E)},
      isWalk G (tr.F t₂) x y (l₁ ++ l₂) →
      ∀ {m : Fin n}, isWalk G (fun _ => true) x m l₁ →
      isWalk G (tr.F t₂) x m l₁ ∧ isWalk G (tr.F t₂) m y l₂ := by
    intro x y l₁
    induction l₁ generalizing x with
    | nil =>
      intro l₂ hwalk m hm
      simp only [isWalk] at hm; subst hm
      exact ⟨rfl, hwalk⟩
    | cons e rest ih =>
      intro l₂ hwalk m hm
      rcases hwalk with ⟨he, ⟨hue, hr⟩ | ⟨hve, hr⟩⟩
      · rcases hm with ⟨_, ⟨_, hmr⟩ | ⟨hvm, _⟩⟩
        · have ⟨hL, hR⟩ := ih hr hmr
          exact ⟨⟨he, Or.inl ⟨hue, hL⟩⟩, hR⟩
        · exact absurd (hue.trans hvm.symm) (G.ep_ne e)
      · rcases hm with ⟨_, ⟨hum, _⟩ | ⟨_, hmr⟩⟩
        · exact absurd (hum.trans hve.symm) (G.ep_ne e)
        · have ⟨hL, hR⟩ := ih hr hmr
          exact ⟨⟨he, Or.inr ⟨hve, hL⟩⟩, hR⟩
  have hp' : isWalk G (tr.F t₂) a b (w₁ ++ (w₂ ++ w₃)) := by rw [← List.append_assoc, ← heq]; exact hp.1
  have ⟨hp1, h23⟩ := hsplit hp' h1
  have hw₂_walk : isWalk G (tr.F t₂) u v w₂ := (hsplit h23 h2).1
  have hw₂_nd : (walkVerts G u w₂).Nodup := by
    have hnd := hp.2
    rw [heq, List.append_assoc] at hnd
    rw [walkVerts_append G (tr.F t₂) hp1] at hnd
    have hnd23 : (walkVerts G u (w₂ ++ w₃)).Nodup := (List.nodup_append.mp hnd).2.1
    rw [walkVerts_append G (tr.F t₂) hw₂_walk] at hnd23
    have hv_head : ∀ (l : List (Fin E)), ∃ tail, walkVerts G v l = v :: tail := fun l => by
      cases l <;> exact ⟨_, rfl⟩
    obtain ⟨tail, htail⟩ := hv_head w₃
    rw [htail] at hnd23
    have hdl : ∀ {x : Fin n} (l : List (Fin E)), isWalk G (tr.F t₂) x v l →
        walkVerts G x l = (walkVerts G x l).dropLast ++ [v] := by
      intro x l
      induction l generalizing x with
      | nil => intro hw; simp only [isWalk] at hw; subst hw; simp [walkVerts]
      | cons e rest ih =>
        intro hw
        rcases hw with ⟨_, ⟨hu', hr⟩ | ⟨hv', hr⟩⟩
        · simp only [walkVerts, edgeOther_uEp G e hu']
          have hne : walkVerts G (vEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
          rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ← ih hr]
        · simp only [walkVerts, edgeOther_vEp G e hv']
          have hne : walkVerts G (uEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
          rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ← ih hr]
    rw [hdl w₂ hw₂_walk]
    have ⟨hnd_dl, _, hdisj⟩ := List.nodup_append.mp hnd23
    rw [List.nodup_append]
    refine ⟨hnd_dl, by simp, fun x hx y hy => ?_⟩
    simp only [List.mem_singleton] at hy
    rw [hy]
    exact hdisj x hx v List.mem_cons_self
  have huv : tr.comp t₁ u v = true :=
    tr.comp_trans t₁ u vA v (by rw [tr.comp_symm]; exact hu) hv
  obtain ⟨w_q, hw_q⟩ := (hf.2.1 t₁ u v).mp huv
  obtain ⟨q, hq_simp, _, _, _⟩ := exists_simpleWalk_of_walk G (tr.F t₁) hw_q
  have hq_t2 : isSimpleWalk G (tr.F t₂) u v q :=
    ⟨isWalk_mono G (F_mono_le tr hle) hq_simp.1, hq_simp.2⟩
  have hw₂_eq_q : w₂ = q := hf.2.2 t₂ u v w₂ q ⟨hw₂_walk, hw₂_nd⟩ hq_t2
  subst hw₂_eq_q
  obtain ⟨q₁, _, _, hq₁, _⟩ := walk_split_at G (tr.F t₁) hq_simp.1 hz
  have huz : tr.comp t₁ u z = true := (hf.2.1 t₁ u z).mpr ⟨q₁, hq₁⟩
  exact tr.comp_trans t₁ vA u z hu huz
/-- Count of edges along walk `w` starting at `x` whose endpoints cross predicate `P` (one `true`, one `false`). -/
def walkCrossCount {n E : Nat} (G : FinGraph n E) (P : Fin n → Bool) :
    Fin n → List (Fin E) → Nat
  | _, [] => 0
  | x, e :: rest =>
    let y := edgeOther G e x
    (if P x != P y then 1 else 0) + walkCrossCount G P y rest
private theorem walkCrossCount_eq_zero_of_all_false {n E : Nat} (G : FinGraph n E) (P : Fin n → Bool)
    (y : Fin n) (w : List (Fin E)) (hall : ∀ z, z ∈ walkVerts G y w → P z = false) :
    walkCrossCount G P y w = 0 := by
  induction w generalizing y with
  | nil => rfl
  | cons e' r' ihr =>
    unfold walkCrossCount
    have hy_f : P y = false := hall y (walkVerts_head G y (e' :: r'))
    have hy'_f : P (edgeOther G e' y) = false :=
      hall (edgeOther G e' y) (by simp only [walkVerts]; exact List.mem_cons_of_mem y (walkVerts_head G _ r'))
    have hr'_all : ∀ z, z ∈ walkVerts G (edgeOther G e' y) r' → P z = false :=
      fun z hz => hall z (by simp only [walkVerts]; exact List.mem_cons_of_mem y hz)
    dsimp only
    rw [hy_f, hy'_f, ihr (edgeOther G e' y) hr'_all]
    simp
private theorem walkCrossCount_le_of_contiguous {n E : Nat} (G : FinGraph n E) (P : Fin n → Bool)
    (x : Fin n) (w : List (Fin E))
    (hw : isWalk G (fun _ => true) x (walkVerts G x w |>.getLast (by cases w <;> simp [walkVerts])) w)
    (hcont : walkContiguous G P x w) :
    walkCrossCount G P x w ≤ if P x then 1 else 2 := by
  induction w generalizing x with
  | nil => simp [walkCrossCount]
  | cons e rest ih =>
    have hstep : isWalk G (fun _ => true) x (edgeOther G e x) [e] := by
      rcases hw with ⟨_, ⟨hu, _⟩ | ⟨hv, _⟩⟩
      · rw [edgeOther_uEp G e hu]; exact ⟨rfl, Or.inl ⟨hu, rfl⟩⟩
      · rw [edgeOther_vEp G e hv]; exact ⟨rfl, Or.inr ⟨hv, rfl⟩⟩
    have hrest_walk : isWalk G (fun _ => true) (edgeOther G e x)
        (walkVerts G (edgeOther G e x) rest |>.getLast (by cases rest <;> simp [walkVerts])) rest := by
      rcases hw with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
      · simp only [walkVerts, edgeOther_uEp G e hu] at hr ⊢
        have hne : walkVerts G (vEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
        rw [List.getLast_cons hne] at hr
        exact hr
      · simp only [walkVerts, edgeOther_vEp G e hv] at hr ⊢
        have hne : walkVerts G (uEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
        rw [List.getLast_cons hne] at hr
        exact hr
    have hcont_rest : walkContiguous G P (edgeOther G e x) rest := by
      intro w₁ w₂ w₃ u v heq h1 h2 hu hv z hz
      exact hcont (e :: w₁) w₂ w₃ u v (by rw [heq]; rfl) (isWalk_append G _ hstep h1) h2 hu hv z hz
    have hih := ih (edgeOther G e x) hrest_walk hcont_rest
    unfold walkCrossCount
    dsimp only
    cases hpx : P x <;> cases hpy : P (edgeOther G e x)
    · simp only [hpy, Bool.false_eq_true, ↓reduceIte] at hih
      simp; omega
    · simp only [hpy, ↓reduceIte] at hih
      simp; omega
    · have hall_false : ∀ z, z ∈ walkVerts G (edgeOther G e x) rest → P z = false := by
        intro z hz
        cases hpz : P z
        · rfl
        · obtain ⟨w₁, w₂, heq, h1, _⟩ := walk_split_at G (fun _ => true) hrest_walk hz
          have hP_y := hcont [] (e :: w₁) w₂ x z (by rw [heq]; rfl) rfl
            (isWalk_append G _ hstep h1) hpx hpz (edgeOther G e x) (by
              simp only [walkVerts]
              exact List.mem_cons_of_mem x (walkVerts_head G (edgeOther G e x) w₁))
          rw [hpy] at hP_y; cases hP_y
      rw [walkCrossCount_eq_zero_of_all_false G P _ rest hall_false]
      simp
    · simp only [hpy, ↓reduceIte] at hih
      simp; omega
/-- Pairwise distinct `t₀`-clusters for a list of representatives. -/
def pairwiseDisjComp {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t₀ : Nat) : List (Fin n) → Prop
  | [] => True
  | v :: rest => (∀ u ∈ rest, tr.comp t₀ v u = false) ∧ pairwiseDisjComp tr t₀ rest
/-- Membership in the union of `t₀`-clusters represented by `reps`. -/
def inAnyComp {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t₀ : Nat) (reps : List (Fin n)) (w : Fin n) : Bool :=
  reps.any (fun vA => tr.comp t₀ vA w)
private theorem uf_sweep_at_step_aux {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t₀ : Nat) (hp1 : t₀ = 0 ∨ Part1At tr t₀)
    (reps : List (Fin n))
    (hact : ∀ vA ∈ reps, ufActive tr t₀ vA = true)
    (hdisj : pairwiseDisjComp tr t₀ reps)
    (H : Subgraph G)
    (hinter : ∀ vA ∈ reps, ∃ w, tr.comp t₀ vA w = true ∧ H.V w = true) :
    ∃ H' : Subgraph G,
      (∀ v, H.V v = true → H'.V v = true) ∧
      (∀ e, H.Eset e = true → H'.Eset e = true) ∧
      (∀ v, H'.V v = true → H.V v = false → inAnyComp tr t₀ reps v = true) ∧
      (∀ e, H'.Eset e = true → H.Eset e = false → tr.F t₀ e = true ∨ N e = true) ∧
      subCompMeets H' H.V ∧
      nonErrCount H' N + 2 * HCredit tr t₀ H.V ≤ nonErrCount H N + 2 * HCredit tr t₀ H'.V ∧
      HCredit tr t₀ (fun w => H'.V w && inAnyComp tr t₀ reps w) + reps.length ≤
        HCredit tr (t₀ + 1) (fun w => H'.V w && inAnyComp tr t₀ reps w) := by
  induction reps generalizing H with
  | nil =>
    refine ⟨H, fun _ h => h, fun _ h => h, (fun _ h1 h2 => by rw [h1] at h2; cases h2),
      (fun _ h1 h2 => by rw [h1] at h2; cases h2),
      fun x hx => ⟨x, [], hx, rfl⟩, Nat.le_refl _, ?_⟩
    simp only [inAnyComp, List.any_nil, Bool.and_false, List.length_nil, Nat.add_zero]
    exact HCredit_mono tr (Nat.le_add_right t₀ 1) _
  | cons vA rest ih =>
    have hvA_act : ufActive tr t₀ vA = true := hact vA List.mem_cons_self
    have hvA_inter : ∃ w, tr.comp t₀ vA w = true ∧ H.V w = true := hinter vA List.mem_cons_self
    obtain ⟨H₁, hV1, hE1, hVnew1, hEnew1, hmeets1, hbal1, hinc1⟩ :=
      chronological_coverage_step tr t₀ hp1 vA hvA_act H hvA_inter
    have hrest_act : ∀ vB ∈ rest, ufActive tr t₀ vB = true :=
      fun vB hvB => hact vB (List.mem_cons_of_mem vA hvB)
    have hrest_inter : ∀ vB ∈ rest, ∃ w, tr.comp t₀ vB w = true ∧ H₁.V w = true := by
      intro vB hvB
      obtain ⟨w, hwB, hwH⟩ := hinter vB (List.mem_cons_of_mem vA hvB)
      exact ⟨w, hwB, hV1 w hwH⟩
    obtain ⟨H₂, hV2, hE2, hVnew2, hEnew2, hmeets2, hbal2, hinc2⟩ :=
      ih hrest_act hdisj.2 H₁ hrest_inter
    have hA_disj_rest : ∀ w, !(tr.comp t₀ vA w && inAnyComp tr t₀ rest w) = true := by
      intro w
      cases h1 : tr.comp t₀ vA w
      · rfl
      · cases h2 : inAnyComp tr t₀ rest w
        · rfl
        · unfold inAnyComp at h2
          obtain ⟨vB, hvB_mem, hvB_w⟩ := List.any_eq_true.mp h2
          have hAB := tr.comp_trans t₀ vA w vB h1 (by rw [tr.comp_symm]; exact hvB_w)
          have hne := hdisj.1 vB hvB_mem
          rw [hne] at hAB; cases hAB
    have hH2_A : (fun w => H₂.V w && tr.comp t₀ vA w) = (fun w => H₁.V w && tr.comp t₀ vA w) := by
      funext w
      cases hwA : tr.comp t₀ vA w
      · simp
      · cases hw1 : H₁.V w
        · cases hw2 : H₂.V w
          · rfl
          · have hrest_w := hVnew2 w hw2 hw1
            have hd := hA_disj_rest w
            rw [hwA, hrest_w] at hd; cases hd
        · rw [hV2 w hw1]
    refine ⟨H₂, fun v hv => hV2 v (hV1 v hv), fun e he => hE2 e (hE1 e he), ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv2 hv0
      cases hv1 : H₁.V v
      · have hr := hVnew2 v hv2 hv1
        unfold inAnyComp at hr ⊢
        simp [hr]
      · have ha := hVnew1 v hv1 hv0
        unfold inAnyComp
        simp [ha]
    · intro e he2 he0
      cases he1 : H₁.Eset e
      · exact hEnew2 e he2 he1
      · exact hEnew1 e he1 he0
    · intro x hx
      obtain ⟨z, w2, hz, hw2⟩ := hmeets2 x hx
      obtain ⟨y, w1, hy, hw1⟩ := hmeets1 z hz
      exact ⟨y, w2 ++ w1, hy, isWalk_append G _ hw2 (isWalk_mono G hE2 hw1)⟩
    · omega
    · have hsplit_eq : (fun w => H₂.V w && inAnyComp tr t₀ (vA :: rest) w)
          = (fun w => (H₂.V w && tr.comp t₀ vA w) || (H₂.V w && inAnyComp tr t₀ rest w)) := by
        funext w; unfold inAnyComp; simp only [List.any_cons]
        cases H₂.V w <;> cases tr.comp t₀ vA w <;> cases rest.any (fun v => tr.comp t₀ v w) <;> rfl
      have hdisj_H2 : ∀ w, !((H₂.V w && tr.comp t₀ vA w) && (H₂.V w && inAnyComp tr t₀ rest w)) = true := by
        intro w; have hd := hA_disj_rest w
        cases h1 : H₂.V w <;> cases h2 : tr.comp t₀ vA w <;> cases h3 : inAnyComp tr t₀ rest w <;> simp_all
      rw [hsplit_eq, HCredit_additive tr t₀ _ _ hdisj_H2, HCredit_additive tr (t₀ + 1) _ _ hdisj_H2, hH2_A]
      simp only [List.length_cons]
      omega
private theorem uf_sweep_at_step {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t₀ : Nat) (hp1 : t₀ = 0 ∨ Part1At tr t₀)
    (reps : List (Fin n))
    (hact : ∀ vA ∈ reps, ufActive tr t₀ vA = true)
    (hdisj : pairwiseDisjComp tr t₀ reps)
    (H : Subgraph G)
    (hinter : ∀ vA ∈ reps, ∃ w, tr.comp t₀ vA w = true ∧ H.V w = true) :
    ∃ H' : Subgraph G,
      (∀ v, H.V v = true → H'.V v = true) ∧
      (∀ e, H.Eset e = true → H'.Eset e = true) ∧
      (∀ v, H'.V v = true → H.V v = false → inAnyComp tr t₀ reps v = true) ∧
      (∀ e, H'.Eset e = true → H.Eset e = false → tr.F t₀ e = true ∨ N e = true) ∧
      subCompMeets H' H.V ∧
      nonErrCount H' N + 2 * HCredit tr t₀ H.V ≤ nonErrCount H N + 2 * HCredit tr t₀ H'.V ∧
      HCredit tr t₀ H'.V + reps.length ≤ HCredit tr (t₀ + 1) H'.V := by
  obtain ⟨H', hV, hE, hVnew, hEnew, hmeets, hbal, hinc⟩ :=
    uf_sweep_at_step_aux tr t₀ hp1 reps hact hdisj H hinter
  refine ⟨H', hV, hE, hVnew, hEnew, hmeets, hbal, ?_⟩
  have hpart : H'.V = (fun w => (H'.V w && inAnyComp tr t₀ reps w) || (H'.V w && !inAnyComp tr t₀ reps w)) := by
    funext w; cases H'.V w <;> cases inAnyComp tr t₀ reps w <;> rfl
  have hd : ∀ w, !((H'.V w && inAnyComp tr t₀ reps w) && (H'.V w && !inAnyComp tr t₀ reps w)) = true := by
    intro w; cases H'.V w <;> cases inAnyComp tr t₀ reps w <;> rfl
  have hmono_rest := HCredit_mono tr (Nat.le_add_right t₀ 1) (fun w => H'.V w && !inAnyComp tr t₀ reps w)
  have hadd0 := HCredit_additive tr t₀ (fun w => H'.V w && inAnyComp tr t₀ reps w) (fun w => H'.V w && !inAnyComp tr t₀ reps w) hd
  have hadd1 := HCredit_additive tr (t₀ + 1) (fun w => H'.V w && inAnyComp tr t₀ reps w) (fun w => H'.V w && !inAnyComp tr t₀ reps w) hd
  rw [← hpart] at hadd0 hadd1
  omega
private theorem uf_edge_growth_ge_two {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (hval : ufValidTrace tr) (t_max : Nat) (e : Fin E)
    (hfull : tr.F t_max e = true) :
    2 ≤ (List.range t_max).foldl (fun acc t' => acc + ufDeltaG tr t' e) 0 := by
  have hle : ∀ t, tr.g t e ≤ (List.range t).foldl (fun acc t' => acc + ufDeltaG tr t' e) 0 := by
    intro t
    induction t with
    | zero => simp [tr.g_zero]
    | succ t ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hg := hval.1 t e
      omega
  have hg2 := tr.F_full t_max e hfull
  have := hle t_max
  omega
private theorem walkCrossCount_append {n E : Nat} (G : FinGraph n E) (P : Fin n → Bool)
    (x y : Fin n) (w₁ w₂ : List (Fin E))
    (h1 : isWalk G (fun _ => true) x y w₁) :
    walkCrossCount G P x (w₁ ++ w₂) = walkCrossCount G P x w₁ + walkCrossCount G P y w₂ := by
  induction w₁ generalizing x with
  | nil =>
    simp only [isWalk] at h1; subst h1; simp [walkCrossCount]
  | cons e rest ih =>
    rcases h1 with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
    · simp only [List.cons_append, walkCrossCount, edgeOther_uEp G e hu]
      rw [ih (vEp G e) hr]; omega
    · simp only [List.cons_append, walkCrossCount, edgeOther_vEp G e hv]
      rw [ih (uEp G e) hr]; omega
private theorem walkCrossCount_reverse {n E : Nat} (G : FinGraph n E) (P : Fin n → Bool)
    (x y : Fin n) (w : List (Fin E))
    (hw : isWalk G (fun _ => true) x y w) :
    walkCrossCount G P y w.reverse = walkCrossCount G P x w := by
  induction w generalizing x with
  | nil =>
    simp only [isWalk] at hw; subst hw; simp [walkCrossCount]
  | cons e rest ih =>
    rcases hw with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
    · have hrev := isWalk_reverse G (fun _ => true) hr
      simp only [List.reverse_cons]
      rw [walkCrossCount_append G P y (vEp G e) rest.reverse [e] hrev]
      rw [ih (vEp G e) hr]
      simp only [walkCrossCount, edgeOther_uEp G e hu, edgeOther_vEp G e rfl]
      rw [← hu]
      cases P (uEp G e) <;> cases P (vEp G e) <;> simp <;> omega
    · have hrev := isWalk_reverse G (fun _ => true) hr
      simp only [List.reverse_cons]
      rw [walkCrossCount_append G P y (uEp G e) rest.reverse [e] hrev]
      rw [ih (uEp G e) hr]
      simp only [walkCrossCount, edgeOther_vEp G e hv, edgeOther_uEp G e rfl]
      rw [← hv]
      cases P (uEp G e) <;> cases P (vEp G e) <;> simp <;> omega
/-- Deduplicated list of representatives of distinct `t₀`-clusters among `vs` satisfying `pred`. -/
def dedupCompReps {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t₀ : Nat) (pred : Fin n → Bool) : List (Fin n) → List (Fin n)
  | [] => []
  | v :: rest =>
    let r := dedupCompReps tr t₀ pred rest
    if pred v && !inAnyComp tr t₀ r v then v :: r else r
private theorem dedupCompReps_prop {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t₀ : Nat) (pred : Fin n → Bool) (vs : List (Fin n)) :
    (∀ v ∈ dedupCompReps tr t₀ pred vs, v ∈ vs ∧ pred v = true) ∧
    pairwiseDisjComp tr t₀ (dedupCompReps tr t₀ pred vs) ∧
    (∀ v ∈ vs, pred v = true → inAnyComp tr t₀ (dedupCompReps tr t₀ pred vs) v = true) := by
  induction vs with
  | nil => simp [dedupCompReps, pairwiseDisjComp]
  | cons x rest ih =>
    rcases ih with ⟨hmem, hdisj, hcov⟩
    unfold dedupCompReps
    generalize dedupCompReps tr t₀ pred rest = r at hmem hdisj hcov ⊢
    cases hp : pred x
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun v hv => ⟨List.mem_cons_of_mem x (hmem v hv).1, (hmem v hv).2⟩, hdisj, ?_⟩
      intro v hv hpv
      rcases List.mem_cons.mp hv with rfl | hvr
      · rw [hp] at hpv; cases hpv
      · exact hcov v hvr hpv
    · cases hin : inAnyComp tr t₀ r x
      · simp only [hin, Bool.not_false, Bool.and_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hvr
          · exact ⟨List.mem_cons_self, hp⟩
          · exact ⟨List.mem_cons_of_mem x (hmem v hvr).1, (hmem v hvr).2⟩
        · refine ⟨?_, hdisj⟩
          intro u hu
          cases hc : tr.comp t₀ x u
          · rfl
          · have : inAnyComp tr t₀ r x = true := by
              unfold inAnyComp
              exact List.any_eq_true.mpr ⟨u, hu, by rw [tr.comp_symm]; exact hc⟩
            rw [hin] at this; cases this
        · intro v hv hpv
          rcases List.mem_cons.mp hv with rfl | hvr
          · unfold inAnyComp; simp [tr.comp_refl]
          · have h1 := hcov v hvr hpv
            unfold inAnyComp at h1 ⊢; simp [h1]
      · simp only [hin, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun v hv => ⟨List.mem_cons_of_mem x (hmem v hv).1, (hmem v hv).2⟩, hdisj, ?_⟩
        intro v hv hpv
        rcases List.mem_cons.mp hv with rfl | hvr
        · exact hin
        · exact hcov v hvr hpv
private theorem walk_ufDeltaG_le_cross_sum {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t₀ : Nat) (Allowed : Fin n → Bool)
    (x y : Fin n) (w : List (Fin E))
    (hw : isWalk G (fun _ => true) x y w)
    (reps : List (Fin n))
    (hcov : ∀ v ∈ walkVerts G x w, ufActive tr t₀ v = true → Allowed v = true →
      inAnyComp tr t₀ reps v = true) :
    w.foldl (fun acc e => acc + ufDeltaG tr t₀ e) 0
      ≤ reps.foldl (fun acc vA => acc + walkCrossCount G (tr.comp t₀ vA) x w) 0 +
        w.foldl (fun acc e => acc +
          if tr.comp t₀ (uEp G e) (vEp G e) then 0
          else (if ufActive tr t₀ (uEp G e) && !Allowed (uEp G e) then 1 else 0) +
               (if ufActive tr t₀ (vEp G e) && !Allowed (vEp G e) then 1 else 0)) 0 := by
  have hsingle : ∀ (a b : Fin n),
      a ∈ walkVerts G x w → tr.comp t₀ a b = false →
      (if ufActive tr t₀ a && Allowed a then 1 else 0)
        ≤ reps.foldl (fun acc vA => acc + if (tr.comp t₀ vA a != tr.comp t₀ vA b) then 1 else 0) 0 := by
    intro a b ha hnc
    cases hact : ufActive tr t₀ a
    · simp
    · cases hal : Allowed a
      · simp
      · simp only [Bool.and_true, ↓reduceIte]
        have hin := hcov a ha hact hal
        unfold inAnyComp at hin
        obtain ⟨vA, hvA_mem, hvA_a⟩ := List.any_eq_true.mp hin
        have hvA_b : tr.comp t₀ vA b = false := by
          cases hb : tr.comp t₀ vA b
          · rfl
          · have := tr.comp_trans t₀ a vA b (by rw [tr.comp_symm]; exact hvA_a) hb
            rw [hnc] at this; cases this
        have hpos : ∀ (l : List (Fin n)), vA ∈ l →
            1 ≤ l.foldl (fun acc v => acc + if (tr.comp t₀ v a != tr.comp t₀ v b) then 1 else 0) 0 := by
          intro l hl
          induction l with
          | nil => cases hl
          | cons z tz ihz =>
            rw [foldl_add_cons]
            rcases List.mem_cons.mp hl with rfl | htz
            · rw [hvA_a, hvA_b]; simp
            · have := ihz htz; omega
        exact hpos reps hvA_mem
  have hboth : ∀ (a b : Fin n),
      a ∈ walkVerts G x w → b ∈ walkVerts G x w → tr.comp t₀ a b = false →
      (if ufActive tr t₀ a && Allowed a then 1 else 0) +
      (if ufActive tr t₀ b && Allowed b then 1 else 0)
        ≤ reps.foldl (fun acc vA => acc + if (tr.comp t₀ vA a != tr.comp t₀ vA b) then 1 else 0) 0 := by
    intro a b ha hb hnc
    cases h1 : (ufActive tr t₀ a && Allowed a)
    · cases h2 : (ufActive tr t₀ b && Allowed b)
      · simp
      · have hact_b := (Bool.and_eq_true_iff.mp h2).1
        have hal_b := (Bool.and_eq_true_iff.mp h2).2
        have hsb := hsingle b a hb (by rw [tr.comp_symm]; exact hnc)
        have hsym : reps.foldl (fun acc vA => acc + if (tr.comp t₀ vA b != tr.comp t₀ vA a) then 1 else 0) 0
            = reps.foldl (fun acc vA => acc + if (tr.comp t₀ vA a != tr.comp t₀ vA b) then 1 else 0) 0 := by
          apply congrArg (fun f => reps.foldl f 0); funext acc vA
          cases tr.comp t₀ vA a <;> cases tr.comp t₀ vA b <;> rfl
        rw [hsym] at hsb; simp only [hact_b, hal_b, Bool.and_true, ↓reduceIte] at hsb
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hsb
    · cases h2 : (ufActive tr t₀ b && Allowed b)
      · have hact_a := (Bool.and_eq_true_iff.mp h1).1
        have hal_a := (Bool.and_eq_true_iff.mp h1).2
        have hsa := hsingle a b ha hnc
        simp only [hact_a, hal_a, Bool.and_true, ↓reduceIte] at hsa
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hsa
      · have hact_a := (Bool.and_eq_true_iff.mp h1).1
        have hal_a := (Bool.and_eq_true_iff.mp h1).2
        have hact_b := (Bool.and_eq_true_iff.mp h2).1
        have hal_b := (Bool.and_eq_true_iff.mp h2).2
        obtain ⟨vA, hvA_mem, hvA_a⟩ := List.any_eq_true.mp (hcov a ha hact_a hal_a)
        obtain ⟨vB, hvB_mem, hvB_b⟩ := List.any_eq_true.mp (hcov b hb hact_b hal_b)
        have hvA_b : tr.comp t₀ vA b = false := by
          cases hc : tr.comp t₀ vA b
          · rfl
          · have := tr.comp_trans t₀ a vA b (by rw [tr.comp_symm]; exact hvA_a) hc
            rw [hnc] at this; cases this
        have hvB_a : tr.comp t₀ vB a = false := by
          cases hc : tr.comp t₀ vB a
          · rfl
          · have := tr.comp_trans t₀ a vB b (by rw [tr.comp_symm]; exact hc) hvB_b
            rw [hnc] at this; cases this
        have hne : vA ≠ vB := by intro h; subst h; rw [hvA_a] at hvB_a; cases hvB_a
        have htwo : ∀ (l : List (Fin n)), vA ∈ l → vB ∈ l →
            2 ≤ l.foldl (fun acc v => acc + if (tr.comp t₀ v a != tr.comp t₀ v b) then 1 else 0) 0 := by
          intro l hA hB
          induction l with
          | nil => cases hA
          | cons z tz ihz =>
            rw [foldl_add_cons]
            rcases List.mem_cons.mp hA with rfl | hAt
            · rcases List.mem_cons.mp hB with rfl | hBt
              · exact absurd rfl hne
              · have h1B : 1 ≤ tz.foldl (fun acc v => acc + if (tr.comp t₀ v a != tr.comp t₀ v b) then 1 else 0) 0 := by
                  clear hne ihz hA hB
                  induction tz with
                  | nil => cases hBt
                  | cons u tu ihu =>
                    rw [foldl_add_cons]
                    rcases List.mem_cons.mp hBt with rfl | hu
                    · rw [hvB_a, hvB_b]; simp
                    · have := ihu hu; omega
                rw [hvA_a, hvA_b]; exact Nat.add_le_add_left h1B 1
            · rcases List.mem_cons.mp hB with rfl | hBt
              · have h1A : 1 ≤ tz.foldl (fun acc v => acc + if (tr.comp t₀ v a != tr.comp t₀ v b) then 1 else 0) 0 := by
                  clear hne ihz hA hB
                  induction tz with
                  | nil => cases hAt
                  | cons u tu ihu =>
                    rw [foldl_add_cons]
                    rcases List.mem_cons.mp hAt with rfl | hu
                    · rw [hvA_a, hvA_b]; simp
                    · have := ihu hu; omega
                rw [hvB_a, hvB_b]; exact Nat.add_le_add_left h1A 1
              · have := ihz hAt hBt; omega
        simp only [↓reduceIte]
        exact htwo reps hvA_mem hvB_mem
  suffices hgen : ∀ (x₀ : Fin n) (w₀ : List (Fin E)),
      isWalk G (fun _ => true) x₀ y w₀ →
      (∀ z ∈ walkVerts G x₀ w₀, z ∈ walkVerts G x w) →
      w₀.foldl (fun acc e => acc + ufDeltaG tr t₀ e) 0
        ≤ reps.foldl (fun acc vA => acc + walkCrossCount G (tr.comp t₀ vA) x₀ w₀) 0 +
          w₀.foldl (fun acc e => acc +
            if tr.comp t₀ (uEp G e) (vEp G e) then 0
            else (if ufActive tr t₀ (uEp G e) && !Allowed (uEp G e) then 1 else 0) +
                 (if ufActive tr t₀ (vEp G e) && !Allowed (vEp G e) then 1 else 0)) 0 by
    exact hgen x w hw (fun _ h => h)
  intro x₀ w₀ hw₀ hsub
  induction w₀ generalizing x₀ with
  | nil => simp [walkCrossCount]
  | cons e rest ih =>
    rw [foldl_add_cons, foldl_add_cons]
    have hstep_x : x₀ ∈ walkVerts G x w := hsub x₀ (walkVerts_head G x₀ (e :: rest))
    have hstep_y : edgeOther G e x₀ ∈ walkVerts G x w :=
      hsub (edgeOther G e x₀) (by simp only [walkVerts]; exact List.mem_cons_of_mem x₀ (walkVerts_head G _ rest))
    have hrest_walk : isWalk G (fun _ => true) (edgeOther G e x₀) y rest := by
      rcases hw₀ with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
      · rw [edgeOther_uEp G e hu]; exact hr
      · rw [edgeOther_vEp G e hv]; exact hr
    have hrest_sub : ∀ z ∈ walkVerts G (edgeOther G e x₀) rest, z ∈ walkVerts G x w :=
      fun z hz => hsub z (by simp only [walkVerts]; exact List.mem_cons_of_mem x₀ hz)
    have hih := ih (edgeOther G e x₀) hrest_walk hrest_sub
    have hreps_split : reps.foldl (fun acc vA => acc + walkCrossCount G (tr.comp t₀ vA) x₀ (e :: rest)) 0
        = reps.foldl (fun acc vA => acc + if (tr.comp t₀ vA x₀ != tr.comp t₀ vA (edgeOther G e x₀)) then 1 else 0) 0 +
          reps.foldl (fun acc vA => acc + walkCrossCount G (tr.comp t₀ vA) (edgeOther G e x₀) rest) 0 := by
      have hadd : ∀ (l : List (Fin n)) (f₁ f₂ : Fin n → Nat),
          l.foldl (fun acc v => acc + (f₁ v + f₂ v)) 0
            = l.foldl (fun acc v => acc + f₁ v) 0 + l.foldl (fun acc v => acc + f₂ v) 0 := by
        intro l f₁ f₂; induction l with
        | nil => simp
        | cons a ta iha => rw [foldl_add_cons, foldl_add_cons, foldl_add_cons, iha]; omega
      exact hadd reps (fun vA => if (tr.comp t₀ vA x₀ != tr.comp t₀ vA (edgeOther G e x₀)) then 1 else 0)
        (fun vA => walkCrossCount G (tr.comp t₀ vA) (edgeOther G e x₀) rest)
    rw [hreps_split]
    have hedge : ufDeltaG tr t₀ e
        ≤ reps.foldl (fun acc vA => acc + if (tr.comp t₀ vA x₀ != tr.comp t₀ vA (edgeOther G e x₀)) then 1 else 0) 0 +
          (if tr.comp t₀ (uEp G e) (vEp G e) then 0
           else (if ufActive tr t₀ (uEp G e) && !Allowed (uEp G e) then 1 else 0) +
                (if ufActive tr t₀ (vEp G e) && !Allowed (vEp G e) then 1 else 0)) := by
      unfold ufDeltaG
      cases hnc : tr.comp t₀ (uEp G e) (vEp G e)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hxy_eq : (x₀ = uEp G e ∧ edgeOther G e x₀ = vEp G e) ∨ (x₀ = vEp G e ∧ edgeOther G e x₀ = uEp G e) := by
          rcases hw₀ with ⟨_, ⟨hu, _⟩ | ⟨hv, _⟩⟩
          · exact Or.inl ⟨hu.symm, edgeOther_uEp G e hu⟩
          · exact Or.inr ⟨hv.symm, edgeOther_vEp G e hv⟩
        have hbn : (if ufActive tr t₀ (uEp G e) && Allowed (uEp G e) then 1 else 0) +
                   (if ufActive tr t₀ (vEp G e) && Allowed (vEp G e) then 1 else 0)
            ≤ reps.foldl (fun acc vA => acc + if (tr.comp t₀ vA x₀ != tr.comp t₀ vA (edgeOther G e x₀)) then 1 else 0) 0 := by
          rcases hxy_eq with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
          · rw [hy1, hx1]; exact hboth (uEp G e) (vEp G e) (hx1 ▸ hstep_x) (hy1 ▸ hstep_y) hnc
          · rw [hy1, hx1]
            have hsym : reps.foldl (fun acc vA => acc + if (tr.comp t₀ vA (vEp G e) != tr.comp t₀ vA (uEp G e)) then 1 else 0) 0
                = reps.foldl (fun acc vA => acc + if (tr.comp t₀ vA (uEp G e) != tr.comp t₀ vA (vEp G e)) then 1 else 0) 0 := by
              apply congrArg (fun f => reps.foldl f 0); funext acc vA
              cases tr.comp t₀ vA (uEp G e) <;> cases tr.comp t₀ vA (vEp G e) <;> rfl
            rw [hsym]; exact hboth (uEp G e) (vEp G e) (hy1 ▸ hstep_y) (hx1 ▸ hstep_x) hnc
        have hsplit_u : (if ufActive tr t₀ (uEp G e) then 1 else 0)
            = (if ufActive tr t₀ (uEp G e) && Allowed (uEp G e) then 1 else 0) +
              (if ufActive tr t₀ (uEp G e) && !Allowed (uEp G e) then 1 else 0) := by
          cases ufActive tr t₀ (uEp G e) <;> cases Allowed (uEp G e) <;> simp
        have hsplit_v : (if ufActive tr t₀ (vEp G e) then 1 else 0)
            = (if ufActive tr t₀ (vEp G e) && Allowed (vEp G e) then 1 else 0) +
              (if ufActive tr t₀ (vEp G e) && !Allowed (vEp G e) then 1 else 0) := by
          cases ufActive tr t₀ (vEp G e) <;> cases Allowed (vEp G e) <;> simp
        omega
      · simp
    omega
/-- Add a list of edges to a subgraph using `subAddEdge`. -/
def subAddEdges {n E : Nat} {G : FinGraph n E} (H : Subgraph G) : List (Fin E) → Subgraph G
  | [] => H
  | e :: rest => subAddEdges (subAddEdge H e) rest
private theorem subAddEdge_nonErrCount_le {n E : Nat} {G : FinGraph n E} (H : Subgraph G) (e : Fin E) (N : Fin E → Bool) :
    nonErrCount (subAddEdge H e) N ≤ nonErrCount H N + 1 := by
  unfold nonErrCount cardE; simp only [countP_eq_foldl]
  have hgen : ∀ (l : List (Fin E)), l.Nodup →
      l.foldl (fun acc e' => acc + if ((H.Eset e' || (e' == e)) && !N e') then 1 else 0) 0
        ≤ l.foldl (fun acc e' => acc + if (H.Eset e' && !N e') then 1 else 0) 0 + 1 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a ta iha =>
      rw [foldl_add_cons, foldl_add_cons]
      have ⟨hnotmem, hnd_ta⟩ := List.nodup_cons.mp hnd
      by_cases ha : a = e
      · subst ha
        have htail : ta.foldl (fun acc e' => acc + if ((H.Eset e' || (e' == a)) && !N e') then 1 else 0) 0
            = ta.foldl (fun acc e' => acc + if (H.Eset e' && !N e') then 1 else 0) 0 := by
          have hcongr : ∀ (l' : List (Fin E)), (∀ x ∈ l', x ≠ a) →
              l'.foldl (fun acc e' => acc + if ((H.Eset e' || (e' == a)) && !N e') then 1 else 0) 0
                = l'.foldl (fun acc e' => acc + if (H.Eset e' && !N e') then 1 else 0) 0 := by
            intro l' hne
            induction l' with
            | nil => rfl
            | cons z tz ihz =>
              rw [foldl_add_cons, foldl_add_cons, ihz (fun x hx => hne x (List.mem_cons_of_mem z hx))]
              have hza : (z == a) = false := beq_eq_false_iff_ne.mpr (hne z List.mem_cons_self)
              simp [hza]
          exact hcongr ta (fun x hx hxa => hnotmem (hxa ▸ hx))
        rw [htail]
        cases H.Eset a <;> cases N a <;> simp <;> omega
      · have hne : (a == e) = false := beq_eq_false_iff_ne.mpr ha
        have hih := iha hnd_ta
        simp only [hne, Bool.or_false]
        omega
  exact hgen (List.finRange E) (List.nodup_finRange E)
private theorem subAddEdges_nonErrCount_le {n E : Nat} {G : FinGraph n E} (H : Subgraph G) (es : List (Fin E)) (N : Fin E → Bool) :
    nonErrCount (subAddEdges H es) N ≤ nonErrCount H N + es.length := by
  induction es generalizing H with
  | nil => simp [subAddEdges]
  | cons e rest ih =>
    simp only [subAddEdges, List.length_cons]
    have h1 := ih (subAddEdge H e)
    have h2 := subAddEdge_nonErrCount_le H e N
    omega
private theorem subAddEdges_V_sub {n E : Nat} {G : FinGraph n E} (H : Subgraph G) (es : List (Fin E)) :
    ∀ v, H.V v = true → (subAddEdges H es).V v = true := by
  induction es generalizing H with
  | nil => intro v hv; exact hv
  | cons e rest ih =>
    intro v hv
    exact ih (subAddEdge H e) v (by simp [subAddEdge, hv])
private theorem subAddEdges_E_sub {n E : Nat} {G : FinGraph n E} (H : Subgraph G) (es : List (Fin E)) :
    ∀ e', H.Eset e' = true → (subAddEdges H es).Eset e' = true := by
  induction es generalizing H with
  | nil => intro e' he'; exact he'
  | cons e rest ih =>
    intro e' he'
    exact ih (subAddEdge H e) e' (by simp [subAddEdge, he'])
private theorem subAddEdges_mem_E {n E : Nat} {G : FinGraph n E} (H : Subgraph G) (es : List (Fin E)) :
    ∀ e ∈ es, (subAddEdges H es).Eset e = true := by
  induction es generalizing H with
  | nil => intro e he; cases he
  | cons e rest ih =>
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | hr
    · exact subAddEdges_E_sub (subAddEdge H e') rest e' (by simp [subAddEdge])
    · exact ih (subAddEdge H e) e' hr
private theorem subAddEdges_E_or {n E : Nat} {G : FinGraph n E} (H : Subgraph G) (es : List (Fin E)) :
    ∀ e', (subAddEdges H es).Eset e' = true → H.Eset e' = true ∨ e' ∈ es := by
  induction es generalizing H with
  | nil => intro e' h; exact Or.inl h
  | cons e rest ih =>
    intro e' h
    rcases ih (subAddEdge H e) e' h with h1 | h2
    · simp only [subAddEdge] at h1
      rcases Bool.or_eq_true_iff.mp h1 with hH | heq
      · exact Or.inl hH
      · exact Or.inr (by rw [eq_of_beq heq]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem e h2)
private theorem subAddEdges_V_or {n E : Nat} {G : FinGraph n E} (H : Subgraph G) (es : List (Fin E)) :
    ∀ v, (subAddEdges H es).V v = true → H.V v = true ∨ ∃ e ∈ es, v = uEp G e ∨ v = vEp G e := by
  induction es generalizing H with
  | nil => intro v hv; exact Or.inl hv
  | cons e rest ih =>
    intro v hv
    rcases ih (subAddEdge H e) v hv with h1 | ⟨e', he', hv'⟩
    · simp only [subAddEdge] at h1
      rcases Bool.or_eq_true_iff.mp h1 with h12 | hvEq
      · rcases Bool.or_eq_true_iff.mp h12 with hH | huEq
        · exact Or.inl hH
        · exact Or.inr ⟨e, List.mem_cons_self, Or.inl (eq_of_beq huEq)⟩
      · exact Or.inr ⟨e, List.mem_cons_self, Or.inr (eq_of_beq hvEq)⟩
    · exact Or.inr ⟨e', List.mem_cons_of_mem e he', hv'⟩
private theorem uf_sweep_path {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (hval : ufValidTrace tr) (hf : ufForestValid tr)
    (t_max : Nat) (hp1_all : ∀ t₀, t₀ < t_max → t₀ = 0 ∨ Part1At tr t₀)
    (x y : Fin n) (w : List (Fin E)) (hw : isSimpleWalk G (tr.F t_max) x y w)
    (U₀ : Fin n → Bool)
    (Allowed : Nat → Fin n → Bool)
    (hU₀ : ∀ t₀, t₀ < t_max → ∀ v ∈ walkVerts G x w,
      ufActive tr t₀ v = true → Allowed t₀ v = true → U₀ v = true)
    (forbBound : Nat → Nat)
    (hforb : ∀ t₀, t₀ < t_max →
      w.foldl (fun acc e => acc +
        if tr.comp t₀ (uEp G e) (vEp G e) then 0
        else (if ufActive tr t₀ (uEp G e) && !Allowed t₀ (uEp G e) then 1 else 0) +
             (if ufActive tr t₀ (vEp G e) && !Allowed t₀ (vEp G e) then 1 else 0)) 0 ≤ forbBound t₀) :
    ∃ H_sw : Subgraph G,
      (∀ v, U₀ v = true → H_sw.V v = true) ∧
      (∀ v, H_sw.V v = true → U₀ v = false →
        ∃ t₀, t₀ < t_max ∧ ∃ vA ∈ walkVerts G x w,
          ufActive tr t₀ vA = true ∧ Allowed t₀ vA = true ∧ tr.comp t₀ vA v = true) ∧
      (∀ e, H_sw.Eset e = true → tr.F t_max e = true ∨ N e = true) ∧
      subCompMeets H_sw U₀ ∧
      2 * nonErrCount H_sw N + 2 * w.length
        ≤ (List.range t_max).foldl (fun acc t₀ => acc + forbBound t₀) 0 +
          4 * HCredit tr t_max H_sw.V := by
  let repsAt (t₀ : Nat) : List (Fin n) :=
    dedupCompReps tr t₀ (fun v => ufActive tr t₀ v && Allowed t₀ v) (walkVerts G x w)
  have hsweep : ∀ t, t ≤ t_max →
      ∃ H : Subgraph G,
        (∀ v, U₀ v = true → H.V v = true) ∧
        (∀ v, H.V v = true → U₀ v = false →
          ∃ t₀, t₀ < t ∧ ∃ vA ∈ walkVerts G x w,
            ufActive tr t₀ vA = true ∧ Allowed t₀ vA = true ∧ tr.comp t₀ vA v = true) ∧
        (∀ e, H.Eset e = true → tr.F t e = true ∨ N e = true) ∧
        subCompMeets H U₀ ∧
        nonErrCount H N + 2 * (List.range t).foldl (fun acc t₀ => acc + (repsAt t₀).length) 0
          ≤ 2 * HCredit tr t H.V := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨⟨U₀, fun _ => false, fun _ h => by cases h⟩,
        fun _ h => h,
        (fun _ h1 h2 => by dsimp only at h1; rw [h1] at h2; cases h2),
        (fun _ h => by cases h),
        fun v hv => ⟨v, [], hv, rfl⟩, ?_⟩
      simp [nonErrCount, cardE]
    | succ t ih =>
      obtain ⟨H, hU, hVnew, hE, hmeets, hbal⟩ := ih (Nat.le_of_succ_le ht)
      have hlt : t < t_max := ht
      have hprop := dedupCompReps_prop tr t (fun v => ufActive tr t v && Allowed t v) (walkVerts G x w)
      have hact : ∀ vA ∈ repsAt t, ufActive tr t vA = true :=
        fun vA hvA => (Bool.and_eq_true_iff.mp (hprop.1 vA hvA).2).1
      have hinter : ∀ vA ∈ repsAt t, ∃ z, tr.comp t vA z = true ∧ H.V z = true := by
        intro vA hvA
        have ⟨hmem, hpred⟩ := hprop.1 vA hvA
        have ⟨ha, hal⟩ := Bool.and_eq_true_iff.mp hpred
        exact ⟨vA, tr.comp_refl t vA, hU vA (hU₀ t hlt vA hmem ha hal)⟩
      obtain ⟨H', hV', hE', hVnew', hEnew', hmeets', hbal', hinc'⟩ :=
        uf_sweep_at_step tr t (hp1_all t hlt) (repsAt t) hact hprop.2.1 H hinter
      refine ⟨H', fun v hv => hV' v (hU v hv), ?_, ?_, ?_, ?_⟩
      · intro v hv' hv0
        cases hvH : H.V v
        · have hin := hVnew' v hv' hvH
          unfold inAnyComp at hin
          obtain ⟨vA, hvA_mem, hvA_v⟩ := List.any_eq_true.mp hin
          have ⟨hmem, hpred⟩ := hprop.1 vA hvA_mem
          have ⟨ha, hal⟩ := Bool.and_eq_true_iff.mp hpred
          exact ⟨t, Nat.lt_succ_self t, vA, hmem, ha, hal, hvA_v⟩
        · obtain ⟨t₀, ht₀, vA, hvA_mem, ha, hal, hc⟩ := hVnew v hvH hv0
          exact ⟨t₀, Nat.lt_succ_of_lt ht₀, vA, hvA_mem, ha, hal, hc⟩
      · intro e he'
        cases heH : H.Eset e
        · rcases hEnew' e he' heH with hF | hN
          · exact Or.inl (tr.F_mono t e hF)
          · exact Or.inr hN
        · rcases hE e heH with hF | hN
          · exact Or.inl (tr.F_mono t e hF)
          · exact Or.inr hN
      · intro v hv
        obtain ⟨z, w2, hz, hw2⟩ := hmeets' v hv
        obtain ⟨u, w1, hu, hw1⟩ := hmeets z hz
        exact ⟨u, w2 ++ w1, hu, isWalk_append G _ hw2 (isWalk_mono G hE' hw1)⟩
      · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        omega
  obtain ⟨H_sw, hU, hVnew, hE, hmeets, hbal⟩ := hsweep t_max (Nat.le_refl t_max)
  have hw_edges : ∀ e ∈ w, tr.F t_max e = true := by
    have hgen : ∀ (x₀ : Fin n) (w₀ : List (Fin E)),
        isWalk G (tr.F t_max) x₀ y w₀ → ∀ e ∈ w₀, tr.F t_max e = true := by
      intro x₀ w₀ hw₀
      induction w₀ generalizing x₀ with
      | nil => intro e he; cases he
      | cons e' r' ihr =>
        intro e he
        rcases hw₀ with ⟨he'F, ⟨_, hr'⟩ | ⟨_, hr'⟩⟩ <;>
        · rcases List.mem_cons.mp he with rfl | her
          · exact he'F
          · exact ihr _ hr' e her
    exact hgen x w hw.1
  have hlen_le : 2 * w.length
      ≤ w.foldl (fun acc e => acc + (List.range t_max).foldl (fun acc' t₀ => acc' + ufDeltaG tr t₀ e) 0) 0 := by
    have hgen : ∀ (l : List (Fin E)), (∀ e ∈ l, tr.F t_max e = true) →
        2 * l.length ≤ l.foldl (fun acc e => acc + (List.range t_max).foldl (fun acc' t₀ => acc' + ufDeltaG tr t₀ e) 0) 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons e rest ih =>
        rw [List.length_cons, foldl_add_cons]
        have he2 := uf_edge_growth_ge_two tr hval t_max e (hl e List.mem_cons_self)
        have hrest := ih (fun e' he' => hl e' (List.mem_cons_of_mem e he'))
        omega
    exact hgen w hw_edges
  rw [foldl_add_swap] at hlen_le
  have hstep_bound : ∀ t₀ ∈ List.range t_max,
      w.foldl (fun acc e => acc + ufDeltaG tr t₀ e) 0
        ≤ 2 * (repsAt t₀).length + forbBound t₀ := by
    intro t₀ ht₀
    have hlt : t₀ < t_max := List.mem_range.mp ht₀
    have hprop := dedupCompReps_prop tr t₀ (fun v => ufActive tr t₀ v && Allowed t₀ v) (walkVerts G x w)
    have hw_true : isWalk G (fun _ => true) x y w := isWalk_mono G (fun _ _ => rfl) hw.1
    have hcross := walk_ufDeltaG_le_cross_sum tr t₀ (Allowed t₀) x y w hw_true
      (repsAt t₀) (fun v hv ha hal => hprop.2.2 v hv (by simp [ha, hal]))
    have hforb_t := hforb t₀ hlt
    have hreps_le : (repsAt t₀).foldl (fun acc vA => acc + walkCrossCount G (tr.comp t₀ vA) x w) 0
        ≤ 2 * (repsAt t₀).length := by
      have hgen : ∀ (l : List (Fin n)),
          l.foldl (fun acc vA => acc + walkCrossCount G (tr.comp t₀ vA) x w) 0 ≤ 2 * l.length := by
        intro l
        induction l with
        | nil => simp
        | cons vA rest ih =>
          rw [foldl_add_cons, List.length_cons]
          have hcont := forest_cluster_contiguity tr hf (Nat.le_of_lt hlt) vA hw
          have hlast : (walkVerts G x w).getLast (by cases w <;> simp [walkVerts]) = y := by
            have hgl : ∀ (x₀ : Fin n) (w₀ : List (Fin E)),
                isWalk G (tr.F t_max) x₀ y w₀ →
                (walkVerts G x₀ w₀).getLast (by cases w₀ <;> simp [walkVerts]) = y := by
              intro x₀ w₀ hw₀
              induction w₀ generalizing x₀ with
              | nil => simp only [isWalk] at hw₀; subst hw₀; rfl
              | cons e' r' ihr =>
                rcases hw₀ with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
                · simp only [walkVerts, edgeOther_uEp G e' hu]
                  have hne : walkVerts G (vEp G e') r' ≠ [] := by cases r' <;> simp [walkVerts]
                  rw [List.getLast_cons hne]; exact ihr _ hr
                · simp only [walkVerts, edgeOther_vEp G e' hv]
                  have hne : walkVerts G (uEp G e') r' ≠ [] := by cases r' <;> simp [walkVerts]
                  rw [List.getLast_cons hne]; exact ihr _ hr
            exact hgl x w hw.1
          have hw_last : isWalk G (fun _ => true) x
              ((walkVerts G x w).getLast (by cases w <;> simp [walkVerts])) w := by
            rw [hlast]; exact hw_true
          have hle2 := walkCrossCount_le_of_contiguous G (tr.comp t₀ vA) x w hw_last hcont
          have h2 : walkCrossCount G (tr.comp t₀ vA) x w ≤ 2 := by
            cases hc : tr.comp t₀ vA x <;> rw [hc] at hle2 <;> simp at hle2 <;> omega
          omega
      exact hgen (repsAt t₀)
    omega
  have hsum_le : (List.range t_max).foldl (fun acc t₀ => acc + w.foldl (fun acc' e => acc' + ufDeltaG tr t₀ e) 0) 0
      ≤ 2 * (List.range t_max).foldl (fun acc t₀ => acc + (repsAt t₀).length) 0 +
        (List.range t_max).foldl (fun acc t₀ => acc + forbBound t₀) 0 := by
    have h1 := foldl_add_le (List.range t_max)
      (fun t₀ => w.foldl (fun acc' e => acc' + ufDeltaG tr t₀ e) 0)
      (fun t₀ => 2 * (repsAt t₀).length + forbBound t₀)
      hstep_bound
    have h2 : ∀ (l : List Nat),
        l.foldl (fun acc t₀ => acc + (2 * (repsAt t₀).length + forbBound t₀)) 0
          = 2 * l.foldl (fun acc t₀ => acc + (repsAt t₀).length) 0 +
            l.foldl (fun acc t₀ => acc + forbBound t₀) 0 := by
      intro l
      induction l with
      | nil => simp
      | cons a ta iha => rw [foldl_add_cons, foldl_add_cons, foldl_add_cons, iha]; omega
    rw [h2] at h1
    exact h1
  exact ⟨H_sw, hU, hVnew, hE, hmeets, by omega⟩
/-- **Part 2 (Active Profit Bound at time `t`)**:
    Every active cluster `S` at time `t` containing `u` has a connected subgraph `H' ⊆ F_t(S) ∪ N[S]`
    containing `u` with `nonErrCount H' N + (t + 2) ≤ 2 * HCredit tr (t + 1) H'.V`. -/
def Part2At {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t : Nat) : Prop :=
  ∀ (u : Fin n),
    ufActive tr t u = true →
    ∃ H' : Subgraph G,
      H'.V u = true ∧
      (∀ v, H'.V v = true → tr.comp t u v = true) ∧
      (∀ e, H'.Eset e = true → tr.F t e = true ∨ N e = true) ∧
      subConnected H' ∧
      nonErrCount H' N + (t + 2) ≤ 2 * HCredit tr (t + 1) H'.V
private theorem exists_min_simpleWalk {n E : Nat} (G : FinGraph n E) (Esub : Fin E → Bool)
    (Pstart Pend : Fin n → Bool)
    (hex : ∃ u v w, Pstart u = true ∧ Pend v = true ∧ isSimpleWalk G Esub u v w) :
    ∃ u v w, Pstart u = true ∧ Pend v = true ∧ isSimpleWalk G Esub u v w ∧
      (∀ u' v' w', Pstart u' = true → Pend v' = true → isSimpleWalk G Esub u' v' w' →
        w.length ≤ w'.length) := by
  suffices hstrong : ∀ k, (∃ u v w, Pstart u = true ∧ Pend v = true ∧ isSimpleWalk G Esub u v w ∧ w.length ≤ k) →
      ∃ u v w, Pstart u = true ∧ Pend v = true ∧ isSimpleWalk G Esub u v w ∧
        (∀ u' v' w', Pstart u' = true → Pend v' = true → isSimpleWalk G Esub u' v' w' →
          w.length ≤ w'.length) by
    obtain ⟨u, v, w, hu, hv, hw⟩ := hex
    exact hstrong w.length ⟨u, v, w, hu, hv, hw, Nat.le_refl _⟩
  intro k
  induction k with
  | zero =>
    intro ⟨u, v, w, hu, hv, hw, hlen⟩
    exact ⟨u, v, w, hu, hv, hw, fun _ _ _ _ _ _ => by omega⟩
  | succ k ih =>
    intro ⟨u, v, w, hu, hv, hw, hlen⟩
    by_cases hlt : ∃ u' v' w', Pstart u' = true ∧ Pend v' = true ∧ isSimpleWalk G Esub u' v' w' ∧ w'.length ≤ k
    · exact ih hlt
    · refine ⟨u, v, w, hu, hv, hw, fun u' v' w' hu' hv' hw' => ?_⟩
      apply Classical.byContradiction
      intro hgt
      have hle : w'.length ≤ k := by omega
      exact hlt ⟨u', v', w', hu', hv', hw', hle⟩
private theorem odd_union_has_odd_comp {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t₀ : Nat) (S : Fin n → Bool)
    (hclosed : ∀ u v, S u = true → tr.comp t₀ u v = true → S v = true)
    (hodd : cardV (fun w => S w && syndrome G B N w) % 2 = 1) :
    ∃ vS : Fin n, S vS = true ∧ cardV (fun w => tr.comp t₀ vS w && syndrome G B N w) % 2 = 1 := by
  suffices hstrong : ∀ k (S' : Fin n → Bool), cardV S' ≤ k →
      (∀ u v, S' u = true → tr.comp t₀ u v = true → S' v = true) →
      cardV (fun w => S' w && syndrome G B N w) % 2 = 1 →
      ∃ vS : Fin n, S' vS = true ∧ cardV (fun w => tr.comp t₀ vS w && syndrome G B N w) % 2 = 1 by
    exact hstrong (cardV S) S (Nat.le_refl _) hclosed hodd
  intro k
  induction k with
  | zero =>
    intro S' hk _ hodd'
    have hall_f : ∀ w, S' w = false := by
      intro w
      cases hw : S' w
      · rfl
      · have hpos : 1 ≤ cardV S' := by
          unfold cardV; rw [countP_eq_foldl]
          have hmem := List.mem_finRange w
          generalize List.finRange n = l at hmem ⊢
          induction l with
          | nil => cases hmem
          | cons a ta iha =>
            rw [foldl_add_cons]
            rcases List.mem_cons.mp hmem with rfl | ht
            · simp [hw]
            · have := iha ht; omega
        omega
    have hz : cardV (fun w => S' w && syndrome G B N w) = 0 := by
      unfold cardV; rw [countP_eq_foldl]
      have : ∀ l : List (Fin n), l.foldl (fun acc w => acc + if (S' w && syndrome G B N w) = true then 1 else 0) 0 = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons a ta iha => rw [foldl_add_cons, iha, hall_f a]; simp
      exact this (List.finRange n)
    omega
  | succ k ih =>
    intro S' hk hcl hodd'
    have hex : ∃ x, S' x = true := by
      apply Classical.byContradiction
      intro hne
      have hall_f : ∀ w, S' w = false := by
        intro w; cases hw : S' w; rfl; exact absurd ⟨w, hw⟩ hne
      have hz : cardV (fun w => S' w && syndrome G B N w) = 0 := by
        unfold cardV; rw [countP_eq_foldl]
        have : ∀ l : List (Fin n), l.foldl (fun acc w => acc + if (S' w && syndrome G B N w) = true then 1 else 0) 0 = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons a ta iha => rw [foldl_add_cons, iha, hall_f a]; simp
        exact this (List.finRange n)
      omega
    obtain ⟨x, hx⟩ := hex
    by_cases hxo : cardV (fun w => tr.comp t₀ x w && syndrome G B N w) % 2 = 1
    · exact ⟨x, hx, hxo⟩
    · let S'' : Fin n → Bool := fun w => S' w && !tr.comp t₀ x w
      have hcl'' : ∀ u v, S'' u = true → tr.comp t₀ u v = true → S'' v = true := by
        intro u v hu huv
        have ⟨huS, hunx⟩ := Bool.and_eq_true_iff.mp hu
        have hvS := hcl u v huS huv
        have hvnx : (!tr.comp t₀ x v) = true := by
          cases hc : tr.comp t₀ x v
          · rfl
          · have hxu := tr.comp_trans t₀ x v u hc (by rw [tr.comp_symm]; exact huv)
            rw [hxu] at hunx; cases hunx
        simp [S'', hvS, hvnx]
      have hsplit_syn := cardV_or_disj
        (fun w => tr.comp t₀ x w && syndrome G B N w)
        (fun w => S'' w && syndrome G B N w)
        (fun w => by simp [S'']; cases tr.comp t₀ x w <;> simp)
      have heq_syn : (fun w => (tr.comp t₀ x w && syndrome G B N w) || (S'' w && syndrome G B N w))
          = (fun w => S' w && syndrome G B N w) := by
        funext w; simp only [S'']
        cases hxw : tr.comp t₀ x w
        · simp
        · have hwS := hcl x w hx hxw
          simp [hwS]
      rw [heq_syn] at hsplit_syn
      have hodd'' : cardV (fun w => S'' w && syndrome G B N w) % 2 = 1 := by omega
      have hdec : cardV S'' + 1 ≤ cardV S' := by
        unfold cardV; simp only [countP_eq_foldl]
        have hmem := List.mem_finRange x
        have hxx := tr.comp_refl t₀ x
        generalize List.finRange n = l at hmem ⊢
        induction l with
        | nil => cases hmem
        | cons a ta iha =>
          rw [foldl_add_cons, foldl_add_cons]
          rcases List.mem_cons.mp hmem with rfl | ht
          · simp only [S'', hx, hxx, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            have htail : ta.foldl (fun acc w => acc + if (S' w && !tr.comp t₀ x w) = true then 1 else 0) 0
                ≤ ta.foldl (fun acc w => acc + if S' w = true then 1 else 0) 0 := by
              apply foldl_add_le; intro w _; cases S' w <;> cases tr.comp t₀ x w <;> simp
            omega
          · have hta := iha ht
            have ha : (if S'' a = true then 1 else 0) ≤ (if S' a = true then 1 else 0) := by
              simp only [S'']; by_cases h1 : S' a = true <;> by_cases h2 : tr.comp t₀ x a = true <;> simp [h1, h2]
            omega
      obtain ⟨vS, hvS'', hvS_odd⟩ := ih S'' (by omega) hcl'' hodd''
      exact ⟨vS, (Bool.and_eq_true_iff.mp hvS'').1, hvS_odd⟩
private theorem mem_of_mem_dropLast {α : Type} : ∀ {l : List α} {a : α}, a ∈ l.dropLast → a ∈ l
  | [], _, h => by cases h
  | [_], _, h => by cases h
  | x :: y :: rest, a, h => by
    simp only [List.dropLast_cons_cons, List.mem_cons] at h
    rcases h with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (mem_of_mem_dropLast ht)
private theorem dropLast_append_getLast_eq {α : Type} :
    ∀ (l : List α) (h : l ≠ []), l.dropLast ++ [l.getLast h] = l
  | [], h => absurd rfl h
  | [x], _ => rfl
  | x :: y :: rest, _ => by
    simp only [List.dropLast_cons_cons, List.getLast_cons_cons, List.cons_append]
    exact congrArg (x :: ·) (dropLast_append_getLast_eq (y :: rest) (List.cons_ne_nil y rest))
private theorem nodup_reverse_of_nodup {α : Type} : ∀ {l : List α}, l.Nodup → l.reverse.Nodup
  | [], _ => List.nodup_nil
  | x :: rest, h => by
    rw [List.nodup_cons] at h
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨nodup_reverse_of_nodup h.2, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb; subst hb; subst hab
    exact h.1 (List.mem_reverse.mp ha)
/-- Reachability set `K_τ(W ∩ C)` at time `τ`: all vertices in the same `τ`-cluster as some `w ∈ W ∩ C`. -/
def reachW {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t : Nat) (vC : Fin n) (W : Fin n → Bool) (τ : Nat) (v : Fin n) : Bool :=
  (List.finRange n).any (fun w => tr.comp t vC w && W w && tr.comp τ w v)
private theorem reachW_mono {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t : Nat) (vC : Fin n) (W : Fin n → Bool) {τ₁ τ₂ : Nat} (hle : τ₁ ≤ τ₂) :
    ∀ v, reachW tr t vC W τ₁ v = true → reachW tr t vC W τ₂ v = true := by
  intro v hv
  unfold reachW at hv ⊢
  obtain ⟨w, hw_mem, hcond⟩ := List.any_eq_true.mp hv
  have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hcond
  exact List.any_eq_true.mpr ⟨w, hw_mem, by simp [h12, comp_mono_le tr hle w v h3]⟩
private theorem reachW_closed {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (t : Nat) (vC : Fin n) (W : Fin n → Bool) (τ : Nat) :
    ∀ u v, reachW tr t vC W τ u = true → tr.comp τ u v = true → reachW tr t vC W τ v = true := by
  intro u v hu huv
  unfold reachW at hu ⊢
  obtain ⟨w, hw_mem, hcond⟩ := List.any_eq_true.mp hu
  have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hcond
  exact List.any_eq_true.mpr ⟨w, hw_mem, by simp [h12, tr.comp_trans τ w u v h3 huv]⟩
private theorem greedy_path_to_W {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (hf : ufForestValid tr)
    (t : Nat) (vC : Fin n) (W : Fin n → Bool) :
    ∀ τ, τ ≤ t → ∀ y, reachW tr t vC W τ y = true →
      ∃ pB w, tr.comp t vC pB = true ∧ W pB = true ∧
        isSimpleWalk G (tr.F τ) y pB w ∧
        (∀ z ∈ walkVerts G y w, reachW tr t vC W τ z = true) ∧
        (∀ t₀, t₀ < τ → ∀ z ∈ walkVerts G y w, reachW tr t vC W t₀ z = true →
          tr.comp t₀ pB z = true) := by
  intro τ
  induction τ with
  | zero =>
    intro _ y hy
    unfold reachW at hy
    obtain ⟨w₀, _, hcond⟩ := List.any_eq_true.mp hy
    have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hcond
    have ⟨hwC, hwW⟩ := Bool.and_eq_true_iff.mp h12
    rw [tr.comp_zero] at h3
    have hyeq : w₀ = y := eq_of_beq h3
    subst hyeq
    refine ⟨w₀, [], hwC, hwW, ⟨rfl, by simp [walkVerts]⟩, ?_, fun t₀ ht₀ => by omega⟩
    intro z hz; simp only [walkVerts, List.mem_singleton] at hz; subst hz; exact hy
  | succ τ ih =>
    intro hle y hy
    by_cases hy_prev : reachW tr t vC W τ y = true
    · obtain ⟨pB, w, hpC, hpW, hw_simp, hstay, hdec⟩ := ih (Nat.le_of_succ_le hle) y hy_prev
      refine ⟨pB, w, hpC, hpW, ⟨isWalk_mono G (tr.F_mono τ) hw_simp.1, hw_simp.2⟩,
        fun z hz => reachW_mono tr t vC W (Nat.le_succ τ) z (hstay z hz), ?_⟩
      intro t₀ ht₀ z hz hz_t₀
      by_cases hlt : t₀ < τ
      · exact hdec t₀ hlt z hz hz_t₀
      · have heq : t₀ = τ := by omega
        rw [heq]
        obtain ⟨w₁, w₂, _, _, hw₂⟩ := walk_split_at G (tr.F τ) hw_simp.1 hz
        have hzp : tr.comp τ z pB = true := (hf.2.1 τ z pB).mpr ⟨w₂, hw₂⟩
        rw [tr.comp_symm]; exact hzp
    · have hy_prev_f : reachW tr t vC W τ y = false := by cases h : reachW tr t vC W τ y; rfl; exact absurd h hy_prev
      have hex_walk : ∃ u v w, (u == y) = true ∧ reachW tr t vC W τ v = true ∧
          isSimpleWalk G (tr.F (τ + 1)) u v w := by
        unfold reachW at hy
        obtain ⟨w₀, _, hcond⟩ := List.any_eq_true.mp hy
        have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hcond
        have ⟨hwC, hwW⟩ := Bool.and_eq_true_iff.mp h12
        have hyw : tr.comp (τ + 1) y w₀ = true := by rw [tr.comp_symm]; exact h3
        obtain ⟨w_raw, hw_raw⟩ := (hf.2.1 (τ + 1) y w₀).mp hyw
        obtain ⟨w_s, hw_s, _, _, _⟩ := exists_simpleWalk_of_walk G (tr.F (τ + 1)) hw_raw
        have hw₀_in : reachW tr t vC W τ w₀ = true := by
          unfold reachW
          exact List.any_eq_true.mpr ⟨w₀, List.mem_finRange w₀, by simp [hwC, hwW, tr.comp_refl]⟩
        exact ⟨y, w₀, w_s, by simp, hw₀_in, hw_s⟩
      obtain ⟨u₀, y', w₁, hu₀, hy'_in, hw₁_simp, hw₁_min⟩ :=
        exists_min_simpleWalk G (tr.F (τ + 1)) (fun u => u == y) (reachW tr t vC W τ) hex_walk
      have hu₀_eq : u₀ = y := eq_of_beq hu₀
      subst u₀
      have hw₁_only_end : ∀ z ∈ walkVerts G y w₁, reachW tr t vC W τ z = true → z = y' := by
        intro z hz hz_in
        by_cases hzy : z = y'
        · exact hzy
        · obtain ⟨wa, wb, heq, hwa, hwb⟩ := walk_split_at G (tr.F (τ + 1)) hw₁_simp.1 hz
          have hwb_ne : wb ≠ [] := by
            intro hnil; subst hnil; simp only [isWalk] at hwb; exact hzy hwb
          obtain ⟨wa_s, hwa_s, hwa_len, _, _⟩ := exists_simpleWalk_of_walk G (tr.F (τ + 1)) hwa
          have hle_min := hw₁_min y z wa_s (by simp) hz_in hwa_s
          have hlen_eq : w₁.length = wa.length + wb.length := by rw [heq, List.length_append]
          have hwb_pos : 0 < wb.length := by cases wb with | nil => exact absurd rfl hwb_ne | cons _ _ => simp
          omega
      obtain ⟨pB, w₂, hpC, hpW, hw₂_simp, hstay₂, hdec₂⟩ := ih (Nat.le_of_succ_le hle) y' hy'_in
      have hw₂_up : isWalk G (tr.F (τ + 1)) y' pB w₂ := isWalk_mono G (tr.F_mono τ) hw₂_simp.1
      have hw_walk : isWalk G (tr.F (τ + 1)) y pB (w₁ ++ w₂) := isWalk_append G _ hw₁_simp.1 hw₂_up
      have hw_nd : (walkVerts G y (w₁ ++ w₂)).Nodup := by
        rw [walkVerts_append G (tr.F (τ + 1)) hw₁_simp.1]
        rw [List.nodup_append]
        have hnd1 : (walkVerts G y w₁).dropLast.Nodup := by
          have hdl : walkVerts G y w₁ = (walkVerts G y w₁).dropLast ++ [y'] := by
            have hgen : ∀ (x₀ : Fin n) (l : List (Fin E)),
                isWalk G (tr.F (τ + 1)) x₀ y' l →
                walkVerts G x₀ l = (walkVerts G x₀ l).dropLast ++ [y'] := by
              intro x₀ l; induction l generalizing x₀ with
              | nil => intro hw; simp only [isWalk] at hw; subst hw; simp [walkVerts]
              | cons e rest ihr =>
                intro hw; rcases hw with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
                · simp only [walkVerts, edgeOther_uEp G e hu]
                  have hne : walkVerts G (vEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
                  rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ← ihr _ hr]
                · simp only [walkVerts, edgeOther_vEp G e hv]
                  have hne : walkVerts G (uEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
                  rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ← ihr _ hr]
            exact hgen y w₁ hw₁_simp.1
          have h1 := hw₁_simp.2
          rw [hdl, List.nodup_append] at h1
          exact h1.1
        refine ⟨hnd1, hw₂_simp.2, ?_⟩
        intro a ha b hb hab
        subst hab
        have ha_in_w1 : a ∈ walkVerts G y w₁ := mem_of_mem_dropLast ha
        have ha_reach : reachW tr t vC W τ a = true := hstay₂ a hb
        have ha_eq : a = y' := hw₁_only_end a ha_in_w1 ha_reach
        subst ha_eq
        have hdl : walkVerts G y w₁ = (walkVerts G y w₁).dropLast ++ [a] := by
          have hgen : ∀ (x₀ : Fin n) (l : List (Fin E)),
              isWalk G (tr.F (τ + 1)) x₀ a l →
              walkVerts G x₀ l = (walkVerts G x₀ l).dropLast ++ [a] := by
            intro x₀ l; induction l generalizing x₀ with
            | nil => intro hw; simp only [isWalk] at hw; subst hw; simp [walkVerts]
            | cons e rest ihr =>
              intro hw; rcases hw with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
              · simp only [walkVerts, edgeOther_uEp G e hu]
                have hne : walkVerts G (vEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
                rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ← ihr _ hr]
              · simp only [walkVerts, edgeOther_vEp G e hv]
                have hne : walkVerts G (uEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
                rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ← ihr _ hr]
          exact hgen y w₁ hw₁_simp.1
        have h1 := hw₁_simp.2
        rw [hdl, List.nodup_append] at h1
        exact h1.2.2 a ha a List.mem_cons_self rfl
      refine ⟨pB, w₁ ++ w₂, hpC, hpW, ⟨hw_walk, hw_nd⟩, ?_, ?_⟩
      · intro z hz
        obtain ⟨wa, _, _, hwa, _⟩ := walk_split_at G (tr.F (τ + 1)) hw_walk hz
        have hyz : tr.comp (τ + 1) y z = true := (hf.2.1 (τ + 1) y z).mpr ⟨wa, hwa⟩
        exact reachW_closed tr t vC W (τ + 1) y z hy hyz
      · intro t₀ ht₀ z hz hz_t₀
        rw [walkVerts_append G (tr.F (τ + 1)) hw₁_simp.1] at hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · -- z ∈ (walkVerts G y w₁).dropLast -> z ∈ walkVerts G y w₁ and reachW τ z = true -> z = y' ∈ walkVerts G y' w₂!
          have hz_tau : reachW tr t vC W τ z = true := reachW_mono tr t vC W (Nat.le_of_lt_succ ht₀) z hz_t₀
          have hzeq : z = y' := hw₁_only_end z (mem_of_mem_dropLast hz1) hz_tau
          subst hzeq
          have hz2' : z ∈ walkVerts G z w₂ := walkVerts_head G z w₂
          by_cases hlt : t₀ < τ
          · exact hdec₂ t₀ hlt z hz2' hz_t₀
          · have heq : t₀ = τ := by omega
            rw [heq]
            have hzp : tr.comp τ z pB = true := (hf.2.1 τ z pB).mpr ⟨w₂, hw₂_simp.1⟩
            rw [tr.comp_symm]; exact hzp
        · by_cases hlt : t₀ < τ
          · exact hdec₂ t₀ hlt z hz2 hz_t₀
          · have heq : t₀ = τ := by omega
            rw [heq]
            obtain ⟨_, wb, _, _, hwb⟩ := walk_split_at G (tr.F τ) hw₂_simp.1 hz2
            have hzp : tr.comp τ z pB = true := (hf.2.1 τ z pB).mpr ⟨wb, hwb⟩
            rw [tr.comp_symm]; exact hzp
private theorem exists_min_nat_flip (P : Nat → Prop) [DecidablePred P] (t : Nat)
    (h0 : ¬ P 0) (ht : P t) :
    ∃ t₂, 1 ≤ t₂ ∧ t₂ ≤ t ∧ P t₂ ∧ ¬ P (t₂ - 1) := by
  induction t with
  | zero => exact absurd ht h0
  | succ k ih =>
    by_cases hk : P k
    · obtain ⟨t₂, h1, h2, hp, hnp⟩ := ih hk
      exact ⟨t₂, h1, Nat.le_succ_of_le h2, hp, hnp⟩
    · exact ⟨k + 1, by omega, Nat.le_refl _, ht, hk⟩
private theorem forb_foldl_le_one_of_end {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (hf : ufForestValid tr) {t₀ t_max : Nat} (hle : t₀ ≤ t_max)
    (x y : Fin n) (w : List (Fin E)) (hw : isSimpleWalk G (tr.F t_max) x y w) :
    w.foldl (fun acc e => acc +
      if tr.comp t₀ (uEp G e) (vEp G e) then 0
      else (if ufActive tr t₀ (uEp G e) && !(!tr.comp t₀ y (uEp G e)) then 1 else 0) +
           (if ufActive tr t₀ (vEp G e) && !(!tr.comp t₀ y (vEp G e)) then 1 else 0)) 0 ≤ 1 := by
  have hle_cross : ∀ (z : Fin n) (l : List (Fin E)),
      isWalk G (tr.F t_max) z y l →
      l.foldl (fun acc e => acc +
        if tr.comp t₀ (uEp G e) (vEp G e) then 0
        else (if ufActive tr t₀ (uEp G e) && !(!tr.comp t₀ y (uEp G e)) then 1 else 0) +
             (if ufActive tr t₀ (vEp G e) && !(!tr.comp t₀ y (vEp G e)) then 1 else 0)) 0
        ≤ walkCrossCount G (tr.comp t₀ y) z l := by
    intro z l; induction l generalizing z with
    | nil => intro _; simp [walkCrossCount]
    | cons e rest ih =>
      intro hwalk
      rw [foldl_add_cons]
      simp only [walkCrossCount]
      rcases hwalk with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
      · rw [edgeOther_uEp G e hu]
        have hrec := ih (vEp G e) hr
        have hedge : (if tr.comp t₀ (uEp G e) (vEp G e) then 0
            else (if ufActive tr t₀ (uEp G e) && !(!tr.comp t₀ y (uEp G e)) then 1 else 0) +
                 (if ufActive tr t₀ (vEp G e) && !(!tr.comp t₀ y (vEp G e)) then 1 else 0))
            ≤ (if (tr.comp t₀ y z != tr.comp t₀ y (vEp G e)) = true then 1 else 0) := by
          rw [← hu]
          cases hc : tr.comp t₀ (uEp G e) (vEp G e)
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_not]
            cases h1 : tr.comp t₀ y (uEp G e) <;> cases h2 : tr.comp t₀ y (vEp G e)
            · simp
            · cases ufActive tr t₀ (vEp G e) <;> simp
            · cases ufActive tr t₀ (uEp G e) <;> simp
            · have htrans := tr.comp_trans t₀ (uEp G e) y (vEp G e) (by rw [tr.comp_symm]; exact h1) h2
              rw [htrans] at hc; cases hc
          · simp
        omega
      · rw [edgeOther_vEp G e hv]
        have hrec := ih (uEp G e) hr
        have hedge : (if tr.comp t₀ (uEp G e) (vEp G e) then 0
            else (if ufActive tr t₀ (uEp G e) && !(!tr.comp t₀ y (uEp G e)) then 1 else 0) +
                 (if ufActive tr t₀ (vEp G e) && !(!tr.comp t₀ y (vEp G e)) then 1 else 0))
            ≤ (if (tr.comp t₀ y z != tr.comp t₀ y (uEp G e)) = true then 1 else 0) := by
          rw [← hv]
          cases hc : tr.comp t₀ (uEp G e) (vEp G e)
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_not]
            cases h1 : tr.comp t₀ y (uEp G e) <;> cases h2 : tr.comp t₀ y (vEp G e)
            · simp
            · cases ufActive tr t₀ (vEp G e) <;> simp
            · cases ufActive tr t₀ (uEp G e) <;> simp
            · have htrans := tr.comp_trans t₀ (uEp G e) y (vEp G e) (by rw [tr.comp_symm]; exact h1) h2
              rw [htrans] at hc; cases hc
          · simp
        omega
  have h1 := hle_cross x w hw.1
  have hw_rev : isWalk G (tr.F t_max) y x w.reverse := isWalk_reverse G (tr.F t_max) hw.1
  have hnd_rev : (walkVerts G y w.reverse).Nodup := by
    have hverts_rev : ∀ (a b : Fin n) (l : List (Fin E)),
        isWalk G (tr.F t_max) a b l →
        walkVerts G b l.reverse = (walkVerts G a l).reverse := by
      intro a b l; induction l generalizing a with
      | nil => intro h; simp only [isWalk] at h; subst h; simp [walkVerts]
      | cons e rest ih =>
        intro h
        rcases h with ⟨he, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
        · have hrev_rest := isWalk_reverse G (tr.F t_max) hr
          rw [List.reverse_cons, walkVerts_append G (tr.F t_max) hrev_rest]
          rw [ih (vEp G e) hr]
          simp only [walkVerts, edgeOther_uEp G e hu, edgeOther_vEp G e rfl]
          have hne : (walkVerts G (vEp G e) rest).reverse ≠ [] := by
            cases rest <;> simp [walkVerts]
          have hdl : ((walkVerts G (vEp G e) rest).reverse).dropLast ++ [vEp G e, a]
              = (walkVerts G (vEp G e) rest).reverse ++ [a] := by
            have hgl : (walkVerts G (vEp G e) rest).reverse.getLast hne = vEp G e := by
              rw [List.getLast_reverse]
              cases rest <;> simp [walkVerts]
            have hconcat := dropLast_append_getLast_eq _ hne
            rw [hgl] at hconcat
            calc ((walkVerts G (vEp G e) rest).reverse).dropLast ++ [vEp G e, a]
                = (((walkVerts G (vEp G e) rest).reverse).dropLast ++ [vEp G e]) ++ [a] := by simp
              _ = (walkVerts G (vEp G e) rest).reverse ++ [a] := by rw [hconcat]
          rw [List.reverse_cons, ← hu]; rw [← hu] at hdl
          exact hdl
        · have hrev_rest := isWalk_reverse G (tr.F t_max) hr
          rw [List.reverse_cons, walkVerts_append G (tr.F t_max) hrev_rest]
          rw [ih (uEp G e) hr]
          simp only [walkVerts, edgeOther_vEp G e hv, edgeOther_uEp G e rfl]
          have hne : (walkVerts G (uEp G e) rest).reverse ≠ [] := by
            cases rest <;> simp [walkVerts]
          have hdl : ((walkVerts G (uEp G e) rest).reverse).dropLast ++ [uEp G e, a]
              = (walkVerts G (uEp G e) rest).reverse ++ [a] := by
            have hgl : (walkVerts G (uEp G e) rest).reverse.getLast hne = uEp G e := by
              rw [List.getLast_reverse]
              cases rest <;> simp [walkVerts]
            have hconcat := dropLast_append_getLast_eq _ hne
            rw [hgl] at hconcat
            calc ((walkVerts G (uEp G e) rest).reverse).dropLast ++ [uEp G e, a]
                = (((walkVerts G (uEp G e) rest).reverse).dropLast ++ [uEp G e]) ++ [a] := by simp
              _ = (walkVerts G (uEp G e) rest).reverse ++ [a] := by rw [hconcat]
          rw [List.reverse_cons, ← hv]; rw [← hv] at hdl
          exact hdl
    rw [hverts_rev x y w hw.1]
    exact nodup_reverse_of_nodup hw.2
  have hrev_eq := walkCrossCount_reverse G (tr.comp t₀ y) x y w (isWalk_mono G (fun _ _ => rfl) hw.1)
  have hcontig := forest_cluster_contiguity tr hf hle y ⟨hw_rev, hnd_rev⟩
  have hgl_rev : (walkVerts G y w.reverse).getLast (by cases w.reverse <;> simp [walkVerts]) = x := by
    have hgen : ∀ (a b : Fin n) (l : List (Fin E)) (hw' : isWalk G (tr.F t_max) a b l),
        (walkVerts G a l).getLast (by cases l <;> simp [walkVerts]) = b := by
      intro a b l; induction l generalizing a with
      | nil => intro h; simp only [isWalk] at h; subst h; simp [walkVerts]
      | cons e rest ih =>
        intro h; rcases h with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
        · simp only [walkVerts, edgeOther_uEp G e hu]
          have hne : walkVerts G (vEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
          rw [List.getLast_cons hne]; exact ih _ hr
        · simp only [walkVerts, edgeOther_vEp G e hv]
          have hne : walkVerts G (uEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
          rw [List.getLast_cons hne]; exact ih _ hr
    exact hgen y x w.reverse hw_rev
  have hw_rev_gl : isWalk G (fun _ => true) y ((walkVerts G y w.reverse).getLast (by cases w.reverse <;> simp [walkVerts])) w.reverse := by
    rw [hgl_rev]; exact isWalk_mono G (fun _ _ => rfl) hw_rev
  have hbound := walkCrossCount_le_of_contiguous G (tr.comp t₀ y) y w.reverse hw_rev_gl hcontig
  have hyy : tr.comp t₀ y y = true := tr.comp_refl t₀ y
  simp only [hyy, ↓reduceIte] at hbound
  omega
private theorem subAddEdges_walk_connected {n E : Nat} {G : FinGraph n E} (H : Subgraph G)
    (x y : Fin n) (w : List (Fin E)) (hw : isWalk G (fun _ => true) x y w)
    (_hH_x : (subAddEdges H w).V x = true)
    (hmeets : subCompMeets H (fun v => (walkVerts G x w).contains v)) :
    subConnected (subAddEdges H w) := by
  have hwalk_sub : ∀ z ∈ walkVerts G x w, ∃ p, isWalk G (subAddEdges H w).Eset x z p := by
    intro z hz
    obtain ⟨wa, _, heq, hwa, _⟩ := walk_split_at G (fun _ => true) hw hz
    refine ⟨wa, ?_⟩
    have hmono : ∀ e, (fun e' => decide (e' ∈ wa)) e = true → (subAddEdges H w).Eset e = true := by
      intro e he
      have hmem : e ∈ wa := of_decide_eq_true he
      exact subAddEdges_mem_E H w e (by rw [heq]; exact List.mem_append_left _ hmem)
    have hwa' : ∀ (a b : Fin n) (l : List (Fin E)), isWalk G (fun _ => true) a b l →
        (∀ e ∈ l, (subAddEdges H w).Eset e = true) → isWalk G (subAddEdges H w).Eset a b l := by
      intro a b l; induction l generalizing a with
      | nil => intro h _; exact h
      | cons e rest ih =>
        intro h hmem
        rcases h with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
        · exact ⟨hmem e List.mem_cons_self, Or.inl ⟨hu, ih _ hr (fun e' he' => hmem e' (List.mem_cons_of_mem e he'))⟩⟩
        · exact ⟨hmem e List.mem_cons_self, Or.inr ⟨hv, ih _ hr (fun e' he' => hmem e' (List.mem_cons_of_mem e he'))⟩⟩
    exact hwa' x z wa hwa (fun e he => subAddEdges_mem_E H w e (by rw [heq]; exact List.mem_append_left _ he))
  have hto_x : ∀ v, (subAddEdges H w).V v = true → ∃ p, isWalk G (subAddEdges H w).Eset x v p := by
    intro v hv
    rcases subAddEdges_V_or H w v hv with hH | ⟨e, he, hv_ep⟩
    · obtain ⟨z, p1, hz_cont, hp1⟩ := hmeets v hH
      have hz_mem : z ∈ walkVerts G x w := by
        have := List.contains_iff_exists_mem_beq.mp hz_cont
        obtain ⟨z', hz', hbeq⟩ := this
        rw [eq_of_beq hbeq]; exact hz'
      obtain ⟨p2, hp2⟩ := hwalk_sub z hz_mem
      have hp1_up : isWalk G (subAddEdges H w).Eset v z p1 :=
        isWalk_mono G (subAddEdges_E_sub H w) hp1
      exact ⟨p2 ++ p1.reverse, isWalk_append G _ hp2 (isWalk_reverse G _ hp1_up)⟩
    · have hv_mem : v ∈ walkVerts G x w := by
        have hgen : ∀ (a b : Fin n) (l : List (Fin E)), isWalk G (fun _ => true) a b l →
            ∀ e' ∈ l, uEp G e' ∈ walkVerts G a l ∧ vEp G e' ∈ walkVerts G a l := by
          intro a b l; induction l generalizing a with
          | nil => intro _ _ he'; cases he'
          | cons e₁ rest ih =>
            intro h e' he'
            rcases h with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
            · simp only [walkVerts, edgeOther_uEp G e₁ hu]
              rcases List.mem_cons.mp he' with rfl | hrest
              · exact ⟨by rw [hu]; exact List.mem_cons_self, List.mem_cons_of_mem _ (walkVerts_head G _ rest)⟩
              · have ⟨h1, h2⟩ := ih _ hr e' hrest
                exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
            · simp only [walkVerts, edgeOther_vEp G e₁ hv]
              rcases List.mem_cons.mp he' with rfl | hrest
              · exact ⟨List.mem_cons_of_mem _ (walkVerts_head G _ rest), by rw [hv]; exact List.mem_cons_self⟩
              · have ⟨h1, h2⟩ := ih _ hr e' hrest
                exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
        have ⟨hu, hv'⟩ := hgen x y w hw e he
        rcases hv_ep with rfl | rfl
        · exact hu
        · exact hv'
      exact hwalk_sub v hv_mem
  intro u v hu hv
  obtain ⟨pu, hpu⟩ := hto_x u hu
  obtain ⟨pv, hpv⟩ := hto_x v hv
  exact ⟨pu.reverse ++ pv, isWalk_append G _ (isWalk_reverse G _ hpu) hpv⟩
private theorem part1_step {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (hval : ufValidTrace tr) (hf : ufForestValid tr)
    (t : Nat) (ht : t ≥ 1)
    (ih1 : ∀ t', t' < t → t' ≥ 1 → Part1At tr t')
    (ih2 : ∀ t', t' < t → Part2At tr t') :
    Part1At tr t := by
  intro vC W hC_noB hW_ne hCW_odd
  have hreach_0 : reachW tr t vC W 0 = fun w => tr.comp t vC w && W w := by
    funext v; unfold reachW
    cases h1 : tr.comp t vC v <;> cases h2 : W v
    · cases h : (List.finRange n).any (fun w => tr.comp t vC w && W w && tr.comp 0 w v)
      · rfl
      · obtain ⟨w, _, hc⟩ := List.any_eq_true.mp h
        have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hc
        have ⟨hwC, _⟩ := Bool.and_eq_true_iff.mp h12
        rw [tr.comp_zero] at h3; rw [eq_of_beq h3] at hwC; rw [h1] at hwC; cases hwC
    · cases h : (List.finRange n).any (fun w => tr.comp t vC w && W w && tr.comp 0 w v)
      · rfl
      · obtain ⟨w, _, hc⟩ := List.any_eq_true.mp h
        have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hc
        have ⟨hwC, _⟩ := Bool.and_eq_true_iff.mp h12
        rw [tr.comp_zero] at h3; rw [eq_of_beq h3] at hwC; rw [h1] at hwC; cases hwC
    · cases h : (List.finRange n).any (fun w => tr.comp t vC w && W w && tr.comp 0 w v)
      · rfl
      · obtain ⟨w, _, hc⟩ := List.any_eq_true.mp h
        have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hc
        have ⟨_, hwW⟩ := Bool.and_eq_true_iff.mp h12
        rw [tr.comp_zero] at h3; rw [eq_of_beq h3] at hwW; rw [h2] at hwW; cases hwW
    · exact List.any_eq_true.mpr ⟨v, List.mem_finRange v, by simp [h1, h2, tr.comp_refl]⟩
  have hreach_t : reachW tr t vC W t = tr.comp t vC := by
    funext v; unfold reachW
    obtain ⟨w₀, hw₀C, hw₀W⟩ := hW_ne
    cases hCv : tr.comp t vC v
    · cases h : (List.finRange n).any (fun w => tr.comp t vC w && W w && tr.comp t w v)
      · rfl
      · obtain ⟨w, _, hc⟩ := List.any_eq_true.mp h
        have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hc
        have ⟨hwC, _⟩ := Bool.and_eq_true_iff.mp h12
        have := tr.comp_trans t vC w v hwC h3
        rw [hCv] at this; cases this
    · have hw₀v : tr.comp t w₀ v = true :=
        tr.comp_trans t w₀ vC v (by rw [tr.comp_symm]; exact hw₀C) hCv
      exact List.any_eq_true.mpr ⟨w₀, List.mem_finRange w₀, by simp [hw₀C, hw₀W, hw₀v]⟩
  have hzero_t : cardV (fun w => tr.comp t vC w && !reachW tr t vC W t w && syndrome G B N w) = 0 := by
    rw [hreach_t]; unfold cardV; rw [countP_eq_foldl]
    have hz : ∀ l : List (Fin n),
        l.foldl (fun acc w => acc + if (tr.comp t vC w && !tr.comp t vC w && syndrome G B N w) = true then 1 else 0) 0 = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons a ta iha => rw [foldl_add_cons, iha]; cases tr.comp t vC a <;> simp
    exact hz (List.finRange n)
  have hodd_0 : cardV (fun w => tr.comp t vC w && !reachW tr t vC W 0 w && syndrome G B N w) % 2 = 1 := by
    have heq : (fun w => tr.comp t vC w && !reachW tr t vC W 0 w && syndrome G B N w)
        = (fun w => tr.comp t vC w && !W w && syndrome G B N w) := by
      funext w; rw [hreach_0]; dsimp only; cases tr.comp t vC w <;> cases W w <;> cases syndrome G B N w <;> rfl
    rw [heq]; exact hCW_odd
  have hflip := exists_min_nat_flip
    (fun τ => cardV (fun w => tr.comp t vC w && !reachW tr t vC W τ w && syndrome G B N w) % 2 = 0)
    t
    (by omega)
    (by rw [hzero_t])
  obtain ⟨t₂, ht₂_ge1, ht₂_le_t, ht₂_even, ht₂_prev_odd⟩ := hflip
  let D : Fin n → Bool := fun w => reachW tr t vC W t₂ w && !reachW tr t vC W (t₂ - 1) w
  have hreach_sub_C : ∀ τ, τ ≤ t → ∀ w, reachW tr t vC W τ w = true → tr.comp t vC w = true := by
    intro τ hle w hw
    unfold reachW at hw
    obtain ⟨w₀, _, hc⟩ := List.any_eq_true.mp hw
    have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hc
    have ⟨hw₀C, _⟩ := Bool.and_eq_true_iff.mp h12
    exact tr.comp_trans t vC w₀ w hw₀C (comp_mono_le tr hle w₀ w h3)
  have hD_closed : ∀ u v, D u = true → tr.comp (t₂ - 1) u v = true → D v = true := by
    intro u v hu huv
    have ⟨hu2, hu1⟩ := Bool.and_eq_true_iff.mp hu
    have hv2 := reachW_closed tr t vC W t₂ u v hu2 (comp_mono_le tr (by omega) u v huv)
    have hv1 : (!reachW tr t vC W (t₂ - 1) v) = true := by
      cases h : reachW tr t vC W (t₂ - 1) v
      · rfl
      · have := reachW_closed tr t vC W (t₂ - 1) v u h (by rw [tr.comp_symm]; exact huv)
        rw [this] at hu1; cases hu1
    simp [D, hv2, hv1]
  have hD_odd : cardV (fun w => D w && syndrome G B N w) % 2 = 1 := by
    have hsplit := cardV_or_disj
      (fun w => tr.comp t vC w && !reachW tr t vC W t₂ w && syndrome G B N w)
      (fun w => D w && syndrome G B N w)
      (fun w => by simp [D]; cases reachW tr t vC W t₂ w <;> simp)
    have heq : (fun w => (tr.comp t vC w && !reachW tr t vC W t₂ w && syndrome G B N w) || (D w && syndrome G B N w))
        = (fun w => tr.comp t vC w && !reachW tr t vC W (t₂ - 1) w && syndrome G B N w) := by
      funext w; simp only [D]
      cases h1 : reachW tr t vC W (t₂ - 1) w
      · cases h2 : reachW tr t vC W t₂ w
        · simp
        · have hC := hreach_sub_C t₂ ht₂_le_t w h2
          simp [hC]
      · have h2 := reachW_mono tr t vC W (by omega : t₂ - 1 ≤ t₂) w h1
        simp [h2]
    rw [heq] at hsplit; omega
  obtain ⟨vS₀, hvS₀_D, hvS₀_odd⟩ := odd_union_has_odd_comp tr (t₂ - 1) D hD_closed hD_odd
  have hvS₀_act : ufActive tr (t₂ - 1) vS₀ = true := by
    unfold ufActive
    have hnoB : (List.finRange n).all (fun w => !tr.comp (t₂ - 1) vS₀ w || !B w) = true := by
      apply List.all_eq_true.mpr; intro w _
      cases hc : tr.comp (t₂ - 1) vS₀ w
      · simp
      · have hwD := hD_closed vS₀ w hvS₀_D hc
        have hwC := hreach_sub_C t₂ ht₂_le_t w (Bool.and_eq_true_iff.mp hwD).1
        simp [hC_noB w hwC]
    simp [hnoB, hvS₀_odd]
  let Pstart : Fin n → Bool := fun u => D u && ufActive tr (t₂ - 1) u
  have hex_w1 : ∃ u v w, Pstart u = true ∧ reachW tr t vC W (t₂ - 1) v = true ∧
      isSimpleWalk G (tr.F t₂) u v w := by
    have hvS₀_r2 := (Bool.and_eq_true_iff.mp hvS₀_D).1
    unfold reachW at hvS₀_r2
    obtain ⟨w₀, _, hc⟩ := List.any_eq_true.mp hvS₀_r2
    have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hc
    have ⟨hw₀C, hw₀W⟩ := Bool.and_eq_true_iff.mp h12
    have hconn : tr.comp t₂ vS₀ w₀ = true := by rw [tr.comp_symm]; exact h3
    obtain ⟨w_raw, hw_raw⟩ := (hf.2.1 t₂ vS₀ w₀).mp hconn
    obtain ⟨w_s, hw_s, _, _, _⟩ := exists_simpleWalk_of_walk G (tr.F t₂) hw_raw
    have hw₀_r1 : reachW tr t vC W (t₂ - 1) w₀ = true := by
      unfold reachW; exact List.any_eq_true.mpr ⟨w₀, List.mem_finRange w₀, by simp [hw₀C, hw₀W, tr.comp_refl]⟩
    exact ⟨vS₀, w₀, w_s, by simp [Pstart, hvS₀_D, hvS₀_act], hw₀_r1, hw_s⟩
  obtain ⟨uStar, y₀, w₁, huStar_P, hy₀_r1, hw₁_simp, hw₁_min⟩ :=
    exists_min_simpleWalk G (tr.F t₂) Pstart (reachW tr t vC W (t₂ - 1)) hex_w1
  have ⟨huStar_D, huStar_act⟩ := Bool.and_eq_true_iff.mp huStar_P
  have ⟨huStar_r2, huStar_nr1⟩ := Bool.and_eq_true_iff.mp huStar_D
  cases hw₁_eq : w₁ with
  | nil =>
    have heq := hw₁_simp.1; rw [hw₁_eq] at heq; simp only [isWalk] at heq
    rw [heq] at huStar_nr1; rw [hy₀_r1] at huStar_nr1; cases huStar_nr1
  | cons e₀ w₁_rest =>
    rw [hw₁_eq] at hw₁_simp hw₁_min
    have ⟨he₀_F, he₀_dir⟩ := hw₁_simp.1
    let x₁ := edgeOther G e₀ uStar
    have hw₁_rest_walk : isWalk G (tr.F t₂) x₁ y₀ w₁_rest := by
      rcases he₀_dir with ⟨hu, hr⟩ | ⟨hv, hr⟩
      · simp only [x₁, edgeOther_uEp G e₀ hu]; exact hr
      · simp only [x₁, edgeOther_vEp G e₀ hv]; exact hr
    have hw₁_rest_nd : (walkVerts G x₁ w₁_rest).Nodup := by
      have hnd := hw₁_simp.2
      simp only [walkVerts] at hnd
      exact (List.nodup_cons.mp hnd).2
    have hrest_no_Sstar : ∀ z ∈ walkVerts G x₁ w₁_rest, tr.comp (t₂ - 1) uStar z = false := by
      intro z hz
      cases hc : tr.comp (t₂ - 1) uStar z
      · rfl
      · have hzD := hD_closed uStar z huStar_D hc
        have hz_act : ufActive tr (t₂ - 1) z = true := by
          unfold ufActive at huStar_act ⊢
          have heq_c : tr.comp (t₂ - 1) z = tr.comp (t₂ - 1) uStar := by
            funext w
            cases h1 : tr.comp (t₂ - 1) uStar w
            · cases h2 : tr.comp (t₂ - 1) z w
              · rfl
              · have := tr.comp_trans (t₂ - 1) uStar z w hc h2; rw [h1] at this; cases this
            · exact tr.comp_trans (t₂ - 1) z uStar w (by rw [tr.comp_symm]; exact hc) h1
          rw [heq_c]; exact huStar_act
        obtain ⟨wa_s, wb, heq_w, _, hwb⟩ := walk_split_at G (tr.F t₂) hw₁_rest_walk hz
        obtain ⟨wb_s, hwb_s, hwb_len, _, _⟩ := exists_simpleWalk_of_walk G (tr.F t₂) hwb
        have hmin := hw₁_min z y₀ wb_s (by simp [Pstart, hzD, hz_act]) hy₀_r1 hwb_s
        have hlen_w : w₁_rest.length = wa_s.length + wb.length := by rw [heq_w, List.length_append]
        simp only [List.length_cons] at hmin
        omega
    have hrest_only_y₀ : ∀ z ∈ walkVerts G x₁ w₁_rest, reachW tr t vC W (t₂ - 1) z = true → z = y₀ := by
      intro z hz hz_r1
      by_cases hzy : z = y₀
      · exact hzy
      · obtain ⟨wa, wb, heq_w, hwa, hwb⟩ := walk_split_at G (tr.F t₂) hw₁_rest_walk hz
        have hwb_ne : wb ≠ [] := by intro hnil; subst hnil; simp only [isWalk] at hwb; exact hzy hwb
        have hwa_full : isWalk G (tr.F t₂) uStar z (e₀ :: wa) := by
          rcases he₀_dir with ⟨hu, _⟩ | ⟨hv, _⟩
          · exact ⟨he₀_F, Or.inl ⟨hu, by simp only [x₁, edgeOther_uEp G e₀ hu] at hwa; exact hwa⟩⟩
          · exact ⟨he₀_F, Or.inr ⟨hv, by simp only [x₁, edgeOther_vEp G e₀ hv] at hwa; exact hwa⟩⟩
        obtain ⟨wa_s, hwa_s, hwa_len, _, _⟩ := exists_simpleWalk_of_walk G (tr.F t₂) hwa_full
        have hmin := hw₁_min uStar z wa_s huStar_P hz_r1 hwa_s
        have hlen_w : w₁_rest.length = wa.length + wb.length := by rw [heq_w, List.length_append]
        have hwb_pos : 0 < wb.length := by cases wb with | nil => exact absurd rfl hwb_ne | cons _ _ => simp
        simp only [List.length_cons] at hmin hwa_len
        omega
    obtain ⟨pB, w₂, hpB_C, hpB_W, hw₂_simp, hstay₂, hdec₂⟩ :=
      greedy_path_to_W tr hf t vC W (t₂ - 1) (by omega) y₀ hy₀_r1
    let Q_rest := w₁_rest ++ w₂
    have hw₂_up : isWalk G (tr.F t₂) y₀ pB w₂ :=
      isWalk_mono G (F_mono_le tr (by omega : t₂ - 1 ≤ t₂)) hw₂_simp.1
    have hQ_walk : isWalk G (tr.F t₂) x₁ pB Q_rest :=
      isWalk_append G (tr.F t₂) hw₁_rest_walk hw₂_up
    have hQ_nd : (walkVerts G x₁ Q_rest).Nodup := by
      rw [walkVerts_append G (tr.F t₂) hw₁_rest_walk]
      rw [List.nodup_append]
      have hdl : walkVerts G x₁ w₁_rest = (walkVerts G x₁ w₁_rest).dropLast ++ [y₀] := by
        have hgen : ∀ (a : Fin n) (l : List (Fin E)), isWalk G (tr.F t₂) a y₀ l →
            walkVerts G a l = (walkVerts G a l).dropLast ++ [y₀] := by
          intro a l; induction l generalizing a with
          | nil => intro h; simp only [isWalk] at h; subst h; simp [walkVerts]
          | cons e rest ihr =>
            intro h; rcases h with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
            · simp only [walkVerts, edgeOther_uEp G e hu]
              have hne : walkVerts G (vEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
              rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ← ihr _ hr]
            · simp only [walkVerts, edgeOther_vEp G e hv]
              have hne : walkVerts G (uEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
              rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ← ihr _ hr]
        exact hgen x₁ w₁_rest hw₁_rest_walk
      have hnd1 := hw₁_rest_nd
      rw [hdl, List.nodup_append] at hnd1
      refine ⟨hnd1.1, hw₂_simp.2, ?_⟩
      intro a ha b hb hab; subst hab
      have ha_eq : a = y₀ := hrest_only_y₀ a (mem_of_mem_dropLast ha) (hstay₂ a hb)
      subst ha_eq
      exact hnd1.2.2 a ha a List.mem_cons_self rfl
    have hQ_simp : isSimpleWalk G (tr.F t₂) x₁ pB Q_rest := ⟨hQ_walk, hQ_nd⟩
    have hQ_no_Sstar : ∀ z ∈ walkVerts G x₁ Q_rest, tr.comp (t₂ - 1) uStar z = false := by
      intro z hz
      rw [walkVerts_append G (tr.F t₂) hw₁_rest_walk] at hz
      rcases List.mem_append.mp hz with hz1 | hz2
      · exact hrest_no_Sstar z (mem_of_mem_dropLast hz1)
      · cases hc : tr.comp (t₂ - 1) uStar z
        · rfl
        · have hz_r1 := hstay₂ z hz2
          have := reachW_closed tr t vC W (t₂ - 1) z uStar hz_r1 (by rw [tr.comp_symm]; exact hc)
          rw [this] at huStar_nr1; cases huStar_nr1
    have hx1_C : tr.comp t vC x₁ = true := by
      have hcomp_e : tr.comp t₂ uStar x₁ = true := by
        apply (hf.2.1 t₂ uStar x₁).mpr
        refine ⟨[e₀], he₀_F, ?_⟩
        rcases he₀_dir with ⟨hu, _⟩ | ⟨hv', _⟩
        · exact Or.inl ⟨hu, by simp [x₁, edgeOther_uEp G e₀ hu, isWalk]⟩
        · exact Or.inr ⟨hv', by simp [x₁, edgeOther_vEp G e₀ hv', isWalk]⟩
      exact tr.comp_trans t vC uStar x₁ (hreach_sub_C t₂ ht₂_le_t uStar huStar_r2)
        (comp_mono_le tr ht₂_le_t uStar x₁ hcomp_e)
    have hQ_allowed_disj : ∀ t₀, t₀ < t₂ → ∀ z ∈ walkVerts G x₁ Q_rest,
        (!tr.comp t₀ pB z) = true →
        ∀ v, tr.comp t₀ z v = true → W v = false ∧ tr.comp (t₂ - 1) uStar v = false := by
      intro t₀ ht₀ z hz hz_allow v hzv
      have h_noS : tr.comp (t₂ - 1) uStar v = false := by
        cases hc : tr.comp (t₂ - 1) uStar v
        · rfl
        · have hvz := comp_mono_le tr (by omega : t₀ ≤ t₂ - 1) v z (by rw [tr.comp_symm]; exact hzv)
          have := tr.comp_trans (t₂ - 1) uStar v z hc hvz
          rw [hQ_no_Sstar z hz] at this; cases this
      have h_noW : W v = false := by
        cases hWv : W v
        · rfl
        · obtain ⟨wa, _, _, hwa, _⟩ := walk_split_at G (tr.F t₂) hQ_walk hz
          have hx1_z : tr.comp t₂ x₁ z = true := (hf.2.1 t₂ x₁ z).mpr ⟨wa, hwa⟩
          have hz_C := tr.comp_trans t vC x₁ z hx1_C (comp_mono_le tr ht₂_le_t x₁ z hx1_z)
          have hv_C := tr.comp_trans t vC z v hz_C (comp_mono_le tr (by omega) z v hzv)
          have hz_rt0 : reachW tr t vC W t₀ z = true := by
            unfold reachW
            exact List.any_eq_true.mpr ⟨v, List.mem_finRange v, by
              simp [hv_C, hWv, (by rw [tr.comp_symm]; exact hzv : tr.comp t₀ v z = true)]⟩
          have hz_r1 : reachW tr t vC W (t₂ - 1) z = true :=
            reachW_mono tr t vC W (by omega : t₀ ≤ t₂ - 1) z hz_rt0
          have hz_in_w2 : z ∈ walkVerts G y₀ w₂ := by
            rw [walkVerts_append G (tr.F t₂) hw₁_rest_walk] at hz
            rcases List.mem_append.mp hz with hz1 | hz2
            · have hzeq := hrest_only_y₀ z (mem_of_mem_dropLast hz1) hz_r1
              subst hzeq; exact walkVerts_head G z w₂
            · exact hz2
          have hpBz : tr.comp t₀ pB z = true := by
            by_cases hlt : t₀ < t₂ - 1
            · exact hdec₂ t₀ hlt z hz_in_w2 hz_rt0
            · have heq : t₀ = t₂ - 1 := by omega
              rw [heq]
              obtain ⟨_, wb, _, _, hwb⟩ := walk_split_at G (tr.F (t₂ - 1)) hw₂_simp.1 hz_in_w2
              have hzp : tr.comp (t₂ - 1) z pB = true := (hf.2.1 (t₂ - 1) z pB).mpr ⟨wb, hwb⟩
              rw [tr.comp_symm]; exact hzp
          rw [hpBz] at hz_allow; cases hz_allow
      exact ⟨h_noW, h_noS⟩
    let U₀ : Fin n → Bool := fun v => (walkVerts G x₁ Q_rest).contains v && !W v && !tr.comp (t₂ - 1) uStar v
    have hU₀_ok : ∀ t₀, t₀ < t₂ → ∀ v ∈ walkVerts G x₁ Q_rest,
        ufActive tr t₀ v = true → (!tr.comp t₀ pB v) = true → U₀ v = true := by
      intro t₀ ht₀ v hv _ hv_allow
      have ⟨hv_noW, hv_noS⟩ := hQ_allowed_disj t₀ ht₀ v hv hv_allow v (tr.comp_refl t₀ v)
      simp [U₀, hv_noW, hv_noS, hv]
    have hp1_lt : ∀ t₀, t₀ < t₂ → t₀ = 0 ∨ Part1At tr t₀ := by
      intro t₀ ht₀
      cases t₀ with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr (ih1 (k + 1) (by omega) (by omega))
    obtain ⟨H_sw, hsw_U0, hsw_Vnew, hsw_E, hsw_meets, hsw_ineq⟩ :=
      uf_sweep_path tr hval hf t₂ hp1_lt x₁ pB Q_rest hQ_simp U₀
        (fun t₀ v => !tr.comp t₀ pB v) hU₀_ok (fun _ => 1)
        (fun t₀ ht₀ => forb_foldl_le_one_of_end tr hf (by omega) x₁ pB Q_rest hQ_simp)
    have hrange_sum : (List.range t₂).foldl (fun acc (_ : Nat) => acc + 1) 0 = t₂ := by
      have hgen : ∀ k, (List.range k).foldl (fun acc (_ : Nat) => acc + 1) 0 = k := by
        intro k; induction k with
        | zero => rfl
        | succ m ihm => rw [List.range_succ, List.foldl_append, ihm]; rfl
      exact hgen t₂
    rw [hrange_sum] at hsw_ineq
    have hsw_disj : ∀ v, H_sw.V v = true → W v = false ∧ tr.comp (t₂ - 1) uStar v = false := by
      intro v hv
      cases hU : U₀ v
      · obtain ⟨t₀, ht₀, vA, hvA_mem, _, hvA_allow, hvA_v⟩ := hsw_Vnew v hv hU
        exact hQ_allowed_disj t₀ ht₀ vA hvA_mem hvA_allow v hvA_v
      · simp only [U₀] at hU
        have ⟨h12, hnoS⟩ := Bool.and_eq_true_iff.mp hU
        have ⟨_, hnoW⟩ := Bool.and_eq_true_iff.mp h12
        exact ⟨by cases hW : W v <;> simp_all,
               by cases hS : tr.comp (t₂ - 1) uStar v <;> simp_all⟩
    have hsw_in_C : ∀ v, H_sw.V v = true → tr.comp t vC v = true := by
      intro v hv
      cases hU : U₀ v
      · obtain ⟨t₀, ht₀, vA, hvA_mem, _, _, hvA_v⟩ := hsw_Vnew v hv hU
        obtain ⟨wa, _, _, hwa, _⟩ := walk_split_at G (tr.F t₂) hQ_walk hvA_mem
        have hx1_vA : tr.comp t₂ x₁ vA = true := (hf.2.1 t₂ x₁ vA).mpr ⟨wa, hwa⟩
        have hvA_C := tr.comp_trans t vC x₁ vA hx1_C (comp_mono_le tr ht₂_le_t x₁ vA hx1_vA)
        exact tr.comp_trans t vC vA v hvA_C (comp_mono_le tr (by omega) vA v hvA_v)
      · have hv_cont := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hU).1).1
        obtain ⟨v', hv'_mem, hbeq⟩ := List.contains_iff_exists_mem_beq.mp hv_cont
        rw [eq_of_beq hbeq]
        obtain ⟨wa, _, _, hwa, _⟩ := walk_split_at G (tr.F t₂) hQ_walk hv'_mem
        have hx1_v : tr.comp t₂ x₁ v' = true := (hf.2.1 t₂ x₁ v').mpr ⟨wa, hwa⟩
        exact tr.comp_trans t vC x₁ v' hx1_C (comp_mono_le tr ht₂_le_t x₁ v' hx1_v)
    obtain ⟨H_S, hHS_u, hHS_inS, hHS_E, hHS_conn, hHS_ineq⟩ :=
      ih2 (t₂ - 1) (by omega) uStar huStar_act
    have ht2_eq : (t₂ - 1) + 1 = t₂ := by omega
    rw [ht2_eq] at hHS_ineq
    let H_path := subAddEdges (subAddEdge H_sw e₀) Q_rest
    let H' := subUnion H_path H_S
    have hH'_pB : H'.V pB = true := by
      have hpB_path : H_path.V pB = true := by
        cases hQ_eq : Q_rest with
        | nil =>
          have hx1_eq : x₁ = pB := by rw [hQ_eq] at hQ_walk; exact hQ_walk
          rw [← hx1_eq]
          simp only [H_path, hQ_eq, subAddEdges, subAddEdge]
          rcases he₀_dir with ⟨hu, _⟩ | ⟨hv', _⟩
          · simp [x₁, edgeOther_uEp G e₀ hu]
          · simp [x₁, edgeOther_vEp G e₀ hv']
        | cons e₁ rest =>
          have hgen : ∀ (a : Fin n) (l : List (Fin E)), l ≠ [] → isWalk G (tr.F t₂) a pB l →
              ∃ e ∈ l, pB = uEp G e ∨ pB = vEp G e := by
            intro a l hne; induction l generalizing a with
            | nil => exact absurd rfl hne
            | cons e' r ihr =>
              intro hw'
              rcases hw' with ⟨_, ⟨hu, hr⟩ | ⟨hv', hr⟩⟩
              · cases r with
                | nil => simp only [isWalk] at hr; exact ⟨e', List.mem_cons_self, Or.inr hr.symm⟩
                | cons _ _ =>
                  obtain ⟨e'', he'', h⟩ := ihr _ (by simp) hr
                  exact ⟨e'', List.mem_cons_of_mem _ he'', h⟩
              · cases r with
                | nil => simp only [isWalk] at hr; exact ⟨e', List.mem_cons_self, Or.inl hr.symm⟩
                | cons _ _ =>
                  obtain ⟨e'', he'', h⟩ := ihr _ (by simp) hr
                  exact ⟨e'', List.mem_cons_of_mem _ he'', h⟩
          obtain ⟨e', he', hep⟩ := hgen x₁ Q_rest (by rw [hQ_eq]; simp) hQ_walk
          have he'_E : H_path.Eset e' = true := subAddEdges_mem_E (subAddEdge H_sw e₀) Q_rest e' he'
          rcases hep with rfl | rfl
          · exact (H_path.ep_in_V e' he'_E).1
          · exact (H_path.ep_in_V e' he'_E).2
      simp [H', subUnion, hpB_path]
    have hH'_in_C : ∀ v, H'.V v = true → tr.comp t vC v = true := by
      intro v hv
      simp only [H', subUnion] at hv
      rcases Bool.or_eq_true_iff.mp hv with h1 | h2
      · rcases subAddEdges_V_or (subAddEdge H_sw e₀) Q_rest v h1 with h1a | ⟨e, he, hv_ep⟩
        · simp only [subAddEdge] at h1a
          rcases Bool.or_eq_true_iff.mp h1a with h1b | hvEq
          · rcases Bool.or_eq_true_iff.mp h1b with hsw | huEq
            · exact hsw_in_C v hsw
            · rw [eq_of_beq huEq]
              rcases he₀_dir with ⟨hu, _⟩ | ⟨hv', _⟩
              · rw [hu]; exact hreach_sub_C t₂ ht₂_le_t uStar huStar_r2
              · have hcomp_e : tr.comp t₂ uStar (uEp G e₀) = true :=
                  (hf.2.1 t₂ uStar (uEp G e₀)).mpr ⟨[e₀], he₀_F, Or.inr ⟨hv', rfl⟩⟩
                exact tr.comp_trans t vC uStar _ (hreach_sub_C t₂ ht₂_le_t uStar huStar_r2)
                  (comp_mono_le tr ht₂_le_t _ _ hcomp_e)
          · rw [eq_of_beq hvEq]
            rcases he₀_dir with ⟨hu, _⟩ | ⟨hv', _⟩
            · have hcomp_e : tr.comp t₂ uStar (vEp G e₀) = true :=
                (hf.2.1 t₂ uStar (vEp G e₀)).mpr ⟨[e₀], he₀_F, Or.inl ⟨hu, rfl⟩⟩
              exact tr.comp_trans t vC uStar _ (hreach_sub_C t₂ ht₂_le_t uStar huStar_r2)
                (comp_mono_le tr ht₂_le_t _ _ hcomp_e)
            · rw [hv']; exact hreach_sub_C t₂ ht₂_le_t uStar huStar_r2
        · have hv_mem : v ∈ walkVerts G x₁ Q_rest := by
            have hgen : ∀ (a b : Fin n) (l : List (Fin E)), isWalk G (tr.F t₂) a b l →
                ∀ e' ∈ l, uEp G e' ∈ walkVerts G a l ∧ vEp G e' ∈ walkVerts G a l := by
              intro a b l; induction l generalizing a with
              | nil => intro _ _ he'; cases he'
              | cons e₁ r ihr =>
                intro hw' e' he'
                rcases hw' with ⟨_, ⟨hu, hr⟩ | ⟨hv', hr⟩⟩
                · simp only [walkVerts, edgeOther_uEp G e₁ hu]
                  rcases List.mem_cons.mp he' with rfl | hrest
                  · exact ⟨by rw [hu]; exact List.mem_cons_self, List.mem_cons_of_mem _ (walkVerts_head G _ r)⟩
                  · have ⟨a1, a2⟩ := ihr _ hr e' hrest; exact ⟨List.mem_cons_of_mem _ a1, List.mem_cons_of_mem _ a2⟩
                · simp only [walkVerts, edgeOther_vEp G e₁ hv']
                  rcases List.mem_cons.mp he' with rfl | hrest
                  · exact ⟨List.mem_cons_of_mem _ (walkVerts_head G _ r), by rw [hv']; exact List.mem_cons_self⟩
                  · have ⟨a1, a2⟩ := ihr _ hr e' hrest; exact ⟨List.mem_cons_of_mem _ a1, List.mem_cons_of_mem _ a2⟩
            have ⟨a1, a2⟩ := hgen x₁ pB Q_rest hQ_walk e he
            rcases hv_ep with rfl | rfl; exact a1; exact a2
          obtain ⟨_, wb, _, _, hwb⟩ := walk_split_at G (tr.F t₂) hQ_walk hv_mem
          have hvpB : tr.comp t₂ v pB = true := (hf.2.1 t₂ v pB).mpr ⟨wb, hwb⟩
          exact tr.comp_trans t vC pB v hpB_C (comp_mono_le tr ht₂_le_t pB v (by rw [tr.comp_symm]; exact hvpB))
      · have hvS := hHS_inS v h2
        exact tr.comp_trans t vC uStar v (hreach_sub_C t₂ ht₂_le_t uStar huStar_r2)
          (comp_mono_le tr (by omega) uStar v hvS)
    have hH'_E : ∀ e, H'.Eset e = true → tr.F t e = true ∨ N e = true := by
      intro e he
      simp only [H', subUnion] at he
      rcases Bool.or_eq_true_iff.mp he with h1 | h2
      · rcases subAddEdges_E_or (subAddEdge H_sw e₀) Q_rest e h1 with h1a | hQ
        · simp only [subAddEdge] at h1a
          rcases Bool.or_eq_true_iff.mp h1a with hsw | he0
          · rcases hsw_E e hsw with hF | hN
            · exact Or.inl (F_mono_le tr ht₂_le_t e hF)
            · exact Or.inr hN
          · rw [eq_of_beq he0]; exact Or.inl (F_mono_le tr ht₂_le_t e₀ he₀_F)
        · have hgen : ∀ (a b : Fin n) (l : List (Fin E)), isWalk G (tr.F t₂) a b l →
              ∀ e' ∈ l, tr.F t₂ e' = true := by
            intro a b l; induction l generalizing a with
            | nil => intro _ _ he'; cases he'
            | cons e₁ r ihr =>
              intro hw' e' he'
              rcases hw' with ⟨hF1, ⟨_, hr⟩ | ⟨_, hr⟩⟩
              · rcases List.mem_cons.mp he' with rfl | hrest; exact hF1; exact ihr _ hr e' hrest
              · rcases List.mem_cons.mp he' with rfl | hrest; exact hF1; exact ihr _ hr e' hrest
          exact Or.inl (F_mono_le tr ht₂_le_t e (hgen x₁ pB Q_rest hQ_walk e hQ))
      · rcases hHS_E e h2 with hF | hN
        · exact Or.inl (F_mono_le tr (by omega) e hF)
        · exact Or.inr hN
    have hH_path_conn : subConnected H_path := by
      have hQ_full_walk : isWalk G (fun _ => true) uStar pB (e₀ :: Q_rest) := by
        have hQ_true := isWalk_mono G (fun _ _ => rfl) hQ_walk
        rcases he₀_dir with ⟨hu, _⟩ | ⟨hv', _⟩
        · exact ⟨rfl, Or.inl ⟨hu, by simp only [x₁, edgeOther_uEp G e₀ hu] at hQ_true; exact hQ_true⟩⟩
        · exact ⟨rfl, Or.inr ⟨hv', by simp only [x₁, edgeOther_vEp G e₀ hv'] at hQ_true; exact hQ_true⟩⟩
      have hH_path_eq : H_path = subAddEdges H_sw (e₀ :: Q_rest) := rfl
      rw [hH_path_eq]
      apply subAddEdges_walk_connected H_sw uStar pB (e₀ :: Q_rest) hQ_full_walk
      · exact subAddEdges_V_sub (subAddEdge H_sw e₀) Q_rest uStar (by
          simp only [subAddEdge]
          rcases he₀_dir with ⟨hu, _⟩ | ⟨hv', _⟩
          · simp [hu]
          · simp [hv'])
      · intro v hv
        obtain ⟨z, p, hzU, hp⟩ := hsw_meets v hv
        have hz_cont := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hzU).1).1
        obtain ⟨z', hz'_mem, hbeq⟩ := List.contains_iff_exists_mem_beq.mp hz_cont
        refine ⟨z, p, ?_, hp⟩
        apply List.contains_iff_exists_mem_beq.mpr
        refine ⟨z', ?_, hbeq⟩
        simp only [walkVerts]
        exact List.mem_cons_of_mem uStar hz'_mem
    have hH_path_uStar : H_path.V uStar = true := by
      exact subAddEdges_V_sub (subAddEdge H_sw e₀) Q_rest uStar (by
        simp only [subAddEdge]
        rcases he₀_dir with ⟨hu, _⟩ | ⟨hv', _⟩
        · simp [hu]
        · simp [hv'])
    have hH'_conn : subConnected H' :=
      subConnected_union H_path H_S hH_path_conn hHS_conn uStar hH_path_uStar hHS_u
    have huStar_noW : W uStar = false := by
      cases hWu : W uStar
      · rfl
      · have hu_C := hreach_sub_C t₂ ht₂_le_t uStar huStar_r2
        have hu_r1 : reachW tr t vC W (t₂ - 1) uStar = true := by
          unfold reachW
          exact List.any_eq_true.mpr ⟨uStar, List.mem_finRange uStar, by simp [hu_C, hWu, tr.comp_refl]⟩
        rw [hu_r1] at huStar_nr1; cases huStar_nr1
    have hH'_meets : subCompMeets H' (fun w => tr.comp t vC w && W w) := by
      intro v hv
      obtain ⟨p, hp⟩ := hH'_conn v pB hv hH'_pB
      exact ⟨pB, p, by simp [hpB_C, hpB_W], hp⟩
    have hne_path : nonErrCount H_path N ≤ nonErrCount H_sw N + 1 + Q_rest.length := by
      have h1 := subAddEdges_nonErrCount_le (subAddEdge H_sw e₀) Q_rest N
      have h2 := subAddEdge_nonErrCount_le H_sw e₀ N
      dsimp only [H_path]
      omega
    have hne_H' : nonErrCount H' N ≤ nonErrCount H_path N + nonErrCount H_S N :=
      nonErrCount_union_le H_path H_S N
    have hdisj_sw_S : ∀ v, !(H_sw.V v && H_S.V v) = true := by
      intro v
      cases h1 : H_sw.V v
      · rfl
      · cases h2 : H_S.V v
        · rfl
        · have hnoS := (hsw_disj v h1).2
          have hinS := hHS_inS v h2
          rw [hinS] at hnoS; cases hnoS
    have hadd_H := HCredit_additive tr t₂ H_sw.V H_S.V hdisj_sw_S
    have hsub_union : ∀ v, (H_sw.V v || H_S.V v) = true → (H'.V v && !W v) = true := by
      intro v hv
      rcases Bool.or_eq_true_iff.mp hv with h1 | h2
      · have hv_path : H_path.V v = true :=
          subAddEdges_V_sub (subAddEdge H_sw e₀) Q_rest v (by simp [subAddEdge, h1])
        have hv_noW := (hsw_disj v h1).1
        simp [H', subUnion, hv_path, hv_noW]
      · have hv_noW : W v = false := by
          cases hWv : W v
          · rfl
          · have hv_C := hH'_in_C v (by simp [H', subUnion, h2])
            have hv_r1 : reachW tr t vC W (t₂ - 1) v = true := by
              unfold reachW
              exact List.any_eq_true.mpr ⟨v, List.mem_finRange v, by simp [hv_C, hWv, tr.comp_refl]⟩
            have := reachW_closed tr t vC W (t₂ - 1) v uStar hv_r1 (by rw [tr.comp_symm]; exact hHS_inS v h2)
            rw [this] at huStar_nr1; cases huStar_nr1
        simp [H', subUnion, h2, hv_noW]
    have hH_le_sub := HCredit_le_of_sub tr t₂ hsub_union
    have hH_mono : HCredit tr t₂ (fun v => H'.V v && !W v) ≤ HCredit tr t (fun v => H'.V v && !W v) :=
      HCredit_mono tr (by omega : t₂ ≤ t) (fun v => H'.V v && !W v)
    exact ⟨H', hH'_in_C, hH'_E, ⟨uStar, by simp [H', subUnion, hHS_u], huStar_noW⟩, hH'_meets, by omega⟩
private theorem chronological_steps {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N)
    (t₁ : Nat) (u : Fin n)
    (k : Nat)
    (hp1 : ∀ τ, t₁ ≤ τ → τ ≤ t₁ + k → τ = 0 ∨ Part1At tr τ)
    (hact : ∀ τ, t₁ ≤ τ → τ ≤ t₁ + k → ufActive tr τ u = true)
    (H_start : Subgraph G)
    (hHs_u : H_start.V u = true)
    (hHs_sub : ∀ v, H_start.V v = true → tr.comp t₁ u v = true)
    (hHs_E : ∀ e, H_start.Eset e = true → tr.F t₁ e = true ∨ N e = true)
    (hHs_conn : subConnected H_start) :
    ∃ H' : Subgraph G,
      H'.V u = true ∧
      (∀ v, H'.V v = true → tr.comp (t₁ + k) u v = true) ∧
      (∀ e, H'.Eset e = true → tr.F (t₁ + k) e = true ∨ N e = true) ∧
      subConnected H' ∧
      nonErrCount H' N + 2 * HCredit tr t₁ H_start.V + 2 * (k + 1)
        ≤ nonErrCount H_start N + 2 * HCredit tr (t₁ + k + 1) H'.V := by
  have hstep : ∀ (t₀ : Nat) (H : Subgraph G),
      (t₀ = 0 ∨ Part1At tr t₀) → ufActive tr t₀ u = true →
      H.V u = true → (∀ v, H.V v = true → tr.comp t₀ u v = true) →
      (∀ e, H.Eset e = true → tr.F t₀ e = true ∨ N e = true) → subConnected H →
      ∃ H' : Subgraph G,
        H'.V u = true ∧
        (∀ v, H'.V v = true → tr.comp t₀ u v = true) ∧
        (∀ e, H'.Eset e = true → tr.F t₀ e = true ∨ N e = true) ∧
        subConnected H' ∧
        nonErrCount H' N + 2 * HCredit tr t₀ H.V + 2 ≤ nonErrCount H N + 2 * HCredit tr (t₀ + 1) H'.V := by
    intro t₀ H hp1_0 hact0 hHu hHsub hHE hHconn
    obtain ⟨H', hVsub, hEsub, hVnew, hEnew, hmeets, hne, hinc⟩ :=
      chronological_coverage_step tr t₀ hp1_0 u hact0 H ⟨u, tr.comp_refl t₀ u, hHu⟩
    have hH'_sub : ∀ v, H'.V v = true → tr.comp t₀ u v = true := by
      intro v hv
      cases hHv : H.V v
      · exact hVnew v hv hHv
      · exact hHsub v hHv
    have hH'_E : ∀ e, H'.Eset e = true → tr.F t₀ e = true ∨ N e = true := by
      intro e he
      cases hHe : H.Eset e
      · exact hEnew e he hHe
      · exact hHE e hHe
    have hH'_conn : subConnected H' := by
      intro a b ha hb
      obtain ⟨za, pa, hzaH, hpa⟩ := hmeets a ha
      obtain ⟨zb, pb, hzbH, hpb⟩ := hmeets b hb
      obtain ⟨pab, hpab⟩ := hHconn za zb hzaH hzbH
      exact ⟨pa ++ pab ++ pb.reverse,
        isWalk_append G _ (isWalk_append G _ hpa (isWalk_mono G hEsub hpab)) (isWalk_reverse G _ hpb)⟩
    have heq_mask : (fun w => H'.V w && tr.comp t₀ u w) = H'.V := by
      funext w; cases hw : H'.V w
      · rfl
      · simp [hH'_sub w hw]
    rw [heq_mask] at hinc
    exact ⟨H', hVsub u hHu, hH'_sub, hH'_E, hH'_conn, by omega⟩
  induction k with
  | zero =>
    obtain ⟨H', hu, hsub, hE, hconn, hineq⟩ :=
      hstep t₁ H_start (hp1 t₁ (Nat.le_refl _) (by omega)) (hact t₁ (Nat.le_refl _) (by omega))
        hHs_u hHs_sub hHs_E hHs_conn
    exact ⟨H', hu, hsub, hE, hconn, by omega⟩
  | succ m ihm =>
    obtain ⟨H₁, h1u, h1sub, h1E, h1conn, h1ineq⟩ :=
      ihm (fun τ h1 h2 => hp1 τ h1 (by omega)) (fun τ h1 h2 => hact τ h1 (by omega))
    have h1sub' : ∀ v, H₁.V v = true → tr.comp (t₁ + m + 1) u v = true :=
      fun v hv => tr.comp_mono (t₁ + m) u v (h1sub v hv)
    have h1E' : ∀ e, H₁.Eset e = true → tr.F (t₁ + m + 1) e = true ∨ N e = true := by
      intro e he; rcases h1E e he with hF | hN
      · exact Or.inl (tr.F_mono (t₁ + m) e hF)
      · exact Or.inr hN
    obtain ⟨H₂, h2u, h2sub, h2E, h2conn, h2ineq⟩ :=
      hstep (t₁ + m + 1) H₁ (hp1 (t₁ + m + 1) (by omega) (by omega)) (hact (t₁ + m + 1) (by omega) (by omega))
        h1u h1sub' h1E' h1conn
    have heq_t : t₁ + m + 1 + 1 = t₁ + (m + 1) + 1 := by omega
    rw [heq_t] at h2ineq
    exact ⟨H₂, h2u, h2sub, h2E, h2conn, by omega⟩
private theorem isWalk_edge_mem {n E : Nat} (G : FinGraph n E) (Eset : Fin E → Bool)
    {a b : Fin n} {l : List (Fin E)} (h : isWalk G Eset a b l) :
    ∀ e ∈ l, Eset e = true := by
  induction l generalizing a with
  | nil => intro _ he; cases he
  | cons e₁ r ih =>
    rcases h with ⟨he₁, ⟨_, hr⟩ | ⟨_, hr⟩⟩ <;>
    · intro e he
      rcases List.mem_cons.mp he with rfl | ht
      · exact he₁
      · exact ih hr e ht
private theorem part2_step {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (hval : ufValidTrace tr) (hf : ufForestValid tr) (t : Nat)
    (ih1 : ∀ t', t' ≤ t → t' ≥ 1 → Part1At tr t')
    (ih2 : ∀ t', t' < t → Part2At tr t') :
    Part2At tr t := by
  intro u hact_t
  have hex_t1 : ∃ t₁, t₁ ≤ t ∧ (∀ τ, t₁ ≤ τ → τ ≤ t → ufActive tr τ u = true) ∧
      (t₁ = 0 ∨ ufActive tr (t₁ - 1) u = false) := by
    have hgen : ∀ a, a ≤ t → (∀ τ, a ≤ τ → τ ≤ t → ufActive tr τ u = true) →
        ∃ t₁, t₁ ≤ a ∧ (∀ τ, t₁ ≤ τ → τ ≤ t → ufActive tr τ u = true) ∧
          (t₁ = 0 ∨ ufActive tr (t₁ - 1) u = false) := by
      intro a; induction a with
      | zero => intro _ hall; exact ⟨0, Nat.le_refl _, hall, Or.inl rfl⟩
      | succ m ihm =>
        intro hm hall
        cases hprev : ufActive tr m u
        · exact ⟨m + 1, Nat.le_refl _, hall, Or.inr hprev⟩
        · obtain ⟨t₁, h1, h2, h3⟩ := ihm (by omega) (fun τ h1 h2 => by
            by_cases heq : τ = m
            · rw [heq]; exact hprev
            · exact hall τ (by omega) h2)
          exact ⟨t₁, by omega, h2, h3⟩
    obtain ⟨t₁, h1, h2, h3⟩ := hgen t (Nat.le_refl _) (fun τ h1 h2 => by
      have heq : τ = t := by omega
      rw [heq]
      exact hact_t)
    exact ⟨t₁, h1, h2, h3⟩
  obtain ⟨t₁, ht1_le_t, hact_range, ht1_edge⟩ := hex_t1
  have hp1_range : ∀ τ, t₁ ≤ τ → τ ≤ t₁ + (t - t₁) → τ = 0 ∨ Part1At tr τ := by
    intro τ _ h2
    cases τ with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr (ih1 (m + 1) (by omega) (by omega))
  have hact_range' : ∀ τ, t₁ ≤ τ → τ ≤ t₁ + (t - t₁) → ufActive tr τ u = true :=
    fun τ h1 h2 => hact_range τ h1 (by omega)
  have ht_eq : t₁ + (t - t₁) = t := by omega
  rcases ht1_edge with rfl | hprev_inact
  · -- Case A (including base t = 0): t₁ = 0
    let H_start : Subgraph G :=
      { V := fun v => v == u
        Eset := fun _ => false
        ep_in_V := fun _ h => by cases h }
    have hHs_u : H_start.V u = true := by simp [H_start]
    have hHs_sub : ∀ v, H_start.V v = true → tr.comp 0 u v = true := by
      intro v hv; simp only [H_start, beq_iff_eq] at hv; rw [hv]; exact tr.comp_refl 0 u
    have hHs_E : ∀ e, H_start.Eset e = true → tr.F 0 e = true ∨ N e = true :=
      fun _ h => by cases h
    have hHs_conn : subConnected H_start := by
      intro a b ha hb
      simp only [H_start, beq_iff_eq] at ha hb; subst ha; subst hb
      exact ⟨[], by simp [isWalk]⟩
    have hHs_ne : nonErrCount H_start N = 0 := by
      unfold nonErrCount cardE
      have hgen : ∀ l : List (Fin E), l.foldl (fun acc (_ : Fin E) => acc + 0) 0 = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons _ rest ih => exact ih
      simp [H_start]
    obtain ⟨H', hu', hsub', hE', hconn', hineq⟩ :=
      chronological_steps tr 0 u t
        (fun τ h1 h2 => hp1_range τ h1 (by omega))
        (fun τ h1 h2 => hact_range' τ h1 (by omega))
        H_start hHs_u hHs_sub hHs_E hHs_conn
    rw [Nat.zero_add] at hsub' hE' hineq
    rw [hHs_ne] at hineq
    exact ⟨H', hu', hsub', hE', hconn', by omega⟩
  · -- Case B: t₁ ≥ 1 and u is inactive at t₁ - 1
    by_cases ht1_zero : t₁ = 0
    · -- Already covered by Case A, repeat cleanly
      subst ht1_zero
      let H_start : Subgraph G :=
        { V := fun v => v == u
          Eset := fun _ => false
          ep_in_V := fun _ h => by cases h }
      have hHs_ne : nonErrCount H_start N = 0 := by
        unfold nonErrCount cardE
        have hgen : ∀ l : List (Fin E), l.foldl (fun acc (_ : Fin E) => acc + 0) 0 = 0 := by
          intro l; induction l with | nil => rfl | cons _ rest ih => exact ih
        simp [H_start]
      obtain ⟨H', hu', hsub', hE', hconn', hineq⟩ :=
        chronological_steps tr 0 u t
          (fun τ h1 h2 => hp1_range τ h1 (by omega))
          (fun τ h1 h2 => hact_range' τ h1 (by omega))
          H_start (by simp [H_start])
          (fun v hv => by simp only [H_start, beq_iff_eq] at hv; rw [hv]; exact tr.comp_refl 0 u)
          (fun _ h => by cases h)
          (fun a b ha hb => by simp only [H_start, beq_iff_eq] at ha hb; subst ha; subst hb; exact ⟨[], by simp [isWalk]⟩)
      rw [Nat.zero_add] at hsub' hE' hineq
      rw [hHs_ne] at hineq
      exact ⟨H', hu', hsub', hE', hconn', by omega⟩
    · have ht1_pos : 1 ≤ t₁ := by omega
      have ht1_eq : (t₁ - 1) + 1 = t₁ := by omega
      have hact_t1 : ufActive tr t₁ u = true := hact_range t₁ (Nat.le_refl _) ht1_le_t
      have hnoB_t1 : ∀ w, tr.comp t₁ u w = true → B w = false := by
        unfold ufActive at hact_t1
        have h1 := (Bool.and_eq_true_iff.mp hact_t1).1
        intro w hw
        have := List.all_eq_true.mp h1 w (List.mem_finRange w)
        cases hBw : B w
        · rfl
        · simp [hw, hBw] at this
      have hodd_t1 : (cardV (fun w => tr.comp t₁ u w && syndrome G B N w)) % 2 = 1 := by
        unfold ufActive at hact_t1
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp hact_t1).2
      have hnoB_prev : (List.finRange n).all (fun w => !tr.comp (t₁ - 1) u w || !B w) = true := by
        refine List.all_eq_true.mpr (fun w _ => ?_)
        cases hc : tr.comp (t₁ - 1) u w
        · simp
        · have hc1 : tr.comp t₁ u w = true := comp_mono_le tr (by omega) u w hc
          simp [hnoB_t1 w hc1]
      have heven_prev : (cardV (fun w => tr.comp (t₁ - 1) u w && syndrome G B N w)) % 2 = 0 := by
        unfold ufActive at hprev_inact
        rw [hnoB_prev, Bool.true_and] at hprev_inact
        have hne : (cardV (fun w => tr.comp (t₁ - 1) u w && syndrome G B N w)) % 2 ≠ 1 :=
          of_decide_eq_false hprev_inact
        omega
      let D : Fin n → Bool := fun w => tr.comp t₁ u w && !tr.comp (t₁ - 1) u w
      have hD_closed : ∀ a b, D a = true → tr.comp (t₁ - 1) a b = true → D b = true := by
        intro a b ha hab
        have ⟨ha1, han⟩ := Bool.and_eq_true_iff.mp ha
        have hb1 := tr.comp_trans t₁ u a b ha1 (comp_mono_le tr (by omega) a b hab)
        have hbn : tr.comp (t₁ - 1) u b = false := by
          cases hc : tr.comp (t₁ - 1) u b
          · rfl
          · have := tr.comp_trans (t₁ - 1) u b a hc (by rw [tr.comp_symm]; exact hab)
            rw [this] at han; cases han
        simp [D, hb1, hbn]
      have hD_odd : (cardV (fun w => D w && syndrome G B N w)) % 2 = 1 := by
        have hsplit := cardV_or_disj
          (fun w => tr.comp (t₁ - 1) u w && syndrome G B N w)
          (fun w => D w && syndrome G B N w)
          (fun w => by simp [D]; cases tr.comp (t₁ - 1) u w <;> simp)
        have heq_f : (fun w => (tr.comp (t₁ - 1) u w && syndrome G B N w) || (D w && syndrome G B N w))
            = (fun w => tr.comp t₁ u w && syndrome G B N w) := by
          funext w
          by_cases h1 : tr.comp (t₁ - 1) u w = true
          · simp [D, h1, comp_mono_le tr (by omega : t₁ - 1 ≤ t₁) u w h1]
          · have h1f : tr.comp (t₁ - 1) u w = false := by cases h : tr.comp (t₁ - 1) u w <;> simp_all
            simp [D, h1f]
        rw [heq_f] at hsplit; omega
      obtain ⟨vS₀, hvS₀_D, hvS₀_odd⟩ := odd_union_has_odd_comp tr (t₁ - 1) D hD_closed hD_odd
      have hvS₀_act : ufActive tr (t₁ - 1) vS₀ = true := by
        unfold ufActive
        refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun w _ => ?_), decide_eq_true hvS₀_odd⟩
        cases hc : tr.comp (t₁ - 1) vS₀ w
        · simp
        · have hwD := hD_closed vS₀ w hvS₀_D hc
          simp [hnoB_t1 w (Bool.and_eq_true_iff.mp hwD).1]
      let Pstart : Fin n → Bool := fun w => D w && ufActive tr (t₁ - 1) w
      let Pend : Fin n → Bool := fun w => tr.comp (t₁ - 1) u w
      have hex_w1 : ∃ a b p, Pstart a = true ∧ Pend b = true ∧ isSimpleWalk G (tr.F t₁) a b p := by
        have hvS₀_u : tr.comp t₁ vS₀ u = true := by
          rw [tr.comp_symm]; exact (Bool.and_eq_true_iff.mp hvS₀_D).1
        obtain ⟨p, hp⟩ := (hf.2.1 t₁ vS₀ u).mp hvS₀_u
        obtain ⟨q, hq, _⟩ := exists_simpleWalk_of_walk G (tr.F t₁) hp
        exact ⟨vS₀, u, q, by simp [Pstart, hvS₀_D, hvS₀_act], tr.comp_refl (t₁ - 1) u, hq⟩
      obtain ⟨uStar, y₀, w₁, huStar_P, hy₀_P, hw₁_simp, hw₁_min⟩ :=
        exists_min_simpleWalk G (tr.F t₁) Pstart Pend hex_w1
      have ⟨huStar_D, huStar_act⟩ := Bool.and_eq_true_iff.mp huStar_P
      have ⟨huStar_C1, huStar_notPrev⟩ := Bool.and_eq_true_iff.mp huStar_D
      have huStar_ne_y₀ : uStar ≠ y₀ := by
        intro heq; subst heq; simp only [Pend] at hy₀_P; rw [hy₀_P] at huStar_notPrev; cases huStar_notPrev
      cases hw₁_eq : w₁ with
      | nil =>
        rw [hw₁_eq] at hw₁_simp
        have := hw₁_simp.1; simp only [isWalk] at this
        exact absurd this huStar_ne_y₀
      | cons e₀ w₁_rest =>
        rw [hw₁_eq] at hw₁_simp
        have ⟨he₀_F, he₀_dir⟩ := hw₁_simp.1
        let x₁ : Fin n := edgeOther G e₀ uStar
        have hw₁_rest_walk : isWalk G (tr.F t₁) x₁ y₀ w₁_rest := by
          rcases he₀_dir with ⟨hu, hr⟩ | ⟨hv', hr⟩
          · simpa [x₁, edgeOther_uEp G e₀ hu] using hr
          · simpa [x₁, edgeOther_vEp G e₀ hv'] using hr
        have hw₁_rest_nd : (walkVerts G x₁ w₁_rest).Nodup := by
          have hnd := hw₁_simp.2
          simp only [walkVerts] at hnd
          exact (List.nodup_cons.mp hnd).2
        have he₀_ep : (uEp G e₀ = uStar ∧ vEp G e₀ = x₁) ∨ (vEp G e₀ = uStar ∧ uEp G e₀ = x₁) := by
          rcases he₀_dir with ⟨hu, _⟩ | ⟨hv', _⟩
          · exact Or.inl ⟨hu, by simp [x₁, edgeOther_uEp G e₀ hu]⟩
          · exact Or.inr ⟨hv', by simp [x₁, edgeOther_vEp G e₀ hv']⟩
        have hrest_no_Sstar : ∀ z ∈ walkVerts G x₁ w₁_rest, tr.comp (t₁ - 1) uStar z = false := by
          intro z hz
          cases hc : tr.comp (t₁ - 1) uStar z
          · rfl
          · obtain ⟨_, wb, hsplit, _, hwb⟩ := walk_split_at G (tr.F t₁) hw₁_rest_walk hz
            obtain ⟨q, hq, hq_le⟩ := exists_simpleWalk_of_walk G (tr.F t₁) hwb
            have hz_D := hD_closed uStar z huStar_D hc
            have hz_act : ufActive tr (t₁ - 1) z = true := by
              have heq_c : tr.comp (t₁ - 1) z = tr.comp (t₁ - 1) uStar := by
                funext w; exact Bool.eq_iff_iff.mpr
                  ⟨fun h => tr.comp_trans (t₁ - 1) uStar z w hc h,
                   fun h => tr.comp_trans (t₁ - 1) z uStar w (by rw [tr.comp_symm]; exact hc) h⟩
              unfold ufActive at huStar_act ⊢; rw [heq_c]; exact huStar_act
            have hmin := hw₁_min z y₀ q (by simp [Pstart, hz_D, hz_act]) hy₀_P hq
            have hwb_le : wb.length ≤ w₁_rest.length := by
              have := congrArg List.length hsplit; rw [List.length_append] at this; omega
            rw [hw₁_eq, List.length_cons] at hmin; omega
        have hrest_only_y₀ : ∀ z ∈ walkVerts G x₁ w₁_rest, tr.comp (t₁ - 1) u z = true → z = y₀ := by
          intro z hz hzP
          by_cases hzeq : z = y₀
          · exact hzeq
          · obtain ⟨wa, wb, hsplit, hwa, hwb⟩ := walk_split_at G (tr.F t₁) hw₁_rest_walk hz
            have hwb_ne : wb ≠ [] := by
              intro hnil; subst hnil; simp only [isWalk] at hwb; exact hzeq hwb
            have hwb_pos : 1 ≤ wb.length := by cases wb <;> simp_all
            have hwalk_uStar_z : isWalk G (tr.F t₁) uStar z (e₀ :: wa) := by
              refine ⟨he₀_F, ?_⟩
              rcases he₀_dir with ⟨hu, _⟩ | ⟨hv', _⟩
              · exact Or.inl ⟨hu, by simpa [x₁, edgeOther_uEp G e₀ hu] using hwa⟩
              · exact Or.inr ⟨hv', by simpa [x₁, edgeOther_vEp G e₀ hv'] using hwa⟩
            obtain ⟨q, hq, hq_le⟩ := exists_simpleWalk_of_walk G (tr.F t₁) hwalk_uStar_z
            have hmin := hw₁_min uStar z q huStar_P hzP hq
            have hlen := congrArg List.length hsplit; rw [List.length_append] at hlen
            rw [hw₁_eq, List.length_cons] at hmin
            simp only [List.length_cons] at hq_le; omega
        obtain ⟨p₂, hp₂⟩ := (hf.2.1 (t₁ - 1) y₀ u).mp (by rw [tr.comp_symm]; exact hy₀_P)
        obtain ⟨w₂, hw₂_simp, _⟩ := exists_simpleWalk_of_walk G (tr.F (t₁ - 1)) hp₂
        have hw₂_in_prev : ∀ z ∈ walkVerts G y₀ w₂, tr.comp (t₁ - 1) u z = true := by
          intro z hz
          obtain ⟨wa, _, _, hwa, _⟩ := walk_split_at G (tr.F (t₁ - 1)) hw₂_simp.1 hz
          exact tr.comp_trans (t₁ - 1) u y₀ z hy₀_P ((hf.2.1 (t₁ - 1) y₀ z).mpr ⟨wa, hwa⟩)
        let Q_rest : List (Fin E) := w₁_rest ++ w₂
        have hw₂_up : isWalk G (tr.F t₁) y₀ u w₂ :=
          isWalk_mono G (fun e he => F_mono_le tr (by omega) e he) hw₂_simp.1
        have hQ_walk : isWalk G (tr.F t₁) x₁ u Q_rest :=
          isWalk_append G (tr.F t₁) hw₁_rest_walk hw₂_up
        have hQ_nd : (walkVerts G x₁ Q_rest).Nodup := by
          rw [walkVerts_append G (tr.F t₁) hw₁_rest_walk, List.nodup_append]
          have hdl : walkVerts G x₁ w₁_rest = (walkVerts G x₁ w₁_rest).dropLast ++ [y₀] := by
            have hgen : ∀ (x₀ : Fin n) (l : List (Fin E)),
                isWalk G (tr.F t₁) x₀ y₀ l →
                walkVerts G x₀ l = (walkVerts G x₀ l).dropLast ++ [y₀] := by
              intro x₀ l; induction l generalizing x₀ with
              | nil => intro hw; simp only [isWalk] at hw; subst hw; simp [walkVerts]
              | cons e rest ihr =>
                intro hw; rcases hw with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
                · simp only [walkVerts, edgeOther_uEp G e hu]
                  have hne : walkVerts G (vEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
                  rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ← ihr _ hr]
                · simp only [walkVerts, edgeOther_vEp G e hv]
                  have hne : walkVerts G (uEp G e) rest ≠ [] := by cases rest <;> simp [walkVerts]
                  rw [List.dropLast_cons_of_ne_nil hne, List.cons_append, ← ihr _ hr]
            exact hgen x₁ w₁_rest hw₁_rest_walk
          have hnd1 := hw₁_rest_nd
          rw [hdl, List.nodup_append] at hnd1
          refine ⟨hnd1.1, hw₂_simp.2, ?_⟩
          intro a ha b hb hab; subst hab
          have ha_eq : a = y₀ := hrest_only_y₀ a (mem_of_mem_dropLast ha) (hw₂_in_prev a hb)
          subst ha_eq
          exact hnd1.2.2 a ha a List.mem_cons_self rfl
        have hQ_no_Sstar : ∀ z ∈ walkVerts G x₁ Q_rest, tr.comp (t₁ - 1) uStar z = false := by
          intro z hz
          rw [walkVerts_append G (tr.F t₁) hw₁_rest_walk] at hz
          rcases List.mem_append.mp hz with hz1 | hz2
          · exact hrest_no_Sstar z (mem_of_mem_dropLast hz1)
          · cases hc : tr.comp (t₁ - 1) uStar z
            · rfl
            · have hz_prev := hw₂_in_prev z hz2
              have := tr.comp_trans (t₁ - 1) u z uStar hz_prev (by rw [tr.comp_symm]; exact hc)
              rw [this] at huStar_notPrev; cases huStar_notPrev
        let U₀ : Fin n → Bool := fun v => (walkVerts G x₁ Q_rest).contains v && !tr.comp (t₁ - 1) uStar v
        have hU₀_ok : ∀ t₀, t₀ < t₁ → ∀ v ∈ walkVerts G x₁ Q_rest,
            ufActive tr t₀ v = true → true = true → U₀ v = true := by
          intro t₀ _ v hv _ _
          simp [U₀, hQ_no_Sstar v hv, hv]
        have hp1_lt : ∀ t₀, t₀ < t₁ → t₀ = 0 ∨ Part1At tr t₀ := by
          intro t₀ ht₀
          cases t₀ with
          | zero => exact Or.inl rfl
          | succ m => exact Or.inr (ih1 (m + 1) (by omega) (by omega))
        have hforb0 : ∀ t₀, t₀ < t₁ →
            Q_rest.foldl (fun acc e => acc +
              if tr.comp t₀ (uEp G e) (vEp G e) then 0
              else (if ufActive tr t₀ (uEp G e) && !true then 1 else 0) +
                   (if ufActive tr t₀ (vEp G e) && !true then 1 else 0)) 0 ≤ 0 := by
          intro t₀ _
          have hgen : ∀ l : List (Fin E),
              l.foldl (fun acc e => acc +
                if tr.comp t₀ (uEp G e) (vEp G e) then 0
                else (if ufActive tr t₀ (uEp G e) && !true then 1 else 0) +
                     (if ufActive tr t₀ (vEp G e) && !true then 1 else 0)) 0 = 0 := by
            intro l; induction l with
            | nil => rfl
            | cons e rest ih =>
              rw [foldl_add_cons, ih]
              cases tr.comp t₀ (uEp G e) (vEp G e) <;> simp
          rw [hgen Q_rest]; exact Nat.le_refl 0
        obtain ⟨H_sw, hsw_U0, hsw_Vnew, hsw_E, hsw_meets, hsw_ineq⟩ :=
          uf_sweep_path tr hval hf t₁ hp1_lt x₁ u Q_rest ⟨hQ_walk, hQ_nd⟩ U₀
            (fun _ _ => true) hU₀_ok (fun _ => 0) hforb0
        have hrange0 : (List.range t₁).foldl (fun acc (_ : Nat) => acc + 0) 0 = 0 := by
          have hgen : ∀ l : List Nat, l.foldl (fun acc (_ : Nat) => acc + 0) 0 = 0 := by
            intro l; induction l with | nil => rfl | cons _ r ih => exact ih
          exact hgen (List.range t₁)
        rw [hrange0] at hsw_ineq
        have hsw_disj : ∀ v, H_sw.V v = true → tr.comp (t₁ - 1) uStar v = false := by
          intro v hv
          cases hU : U₀ v
          · obtain ⟨t₀, ht₀, vA, hvA_mem, _, _, hvA_v⟩ := hsw_Vnew v hv hU
            cases hc : tr.comp (t₁ - 1) uStar v
            · rfl
            · have hvz := comp_mono_le tr (by omega : t₀ ≤ t₁ - 1) v vA (by rw [tr.comp_symm]; exact hvA_v)
              have := tr.comp_trans (t₁ - 1) uStar v vA hc hvz
              rw [hQ_no_Sstar vA hvA_mem] at this; cases this
          · have hnoS := (Bool.and_eq_true_iff.mp hU).2
            cases hS : tr.comp (t₁ - 1) uStar v <;> simp_all
        have hx1_C1 : tr.comp t₁ u x₁ = true := by
          have hcomp_e : tr.comp t₁ uStar x₁ = true := by
            apply (hf.2.1 t₁ uStar x₁).mpr
            refine ⟨[e₀], he₀_F, ?_⟩
            rcases he₀_dir with ⟨hu, _⟩ | ⟨hv', _⟩
            · exact Or.inl ⟨hu, by simp [x₁, edgeOther_uEp G e₀ hu, isWalk]⟩
            · exact Or.inr ⟨hv', by simp [x₁, edgeOther_vEp G e₀ hv', isWalk]⟩
          exact tr.comp_trans t₁ u uStar x₁ huStar_C1 hcomp_e
        have hsw_in_C1 : ∀ v, H_sw.V v = true → tr.comp t₁ u v = true := by
          intro v hv
          cases hU : U₀ v
          · obtain ⟨t₀, ht₀, vA, hvA_mem, _, _, hvA_v⟩ := hsw_Vnew v hv hU
            obtain ⟨wa, _, _, hwa, _⟩ := walk_split_at G (tr.F t₁) hQ_walk hvA_mem
            have hx1_vA := (hf.2.1 t₁ x₁ vA).mpr ⟨wa, hwa⟩
            exact tr.comp_trans t₁ u vA v (tr.comp_trans t₁ u x₁ vA hx1_C1 hx1_vA)
              (comp_mono_le tr (by omega) vA v hvA_v)
          · have hv_cont := (Bool.and_eq_true_iff.mp hU).1
            obtain ⟨v', hv'_mem, hbeq⟩ := List.contains_iff_exists_mem_beq.mp hv_cont
            rw [eq_of_beq hbeq]
            obtain ⟨wa, _, _, hwa, _⟩ := walk_split_at G (tr.F t₁) hQ_walk hv'_mem
            exact tr.comp_trans t₁ u x₁ v' hx1_C1 ((hf.2.1 t₁ x₁ v').mpr ⟨wa, hwa⟩)
        obtain ⟨H_S, hHS_u, hHS_inS, hHS_E, hHS_conn, hHS_ineq⟩ :=
          ih2 (t₁ - 1) (by omega) uStar huStar_act
        rw [ht1_eq] at hHS_ineq
        let H_swQ : Subgraph G := subAddEdges H_sw Q_rest
        let H_start : Subgraph G := subAddEdge (subUnion H_swQ H_S) e₀
        have hHs_u : H_start.V u = true := by
          have hu_mem : u ∈ walkVerts G x₁ Q_rest := by
            have hgen : ∀ (a b : Fin n) (l : List (Fin E)), isWalk G (tr.F t₁) a b l → b ∈ walkVerts G a l := by
              intro a b l; induction l generalizing a with
              | nil => intro h; simp only [isWalk] at h; subst h; simp [walkVerts]
              | cons e r ih =>
                intro h; rcases h with ⟨_, ⟨hu', hr⟩ | ⟨hv', hr⟩⟩
                · simp only [walkVerts, edgeOther_uEp G e hu']; exact List.mem_cons_of_mem _ (ih _ hr)
                · simp only [walkVerts, edgeOther_vEp G e hv']; exact List.mem_cons_of_mem _ (ih _ hr)
            exact hgen x₁ u Q_rest hQ_walk
          have hu_U0 : U₀ u = true := by
            simp [U₀, hu_mem, hQ_no_Sstar u hu_mem]
          simp [H_start, subAddEdge, subUnion, H_swQ, subAddEdges_V_sub H_sw Q_rest u (hsw_U0 u hu_U0)]
        have hHs_sub : ∀ v, H_start.V v = true → tr.comp t₁ u v = true := by
          intro v hv
          simp only [H_start, subAddEdge, subUnion, Bool.or_eq_true, beq_iff_eq] at hv
          rcases hv with ((h1 | h2) | rfl) | rfl
          · rcases subAddEdges_V_or H_sw Q_rest v h1 with hsw | ⟨e, he, hv_ep⟩
            · exact hsw_in_C1 v hsw
            · have hv_mem : v ∈ walkVerts G x₁ Q_rest := by
                have hgen : ∀ (a b : Fin n) (l : List (Fin E)), isWalk G (tr.F t₁) a b l →
                    ∀ e' ∈ l, uEp G e' ∈ walkVerts G a l ∧ vEp G e' ∈ walkVerts G a l := by
                  intro a b l; induction l generalizing a with
                  | nil => intro _ _ h'; cases h'
                  | cons e₁ rest ih =>
                    intro h e' he'
                    rcases h with ⟨_, ⟨hu, hr⟩ | ⟨hv', hr⟩⟩
                    · simp only [walkVerts, edgeOther_uEp G e₁ hu]
                      rcases List.mem_cons.mp he' with rfl | ht
                      · exact ⟨by rw [hu]; exact List.mem_cons_self, List.mem_cons_of_mem _ (walkVerts_head G _ _)⟩
                      · have ⟨h1', h2'⟩ := ih _ hr e' ht
                        exact ⟨List.mem_cons_of_mem _ h1', List.mem_cons_of_mem _ h2'⟩
                    · simp only [walkVerts, edgeOther_vEp G e₁ hv']
                      rcases List.mem_cons.mp he' with rfl | ht
                      · exact ⟨List.mem_cons_of_mem _ (walkVerts_head G _ _), by rw [hv']; exact List.mem_cons_self⟩
                      · have ⟨h1', h2'⟩ := ih _ hr e' ht
                        exact ⟨List.mem_cons_of_mem _ h1', List.mem_cons_of_mem _ h2'⟩
                have ⟨hu', hv'⟩ := hgen x₁ u Q_rest hQ_walk e he
                rcases hv_ep with rfl | rfl <;> assumption
              obtain ⟨wa, _, _, hwa, _⟩ := walk_split_at G (tr.F t₁) hQ_walk hv_mem
              exact tr.comp_trans t₁ u x₁ v hx1_C1 ((hf.2.1 t₁ x₁ v).mpr ⟨wa, hwa⟩)
          · exact tr.comp_trans t₁ u uStar v huStar_C1 (comp_mono_le tr (by omega) uStar v (hHS_inS v h2))
          · rcases he₀_ep with ⟨hu, _⟩ | ⟨_, hu⟩ <;> rw [hu] <;> assumption
          · rcases he₀_ep with ⟨_, hv'⟩ | ⟨hv', _⟩ <;> rw [hv'] <;> assumption
        have hHs_E : ∀ e, H_start.Eset e = true → tr.F t₁ e = true ∨ N e = true := by
          intro e he
          simp only [H_start, subAddEdge, subUnion, Bool.or_eq_true, beq_iff_eq] at he
          rcases he with (h1 | h2) | rfl
          · rcases subAddEdges_E_or H_sw Q_rest e h1 with hsw | he_in
            · exact hsw_E e hsw
            · exact Or.inl (isWalk_edge_mem G (tr.F t₁) hQ_walk e he_in)
          · rcases hHS_E e h2 with hF | hN
            · exact Or.inl (F_mono_le tr (by omega) e hF)
            · exact Or.inr hN
          · exact Or.inl he₀_F
        have hHs_conn : subConnected H_start := by
          have hx1_U0 : U₀ x₁ = true := by
            have hx1_mem : x₁ ∈ walkVerts G x₁ Q_rest := walkVerts_head G x₁ Q_rest
            simp [U₀, hx1_mem, hQ_no_Sstar x₁ hx1_mem]
          have hswQ_conn : subConnected H_swQ :=
            subAddEdges_walk_connected H_sw x₁ u Q_rest (isWalk_mono G (fun _ _ => rfl) hQ_walk)
              (subAddEdges_V_sub H_sw Q_rest x₁ (hsw_U0 x₁ hx1_U0))
              (fun v hv => by
                obtain ⟨z, p, hz_U0, hp⟩ := hsw_meets v hv
                exact ⟨z, p, (Bool.and_eq_true_iff.mp hz_U0).1, hp⟩)
          have hswQ_x1 : H_swQ.V x₁ = true := subAddEdges_V_sub H_sw Q_rest x₁ (hsw_U0 x₁ hx1_U0)
          have he0_walk : isWalk G H_start.Eset x₁ uStar [e₀] := by
            refine ⟨by simp [H_start, subAddEdge], ?_⟩
            rcases he₀_ep with ⟨hu, hv'⟩ | ⟨hv', hu⟩
            · exact Or.inr ⟨hv', by simp [hu, isWalk]⟩
            · exact Or.inl ⟨hu, by simp [hv', isWalk]⟩
          have hto_x1 : ∀ v, H_start.V v = true → ∃ p, isWalk G H_start.Eset x₁ v p := by
            intro v hv
            simp only [H_start, subAddEdge, subUnion, Bool.or_eq_true, beq_iff_eq] at hv
            rcases hv with ((h1 | h2) | rfl) | rfl
            · obtain ⟨p, hp⟩ := hswQ_conn x₁ v hswQ_x1 h1
              exact ⟨p, isWalk_mono G (fun e he => by simp [H_start, subAddEdge, subUnion, he]) hp⟩
            · obtain ⟨p, hp⟩ := hHS_conn uStar v hHS_u h2
              exact ⟨[e₀] ++ p, isWalk_append G _ he0_walk
                (isWalk_mono G (fun e he => by simp [H_start, subAddEdge, subUnion, he]) hp)⟩
            · rcases he₀_ep with ⟨hu, _⟩ | ⟨_, hu⟩
              · rw [hu]; exact ⟨[e₀], he0_walk⟩
              · rw [hu]; exact ⟨[], by simp [isWalk]⟩
            · rcases he₀_ep with ⟨_, hv'⟩ | ⟨hv', _⟩
              · rw [hv']; exact ⟨[], by simp [isWalk]⟩
              · rw [hv']; exact ⟨[e₀], he0_walk⟩
          intro a b ha hb
          obtain ⟨pa, hpa⟩ := hto_x1 a ha
          obtain ⟨pb, hpb⟩ := hto_x1 b hb
          exact ⟨pa.reverse ++ pb, isWalk_append G _ (isWalk_reverse G _ hpa) hpb⟩
        have hne_Hs : nonErrCount H_start N ≤ nonErrCount H_sw N + Q_rest.length + nonErrCount H_S N + 1 := by
          have h1 := subAddEdge_nonErrCount_le (subUnion H_swQ H_S) e₀ N
          have h2 := nonErrCount_union_le H_swQ H_S N
          have h3 := subAddEdges_nonErrCount_le H_sw Q_rest N
          dsimp only [H_start, H_swQ] at h1 h2 h3 ⊢
          omega
        have hH_add : HCredit tr t₁ (fun v => H_sw.V v || H_S.V v) = HCredit tr t₁ H_sw.V + HCredit tr t₁ H_S.V := by
          apply HCredit_additive
          intro v
          cases h1 : H_sw.V v
          · rfl
          · have hdisj := hsw_disj v h1
            cases h2 : H_S.V v
            · rfl
            · have := hHS_inS v h2; rw [this] at hdisj; cases hdisj
        have hH_le : HCredit tr t₁ (fun v => H_sw.V v || H_S.V v) ≤ HCredit tr t₁ H_start.V := by
          apply HCredit_le_of_sub
          intro v hv
          simp only [H_start, subAddEdge, subUnion, Bool.or_eq_true]
          rcases Bool.or_eq_true_iff.mp hv with h1 | h2
          · exact Or.inl (Or.inl (Or.inl (subAddEdges_V_sub H_sw Q_rest v h1)))
          · exact Or.inl (Or.inl (Or.inr h2))
        obtain ⟨H', hu', hsub', hE', hconn', hchron⟩ :=
          chronological_steps tr t₁ u (t - t₁) hp1_range hact_range'
            H_start hHs_u hHs_sub hHs_E hHs_conn
        rw [ht_eq] at hsub' hE' hchron
        exact ⟨H', hu', hsub', hE', hconn', by omega⟩
/-- **Theorem 3 (Master Induction)**: Both Part 1 (for all `t ≥ 1`) and Part 2 (for all `t ≥ 0`)
    hold simultaneously for every valid UF execution trace. -/
theorem theorem3_master_induction {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (hval : ufValidTrace tr) (hf : ufForestValid tr) :
    ∀ t : Nat, (t ≥ 1 → Part1At tr t) ∧ Part2At tr t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have ih1 : ∀ t', t' < t → t' ≥ 1 → Part1At tr t' := fun t' hlt hge => (ih t' hlt).1 hge
    have ih2 : ∀ t', t' < t → Part2At tr t' := fun t' hlt => (ih t' hlt).2
    have hp1 : t ≥ 1 → Part1At tr t := fun hge => part1_step tr hval hf t hge ih1 ih2
    have hp2 : Part2At tr t := part2_step tr hval hf t
      (fun t' hle hge => by
        by_cases hlt : t' < t
        · exact ih1 t' hlt hge
        · have heq : t' = t := by omega
          rw [heq]; exact hp1 (by omega))
      ih2
    exact ⟨hp1, hp2⟩
private theorem walkVerts_last_mem {n E : Nat} (G : FinGraph n E) (Eset : Fin E → Bool)
    {a b : Fin n} {l : List (Fin E)} (h : isWalk G Eset a b l) :
    b ∈ walkVerts G a l := by
  induction l generalizing a with
  | nil => simp only [isWalk] at h; subst h; simp [walkVerts]
  | cons e r ih =>
    rcases h with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
    · simp only [walkVerts, edgeOther_uEp G e hu]; exact List.mem_cons_of_mem _ (ih hr)
    · simp only [walkVerts, edgeOther_vEp G e hv]; exact List.mem_cons_of_mem _ (ih hr)
private theorem corollary4_single_cluster {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (hval : ufValidTrace tr) (hf : ufForestValid tr)
    (T : Nat) (a b : Fin n) (hab : tr.comp T a b = true) :
    ∃ H : Subgraph G,
      H.V a = true ∧ H.V b = true ∧
      (∀ v, H.V v = true → tr.comp T a v = true) ∧
      (∀ e, H.Eset e = true → tr.F T e = true ∨ N e = true) ∧
      subConnected H ∧
      nonErrCount H N ≤ 2 * HCredit tr T H.V := by
  obtain ⟨p, hp⟩ := (hf.2.1 T a b).mp hab
  obtain ⟨w, hw_simp, _⟩ := exists_simpleWalk_of_walk G (tr.F T) hp
  let U₀ : Fin n → Bool := fun v => (walkVerts G a w).contains v
  have hp1_lt : ∀ t₀, t₀ < T → t₀ = 0 ∨ Part1At tr t₀ := by
    intro t₀ _
    cases t₀ with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr ((theorem3_master_induction tr hval hf (m + 1)).1 (by omega))
  have hforb0 : ∀ t₀, t₀ < T →
      w.foldl (fun acc e => acc +
        if tr.comp t₀ (uEp G e) (vEp G e) then 0
        else (if ufActive tr t₀ (uEp G e) && !true then 1 else 0) +
             (if ufActive tr t₀ (vEp G e) && !true then 1 else 0)) 0 ≤ 0 := by
    intro t₀ _
    have hgen : ∀ l : List (Fin E),
        l.foldl (fun acc e => acc +
          if tr.comp t₀ (uEp G e) (vEp G e) then 0
          else (if ufActive tr t₀ (uEp G e) && !true then 1 else 0) +
               (if ufActive tr t₀ (vEp G e) && !true then 1 else 0)) 0 = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons e r ih => rw [foldl_add_cons, ih]; cases tr.comp t₀ (uEp G e) (vEp G e) <;> simp
    rw [hgen w]; exact Nat.le_refl 0
  obtain ⟨H_sw, hsw_U0, hsw_Vnew, hsw_E, hsw_meets, hsw_ineq⟩ :=
    uf_sweep_path tr hval hf T hp1_lt a b w hw_simp U₀ (fun _ _ => true)
      (fun _ _ v hv _ _ => by simp [U₀, hv]) (fun _ => 0) hforb0
  have hrange0 : (List.range T).foldl (fun acc (_ : Nat) => acc + 0) 0 = 0 := by
    have hgen : ∀ l : List Nat, l.foldl (fun acc (_ : Nat) => acc + 0) 0 = 0 := by
      intro l; induction l with | nil => rfl | cons _ r ih => exact ih
    exact hgen (List.range T)
  rw [hrange0] at hsw_ineq
  let H : Subgraph G := subAddEdges H_sw w
  have ha_mem : a ∈ walkVerts G a w := walkVerts_head G a w
  have hb_mem : b ∈ walkVerts G a w := walkVerts_last_mem G (tr.F T) hw_simp.1
  have hH_a : H.V a = true := subAddEdges_V_sub H_sw w a (hsw_U0 a (by simp [U₀, ha_mem]))
  have hH_b : H.V b = true := subAddEdges_V_sub H_sw w b (hsw_U0 b (by simp [U₀, hb_mem]))
  have hH_sub : ∀ v, H.V v = true → tr.comp T a v = true := by
    intro v hv
    rcases subAddEdges_V_or H_sw w v hv with hsw | ⟨e, he, hv_ep⟩
    · cases hU : U₀ v
      · obtain ⟨t₀, ht₀, vA, hvA_mem, _, _, hvA_v⟩ := hsw_Vnew v hsw hU
        obtain ⟨wa, _, _, hwa, _⟩ := walk_split_at G (tr.F T) hw_simp.1 hvA_mem
        exact tr.comp_trans T a vA v ((hf.2.1 T a vA).mpr ⟨wa, hwa⟩)
          (comp_mono_le tr (by omega) vA v hvA_v)
      · have hv_mem : v ∈ walkVerts G a w := by
          obtain ⟨v', hv', hbeq⟩ := List.contains_iff_exists_mem_beq.mp hU
          rw [eq_of_beq hbeq]; exact hv'
        obtain ⟨wa, _, _, hwa, _⟩ := walk_split_at G (tr.F T) hw_simp.1 hv_mem
        exact (hf.2.1 T a v).mpr ⟨wa, hwa⟩
    · have hv_mem : v ∈ walkVerts G a w := by
        have hgen : ∀ (x₀ y₀ : Fin n) (l : List (Fin E)), isWalk G (tr.F T) x₀ y₀ l →
            ∀ e' ∈ l, uEp G e' ∈ walkVerts G x₀ l ∧ vEp G e' ∈ walkVerts G x₀ l := by
          intro x₀ y₀ l; induction l generalizing x₀ with
          | nil => intro _ _ h'; cases h'
          | cons e₁ r ih =>
            intro h e' he'
            rcases h with ⟨_, ⟨hu, hr⟩ | ⟨hv', hr⟩⟩
            · simp only [walkVerts, edgeOther_uEp G e₁ hu]
              rcases List.mem_cons.mp he' with rfl | ht
              · exact ⟨by rw [hu]; exact List.mem_cons_self, List.mem_cons_of_mem _ (walkVerts_head G _ _)⟩
              · have ⟨h1, h2⟩ := ih _ hr e' ht; exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
            · simp only [walkVerts, edgeOther_vEp G e₁ hv']
              rcases List.mem_cons.mp he' with rfl | ht
              · exact ⟨List.mem_cons_of_mem _ (walkVerts_head G _ _), by rw [hv']; exact List.mem_cons_self⟩
              · have ⟨h1, h2⟩ := ih _ hr e' ht; exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
        have ⟨h1, h2⟩ := hgen a b w hw_simp.1 e he
        rcases hv_ep with rfl | rfl <;> assumption
      obtain ⟨wa, _, _, hwa, _⟩ := walk_split_at G (tr.F T) hw_simp.1 hv_mem
      exact (hf.2.1 T a v).mpr ⟨wa, hwa⟩
  have hH_E : ∀ e, H.Eset e = true → tr.F T e = true ∨ N e = true := by
    intro e he
    rcases subAddEdges_E_or H_sw w e he with hsw | he_in
    · exact hsw_E e hsw
    · exact Or.inl (isWalk_edge_mem G (tr.F T) hw_simp.1 e he_in)
  have hH_conn : subConnected H :=
    subAddEdges_walk_connected H_sw a b w (isWalk_mono G (fun _ _ => rfl) hw_simp.1) hH_a hsw_meets
  have hne := subAddEdges_nonErrCount_le H_sw w N
  have hH_le : HCredit tr T H_sw.V ≤ HCredit tr T H.V :=
    HCredit_le_of_sub tr T (fun v hv => subAddEdges_V_sub H_sw w v hv)
  have hH_ineq : nonErrCount H N ≤ 2 * HCredit tr T H.V := by
    dsimp only [H] at hne hH_le ⊢
    omega
  exact ⟨H, hH_a, hH_b, hH_sub, hH_E, hH_conn, hH_ineq⟩
private theorem walk_split_last_P {n E : Nat} (G : FinGraph n E) (Eset : Fin E → Bool) (P : Fin n → Bool) :
    ∀ (k : Nat) (x y : Fin n) (w : List (Fin E)),
      w.length ≤ k → isWalk G Eset x y w → P x = true →
      ∃ z w₁ w₂, w = w₁ ++ w₂ ∧ isWalk G Eset x z w₁ ∧ isWalk G Eset z y w₂ ∧
        P z = true ∧ (∀ v ∈ (walkVerts G z w₂).tail, P v = false) := by
  intro k; induction k with
  | zero =>
    intro x y w hlen hw hx
    cases w with
    | nil => exact ⟨x, [], [], rfl, by simp [isWalk], hw, hx, by simp [walkVerts]⟩
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro x y w hlen hw hx
    cases w with
    | nil => exact ⟨x, [], [], rfl, by simp [isWalk], hw, hx, by simp [walkVerts]⟩
    | cons e rest =>
      rcases hw with ⟨he, hdir⟩
      let x' : Fin n := edgeOther G e x
      have hrest : isWalk G Eset x' y rest := by
        rcases hdir with ⟨hu, hr⟩ | ⟨hv, hr⟩
        · simpa [x', edgeOther_uEp G e hu] using hr
        · simpa [x', edgeOther_vEp G e hv] using hr
      by_cases hex : ∃ v ∈ walkVerts G x' rest, P v = true
      · obtain ⟨v₀, hv₀_mem, hv₀_P⟩ := hex
        obtain ⟨ra, rb, hsp, hra, hrb⟩ := walk_split_at G Eset hrest hv₀_mem
        have hrb_le : rb.length ≤ m := by
          have := congrArg List.length hsp; rw [List.length_append] at this
          simp only [List.length_cons] at hlen; omega
        obtain ⟨z, w₁', w₂, hrb_eq, hw₁', hw₂, hzP, htail⟩ := ih v₀ y rb hrb_le hrb hv₀_P
        have hw₁_walk : isWalk G Eset x z (e :: (ra ++ w₁')) := by
          refine ⟨he, ?_⟩
          have hcat := isWalk_append G Eset hra hw₁'
          rcases hdir with ⟨hu, _⟩ | ⟨hv, _⟩
          · exact Or.inl ⟨hu, by simpa [x', edgeOther_uEp G e hu] using hcat⟩
          · exact Or.inr ⟨hv, by simpa [x', edgeOther_vEp G e hv] using hcat⟩
        refine ⟨z, e :: (ra ++ w₁'), w₂, ?_, hw₁_walk, hw₂, hzP, htail⟩
        rw [hsp, hrb_eq]; simp [List.append_assoc]
      · refine ⟨x, [], e :: rest, rfl, by simp [isWalk], ⟨he, hdir⟩, hx, ?_⟩
        intro v hv
        simp only [walkVerts, List.tail_cons] at hv
        cases hPv : P v
        · rfl
        · exact absurd ⟨v, hv, hPv⟩ hex
/-- Walk-length induction covering any residual walk in `E_res := C_T ∪ N` avoiding a `T`-cluster-closed
    forbidden set `Forb` with a connected subgraph `H` satisfying `nonErrCount H N ≤ 2 * HCredit tr T H.V`. -/
theorem corollary4_walk_cover {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (hval : ufValidTrace tr) (hf : ufForestValid tr) (T : Nat) :
    ∀ (k : Nat) (Forb : Fin n → Bool) (x y : Fin n) (w : List (Fin E)),
      w.length ≤ k →
      (∀ u v, Forb u = true → tr.comp T u v = true → Forb v = true) →
      isWalk G (fun e => tr.comp T (uEp G e) (vEp G e) || N e) x y w →
      (∀ v ∈ walkVerts G x w, Forb v = false) →
      ∃ H : Subgraph G,
        H.V x = true ∧ H.V y = true ∧
        (∀ v, H.V v = true → Forb v = false) ∧
        subConnected H ∧
        nonErrCount H N ≤ 2 * HCredit tr T H.V := by
  intro k; induction k with
  | zero =>
    intro Forb x y w hlen hFcl hw hnoF
    cases w with
    | nil =>
      simp only [isWalk] at hw; subst hw
      obtain ⟨H, ha, _, hsub, _, hconn, hineq⟩ :=
        corollary4_single_cluster tr hval hf T x x (tr.comp_refl T x)
      refine ⟨H, ha, ha, ?_, hconn, hineq⟩
      intro v hv
      cases hFv : Forb v
      · rfl
      · have hFx := hFcl v x hFv (by rw [tr.comp_symm]; exact hsub v hv)
        have := hnoF x (by simp [walkVerts]); rw [hFx] at this; cases this
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro Forb x y w hlen hFcl hw hnoF
    obtain ⟨z, w₁, w₂, hsp, hw₁, hw₂, hxz, htail⟩ :=
      walk_split_last_P G (fun e => tr.comp T (uEp G e) (vEp G e) || N e) (tr.comp T x)
        (m + 1) x y w hlen hw (tr.comp_refl T x)
    obtain ⟨H₁, h1x, h1z, h1sub, _, h1conn, h1ineq⟩ :=
      corollary4_single_cluster tr hval hf T x z hxz
    have h1noF : ∀ v, H₁.V v = true → Forb v = false := by
      intro v hv
      cases hFv : Forb v
      · rfl
      · have hFx := hFcl v x hFv (by rw [tr.comp_symm]; exact h1sub v hv)
        have := hnoF x (walkVerts_head G x w); rw [hFx] at this; cases this
    cases w₂ with
    | nil =>
      simp only [isWalk] at hw₂; subst hw₂
      exact ⟨H₁, h1x, h1z, h1noF, h1conn, h1ineq⟩
    | cons e w₂' =>
      rcases hw₂ with ⟨he_res, he_dir⟩
      let z' : Fin n := edgeOther G e z
      have hw₂' : isWalk G (fun e => tr.comp T (uEp G e) (vEp G e) || N e) z' y w₂' := by
        rcases he_dir with ⟨hu, hr⟩ | ⟨hv, hr⟩
        · simpa [z', edgeOther_uEp G e hu] using hr
        · simpa [z', edgeOther_vEp G e hv] using hr
      have hz'_notC : tr.comp T x z' = false := by
        apply htail z'
        simp only [walkVerts, List.tail_cons]
        exact walkVerts_head G z' w₂'
      have hNe : N e = true := by
        rcases Bool.or_eq_true_iff.mp he_res with hcomp | hN
        · have hzz' : tr.comp T z z' = true := by
            rcases he_dir with ⟨hu, _⟩ | ⟨hv, _⟩
            · simpa [z', edgeOther_uEp G e hu, hu] using hcomp
            · rw [tr.comp_symm] at hcomp; simpa [z', edgeOther_vEp G e hv, hv] using hcomp
          have hxz' := tr.comp_trans T x z z' hxz hzz'
          rw [hxz'] at hz'_notC; cases hz'_notC
        · exact hN
      let Forb' : Fin n → Bool := fun v => Forb v || tr.comp T x v
      have hFcl' : ∀ u v, Forb' u = true → tr.comp T u v = true → Forb' v = true := by
        intro u v hu huv
        rcases Bool.or_eq_true_iff.mp hu with h1 | h2
        · simp [Forb', hFcl u v h1 huv]
        · simp [Forb', tr.comp_trans T x u v h2 huv]
      have hnoF' : ∀ v ∈ walkVerts G z' w₂', Forb' v = false := by
        intro v hv
        have hv_tail : v ∈ (walkVerts G z (e :: w₂')).tail := by
          simp only [walkVerts, List.tail_cons]; exact hv
        have hnotC := htail v hv_tail
        have hv_in_w : v ∈ walkVerts G x w := by
          rw [hsp, walkVerts_append G _ hw₁]
          exact List.mem_append_right _ (by simp only [walkVerts]; exact List.mem_cons_of_mem z hv)
        simp [Forb', hnoF v hv_in_w, hnotC]
      have hw₂'_le : w₂'.length ≤ m := by
        have := congrArg List.length hsp; rw [List.length_append, List.length_cons] at this; omega
      obtain ⟨H₂, h2z', h2y, h2noF', h2conn, h2ineq⟩ := ih Forb' z' y w₂' hw₂'_le hFcl' hw₂' hnoF'
      let H : Subgraph G := subAddEdge (subUnion H₁ H₂) e
      have he_ep : (uEp G e = z ∧ vEp G e = z') ∨ (vEp G e = z ∧ uEp G e = z') := by
        rcases he_dir with ⟨hu, _⟩ | ⟨hv, _⟩
        · exact Or.inl ⟨hu, by simp [z', edgeOther_uEp G e hu]⟩
        · exact Or.inr ⟨hv, by simp [z', edgeOther_vEp G e hv]⟩
      have hH_noF : ∀ v, H.V v = true → Forb v = false := by
        intro v hv
        simp only [H, subAddEdge, subUnion, Bool.or_eq_true, beq_iff_eq] at hv
        rcases hv with ((h1 | h2) | rfl) | rfl
        · exact h1noF v h1
        · exact (Bool.or_eq_false_iff.mp (h2noF' v h2)).1
        · rcases he_ep with ⟨hu, _⟩ | ⟨_, hu⟩
          · rw [hu]; exact h1noF z h1z
          · rw [hu]; exact (Bool.or_eq_false_iff.mp (h2noF' z' h2z')).1
        · rcases he_ep with ⟨_, hv'⟩ | ⟨hv', _⟩
          · rw [hv']; exact (Bool.or_eq_false_iff.mp (h2noF' z' h2z')).1
          · rw [hv']; exact h1noF z h1z
      have hH_conn : subConnected H := by
        have he_walk : isWalk G H.Eset z z' [e] := by
          refine ⟨by simp [H, subAddEdge], ?_⟩
          rcases he_ep with ⟨hu, hv'⟩ | ⟨hv', hu⟩
          · exact Or.inl ⟨hu, by simp [hv', isWalk]⟩
          · exact Or.inr ⟨hv', by simp [hu, isWalk]⟩
        have hto_z : ∀ v, H.V v = true → ∃ p, isWalk G H.Eset z v p := by
          intro v hv
          simp only [H, subAddEdge, subUnion, Bool.or_eq_true, beq_iff_eq] at hv
          rcases hv with ((h1 | h2) | rfl) | rfl
          · obtain ⟨p, hp⟩ := h1conn z v h1z h1
            exact ⟨p, isWalk_mono G (fun e' he' => by simp [H, subAddEdge, subUnion, he']) hp⟩
          · obtain ⟨p, hp⟩ := h2conn z' v h2z' h2
            exact ⟨[e] ++ p, isWalk_append G _ he_walk
              (isWalk_mono G (fun e' he' => by simp [H, subAddEdge, subUnion, he']) hp)⟩
          · rcases he_ep with ⟨hu, _⟩ | ⟨_, hu⟩
            · rw [hu]; exact ⟨[], by simp [isWalk]⟩
            · rw [hu]; exact ⟨[e], he_walk⟩
          · rcases he_ep with ⟨_, hv'⟩ | ⟨hv', _⟩
            · rw [hv']; exact ⟨[e], he_walk⟩
            · rw [hv']; exact ⟨[], by simp [isWalk]⟩
        intro a b ha hb
        obtain ⟨pa, hpa⟩ := hto_z a ha
        obtain ⟨pb, hpb⟩ := hto_z b hb
        exact ⟨pa.reverse ++ pb, isWalk_append G _ (isWalk_reverse G _ hpa) hpb⟩
      have hne_eq : nonErrCount H N = nonErrCount (subUnion H₁ H₂) N := by
        unfold nonErrCount cardE
        congr 1; funext e'
        simp only [H, subAddEdge]
        by_cases heq : e' = e
        · subst heq; simp [hNe]
        · have hb : (e' == e) = false := beq_false_of_ne heq
          simp [hb]
      have hne_u := nonErrCount_union_le H₁ H₂ N
      have hdisj : ∀ v, !(H₁.V v && H₂.V v) = true := by
        intro v
        cases h1 : H₁.V v
        · rfl
        · cases h2 : H₂.V v
          · rfl
          · have hnotC := (Bool.or_eq_false_iff.mp (h2noF' v h2)).2
            have hinC := h1sub v h1
            rw [hinC] at hnotC; cases hnotC
      have hH_add := HCredit_additive tr T H₁.V H₂.V hdisj
      have hH_le : HCredit tr T (fun v => H₁.V v || H₂.V v) ≤ HCredit tr T H.V :=
        HCredit_le_of_sub tr T (fun v hv => by simp [H, subAddEdge, subUnion, hv])
      exact ⟨H, by simp [H, subAddEdge, subUnion, h1x], by simp [H, subAddEdge, subUnion, h2y],
        hH_noF, hH_conn, by omega⟩
private theorem simpleWalk_length_le_cardE {n E : Nat} (G : FinGraph n E) (Eset : Fin E → Bool)
    {x y : Fin n} {p : List (Fin E)} (hp : isSimpleWalk G Eset x y p) :
    p.length ≤ cardE Eset := by
  have hnodup_p : p.Nodup := by
    have hgen : ∀ (a b : Fin n) (l : List (Fin E)),
        isSimpleWalk G Eset a b l → l.Nodup := by
      intro a b l; induction l generalizing a with
      | nil => intro _; exact List.nodup_nil
      | cons e r ih =>
        intro ⟨hw, hnd⟩
        rcases hw with ⟨_, hdir⟩
        simp only [walkVerts, List.nodup_cons] at hnd
        have hr_simp : isSimpleWalk G Eset (edgeOther G e a) b r := by
          refine ⟨?_, hnd.2⟩
          rcases hdir with ⟨hu, hr⟩ | ⟨hv, hr⟩
          · simpa [edgeOther_uEp G e hu] using hr
          · simpa [edgeOther_vEp G e hv] using hr
        refine List.nodup_cons.mpr ⟨?_, ih _ hr_simp⟩
        intro he_in_r
        have hep_in : ∀ (x₀ y₀ : Fin n) (l' : List (Fin E)), isWalk G Eset x₀ y₀ l' →
            ∀ e' ∈ l', uEp G e' ∈ walkVerts G x₀ l' ∧ vEp G e' ∈ walkVerts G x₀ l' := by
          intro x₀ y₀ l'; induction l' generalizing x₀ with
          | nil => intro _ _ h'; cases h'
          | cons e₁ r' ih' =>
            intro h e' he'
            rcases h with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
            · simp only [walkVerts, edgeOther_uEp G e₁ hu]
              rcases List.mem_cons.mp he' with rfl | ht
              · exact ⟨by rw [hu]; exact List.mem_cons_self, List.mem_cons_of_mem _ (walkVerts_head G _ _)⟩
              · have ⟨h1, h2⟩ := ih' _ hr e' ht; exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
            · simp only [walkVerts, edgeOther_vEp G e₁ hv]
              rcases List.mem_cons.mp he' with rfl | ht
              · exact ⟨List.mem_cons_of_mem _ (walkVerts_head G _ _), by rw [hv]; exact List.mem_cons_self⟩
              · have ⟨h1, h2⟩ := ih' _ hr e' ht; exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
        have ⟨hu_in, hv_in⟩ := hep_in _ b r hr_simp.1 e he_in_r
        rcases hdir with ⟨hu, _⟩ | ⟨hv, _⟩
        · rw [hu] at hu_in; exact hnd.1 hu_in
        · rw [hv] at hv_in; exact hnd.1 hv_in
    exact hgen x y p hp
  have hmem_E : ∀ e ∈ p, Eset e = true := fun e he => isWalk_edge_mem G Eset hp.1 e he
  unfold cardE
  rw [countP_eq_foldl]
  have hgen : ∀ (l₁ l₂ : List (Fin E)), l₁.Nodup → (∀ e ∈ l₁, e ∈ l₂) → (∀ e ∈ l₁, Eset e = true) →
      l₁.length ≤ l₂.foldl (fun acc e => acc + if Eset e = true then 1 else 0) 0 := by
    intro l₁ l₂; induction l₂ generalizing l₁ with
    | nil =>
      intro _ hsub _
      cases l₁ with
      | nil => exact Nat.le_refl 0
      | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
    | cons b r ih =>
      intro hnd hsub hE
      rw [foldl_add_cons]
      by_cases hb : b ∈ l₁
      · have hEb : Eset b = true := hE b hb
        simp only [hEb, ↓reduceIte]
        let l₁' := l₁.filter (fun e => e != b)
        have hnd' : l₁'.Nodup := by
          have hnf : ∀ (xs : List (Fin E)), xs.Nodup → (xs.filter (fun e => e != b)).Nodup := by
            intro xs; induction xs with
            | nil => intro _; exact List.nodup_nil
            | cons a t iht =>
              intro hnd_xs; rw [List.nodup_cons] at hnd_xs
              simp only [List.filter_cons]
              split
              · exact List.nodup_cons.mpr ⟨fun hm => hnd_xs.1 (List.mem_filter.mp hm).1, iht hnd_xs.2⟩
              · exact iht hnd_xs.2
          exact hnf l₁ hnd
        have hsub' : ∀ e ∈ l₁', e ∈ r := by
          intro e he
          have ⟨he1, hne⟩ := List.mem_filter.mp he
          rcases List.mem_cons.mp (hsub e he1) with rfl | hr
          · simp at hne
          · exact hr
        have hE' : ∀ e ∈ l₁', Eset e = true := fun e he => hE e (List.mem_filter.mp he).1
        have hih := ih l₁' hnd' hsub' hE'
        have hlen : l₁.length ≤ l₁'.length + 1 := by
          have hgen_f : ∀ (xs : List (Fin E)), xs.Nodup →
              xs.length ≤ (xs.filter (fun e => e != b)).length + 1 := by
            intro xs; induction xs with
            | nil => intro _; simp
            | cons a t iht =>
              intro hnd_xs
              rw [List.nodup_cons] at hnd_xs
              by_cases hab : a = b
              · subst hab
                have hfilt : t.filter (fun e => e != a) = t := by
                  apply List.filter_eq_self.mpr
                  intro e he; exact bne_iff_ne.mpr (fun h => hnd_xs.1 (h ▸ he))
                simp [hfilt]
              · have hbne : (a != b) = true := bne_iff_ne.mpr hab
                simp only [List.filter_cons, hbne, ↓reduceIte, List.length_cons]
                have := iht hnd_xs.2; omega
          exact hgen_f l₁ hnd
        omega
      · have hsub' : ∀ e ∈ l₁, e ∈ r := by
          intro e he
          rcases List.mem_cons.mp (hsub e he) with rfl | hr
          · exact absurd he hb
          · exact hr
        have hih := ih l₁ hnd hsub' hE
        omega
  exact hgen p (List.finRange E) hnodup_p (fun e _ => List.mem_finRange e) hmem_E
private theorem corollary4_multi_cluster {n E : Nat} {G : FinGraph n E} {B : Fin n → Bool} {N : Fin E → Bool}
    (tr : UFTrace G B N) (hval : ufValidTrace tr) (hf : ufForestValid tr)
    (T d : Nat) (x y : Fin n) (w : List (Fin E))
    (hw : isWalk G (fun e => tr.comp T (uEp G e) (vEp G e) || N e) x y w)
    (hdist : ∀ p, isWalk G (fun _ => true) x y p → d ≤ p.length) :
    ∃ Hstar : Subgraph G,
      Hstar.V x = true ∧ Hstar.V y = true ∧
      subConnected Hstar ∧
      d ≤ cardE Hstar.Eset ∧
      cardE Hstar.Eset ≤ 7 * cardE (fun e => Hstar.Eset e && N e) := by
  obtain ⟨H, hHx, hHy, _, hHconn, hHineq⟩ :=
    corollary4_walk_cover tr hval hf T w.length (fun _ => false) x y w (Nat.le_refl _)
      (fun _ _ h _ => by cases h) hw (fun _ _ => rfl)
  let Hstar : Subgraph G :=
    { V := fun v => H.V v || (List.finRange E).any (fun e => errIncident G N H.V e && (uEp G e == v || vEp G e == v))
      Eset := fun e => H.Eset e || errIncident G N H.V e
      ep_in_V := by
        intro e he
        rcases Bool.or_eq_true_iff.mp he with h1 | h2
        · have ⟨hu, hv⟩ := H.ep_in_V e h1
          exact ⟨by simp [hu], by simp [hv]⟩
        · exact ⟨by simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
                    exact Or.inr ⟨e, List.mem_finRange e, h2, Or.inl rfl⟩,
                 by simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
                    exact Or.inr ⟨e, List.mem_finRange e, h2, Or.inr rfl⟩⟩ }
  have hHstar_x : Hstar.V x = true := by simp [Hstar, hHx]
  have hHstar_y : Hstar.V y = true := by simp [Hstar, hHy]
  have hHstar_conn : subConnected Hstar := by
    have hto_x : ∀ v, Hstar.V v = true → ∃ p, isWalk G Hstar.Eset x v p := by
      intro v hv
      simp only [Hstar, Bool.or_eq_true] at hv
      rcases hv with h1 | h2
      · obtain ⟨p, hp⟩ := hHconn x v hHx h1
        exact ⟨p, isWalk_mono G (fun e he => by simp [Hstar, he]) hp⟩
      · obtain ⟨e, _, he_both⟩ := List.any_eq_true.mp h2
        have ⟨he_inc, he_ep⟩ := Bool.and_eq_true_iff.mp he_both
        have ⟨_, hinc_V⟩ := Bool.and_eq_true_iff.mp he_inc
        have he_E : Hstar.Eset e = true := by simp [Hstar, he_inc]
        rcases Bool.or_eq_true_iff.mp hinc_V with huH | hvH
        · obtain ⟨p, hp⟩ := hHconn x (uEp G e) hHx huH
          have hp_up := isWalk_mono G (E₂ := Hstar.Eset) (fun e' he' => by simp [Hstar, he']) hp
          rcases Bool.or_eq_true_iff.mp he_ep with hueq | hveq
          · rw [← eq_of_beq hueq]; exact ⟨p, hp_up⟩
          · rw [← eq_of_beq hveq]
            exact ⟨p ++ [e], isWalk_append G _ hp_up ⟨he_E, Or.inl ⟨rfl, rfl⟩⟩⟩
        · obtain ⟨p, hp⟩ := hHconn x (vEp G e) hHx hvH
          have hp_up := isWalk_mono G (E₂ := Hstar.Eset) (fun e' he' => by simp [Hstar, he']) hp
          rcases Bool.or_eq_true_iff.mp he_ep with hueq | hveq
          · rw [← eq_of_beq hueq]
            exact ⟨p ++ [e], isWalk_append G _ hp_up ⟨he_E, Or.inr ⟨rfl, rfl⟩⟩⟩
          · rw [← eq_of_beq hveq]; exact ⟨p, hp_up⟩
    intro a b ha hb
    obtain ⟨pa, hpa⟩ := hto_x a ha
    obtain ⟨pb, hpb⟩ := hto_x b hb
    exact ⟨pa.reverse ++ pb, isWalk_append G _ (isWalk_reverse G _ hpa) hpb⟩
  have hd_le : d ≤ cardE Hstar.Eset := by
    obtain ⟨p, hp⟩ := hHstar_conn x y hHstar_x hHstar_y
    obtain ⟨q, hq, _⟩ := exists_simpleWalk_of_walk G Hstar.Eset hp
    have hq_dist := hdist q (isWalk_mono G (fun _ _ => rfl) hq.1)
    have hq_card := simpleWalk_length_le_cardE G Hstar.Eset hq
    omega
  have hne_eq : nonErrCount Hstar N = nonErrCount H N := by
    unfold nonErrCount cardE; congr 1; funext e
    simp only [Hstar, errIncident]
    cases H.Eset e <;> cases N e <;> simp
  have hHC_le := HCredit_le_three_N tr hval T H.V
  have herr_le : cardE (errIncident G N H.V) ≤ cardE (fun e => Hstar.Eset e && N e) := by
    unfold cardE; simp only [countP_eq_foldl]
    apply foldl_add_le; intro e _
    simp only [Hstar, errIncident]
    by_cases h1 : N e = true
    · by_cases h2 : (H.V (uEp G e) || H.V (vEp G e)) = true <;> simp [h1, h2]
    · simp [h1]
  have hcard_split : cardE Hstar.Eset = nonErrCount Hstar N + cardE (fun e => Hstar.Eset e && N e) := by
    unfold nonErrCount cardE; simp only [countP_eq_foldl]
    have hgen : ∀ l : List (Fin E),
        l.foldl (fun acc e => acc + if Hstar.Eset e = true then 1 else 0) 0 =
        l.foldl (fun acc e => acc + if (Hstar.Eset e && !N e) = true then 1 else 0) 0 +
        l.foldl (fun acc e => acc + if (Hstar.Eset e && N e) = true then 1 else 0) 0 := by
      intro l; induction l with
      | nil => rfl
      | cons e r ih =>
        rw [foldl_add_cons, foldl_add_cons, foldl_add_cons, ih]
        cases Hstar.Eset e <;> cases N e <;> simp <;> omega
    exact hgen (List.finRange E)
  exact ⟨Hstar, hHstar_x, hHstar_y, hHstar_conn, hd_le, by omega⟩
/-- All walks of length `k` in `G` starting at vertex `v`. -/
def walksOfLen {n E : Nat} (G : FinGraph n E) : Fin n → Nat → List (List (Fin E))
  | _, 0 => [[]]
  | v, k + 1 =>
    (incEdges G v).flatMap (fun e =>
      (walksOfLen G (edgeOther G e v) k).map (fun w => e :: w))
private theorem walksOfLen_length_le {n E : Nat} (G : FinGraph n E) (Δ : Nat)
    (hdeg : ∀ v : Fin n, (incEdges G v).length ≤ Δ) :
    ∀ (k : Nat) (v : Fin n), (walksOfLen G v k).length ≤ Δ ^ k := by
  intro k; induction k with
  | zero => intro v; simp [walksOfLen]
  | succ m ih =>
    intro v
    simp only [walksOfLen]
    have h1 := flatMap_length_le (incEdges G v)
      (fun e => (walksOfLen G (edgeOther G e v) m).map (fun w => e :: w)) (Δ ^ m)
      (fun e _ => by rw [List.length_map]; exact ih (edgeOther G e v))
    calc ((incEdges G v).flatMap _).length
        ≤ (incEdges G v).length * Δ ^ m := h1
      _ ≤ Δ * Δ ^ m := Nat.mul_le_mul_right _ (hdeg v)
      _ = Δ ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
private theorem isWalk_mem_walksOfLen {n E : Nat} (G : FinGraph n E) (Eset : Fin E → Bool) :
    ∀ (w : List (Fin E)) (a b : Fin n), isWalk G Eset a b w →
      w ∈ walksOfLen G a w.length := by
  intro w; induction w with
  | nil => intro a b _; simp [walksOfLen]
  | cons e rest ih =>
    intro a b hw
    rcases hw with ⟨_, hdir⟩
    simp only [List.length_cons, walksOfLen, List.mem_flatMap, List.mem_map]
    refine ⟨e, ?_, rest, ?_, rfl⟩
    · simp only [incEdges, List.mem_filter, Bool.or_eq_true, beq_iff_eq]
      refine ⟨List.mem_finRange e, ?_⟩
      rcases hdir with ⟨hu, _⟩ | ⟨hv, _⟩
      · exact Or.inl hu
      · exact Or.inr hv
    · rcases hdir with ⟨hu, hr⟩ | ⟨hv, hr⟩
      · rw [edgeOther_uEp G e hu]; exact ih _ b hr
      · rw [edgeOther_vEp G e hv]; exact ih _ b hr
private theorem walk_edge_endpoints_in_walkVerts {n E : Nat} (G : FinGraph n E) (Eset : Fin E → Bool)
    {a b : Fin n} {l : List (Fin E)} (h : isWalk G Eset a b l) :
    ∀ e ∈ l, uEp G e ∈ walkVerts G a l ∧ vEp G e ∈ walkVerts G a l := by
  induction l generalizing a with
  | nil => intro _ he; cases he
  | cons e₁ r ih =>
    intro e he
    rcases h with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
    · simp only [walkVerts, edgeOther_uEp G e₁ hu]
      rcases List.mem_cons.mp he with rfl | ht
      · exact ⟨by rw [hu]; exact List.mem_cons_self, List.mem_cons_of_mem _ (walkVerts_head G _ _)⟩
      · have ⟨h1, h2⟩ := ih hr e ht; exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
    · simp only [walkVerts, edgeOther_vEp G e₁ hv]
      rcases List.mem_cons.mp he with rfl | ht
      · exact ⟨List.mem_cons_of_mem _ (walkVerts_head G _ _), by rw [hv]; exact List.mem_cons_self⟩
      · have ⟨h1, h2⟩ := ih hr e ht; exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
private theorem cardE_erase {E : Nat} (S : Fin E → Bool) (e : Fin E) (he : S e = true) :
    cardE (fun e' => S e' && (e' != e)) + 1 = cardE S := by
  unfold cardE; simp only [countP_eq_foldl]
  have hgen : ∀ (l : List (Fin E)), l.Nodup → e ∈ l →
      l.foldl (fun acc x => acc + if (S x && (x != e)) = true then 1 else 0) 0 + 1 =
      l.foldl (fun acc x => acc + if S x = true then 1 else 0) 0 := by
    intro l; induction l with
    | nil => intro _ hm; cases hm
    | cons a r ih =>
      intro hnd hm
      rw [List.nodup_cons] at hnd
      rw [foldl_add_cons, foldl_add_cons]
      rcases List.mem_cons.mp hm with rfl | hr
      · have hrest : r.foldl (fun acc x => acc + if (S x && (x != e)) = true then 1 else 0) 0 =
            r.foldl (fun acc x => acc + if S x = true then 1 else 0) 0 := by
          have haux : ∀ (xs : List (Fin E)), e ∉ xs →
              xs.foldl (fun acc x => acc + if (S x && (x != e)) = true then 1 else 0) 0 =
              xs.foldl (fun acc x => acc + if S x = true then 1 else 0) 0 := by
            intro xs; induction xs with
            | nil => intro _; rfl
            | cons x xt ihx =>
              intro hne_in
              rw [foldl_add_cons, foldl_add_cons, ihx (fun hm => hne_in (List.mem_cons_of_mem _ hm))]
              have hne : x ≠ e := fun h => hne_in (h ▸ List.mem_cons_self)
              have hb : (x != e) = true := bne_iff_ne.mpr hne
              simp [hb]
          exact haux r hnd.1
        rw [hrest]; simp [he]; omega
      · have hne : a ≠ e := fun h => hnd.1 (h ▸ hr)
        have hb : (a != e) = true := bne_iff_ne.mpr hne
        have := ih hnd.2 hr
        simp only [hb, Bool.and_true]; omega
  exact hgen (List.finRange E) (List.nodup_finRange E) (List.mem_finRange e)
private theorem exists_of_cardE_pos {E : Nat} (S : Fin E → Bool) (h : 0 < cardE S) :
    ∃ e : Fin E, S e = true := by
  unfold cardE at h; rw [countP_eq_foldl] at h
  have hgen : ∀ (l : List (Fin E)),
      0 < l.foldl (fun acc x => acc + if S x = true then 1 else 0) 0 →
      ∃ e ∈ l, S e = true := by
    intro l; induction l with
    | nil => intro h0; simp at h0
    | cons a r ih =>
      intro h0; rw [foldl_add_cons] at h0
      cases hSa : S a
      · simp only [hSa, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h0
        obtain ⟨e, he, hSe⟩ := ih h0
        exact ⟨e, List.mem_cons_of_mem _ he, hSe⟩
      · exact ⟨a, List.mem_cons_self, hSa⟩
  obtain ⟨e, _, hSe⟩ := hgen (List.finRange E) h
  exact ⟨e, hSe⟩
private theorem cardE_or_disj {E : Nat} (S₁ S₂ : Fin E → Bool)
    (hdisj : ∀ e, !(S₁ e && S₂ e) = true) :
    cardE (fun e => S₁ e || S₂ e) = cardE S₁ + cardE S₂ := by
  unfold cardE; simp only [countP_eq_foldl]
  have hgen : ∀ (l : List (Fin E)),
      l.foldl (fun acc e => acc + if (S₁ e || S₂ e) = true then 1 else 0) 0 =
      l.foldl (fun acc e => acc + if S₁ e = true then 1 else 0) 0 +
      l.foldl (fun acc e => acc + if S₂ e = true then 1 else 0) 0 := by
    intro l; induction l with
    | nil => rfl
    | cons a r ih =>
      rw [foldl_add_cons, foldl_add_cons, foldl_add_cons, ih]
      have hd := hdisj a
      cases h1 : S₁ a <;> cases h2 : S₂ a <;> simp_all <;> omega
  exact hgen (List.finRange E)
private theorem euler_tour_exists {n E : Nat} (G : FinGraph n E) :
    ∀ (L : Nat) (H : Subgraph G) (v₀ : Fin n),
      H.V v₀ = true → subConnected H → cardE H.Eset = L →
      ∃ w : List (Fin E),
        isWalk G H.Eset v₀ v₀ w ∧ w.length = 2 * L ∧
        (∀ e, H.Eset e = true → e ∈ w) := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro H v₀ hv₀ hconn hcard
    cases L with
    | zero =>
      refine ⟨[], by simp [isWalk], by simp, ?_⟩
      intro e he
      have hpos : 0 < cardE H.Eset := by
        have := cardE_erase H.Eset e he; omega
      omega
    | succ m =>
      obtain ⟨e, heH⟩ := exists_of_cardE_pos H.Eset (by omega)
      let H' : Subgraph G :=
        { V := H.V
          Eset := fun e' => H.Eset e' && (e' != e)
          ep_in_V := fun e' he' => H.ep_in_V e' (Bool.and_eq_true_iff.mp he').1 }
      have hcard' : cardE H'.Eset = m := by
        have := cardE_erase H.Eset e heH; dsimp only [H']; omega
      by_cases hbridge : ∃ p, isWalk G H'.Eset (uEp G e) (vEp G e) p
      · -- Case 1: e is NOT a bridge; H' is still connected!
        obtain ⟨p_uv, hp_uv⟩ := hbridge
        have hconn' : subConnected H' := by
          have hrepl : ∀ (a b : Fin n) (w : List (Fin E)),
              isWalk G H.Eset a b w → ∃ w', isWalk G H'.Eset a b w' := by
            intro a b w; induction w generalizing a with
            | nil => intro hw; exact ⟨[], hw⟩
            | cons e₁ r ihr =>
              intro hw
              rcases hw with ⟨he₁, hdir⟩
              by_cases heq : e₁ = e
              · subst heq
                rcases hdir with ⟨hu, hr⟩ | ⟨hv, hr⟩
                · obtain ⟨r', hr'⟩ := ihr _ hr
                  exact ⟨p_uv ++ r', isWalk_append G H'.Eset (by rw [← hu]; exact hp_uv) hr'⟩
                · obtain ⟨r', hr'⟩ := ihr _ hr
                  exact ⟨p_uv.reverse ++ r',
                    isWalk_append G H'.Eset (by rw [← hv]; exact isWalk_reverse G H'.Eset hp_uv) hr'⟩
              · have he₁' : H'.Eset e₁ = true := by simp [H', he₁, bne_iff_ne.mpr heq]
                rcases hdir with ⟨hu, hr⟩ | ⟨hv, hr⟩
                · obtain ⟨r', hr'⟩ := ihr _ hr
                  exact ⟨e₁ :: r', ⟨he₁', Or.inl ⟨hu, hr'⟩⟩⟩
                · obtain ⟨r', hr'⟩ := ihr _ hr
                  exact ⟨e₁ :: r', ⟨he₁', Or.inr ⟨hv, hr'⟩⟩⟩
          intro a b ha hb
          obtain ⟨w, hw⟩ := hconn a b ha hb
          exact hrepl a b w hw
        obtain ⟨w', hw'_walk, hw'_len, hw'_cov⟩ := ih m (by omega) H' v₀ hv₀ hconn' hcard'
        have hu_in_w' : uEp G e ∈ walkVerts G v₀ w' := by
          cases p_uv with
          | nil =>
            simp only [isWalk] at hp_uv
            exact absurd hp_uv (G.ep_ne e)
          | cons e₁ r₁ =>
            rcases hp_uv with ⟨he₁', hdir₁⟩
            have he₁_in : e₁ ∈ w' := hw'_cov e₁ he₁'
            have ⟨hu1, hv1⟩ := walk_edge_endpoints_in_walkVerts G H'.Eset hw'_walk e₁ he₁_in
            rcases hdir₁ with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [← h1]; exact hu1
            · rw [← h1]; exact hv1
        obtain ⟨w₁, w₂, hsp, hw₁, hw₂⟩ := walk_split_at G H'.Eset hw'_walk hu_in_w'
        have hw₁_H := isWalk_mono G (E₂ := H.Eset) (fun e' he' => (Bool.and_eq_true_iff.mp he').1) hw₁
        have hw₂_H := isWalk_mono G (E₂ := H.Eset) (fun e' he' => (Bool.and_eq_true_iff.mp he').1) hw₂
        have hee_walk : isWalk G H.Eset (uEp G e) (uEp G e) [e, e] :=
          ⟨heH, Or.inl ⟨rfl, ⟨heH, Or.inr ⟨rfl, rfl⟩⟩⟩⟩
        refine ⟨w₁ ++ [e, e] ++ w₂,
          isWalk_append G H.Eset (isWalk_append G H.Eset hw₁_H hee_walk) hw₂_H, ?_, ?_⟩
        · have hlen := congrArg List.length hsp
          rw [List.length_append] at hlen
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        · intro e' he'
          by_cases heq : e' = e
          · subst heq; simp
          · have he'_H' : H'.Eset e' = true := by simp [H', he', bne_iff_ne.mpr heq]
            have hmem : e' ∈ w₁ ++ w₂ := by rw [← hsp]; exact hw'_cov e' he'_H'
            rcases List.mem_append.mp hmem with h1 | h2
            · exact List.mem_append_left _ (List.mem_append_left _ h1)
            · exact List.mem_append_right _ h2
      · -- Case 2: e IS a bridge; H' splits into two connected components H₁ (containing v₀) and H₂!
        let reachB : Fin n → Bool := fun z => @decide (∃ p, isWalk G H'.Eset v₀ z p) (Classical.propDecidable _)
        have hreach_iff : ∀ z, reachB z = true ↔ ∃ p, isWalk G H'.Eset v₀ z p := by
          intro z; exact @decide_eq_true_iff _ (Classical.propDecidable _)
        have hreach_v0 : reachB v₀ = true := (hreach_iff v₀).mpr ⟨[], rfl⟩
        have hreach_edge : ∀ e', H'.Eset e' = true → reachB (uEp G e') = reachB (vEp G e') := by
          intro e' he'
          cases hu : reachB (uEp G e')
          · cases hv : reachB (vEp G e')
            · rfl
            · obtain ⟨p, hp⟩ := (hreach_iff (vEp G e')).mp hv
              have : reachB (uEp G e') = true := (hreach_iff _).mpr
                ⟨p ++ [e'], isWalk_append G H'.Eset hp ⟨he', Or.inr ⟨rfl, rfl⟩⟩⟩
              rw [hu] at this; cases this
          · obtain ⟨p, hp⟩ := (hreach_iff (uEp G e')).mp hu
            symm; exact (hreach_iff _).mpr
              ⟨p ++ [e'], isWalk_append G H'.Eset hp ⟨he', Or.inl ⟨rfl, rfl⟩⟩⟩
        have hsplit_e : ∀ z, H.V z = true → reachB z = false →
            (∃ p, isWalk G H'.Eset (uEp G e) z p) ∨ (∃ p, isWalk G H'.Eset (vEp G e) z p) := by
          intro z hz hnotr
          obtain ⟨w, hw⟩ := hconn v₀ z hv₀ hz
          have hgen : ∀ (a : Fin n) (l : List (Fin E)),
              isWalk G H.Eset a z l → reachB a = true →
              (∃ p, isWalk G H'.Eset (uEp G e) z p) ∨ (∃ p, isWalk G H'.Eset (vEp G e) z p) := by
            intro a l; induction l generalizing a with
            | nil =>
              intro hl ha; simp only [isWalk] at hl; subst hl
              rw [ha] at hnotr; cases hnotr
            | cons e₁ r ihr =>
              intro hl ha
              rcases hl with ⟨he₁, hdir⟩
              by_cases heq : e₁ = e
              · rw [heq] at hdir
                have htail : ∀ (x : Fin n) (l' : List (Fin E)),
                    isWalk G H.Eset x z l' →
                    (∃ p, isWalk G H'.Eset x z p) ∨
                    (∃ p, isWalk G H'.Eset (uEp G e) z p) ∨
                    (∃ p, isWalk G H'.Eset (vEp G e) z p) := by
                  intro x l'; induction l' generalizing x with
                  | nil => intro h0; exact Or.inl ⟨[], h0⟩
                  | cons e₂ r₂ ihr₂ =>
                    intro h0; rcases h0 with ⟨he₂, hdir₂⟩
                    by_cases heq₂ : e₂ = e
                    · rw [heq₂] at hdir₂
                      rcases hdir₂ with ⟨_, hr₂⟩ | ⟨_, hr₂⟩
                      · rcases ihr₂ _ hr₂ with h1 | h2 | h3
                        · exact Or.inr (Or.inr h1)
                        · exact Or.inr (Or.inl h2)
                        · exact Or.inr (Or.inr h3)
                      · rcases ihr₂ _ hr₂ with h1 | h2 | h3
                        · exact Or.inr (Or.inl h1)
                        · exact Or.inr (Or.inl h2)
                        · exact Or.inr (Or.inr h3)
                    · have he₂' : H'.Eset e₂ = true := by simp [H', he₂, bne_iff_ne.mpr heq₂]
                      rcases hdir₂ with ⟨hu₂, hr₂⟩ | ⟨hv₂, hr₂⟩
                      · rcases ihr₂ _ hr₂ with ⟨p, hp⟩ | h2 | h3
                        · exact Or.inl ⟨e₂ :: p, ⟨he₂', Or.inl ⟨hu₂, hp⟩⟩⟩
                        · exact Or.inr (Or.inl h2)
                        · exact Or.inr (Or.inr h3)
                      · rcases ihr₂ _ hr₂ with ⟨p, hp⟩ | h2 | h3
                        · exact Or.inl ⟨e₂ :: p, ⟨he₂', Or.inr ⟨hv₂, hp⟩⟩⟩
                        · exact Or.inr (Or.inl h2)
                        · exact Or.inr (Or.inr h3)
                rcases hdir with ⟨_, hr⟩ | ⟨_, hr⟩
                · rcases htail (vEp G e) r hr with h1 | h2 | h3
                  · exact Or.inr h1
                  · exact Or.inl h2
                  · exact Or.inr h3
                · rcases htail (uEp G e) r hr with h1 | h2 | h3
                  · exact Or.inl h1
                  · exact Or.inl h2
                  · exact Or.inr h3
              · have he₁' : H'.Eset e₁ = true := by simp [H', he₁, bne_iff_ne.mpr heq]
                have heq_r := hreach_edge e₁ he₁'
                rcases hdir with ⟨hu, hr⟩ | ⟨hv, hr⟩
                · rw [hu, ha] at heq_r; exact ihr _ hr heq_r.symm
                · rw [hv, ha] at heq_r; exact ihr _ hr heq_r
          exact hgen v₀ w hw hreach_v0
        have hnot_both : ¬(reachB (uEp G e) = true ∧ reachB (vEp G e) = true) := by
          intro ⟨hu, hv⟩
          obtain ⟨pu, hpu⟩ := (hreach_iff _).mp hu
          obtain ⟨pv, hpv⟩ := (hreach_iff _).mp hv
          exact hbridge ⟨pu.reverse ++ pv, isWalk_append G H'.Eset (isWalk_reverse G H'.Eset hpu) hpv⟩
        have hone_true : reachB (uEp G e) = true ∨ reachB (vEp G e) = true := by
          have ⟨huH, hvH⟩ := H.ep_in_V e heH
          cases hru : reachB (uEp G e)
          · cases hrv : reachB (vEp G e)
            · -- Neither reachable? Take shortest walk from v₀ to uEp G e in H; its first use of e hits an endpoint!
              obtain ⟨w, hw⟩ := hconn v₀ (uEp G e) hv₀ huH
              have hfirst : ∀ (a : Fin n) (l : List (Fin E)),
                  isWalk G H.Eset a (uEp G e) l → reachB a = true →
                  reachB (uEp G e) = true ∨ reachB (vEp G e) = true := by
                intro a l; induction l generalizing a with
                | nil => intro h0 ha; simp only [isWalk] at h0; subst h0; exact Or.inl ha
                | cons e₁ r ihr =>
                  intro h0 ha; rcases h0 with ⟨he₁, hdir⟩
                  by_cases heq : e₁ = e
                  · rw [heq] at hdir
                    rcases hdir with ⟨hu, _⟩ | ⟨hv, _⟩
                    · exact Or.inl (by rw [hu]; exact ha)
                    · exact Or.inr (by rw [hv]; exact ha)
                  · have he₁' : H'.Eset e₁ = true := by simp [H', he₁, bne_iff_ne.mpr heq]
                    have heq_r := hreach_edge e₁ he₁'
                    rcases hdir with ⟨hu, hr⟩ | ⟨hv, hr⟩
                    · rw [hu, ha] at heq_r; exact ihr _ hr heq_r.symm
                    · rw [hv, ha] at heq_r; exact ihr _ hr heq_r
              have h := hfirst v₀ w hw hreach_v0
              rw [hru, hrv] at h; exact h
            · exact Or.inr rfl
          · exact Or.inl rfl
        let a_ep : Fin n := if reachB (uEp G e) then uEp G e else vEp G e
        let b_ep : Fin n := if reachB (uEp G e) then vEp G e else uEp G e
        have ha_reach : reachB a_ep = true := by
          dsimp only [a_ep]
          rcases hone_true with hu | hv
          · simp [hu]
          · cases hru : reachB (uEp G e) <;> simp [hru, hv]
        have hb_notr : reachB b_ep = false := by
          dsimp only [b_ep]
          cases hru : reachB (uEp G e)
          · simp [hru]
          · simp only [↓reduceIte]
            cases hrv : reachB (vEp G e)
            · rfl
            · exact absurd ⟨hru, hrv⟩ hnot_both
        have hab_e : (uEp G e = a_ep ∧ vEp G e = b_ep) ∨ (vEp G e = a_ep ∧ uEp G e = b_ep) := by
          dsimp only [a_ep, b_ep]
          cases hru : reachB (uEp G e)
          · exact Or.inr ⟨by simp [hru], by simp [hru]⟩
          · exact Or.inl ⟨by simp [hru], by simp [hru]⟩
        let H₁ : Subgraph G :=
          { V := fun v => H.V v && reachB v
            Eset := fun e' => H'.Eset e' && reachB (uEp G e')
            ep_in_V := by
              intro e' he'
              have ⟨heH', hru⟩ := Bool.and_eq_true_iff.mp he'
              have ⟨huH, hvH⟩ := H'.ep_in_V e' heH'
              dsimp only [H'] at huH hvH
              have hrv : reachB (vEp G e') = true := by rw [← hreach_edge e' heH']; exact hru
              exact ⟨by simp [huH, hru], by simp [hvH, hrv]⟩ }
        let H₂ : Subgraph G :=
          { V := fun v => H.V v && !reachB v
            Eset := fun e' => H'.Eset e' && !reachB (uEp G e')
            ep_in_V := by
              intro e' he'
              have ⟨heH', hru⟩ := Bool.and_eq_true_iff.mp he'
              have ⟨huH, hvH⟩ := H'.ep_in_V e' heH'
              dsimp only [H'] at huH hvH
              have hru_f : reachB (uEp G e') = false := by cases h : reachB (uEp G e') <;> simp_all
              have hrv : reachB (vEp G e') = false := by
                rw [← hreach_edge e' heH']; exact hru_f
              exact ⟨by simp [huH, hru_f], by simp [hvH, hrv]⟩ }
        have hwalk_lift1 : ∀ (x y : Fin n) (p : List (Fin E)),
            isWalk G H'.Eset x y p → reachB x = true → isWalk G H₁.Eset x y p := by
          intro x y p; induction p generalizing x with
          | nil => intro hp _; exact hp
          | cons e₁ r ihr =>
            intro hp hx; rcases hp with ⟨he₁', hdir⟩
            have heq_r := hreach_edge e₁ he₁'
            rcases hdir with ⟨hu, hr⟩ | ⟨hv, hr⟩
            · have hru : reachB (uEp G e₁) = true := by rw [hu]; exact hx
              have hrv : reachB (vEp G e₁) = true := by rw [← heq_r]; exact hru
              exact ⟨by simp [H₁, he₁', hru], Or.inl ⟨hu, ihr _ hr hrv⟩⟩
            · have hrv : reachB (vEp G e₁) = true := by rw [hv]; exact hx
              have hru : reachB (uEp G e₁) = true := by rw [heq_r]; exact hrv
              exact ⟨by simp [H₁, he₁', hru], Or.inr ⟨hv, ihr _ hr hru⟩⟩
        have hwalk_lift2 : ∀ (x y : Fin n) (p : List (Fin E)),
            isWalk G H'.Eset x y p → reachB x = false → isWalk G H₂.Eset x y p := by
          intro x y p; induction p generalizing x with
          | nil => intro hp _; exact hp
          | cons e₁ r ihr =>
            intro hp hx; rcases hp with ⟨he₁', hdir⟩
            have heq_r := hreach_edge e₁ he₁'
            rcases hdir with ⟨hu, hr⟩ | ⟨hv, hr⟩
            · have hru : reachB (uEp G e₁) = false := by rw [hu]; exact hx
              have hrv : reachB (vEp G e₁) = false := by rw [← heq_r]; exact hru
              exact ⟨by simp [H₂, he₁', hru], Or.inl ⟨hu, ihr _ hr hrv⟩⟩
            · have hrv : reachB (vEp G e₁) = false := by rw [hv]; exact hx
              have hru : reachB (uEp G e₁) = false := by rw [heq_r]; exact hrv
              exact ⟨by simp [H₂, he₁', hru], Or.inr ⟨hv, ihr _ hr hru⟩⟩
        have hconn1 : subConnected H₁ := by
          intro x y hx hy
          obtain ⟨px, hpx⟩ := (hreach_iff x).mp (Bool.and_eq_true_iff.mp hx).2
          obtain ⟨py, hpy⟩ := (hreach_iff y).mp (Bool.and_eq_true_iff.mp hy).2
          exact ⟨px.reverse ++ py, isWalk_append G H₁.Eset
            (isWalk_reverse G H₁.Eset (hwalk_lift1 v₀ x px hpx hreach_v0))
            (hwalk_lift1 v₀ y py hpy hreach_v0)⟩
        have hconn2 : subConnected H₂ := by
          have hto_b : ∀ z, H₂.V z = true → ∃ p, isWalk G H₂.Eset b_ep z p := by
            intro z hz
            have ⟨hzH, hznotr⟩ := Bool.and_eq_true_iff.mp hz
            have hznf : reachB z = false := by cases h : reachB z <;> simp_all
            rcases hsplit_e z hzH hznf with ⟨p, hp⟩ | ⟨p, hp⟩
            · rcases hab_e with ⟨hu, _⟩ | ⟨_, hu⟩
              · -- uEp G e = a_ep has reachB = true, contradicting reachB z = false
                have hrz : reachB z = true := by
                  obtain ⟨pa, hpa⟩ := (hreach_iff a_ep).mp ha_reach
                  exact (hreach_iff z).mpr ⟨pa ++ p, isWalk_append G H'.Eset hpa (by rw [← hu]; exact hp)⟩
                rw [hrz] at hznf; cases hznf
              · rw [hu] at hp; exact ⟨p, hwalk_lift2 b_ep z p hp hb_notr⟩
            · rcases hab_e with ⟨_, hv⟩ | ⟨hv, _⟩
              · rw [hv] at hp; exact ⟨p, hwalk_lift2 b_ep z p hp hb_notr⟩
              · have hrz : reachB z = true := by
                  obtain ⟨pa, hpa⟩ := (hreach_iff a_ep).mp ha_reach
                  exact (hreach_iff z).mpr ⟨pa ++ p, isWalk_append G H'.Eset hpa (by rw [← hv]; exact hp)⟩
                rw [hrz] at hznf; cases hznf
          intro x y hx hy
          obtain ⟨px, hpx⟩ := hto_b x hx
          obtain ⟨py, hpy⟩ := hto_b y hy
          exact ⟨px.reverse ++ py, isWalk_append G H₂.Eset (isWalk_reverse G H₂.Eset hpx) hpy⟩
        have hcards : cardE H₁.Eset + cardE H₂.Eset = m := by
          have hdisj : ∀ e', !(H₁.Eset e' && H₂.Eset e') = true := by
            intro e'; simp only [H₁, H₂]
            by_cases h1 : H'.Eset e' = true <;> by_cases h2 : reachB (uEp G e') = true <;> simp [h1, h2]
          have hun : (fun e' => H₁.Eset e' || H₂.Eset e') = H'.Eset := by
            funext e'; simp only [H₁, H₂]
            by_cases h1 : H'.Eset e' = true <;> by_cases h2 : reachB (uEp G e') = true <;> simp [h1, h2]
          have := cardE_or_disj H₁.Eset H₂.Eset hdisj
          rw [hun, hcard'] at this; omega
        have hb_V2 : H₂.V b_ep = true := by
          have ⟨huH, hvH⟩ := H.ep_in_V e heH
          rcases hab_e with ⟨_, hv⟩ | ⟨_, hu⟩
          · exact Bool.and_eq_true_iff.mpr ⟨by rw [← hv]; exact hvH, by simp [hb_notr]⟩
          · exact Bool.and_eq_true_iff.mpr ⟨by rw [← hu]; exact huH, by simp [hb_notr]⟩
        obtain ⟨w₁, hw₁_walk, hw₁_len, hw₁_cov⟩ :=
          ih (cardE H₁.Eset) (by omega) H₁ v₀ (by simp [H₁, hv₀, hreach_v0]) hconn1 rfl
        obtain ⟨w₂, hw₂_walk, hw₂_len, hw₂_cov⟩ :=
          ih (cardE H₂.Eset) (by omega) H₂ b_ep hb_V2 hconn2 rfl
        have ha_in_w1 : a_ep ∈ walkVerts G v₀ w₁ := by
          obtain ⟨pa, hpa⟩ := (hreach_iff a_ep).mp ha_reach
          have hpa1 := hwalk_lift1 v₀ a_ep pa hpa hreach_v0
          cases pa with
          | nil => simp only [isWalk] at hpa1; rw [← hpa1]; exact walkVerts_head G v₀ w₁
          | cons e₁ r₁ =>
            have hlast : ∃ e_last ∈ (e₁ :: r₁), uEp G e_last = a_ep ∨ vEp G e_last = a_ep := by
              have hgen : ∀ (x : Fin n) (l : List (Fin E)), l ≠ [] → isWalk G H₁.Eset x a_ep l →
                  ∃ e_l ∈ l, uEp G e_l = a_ep ∨ vEp G e_l = a_ep := by
                intro x l; induction l generalizing x with
                | nil => intro hne; exact absurd rfl hne
                | cons e₂ r₂ ihr₂ =>
                  intro _ h2; rcases h2 with ⟨_, hdir₂⟩
                  cases r₂ with
                  | nil =>
                    rcases hdir₂ with ⟨_, hEq⟩ | ⟨_, hEq⟩
                    · simp only [isWalk] at hEq; exact ⟨e₂, List.mem_cons_self, Or.inr hEq⟩
                    · simp only [isWalk] at hEq; exact ⟨e₂, List.mem_cons_self, Or.inl hEq⟩
                  | cons e₃ r₃ =>
                    rcases hdir₂ with ⟨_, hr₂⟩ | ⟨_, hr₂⟩
                    · obtain ⟨e_l, hm, hep⟩ := ihr₂ _ (by simp) hr₂
                      exact ⟨e_l, List.mem_cons_of_mem _ hm, hep⟩
                    · obtain ⟨e_l, hm, hep⟩ := ihr₂ _ (by simp) hr₂
                      exact ⟨e_l, List.mem_cons_of_mem _ hm, hep⟩
              exact hgen v₀ (e₁ :: r₁) (by simp) hpa1
            obtain ⟨e_l, he_l_mem, he_l_ep⟩ := hlast
            have he_l_H1 : H₁.Eset e_l = true := isWalk_edge_mem G H₁.Eset hpa1 e_l he_l_mem
            have ⟨hu_in, hv_in⟩ := walk_edge_endpoints_in_walkVerts G H₁.Eset hw₁_walk e_l (hw₁_cov e_l he_l_H1)
            rcases he_l_ep with hu | hv
            · rw [← hu]; exact hu_in
            · rw [← hv]; exact hv_in
        obtain ⟨w₁a, w₁b, hsp1, hw₁a, hw₁b⟩ := walk_split_at G H₁.Eset hw₁_walk ha_in_w1
        have hw₁a_H := isWalk_mono G (E₂ := H.Eset)
          (fun e' he' => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he').1).1) hw₁a
        have hw₁b_H := isWalk_mono G (E₂ := H.Eset)
          (fun e' he' => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he').1).1) hw₁b
        have hw₂_H := isWalk_mono G (E₂ := H.Eset)
          (fun e' he' => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he').1).1) hw₂_walk
        have he_ab : isWalk G H.Eset a_ep b_ep [e] := by
          refine ⟨heH, ?_⟩
          rcases hab_e with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · exact Or.inl ⟨hu, by simp [hv, isWalk]⟩
          · exact Or.inr ⟨hv, by simp [hu, isWalk]⟩
        have he_ba : isWalk G H.Eset b_ep a_ep [e] := by
          refine ⟨heH, ?_⟩
          rcases hab_e with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · exact Or.inr ⟨hv, by simp [hu, isWalk]⟩
          · exact Or.inl ⟨hu, by simp [hv, isWalk]⟩
        refine ⟨w₁a ++ [e] ++ w₂ ++ [e] ++ w₁b,
          isWalk_append G H.Eset
            (isWalk_append G H.Eset
              (isWalk_append G H.Eset
                (isWalk_append G H.Eset hw₁a_H he_ab) hw₂_H) he_ba) hw₁b_H, ?_, ?_⟩
        · have hlen1 := congrArg List.length hsp1
          rw [List.length_append] at hlen1
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        · intro e' he'
          by_cases heq : e' = e
          · subst heq; simp
          · have he'_H' : H'.Eset e' = true := by simp [H', he', bne_iff_ne.mpr heq]
            cases hru : reachB (uEp G e')
            · have he2 : e' ∈ w₂ := hw₂_cov e' (by simp [H₂, he'_H', hru])
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he2))
            · have he1 : e' ∈ w₁a ++ w₁b := by rw [← hsp1]; exact hw₁_cov e' (by simp [H₁, he'_H', hru])
              rcases List.mem_append.mp he1 with h1 | h2
              · exact List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_left _ h1)))
              · exact List.mem_append_right _ h2
/-- All sublists of a list `l` (preserving order and `Nodup`). -/
def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: t => let r := sublists t; r ++ r.map (fun s => a :: s)
private theorem sublists_length {α : Type} (l : List α) : (sublists l).length = 2 ^ l.length := by
  induction l with
  | nil => simp [sublists]
  | cons a t ih =>
    simp only [sublists, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega
private theorem mem_sublists_subset {α : Type} {l s : List α} (hs : s ∈ sublists l) :
    ∀ x ∈ s, x ∈ l := by
  induction l generalizing s with
  | nil =>
    simp only [sublists, List.mem_singleton] at hs; subst hs
    intro _ h; cases h
  | cons a t ih =>
    simp only [sublists, List.mem_append, List.mem_map] at hs
    rcases hs with h1 | ⟨s', hs', rfl⟩
    · intro x hx; exact List.mem_cons_of_mem _ (ih h1 x hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hs' x ht)
private theorem mem_sublists_nodup {α : Type} {l s : List α} (hnd : l.Nodup) (hs : s ∈ sublists l) :
    s.Nodup := by
  induction l generalizing s with
  | nil =>
    simp only [sublists, List.mem_singleton] at hs; subst hs; exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [sublists, List.mem_append, List.mem_map] at hs
    rcases hs with h1 | ⟨s', hs', rfl⟩
    · exact ih hnd.2 h1
    · exact List.nodup_cons.mpr ⟨fun ha => hnd.1 (mem_sublists_subset hs' a ha), ih hnd.2 hs'⟩
private theorem mem_sublists_length_le {α : Type} {l s : List α} (hs : s ∈ sublists l) :
    s.length ≤ l.length := by
  induction l generalizing s with
  | nil => simp only [sublists, List.mem_singleton] at hs; subst hs; simp
  | cons a t ih =>
    simp only [sublists, List.mem_append, List.mem_map] at hs
    rcases hs with h1 | ⟨s', hs', rfl⟩
    · have := ih h1; simp only [List.length_cons]; omega
    · have := ih hs'; simp only [List.length_cons]; omega
private theorem filter_mem_sublists {α : Type} (l : List α) (p : α → Bool) :
    l.filter p ∈ sublists l := by
  induction l with
  | nil => simp [sublists]
  | cons a t ih =>
    simp only [List.filter_cons, sublists, List.mem_append, List.mem_map]
    split
    · exact Or.inr ⟨t.filter p, ih, rfl⟩
    · exact Or.inl ih
/-- Candidate fault-edge subsets of size `≥ k` from connected `L`-edge subgraphs containing `v₀`. -/
def faultSubsets {n E : Nat} (G : FinGraph n E) (v₀ : Fin n) (L k : Nat) : List (List (Fin E)) :=
  (walksOfLen G v₀ (2 * L)).flatMap (fun w =>
    if (dedupFin w).length ≤ L then (sublists (dedupFin w)).filter (fun s => decide (k ≤ s.length)) else [])
private theorem faultSubsets_length_le {n E : Nat} (G : FinGraph n E) (Δ : Nat)
    (hdeg : ∀ v : Fin n, (incEdges G v).length ≤ Δ) (v₀ : Fin n) (L k : Nat) :
    (faultSubsets G v₀ L k).length ≤ (2 * Δ ^ 2) ^ L := by
  unfold faultSubsets
  have hpow2 : ∀ a b : Nat, a ≤ b → 2 ^ a ≤ 2 ^ b := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.pow_add]
    have hpos : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by omega)
    calc 2 ^ a = 2 ^ a * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ a * 2 ^ c := Nat.mul_le_mul_left _ hpos
  have h1 := flatMap_length_le (walksOfLen G v₀ (2 * L))
    (fun w => if (dedupFin w).length ≤ L then (sublists (dedupFin w)).filter (fun s => decide (k ≤ s.length)) else [])
    (2 ^ L) (by
    intro w _
    by_cases hle : (dedupFin w).length ≤ L
    · simp only [hle, ↓reduceIte]
      calc ((sublists (dedupFin w)).filter _).length
          ≤ (sublists (dedupFin w)).length := List.length_filter_le _ _
        _ = 2 ^ (dedupFin w).length := sublists_length _
        _ ≤ 2 ^ L := hpow2 _ _ hle
    · simp only [hle, ↓reduceIte]; exact Nat.zero_le _)
  have h2 := walksOfLen_length_le G Δ hdeg (2 * L) v₀
  have h3 : Δ ^ (2 * L) * 2 ^ L = (2 * Δ ^ 2) ^ L := by
    rw [Nat.pow_mul, Nat.mul_comm, Nat.mul_pow]
  calc (faultSubsets G v₀ L k).length
      ≤ (walksOfLen G v₀ (2 * L)).length * 2 ^ L := h1
    _ ≤ Δ ^ (2 * L) * 2 ^ L := Nat.mul_le_mul_right _ h2
    _ = (2 * Δ ^ 2) ^ L := h3
private theorem mem_faultSubsets_props {n E : Nat} (G : FinGraph n E) (v₀ : Fin n) (L k : Nat)
    {s : List (Fin E)} (hs : s ∈ faultSubsets G v₀ L k) :
    s.Nodup ∧ k ≤ s.length ∧ s.length ≤ L := by
  simp only [faultSubsets, List.mem_flatMap] at hs
  obtain ⟨w, _, hs'⟩ := hs
  split at hs'
  · rename_i hle
    simp only [List.mem_filter, decide_eq_true_eq] at hs'
    exact ⟨mem_sublists_nodup (nodup_dedupFin w) hs'.1, hs'.2,
      Nat.le_trans (mem_sublists_length_le hs'.1) hle⟩
  · cases hs'
private theorem nodup_length_eq_cardE {E : Nat} (l : List (Fin E)) (P : Fin E → Bool)
    (hnd : l.Nodup) (hiff : ∀ e, e ∈ l ↔ P e = true) :
    l.length = cardE P := by
  unfold cardE; rw [countP_eq_foldl]
  have hgen : ∀ (xs ys : List (Fin E)), xs.Nodup → ys.Nodup →
      (∀ e ∈ xs, e ∈ ys) → (∀ e ∈ ys, e ∈ xs ↔ P e = true) →
      xs.length = ys.foldl (fun acc e => acc + if P e = true then 1 else 0) 0 := by
    intro xs ys; induction ys generalizing xs with
    | nil =>
      intro _ _ hsub _
      cases xs with
      | nil => rfl
      | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
    | cons b r ih =>
      intro hnd_x hnd_y hsub hiff_y
      rw [List.nodup_cons] at hnd_y
      rw [foldl_add_cons]
      by_cases hb : b ∈ xs
      · have hPb : P b = true := (hiff_y b List.mem_cons_self).mp hb
        simp only [hPb, ↓reduceIte]
        let xs' := xs.filter (fun e => e != b)
        have hnd_x' : xs'.Nodup := by
          have hnf : ∀ (l' : List (Fin E)), l'.Nodup → (l'.filter (fun e => e != b)).Nodup := by
            intro l'; induction l' with
            | nil => intro _; exact List.nodup_nil
            | cons a t iht =>
              intro h; rw [List.nodup_cons] at h; simp only [List.filter_cons]
              split
              · exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_filter.mp hm).1, iht h.2⟩
              · exact iht h.2
          exact hnf xs hnd_x
        have hsub' : ∀ e ∈ xs', e ∈ r := by
          intro e he
          have ⟨he1, hne⟩ := List.mem_filter.mp he
          rcases List.mem_cons.mp (hsub e he1) with rfl | hr
          · simp at hne
          · exact hr
        have hiff' : ∀ e ∈ r, e ∈ xs' ↔ P e = true := by
          intro e he
          have hne : e ≠ b := fun h => hnd_y.1 (h ▸ he)
          simp only [xs', List.mem_filter, bne_iff_ne]
          constructor
          · intro ⟨he1, _⟩; exact (hiff_y e (List.mem_cons_of_mem _ he)).mp he1
          · intro hPe; exact ⟨(hiff_y e (List.mem_cons_of_mem _ he)).mpr hPe, hne⟩
        have hih := ih xs' hnd_x' hnd_y.2 hsub' hiff'
        have hlen : xs.length = xs'.length + 1 := by
          have hgen_f : ∀ (l' : List (Fin E)), l'.Nodup → b ∈ l' →
              l'.length = (l'.filter (fun e => e != b)).length + 1 := by
            intro l'; induction l' with
            | nil => intro _ hm; cases hm
            | cons a t iht =>
              intro h hm; rw [List.nodup_cons] at h
              rcases List.mem_cons.mp hm with rfl | ht
              · have hfilt : t.filter (fun e => e != b) = t :=
                  List.filter_eq_self.mpr (fun e he => bne_iff_ne.mpr (fun heq => h.1 (heq ▸ he)))
                simp [hfilt]
              · have hne : a ≠ b := fun heq => h.1 (heq ▸ ht)
                have hbne : (a != b) = true := bne_iff_ne.mpr hne
                simp only [List.filter_cons, hbne, ↓reduceIte, List.length_cons]
                have := iht h.2 ht; omega
          exact hgen_f xs hnd_x hb
        omega
      · have hPb : P b = false := by
          cases hP : P b
          · rfl
          · exact absurd ((hiff_y b List.mem_cons_self).mpr hP) hb
        simp only [hPb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hsub' : ∀ e ∈ xs, e ∈ r := by
          intro e he
          rcases List.mem_cons.mp (hsub e he) with rfl | hr
          · exact absurd he hb
          · exact hr
        exact ih xs hnd_x hnd_y.2 hsub' (fun e he => hiff_y e (List.mem_cons_of_mem _ he))
  exact hgen l (List.finRange E) hnd (List.nodup_finRange E)
    (fun e _ => List.mem_finRange e) (fun e _ => hiff e)
private theorem exists_mem_faultSubsets_of_subgraph {n E : Nat} (G : FinGraph n E)
    (H : Subgraph G) (N : Fin E → Bool) (v₀ : Fin n) (L k : Nat)
    (hv₀ : H.V v₀ = true) (hconn : subConnected H) (hcard : cardE H.Eset = L)
    (hN_ge : k ≤ cardE (fun e => H.Eset e && N e)) :
    ∃ s ∈ faultSubsets G v₀ L k, ∀ e ∈ s, N e = true := by
  obtain ⟨w, hw_walk, hw_len, hw_cov⟩ := euler_tour_exists G L H v₀ hv₀ hconn hcard
  have hw_mem : w ∈ walksOfLen G v₀ (2 * L) := by
    rw [← hw_len]; exact isWalk_mem_walksOfLen G H.Eset w v₀ v₀ hw_walk
  let dw := dedupFin w
  have hdw_iff : ∀ e, e ∈ dw ↔ H.Eset e = true := by
    intro e; simp only [dw, mem_dedupFin]
    exact ⟨fun hm => isWalk_edge_mem G H.Eset hw_walk e hm, hw_cov e⟩
  have hdw_len : dw.length = L := by
    rw [nodup_length_eq_cardE dw H.Eset (nodup_dedupFin w) hdw_iff, hcard]
  let s := dw.filter N
  have hs_iff : ∀ e, e ∈ s ↔ (H.Eset e && N e) = true := by
    intro e; simp only [s, List.mem_filter, Bool.and_eq_true, hdw_iff]
  have hs_nd : s.Nodup := mem_sublists_nodup (nodup_dedupFin w) (filter_mem_sublists dw N)
  have hs_len : s.length = cardE (fun e => H.Eset e && N e) :=
    nodup_length_eq_cardE s (fun e => H.Eset e && N e) hs_nd hs_iff
  refine ⟨s, ?_, fun e he => (List.mem_filter.mp he).2⟩
  simp only [faultSubsets, List.mem_flatMap]
  refine ⟨w, hw_mem, ?_⟩
  have hle : (dedupFin w).length ≤ L := by change dw.length ≤ L; omega
  rw [if_pos hle]
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨filter_mem_sublists dw N, by omega⟩
section MainTheorem
variable {R : Type} [F : LinearOrderedField R]
def B0_nat (Δ M : Nat) : Nat := 2 * Δ ^ 2 * M
def C0_nat (Δ K M : Nat) : Nat := 2 ^ (10 * 7 * K) * (B0_nat Δ M) ^ (7 * K)
def p0_const (R : Type) [F : LinearOrderedField R] (Δ K M : Nat) : R :=
  F.inv (natCast (C0_nat Δ K M))
private theorem nat_le_pow2 : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := nat_le_pow2 n
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    rw [Nat.pow_succ]; omega
private theorem nat_pow_le_pow_right {a b c : Nat} (ha : 1 ≤ a) (hbc : b ≤ c) : a ^ b ≤ a ^ c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbc
  rw [Nat.pow_add]
  have hk : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
  calc a ^ b = a ^ b * 1 := (Nat.mul_one _).symm
    _ ≤ a ^ b * a ^ k := Nat.mul_le_mul_left _ hk
private theorem prefactor_le_pow2 (K d q₀ : Nat) (hK : 1 ≤ K) (hq0 : 1 ≤ q₀) (hd : d ≤ 7 * K * q₀) :
    2 * (7 * K) * (d * d) ≤ 2 ^ (10 * 7 * K * q₀) := by
  have h14K : 14 * K ≤ 2 ^ (5 * K) := by
    clear hd hq0
    induction K with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => decide
      | succ m' =>
        have ihm := ih (by omega)
        have hpos : 1 ≤ 2 ^ (5 * (m' + 1)) := Nat.one_le_pow _ 2 (by omega)
        have hpow : 2 ^ (5 * (m' + 1 + 1)) = 2 ^ (5 * (m' + 1)) * 32 := by
          rw [show 5 * (m' + 1 + 1) = 5 * (m' + 1) + 5 by omega, Nat.pow_add]
        omega
  have hd2 : d * d ≤ 2 ^ (2 * d) := by
    have h1 := nat_le_pow2 d
    calc d * d ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul h1 h1
      _ = 2 ^ (d + d) := (Nat.pow_add 2 d d).symm
      _ = 2 ^ (2 * d) := by congr 1; omega
  have hexp : 5 * K + 2 * d ≤ 10 * 7 * K * q₀ := by
    have h1 : K ≤ K * q₀ := Nat.le_mul_of_pos_right K (by omega)
    have h2 : 7 * K * q₀ = 7 * (K * q₀) := Nat.mul_assoc 7 K q₀
    have h3 : 10 * 7 * K * q₀ = 70 * (K * q₀) := by rw [Nat.mul_assoc 70 K q₀]
    omega
  calc 2 * (7 * K) * (d * d)
      = (14 * K) * (d * d) := by rw [← Nat.mul_assoc 2 7 K]
    _ ≤ 2 ^ (5 * K) * 2 ^ (2 * d) := Nat.mul_le_mul h14K hd2
    _ = 2 ^ (5 * K + 2 * d) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ (10 * 7 * K * q₀) := nat_pow_le_pow_right (by omega) hexp
private theorem sumList_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → R) :
    sumList (l.flatMap f) g = sumList l (fun a => sumList (f a) g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, sumList_append, sumList_cons, ih]
private theorem inv_mul_cancel_left {a : R} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm]; exact F.mul_inv_cancel a ha
private theorem fPow_inv {a : R} (ha : a ≠ F.zero) (n : Nat) :
    F.mul (fPow a n) (fPow (F.inv a) n) = F.one := by
  rw [← fPow_mul_base, F.mul_inv_cancel a ha]
  induction n with
  | zero => rfl
  | succ k ih => rw [fPow, ih, mul_one]
def blockL (K q : Nat) : List Nat :=
  (List.range (7 * K)).map (fun r => 7 * K * (q - 1) + 1 + r)
private theorem blockL_length (K q : Nat) : (blockL K q).length = 7 * K := by
  simp [blockL]
private theorem blockL_mem_le (K q L : Nat) (hq : 1 ≤ q) (hL : L ∈ blockL K q) :
    L ≤ 7 * K * q ∧ (L + 7 * K - 1) / (7 * K) = q := by
  simp only [blockL, List.mem_map, List.mem_range] at hL
  obtain ⟨r, hr, rfl⟩ := hL
  have hprev : 7 * K * (q - 1) + 7 * K = 7 * K * q := by
    calc 7 * K * (q - 1) + 7 * K
        = 7 * K * (q - 1) + 7 * K * 1 := by rw [Nat.mul_one]
      _ = 7 * K * (q - 1 + 1) := (Nat.mul_add (7 * K) (q - 1) 1).symm
      _ = 7 * K * q := by rw [Nat.sub_add_cancel hq]
  have h1 : 7 * K * (q - 1) + 1 + r ≤ 7 * K * q := by omega
  have h2 : (7 * K * (q - 1) + 1 + r + 7 * K - 1) / (7 * K) = q := by
    have hKpos : 0 < 7 * K := by omega
    have hlo : 7 * K * q ≤ 7 * K * (q - 1) + 1 + r + 7 * K - 1 := by omega
    have hhi : 7 * K * (q - 1) + 1 + r + 7 * K - 1 < 7 * K * (q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hge : q ≤ (7 * K * (q - 1) + 1 + r + 7 * K - 1) / (7 * K) :=
      (Nat.le_div_iff_mul_le hKpos).mpr (by rw [Nat.mul_comm]; exact hlo)
    have hlt : (7 * K * (q - 1) + 1 + r + 7 * K - 1) / (7 * K) < q + 1 :=
      (Nat.div_lt_iff_lt_mul hKpos).mpr (by rw [Nat.mul_comm (q + 1) (7 * K)]; exact hhi)
    omega
  exact ⟨h1, h2⟩
private theorem mem_blockL_of_pos (K L : Nat) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    L ∈ blockL K ((L + 7 * K - 1) / (7 * K)) := by
  let q := (L + 7 * K - 1) / (7 * K)
  have hKpos : 0 < 7 * K := by omega
  have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le hKpos).mpr (by omega)
  have hmul_le : 7 * K * q ≤ L + 7 * K - 1 := by
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hlt_mul : L + 7 * K - 1 < 7 * K * (q + 1) := by
    have h0 := Nat.lt_div_mul_add (a := L + 7 * K - 1) hKpos
    change L + 7 * K - 1 < q * (7 * K) + 7 * K at h0
    rw [Nat.mul_comm q (7 * K)] at h0
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hlt_q : L ≤ 7 * K * q := by
    rw [Nat.mul_add, Nat.mul_one] at hlt_mul; omega
  have hprev : 7 * K * (q - 1) + 7 * K = 7 * K * q := by
    calc 7 * K * (q - 1) + 7 * K
        = 7 * K * (q - 1) + 7 * K * 1 := by rw [Nat.mul_one]
      _ = 7 * K * (q - 1 + 1) := (Nat.mul_add (7 * K) (q - 1) 1).symm
      _ = 7 * K * q := by rw [Nat.sub_add_cancel hq_ge1]
  change L ∈ blockL K q
  simp only [blockL, List.mem_map, List.mem_range]
  refine ⟨L - (7 * K * (q - 1) + 1), ?_, ?_⟩ <;> omega
private theorem ceil_div_mul_le {L s K : Nat} (hK : 1 ≤ K) (hs : (L + 6) / 7 ≤ s) :
    (L + 7 * K - 1) / (7 * K) ≤ (s + K - 1) / K := by
  have h7s : L ≤ 7 * s := by
    have hlt := Nat.lt_div_mul_add (a := L + 6) (b := 7) (by omega)
    omega
  have hKs : s ≤ K * ((s + K - 1) / K) := by
    have hlt := Nat.lt_div_mul_add (a := s + K - 1) (b := K) (by omega)
    rw [Nat.mul_comm] at hlt; omega
  have h7Ks : L ≤ 7 * K * ((s + K - 1) / K) := by
    calc L ≤ 7 * s := h7s
      _ ≤ 7 * (K * ((s + K - 1) / K)) := Nat.mul_le_mul_left 7 hKs
      _ = 7 * K * ((s + K - 1) / K) := (Nat.mul_assoc 7 K _).symm
  have hlt : (L + 7 * K - 1) / (7 * K) < (s + K - 1) / K + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.add_mul ((s + K - 1) / K) 1 (7 * K),
        Nat.one_mul, Nat.mul_comm ((s + K - 1) / K) (7 * K)]
    omega
  omega
/-- **General Theorem 6 (Linear Effective Distance for UF on Local-Stochastic Detector Graphs)**:
    For any finite detector graph `G` of max degree `≤ Δ`, circuit-to-edge map `cm` with parameters `(K, M)`,
    code distance `d ≥ 1`, left/right boundaries `B₁, B₂` separated by graph distance `≥ d` with `|B₁| ≤ d²`,
    and any circuit-level local stochastic distribution `μ` with parameter `p ∈ [0, p₀)` where
    `p₀ = (2^(10·7K) · (2Δ²M)^(7K))⁻¹ > 0`:
    every event `logicalError` implying a UF residual spanning walk from `B₁` to `B₂` satisfies
    `prob μ logicalError ≤ (p / p₀) ^ ⌈d / (7K)⌉` and `(prob μ logicalError)^(7K) ≤ (p / p₀)^d`. -/
theorem uf_linear_effective_distance
    {Ω : Type} {n E L_loc : Nat} (G : FinGraph n E) (Δ : Nat) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : Fin n, (incEdges G v).length ≤ Δ)
    (cm : CircuitFaultMap L_loc E)
    (d : Nat) (hd : 1 ≤ d)
    (B : Fin n → Bool) (B₁ : List (Fin n)) (B₂ : Fin n → Bool)
    (hB1_card : B₁.length ≤ d * d)
    (hdist : ∀ x ∈ B₁, ∀ y : Fin n, B₂ y = true →
      ∀ p : List (Fin E), isWalk G (fun _ => true) x y p → d ≤ p.length)
    (μ : FinProb Ω R) (locFault : Ω → Fin L_loc → Bool) (actualEdge : Ω → Fin E → Bool)
    (hsub : ∀ ω e, actualEdge ω e = true → inducedEdge cm (locFault ω) e = true)
    (p : R)
    (hp0 : F.le F.zero p)
    (hp_lt : F.lt p (p0_const R Δ cm.K cm.M))
    (hloc : ∀ S : List (Fin L_loc), S.Nodup →
      F.le (prob μ (fun ω => ∀ ℓ ∈ S, locFault ω ℓ = true)) (fPow p S.length))
    (logicalError : Ω → Prop) [DecidablePred logicalError]
    (hlog : ∀ ω ∈ μ.support, logicalError ω →
      ∃ (tr : UFTrace G B (actualEdge ω)),
        ufValidTrace tr ∧ ufForestValid tr ∧
        ∃ x ∈ B₁, ∃ y : Fin n, B₂ y = true ∧
          ∃ w : List (Fin E),
            isWalk G (fun e => tr.comp tr.T (uEp G e) (vEp G e) || actualEdge ω e) x y w) :
    F.lt F.zero (p0_const R Δ cm.K cm.M) ∧
    F.le (prob μ logicalError)
         (fPow (fDiv p (p0_const R Δ cm.K cm.M)) ((d + 7 * cm.K - 1) / (7 * cm.K))) ∧
    F.le (fPow (prob μ logicalError) (7 * cm.K))
         (fPow (fDiv p (p0_const R Δ cm.K cm.M)) d) := by
  let K := cm.K
  let M := cm.M
  have hK : 1 ≤ K := cm.K_pos
  have hM : 1 ≤ M := cm.M_pos
  have hB0_pos : 0 < B0_nat Δ M := by
    unfold B0_nat
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.one_le_pow 2 Δ (by omega))) hM
  have hC0_pos : 0 < C0_nat Δ K M := by
    unfold C0_nat
    exact Nat.mul_pos (Nat.one_le_pow _ 2 (by omega)) (Nat.one_le_pow _ _ hB0_pos)
  have hC0_R_pos : F.lt F.zero (natCast (R := R) (C0_nat Δ K M)) := natCast_pos hC0_pos
  have hp0_pos : F.lt F.zero (p0_const R Δ K M) := inv_pos hC0_R_pos
  have hC0_ge1 : 1 ≤ C0_nat Δ K M := hC0_pos
  have hp0_le1 : F.le (p0_const R Δ K M) F.one := by
    have h1 : F.le F.one (natCast (R := R) (C0_nat Δ K M)) := by
      have := natCast_le_natCast (R := R) hC0_ge1
      simpa [natCast, F.zero_add] using this
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hp0_pos)
    unfold p0_const at h2
    rw [mul_one, inv_mul_cancel_left (ne_of_lt hC0_R_pos).symm] at h2
    exact h2
  have hp1 : F.le p F.one := F.le_trans _ _ _ (le_of_lt hp_lt) hp0_le1
  let q₀ : Nat := (d + 7 * K - 1) / (7 * K)
  have hq0_ge1 : 1 ≤ q₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hd_le_7Kq0 : d ≤ 7 * K * q₀ := by
    have hlt := Nat.lt_div_mul_add (a := d + 7 * K - 1) (b := 7 * K) (by omega)
    change d + 7 * K - 1 < q₀ * (7 * K) + 7 * K at hlt
    rw [Nat.mul_comm q₀ (7 * K)] at hlt; omega
  let allIdx : List (List (Fin E)) :=
    B₁.flatMap (fun v₀ =>
      (List.range (E + 1)).flatMap (fun j =>
        (blockL K (q₀ + j)).flatMap (fun L =>
          faultSubsets G v₀ L ((L + 6) / 7))))
  have hcover : ∀ ω ∈ μ.support, logicalError ω →
      ∃ s ∈ allIdx, ∀ e ∈ s, inducedEdge cm (locFault ω) e = true := by
    intro ω hω hle
    obtain ⟨tr, hval, hf, x, hxB1, y, hyB2, w, hw⟩ := hlog ω hω hle
    obtain ⟨Hstar, hxH, _, hHconn, hd_le_H, hH_dens⟩ :=
      corollary4_multi_cluster tr hval hf tr.T d x y w hw (hdist x hxB1 y hyB2)
    let L := cardE Hstar.Eset
    have hL_ge_d : d ≤ L := hd_le_H
    have hL_le_E : L ≤ E := by
      unfold L cardE
      have h1 := List.countP_le_length (p := Hstar.Eset) (l := List.finRange E)
      rwa [List.length_finRange] at h1
    have hN_ge : (L + 6) / 7 ≤ cardE (fun e => Hstar.Eset e && actualEdge ω e) := by
      have hlt : (L + 6) / 7 < cardE (fun e => Hstar.Eset e && actualEdge ω e) + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]; omega
      omega
    obtain ⟨s, hs_mem, hs_N⟩ :=
      exists_mem_faultSubsets_of_subgraph G Hstar (actualEdge ω) x L ((L + 6) / 7)
        hxH hHconn rfl hN_ge
    let q := (L + 7 * K - 1) / (7 * K)
    have hq_ge : q₀ ≤ q := Nat.div_le_div_right (by omega)
    have hq_le : q - q₀ < E + 1 := by
      have hq_le_L : q ≤ L := by
        have hlt : (L + 7 * K - 1) / (7 * K) < L + 1 := by
          rw [Nat.div_lt_iff_lt_mul (by omega), Nat.add_mul L 1 (7 * K), Nat.one_mul, Nat.mul_comm L (7 * K)]
          have : 1 * L ≤ 7 * K * L := Nat.mul_le_mul_right L (by omega)
          omega
        omega
      omega
    have hL_in_blk : L ∈ blockL K (q₀ + (q - q₀)) := by
      rw [Nat.add_sub_of_le hq_ge]
      exact mem_blockL_of_pos K L hK (by omega)
    refine ⟨s, ?_, fun e he => hsub ω e (hs_N e he)⟩
    simp only [allIdx, List.mem_flatMap, List.mem_range]
    exact ⟨x, hxB1, q - q₀, hq_le, L, hL_in_blk, hs_mem⟩
  have hub := prob_union_bound μ allIdx logicalError
    (fun s ω => ∀ e ∈ s, inducedEdge cm (locFault ω) e = true) hcover
  let r : R := F.mul (natCast ((B0_nat Δ M) ^ (7 * K))) p
  have hr0 : F.le F.zero r := F.mul_nonneg _ _ (natCast_nonneg _) hp0
  have h2pow_pos : F.lt F.zero (natCast (R := R) (2 ^ (10 * 7 * K))) :=
    natCast_pos (Nat.one_le_pow _ 2 (by omega))
  have hB0pow_pos : F.lt F.zero (natCast (R := R) ((B0_nat Δ M) ^ (7 * K))) :=
    natCast_pos (Nat.one_le_pow _ _ hB0_pos)
  have hr_eq : r = F.mul (F.inv (natCast (2 ^ (10 * 7 * K)))) (fDiv p (p0_const R Δ K M)) := by
    have hC0_mul : natCast (R := R) (C0_nat Δ K M) =
        F.mul (natCast (2 ^ (10 * 7 * K))) (natCast ((B0_nat Δ M) ^ (7 * K))) := by
      unfold C0_nat; exact natCast_mul _ _
    have hinv_p0 : F.inv (p0_const R Δ K M) = natCast (R := R) (C0_nat Δ K M) := by
      have hne_p0 : p0_const R Δ K M ≠ F.zero := (ne_of_lt hp0_pos).symm
      have h1 : F.mul (p0_const R Δ K M) (F.inv (p0_const R Δ K M)) = F.one :=
        F.mul_inv_cancel _ hne_p0
      have h2 : F.mul (natCast (R := R) (C0_nat Δ K M))
          (F.mul (p0_const R Δ K M) (F.inv (p0_const R Δ K M))) =
          F.mul (natCast (R := R) (C0_nat Δ K M)) F.one := congrArg (F.mul _) h1
      rw [← F.mul_assoc] at h2
      have h3 : F.mul (natCast (R := R) (C0_nat Δ K M)) (p0_const R Δ K M) = F.one := by
        unfold p0_const; exact F.mul_inv_cancel _ (ne_of_lt hC0_R_pos).symm
      rw [h3, F.one_mul, mul_one] at h2
      exact h2
    unfold fDiv r
    rw [hinv_p0, hC0_mul]
    rw [F.mul_comm p (F.mul _ _), ← F.mul_assoc (F.inv _), ← F.mul_assoc (F.inv _),
        inv_mul_cancel_left (ne_of_lt h2pow_pos).symm, F.one_mul]
  have hp_div_le1 : F.le (fDiv p (p0_const R Δ K M)) F.one := by
    unfold fDiv
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt hp_lt) (le_of_lt (inv_pos hp0_pos))
    rwa [F.mul_inv_cancel _ (ne_of_lt hp0_pos).symm] at h1
  have hp_div_nonneg : F.le F.zero (fDiv p (p0_const R Δ K M)) :=
    F.mul_nonneg _ _ hp0 (le_of_lt (inv_pos hp0_pos))
  have h2r_le1 : F.le (F.mul (natCast 2) r) F.one := by
    rw [hr_eq]
    have h2_le_pow : 2 ≤ 2 ^ (10 * 7 * K) := by
      have := nat_pow_le_pow_right (a := 2) (b := 1) (c := 10 * 7 * K) (by omega) (by omega)
      simpa using this
    have h1 : F.le (F.mul (natCast (R := R) 2) (F.inv (natCast (2 ^ (10 * 7 * K))))) F.one := by
      have hle := mul_le_mul_of_nonneg_right (natCast_le_natCast (R := R) h2_le_pow)
        (le_of_lt (inv_pos h2pow_pos))
      rwa [F.mul_inv_cancel _ (ne_of_lt h2pow_pos).symm] at hle
    rw [← F.mul_assoc]
    have h2 := mul_le_mul h1 hp_div_le1 hp_div_nonneg (le_of_lt F.zero_lt_one)
    rwa [mul_one] at h2
  have hinner : ∀ (v₀ : Fin n) (j : Nat),
      F.le (sumList ((blockL K (q₀ + j)).flatMap (fun L => faultSubsets G v₀ L ((L + 6) / 7)))
             (fun s => prob μ (fun ω => ∀ e ∈ s, inducedEdge cm (locFault ω) e = true)))
           (F.mul (natCast (7 * K)) (fPow r (q₀ + j))) := by
    intro v₀ j
    rw [sumList_flatMap]
    have hblk_term : ∀ L ∈ blockL K (q₀ + j),
        F.le (sumList (faultSubsets G v₀ L ((L + 6) / 7))
               (fun s => prob μ (fun ω => ∀ e ∈ s, inducedEdge cm (locFault ω) e = true)))
             (fPow r (q₀ + j)) := by
      intro L hL
      have ⟨hL_le, hL_div⟩ := blockL_mem_le K (q₀ + j) L (by omega) hL
      have hs_term : ∀ s ∈ faultSubsets G v₀ L ((L + 6) / 7),
          F.le (prob μ (fun ω => ∀ e ∈ s, inducedEdge cm (locFault ω) e = true))
               (F.mul (fPow (natCast M) L) (fPow p (q₀ + j))) := by
        intro s hs
        have ⟨hs_nd, hs_ge, hs_le⟩ := mem_faultSubsets_props G v₀ L ((L + 6) / 7) hs
        have hloc_e := circuit_to_graph_local_stochastic cm μ locFault p hp0 hp1 hloc s hs_nd
        refine F.le_trans _ _ _ hloc_e ?_
        have hM_le : F.le (fPow (natCast (R := R) M) s.length) (fPow (natCast M) L) := by
          rw [← natCast_pow, ← natCast_pow]
          exact natCast_le_natCast (nat_pow_le_pow_right hM hs_le)
        have hq_le_ceil : q₀ + j ≤ (s.length + K - 1) / K := by
          rw [← hL_div]; exact ceil_div_mul_le hK hs_ge
        have hp_le := fPow_le_fPow_of_le_one hp0 hp1 hq_le_ceil
        exact mul_le_mul hM_le hp_le (fPow_nonneg hp0 _) (fPow_nonneg (natCast_nonneg M) L)
      have hsum_s := sumList_le_const _ _ _ hs_term
      refine F.le_trans _ _ _ hsum_s ?_
      rw [← F.mul_assoc]
      have hcnt : F.le (F.mul (natCast (R := R) (faultSubsets G v₀ L ((L + 6) / 7)).length)
                              (fPow (natCast M) L))
                       (fPow (natCast ((B0_nat Δ M) ^ (7 * K))) (q₀ + j)) := by
        rw [← natCast_pow, ← natCast_mul, ← natCast_pow]
        apply natCast_le_natCast
        calc (faultSubsets G v₀ L ((L + 6) / 7)).length * M ^ L
            ≤ (2 * Δ ^ 2) ^ L * M ^ L :=
              Nat.mul_le_mul_right _ (faultSubsets_length_le G Δ hdeg v₀ L ((L + 6) / 7))
          _ = (B0_nat Δ M) ^ L := by rw [← Nat.mul_pow]; rfl
          _ ≤ (B0_nat Δ M) ^ (7 * K * (q₀ + j)) := nat_pow_le_pow_right hB0_pos hL_le
          _ = ((B0_nat Δ M) ^ (7 * K)) ^ (q₀ + j) := by rw [Nat.pow_mul]
      have := mul_le_mul_of_nonneg_right hcnt (fPow_nonneg hp0 (q₀ + j))
      rwa [← fPow_mul_base] at this
    have hsum_blk := sumList_le_const (blockL K (q₀ + j)) _ (fPow r (q₀ + j)) hblk_term
    rwa [blockL_length] at hsum_blk
  have htotal : F.le (sumList allIdx (fun s => prob μ (fun ω => ∀ e ∈ s, inducedEdge cm (locFault ω) e = true)))
      (fPow (fDiv p (p0_const R Δ K M)) q₀) := by
    simp only [allIdx]
    rw [sumList_flatMap]
    have hv_bound : ∀ v₀ ∈ B₁,
        F.le (sumList ((List.range (E + 1)).flatMap (fun j =>
                (blockL K (q₀ + j)).flatMap (fun L => faultSubsets G v₀ L ((L + 6) / 7))))
               (fun s => prob μ (fun ω => ∀ e ∈ s, inducedEdge cm (locFault ω) e = true)))
             (F.mul (natCast (7 * K)) (F.mul (natCast 2) (fPow r q₀))) := by
      intro v₀ _
      rw [sumList_flatMap]
      have h1 := sumList_le_sumList (List.range (E + 1)) _
        (fun j => F.mul (natCast (7 * K)) (fPow r (q₀ + j))) (fun j _ => hinner v₀ j)
      rw [sumList_mul_left] at h1
      have hgeom := geom_series_bound hr0 h2r_le1 q₀ (E + 1)
      exact F.le_trans _ _ _ h1 (mul_le_mul_of_nonneg_left hgeom (natCast_nonneg _))
    have hsum_v := sumList_le_const B₁ _ _ hv_bound
    refine F.le_trans _ _ _ hsum_v ?_
    rw [hr_eq, fPow_mul_base]
    have hscalar_eq :
        F.mul (natCast (R := R) B₁.length)
          (F.mul (natCast (7 * K))
            (F.mul (natCast 2)
              (F.mul (fPow (F.inv (natCast (2 ^ (10 * 7 * K)))) q₀)
                     (fPow (fDiv p (p0_const R Δ K M)) q₀))))
        = F.mul (F.mul (natCast (2 * (7 * K) * B₁.length))
                       (fPow (F.inv (natCast (2 ^ (10 * 7 * K)))) q₀))
                (fPow (fDiv p (p0_const R Δ K M)) q₀) := by
      have h1 : natCast (R := R) (2 * (7 * K) * B₁.length) =
          F.mul (natCast (R := R) B₁.length) (F.mul (natCast (7 * K)) (natCast 2)) := by
        have : 2 * (7 * K) * B₁.length = B₁.length * ((7 * K) * 2) := by
          rw [Nat.mul_comm (2 * (7 * K)) B₁.length, Nat.mul_comm 2 (7 * K)]
        rw [this, natCast_mul, natCast_mul]
      rw [h1]
      have hassoc : ∀ (a b c x y : R),
          F.mul a (F.mul b (F.mul c (F.mul x y))) =
          F.mul (F.mul (F.mul a (F.mul b c)) x) y := by
        intro a b c x y
        calc F.mul a (F.mul b (F.mul c (F.mul x y)))
            = F.mul a (F.mul (F.mul b c) (F.mul x y)) := by rw [← F.mul_assoc b c]
          _ = F.mul (F.mul a (F.mul b c)) (F.mul x y) := by rw [← F.mul_assoc a (F.mul b c)]
          _ = F.mul (F.mul (F.mul a (F.mul b c)) x) y := by rw [← F.mul_assoc _ x y]
      exact hassoc _ _ _ _ _
    rw [hscalar_eq]
    have hscalar_le1 :
        F.le (F.mul (natCast (R := R) (2 * (7 * K) * B₁.length))
                    (fPow (F.inv (natCast (2 ^ (10 * 7 * K)))) q₀)) F.one := by
      have hnat : 2 * (7 * K) * B₁.length ≤ (2 ^ (10 * 7 * K)) ^ q₀ := by
        rw [← Nat.pow_mul]
        calc 2 * (7 * K) * B₁.length
            ≤ 2 * (7 * K) * (d * d) := Nat.mul_le_mul_left _ hB1_card
          _ ≤ 2 ^ (10 * 7 * K * q₀) := prefactor_le_pow2 K d q₀ hK hq0_ge1 hd_le_7Kq0
      have hcast : F.le (natCast (R := R) (2 * (7 * K) * B₁.length))
                        (fPow (natCast (2 ^ (10 * 7 * K))) q₀) := by
        rw [← natCast_pow]; exact natCast_le_natCast hnat
      have hinv_nn : F.le F.zero (fPow (F.inv (natCast (R := R) (2 ^ (10 * 7 * K)))) q₀) :=
        fPow_nonneg (le_of_lt (inv_pos h2pow_pos)) q₀
      have hmul := mul_le_mul_of_nonneg_right hcast hinv_nn
      rwa [fPow_inv (ne_of_lt h2pow_pos).symm q₀] at hmul
    have hfinal := mul_le_mul_of_nonneg_right hscalar_le1 (fPow_nonneg hp_div_nonneg q₀)
    rwa [F.one_mul] at hfinal
  have hmain_q0 := F.le_trans _ _ _ hub htotal
  have hmain_pow :
      F.le (fPow (prob μ logicalError) (7 * K))
           (fPow (fDiv p (p0_const R Δ K M)) d) := by
    have h1 := fPow_le_fPow_of_le_left (prob_nonneg μ logicalError) hmain_q0 (7 * K)
    rw [fPow_pow] at h1
    have h2 := fPow_le_fPow_of_le_one hp_div_nonneg hp_div_le1 (m := d) (n := q₀ * (7 * K))
      (by rw [Nat.mul_comm]; exact hd_le_7Kq0)
    exact F.le_trans _ _ _ h1 h2
  exact ⟨hp0_pos, hmain_q0, hmain_pow⟩
end MainTheorem
section UFDecoder
def reachK {n E : Nat} (G : FinGraph n E) (F : Fin E → Bool) : Nat → Fin n → Fin n → Bool
  | 0, x, y => x == y
  | k + 1, x, y =>
      reachK G F k x y ||
      (List.finRange E).any (fun e =>
        F e && ((uEp G e == x && reachK G F k (vEp G e) y) ||
                (vEp G e == x && reachK G F k (uEp G e) y)))
def reachIn {n E : Nat} (G : FinGraph n E) (F : Fin E → Bool) (x y : Fin n) : Bool :=
  reachK G F E x y
private theorem reachK_sound {n E : Nat} (G : FinGraph n E) (F : Fin E → Bool) :
    ∀ k x y, reachK G F k x y = true → ∃ w, isWalk G F x y w
  | 0, x, y, h => by
      simp only [reachK, beq_iff_eq] at h
      exact ⟨[], h⟩
  | k + 1, x, y, h => by
      simp only [reachK, Bool.or_eq_true, List.any_eq_true] at h
      rcases h with hprev | ⟨e, _, he⟩
      · exact reachK_sound G F k x y hprev
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at he
        rcases he with ⟨hFe, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
        · obtain ⟨w, hw⟩ := reachK_sound G F k (vEp G e) y hr
          exact ⟨e :: w, hFe, Or.inl ⟨hu, hw⟩⟩
        · obtain ⟨w, hw⟩ := reachK_sound G F k (uEp G e) y hr
          exact ⟨e :: w, hFe, Or.inr ⟨hv, hw⟩⟩
private theorem reachK_mono {n E : Nat} (G : FinGraph n E) (F : Fin E → Bool)
    {k : Nat} {x y : Fin n} (h : reachK G F k x y = true) :
    reachK G F (k + 1) x y = true := by
  simp [reachK, h]
private theorem reachK_mono_le {n E : Nat} (G : FinGraph n E) (F : Fin E → Bool)
    {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {x y : Fin n} (h : reachK G F k₁ x y = true) :
    reachK G F k₂ x y = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact h
  | succ j ih => exact reachK_mono G F ih
private theorem reachK_of_walk {n E : Nat} (G : FinGraph n E) (F : Fin E → Bool)
    {x y : Fin n} {w : List (Fin E)} (hw : isWalk G F x y w) :
    reachK G F w.length x y = true := by
  induction w generalizing x with
  | nil =>
      simp only [isWalk] at hw
      simp [reachK, hw]
  | cons e rest ih =>
      rcases hw with ⟨hFe, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
      · simp only [List.length_cons, reachK, Bool.or_eq_true, List.any_eq_true]
        right
        refine ⟨e, List.mem_finRange e, ?_⟩
        simp [hFe, hu, ih hr]
      · simp only [List.length_cons, reachK, Bool.or_eq_true, List.any_eq_true]
        right
        refine ⟨e, List.mem_finRange e, ?_⟩
        simp [hFe, hv, ih hr]
private theorem cardE_le_E {E : Nat} (F : Fin E → Bool) : cardE F ≤ E := by
  unfold cardE
  calc (List.finRange E).countP F ≤ (List.finRange E).length := List.countP_le_length
    _ = E := List.length_finRange
private theorem reachIn_iff_isWalk {n E : Nat} (G : FinGraph n E) (F : Fin E → Bool) (x y : Fin n) :
    reachIn G F x y = true ↔ ∃ w, isWalk G F x y w := by
  constructor
  · exact reachK_sound G F E x y
  · rintro ⟨w, hw⟩
    obtain ⟨p, hp, _, _, _⟩ := exists_simpleWalk_of_walk G F hw
    have hlen : p.length ≤ E :=
      Nat.le_trans (simpleWalk_length_le_cardE G F hp) (cardE_le_E F)
    exact reachK_mono_le G F hlen (reachK_of_walk G F hp.1)
private theorem reachIn_refl {n E : Nat} (G : FinGraph n E) (F : Fin E → Bool) (x : Fin n) :
    reachIn G F x x = true :=
  (reachIn_iff_isWalk G F x x).mpr ⟨[], rfl⟩
private theorem reachIn_symm {n E : Nat} (G : FinGraph n E) (F : Fin E → Bool) (x y : Fin n) :
    reachIn G F x y = reachIn G F y x := by
  apply Bool.eq_iff_iff.mpr
  rw [reachIn_iff_isWalk, reachIn_iff_isWalk]
  exact ⟨fun ⟨w, hw⟩ => ⟨w.reverse, isWalk_reverse G F hw⟩,
         fun ⟨w, hw⟩ => ⟨w.reverse, isWalk_reverse G F hw⟩⟩
private theorem reachIn_trans {n E : Nat} (G : FinGraph n E) (F : Fin E → Bool) {x y z : Fin n}
    (h1 : reachIn G F x y = true) (h2 : reachIn G F y z = true) :
    reachIn G F x z = true := by
  obtain ⟨w₁, hw₁⟩ := (reachIn_iff_isWalk G F x y).mp h1
  obtain ⟨w₂, hw₂⟩ := (reachIn_iff_isWalk G F y z).mp h2
  exact (reachIn_iff_isWalk G F x z).mpr ⟨w₁ ++ w₂, isWalk_append G F hw₁ hw₂⟩
private theorem reachIn_mono {n E : Nat} (G : FinGraph n E) {F₁ F₂ : Fin E → Bool}
    (hsub : ∀ e, F₁ e = true → F₂ e = true) {x y : Fin n}
    (h : reachIn G F₁ x y = true) : reachIn G F₂ x y = true := by
  obtain ⟨w, hw⟩ := (reachIn_iff_isWalk G F₁ x y).mp h
  exact (reachIn_iff_isWalk G F₂ x y).mpr ⟨w, isWalk_mono G hsub hw⟩
private theorem reachIn_edge {n E : Nat} (G : FinGraph n E) {F : Fin E → Bool} {e : Fin E}
    (he : F e = true) : reachIn G F (uEp G e) (vEp G e) = true :=
  (reachIn_iff_isWalk G F (uEp G e) (vEp G e)).mpr ⟨[e], he, Or.inl ⟨rfl, rfl⟩⟩
def isAcyclic {n E : Nat} (G : FinGraph n E) (F : Fin E → Bool) : Prop :=
  ∀ x y p₁ p₂, isSimpleWalk G F x y p₁ → isSimpleWalk G F x y p₂ → p₁ = p₂
def addEdge {E : Nat} (F : Fin E → Bool) (e₀ : Fin E) : Fin E → Bool :=
  fun e => F e || (e == e₀)
def Fminus {E : Nat} (F : Fin E → Bool) (e₀ : Fin E) : Fin E → Bool :=
  fun e => F e && (e != e₀)
private theorem isWalk_mem_F {n E : Nat} (G : FinGraph n E) {F : Fin E → Bool}
    {a b : Fin n} {w : List (Fin E)} (hw : isWalk G F a b w) {e : Fin E} (he : e ∈ w) :
    F e = true := by
  induction w generalizing a with
  | nil => cases he
  | cons e' r ih =>
      simp only [List.mem_cons] at he
      rcases hw with ⟨hFe', ⟨_, hr⟩ | ⟨_, hr⟩⟩
      · rcases he with rfl | hm; exact hFe'; exact ih hr hm
      · rcases he with rfl | hm; exact hFe'; exact ih hr hm
private theorem walkVerts_ne_nil {n E : Nat} (G : FinGraph n E) (a : Fin n) (w : List (Fin E)) :
    walkVerts G a w ≠ [] := by
  cases w <;> simp [walkVerts]
private theorem walkVerts_getLast {n E : Nat} (G : FinGraph n E) {F : Fin E → Bool}
    {a b : Fin n} {w : List (Fin E)} (hw : isWalk G F a b w) :
    (walkVerts G a w).getLast (walkVerts_ne_nil G a w) = b := by
  induction w generalizing a with
  | nil => simp only [isWalk] at hw; simp [walkVerts, hw]
  | cons e r ih =>
      rcases hw with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
      · simp only [walkVerts, edgeOther_uEp G e hu]
        rw [List.getLast_cons (walkVerts_ne_nil G (vEp G e) r)]
        exact ih hr
      · simp only [walkVerts, edgeOther_vEp G e hv]
        rw [List.getLast_cons (walkVerts_ne_nil G (uEp G e) r)]
        exact ih hr
private theorem list_mem_dropLast_of_ne_getLast {α : Type} {L : List α} {z : α}
    (hL : L ≠ []) (hz : z ∈ L) (hnz : z ≠ L.getLast hL) : z ∈ L.dropLast := by
  induction L with
  | nil => exact absurd rfl hL
  | cons y ys ihy =>
      cases ys with
      | nil =>
          simp only [List.mem_singleton] at hz
          simp only [List.getLast_singleton] at hnz
          exact absurd hz hnz
      | cons y2 ys2 =>
          rw [List.dropLast_cons_of_ne_nil (by simp)]
          simp only [List.mem_cons] at hz ⊢
          rcases hz with rfl | hys
          · exact Or.inl rfl
          · exact Or.inr (ihy (by simp) (List.mem_cons.mpr hys) (by simpa using hnz))
private theorem isWalk_not_mem_to_sub {n E : Nat} (G : FinGraph n E) {F₁ F₂ : Fin E → Bool}
    {a b : Fin n} {w : List (Fin E)}
    (hw : isWalk G F₁ a b w) (h : ∀ e ∈ w, F₂ e = true) :
    isWalk G F₂ a b w := by
  induction w generalizing a with
  | nil => exact hw
  | cons e rest ih =>
      rcases hw with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
      · exact ⟨h e (by simp), Or.inl ⟨hu, ih hr (fun e' he' => h e' (by simp [he']))⟩⟩
      · exact ⟨h e (by simp), Or.inr ⟨hv, ih hr (fun e' he' => h e' (by simp [he']))⟩⟩
private theorem isSimpleWalk_edge_not_mem_tail {n E : Nat} (G : FinGraph n E) {F : Fin E → Bool}
    {a b : Fin n} {e : Fin E} {rest : List (Fin E)}
    (hsw : isSimpleWalk G F a b (e :: rest)) : e ∉ rest := by
  intro hmem
  rcases hsw with ⟨hw, hnd⟩
  rcases hw with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
  · simp only [walkVerts, edgeOther_uEp G e hu, List.nodup_cons] at hnd
    have hmem_v : ∀ {x y : Fin n} {w : List (Fin E)},
        isWalk G F x y w → e ∈ w → uEp G e ∈ walkVerts G x w := by
      intro x y w hwk hew
      induction w generalizing x with
      | nil => cases hew
      | cons e' r' ih' =>
          simp only [List.mem_cons] at hew
          rcases hwk with ⟨_, ⟨hu', hr'⟩ | ⟨hv', hr'⟩⟩
          · rcases hew with rfl | hmr
            · rw [← hu']; exact walkVerts_head G _ _
            · simp only [walkVerts, edgeOther_uEp G e' hu']
              exact List.mem_cons_of_mem _ (ih' hr' hmr)
          · rcases hew with rfl | hmr
            · simp only [walkVerts, edgeOther_vEp G e hv']
              exact List.mem_cons_of_mem _ (walkVerts_head G _ _)
            · simp only [walkVerts, edgeOther_vEp G e' hv']
              exact List.mem_cons_of_mem _ (ih' hr' hmr)
    have hcontra := hmem_v hr hmem
    rw [hu] at hcontra
    exact hnd.1 hcontra
  · simp only [walkVerts, edgeOther_vEp G e hv, List.nodup_cons] at hnd
    have hmem_v : ∀ {x y : Fin n} {w : List (Fin E)},
        isWalk G F x y w → e ∈ w → vEp G e ∈ walkVerts G x w := by
      intro x y w hwk hew
      induction w generalizing x with
      | nil => cases hew
      | cons e' r' ih' =>
          simp only [List.mem_cons] at hew
          rcases hwk with ⟨_, ⟨hu', hr'⟩ | ⟨hv', hr'⟩⟩
          · rcases hew with rfl | hmr
            · simp only [walkVerts, edgeOther_uEp G e hu']
              exact List.mem_cons_of_mem _ (walkVerts_head G _ _)
            · simp only [walkVerts, edgeOther_uEp G e' hu']
              exact List.mem_cons_of_mem _ (ih' hr' hmr)
          · rcases hew with rfl | hmr
            · rw [← hv']; exact walkVerts_head G _ _
            · simp only [walkVerts, edgeOther_vEp G e' hv']
              exact List.mem_cons_of_mem _ (ih' hr' hmr)
    have hcontra := hmem_v hr hmem
    rw [hv] at hcontra
    exact hnd.1 hcontra
private theorem isSimpleWalk_nodup_edges {n E : Nat} (G : FinGraph n E) {F : Fin E → Bool}
    {a b : Fin n} {w : List (Fin E)} (hsw : isSimpleWalk G F a b w) : w.Nodup := by
  induction w generalizing a with
  | nil => simp
  | cons e rest ih =>
      rw [List.nodup_cons]
      refine ⟨isSimpleWalk_edge_not_mem_tail G hsw, ?_⟩
      rcases hsw with ⟨⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩, hnd⟩
      · simp only [walkVerts, edgeOther_uEp G e hu, List.nodup_cons] at hnd
        exact ih ⟨hr, hnd.2⟩
      · simp only [walkVerts, edgeOther_vEp G e hv, List.nodup_cons] at hnd
        exact ih ⟨hr, hnd.2⟩
private theorem isSimpleWalk_split_edge {n E : Nat} (G : FinGraph n E) {F : Fin E → Bool}
    {a b : Fin n} {w : List (Fin E)} {e₀ : Fin E}
    (hsw : isSimpleWalk G F a b w) (hmem : e₀ ∈ w) :
    ∃ l r, w = l ++ e₀ :: r ∧ e₀ ∉ l ∧ e₀ ∉ r ∧
      ((isSimpleWalk G (Fminus F e₀) a (uEp G e₀) l ∧ isSimpleWalk G (Fminus F e₀) (vEp G e₀) b r) ∨
       (isSimpleWalk G (Fminus F e₀) a (vEp G e₀) l ∧ isSimpleWalk G (Fminus F e₀) (uEp G e₀) b r)) := by
  induction w generalizing a with
  | nil => cases hmem
  | cons e rest ih =>
      have hnd_e := isSimpleWalk_nodup_edges G hsw
      rw [List.nodup_cons] at hnd_e
      rcases hsw with ⟨⟨hFe, hdir⟩, hnd⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with heq_e | hrest
      · subst heq_e
        rcases hdir with ⟨hu, hr⟩ | ⟨hv, hr⟩
        · simp only [walkVerts, edgeOther_uEp G e₀ hu, List.nodup_cons] at hnd
          have hr' : isWalk G (Fminus F e₀) (vEp G e₀) b rest :=
            isWalk_not_mem_to_sub G hr (fun e' he' => by
              have hFe' : F e' = true := isWalk_mem_F G hr he'
              have hne : e' ≠ e₀ := fun h => hnd_e.1 (h ▸ he')
              simp [Fminus, hFe', hne])
          refine ⟨[], rest, rfl, by simp, hnd_e.1, Or.inl ⟨⟨hu.symm, by simp [walkVerts]⟩, ⟨hr', hnd.2⟩⟩⟩
        · simp only [walkVerts, edgeOther_vEp G e₀ hv, List.nodup_cons] at hnd
          have hr' : isWalk G (Fminus F e₀) (uEp G e₀) b rest :=
            isWalk_not_mem_to_sub G hr (fun e' he' => by
              have hFe' : F e' = true := isWalk_mem_F G hr he'
              have hne : e' ≠ e₀ := fun h => hnd_e.1 (h ▸ he')
              simp [Fminus, hFe', hne])
          refine ⟨[], rest, rfl, by simp, hnd_e.1, Or.inr ⟨⟨hv.symm, by simp [walkVerts]⟩, ⟨hr', hnd.2⟩⟩⟩
      · have hne : e ≠ e₀ := fun h => hnd_e.1 (h ▸ hrest)
        have hFe_minus : Fminus F e₀ e = true := by simp [Fminus, hFe, hne]
        rcases hdir with ⟨hu, hr⟩ | ⟨hv, hr⟩
        · simp only [walkVerts, edgeOther_uEp G e hu, List.nodup_cons] at hnd
          obtain ⟨l, r, heq, hnl, hnr, hlr⟩ := ih ⟨hr, hnd.2⟩ hrest
          have hndl : (walkVerts G a (e :: l)).Nodup := by
            simp only [walkVerts, edgeOther_uEp G e hu, List.nodup_cons]
            have ha_notin : a ∉ walkVerts G (vEp G e) l := by
              intro hm
              apply hnd.1
              rw [heq]
              rcases hlr with ⟨⟨hlw, _⟩, _⟩ | ⟨⟨hlw, _⟩, _⟩
              · rw [walkVerts_append G (Fminus F e₀) hlw]
                by_cases hlast : a = uEp G e₀
                · rw [hlast]; exact List.mem_append_right _ (walkVerts_head G _ _)
                · exact List.mem_append_left _
                    (list_mem_dropLast_of_ne_getLast (walkVerts_ne_nil G (vEp G e) l) hm
                      (by rw [walkVerts_getLast G hlw]; exact hlast))
              · rw [walkVerts_append G (Fminus F e₀) hlw]
                by_cases hlast : a = vEp G e₀
                · rw [hlast]; exact List.mem_append_right _ (walkVerts_head G _ _)
                · exact List.mem_append_left _
                    (list_mem_dropLast_of_ne_getLast (walkVerts_ne_nil G (vEp G e) l) hm
                      (by rw [walkVerts_getLast G hlw]; exact hlast))
            rcases hlr with ⟨⟨_, hnd_l⟩, _⟩ | ⟨⟨_, hnd_l⟩, _⟩
            · exact ⟨ha_notin, hnd_l⟩
            · exact ⟨ha_notin, hnd_l⟩
          refine ⟨e :: l, r, by rw [heq]; rfl, by simp [hne.symm, hnl], hnr, ?_⟩
          rcases hlr with ⟨⟨hlw, _⟩, hrsw⟩ | ⟨⟨hlw, _⟩, hrsw⟩
          · exact Or.inl ⟨⟨⟨hFe_minus, Or.inl ⟨hu, hlw⟩⟩, hndl⟩, hrsw⟩
          · exact Or.inr ⟨⟨⟨hFe_minus, Or.inl ⟨hu, hlw⟩⟩, hndl⟩, hrsw⟩
        · simp only [walkVerts, edgeOther_vEp G e hv, List.nodup_cons] at hnd
          obtain ⟨l, r, heq, hnl, hnr, hlr⟩ := ih ⟨hr, hnd.2⟩ hrest
          have hndl : (walkVerts G a (e :: l)).Nodup := by
            simp only [walkVerts, edgeOther_vEp G e hv, List.nodup_cons]
            have ha_notin : a ∉ walkVerts G (uEp G e) l := by
              intro hm
              apply hnd.1
              rw [heq]
              rcases hlr with ⟨⟨hlw, _⟩, _⟩ | ⟨⟨hlw, _⟩, _⟩
              · rw [walkVerts_append G (Fminus F e₀) hlw]
                by_cases hlast : a = uEp G e₀
                · rw [hlast]; exact List.mem_append_right _ (walkVerts_head G _ _)
                · exact List.mem_append_left _
                    (list_mem_dropLast_of_ne_getLast (walkVerts_ne_nil G (uEp G e) l) hm
                      (by rw [walkVerts_getLast G hlw]; exact hlast))
              · rw [walkVerts_append G (Fminus F e₀) hlw]
                by_cases hlast : a = vEp G e₀
                · rw [hlast]; exact List.mem_append_right _ (walkVerts_head G _ _)
                · exact List.mem_append_left _
                    (list_mem_dropLast_of_ne_getLast (walkVerts_ne_nil G (uEp G e) l) hm
                      (by rw [walkVerts_getLast G hlw]; exact hlast))
            rcases hlr with ⟨⟨_, hnd_l⟩, _⟩ | ⟨⟨_, hnd_l⟩, _⟩
            · exact ⟨ha_notin, hnd_l⟩
            · exact ⟨ha_notin, hnd_l⟩
          refine ⟨e :: l, r, by rw [heq]; rfl, by simp [hne.symm, hnl], hnr, ?_⟩
          rcases hlr with ⟨⟨hlw, _⟩, hrsw⟩ | ⟨⟨hlw, _⟩, hrsw⟩
          · exact Or.inl ⟨⟨⟨hFe_minus, Or.inr ⟨hv, hlw⟩⟩, hndl⟩, hrsw⟩
          · exact Or.inr ⟨⟨⟨hFe_minus, Or.inr ⟨hv, hlw⟩⟩, hndl⟩, hrsw⟩
private theorem addEdge_acyclic {n E : Nat} (G : FinGraph n E) {F : Fin E → Bool} {e₀ : Fin E}
    (hacyc : isAcyclic G F)
    (hdisc : reachIn G F (uEp G e₀) (vEp G e₀) = false) :
    isAcyclic G (addEdge F e₀) := by
  have hno_walk : ¬ ∃ w, isWalk G F (uEp G e₀) (vEp G e₀) w := by
    intro h
    have ht := (reachIn_iff_isWalk G F (uEp G e₀) (vEp G e₀)).mpr h
    rw [hdisc] at ht; cases ht
  have hsub_minus : ∀ e, Fminus (addEdge F e₀) e₀ e = true → F e = true := by
    intro e he
    simp only [Fminus, addEdge, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at he
    rcases he with ⟨hFe | rfl, hne⟩
    · exact hFe
    · exact absurd rfl hne
  have hwalk_to_F : ∀ {x y : Fin n} {w : List (Fin E)},
      isWalk G (Fminus (addEdge F e₀) e₀) x y w → isWalk G F x y w :=
    fun hw => isWalk_mono G hsub_minus hw
  have hsw_to_F : ∀ {x y : Fin n} {w : List (Fin E)},
      isSimpleWalk G (Fminus (addEdge F e₀) e₀) x y w → isSimpleWalk G F x y w :=
    fun ⟨hw, hnd⟩ => ⟨hwalk_to_F hw, hnd⟩
  have hnot_mem_to_F : ∀ {x y : Fin n} {w : List (Fin E)},
      isWalk G (addEdge F e₀) x y w → e₀ ∉ w → isWalk G F x y w := by
    intro x y w hw hnm
    induction w generalizing x with
    | nil => exact hw
    | cons e r ih =>
        have hne : e ≠ e₀ := fun h => hnm (by simp [h])
        have hnm' : e₀ ∉ r := fun h => hnm (by simp [h])
        rcases hw with ⟨he, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
        · simp only [addEdge, Bool.or_eq_true, beq_iff_eq] at he
          have hFe : F e = true := he.resolve_right hne
          exact ⟨hFe, Or.inl ⟨hu, ih hr hnm'⟩⟩
        · simp only [addEdge, Bool.or_eq_true, beq_iff_eq] at he
          have hFe : F e = true := he.resolve_right hne
          exact ⟨hFe, Or.inr ⟨hv, ih hr hnm'⟩⟩
  intro x y p₁ p₂ hp₁ hp₂
  by_cases hm1 : e₀ ∈ p₁ <;> by_cases hm2 : e₀ ∈ p₂
  · obtain ⟨l₁, r₁, heq₁, _, _, hlr₁⟩ := isSimpleWalk_split_edge G hp₁ hm1
    obtain ⟨l₂, r₂, heq₂, _, _, hlr₂⟩ := isSimpleWalk_split_edge G hp₂ hm2
    rcases hlr₁ with ⟨hl₁, hr₁⟩ | ⟨hl₁, hr₁⟩ <;> rcases hlr₂ with ⟨hl₂, hr₂⟩ | ⟨hl₂, hr₂⟩
    · have hle := hacyc _ _ _ _ (hsw_to_F hl₁) (hsw_to_F hl₂)
      have hre := hacyc _ _ _ _ (hsw_to_F hr₁) (hsw_to_F hr₂)
      rw [heq₁, heq₂, hle, hre]
    · exfalso; apply hno_walk
      exact ⟨l₁.reverse ++ l₂, isWalk_append G F (isWalk_reverse G F (hwalk_to_F hl₁.1)) (hwalk_to_F hl₂.1)⟩
    · exfalso; apply hno_walk
      exact ⟨l₂.reverse ++ l₁, isWalk_append G F (isWalk_reverse G F (hwalk_to_F hl₂.1)) (hwalk_to_F hl₁.1)⟩
    · have hle := hacyc _ _ _ _ (hsw_to_F hl₁) (hsw_to_F hl₂)
      have hre := hacyc _ _ _ _ (hsw_to_F hr₁) (hsw_to_F hr₂)
      rw [heq₁, heq₂, hle, hre]
  · exfalso; apply hno_walk
    obtain ⟨l₁, r₁, _, _, _, hlr₁⟩ := isSimpleWalk_split_edge G hp₁ hm1
    have hp₂F : isWalk G F x y p₂ := hnot_mem_to_F hp₂.1 hm2
    rcases hlr₁ with ⟨hl₁, hr₁⟩ | ⟨hl₁, hr₁⟩
    · exact ⟨l₁.reverse ++ p₂ ++ r₁.reverse,
        isWalk_append G F (isWalk_append G F (isWalk_reverse G F (hwalk_to_F hl₁.1)) hp₂F)
          (isWalk_reverse G F (hwalk_to_F hr₁.1))⟩
    · exact ⟨r₁ ++ p₂.reverse ++ l₁,
        isWalk_append G F (isWalk_append G F (hwalk_to_F hr₁.1) (isWalk_reverse G F hp₂F))
          (hwalk_to_F hl₁.1)⟩
  · exfalso; apply hno_walk
    obtain ⟨l₂, r₂, _, _, _, hlr₂⟩ := isSimpleWalk_split_edge G hp₂ hm2
    have hp₁F : isWalk G F x y p₁ := hnot_mem_to_F hp₁.1 hm1
    rcases hlr₂ with ⟨hl₂, hr₂⟩ | ⟨hl₂, hr₂⟩
    · exact ⟨l₂.reverse ++ p₁ ++ r₂.reverse,
        isWalk_append G F (isWalk_append G F (isWalk_reverse G F (hwalk_to_F hl₂.1)) hp₁F)
          (isWalk_reverse G F (hwalk_to_F hr₂.1))⟩
    · exact ⟨r₂ ++ p₁.reverse ++ l₂,
        isWalk_append G F (isWalk_append G F (hwalk_to_F hr₂.1) (isWalk_reverse G F hp₁F))
          (hwalk_to_F hl₂.1)⟩
  · exact hacyc x y p₁ p₂ ⟨hnot_mem_to_F hp₁.1 hm1, hp₁.2⟩ ⟨hnot_mem_to_F hp₂.1 hm2, hp₂.2⟩
def extendForestStep {n E : Nat} (G : FinGraph n E) (full : Fin E → Bool)
    (F : Fin E → Bool) (e : Fin E) : Fin E → Bool :=
  if full e && !reachIn G F (uEp G e) (vEp G e) then addEdge F e else F
def extendForest {n E : Nat} (G : FinGraph n E) (full : Fin E → Bool)
    (F : Fin E → Bool) : Fin E → Bool :=
  (List.finRange E).foldl (extendForestStep G full) F
private theorem extendForestStep_mono {n E : Nat} (G : FinGraph n E) (full F : Fin E → Bool) (e₀ e : Fin E)
    (h : F e = true) : extendForestStep G full F e₀ e = true := by
  unfold extendForestStep
  split
  · simp [addEdge, h]
  · exact h
private theorem extendForest_foldl_mono {n E : Nat} (G : FinGraph n E) (full : Fin E → Bool)
    (l : List (Fin E)) (F : Fin E → Bool) (e : Fin E) (h : F e = true) :
    l.foldl (extendForestStep G full) F e = true := by
  induction l generalizing F with
  | nil => exact h
  | cons a t ih => exact ih _ (extendForestStep_mono G full F a e h)
private theorem extendForest_mono {n E : Nat} (G : FinGraph n E) (full F : Fin E → Bool) (e : Fin E)
    (h : F e = true) : extendForest G full F e = true :=
  extendForest_foldl_mono G full (List.finRange E) F e h
private theorem extendForest_sub {n E : Nat} (G : FinGraph n E) (full F : Fin E → Bool)
    (hF : ∀ e, F e = true → full e = true) :
    ∀ e, extendForest G full F e = true → full e = true := by
  suffices hgen : ∀ (l : List (Fin E)) (F : Fin E → Bool),
      (∀ e, F e = true → full e = true) →
      ∀ e, l.foldl (extendForestStep G full) F e = true → full e = true from
    hgen (List.finRange E) F hF
  intro l
  induction l with
  | nil => exact fun _ hF => hF
  | cons a t ih =>
      intro F hF'
      apply ih
      intro e he
      unfold extendForestStep at he
      split at he
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        simp only [addEdge, Bool.or_eq_true, beq_iff_eq] at he
        rcases he with hFe | rfl
        · exact hF' e hFe
        · exact hcond.1
      · exact hF' e he
private theorem extendForest_acyclic {n E : Nat} (G : FinGraph n E) (full F : Fin E → Bool)
    (hacyc : isAcyclic G F) : isAcyclic G (extendForest G full F) := by
  suffices hgen : ∀ (l : List (Fin E)) (F : Fin E → Bool),
      isAcyclic G F → isAcyclic G (l.foldl (extendForestStep G full) F) from
    hgen (List.finRange E) F hacyc
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons a t ih =>
      intro F hF
      apply ih
      unfold extendForestStep
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact addEdge_acyclic G hF hcond.2
      · exact hF
private theorem extendForest_covers_full {n E : Nat} (G : FinGraph n E) (full F : Fin E → Bool)
    (e : Fin E) (he : full e = true) :
    reachIn G (extendForest G full F) (uEp G e) (vEp G e) = true := by
  suffices hgen : ∀ (l : List (Fin E)) (F : Fin E → Bool),
      e ∈ l → reachIn G (l.foldl (extendForestStep G full) F) (uEp G e) (vEp G e) = true from
    hgen (List.finRange E) F (List.mem_finRange e)
  intro l
  induction l with
  | nil => intro _ hm; cases hm
  | cons a t ih =>
      intro F hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | ht
      · have hreach_step : reachIn G (extendForestStep G full F e) (uEp G e) (vEp G e) = true := by
          unfold extendForestStep
          cases hr : reachIn G F (uEp G e) (vEp G e)
          · simp only [he, Bool.not_false, Bool.and_self, ↓reduceIte]
            exact reachIn_edge G (by simp [addEdge])
          · simp [he, hr]
        exact reachIn_mono G (fun e' he' => extendForest_foldl_mono G full t _ e' he') hreach_step
      · exact ih _ ht
private theorem extendForest_eq_of_covered {n E : Nat} (G : FinGraph n E) (full F : Fin E → Bool)
    (hcov : ∀ e, full e = true → reachIn G F (uEp G e) (vEp G e) = true) :
    extendForest G full F = F := by
  suffices hgen : ∀ (l : List (Fin E)), l.foldl (extendForestStep G full) F = F from
    hgen (List.finRange E)
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.foldl]
      have hstep : extendForestStep G full F a = F := by
        unfold extendForestStep
        cases hfa : full a
        · simp
        · simp [hcov a hfa]
      rw [hstep]
      exact ih
structure UFState (E : Nat) where
  g : Fin E → Nat
  F : Fin E → Bool
/-- Syndrome-only active cluster test (depends strictly on `(G, B, σ, st)`). -/
def ufStateActive {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (σ : Fin n → Bool)
    (st : UFState E) (v : Fin n) : Bool :=
  (List.finRange n).all (fun w => !reachIn G st.F v w || !B w) &&
  (cardV (fun w => reachIn G st.F v w && σ w) % 2 == 1)
def ufStateDeltaG {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (σ : Fin n → Bool)
    (st : UFState E) (e : Fin E) : Nat :=
  if reachIn G st.F (uEp G e) (vEp G e) then 0
  else (if ufStateActive G B σ st (uEp G e) then 1 else 0) +
       (if ufStateActive G B σ st (vEp G e) then 1 else 0)
def ufStateStep {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (σ : Fin n → Bool)
    (st : UFState E) : UFState E :=
  let g' : Fin E → Nat := fun e => min 2 (st.g e + ufStateDeltaG G B σ st e)
  { g := g', F := extendForest G (fun e => g' e == 2) st.F }
/-- Syndrome-only Union-Find growth iterator: zero access to the underlying error `N`. -/
def ufRunState {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (σ : Fin n → Bool) :
    Nat → UFState E
  | 0 => { g := fun _ => 0, F := fun _ => false }
  | t + 1 => ufStateStep G B σ (ufRunState G B σ t)
private theorem ufRunState_g_le_2 {n E : Nat} (G : FinGraph n E) (B σ : Fin n → Bool)
    (t : Nat) (e : Fin E) : (ufRunState G B σ t).g e ≤ 2 := by
  cases t with
  | zero => simp [ufRunState]
  | succ t' => simp [ufRunState, ufStateStep, Nat.min_le_left]
private theorem ufRunState_g_mono {n E : Nat} (G : FinGraph n E) (B σ : Fin n → Bool)
    (t : Nat) (e : Fin E) : (ufRunState G B σ t).g e ≤ (ufRunState G B σ (t + 1)).g e := by
  have hle := ufRunState_g_le_2 G B σ t e
  simp only [ufRunState, ufStateStep]
  omega
private theorem ufRunState_F_mono {n E : Nat} (G : FinGraph n E) (B σ : Fin n → Bool)
    (t : Nat) (e : Fin E) (h : (ufRunState G B σ t).F e = true) :
    (ufRunState G B σ (t + 1)).F e = true :=
  extendForest_mono G _ _ e h
private theorem ufRunState_F_full {n E : Nat} (G : FinGraph n E) (B σ : Fin n → Bool) :
    ∀ t e, (ufRunState G B σ t).F e = true → (ufRunState G B σ t).g e = 2
  | 0, _, h => by simp [ufRunState] at h
  | t + 1, e, h => by
      have hsub := extendForest_sub G (fun e' => (ufRunState G B σ (t + 1)).g e' == 2)
        (ufRunState G B σ t).F
        (fun e' he' => by
          have hg2 := ufRunState_F_full G B σ t e' he'
          have hmono := ufRunState_g_mono G B σ t e'
          have hle2 := ufRunState_g_le_2 G B σ (t + 1) e'
          have : (ufRunState G B σ (t + 1)).g e' = 2 := by omega
          simp [this])
      exact beq_iff_eq.mp (hsub e h)
private theorem ufRunState_full_merged {n E : Nat} (G : FinGraph n E) (B σ : Fin n → Bool) :
    ∀ t e, (ufRunState G B σ t).g e = 2 →
      reachIn G (ufRunState G B σ t).F (uEp G e) (vEp G e) = true
  | 0, _, h => by simp [ufRunState] at h
  | t + 1, e, h =>
      extendForest_covers_full G (fun e' => (ufRunState G B σ (t + 1)).g e' == 2)
        (ufRunState G B σ t).F e (by simp [h])
private theorem ufRunState_acyclic {n E : Nat} (G : FinGraph n E) (B σ : Fin n → Bool) :
    ∀ t, isAcyclic G (ufRunState G B σ t).F
  | 0 => by
      intro x y p₁ p₂ hp₁ hp₂
      cases p₁ with
      | nil =>
          cases p₂ with
          | nil => rfl
          | cons e _ => exact absurd hp₂.1.1 (by simp [ufRunState])
      | cons e _ => exact absurd hp₁.1.1 (by simp [ufRunState])
  | t + 1 => extendForest_acyclic G _ _ (ufRunState_acyclic G B σ t)
private theorem ufStateActive_comp_eq {n E : Nat} (G : FinGraph n E) (B σ : Fin n → Bool)
    (st : UFState E) {u v : Fin n} (h : reachIn G st.F u v = true) :
    ufStateActive G B σ st u = ufStateActive G B σ st v := by
  have heq : ∀ w, reachIn G st.F u w = reachIn G st.F v w := by
    intro w
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun huw => reachIn_trans G st.F (by rw [reachIn_symm]; exact h) huw,
           fun hvw => reachIn_trans G st.F h hvw⟩
  unfold ufStateActive cardV
  congr 1
  · congr 1; funext w; rw [heq w]
  · congr 1; congr 1; congr 1; funext w; rw [heq w]
def totalG {E : Nat} (st : UFState E) : Nat :=
  (List.finRange E).foldl (fun acc e => acc + st.g e) 0
private theorem totalG_le_2E {n E : Nat} (G : FinGraph n E) (B σ : Fin n → Bool) (t : Nat) :
    totalG (ufRunState G B σ t) ≤ 2 * E := by
  unfold totalG
  have hle := foldl_add_le (List.finRange E) (fun e => (ufRunState G B σ t).g e) (fun _ => 2)
    (fun e _ => ufRunState_g_le_2 G B σ t e)
  have hconst : ∀ (l : List (Fin E)), l.foldl (fun acc _ => acc + 2) 0 = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ t' ih => rw [foldl_add_cons, ih, List.length_cons]; omega
  rw [hconst, List.length_finRange] at hle
  exact hle
private theorem foldl_add_lt_of_le_and_exists_lt {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, f x ≤ g x) (hlt : ∃ x ∈ l, f x < g x) :
    l.foldl (fun acc x => acc + f x) 0 < l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => obtain ⟨_, hm, _⟩ := hlt; cases hm
  | cons a t ih =>
      rw [foldl_add_cons, foldl_add_cons]
      have ha := hle a (by simp)
      obtain ⟨x, hx, hfx⟩ := hlt
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxt
      · have ht := foldl_add_le t f g (fun y hy => hle y (by simp [hy]))
        omega
      · have ht := ih (fun y hy => hle y (by simp [hy])) ⟨x, hxt, hfx⟩
        omega
/-- **Halting Theorem**: For any error `N`, `ufRunState G B (syndrome G B N)` has zero active
    clusters by step `T = 2 * E + 1`. -/
theorem ufRunState_halts {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (N : Fin E → Bool) :
    ∀ v, ufStateActive G B (syndrome G B N) (ufRunState G B (syndrome G B N) (2 * E + 1)) v = false := by
  let σ := syndrome G B N
  have hstep_idle : ∀ t,
      (∀ v, ufStateActive G B σ (ufRunState G B σ t) v = false) →
      ufRunState G B σ (t + 1) = ufRunState G B σ t := by
    intro t hidle
    have hdg0 : ∀ e, ufStateDeltaG G B σ (ufRunState G B σ t) e = 0 := by
      intro e; unfold ufStateDeltaG; split <;> simp [hidle]
    have hg_eq : (fun e => min 2 ((ufRunState G B σ t).g e + ufStateDeltaG G B σ (ufRunState G B σ t) e))
        = (ufRunState G B σ t).g := by
      funext e; rw [hdg0 e, Nat.add_zero]
      exact Nat.min_eq_right (ufRunState_g_le_2 G B σ t e)
    change { g := _, F := extendForest G _ (ufRunState G B σ t).F } = ufRunState G B σ t
    cases hst : ufRunState G B σ t with
    | mk g₀ F₀ =>
        simp only [hst] at hg_eq ⊢
        have hF_eq : extendForest G (fun e => (fun e => min 2 (g₀ e + ufStateDeltaG G B σ { g := g₀, F := F₀ } e)) e == 2) F₀ = F₀ := by
          rw [hg_eq]
          apply extendForest_eq_of_covered
          intro e he
          have hfm := ufRunState_full_merged G B σ t e
          rw [hst] at hfm
          exact hfm (beq_iff_eq.mp he)
        simp [hg_eq, hF_eq]
  have hstep_progress : ∀ t,
      (∃ v, ufStateActive G B σ (ufRunState G B σ t) v = true) →
      totalG (ufRunState G B σ t) + 1 ≤ totalG (ufRunState G B σ (t + 1)) := by
    intro t ⟨v, hv⟩
    unfold ufStateActive at hv
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hv
    let U : Fin n → Bool := fun w => reachIn G (ufRunState G B σ t).F v w
    have hint : ∀ w, U w = true → B w = false := by
      intro w hw
      have hall := hv.1 w (List.mem_finRange w)
      rcases hall with hfalse | hB
      · change reachIn G (ufRunState G B σ t).F v w = true at hw
        rw [hw] at hfalse; cases hfalse
      · exact hB
    obtain ⟨e, _, hcross⟩ := handshaking_mod2 G B N U hint hv.2
    have hnot_reach : reachIn G (ufRunState G B σ t).F (uEp G e) (vEp G e) = false := by
      cases hr : reachIn G (ufRunState G B σ t).F (uEp G e) (vEp G e)
      · rfl
      · rcases hcross with ⟨hu, hv_f⟩ | ⟨hu_f, hv_t⟩
        · have h1 := reachIn_trans G (ufRunState G B σ t).F hu hr
          change reachIn G (ufRunState G B σ t).F v (vEp G e) = false at hv_f
          rw [h1] at hv_f; cases hv_f
        · have h1 := reachIn_trans G (ufRunState G B σ t).F hv_t (by rw [reachIn_symm]; exact hr)
          change reachIn G (ufRunState G B σ t).F v (uEp G e) = false at hu_f
          rw [h1] at hu_f; cases hu_f
    have hg_lt2 : (ufRunState G B σ t).g e < 2 := by
      have hle2 := ufRunState_g_le_2 G B σ t e
      have hne2 : (ufRunState G B σ t).g e ≠ 2 := by
        intro hg2
        have hfm := ufRunState_full_merged G B σ t e hg2
        rw [hnot_reach] at hfm; cases hfm
      omega
    have hdg_pos : 1 ≤ ufStateDeltaG G B σ (ufRunState G B σ t) e := by
      unfold ufStateDeltaG
      rw [hnot_reach]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hcross with ⟨hu, _⟩ | ⟨_, hv_t⟩
      · have hact_u : ufStateActive G B σ (ufRunState G B σ t) (uEp G e) = true := by
          rw [← ufStateActive_comp_eq G B σ (ufRunState G B σ t) hu]
          unfold ufStateActive
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
          exact hv
        simp [hact_u]
      · have hact_v : ufStateActive G B σ (ufRunState G B σ t) (vEp G e) = true := by
          rw [← ufStateActive_comp_eq G B σ (ufRunState G B σ t) hv_t]
          unfold ufStateActive
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
          exact hv
        simp [hact_v]
    have hg_inc : (ufRunState G B σ t).g e < (ufRunState G B σ (t + 1)).g e := by
      simp only [ufRunState, ufStateStep]
      omega
    exact foldl_add_lt_of_le_and_exists_lt (List.finRange E)
      (fun e' => (ufRunState G B σ t).g e')
      (fun e' => (ufRunState G B σ (t + 1)).g e')
      (fun e' _ => ufRunState_g_mono G B σ t e')
      ⟨e, List.mem_finRange e, hg_inc⟩
  have hge : ∀ t, (∃ v, ufStateActive G B σ (ufRunState G B σ t) v = true) →
      t ≤ totalG (ufRunState G B σ t) := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t' ih =>
        intro hact_succ
        have hact_prev : ∃ v, ufStateActive G B σ (ufRunState G B σ t') v = true := by
          by_cases hprev : ∃ v, ufStateActive G B σ (ufRunState G B σ t') v = true
          · exact hprev
          · have hidle : ∀ v, ufStateActive G B σ (ufRunState G B σ t') v = false := by
              intro v
              cases hv : ufStateActive G B σ (ufRunState G B σ t') v
              · rfl
              · exact absurd ⟨v, hv⟩ hprev
            rw [hstep_idle t' hidle] at hact_succ
            exact absurd hact_succ hprev
        have h1 := ih hact_prev
        have h2 := hstep_progress t' hact_prev
        omega
  intro v
  cases hv : ufStateActive G B σ (ufRunState G B σ (2 * E + 1)) v
  · rfl
  · exfalso
    have h1 := hge (2 * E + 1) ⟨v, hv⟩
    have h2 := totalG_le_2E G B σ (2 * E + 1)
    omega
/-- Constructive `UFTrace` built directly from the syndrome-only Union-Find execution `ufRunState`. -/
def mkUFTrace {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (N : Fin E → Bool) :
    UFTrace G B N where
  comp t x y := reachIn G (ufRunState G B (syndrome G B N) t).F x y
  comp_zero x y := by
    apply Bool.eq_iff_iff.mpr
    rw [reachIn_iff_isWalk, beq_iff_eq]
    constructor
    · rintro ⟨w, hw⟩
      cases w with
      | nil => exact hw
      | cons e _ => exact absurd hw.1 (by simp [ufRunState])
    · rintro rfl; exact ⟨[], rfl⟩
  comp_refl t x := reachIn_refl G _ x
  comp_symm t x y := reachIn_symm G _ x y
  comp_trans t x y z := reachIn_trans G _
  comp_mono t x y h := reachIn_mono G (ufRunState_F_mono G B (syndrome G B N) t) h
  g t e := (ufRunState G B (syndrome G B N) t).g e
  g_zero _ := rfl
  F t e := (ufRunState G B (syndrome G B N) t).F e
  F_zero _ := rfl
  F_mono t e h := ufRunState_F_mono G B (syndrome G B N) t e h
  F_full t e h := ufRunState_F_full G B (syndrome G B N) t e h
  full_merged t e h := ufRunState_full_merged G B (syndrome G B N) t e h
  F_in_comp t e h := reachIn_edge G h
  T := 2 * E + 1
private theorem mkUFTrace_valid {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (N : Fin E → Bool) :
    ufValidTrace (mkUFTrace G B N) := by
  constructor
  · intro t e; rfl
  · exact ufRunState_halts G B N
private theorem mkUFTrace_forestValid {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (N : Fin E → Bool) :
    ufForestValid (mkUFTrace G B N) :=
  ⟨mkUFTrace_valid G B N,
   fun t x y => reachIn_iff_isWalk G (ufRunState G B (syndrome G B N) t).F x y,
   fun t => ufRunState_acyclic G B (syndrome G B N) t⟩
/-- Canonical root of the `F`-component of `v`: the first boundary vertex in the component if one
    exists, otherwise the first vertex in the component. Strictly syndrome-only / forest-only. -/
def compRoot {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (F : Fin E → Bool) (v : Fin n) :
    Fin n :=
  match (List.finRange n).find? (fun w => reachIn G F v w && B w) with
  | some r => r
  | none =>
      match (List.finRange n).find? (fun w => reachIn G F v w) with
      | some r => r
      | none => v
private theorem compRoot_comp_eq {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (F : Fin E → Bool)
    {u v : Fin n} (h : reachIn G F u v = true) :
    compRoot G B F u = compRoot G B F v := by
  have heq : ∀ w, reachIn G F u w = reachIn G F v w := by
    intro w
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun huw => reachIn_trans G F (by rw [reachIn_symm]; exact h) huw,
           fun hvw => reachIn_trans G F h hvw⟩
  unfold compRoot
  have hf1 : (fun w => reachIn G F u w && B w) = (fun w => reachIn G F v w && B w) := by
    funext w; rw [heq w]
  have hf2 : (fun w => reachIn G F u w) = (fun w => reachIn G F v w) := by
    funext w; rw [heq w]
  rw [hf1, hf2]
  cases hfind : (List.finRange n).find? (fun w => reachIn G F v w && B w) with
  | some r => rfl
  | none =>
      cases hfind2 : (List.finRange n).find? (fun w => reachIn G F v w) with
      | some r => rfl
      | none =>
          exfalso
          have hnone := List.find?_eq_none.mp hfind2 v (List.mem_finRange v)
          simp [reachIn_refl] at hnone
private theorem compRoot_reach {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (F : Fin E → Bool)
    (v : Fin n) : reachIn G F v (compRoot G B F v) = true := by
  unfold compRoot
  cases h1 : (List.finRange n).find? (fun w => reachIn G F v w && B w) with
  | some r =>
      have hp := List.find?_some h1
      simp only [Bool.and_eq_true] at hp
      exact hp.1
  | none =>
      cases h2 : (List.finRange n).find? (fun w => reachIn G F v w) with
      | some r => exact List.find?_some h2
      | none => exact reachIn_refl G F v
private theorem compRoot_boundary_if_any {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (F : Fin E → Bool)
    (v : Fin n) (hB : B (compRoot G B F v) = false) :
    ∀ w, reachIn G F v w = true → B w = false := by
  intro w hw
  unfold compRoot at hB
  cases h1 : (List.finRange n).find? (fun w => reachIn G F v w && B w) with
  | some r =>
      simp only [h1] at hB
      have hp := List.find?_some h1
      simp only [Bool.and_eq_true] at hp
      rw [hp.2] at hB; cases hB
  | none =>
      have hnone := List.find?_eq_none.mp h1 w (List.mem_finRange w)
      cases hBw : B w
      · rfl
      · simp [hw, hBw] at hnone
/-- For an edge `e ∈ F`, `childSubtree G B F e` is the side of `F \ {e}` NOT containing `compRoot`. -/
def childSubtree {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (F : Fin E → Bool)
    (e : Fin E) (w : Fin n) : Bool :=
  if reachIn G (Fminus F e) (uEp G e) (compRoot G B F (uEp G e))
  then reachIn G (Fminus F e) (vEp G e) w
  else reachIn G (Fminus F e) (uEp G e) w
/-- **Constructive Syndrome-Only Peeling Decoder** on forest `F`:
    Includes edge `e ∈ F` iff the `σ`-parity of its child subtree is odd. -/
def ufPeelEdge {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (F : Fin E → Bool)
    (σ : Fin n → Bool) (e : Fin E) : Bool :=
  F e && (cardV (fun w => childSubtree G B F e w && σ w) % 2 == 1)
/-- **Full Constructive Syndrome-Only Union-Find Decoder** (growth + peeling). -/
def ufDecode {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (σ : Fin n → Bool) :
    Fin E → Bool :=
  ufPeelEdge G B (ufRunState G B σ (2 * E + 1)).F σ
private theorem ufPeelEdge_in_F {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (F : Fin E → Bool)
    (σ : Fin n → Bool) (e : Fin E) (h : ufPeelEdge G B F σ e = true) : F e = true := by
  unfold ufPeelEdge at h
  simp only [Bool.and_eq_true] at h
  exact h.1
private theorem acyclic_Fminus_sep {n E : Nat} (G : FinGraph n E) {F : Fin E → Bool}
    (hacyc : isAcyclic G F) {e : Fin E} (hFe : F e = true) :
    reachIn G (Fminus F e) (uEp G e) (vEp G e) = false := by
  cases hr : reachIn G (Fminus F e) (uEp G e) (vEp G e)
  · rfl
  · exfalso
    obtain ⟨w, hw⟩ := (reachIn_iff_isWalk G (Fminus F e) (uEp G e) (vEp G e)).mp hr
    obtain ⟨p, hp, _, _, _⟩ := exists_simpleWalk_of_walk G (Fminus F e) hw
    have hpF : isSimpleWalk G F (uEp G e) (vEp G e) p :=
      ⟨isWalk_mono G (fun e' he' => (Bool.and_eq_true _ _ |>.mp he').1) hp.1, hp.2⟩
    have heF : isSimpleWalk G F (uEp G e) (vEp G e) [e] :=
      ⟨⟨hFe, Or.inl ⟨rfl, rfl⟩⟩, by
        simp [walkVerts, edgeOther_uEp G e rfl]; exact G.ep_ne e⟩
    have heq := hacyc _ _ _ _ hpF heF
    rw [heq] at hp
    have hmem := hp.1.1
    simp [Fminus] at hmem
private theorem acyclic_Fminus_partition {n E : Nat} (G : FinGraph n E) {F : Fin E → Bool}
    (hacyc : isAcyclic G F) {e : Fin E} (hFe : F e = true) {w : Fin n}
    (hw : reachIn G F (uEp G e) w = true) :
    (reachIn G (Fminus F e) (uEp G e) w = true ∧ reachIn G (Fminus F e) (vEp G e) w = false) ∨
    (reachIn G (Fminus F e) (uEp G e) w = false ∧ reachIn G (Fminus F e) (vEp G e) w = true) := by
  have hdisj : ¬ (reachIn G (Fminus F e) (uEp G e) w = true ∧
                  reachIn G (Fminus F e) (vEp G e) w = true) := by
    rintro ⟨hu, hv⟩
    have huv := reachIn_trans G (Fminus F e) hu (by rw [reachIn_symm]; exact hv)
    rw [acyclic_Fminus_sep G hacyc hFe] at huv; cases huv
  obtain ⟨wk, hwk⟩ := (reachIn_iff_isWalk G F (uEp G e) w).mp hw
  obtain ⟨p, hp, _, _, _⟩ := exists_simpleWalk_of_walk G F hwk
  by_cases hmem : e ∈ p
  · obtain ⟨_, r, _, _, _, hlr⟩ := isSimpleWalk_split_edge G hp hmem
    rcases hlr with ⟨_, hr⟩ | ⟨hl, _⟩
    · have hv : reachIn G (Fminus F e) (vEp G e) w = true :=
        (reachIn_iff_isWalk G (Fminus F e) (vEp G e) w).mpr ⟨r, hr.1⟩
      have hu : reachIn G (Fminus F e) (uEp G e) w = false := by
        cases h : reachIn G (Fminus F e) (uEp G e) w
        · rfl
        · exact absurd ⟨h, hv⟩ hdisj
      exact Or.inr ⟨hu, hv⟩
    · exfalso
      have hsep := acyclic_Fminus_sep G hacyc hFe
      have hu := (reachIn_iff_isWalk G (Fminus F e) (uEp G e) (vEp G e)).mpr ⟨_, hl.1⟩
      rw [hsep] at hu; cases hu
  · have hu : reachIn G (Fminus F e) (uEp G e) w = true := by
      apply (reachIn_iff_isWalk G (Fminus F e) (uEp G e) w).mpr
      refine ⟨p, isWalk_not_mem_to_sub G hp.1 (fun e' he' => ?_)⟩
      have hne : e' ≠ e := fun heq => hmem (heq ▸ he')
      have hFe' : F e' = true := isWalk_mem_F G hp.1 he'
      simp [Fminus, hFe', hne]
    have hv : reachIn G (Fminus F e) (vEp G e) w = false := by
      cases h : reachIn G (Fminus F e) (vEp G e) w
      · rfl
      · exact absurd ⟨hu, h⟩ hdisj
    exact Or.inl ⟨hu, hv⟩
/-- Branch of `v` along an incident edge `e ∈ F`: vertices reachable from `edgeOther G e v` in `F \ {e}`. -/
def branchSet {n E : Nat} (G : FinGraph n E) (F : Fin E → Bool) (v : Fin n) (e : Fin E)
    (w : Fin n) : Bool :=
  reachIn G (Fminus F e) (edgeOther G e v) w
private theorem branchSet_not_self {n E : Nat} (G : FinGraph n E) {F : Fin E → Bool}
    (hacyc : isAcyclic G F) {v : Fin n} {e : Fin E} (hFe : F e = true)
    (hinc : uEp G e = v ∨ vEp G e = v) :
    branchSet G F v e v = false := by
  unfold branchSet
  rcases hinc with hu | hv
  · rw [edgeOther_uEp G e hu, reachIn_symm, ← hu]
    exact acyclic_Fminus_sep G hacyc hFe
  · rw [edgeOther_vEp G e hv, ← hv]
    exact acyclic_Fminus_sep G hacyc hFe
private theorem branchSet_in_comp {n E : Nat} (G : FinGraph n E) {F : Fin E → Bool}
    {v : Fin n} {e : Fin E} (hFe : F e = true)
    (hinc : uEp G e = v ∨ vEp G e = v) {w : Fin n}
    (hb : branchSet G F v e w = true) : reachIn G F v w = true := by
  have hvo : reachIn G F v (edgeOther G e v) = true := by
    rcases hinc with hu | hv
    · rw [edgeOther_uEp G e hu, ← hu]; exact reachIn_edge G hFe
    · rw [edgeOther_vEp G e hv, ← hv, reachIn_symm]; exact reachIn_edge G hFe
  have how : reachIn G F (edgeOther G e v) w = true :=
    reachIn_mono G (fun e' he' => (Bool.and_eq_true _ _ |>.mp he').1) hb
  exact reachIn_trans G F hvo how
private theorem branchSet_iff_first_edge {n E : Nat} (G : FinGraph n E) {F : Fin E → Bool}
    (hacyc : isAcyclic G F) {v w : Fin n} {e : Fin E} (hFe : F e = true)
    (hinc : uEp G e = v ∨ vEp G e = v) :
    branchSet G F v e w = true ↔ ∃ r, isSimpleWalk G F v w (e :: r) := by
  constructor
  · intro hb
    obtain ⟨wk, hwk⟩ := (reachIn_iff_isWalk G (Fminus F e) (edgeOther G e v) w).mp hb
    obtain ⟨r, hr, _, _, _⟩ := exists_simpleWalk_of_walk G (Fminus F e) hwk
    have hv_notin : v ∉ walkVerts G (edgeOther G e v) r := by
      intro hm
      obtain ⟨r₁, _, _, h1, _⟩ := walk_split_at G (Fminus F e) hr.1 hm
      have hbv : branchSet G F v e v = true :=
        (reachIn_iff_isWalk G (Fminus F e) (edgeOther G e v) v).mpr ⟨r₁, h1⟩
      rw [branchSet_not_self G hacyc hFe hinc] at hbv; cases hbv
    have hrF : isWalk G F (edgeOther G e v) w r :=
      isWalk_mono G (fun e' he' => (Bool.and_eq_true _ _ |>.mp he').1) hr.1
    refine ⟨r, ⟨hFe, ?_⟩, ?_⟩
    · rcases hinc with hu | hv
      · rw [edgeOther_uEp G e hu] at hrF; exact Or.inl ⟨hu, hrF⟩
      · rw [edgeOther_vEp G e hv] at hrF; exact Or.inr ⟨hv, hrF⟩
    · simp only [walkVerts, List.nodup_cons]
      exact ⟨hv_notin, hr.2⟩
  · rintro ⟨r, hsw⟩
    have hnotmem := isSimpleWalk_edge_not_mem_tail G hsw
    rcases hsw with ⟨⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩, _⟩
    · have hr' : isWalk G (Fminus F e) (vEp G e) w r :=
        isWalk_not_mem_to_sub G hr (fun e' he' => by
          have hne : e' ≠ e := fun heq => hnotmem (heq ▸ he')
          have hFe' : F e' = true := isWalk_mem_F G hr he'
          simp [Fminus, hFe', hne])
      unfold branchSet
      rw [edgeOther_uEp G e hu]
      exact (reachIn_iff_isWalk G (Fminus F e) (vEp G e) w).mpr ⟨r, hr'⟩
    · have hr' : isWalk G (Fminus F e) (uEp G e) w r :=
        isWalk_not_mem_to_sub G hr (fun e' he' => by
          have hne : e' ≠ e := fun heq => hnotmem (heq ▸ he')
          have hFe' : F e' = true := isWalk_mem_F G hr he'
          simp [Fminus, hFe', hne])
      unfold branchSet
      rw [edgeOther_vEp G e hv]
      exact (reachIn_iff_isWalk G (Fminus F e) (uEp G e) w).mpr ⟨r, hr'⟩
private theorem branchSet_unique_cover {n E : Nat} (G : FinGraph n E) {F : Fin E → Bool}
    (hacyc : isAcyclic G F) (v w : Fin n) :
    (List.finRange E).countP (fun e =>
      F e && (uEp G e == v || vEp G e == v) && branchSet G F v e w)
      = if reachIn G F v w && (w != v) then 1 else 0 := by
  have huniq : ∀ e₁ e₂,
      (F e₁ && (uEp G e₁ == v || vEp G e₁ == v) && branchSet G F v e₁ w) = true →
      (F e₂ && (uEp G e₂ == v || vEp G e₂ == v) && branchSet G F v e₂ w) = true →
      e₁ = e₂ := by
    intro e₁ e₂ h1 h2
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1 h2
    obtain ⟨r₁, hr₁⟩ := (branchSet_iff_first_edge G hacyc h1.1.1 h1.1.2).mp h1.2
    obtain ⟨r₂, hr₂⟩ := (branchSet_iff_first_edge G hacyc h2.1.1 h2.1.2).mp h2.2
    have heq := hacyc v w (e₁ :: r₁) (e₂ :: r₂) hr₁ hr₂
    exact (List.cons.inj heq).1
  have hcount_le1 : ∀ (l : List (Fin E)) (p : Fin E → Bool),
      l.Nodup → (∀ a b, p a = true → p b = true → a = b) →
      l.countP p = if ∃ a ∈ l, p a = true then 1 else 0 := by
    intro l p hnd hu
    induction l with
    | nil => simp
    | cons a t ih =>
        rw [List.nodup_cons] at hnd
        rw [List.countP_cons]
        cases hpa : p a
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [ih hnd.2]
          by_cases hex : ∃ x ∈ t, p x = true
          · have hex' : ∃ x ∈ a :: t, p x = true := by
              obtain ⟨x, hxt, hpx⟩ := hex; exact ⟨x, List.mem_cons_of_mem a hxt, hpx⟩
            simp only [if_pos hex, if_pos hex']
          · have hnex' : ¬ ∃ x ∈ a :: t, p x = true := by
              rintro ⟨x, hx, hpx⟩
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hxt
              · rw [hpa] at hpx; cases hpx
              · exact hex ⟨x, hxt, hpx⟩
            simp only [if_neg hex, if_neg hnex']
        · have ht0 : t.countP p = 0 := by
            rw [ih hnd.2]
            have hnt : ¬ ∃ x ∈ t, p x = true := by
              rintro ⟨x, hxt, hpx⟩
              have := hu a x hpa hpx
              subst this; exact hnd.1 hxt
            simp only [if_neg hnt]
          rw [ht0]
          have hex' : ∃ x ∈ a :: t, p x = true := ⟨a, by simp, hpa⟩
          simp [hpa]
  rw [hcount_le1 (List.finRange E) _ (List.nodup_finRange E) huniq]
  by_cases hcond : reachIn G F v w && (w != v)
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    obtain ⟨wk, hwk⟩ := (reachIn_iff_isWalk G F v w).mp hcond.1
    obtain ⟨p, hp, _, _, _⟩ := exists_simpleWalk_of_walk G F hwk
    cases p with
    | nil => exact absurd hp.1.symm hcond.2
    | cons e r =>
        have hFe : F e = true := hp.1.1
        have hinc : uEp G e = v ∨ vEp G e = v := by
          rcases hp.1.2 with ⟨hu, _⟩ | ⟨hv, _⟩
          · exact Or.inl hu
          · exact Or.inr hv
        have hb : branchSet G F v e w = true :=
          (branchSet_iff_first_edge G hacyc hFe hinc).mpr ⟨r, hp⟩
        have hex : ∃ a ∈ List.finRange E,
            (F a && (uEp G a == v || vEp G a == v) && branchSet G F v a w) = true := by
          refine ⟨e, List.mem_finRange e, ?_⟩
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
          exact ⟨⟨hFe, hinc⟩, hb⟩
        simp only [if_pos hex]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hnex : ¬ ∃ a ∈ List.finRange E,
        (F a && (uEp G a == v || vEp G a == v) && branchSet G F v a w) = true := by
      rintro ⟨e, _, he⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at he
      have hr := branchSet_in_comp G he.1.1 he.1.2 he.2
      have hne : w ≠ v := by
        rintro rfl
        rw [branchSet_not_self G hacyc he.1.1 he.1.2] at he
        cases he.2
      have ht : (reachIn G F v w && (w != v)) = true := by
        simp [hr, hne]
      exact hcond ht
    simp only [if_neg hnex]
private theorem childSubtree_eq_branchSet {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool)
    {F : Fin E → Bool} (hacyc : isAcyclic G F) {v : Fin n} {e : Fin E}
    (hFe : F e = true) (hinc : uEp G e = v ∨ vEp G e = v)
    (hnot_par : branchSet G F v e (compRoot G B F v) = false) (w : Fin n) :
    childSubtree G B F e w = branchSet G F v e w := by
  have hroot_eq : compRoot G B F (uEp G e) = compRoot G B F v := by
    rcases hinc with hu | hv
    · rw [hu]
    · rw [← hv]; exact compRoot_comp_eq G B F (reachIn_edge G hFe)
  have hroot_reach : reachIn G F (uEp G e) (compRoot G B F (uEp G e)) = true :=
    compRoot_reach G B F (uEp G e)
  have hpart := acyclic_Fminus_partition G hacyc hFe hroot_reach
  unfold childSubtree
  unfold branchSet at hnot_par ⊢
  rw [hroot_eq]
  rcases hinc with hu | hv
  · rw [edgeOther_uEp G e hu] at hnot_par ⊢
    rw [hu] at hpart
    rcases hpart with ⟨hu_r, _⟩ | ⟨_, hv_r⟩
    · simp [hu, hu_r]
    · rw [hv_r] at hnot_par; cases hnot_par
  · rw [edgeOther_vEp G e hv] at hnot_par ⊢
    rw [hroot_eq] at hpart
    rcases hpart with ⟨hu_r, _⟩ | ⟨hu_r, _⟩
    · rw [hu_r] at hnot_par; cases hnot_par
    · simp [hu_r]
private theorem childSubtree_parent_eq_compl {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool)
    {F : Fin E → Bool} (hacyc : isAcyclic G F) {v : Fin n} {e : Fin E}
    (hFe : F e = true) (hinc : uEp G e = v ∨ vEp G e = v)
    (hpar : branchSet G F v e (compRoot G B F v) = true) (w : Fin n) :
    childSubtree G B F e w = (reachIn G F v w && !branchSet G F v e w) := by
  have hroot_eq : compRoot G B F (uEp G e) = compRoot G B F v := by
    rcases hinc with hu | hv
    · rw [hu]
    · rw [← hv]; exact compRoot_comp_eq G B F (reachIn_edge G hFe)
  have hcomp_eq : reachIn G F (uEp G e) w = reachIn G F v w := by
    rcases hinc with hu | hv
    · rw [hu]
    · apply Bool.eq_iff_iff.mpr
      exact ⟨fun h => reachIn_trans G F (by rw [← hv, reachIn_symm]; exact reachIn_edge G hFe) h,
             fun h => reachIn_trans G F (by rw [← hv]; exact reachIn_edge G hFe) h⟩
  have hroot_reach : reachIn G F (uEp G e) (compRoot G B F (uEp G e)) = true :=
    compRoot_reach G B F (uEp G e)
  have hpart_r := acyclic_Fminus_partition G hacyc hFe hroot_reach
  rw [hroot_eq] at hpart_r
  unfold childSubtree
  unfold branchSet at hpar ⊢
  rw [hroot_eq]
  cases hrv : reachIn G F v w
  · -- w not in component of v
    simp only [Bool.false_and]
    have hnot_u : reachIn G (Fminus F e) (uEp G e) w = false := by
      cases h : reachIn G (Fminus F e) (uEp G e) w
      · rfl
      · have h1 := reachIn_mono G (fun e' he' => (Bool.and_eq_true _ _ |>.mp he').1) h
        rw [hcomp_eq, hrv] at h1; cases h1
    have hnot_v : reachIn G (Fminus F e) (vEp G e) w = false := by
      cases h : reachIn G (Fminus F e) (vEp G e) w
      · rfl
      · have h1 := reachIn_mono G (fun e' he' => (Bool.and_eq_true _ _ |>.mp he').1) h
        have h2 := reachIn_trans G F (reachIn_edge G hFe) h1
        rw [hcomp_eq, hrv] at h2; cases h2
    split <;> assumption
  · -- w is in component of v
    simp only [Bool.true_and]
    have hpart_w := acyclic_Fminus_partition G hacyc hFe (by rw [hcomp_eq]; exact hrv)
    rcases hinc with hu | hv
    · rw [edgeOther_uEp G e hu] at hpar ⊢
      rcases hpart_r with ⟨_, hv_r⟩ | ⟨hu_r, _⟩
      · rw [hv_r] at hpar; cases hpar
      · simp only [hu_r, Bool.false_eq_true, ↓reduceIte]
        rcases hpart_w with ⟨hu_w, hv_w⟩ | ⟨hu_w, hv_w⟩
        · simp [hu_w, hv_w]
        · simp [hu_w, hv_w]
    · rw [edgeOther_vEp G e hv] at hpar ⊢
      rcases hpart_r with ⟨hu_r, _⟩ | ⟨hu_r, _⟩
      · simp only [hu_r, ↓reduceIte]
        rcases hpart_w with ⟨hu_w, hv_w⟩ | ⟨hu_w, hv_w⟩
        · simp [hu_w, hv_w]
        · simp [hu_w, hv_w]
      · rw [hu_r] at hpar; cases hpar
/-- **Peeling Syndrome Correctness**: If `F` is acyclic and every component of `F` either touches `B`
    or has even `σ`-parity, then `ufPeelEdge G B F σ` matches `σ` at every interior vertex `v`. -/
theorem ufPeelEdge_syndrome_correct {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool)
    {F : Fin E → Bool} (hacyc : isAcyclic G F) (σ : Fin n → Bool)
    (hvalid : ∀ v, (∀ w, reachIn G F v w = true → B w = false) →
      cardV (fun w => reachIn G F v w && σ w) % 2 = 0)
    (v : Fin n) (hBv : B v = false) :
    syndrome G B (ufPeelEdge G B F σ) v = σ v := by
  have hsum_branches :
      (List.finRange E).foldl (fun acc e => acc +
        if F e && (uEp G e == v || vEp G e == v)
        then cardV (fun w => branchSet G F v e w && σ w) else 0) 0 +
      (if σ v then 1 else 0)
      = cardV (fun w => reachIn G F v w && σ w) := by
    have h1 : (List.finRange E).foldl (fun acc e => acc +
        if F e && (uEp G e == v || vEp G e == v)
        then cardV (fun w => branchSet G F v e w && σ w) else 0) 0
        = (List.finRange E).foldl (fun acc e => acc +
            (List.finRange n).foldl (fun acc' w => acc' +
              if F e && (uEp G e == v || vEp G e == v) && branchSet G F v e w && σ w then 1 else 0) 0) 0 := by
      apply congrArg (fun f => (List.finRange E).foldl f 0)
      funext acc e; congr 1
      cases hinc : (F e && (uEp G e == v || vEp G e == v))
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        have hz : ∀ (l : List (Fin n)), l.foldl (fun acc' _ => acc' + 0) 0 = 0 := by
          intro l; induction l with | nil => rfl | cons _ _ ih => rw [foldl_add_cons, ih]
        exact (hz (List.finRange n)).symm
      · simp only [↓reduceIte, Bool.true_and, cardV, countP_eq_foldl]
    rw [h1, foldl_add_swap]
    have h2 : (List.finRange n).foldl (fun acc w => acc +
        (List.finRange E).foldl (fun acc' e => acc' +
          if F e && (uEp G e == v || vEp G e == v) && branchSet G F v e w && σ w then 1 else 0) 0) 0
        = (List.finRange n).foldl (fun acc w => acc +
            if reachIn G F v w && (w != v) && σ w then 1 else 0) 0 := by
      apply congrArg (fun f => (List.finRange n).foldl f 0)
      funext acc w; congr 1
      cases hsw : σ w
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hz : ∀ (l : List (Fin E)), l.foldl (fun acc' _ => acc' + 0) 0 = 0 := by
          intro l; induction l with | nil => rfl | cons _ _ ih => rw [foldl_add_cons, ih]
        exact hz (List.finRange E)
      · simp only [Bool.and_true]
        rw [← countP_eq_foldl, branchSet_unique_cover G hacyc v w]
    rw [h2]
    have hsplit : ∀ (l : List (Fin n)), l.Nodup → v ∈ l →
        l.foldl (fun acc w => acc + if reachIn G F v w && (w != v) && σ w then 1 else 0) 0 +
          (if σ v then 1 else 0)
        = l.foldl (fun acc w => acc + if reachIn G F v w && σ w then 1 else 0) 0 := by
      intro l hnd hv_mem
      induction l with
      | nil => cases hv_mem
      | cons a t ih =>
          rw [List.nodup_cons] at hnd
          rw [foldl_add_cons, foldl_add_cons]
          simp only [List.mem_cons] at hv_mem
          rcases hv_mem with rfl | hvt
          · simp only [bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, Nat.zero_add, reachIn_refl, Bool.true_and]
            have hteq : t.foldl (fun acc w => acc + if reachIn G F v w && (w != v) && σ w then 1 else 0) 0
                = t.foldl (fun acc w => acc + if reachIn G F v w && σ w then 1 else 0) 0 := by
              have hgen : ∀ (l' : List (Fin n)), v ∉ l' →
                  l'.foldl (fun acc w => acc + if reachIn G F v w && (w != v) && σ w then 1 else 0) 0
                  = l'.foldl (fun acc w => acc + if reachIn G F v w && σ w then 1 else 0) 0 := by
                intro l' hnm
                induction l' with
                | nil => rfl
                | cons x xs ihx =>
                    have hne : x ≠ v := fun h => hnm (by simp [h])
                    rw [foldl_add_cons, foldl_add_cons, ihx (fun h => hnm (by simp [h]))]
                    simp [hne]
              exact hgen t hnd.1
            rw [hteq]; omega
          · have hne : a ≠ v := fun h => hnd.1 (h ▸ hvt)
            have ht := ih hnd.2 hvt
            have hbne : (a != v) = true := bne_iff_ne.mpr hne
            rw [hbne, Bool.and_true]
            omega
    rw [hsplit (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)]
    rw [cardV, countP_eq_foldl]
  have hdeg_mod2 :
      degE G (ufPeelEdge G B F σ) v % 2
      = (List.finRange E).foldl (fun acc e => acc +
          if F e && (uEp G e == v || vEp G e == v)
          then cardV (fun w => childSubtree G B F e w && σ w) else 0) 0 % 2 := by
    unfold degE
    rw [countP_eq_foldl]
    have hgen : ∀ (l : List (Fin E)),
        l.foldl (fun acc e => acc + if ufPeelEdge G B F σ e && (uEp G e == v || vEp G e == v) then 1 else 0) 0 % 2
        = l.foldl (fun acc e => acc +
            if F e && (uEp G e == v || vEp G e == v)
            then cardV (fun w => childSubtree G B F e w && σ w) else 0) 0 % 2 := by
      intro l
      induction l with
      | nil => simp
      | cons e t ih =>
          rw [foldl_add_cons, foldl_add_cons]
          unfold ufPeelEdge
          cases hFe : F e <;> cases hinc : (uEp G e == v || vEp G e == v)
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
          · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
          · simp only [Bool.true_and, Bool.and_true, ↓reduceIte]
            cases hp : (cardV (fun w => childSubtree G B F e w && σ w) % 2 == 1)
            · have hev : cardV (fun w => childSubtree G B F e w && σ w) % 2 = 0 := by
                have hne : cardV (fun w => childSubtree G B F e w && σ w) % 2 ≠ 1 := by
                  intro h; simp [h] at hp
                omega
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              have hlt : (cardV (fun w => childSubtree G B F e w && σ w) +
                t.foldl (fun acc e => acc + if F e && (uEp G e == v || vEp G e == v)
                  then cardV (fun w => childSubtree G B F e w && σ w) else 0) 0) % 2
                = t.foldl (fun acc e => acc + if F e && (uEp G e == v || vEp G e == v)
                  then cardV (fun w => childSubtree G B F e w && σ w) else 0) 0 % 2 := by omega
              rw [hlt]; exact ih
            · have hod : cardV (fun w => childSubtree G B F e w && σ w) % 2 = 1 := beq_iff_eq.mp hp
              simp only [↓reduceIte]
              have hlt : (cardV (fun w => childSubtree G B F e w && σ w) +
                t.foldl (fun acc e => acc + if F e && (uEp G e == v || vEp G e == v)
                  then cardV (fun w => childSubtree G B F e w && σ w) else 0) 0) % 2
                = (1 + t.foldl (fun acc e => acc + if F e && (uEp G e == v || vEp G e == v)
                  then cardV (fun w => childSubtree G B F e w && σ w) else 0) 0) % 2 := by omega
              rw [hlt]; have hih := ih; unfold ufPeelEdge at hih; omega
    exact hgen (List.finRange E)
  unfold syndrome
  simp only [hBv, Bool.not_false, Bool.true_and]
  rw [hdeg_mod2]
  by_cases hvr : v = compRoot G B F v
  · -- Case v = r: B r = false, so component is interior => even parity; every edge has childSubtree = branchSet
    have heven : cardV (fun w => reachIn G F v w && σ w) % 2 = 0 := by
      apply hvalid v
      apply compRoot_boundary_if_any G B F v
      rw [← hvr]; exact hBv
    have hchild_eq : ∀ e, F e = true → (uEp G e = v ∨ vEp G e = v) →
        cardV (fun w => childSubtree G B F e w && σ w) =
        cardV (fun w => branchSet G F v e w && σ w) := by
      intro e hFe hinc
      unfold cardV; congr 1; funext w; congr 1
      apply childSubtree_eq_branchSet G B hacyc hFe hinc
      rw [← hvr]; exact branchSet_not_self G hacyc hFe hinc
    have hsum_eq :
        (List.finRange E).foldl (fun acc e => acc +
          if F e && (uEp G e == v || vEp G e == v)
          then cardV (fun w => childSubtree G B F e w && σ w) else 0) 0
        = (List.finRange E).foldl (fun acc e => acc +
          if F e && (uEp G e == v || vEp G e == v)
          then cardV (fun w => branchSet G F v e w && σ w) else 0) 0 := by
      apply congrArg (fun f => (List.finRange E).foldl f 0)
      funext acc e; congr 1
      cases hFe : F e <;> cases hinc : (uEp G e == v || vEp G e == v)
      · rfl
      · rfl
      · rfl
      · simp only [Bool.and_self, ↓reduceIte]
        simp only [Bool.or_eq_true, beq_iff_eq] at hinc
        exact hchild_eq e hFe hinc
    rw [hsum_eq]
    cases hsv : σ v <;> simp only [hsv, Bool.false_eq_true, ↓reduceIte] at hsum_branches ⊢
    · have h0 : (List.finRange E).foldl (fun acc e => acc +
          if F e && (uEp G e == v || vEp G e == v)
          then cardV (fun w => branchSet G F v e w && σ w) else 0) 0 % 2 = 0 := by omega
      rw [h0]; rfl
    · have h1 : (List.finRange E).foldl (fun acc e => acc +
          if F e && (uEp G e == v || vEp G e == v)
          then cardV (fun w => branchSet G F v e w && σ w) else 0) 0 % 2 = 1 := by omega
      rw [h1]; rfl
  · -- Case v ≠ r: unique parent edge e_par with compRoot ∈ branchSet v e_par
    have hcnt1 := branchSet_unique_cover G hacyc v (compRoot G B F v)
    have hrc : reachIn G F v (compRoot G B F v) = true := compRoot_reach G B F v
    have hrne : (compRoot G B F v != v) = true := bne_iff_ne.mpr (Ne.symm hvr)
    rw [hrc, hrne, Bool.and_self] at hcnt1
    simp only [↓reduceIte] at hcnt1
    have hex_par : ∃ e_par ∈ List.finRange E,
        (F e_par && (uEp G e_par == v || vEp G e_par == v) &&
         branchSet G F v e_par (compRoot G B F v)) = true := by
      have hpos : 0 < (List.finRange E).countP (fun e =>
          F e && (uEp G e == v || vEp G e == v) && branchSet G F v e (compRoot G B F v)) := by omega
      exact List.countP_pos_iff.mp hpos
    obtain ⟨e_par, _, hpar_all⟩ := hex_par
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpar_all
    rcases hpar_all with ⟨⟨hFe_par, hinc_par⟩, hbr_par⟩
    have hpar_uniq : ∀ e, F e = true → (uEp G e = v ∨ vEp G e = v) →
        branchSet G F v e (compRoot G B F v) = true → e = e_par := by
      intro e hFe hinc hbr
      obtain ⟨r₁, hr₁⟩ := (branchSet_iff_first_edge G hacyc hFe hinc).mp hbr
      obtain ⟨r₂, hr₂⟩ := (branchSet_iff_first_edge G hacyc hFe_par hinc_par).mp hbr_par
      exact (List.cons.inj (hacyc v (compRoot G B F v) (e :: r₁) (e_par :: r₂) hr₁ hr₂)).1
    have hpar_compl :
        cardV (fun w => childSubtree G B F e_par w && σ w) +
        cardV (fun w => branchSet G F v e_par w && σ w)
        = cardV (fun w => reachIn G F v w && σ w) := by
      unfold cardV
      rw [countP_eq_foldl, countP_eq_foldl, countP_eq_foldl]
      have hgen : ∀ (l : List (Fin n)),
          l.foldl (fun acc w => acc + if childSubtree G B F e_par w && σ w then 1 else 0) 0 +
          l.foldl (fun acc w => acc + if branchSet G F v e_par w && σ w then 1 else 0) 0
          = l.foldl (fun acc w => acc + if reachIn G F v w && σ w then 1 else 0) 0 := by
        intro l
        induction l with
        | nil => simp
        | cons w t ih =>
            rw [foldl_add_cons, foldl_add_cons, foldl_add_cons]
            have hce := childSubtree_parent_eq_compl G B hacyc hFe_par hinc_par hbr_par w
            rw [hce]
            cases hsw : σ w <;> cases hbw : branchSet G F v e_par w <;> cases hrw : reachIn G F v w
            all_goals try (simp only [Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_true,
              Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; omega)
            · have := branchSet_in_comp G hFe_par hinc_par hbw
              rw [this] at hrw; cases hrw
      exact hgen (List.finRange n)
    have hdiff :
        (List.finRange E).foldl (fun acc e => acc +
          if F e && (uEp G e == v || vEp G e == v)
          then cardV (fun w => childSubtree G B F e w && σ w) else 0) 0 +
        cardV (fun w => branchSet G F v e_par w && σ w)
        = (List.finRange E).foldl (fun acc e => acc +
          if F e && (uEp G e == v || vEp G e == v)
          then cardV (fun w => branchSet G F v e w && σ w) else 0) 0 +
        cardV (fun w => childSubtree G B F e_par w && σ w) := by
      have hgen : ∀ (l : List (Fin E)), l.Nodup → e_par ∈ l →
          l.foldl (fun acc e => acc +
            if F e && (uEp G e == v || vEp G e == v)
            then cardV (fun w => childSubtree G B F e w && σ w) else 0) 0 +
          cardV (fun w => branchSet G F v e_par w && σ w)
          = l.foldl (fun acc e => acc +
            if F e && (uEp G e == v || vEp G e == v)
            then cardV (fun w => branchSet G F v e w && σ w) else 0) 0 +
          cardV (fun w => childSubtree G B F e_par w && σ w) := by
        intro l hnd hm
        induction l with
        | nil => cases hm
        | cons e t ih =>
            rw [List.nodup_cons] at hnd
            rw [foldl_add_cons, foldl_add_cons]
            simp only [List.mem_cons] at hm
            rcases hm with heq_e | hmt
            · subst heq_e
              have hinc_b : (F e_par && (uEp G e_par == v || vEp G e_par == v)) = true := by
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
                exact ⟨hFe_par, hinc_par⟩
              have hteq : t.foldl (fun acc e' => acc +
                  if F e' && (uEp G e' == v || vEp G e' == v)
                  then cardV (fun w => childSubtree G B F e' w && σ w) else 0) 0
                  = t.foldl (fun acc e' => acc +
                  if F e' && (uEp G e' == v || vEp G e' == v)
                  then cardV (fun w => branchSet G F v e' w && σ w) else 0) 0 := by
                have hgen' : ∀ (l' : List (Fin E)), e_par ∉ l' →
                    l'.foldl (fun acc e' => acc +
                      if F e' && (uEp G e' == v || vEp G e' == v)
                      then cardV (fun w => childSubtree G B F e' w && σ w) else 0) 0
                    = l'.foldl (fun acc e' => acc +
                      if F e' && (uEp G e' == v || vEp G e' == v)
                      then cardV (fun w => branchSet G F v e' w && σ w) else 0) 0 := by
                  intro l' hnm
                  induction l' with
                  | nil => rfl
                  | cons a ta iha =>
                      rw [foldl_add_cons, foldl_add_cons, iha (fun h => hnm (by simp [h]))]
                      congr 1
                      cases hFa : F a <;> cases hia : (uEp G a == v || vEp G a == v)
                      · rfl
                      · rfl
                      · rfl
                      · simp only [Bool.and_self, ↓reduceIte]
                        simp only [Bool.or_eq_true, beq_iff_eq] at hia
                        unfold cardV; congr 1; funext w; congr 1
                        apply childSubtree_eq_branchSet G B hacyc hFa hia
                        cases hba : branchSet G F v a (compRoot G B F v)
                        · rfl
                        · exact absurd (hpar_uniq a hFa hia hba) (fun heq => hnm (by simp [heq]))
                exact hgen' t hnd.1
              rw [hinc_b, hteq]; simp only [↓reduceIte]; omega
            · have hne : e ≠ e_par := fun h => hnd.1 (h ▸ hmt)
              have hterm : (if F e && (uEp G e == v || vEp G e == v)
                  then cardV (fun w => childSubtree G B F e w && σ w) else 0)
                = (if F e && (uEp G e == v || vEp G e == v)
                  then cardV (fun w => branchSet G F v e w && σ w) else 0) := by
                cases hFe : F e <;> cases hie : (uEp G e == v || vEp G e == v)
                · rfl
                · rfl
                · rfl
                · simp only [Bool.and_self, ↓reduceIte]
                  simp only [Bool.or_eq_true, beq_iff_eq] at hie
                  unfold cardV; congr 1; funext w; congr 1
                  apply childSubtree_eq_branchSet G B hacyc hFe hie
                  cases hbe : branchSet G F v e (compRoot G B F v)
                  · rfl
                  · exact absurd (hpar_uniq e hFe hie hbe) hne
              have ht := ih hnd.2 hmt
              rw [hterm]; omega
      exact hgen (List.finRange E) (List.nodup_finRange E) (List.mem_finRange e_par)
    cases hsv : σ v <;> simp only [hsv, Bool.false_eq_true, ↓reduceIte] at hsum_branches ⊢
    · have h0 : (List.finRange E).foldl (fun acc e => acc +
          if F e && (uEp G e == v || vEp G e == v)
          then cardV (fun w => childSubtree G B F e w && σ w) else 0) 0 % 2 = 0 := by omega
      rw [h0]; rfl
    · have h1 : (List.finRange E).foldl (fun acc e => acc +
          if F e && (uEp G e == v || vEp G e == v)
          then cardV (fun w => childSubtree G B F e w && σ w) else 0) 0 % 2 = 1 := by omega
      rw [h1]; rfl
private theorem ufDecode_syndrome_correct {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool)
    (N : Fin E → Bool) (v : Fin n) (hBv : B v = false) :
    syndrome G B (ufDecode G B (syndrome G B N)) v = syndrome G B N v := by
  apply ufPeelEdge_syndrome_correct G B (ufRunState_acyclic G B (syndrome G B N) (2 * E + 1))
    (syndrome G B N) _ v hBv
  intro u hint
  have hhalt := ufRunState_halts G B N u
  unfold ufStateActive at hhalt
  have hall : (List.finRange n).all
      (fun w => !reachIn G (ufRunState G B (syndrome G B N) (2 * E + 1)).F u w || !B w) = true := by
    rw [List.all_eq_true]
    intro w _
    cases hr : reachIn G (ufRunState G B (syndrome G B N) (2 * E + 1)).F u w
    · simp
    · simp [hint w hr]
  simp only [hall, Bool.true_and, beq_eq_false_iff_ne] at hhalt
  omega
/-- Residual error `N ⊕ ufDecode(σ(N))` after Union-Find decoding. -/
def ufResidual {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool) (N : Fin E → Bool) :
    Fin E → Bool :=
  fun e => xor (N e) (ufDecode G B (syndrome G B N) e)
/-- Physical logical failure event: the residual error `N ⊕ ufDecode(σ(N))` has odd parity of
    incident edges on the left rough boundary `B₁` (equivalently, flips the logical $Z$ observable). -/
def ufLogicalFailure {n E : Nat} (G : FinGraph n E) (B B₁ : Fin n → Bool) (N : Fin E → Bool) :
    Bool :=
  (List.finRange n).foldl (fun acc v => acc + if B₁ v then degE G (ufResidual G B N) v else 0) 0 % 2 == 1
private theorem degE_xor_mod2 {n E : Nat} (G : FinGraph n E) (A C : Fin E → Bool) (v : Fin n) :
    degE G (fun e => xor (A e) (C e)) v % 2 = (degE G A v + degE G C v) % 2 := by
  unfold degE
  have hgen : ∀ (l : List (Fin E)),
      l.countP (fun e => xor (A e) (C e) && (uEp G e == v || vEp G e == v)) % 2
      = (l.countP (fun e => A e && (uEp G e == v || vEp G e == v)) +
         l.countP (fun e => C e && (uEp G e == v || vEp G e == v))) % 2 := by
    intro l
    induction l with
    | nil => simp
    | cons e t ih =>
        rw [List.countP_cons, List.countP_cons, List.countP_cons]
        cases hA : A e <;> cases hC : C e <;> cases hinc : (uEp G e == v || vEp G e == v) <;>
          simp <;> omega
  exact hgen (List.finRange E)
private theorem ufResidual_interior_even {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool)
    (N : Fin E → Bool) (v : Fin n) (hBv : B v = false) :
    degE G (ufResidual G B N) v % 2 = 0 := by
  have hsyn := ufDecode_syndrome_correct G B N v hBv
  have hsyn' : (degE G (ufDecode G B (syndrome G B N)) v % 2 == 1) = (degE G N v % 2 == 1) := by
    have h1 : syndrome G B (ufDecode G B (syndrome G B N)) v =
        (degE G (ufDecode G B (syndrome G B N)) v % 2 == 1) := by simp [syndrome, hBv]
    have h2 : syndrome G B N v = (degE G N v % 2 == 1) := by simp [syndrome, hBv]
    rw [← h1, ← h2]; exact hsyn
  unfold ufResidual
  rw [degE_xor_mod2]
  cases h1 : (degE G N v % 2 == 1)
  · rw [h1] at hsyn'
    have hN : degE G N v % 2 = 0 := by
      have : degE G N v % 2 ≠ 1 := fun h => by simp [h] at h1
      omega
    have hD : degE G (ufDecode G B (syndrome G B N)) v % 2 = 0 := by
      have : degE G (ufDecode G B (syndrome G B N)) v % 2 ≠ 1 := fun h => by simp [h] at hsyn'
      omega
    omega
  · rw [h1] at hsyn'
    have hN : degE G N v % 2 = 1 := beq_iff_eq.mp h1
    have hD : degE G (ufDecode G B (syndrome G B N)) v % 2 = 1 := beq_iff_eq.mp hsyn'
    omega
/-- **Core Derivation**: Physical logical failure of the constructive syndrome-only Union-Find
    decoder implies a spanning walk from `B₁` to `B₂` in `(mkUFTrace G B N).comp T ∪ N`. -/
theorem general_correction_failure_implies_spanning_walk {n E : Nat} (G : FinGraph n E)
    (B B₁ B₂ : Fin n → Bool)
    (hB_part : ∀ v, B v = (B₁ v || B₂ v))
    (hB_disj : ∀ v, !(B₁ v && B₂ v) = true)
    (N D : Fin E → Bool)
    (hD_merged : ∀ e, D e = true →
      reachIn G (ufRunState G B (syndrome G B N) (2 * E + 1)).F (uEp G e) (vEp G e) = true)
    (hD_even : ∀ x, B x = false → degE G (fun e => xor (N e) (D e)) x % 2 = 0)
    (hD_fail : ((List.finRange n).foldl
      (fun acc x => acc + if B₁ x then degE G (fun e => xor (N e) (D e)) x else 0) 0 % 2 == 1) = true) :
    ∃ u v w, B₁ u = true ∧ B₂ v = true ∧
      isWalk G (fun e => (mkUFTrace G B N).comp (mkUFTrace G B N).T (uEp G e) (vEp G e) || N e) u v w := by
  let R : Fin E → Bool := fun e => xor (N e) (D e)
  let U : Fin n → Bool := fun x => (List.finRange n).any (fun u => B₁ u && reachIn G R u x)
  have hB1_in_U : ∀ x, B₁ x = true → U x = true := by
    intro x hx
    simp only [U, List.any_eq_true]
    exact ⟨x, List.mem_finRange x, by simp [hx, reachIn_refl]⟩
  have hU_closed : ∀ e, R e = true → U (uEp G e) = U (vEp G e) := by
    intro e hRe
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hu
      simp only [U, List.any_eq_true, Bool.and_eq_true] at hu ⊢
      obtain ⟨u, _, hB1u, hru⟩ := hu
      exact ⟨u, List.mem_finRange u, hB1u, reachIn_trans G R hru (reachIn_edge G hRe)⟩
    · intro hv
      simp only [U, List.any_eq_true, Bool.and_eq_true] at hv ⊢
      obtain ⟨u, _, hB1u, hrv⟩ := hv
      exact ⟨u, List.mem_finRange u, hB1u,
        reachIn_trans G R hrv (by rw [reachIn_symm]; exact reachIn_edge G hRe)⟩
  have hsum_U_even : (List.finRange n).foldl (fun acc x => acc + if U x then degE G R x else 0) 0 % 2 = 0 := by
    have hswap : (List.finRange n).foldl (fun acc x => acc + if U x then degE G R x else 0) 0
        = (List.finRange E).foldl (fun acc e => acc +
            if R e then (if U (uEp G e) then 1 else 0) + (if U (vEp G e) then 1 else 0) else 0) 0 := by
      have h1 : (List.finRange n).foldl (fun acc x => acc + if U x then degE G R x else 0) 0
          = (List.finRange n).foldl (fun acc x => acc +
              (List.finRange E).foldl (fun acc' e => acc' +
                if U x && R e && (uEp G e == x || vEp G e == x) then 1 else 0) 0) 0 := by
        apply congrArg (fun f => (List.finRange n).foldl f 0)
        funext acc x; congr 1
        cases hUx : U x
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          have hz : ∀ (l : List (Fin E)), l.foldl (fun acc' _ => acc' + 0) 0 = 0 := by
            intro l; induction l with | nil => rfl | cons _ _ ih => rw [foldl_add_cons, ih]
          exact (hz (List.finRange E)).symm
        · simp only [↓reduceIte, Bool.true_and, degE, countP_eq_foldl]
      rw [h1, foldl_add_swap]
      apply congrArg (fun f => (List.finRange E).foldl f 0)
      funext acc e; congr 1
      have hne : uEp G e ≠ vEp G e := G.ep_ne e
      cases hRe : R e
      · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hz : ∀ (l : List (Fin n)), l.foldl (fun acc' _ => acc' + 0) 0 = 0 := by
          intro l; induction l with | nil => rfl | cons _ _ ih => rw [foldl_add_cons, ih]
        exact hz (List.finRange n)
      · simp only [Bool.and_true, ↓reduceIte]
        have hpair : ∀ (l : List (Fin n)), l.Nodup → uEp G e ∈ l → vEp G e ∈ l →
            l.foldl (fun acc' x => acc' + if U x && (uEp G e == x || vEp G e == x) then 1 else 0) 0
            = (if U (uEp G e) then 1 else 0) + (if U (vEp G e) then 1 else 0) := by
          intro l hnd hu hv
          induction l with
          | nil => cases hu
          | cons x t ih =>
              rw [List.nodup_cons] at hnd
              rw [foldl_add_cons]
              simp only [List.mem_cons] at hu hv
              rcases hu with rfl | hut
              · rcases hv with hEq | hvt
                · exact absurd hEq hne.symm
                · have hrest : ∀ (l' : List (Fin n)), l'.Nodup → uEp G e ∉ l' → vEp G e ∈ l' →
                      l'.foldl (fun acc' y => acc' + if U y && (uEp G e == y || vEp G e == y) then 1 else 0) 0
                      = if U (vEp G e) then 1 else 0 := by
                    intro l' hnd' hnu' hnv'
                    induction l' with
                    | nil => cases hnv'
                    | cons y ty ihy =>
                        rw [List.nodup_cons] at hnd'
                        rw [foldl_add_cons]
                        simp only [List.mem_cons] at hnv'
                        have hnyu : uEp G e ≠ y := fun h => hnu' (by simp [h])
                        rcases hnv' with rfl | hyt
                        · have hz' : ∀ (l'' : List (Fin n)), uEp G e ∉ l'' → vEp G e ∉ l'' →
                              l''.foldl (fun acc' z => acc' + if U z && (uEp G e == z || vEp G e == z) then 1 else 0) 0 = 0 := by
                            intro l'' h1' h2'
                            induction l'' with
                            | nil => rfl
                            | cons z tz ihz =>
                                rw [foldl_add_cons, ihz (fun h => h1' (by simp [h])) (fun h => h2' (by simp [h]))]
                                have h1z : uEp G e ≠ z := fun h => h1' (by simp [h])
                                have h2z : vEp G e ≠ z := fun h => h2' (by simp [h])
                                simp [h1z, h2z]
                          rw [hz' ty (fun h => hnu' (by simp [h])) hnd'.1]
                          simp [hnyu]
                        · have hnyv : vEp G e ≠ y := fun h => hnd'.1 (h ▸ hyt)
                          rw [ihy hnd'.2 (fun h => hnu' (by simp [h])) hyt]
                          simp [hnyu, hnyv]
                  rw [hrest t hnd.2 hnd.1 hvt]; simp
              · rcases hv with rfl | hvt
                · have hrest : ∀ (l' : List (Fin n)), l'.Nodup → vEp G e ∉ l' → uEp G e ∈ l' →
                      l'.foldl (fun acc' y => acc' + if U y && (uEp G e == y || vEp G e == y) then 1 else 0) 0
                      = if U (uEp G e) then 1 else 0 := by
                    intro l' hnd' hnv' hnu'
                    induction l' with
                    | nil => cases hnu'
                    | cons y ty ihy =>
                        rw [List.nodup_cons] at hnd'
                        rw [foldl_add_cons]
                        simp only [List.mem_cons] at hnu'
                        have hnyv : vEp G e ≠ y := fun h => hnv' (by simp [h])
                        rcases hnu' with rfl | hyt
                        · have hz' : ∀ (l'' : List (Fin n)), uEp G e ∉ l'' → vEp G e ∉ l'' →
                              l''.foldl (fun acc' z => acc' + if U z && (uEp G e == z || vEp G e == z) then 1 else 0) 0 = 0 := by
                            intro l'' h1' h2'
                            induction l'' with
                            | nil => rfl
                            | cons z tz ihz =>
                                rw [foldl_add_cons, ihz (fun h => h1' (by simp [h])) (fun h => h2' (by simp [h]))]
                                have h1z : uEp G e ≠ z := fun h => h1' (by simp [h])
                                have h2z : vEp G e ≠ z := fun h => h2' (by simp [h])
                                simp [h1z, h2z]
                          rw [hz' ty hnd'.1 (fun h => hnv' (by simp [h]))]
                          simp [hnyv]
                        · have hnyu : uEp G e ≠ y := fun h => hnd'.1 (h ▸ hyt)
                          rw [ihy hnd'.2 (fun h => hnv' (by simp [h])) hyt]
                          simp [hnyu, hnyv]
                  rw [hrest t hnd.2 hnd.1 hut]; simp; omega
                · have hxu : uEp G e ≠ x := fun h => hnd.1 (h ▸ hut)
                  have hxv : vEp G e ≠ x := fun h => hnd.1 (h ▸ hvt)
                  rw [ih hnd.2 hut hvt]; simp [hxu, hxv]
        exact hpair (List.finRange n) (List.nodup_finRange n)
          (List.mem_finRange _) (List.mem_finRange _)
    rw [hswap]
    have hev : ∀ (l : List (Fin E)),
        l.foldl (fun acc e => acc +
          if R e then (if U (uEp G e) then 1 else 0) + (if U (vEp G e) then 1 else 0) else 0) 0 % 2 = 0 := by
      intro l
      induction l with
      | nil => simp
      | cons e t ih =>
          rw [foldl_add_cons]
          cases hRe : R e
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih
          · have hcl := hU_closed e hRe
            simp only [↓reduceIte, hcl]
            cases U (vEp G e) <;> simp <;> omega
    exact hev (List.finRange E)
  have hex_B2 : ∃ v, B₂ v = true ∧ U v = true := by
    by_cases h : ∃ v, B₂ v = true ∧ U v = true
    · exact h
    · exfalso
      have hdisj_U_B2 : ∀ v, B₂ v = true → U v = false := by
        intro v hB2v
        cases hUv : U v
        · rfl
        · exact absurd ⟨v, hB2v, hUv⟩ h
      have hmod_eq : ∀ (l : List (Fin n)),
          l.foldl (fun acc x => acc + if U x then degE G R x else 0) 0 % 2
          = l.foldl (fun acc x => acc + if B₁ x then degE G R x else 0) 0 % 2 := by
        intro l
        induction l with
        | nil => simp
        | cons x t ih =>
            rw [foldl_add_cons, foldl_add_cons]
            cases hB1x : B₁ x
            · cases hUx : U x
              · simp; exact ih
              · have hB2x : B₂ x = false := by
                  cases hb : B₂ x
                  · rfl
                  · have := hdisj_U_B2 x hb; rw [hUx] at this; cases this
                have hBx : B x = false := by rw [hB_part x, hB1x, hB2x]; rfl
                have hevx : degE G R x % 2 = 0 := hD_even x hBx
                simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add]
                omega
            · have hUx := hB1_in_U x hB1x
              simp only [hUx, ↓reduceIte]
              omega
      have heq := hmod_eq (List.finRange n)
      rw [hsum_U_even] at heq
      have hodd : (List.finRange n).foldl (fun acc x => acc + if B₁ x then degE G R x else 0) 0 % 2 = 1 :=
        beq_iff_eq.mp hD_fail
      omega
  obtain ⟨v, hB2v, hUv⟩ := hex_B2
  simp only [U, List.any_eq_true, Bool.and_eq_true] at hUv
  obtain ⟨u, _, hB1u, hruv⟩ := hUv
  obtain ⟨w, hw⟩ := (reachIn_iff_isWalk G R u v).mp hruv
  refine ⟨u, v, w, hB1u, hB2v, isWalk_mono G (fun e hRe => ?_) hw⟩
  simp only [Bool.or_eq_true]
  cases hNe : N e
  · left
    have hDe : D e = true := by
      change xor (N e) (D e) = true at hRe
      rw [hNe] at hRe
      simpa using hRe
    exact hD_merged e hDe
  · right; rfl
private theorem logical_failure_implies_spanning_walk {n E : Nat} (G : FinGraph n E)
    (B B₁ B₂ : Fin n → Bool)
    (hB_part : ∀ v, B v = (B₁ v || B₂ v))
    (hB_disj : ∀ v, !(B₁ v && B₂ v) = true)
    (N : Fin E → Bool)
    (hfail : ufLogicalFailure G B B₁ N = true) :
    ∃ u v w, B₁ u = true ∧ B₂ v = true ∧
      isWalk G (fun e => (mkUFTrace G B N).comp (mkUFTrace G B N).T (uEp G e) (vEp G e) || N e) u v w :=
  general_correction_failure_implies_spanning_walk G B B₁ B₂ hB_part hB_disj N
    (ufDecode G B (syndrome G B N))
    (fun e hDe => reachIn_edge G (ufPeelEdge_in_F G B _ _ e hDe))
    (fun x hBx => ufResidual_interior_even G B N x hBx)
    hfail
private theorem ufRunState_stationary_of_idle {n E : Nat} (G : FinGraph n E) (B σ : Fin n → Bool)
    (t₀ : Nat) (hidle : ∀ v, ufStateActive G B σ (ufRunState G B σ t₀) v = false) :
    ∀ k : Nat, ufRunState G B σ (t₀ + k) = ufRunState G B σ t₀ := by
  have hstep : ∀ t, (∀ v, ufStateActive G B σ (ufRunState G B σ t) v = false) →
      ufRunState G B σ (t + 1) = ufRunState G B σ t := by
    intro t hi
    have hdg0 : ∀ e, ufStateDeltaG G B σ (ufRunState G B σ t) e = 0 := by
      intro e; unfold ufStateDeltaG; split <;> simp [hi]
    have hg_eq : (fun e => min 2 ((ufRunState G B σ t).g e + ufStateDeltaG G B σ (ufRunState G B σ t) e))
        = (ufRunState G B σ t).g := by
      funext e; rw [hdg0 e, Nat.add_zero]
      exact Nat.min_eq_right (ufRunState_g_le_2 G B σ t e)
    change { g := _, F := extendForest G _ (ufRunState G B σ t).F } = ufRunState G B σ t
    cases hst : ufRunState G B σ t with
    | mk g₀ F₀ =>
        simp only [hst] at hg_eq ⊢
        have hF_eq : extendForest G (fun e => (fun e => min 2 (g₀ e + ufStateDeltaG G B σ { g := g₀, F := F₀ } e)) e == 2) F₀ = F₀ := by
          rw [hg_eq]
          apply extendForest_eq_of_covered
          intro e he
          have hfm := ufRunState_full_merged G B σ t e
          rw [hst] at hfm
          exact hfm (beq_iff_eq.mp he)
        simp [hg_eq, hF_eq]
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [← Nat.add_assoc, hstep (t₀ + k) (by rw [ih]; exact hidle), ih]
/-- Two edges `e1 ∈ G1` and `e2 ∈ G2` have identical interior endpoints (via `emb`) and
    identical boundary-incidence flag. -/
def SameIntEp {n1 E1 n2 E2 : Nat} (G1 : FinGraph n1 E1) (B1 : Fin n1 → Bool)
    (G2 : FinGraph n2 E2) (B2 : Fin n2 → Bool) (emb : Fin n1 → Fin n2)
    (e1 : Fin E1) (e2 : Fin E2) : Prop :=
  (∀ v : Fin n1, B1 v = false →
    ((uEp G1 e1 = v ∨ vEp G1 e1 = v) ↔ (uEp G2 e2 = emb v ∨ vEp G2 e2 = emb v))) ∧
  (B1 (uEp G1 e1) || B1 (vEp G1 e1)) = (B2 (uEp G2 e2) || B2 (vEp G2 e2)) ∧
  (B2 (uEp G2 e2) = false → ∃ v : Fin n1, B1 v = false ∧ emb v = uEp G2 e2) ∧
  (B2 (vEp G2 e2) = false → ∃ v : Fin n1, B1 v = false ∧ emb v = vEp G2 e2)
/-- **Exact Union-Find Growth Invariance under Arbitrary Boundary Re-Attachment / Merging**:
    If `G1` and `G2` have matching interior vertices (via `emb`), matching interior syndromes,
    and matching interior-endpoint edge structure (`SameIntEp`)—regardless of how boundary
    vertices are split, merged into super-vertices of arbitrary degree, or re-attached, and
    regardless of parallel boundary-edge collapsing—then at every half-step `t`, the edge
    growth counters `g_t` are identically equal on all corresponding edges (and `0` on
    boundary-to-boundary edges). -/
theorem ufRunState_boundary_invariant {n1 E1 n2 E2 : Nat}
    (G1 : FinGraph n1 E1) (B1 σ1 : Fin n1 → Bool)
    (G2 : FinGraph n2 E2) (B2 σ2 : Fin n2 → Bool)
    (emb : Fin n1 → Fin n2)
    (hemb_int : ∀ v, B1 v = false → B2 (emb v) = false)
    (hemb_inj : ∀ u v, B1 u = false → B1 v = false → emb u = emb v → u = v)
    (hσ_eq : ∀ v, B1 v = false → σ2 (emb v) = σ1 v)
    (hσ2_zero : ∀ u', B2 u' = false → (∀ v, B1 v = false → emb v ≠ u') → σ2 u' = false)
    (hfwd : ∀ e1 : Fin E1, (B1 (uEp G1 e1) = false ∨ B1 (vEp G1 e1) = false) →
      ∃ e2 : Fin E2, SameIntEp G1 B1 G2 B2 emb e1 e2)
    (hbwd : ∀ e2 : Fin E2, (B2 (uEp G2 e2) = false ∨ B2 (vEp G2 e2) = false) →
      ∃ e1 : Fin E1, SameIntEp G1 B1 G2 B2 emb e1 e2) :
    ∀ t : Nat,
      (∀ e1 e2, SameIntEp G1 B1 G2 B2 emb e1 e2 →
        (ufRunState G1 B1 σ1 t).g e1 = (ufRunState G2 B2 σ2 t).g e2) ∧
      (∀ e1, B1 (uEp G1 e1) = true → B1 (vEp G1 e1) = true → (ufRunState G1 B1 σ1 t).g e1 = 0) ∧
      (∀ e2, B2 (uEp G2 e2) = true → B2 (vEp G2 e2) = true → (ufRunState G2 B2 σ2 t).g e2 = 0) := by
  have hactive_bdry1 : ∀ t v, B1 v = true →
      ufStateActive G1 B1 σ1 (ufRunState G1 B1 σ1 t) v = false := by
    intro t v hBv
    unfold ufStateActive
    have hfalse : (List.finRange n1).all (fun w => !reachIn G1 (ufRunState G1 B1 σ1 t).F v w || !B1 w) = false := by
      cases hall : (List.finRange n1).all (fun w => !reachIn G1 (ufRunState G1 B1 σ1 t).F v w || !B1 w)
      · rfl
      · exfalso
        have hv := (List.all_eq_true.mp hall) v (List.mem_finRange v)
        simp [reachIn_refl, hBv] at hv
    simp [hfalse]
  have hactive_bdry2 : ∀ t u, B2 u = true →
      ufStateActive G2 B2 σ2 (ufRunState G2 B2 σ2 t) u = false := by
    intro t u hBu
    unfold ufStateActive
    have hfalse : (List.finRange n2).all (fun w => !reachIn G2 (ufRunState G2 B2 σ2 t).F u w || !B2 w) = false := by
      cases hall : (List.finRange n2).all (fun w => !reachIn G2 (ufRunState G2 B2 σ2 t).F u w || !B2 w)
      · rfl
      · exfalso
        have hu := (List.all_eq_true.mp hall) u (List.mem_finRange u)
        simp [reachIn_refl, hBu] at hu
    simp [hfalse]
  intro t
  induction t with
  | zero => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | succ t ih =>
      obtain ⟨ih_g, ih_b1, ih_b2⟩ := ih
      let st1 := ufRunState G1 B1 σ1 t
      let st2 := ufRunState G2 B2 σ2 t
      let S1 : Fin E1 → Bool := fun e => st1.g e == 2
      let S2 : Fin E2 → Bool := fun e => st2.g e == 2
      have hreach1_eq : ∀ x y, reachIn G1 st1.F x y = reachIn G1 S1 x y := by
        intro x y; apply Bool.eq_iff_iff.mpr; constructor
        · exact reachIn_mono G1 (fun e he => beq_iff_eq.mpr (ufRunState_F_full G1 B1 σ1 t e he))
        · intro h
          obtain ⟨w, hw⟩ := (reachIn_iff_isWalk G1 S1 x y).mp h
          clear h
          induction w generalizing x with
          | nil => cases hw; exact reachIn_refl G1 st1.F y
          | cons e rest ihr =>
              obtain ⟨he, hdir⟩ := hw
              have hfm := ufRunState_full_merged G1 B1 σ1 t e (beq_iff_eq.mp he)
              rcases hdir with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
              · exact reachIn_trans G1 st1.F hfm (ihr _ hr)
              · exact reachIn_trans G1 st1.F (by rw [reachIn_symm]; exact hfm) (ihr _ hr)
      have hreach2_eq : ∀ x y, reachIn G2 st2.F x y = reachIn G2 S2 x y := by
        intro x y; apply Bool.eq_iff_iff.mpr; constructor
        · exact reachIn_mono G2 (fun e he => beq_iff_eq.mpr (ufRunState_F_full G2 B2 σ2 t e he))
        · intro h
          obtain ⟨w, hw⟩ := (reachIn_iff_isWalk G2 S2 x y).mp h
          clear h
          induction w generalizing x with
          | nil => cases hw; exact reachIn_refl G2 st2.F y
          | cons e rest ihr =>
              obtain ⟨he, hdir⟩ := hw
              have hfm := ufRunState_full_merged G2 B2 σ2 t e (beq_iff_eq.mp he)
              rcases hdir with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
              · exact reachIn_trans G2 st2.F hfm (ihr _ hr)
              · exact reachIn_trans G2 st2.F (by rw [reachIn_symm]; exact hfm) (ihr _ hr)
      have hwalk1_to_2 : ∀ (w : List (Fin E1)) (x y : Fin n1),
          isWalk G1 S1 x y w → B1 x = false →
          (∃ b : Fin n2, B2 b = true ∧ reachIn G2 S2 (emb x) b = true) ∨
          (B1 y = false ∧ reachIn G2 S2 (emb x) (emb y) = true) := by
        intro w
        induction w with
        | nil =>
            intro x y hw hBx; cases hw
            exact Or.inr ⟨hBx, reachIn_refl G2 S2 (emb x)⟩
        | cons e rest ihr =>
            intro x y hw hBx
            obtain ⟨heS, hdir⟩ := hw
            have hint_e : B1 (uEp G1 e) = false ∨ B1 (vEp G1 e) = false := by
              rcases hdir with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact Or.inl hBx
              · exact Or.inr hBx
            obtain ⟨e2, hsame⟩ := hfwd e hint_e
            have he2S : S2 e2 = true := by
              simp only [S1, S2, beq_iff_eq] at heS ⊢
              rw [← ih_g e e2 hsame]; exact heS
            have hmem_x : uEp G2 e2 = emb x ∨ vEp G2 e2 = emb x := by
              refine (hsame.1 x hBx).mp ?_
              rcases hdir with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
            have hnext : ∀ (z : Fin n1), (uEp G1 e = x ∧ vEp G1 e = z ∨ vEp G1 e = x ∧ uEp G1 e = z) →
                isWalk G1 S1 z y rest →
                (∃ b : Fin n2, B2 b = true ∧ reachIn G2 S2 (emb x) b = true) ∨
                (B1 y = false ∧ reachIn G2 S2 (emb x) (emb y) = true) := by
              intro z hxz hrest
              cases hBz : B1 z with
              | true =>
                  left
                  have hB1e : (B1 (uEp G1 e) || B1 (vEp G1 e)) = true := by
                    rcases hxz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [hBz]
                  have hB2e : (B2 (uEp G2 e2) || B2 (vEp G2 e2)) = true := by
                    rw [← hsame.2.1]; exact hB1e
                  rcases Bool.or_eq_true_iff.mp hB2e with hBu2 | hBv2
                  · refine ⟨uEp G2 e2, hBu2, ?_⟩
                    rcases hmem_x with hx | hx
                    · rw [← hx]; exact reachIn_refl G2 S2 _
                    · rw [← hx, reachIn_symm]; exact reachIn_edge G2 he2S
                  · refine ⟨vEp G2 e2, hBv2, ?_⟩
                    rcases hmem_x with hx | hx
                    · rw [← hx]; exact reachIn_edge G2 he2S
                    · rw [← hx]; exact reachIn_refl G2 S2 _
              | false =>
                  have hmem_z : uEp G2 e2 = emb z ∨ vEp G2 e2 = emb z := by
                    refine (hsame.1 z hBz).mp ?_
                    rcases hxz with ⟨_, rfl⟩ | ⟨_, rfl⟩
                    · exact Or.inr rfl
                    · exact Or.inl rfl
                  have hr_xz : reachIn G2 S2 (emb x) (emb z) = true := by
                    rcases hmem_x with hx | hx <;> rcases hmem_z with hz | hz
                    · rw [← hx, ← hz]; exact reachIn_refl G2 S2 _
                    · rw [← hx, ← hz]; exact reachIn_edge G2 he2S
                    · rw [← hx, ← hz, reachIn_symm]; exact reachIn_edge G2 he2S
                    · rw [← hx, ← hz]; exact reachIn_refl G2 S2 _
                  rcases ihr z y hrest hBz with ⟨b, hBb, hrb⟩ | ⟨hBy, hry⟩
                  · exact Or.inl ⟨b, hBb, reachIn_trans G2 S2 hr_xz hrb⟩
                  · exact Or.inr ⟨hBy, reachIn_trans G2 S2 hr_xz hry⟩
            rcases hdir with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
            · exact hnext (vEp G1 e) (Or.inl ⟨rfl, rfl⟩) hr
            · exact hnext (uEp G1 e) (Or.inr ⟨rfl, rfl⟩) hr
      have hwalk2_to_1 : ∀ (w : List (Fin E2)) (x : Fin n1) (y' : Fin n2),
          isWalk G2 S2 (emb x) y' w → B1 x = false →
          (∃ b : Fin n1, B1 b = true ∧ reachIn G1 S1 x b = true) ∨
          (∃ y : Fin n1, B1 y = false ∧ emb y = y' ∧ reachIn G1 S1 x y = true) := by
        intro w
        induction w with
        | nil =>
            intro x y' hw hBx; cases hw
            exact Or.inr ⟨x, hBx, rfl, reachIn_refl G1 S1 x⟩
        | cons e2 rest ihr =>
            intro x y' hw hBx
            obtain ⟨he2S, hdir⟩ := hw
            have hint_e2 : B2 (uEp G2 e2) = false ∨ B2 (vEp G2 e2) = false := by
              rcases hdir with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inl (h1 ▸ hemb_int x hBx)
              · exact Or.inr (h1 ▸ hemb_int x hBx)
            obtain ⟨e1, hsame⟩ := hbwd e2 hint_e2
            have he1S : S1 e1 = true := by
              simp only [S1, S2, beq_iff_eq] at he2S ⊢
              rw [ih_g e1 e2 hsame]; exact he2S
            have hmem_x : uEp G1 e1 = x ∨ vEp G1 e1 = x := by
              refine (hsame.1 x hBx).mpr ?_
              rcases hdir with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inl h1
              · exact Or.inr h1
            have hnext : ∀ (z' : Fin n2),
                (uEp G2 e2 = emb x ∧ vEp G2 e2 = z' ∨ vEp G2 e2 = emb x ∧ uEp G2 e2 = z') →
                isWalk G2 S2 z' y' rest →
                (∃ b : Fin n1, B1 b = true ∧ reachIn G1 S1 x b = true) ∨
                (∃ y : Fin n1, B1 y = false ∧ emb y = y' ∧ reachIn G1 S1 x y = true) := by
              intro z' hxz' hrest
              cases hBz' : B2 z' with
              | true =>
                  left
                  have hB2e : (B2 (uEp G2 e2) || B2 (vEp G2 e2)) = true := by
                    rcases hxz' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [hBz']
                  have hB1e : (B1 (uEp G1 e1) || B1 (vEp G1 e1)) = true := by
                    rw [hsame.2.1]; exact hB2e
                  rcases Bool.or_eq_true_iff.mp hB1e with hBu1 | hBv1
                  · refine ⟨uEp G1 e1, hBu1, ?_⟩
                    rcases hmem_x with hx | hx
                    · rw [← hx]; exact reachIn_refl G1 S1 _
                    · rw [← hx, reachIn_symm]; exact reachIn_edge G1 he1S
                  · refine ⟨vEp G1 e1, hBv1, ?_⟩
                    rcases hmem_x with hx | hx
                    · rw [← hx]; exact reachIn_edge G1 he1S
                    · rw [← hx]; exact reachIn_refl G1 S1 _
              | false =>
                  have hex_z : ∃ z : Fin n1, B1 z = false ∧ emb z = z' := by
                    rcases hxz' with ⟨_, rfl⟩ | ⟨_, rfl⟩
                    · exact hsame.2.2.2 hBz'
                    · exact hsame.2.2.1 hBz'
                  obtain ⟨z, hBz, rfl⟩ := hex_z
                  have hmem_z : uEp G1 e1 = z ∨ vEp G1 e1 = z := by
                    refine (hsame.1 z hBz).mpr ?_
                    rcases hxz' with ⟨_, h2⟩ | ⟨_, h2⟩
                    · exact Or.inr h2
                    · exact Or.inl h2
                  have hr_xz : reachIn G1 S1 x z = true := by
                    rcases hmem_x with hx | hx <;> rcases hmem_z with hz | hz
                    · rw [← hx, ← hz]; exact reachIn_refl G1 S1 _
                    · rw [← hx, ← hz]; exact reachIn_edge G1 he1S
                    · rw [← hx, ← hz, reachIn_symm]; exact reachIn_edge G1 he1S
                    · rw [← hx, ← hz]; exact reachIn_refl G1 S1 _
                  rcases ihr z y' hrest hBz with ⟨b, hBb, hrb⟩ | ⟨y, hBy, hy', hry⟩
                  · exact Or.inl ⟨b, hBb, reachIn_trans G1 S1 hr_xz hrb⟩
                  · exact Or.inr ⟨y, hBy, hy', reachIn_trans G1 S1 hr_xz hry⟩
            rcases hdir with ⟨h1, hr⟩ | ⟨h1, hr⟩
            · exact hnext (vEp G2 e2) (Or.inl ⟨h1, rfl⟩) hr
            · exact hnext (uEp G2 e2) (Or.inr ⟨h1, rfl⟩) hr
      have hbfree_iff : ∀ v : Fin n1, B1 v = false →
          ((List.finRange n1).all (fun w => !reachIn G1 st1.F v w || !B1 w) = true ↔
           (List.finRange n2).all (fun w' => !reachIn G2 st2.F (emb v) w' || !B2 w') = true) := by
        intro v hBv
        simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', hreach1_eq, hreach2_eq]
        constructor
        · intro h1 w' _
          cases hBw' : B2 w' with
          | false => exact Or.inr rfl
          | true =>
              left
              cases hr : reachIn G2 S2 (emb v) w' with
              | false => rfl
              | true =>
                  exfalso
                  obtain ⟨w, hw⟩ := (reachIn_iff_isWalk G2 S2 (emb v) w').mp hr
                  rcases hwalk2_to_1 w v w' hw hBv with ⟨b, hBb, hrb⟩ | ⟨y, hBy, rfl, _⟩
                  · rcases h1 b (List.mem_finRange b) with hnr | hnb
                    · rw [hrb] at hnr; cases hnr
                    · rw [hBb] at hnb; cases hnb
                  · have := hemb_int y hBy; rw [hBw'] at this; cases this
        · intro h2 w _
          cases hBw : B1 w with
          | false => exact Or.inr rfl
          | true =>
              left
              cases hr : reachIn G1 S1 v w with
              | false => rfl
              | true =>
                  exfalso
                  obtain ⟨wl, hwl⟩ := (reachIn_iff_isWalk G1 S1 v w).mp hr
                  rcases hwalk1_to_2 wl v w hwl hBv with ⟨b, hBb, hrb⟩ | ⟨hBy, _⟩
                  · rcases h2 b (List.mem_finRange b) with hnr | hnb
                    · rw [hrb] at hnr; cases hnr
                    · rw [hBb] at hnb; cases hnb
                  · rw [hBw] at hBy; cases hBy
      have hact_eq : ∀ v : Fin n1, B1 v = false →
          ufStateActive G1 B1 σ1 st1 v = ufStateActive G2 B2 σ2 st2 (emb v) := by
        intro v hBv
        unfold ufStateActive
        cases hbf1 : (List.finRange n1).all (fun w => !reachIn G1 st1.F v w || !B1 w) with
        | false =>
            have hbf2 : (List.finRange n2).all (fun w' => !reachIn G2 st2.F (emb v) w' || !B2 w') = false := by
              cases h2 : (List.finRange n2).all (fun w' => !reachIn G2 st2.F (emb v) w' || !B2 w')
              · rfl
              · have := (hbfree_iff v hBv).mpr h2; rw [hbf1] at this; cases this
            simp [hbf2]
        | true =>
            have hbf2 := (hbfree_iff v hBv).mp hbf1
            simp only [hbf2, Bool.true_and]
            have hcomp_noB1 : ∀ w, reachIn G1 S1 v w = true → B1 w = false := by
              intro w hr
              have hall := (List.all_eq_true.mp hbf1) w (List.mem_finRange w)
              rw [hreach1_eq] at hall; simp [hr] at hall; exact hall
            have hcomp_noB2 : ∀ w', reachIn G2 S2 (emb v) w' = true → B2 w' = false := by
              intro w' hr
              have hall := (List.all_eq_true.mp hbf2) w' (List.mem_finRange w')
              rw [hreach2_eq] at hall; simp [hr] at hall; exact hall
            have hreach_emb : ∀ w : Fin n1, reachIn G1 S1 v w = true → reachIn G2 S2 (emb v) (emb w) = true := by
              intro w hr
              obtain ⟨wl, hwl⟩ := (reachIn_iff_isWalk G1 S1 v w).mp hr
              rcases hwalk1_to_2 wl v w hwl hBv with ⟨b, hBb, hrb⟩ | ⟨_, hr2⟩
              · have := hcomp_noB2 b hrb; rw [hBb] at this; cases this
              · exact hr2
            have hreach_pre : ∀ w' : Fin n2, reachIn G2 S2 (emb v) w' = true →
                ∃ w : Fin n1, B1 w = false ∧ emb w = w' ∧ reachIn G1 S1 v w = true := by
              intro w' hr
              obtain ⟨wl, hwl⟩ := (reachIn_iff_isWalk G2 S2 (emb v) w').mp hr
              rcases hwalk2_to_1 wl v w' hwl hBv with ⟨b, hBb, hrb⟩ | h
              · have := hcomp_noB1 b hrb; rw [hBb] at this; cases this
              · exact h
            let localList1 := (List.finRange n1).filter (fun w => reachIn G1 st1.F v w && σ1 w)
            let localList2 := (List.finRange n2).filter (fun w' => reachIn G2 st2.F (emb v) w' && σ2 w')
            have hcard_eq : cardV (fun w => reachIn G1 st1.F v w && σ1 w) =
                            cardV (fun w' => reachIn G2 st2.F (emb v) w' && σ2 w') := by
              simp only [cardV, List.countP_eq_length_filter]
              change localList1.length = localList2.length
              have hnd_filt : ∀ {α : Type} (p : α → Bool) (l : List α), l.Nodup → (l.filter p).Nodup := by
                intro α p l
                induction l with
                | nil => intro _; simp
                | cons a t ih =>
                    intro hnd; rw [List.nodup_cons] at hnd
                    cases hp : p a
                    · simp only [List.filter_cons, hp]; exact ih hnd.2
                    · simp only [List.filter_cons, hp, ↓reduceIte, List.nodup_cons]
                      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih hnd.2⟩
              have hnd1 : localList1.Nodup := hnd_filt _ _ (List.nodup_finRange n1)
              have hnd2 : localList2.Nodup := hnd_filt _ _ (List.nodup_finRange n2)
              have hmap_nd : (localList1.map emb).Nodup := by
                have hnd_gen : ∀ (ls : List (Fin n1)), ls.Nodup → (∀ w ∈ ls, B1 w = false) → (ls.map emb).Nodup := by
                  intro ls hnd hB
                  induction ls with
                  | nil => simp
                  | cons a tl ihls =>
                      rw [List.nodup_cons] at hnd
                      simp only [List.map_cons, List.nodup_cons]
                      refine ⟨fun hm => ?_, ihls hnd.2 (fun w hw => hB w (List.mem_cons_of_mem a hw))⟩
                      obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
                      have hEq := hemb_inj b a (hB b (List.mem_cons_of_mem a hb)) (hB a (List.mem_cons_self ..)) hba
                      exact hnd.1 (hEq ▸ hb)
                exact hnd_gen localList1 hnd1 (fun w hw => by
                  have hf := (List.mem_filter.mp hw).2
                  simp only [Bool.and_eq_true, hreach1_eq] at hf
                  exact hcomp_noB1 w hf.1)
              have hsub1 : ∀ w', w' ∈ localList1.map emb → w' ∈ localList2 := by
                intro w' hm
                obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
                have hf := (List.mem_filter.mp hw).2
                simp only [Bool.and_eq_true, hreach1_eq] at hf
                have hBw := hcomp_noB1 w hf.1
                exact List.mem_filter.mpr ⟨List.mem_finRange _, by
                  simp only [Bool.and_eq_true, hreach2_eq]
                  exact ⟨hreach_emb w hf.1, by rw [hσ_eq w hBw]; exact hf.2⟩⟩
              have hsub2 : ∀ w', w' ∈ localList2 → w' ∈ localList1.map emb := by
                intro w' hm
                have hf := (List.mem_filter.mp hm).2
                simp only [Bool.and_eq_true, hreach2_eq] at hf
                obtain ⟨w, hBw, rfl, hr1⟩ := hreach_pre w' hf.1
                exact List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨List.mem_finRange w, by
                  simp only [Bool.and_eq_true, hreach1_eq]
                  exact ⟨hr1, by rw [← hσ_eq w hBw]; exact hf.2⟩⟩, rfl⟩
              have hnd_le : ∀ {α : Type} [DecidableEq α] (l₁ l₂ : List α),
                  l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length := by
                intro α _ l₁
                induction l₁ with
                | nil => intro _ _ _; exact Nat.zero_le _
                | cons a t ih =>
                    intro l₂ hnd hsub
                    rw [List.nodup_cons] at hnd
                    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
                    have hsub' : ∀ x, x ∈ t → x ∈ l₂.erase a := by
                      intro x hx
                      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
                      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
                    have hlt := ih (l₂.erase a) hnd.2 hsub'
                    have herase : (l₂.erase a).length + 1 = l₂.length := by
                      rw [List.length_erase_of_mem ha]
                      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
                      omega
                    simp only [List.length_cons]; omega
              have hle1 : (localList1.map emb).length ≤ localList2.length := hnd_le _ _ hmap_nd hsub1
              have hle2 : localList2.length ≤ (localList1.map emb).length := hnd_le _ _ hnd2 hsub2
              rw [List.length_map] at hle1 hle2
              omega
            rw [hcard_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro e1 e2 hsame
        change min 2 (st1.g e1 + ufStateDeltaG G1 B1 σ1 st1 e1) =
               min 2 (st2.g e2 + ufStateDeltaG G2 B2 σ2 st2 e2)
        rw [ih_g e1 e2 hsame]
        congr 2
        unfold ufStateDeltaG
        cases hBu1 : B1 (uEp G1 e1) <;> cases hBv1 : B1 (vEp G1 e1)
        · -- Both endpoints of e1 are interior
          have hB1e : (B1 (uEp G1 e1) || B1 (vEp G1 e1)) = false := by simp [hBu1, hBv1]
          have hB2e : (B2 (uEp G2 e2) || B2 (vEp G2 e2)) = false := by rw [← hsame.2.1]; exact hB1e
          have hBu2 : B2 (uEp G2 e2) = false := by cases h : B2 (uEp G2 e2) <;> simp_all
          have hBv2 : B2 (vEp G2 e2) = false := by cases h : B2 (vEp G2 e2) <;> simp_all
          have hu_mem := (hsame.1 (uEp G1 e1) hBu1).mp (Or.inl rfl)
          have hv_mem := (hsame.1 (vEp G1 e1) hBv1).mp (Or.inr rfl)
          have hne_uv : emb (uEp G1 e1) ≠ emb (vEp G1 e1) := fun h => G1.ep_ne e1 (hemb_inj _ _ hBu1 hBv1 h)
          have hpair : (uEp G2 e2 = emb (uEp G1 e1) ∧ vEp G2 e2 = emb (vEp G1 e1)) ∨
                       (uEp G2 e2 = emb (vEp G1 e1) ∧ vEp G2 e2 = emb (uEp G1 e1)) := by
            rcases hu_mem with h1 | h1 <;> rcases hv_mem with h2 | h2
            · exact absurd (h1.symm.trans h2) hne_uv
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h2, h1⟩
            · exact absurd (h1.symm.trans h2) hne_uv
          have ha_sum : (if ufStateActive G1 B1 σ1 st1 (uEp G1 e1) then 1 else 0) +
                        (if ufStateActive G1 B1 σ1 st1 (vEp G1 e1) then 1 else 0) =
                        (if ufStateActive G2 B2 σ2 st2 (uEp G2 e2) then 1 else 0) +
                        (if ufStateActive G2 B2 σ2 st2 (vEp G2 e2) then 1 else 0) := by
            rw [hact_eq _ hBu1, hact_eq _ hBv1]
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2, Nat.add_comm]
          by_cases hact_any : ufStateActive G1 B1 σ1 st1 (uEp G1 e1) = true ∨
                              ufStateActive G1 B1 σ1 st1 (vEp G1 e1) = true
          · -- At least one endpoint is active (hence boundary-free), so reachIn agrees!
            have hreach_uv : reachIn G1 st1.F (uEp G1 e1) (vEp G1 e1) =
                             reachIn G2 st2.F (uEp G2 e2) (vEp G2 e2) := by
              rw [hreach1_eq, hreach2_eq]
              have hreach_sym_pair : reachIn G2 S2 (uEp G2 e2) (vEp G2 e2) =
                                     reachIn G2 S2 (emb (uEp G1 e1)) (emb (vEp G1 e1)) := by
                rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h1, h2]
                · rw [h1, h2, reachIn_symm]
              rw [hreach_sym_pair]
              apply Bool.eq_iff_iff.mpr
              rcases hact_any with ha | ha
              · have hbf1 : (List.finRange n1).all (fun w => !reachIn G1 st1.F (uEp G1 e1) w || !B1 w) = true :=
                  (Bool.and_eq_true _ _ |>.mp ha).1
                have hbf2 := (hbfree_iff _ hBu1).mp hbf1
                constructor
                · intro hr1
                  obtain ⟨wl, hwl⟩ := (reachIn_iff_isWalk G1 S1 _ _).mp hr1
                  rcases hwalk1_to_2 wl _ _ hwl hBu1 with ⟨b, hBb, hrb⟩ | ⟨_, hr2⟩
                  · have hall := (List.all_eq_true.mp hbf2) b (List.mem_finRange b)
                    rw [hreach2_eq] at hall; simp [hrb, hBb] at hall
                  · exact hr2
                · intro hr2
                  obtain ⟨wl, hwl⟩ := (reachIn_iff_isWalk G2 S2 _ _).mp hr2
                  rcases hwalk2_to_1 wl _ _ hwl hBu1 with ⟨b, hBb, hrb⟩ | ⟨y, hBy, hy, hr1⟩
                  · have hall := (List.all_eq_true.mp hbf1) b (List.mem_finRange b)
                    rw [hreach1_eq] at hall; simp [hrb, hBb] at hall
                  · rw [← hemb_inj y (vEp G1 e1) hBy hBv1 hy]; exact hr1
              · have hbf1 : (List.finRange n1).all (fun w => !reachIn G1 st1.F (vEp G1 e1) w || !B1 w) = true :=
                  (Bool.and_eq_true _ _ |>.mp ha).1
                have hbf2 := (hbfree_iff _ hBv1).mp hbf1
                rw [reachIn_symm G1 S1, reachIn_symm G2 S2]
                constructor
                · intro hr1
                  obtain ⟨wl, hwl⟩ := (reachIn_iff_isWalk G1 S1 _ _).mp hr1
                  rcases hwalk1_to_2 wl _ _ hwl hBv1 with ⟨b, hBb, hrb⟩ | ⟨_, hr2⟩
                  · have hall := (List.all_eq_true.mp hbf2) b (List.mem_finRange b)
                    rw [hreach2_eq] at hall; simp [hrb, hBb] at hall
                  · exact hr2
                · intro hr2
                  obtain ⟨wl, hwl⟩ := (reachIn_iff_isWalk G2 S2 _ _).mp hr2
                  rcases hwalk2_to_1 wl _ _ hwl hBv1 with ⟨b, hBb, hrb⟩ | ⟨y, hBy, hy, hr1⟩
                  · have hall := (List.all_eq_true.mp hbf1) b (List.mem_finRange b)
                    rw [hreach1_eq] at hall; simp [hrb, hBb] at hall
                  · rw [← hemb_inj y (uEp G1 e1) hBy hBu1 hy]; exact hr1
            rw [hreach_uv, ha_sum]
          · have hu0 : ufStateActive G1 B1 σ1 st1 (uEp G1 e1) = false := by
              cases h : ufStateActive G1 B1 σ1 st1 (uEp G1 e1)
              · rfl
              · exact absurd (Or.inl h) hact_any
            have hv0 : ufStateActive G1 B1 σ1 st1 (vEp G1 e1) = false := by
              cases h : ufStateActive G1 B1 σ1 st1 (vEp G1 e1)
              · rfl
              · exact absurd (Or.inr h) hact_any
            rw [← ha_sum]; simp [hu0, hv0]
        · -- uEp interior, vEp boundary
          have hB1e : (B1 (uEp G1 e1) || B1 (vEp G1 e1)) = true := by simp [hBv1]
          have hB2e : (B2 (uEp G2 e2) || B2 (vEp G2 e2)) = true := by rw [← hsame.2.1]; exact hB1e
          have hu_mem := (hsame.1 (uEp G1 e1) hBu1).mp (Or.inl rfl)
          have hB2u : B2 (emb (uEp G1 e1)) = false := hemb_int _ hBu1
          have hpair : (uEp G2 e2 = emb (uEp G1 e1) ∧ B2 (vEp G2 e2) = true) ∨
                       (vEp G2 e2 = emb (uEp G1 e1) ∧ B2 (uEp G2 e2) = true) := by
            rcases hu_mem with h1 | h1
            · rw [h1, hB2u] at hB2e; exact Or.inl ⟨h1, by simpa using hB2e⟩
            · rw [h1, hB2u] at hB2e; exact Or.inr ⟨h1, by simpa using hB2e⟩
          have hv0 : ufStateActive G1 B1 σ1 st1 (vEp G1 e1) = false := hactive_bdry1 t (vEp G1 e1) hBv1
          cases ha : ufStateActive G1 B1 σ1 st1 (uEp G1 e1) with
          | false =>
              have ha2 : ufStateActive G2 B2 σ2 st2 (emb (uEp G1 e1)) = false := by
                rw [← hact_eq _ hBu1]; exact ha
              rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hbd2 : ufStateActive G2 B2 σ2 st2 (vEp G2 e2) = false := hactive_bdry2 t _ h2
                simp [ha, hv0, h1, ha2, hbd2]
              · have hbd2 : ufStateActive G2 B2 σ2 st2 (uEp G2 e2) = false := hactive_bdry2 t _ h2
                simp [ha, hv0, h1, ha2, hbd2]
          | true =>
              have hbf1 : (List.finRange n1).all (fun w => !reachIn G1 st1.F (uEp G1 e1) w || !B1 w) = true :=
                (Bool.and_eq_true _ _ |>.mp ha).1
              have hbf2 := (hbfree_iff _ hBu1).mp hbf1
              have hnr1 : reachIn G1 st1.F (uEp G1 e1) (vEp G1 e1) = false := by
                have hall := (List.all_eq_true.mp hbf1) (vEp G1 e1) (List.mem_finRange _)
                simp [hBv1] at hall; exact hall
              have ha2 : ufStateActive G2 B2 σ2 st2 (emb (uEp G1 e1)) = true := by
                rw [← hact_eq _ hBu1]; exact ha
              rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hnr2 : reachIn G2 st2.F (uEp G2 e2) (vEp G2 e2) = false := by
                  rw [h1]
                  have hall := (List.all_eq_true.mp hbf2) (vEp G2 e2) (List.mem_finRange _)
                  simp [h2] at hall; exact hall
                have hbd2 : ufStateActive G2 B2 σ2 st2 (vEp G2 e2) = false := hactive_bdry2 t _ h2
                rw [hnr1, hnr2]; simp [ha, hv0, h1, ha2, hbd2]
              · have hnr2 : reachIn G2 st2.F (uEp G2 e2) (vEp G2 e2) = false := by
                  rw [reachIn_symm, h1]
                  have hall := (List.all_eq_true.mp hbf2) (uEp G2 e2) (List.mem_finRange _)
                  simp [h2] at hall; exact hall
                have hbd2 : ufStateActive G2 B2 σ2 st2 (uEp G2 e2) = false := hactive_bdry2 t _ h2
                rw [hnr1, hnr2]; simp [ha, hv0, h1, ha2, hbd2]
        · -- uEp boundary, vEp interior
          have hB1e : (B1 (uEp G1 e1) || B1 (vEp G1 e1)) = true := by simp [hBu1]
          have hB2e : (B2 (uEp G2 e2) || B2 (vEp G2 e2)) = true := by rw [← hsame.2.1]; exact hB1e
          have hv_mem := (hsame.1 (vEp G1 e1) hBv1).mp (Or.inr rfl)
          have hB2v : B2 (emb (vEp G1 e1)) = false := hemb_int _ hBv1
          have hpair : (uEp G2 e2 = emb (vEp G1 e1) ∧ B2 (vEp G2 e2) = true) ∨
                       (vEp G2 e2 = emb (vEp G1 e1) ∧ B2 (uEp G2 e2) = true) := by
            rcases hv_mem with h1 | h1
            · rw [h1, hB2v] at hB2e; exact Or.inl ⟨h1, by simpa using hB2e⟩
            · rw [h1, hB2v] at hB2e; exact Or.inr ⟨h1, by simpa using hB2e⟩
          have hu0 : ufStateActive G1 B1 σ1 st1 (uEp G1 e1) = false := hactive_bdry1 t (uEp G1 e1) hBu1
          cases ha : ufStateActive G1 B1 σ1 st1 (vEp G1 e1) with
          | false =>
              have ha2 : ufStateActive G2 B2 σ2 st2 (emb (vEp G1 e1)) = false := by
                rw [← hact_eq _ hBv1]; exact ha
              rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hbd2 : ufStateActive G2 B2 σ2 st2 (vEp G2 e2) = false := hactive_bdry2 t _ h2
                simp [ha, hu0, h1, ha2, hbd2]
              · have hbd2 : ufStateActive G2 B2 σ2 st2 (uEp G2 e2) = false := hactive_bdry2 t _ h2
                simp [ha, hu0, h1, ha2, hbd2]
          | true =>
              have hbf1 : (List.finRange n1).all (fun w => !reachIn G1 st1.F (vEp G1 e1) w || !B1 w) = true :=
                (Bool.and_eq_true _ _ |>.mp ha).1
              have hbf2 := (hbfree_iff _ hBv1).mp hbf1
              have hnr1 : reachIn G1 st1.F (uEp G1 e1) (vEp G1 e1) = false := by
                rw [reachIn_symm]
                have hall := (List.all_eq_true.mp hbf1) (uEp G1 e1) (List.mem_finRange _)
                simp [hBu1] at hall; exact hall
              have ha2 : ufStateActive G2 B2 σ2 st2 (emb (vEp G1 e1)) = true := by
                rw [← hact_eq _ hBv1]; exact ha
              rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hnr2 : reachIn G2 st2.F (uEp G2 e2) (vEp G2 e2) = false := by
                  rw [h1]
                  have hall := (List.all_eq_true.mp hbf2) (vEp G2 e2) (List.mem_finRange _)
                  simp [h2] at hall; exact hall
                have hbd2 : ufStateActive G2 B2 σ2 st2 (vEp G2 e2) = false := hactive_bdry2 t _ h2
                rw [hnr1, hnr2]; simp [ha, hu0, h1, ha2, hbd2]
              · have hnr2 : reachIn G2 st2.F (uEp G2 e2) (vEp G2 e2) = false := by
                  rw [reachIn_symm, h1]
                  have hall := (List.all_eq_true.mp hbf2) (uEp G2 e2) (List.mem_finRange _)
                  simp [h2] at hall; exact hall
                have hbd2 : ufStateActive G2 B2 σ2 st2 (uEp G2 e2) = false := hactive_bdry2 t _ h2
                rw [hnr1, hnr2]; simp [ha, hu0, h1, ha2, hbd2]
        · -- Both endpoints of e1 are boundary => both endpoints of e2 are boundary
          have hBu2 : B2 (uEp G2 e2) = true := by
            cases h : B2 (uEp G2 e2)
            · exfalso; obtain ⟨v, hBv, hv⟩ := hsame.2.2.1 h
              rcases (hsame.1 v hBv).mpr (Or.inl hv.symm) with h1 | h1
              · rw [h1] at hBu1; rw [hBv] at hBu1; cases hBu1
              · rw [h1] at hBv1; rw [hBv] at hBv1; cases hBv1
            · rfl
          have hBv2 : B2 (vEp G2 e2) = true := by
            cases h : B2 (vEp G2 e2)
            · exfalso; obtain ⟨v, hBv, hv⟩ := hsame.2.2.2 h
              rcases (hsame.1 v hBv).mpr (Or.inr hv.symm) with h1 | h1
              · rw [h1] at hBu1; rw [hBv] at hBu1; cases hBu1
              · rw [h1] at hBv1; rw [hBv] at hBv1; cases hBv1
            · rfl
          have hu1 : ufStateActive G1 B1 σ1 st1 (uEp G1 e1) = false := hactive_bdry1 t _ hBu1
          have hv1 : ufStateActive G1 B1 σ1 st1 (vEp G1 e1) = false := hactive_bdry1 t _ hBv1
          have hu2 : ufStateActive G2 B2 σ2 st2 (uEp G2 e2) = false := hactive_bdry2 t _ hBu2
          have hv2 : ufStateActive G2 B2 σ2 st2 (vEp G2 e2) = false := hactive_bdry2 t _ hBv2
          simp [hu1, hv1, hu2, hv2]
      · intro e1 hBu1 hBv1
        change min 2 (st1.g e1 + ufStateDeltaG G1 B1 σ1 st1 e1) = 0
        rw [ih_b1 e1 hBu1 hBv1]
        unfold ufStateDeltaG
        have hu1 : ufStateActive G1 B1 σ1 st1 (uEp G1 e1) = false := hactive_bdry1 t _ hBu1
        have hv1 : ufStateActive G1 B1 σ1 st1 (vEp G1 e1) = false := hactive_bdry1 t _ hBv1
        simp [hu1, hv1]
      · intro e2 hBu2 hBv2
        change min 2 (st2.g e2 + ufStateDeltaG G2 B2 σ2 st2 e2) = 0
        rw [ih_b2 e2 hBu2 hBv2]
        unfold ufStateDeltaG
        have hu2 : ufStateActive G2 B2 σ2 st2 (uEp G2 e2) = false := hactive_bdry2 t _ hBu2
        have hv2 : ufStateActive G2 B2 σ2 st2 (vEp G2 e2) = false := hactive_bdry2 t _ hBv2
        simp [hu2, hv2]
end UFDecoder
section S1SurfaceCode
private theorem filter_length_le_one {α : Type} (l : List α) (hnd : l.Nodup) (p : α → Bool)
    (huniq : ∀ a b, a ∈ l → b ∈ l → p a = true → p b = true → a = b) :
    (l.filter p).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.filter_cons]
      cases hpa : p a
      · exact ih hnd.2 (fun x y hx hy hpx hpy =>
          huniq x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) hpx hpy)
      · have hfilt : t.filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hxt
          cases hpx : p x
          · simp
          · exfalso
            have heq := huniq a x (by simp) (List.mem_cons_of_mem a hxt) hpa hpx
            subst heq; exact hnd.1 hxt
        rw [hfilt]; simp
private theorem filter_or_length_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.filter_cons]
      cases p a <;> cases q a <;> simp <;> omega
private theorem filter_mono_length {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.filter_cons]
      have iht := ih (fun x hx hpx => h x (List.mem_cons_of_mem a hx) hpx)
      cases hpa : p a
      · cases q a <;> simp <;> omega
      · have hqa := h a (by simp) hpa
        simp [hqa]; omega
private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] (l₁ l₂ : List α)
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
      rw [List.nodup_cons] at hnd
      have ha : a ∈ l₂ := hsub a (by simp)
      let l₂' := l₂.erase a
      have hlen : l₂'.length + 1 = l₂.length := by
        dsimp only [l₂']
        rw [List.length_erase_of_mem ha]
        have hpos : 0 < l₂.length := List.length_pos_of_mem ha
        omega
      have hsub' : ∀ x ∈ t, x ∈ l₂' := by
        intro x hxt
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hxt)
        exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem a hxt))
      have := ih l₂' hnd.2 hsub'
      simp; omega
private theorem nodup_flatMap_of_inj {α β : Type} (l : List α) (f : α → List β)
    (hnd : l.Nodup)
    (hndf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ b, b ∈ f a₁ → b ∉ f a₂) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hndf a (by simp),
        ih hnd.2 (fun x hx => hndf x (List.mem_cons_of_mem a hx))
          (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne),
        ?_⟩
      intro b hba b' hbt hbb'
      subst hbb'
      rw [List.mem_flatMap] at hbt
      obtain ⟨a₂, ha₂t, hba₂⟩ := hbt
      have hne : a ≠ a₂ := fun h => hnd.1 (h ▸ ha₂t)
      exact hdisj a (by simp) a₂ (List.mem_cons_of_mem a ha₂t) hne b hba hba₂
/-- Number of grid coordinates `(x, y, t) ∈ {0..d}³` for the `[[d², 1, d]]` surface code `Z`-memory experiment. -/
def s1NumVerts (d : Nat) : Nat := (d + 1) * (d + 1) * (d + 1)
private theorem s1NumVerts_pos (d : Nat) : 0 < s1NumVerts d := by
  unfold s1NumVerts
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos d)) (Nat.succ_pos d)
def s1EncodeNat (d x y t : Nat) : Nat := (x * (d + 1) + y) * (d + 1) + t
private theorem s1EncodeNat_lt (d x y t : Nat) (hx : x ≤ d) (hy : y ≤ d) (ht : t ≤ d) :
    s1EncodeNat d x y t < s1NumVerts d := by
  unfold s1EncodeNat s1NumVerts
  have h1 : x * (d + 1) + y < (d + 1) * (d + 1) := by
    have : x * (d + 1) + y ≤ d * (d + 1) + d := Nat.add_le_add (Nat.mul_le_mul_right _ hx) hy
    have hmul : (d + 1) * (d + 1) = d * (d + 1) + (d + 1) := by rw [Nat.succ_mul]
    omega
  have h2 : (x * (d + 1) + y) * (d + 1) + t < ((x * (d + 1) + y) + 1) * (d + 1) := by
    rw [Nat.succ_mul]; omega
  have h3 : ((x * (d + 1) + y) + 1) * (d + 1) ≤ (d + 1) * (d + 1) * (d + 1) :=
    Nat.mul_le_mul_right (d + 1) h1
  omega
def s1EncodeV (d x y t : Nat) (hx : x ≤ d) (hy : y ≤ d) (ht : t ≤ d) : Fin (s1NumVerts d) :=
  ⟨s1EncodeNat d x y t, s1EncodeNat_lt d x y t hx hy ht⟩
def s1VertX (d : Nat) (v : Fin (s1NumVerts d)) : Nat := v.val / ((d + 1) * (d + 1))
def s1VertY (d : Nat) (v : Fin (s1NumVerts d)) : Nat := (v.val / (d + 1)) % (d + 1)
def s1VertT (d : Nat) (v : Fin (s1NumVerts d)) : Nat := v.val % (d + 1)
private theorem s1VertT_encode (d x y t : Nat) (hx : x ≤ d) (hy : y ≤ d) (ht : t ≤ d) :
    s1VertT d (s1EncodeV d x y t hx hy ht) = t := by
  simp only [s1VertT, s1EncodeV, s1EncodeNat]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)
private theorem s1VertY_encode (d x y t : Nat) (hx : x ≤ d) (hy : y ≤ d) (ht : t ≤ d) :
    s1VertY d (s1EncodeV d x y t hx hy ht) = y := by
  unfold s1VertY s1EncodeV s1EncodeNat
  have hdiv : ((x * (d + 1) + y) * (d + 1) + t) / (d + 1) = x * (d + 1) + y := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos d), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [hdiv, Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)
private theorem s1VertX_encode (d x y t : Nat) (hx : x ≤ d) (hy : y ≤ d) (ht : t ≤ d) :
    s1VertX d (s1EncodeV d x y t hx hy ht) = x := by
  unfold s1VertX s1EncodeV s1EncodeNat
  have hdiv1 : ((x * (d + 1) + y) * (d + 1) + t) / ((d + 1) * (d + 1)) =
      (((x * (d + 1) + y) * (d + 1) + t) / (d + 1)) / (d + 1) := by
    rw [Nat.div_div_eq_div_mul]
  rw [hdiv1]
  have hdiv2 : ((x * (d + 1) + y) * (d + 1) + t) / (d + 1) = x * (d + 1) + y := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos d), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [hdiv2, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos d), Nat.div_eq_of_lt (by omega), Nat.zero_add]
private theorem s1EncodeV_inj (d x₁ y₁ t₁ x₂ y₂ t₂ : Nat)
    (hx₁ : x₁ ≤ d) (hy₁ : y₁ ≤ d) (ht₁ : t₁ ≤ d)
    (hx₂ : x₂ ≤ d) (hy₂ : y₂ ≤ d) (ht₂ : t₂ ≤ d)
    (h : s1EncodeV d x₁ y₁ t₁ hx₁ hy₁ ht₁ = s1EncodeV d x₂ y₂ t₂ hx₂ hy₂ ht₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ t₁ = t₂ := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (s1VertX d) h; rwa [s1VertX_encode, s1VertX_encode] at this
  · have := congrArg (s1VertY d) h; rwa [s1VertY_encode, s1VertY_encode] at this
  · have := congrArg (s1VertT d) h; rwa [s1VertT_encode, s1VertT_encode] at this
private theorem s1EncodeV_decode (d : Nat) (v : Fin (s1NumVerts d)) :
    s1EncodeNat d (s1VertX d v) (s1VertY d v) (s1VertT d v) = v.val := by
  unfold s1EncodeNat s1VertX s1VertY s1VertT
  have hq : v.val / ((d + 1) * (d + 1)) * (d + 1) + (v.val / (d + 1)) % (d + 1) = v.val / (d + 1) := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_comm]
    exact Nat.div_add_mod (v.val / (d + 1)) (d + 1)
  rw [hq, Nat.mul_comm]
  exact Nat.div_add_mod v.val (d + 1)
private theorem s1VertX_le (d : Nat) (v : Fin (s1NumVerts d)) : s1VertX d v ≤ d := by
  unfold s1VertX
  have hlt : v.val < (d + 1) * ((d + 1) * (d + 1)) := by
    rw [← Nat.mul_assoc]; exact v.isLt
  have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
  omega
private theorem s1VertY_le (d : Nat) (v : Fin (s1NumVerts d)) : s1VertY d v ≤ d := by
  unfold s1VertY
  have := Nat.mod_lt (v.val / (d + 1)) (by omega : 0 < d + 1)
  omega
private theorem s1VertT_le (d : Nat) (v : Fin (s1NumVerts d)) : s1VertT d v ≤ d := by
  unfold s1VertT
  have := Nat.mod_lt v.val (by omega : 0 < d + 1)
  omega
/-- Valid `Z`-detector edge predicate for the 6 edge types of the MBG rotated surface code
    (adapted from Supplementary S1 Eqs. (S6)–(S10) & (S12), Definition 2 of `arXiv:2602.20238`):
    - `k = 0`: space-like `(x, y, t) ↔ (x+1, y+1, t)` (data `X` error on even-parity qubit)
    - `k = 1`: space-like `(x, y, t) ↔ (x+1, y-1, t)` (data `X` error on odd-parity qubit)
    - `k = 2`: time-like `(x, y, t) ↔ (x, y, t+1)` (`Z`-ancilla measurement/reset error)
    - `k = 3`: space-time diag `(x, y, t) ↔ (x+1, y+1, t+1)` (mid-cycle CNOT data `X` error)
    - `k = 4`: space-time diag `(x+1, y-1, t) ↔ (x, y, t+1)` (mid-cycle localList1→localList2 CNOT odd data `X` error)
    - `k = 5`: MBG vertical hook `(x, y, t) ↔ (x, y+2, t+1)` (mid-cycle localList1→localList2 `X`-ancilla hook error; `Δx = 0`). -/
def s1EdgeValid (d : Nat) (key : Nat × Nat × Nat × Nat) : Bool :=
  let (k, x, y, t) := key
  ((x + y) % 2 == 0) &&
  match k with
  | 0 => decide (x < d ∧ y < d ∧ t ≤ d)
  | 1 => decide (x < d ∧ 1 ≤ y ∧ y ≤ d ∧ t ≤ d)
  | 2 => decide (1 ≤ x ∧ x < d ∧ y ≤ d ∧ t < d)
  | 3 => decide (x < d ∧ y < d ∧ t < d)
  | 4 => decide (x < d ∧ 1 ≤ y ∧ y ≤ d ∧ t < d)
  | 5 => decide (1 ≤ x ∧ x < d ∧ y + 2 ≤ d ∧ t < d)
  | _ => false
def s1RawEdgeKeys (d : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range 6).flatMap (fun k =>
    (List.range (d + 1)).flatMap (fun x =>
      (List.range (d + 1)).flatMap (fun y =>
        (List.range (d + 1)).map (fun t => (k, x, y, t)))))
def s1ValidEdgeKeys (d : Nat) : List (Nat × Nat × Nat × Nat) :=
  (s1RawEdgeKeys d).filter (s1EdgeValid d)
def s1NumEdges (d : Nat) : Nat := (s1ValidEdgeKeys d).length
private theorem nodup_map_of_inj {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b)
    (l : List α) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons]
      rw [List.nodup_cons] at hnd ⊢
      refine ⟨fun h => ?_, ih hnd.2⟩
      rw [List.mem_map] at h
      obtain ⟨b, hb, hfab⟩ := h
      exact hnd.1 ((hf b a hfab) ▸ hb)
private theorem nodup_filter {α : Type} (p : α → Bool) (l : List α) (hnd : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.filter_cons]
      cases p a with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hnd.2
      | true =>
          simp only [↓reduceIte]
          rw [List.nodup_cons]
          exact ⟨fun h => hnd.1 (List.mem_filter.mp h).1, ih hnd.2⟩
private theorem s1RawEdgeKeys_nodup (d : Nat) : (s1RawEdgeKeys d).Nodup := by
  unfold s1RawEdgeKeys
  apply nodup_flatMap_of_inj _ _ List.nodup_range
  · intro k _
    apply nodup_flatMap_of_inj _ _ List.nodup_range
    · intro x _
      apply nodup_flatMap_of_inj _ _ List.nodup_range
      · intro y _
        exact nodup_map_of_inj _ (fun _ _ h => by injection h with _ h1; injection h1 with _ h2; injection h2) _ List.nodup_range
      · intro y₁ _ y₂ _ hne b hb₁ hb₂
        rw [List.mem_map] at hb₁ hb₂
        obtain ⟨t₁, _, rfl⟩ := hb₁
        obtain ⟨t₂, _, h⟩ := hb₂
        injection h with _ h1; injection h1 with _ h2; injection h2 with hy _; exact hne hy.symm
    · intro x₁ _ x₂ _ hne b hb₁ hb₂
      rw [List.mem_flatMap] at hb₁ hb₂
      obtain ⟨y₁, _, hb₁⟩ := hb₁; rw [List.mem_map] at hb₁; obtain ⟨t₁, _, rfl⟩ := hb₁
      obtain ⟨y₂, _, hb₂⟩ := hb₂; rw [List.mem_map] at hb₂; obtain ⟨t₂, _, h⟩ := hb₂
      injection h with _ h1; injection h1 with hx _; exact hne hx.symm
  · intro k₁ _ k₂ _ hne b hb₁ hb₂
    rw [List.mem_flatMap] at hb₁ hb₂
    obtain ⟨x₁, _, hb₁⟩ := hb₁; rw [List.mem_flatMap] at hb₁
    obtain ⟨y₁, _, hb₁⟩ := hb₁; rw [List.mem_map] at hb₁; obtain ⟨t₁, _, rfl⟩ := hb₁
    obtain ⟨x₂, _, hb₂⟩ := hb₂; rw [List.mem_flatMap] at hb₂
    obtain ⟨y₂, _, hb₂⟩ := hb₂; rw [List.mem_map] at hb₂; obtain ⟨t₂, _, h⟩ := hb₂
    injection h with hk _; exact hne hk.symm
private theorem s1ValidEdgeKeys_nodup (d : Nat) : (s1ValidEdgeKeys d).Nodup :=
  nodup_filter _ _ (s1RawEdgeKeys_nodup d)
private theorem s1EdgeKey_valid_of_idx (d : Nat) (e : Fin (s1NumEdges d)) :
    s1EdgeValid d ((s1ValidEdgeKeys d)[e.val]'e.isLt) = true := by
  have hmem : (s1ValidEdgeKeys d)[e.val]'e.isLt ∈ s1ValidEdgeKeys d := List.getElem_mem e.isLt
  unfold s1ValidEdgeKeys at hmem
  exact (List.mem_filter.mp hmem).2
def s1KeyEndpoints (d : Nat) (key : Nat × Nat × Nat × Nat) (hval : s1EdgeValid d key = true) :
    Fin (s1NumVerts d) × Fin (s1NumVerts d) :=
  match key, hval with
  | (0, x, y, t), hv =>
      have h : x < d ∧ y < d ∧ t ≤ d := by
        simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2
      (s1EncodeV d x y t (by omega) (by omega) (by omega),
       s1EncodeV d (x + 1) (y + 1) t (by omega) (by omega) (by omega))
  | (1, x, y, t), hv =>
      have h : x < d ∧ 1 ≤ y ∧ y ≤ d ∧ t ≤ d := by
        simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2
      (s1EncodeV d x y t (by omega) (by omega) (by omega),
       s1EncodeV d (x + 1) (y - 1) t (by omega) (by omega) (by omega))
  | (2, x, y, t), hv =>
      have h : 1 ≤ x ∧ x < d ∧ y ≤ d ∧ t < d := by
        simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2
      (s1EncodeV d x y t (by omega) (by omega) (by omega),
       s1EncodeV d x y (t + 1) (by omega) (by omega) (by omega))
  | (3, x, y, t), hv =>
      have h : x < d ∧ y < d ∧ t < d := by
        simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2
      (s1EncodeV d x y t (by omega) (by omega) (by omega),
       s1EncodeV d (x + 1) (y + 1) (t + 1) (by omega) (by omega) (by omega))
  | (4, x, y, t), hv =>
      have h : x < d ∧ 1 ≤ y ∧ y ≤ d ∧ t < d := by
        simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2
      (s1EncodeV d (x + 1) (y - 1) t (by omega) (by omega) (by omega),
       s1EncodeV d x y (t + 1) (by omega) (by omega) (by omega))
  | (5, x, y, t), hv =>
      have h : 1 ≤ x ∧ x < d ∧ y + 2 ≤ d ∧ t < d := by
        simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2
      (s1EncodeV d x y t (by omega) (by omega) (by omega),
       s1EncodeV d x (y + 2) (t + 1) (by omega) (by omega) (by omega))
  | (_ + 6, _, _, _), hv => by
      simp [s1EdgeValid] at hv
private theorem s1KeyEndpoints_ne (d : Nat) (key : Nat × Nat × Nat × Nat) (hval : s1EdgeValid d key = true) :
    (s1KeyEndpoints d key hval).1 ≠ (s1KeyEndpoints d key hval).2 := by
  rcases key with ⟨k, x, y, t⟩
  match k with
  | 0 =>
      intro h; simp only [s1KeyEndpoints] at h
      have ⟨hx, _, _⟩ := s1EncodeV_inj d _ _ _ _ _ _ _ _ _ _ _ _ h; omega
  | 1 =>
      intro h; simp only [s1KeyEndpoints] at h
      have ⟨hx, _, _⟩ := s1EncodeV_inj d _ _ _ _ _ _ _ _ _ _ _ _ h; omega
  | 2 =>
      intro h; simp only [s1KeyEndpoints] at h
      have ⟨_, _, ht⟩ := s1EncodeV_inj d _ _ _ _ _ _ _ _ _ _ _ _ h; omega
  | 3 =>
      intro h; simp only [s1KeyEndpoints] at h
      have ⟨hx, _, _⟩ := s1EncodeV_inj d _ _ _ _ _ _ _ _ _ _ _ _ h; omega
  | 4 =>
      intro h; simp only [s1KeyEndpoints] at h
      have ⟨hx, _, _⟩ := s1EncodeV_inj d _ _ _ _ _ _ _ _ _ _ _ _ h; omega
  | 5 =>
      intro h; simp only [s1KeyEndpoints] at h
      have ⟨_, hy, _⟩ := s1EncodeV_inj d _ _ _ _ _ _ _ _ _ _ _ _ h; omega
  | _ + 6 =>
      simp [s1EdgeValid] at hval
/-- The concrete `Z`-detector graph of the `[[d², 1, d]]` rotated surface code `Z`-memory experiment
    under the MBG syndrome extraction circuit (adapted from Supplementary S1 of `arXiv:2602.20238`). -/
def s1ZGraph (d : Nat) : FinGraph (s1NumVerts d) (s1NumEdges d) where
  ep := fun e => s1KeyEndpoints d ((s1ValidEdgeKeys d)[e.val]'e.isLt) (s1EdgeKey_valid_of_idx d e)
  ep_ne := fun e => s1KeyEndpoints_ne d ((s1ValidEdgeKeys d)[e.val]'e.isLt) (s1EdgeKey_valid_of_idx d e)
private theorem s1KeyEndpoints_fst_inj (d : Nat) (k : Nat)
    (key₁ key₂ : Nat × Nat × Nat × Nat) (h₁ : s1EdgeValid d key₁ = true) (h₂ : s1EdgeValid d key₂ = true)
    (hk₁ : key₁.1 = k) (hk₂ : key₂.1 = k)
    (heq : (s1KeyEndpoints d key₁ h₁).1 = (s1KeyEndpoints d key₂ h₂).1) :
    key₁ = key₂ := by
  rcases key₁ with ⟨k₁, x₁, y₁, t₁⟩
  rcases key₂ with ⟨k₂, x₂, y₂, t₂⟩
  dsimp only at hk₁ hk₂; subst hk₁; subst hk₂
  match k₂ with
  | 0 | 1 | 2 | 3 | 5 =>
      simp only [s1KeyEndpoints] at heq
      have ⟨hx, hy, ht⟩ := s1EncodeV_inj d _ _ _ _ _ _ _ _ _ _ _ _ heq
      subst hx; subst hy; subst ht; rfl
  | 4 =>
      have hy₁ : 1 ≤ y₁ := by simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at h₁; exact h₁.2.2.1
      have hy₂ : 1 ≤ y₂ := by simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at h₂; exact h₂.2.2.1
      simp only [s1KeyEndpoints] at heq
      have ⟨hx, hy, ht⟩ := s1EncodeV_inj d _ _ _ _ _ _ _ _ _ _ _ _ heq
      have : x₁ = x₂ := by omega
      have : y₁ = y₂ := by omega
      subst ‹x₁ = x₂›; subst ‹y₁ = y₂›; subst ht; rfl
  | _ + 6 =>
      simp [s1EdgeValid] at h₁
private theorem s1KeyEndpoints_snd_inj (d : Nat) (k : Nat)
    (key₁ key₂ : Nat × Nat × Nat × Nat) (h₁ : s1EdgeValid d key₁ = true) (h₂ : s1EdgeValid d key₂ = true)
    (hk₁ : key₁.1 = k) (hk₂ : key₂.1 = k)
    (heq : (s1KeyEndpoints d key₁ h₁).2 = (s1KeyEndpoints d key₂ h₂).2) :
    key₁ = key₂ := by
  rcases key₁ with ⟨k₁, x₁, y₁, t₁⟩
  rcases key₂ with ⟨k₂, x₂, y₂, t₂⟩
  dsimp only at hk₁ hk₂; subst hk₁; subst hk₂
  match k₂ with
  | 0 =>
      simp only [s1KeyEndpoints] at heq
      have ⟨hx, hy, ht⟩ := s1EncodeV_inj d _ _ _ _ _ _ _ _ _ _ _ _ heq
      have : x₁ = x₂ := by omega
      have : y₁ = y₂ := by omega
      subst ‹x₁ = x₂›; subst ‹y₁ = y₂›; subst ht; rfl
  | 1 =>
      have hy₁ : 1 ≤ y₁ := by simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at h₁; exact h₁.2.2.1
      have hy₂ : 1 ≤ y₂ := by simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at h₂; exact h₂.2.2.1
      simp only [s1KeyEndpoints] at heq
      have ⟨hx, hy, ht⟩ := s1EncodeV_inj d _ _ _ _ _ _ _ _ _ _ _ _ heq
      have : x₁ = x₂ := by omega
      have : y₁ = y₂ := by omega
      subst ‹x₁ = x₂›; subst ‹y₁ = y₂›; subst ht; rfl
  | 2 =>
      simp only [s1KeyEndpoints] at heq
      have ⟨hx, hy, ht⟩ := s1EncodeV_inj d _ _ _ _ _ _ _ _ _ _ _ _ heq
      have : t₁ = t₂ := by omega
      subst hx; subst hy; subst this; rfl
  | 3 =>
      simp only [s1KeyEndpoints] at heq
      have ⟨hx, hy, ht⟩ := s1EncodeV_inj d _ _ _ _ _ _ _ _ _ _ _ _ heq
      have : x₁ = x₂ := by omega
      have : y₁ = y₂ := by omega
      have : t₁ = t₂ := by omega
      subst ‹x₁ = x₂›; subst ‹y₁ = y₂›; subst ‹t₁ = t₂›; rfl
  | 4 =>
      simp only [s1KeyEndpoints] at heq
      have ⟨hx, hy, ht⟩ := s1EncodeV_inj d _ _ _ _ _ _ _ _ _ _ _ _ heq
      have : t₁ = t₂ := by omega
      subst hx; subst hy; subst ‹t₁ = t₂›; rfl
  | 5 =>
      simp only [s1KeyEndpoints] at heq
      have ⟨hx, hy, ht⟩ := s1EncodeV_inj d _ _ _ _ _ _ _ _ _ _ _ _ heq
      have : y₁ = y₂ := by omega
      have : t₁ = t₂ := by omega
      subst hx; subst ‹y₁ = y₂›; subst ‹t₁ = t₂›; rfl
  | _ + 6 =>
      simp [s1EdgeValid] at h₁
private theorem nodup_getElem_inj {α : Type} (l : List α) (hnd : l.Nodup)
    (i j : Nat) (hi : i < l.length) (hj : j < l.length) (h : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
      rw [List.nodup_cons] at hnd
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
              exact absurd (h ▸ List.getElem_mem (by simp at hj; omega)) hnd.1
      | succ i' =>
          cases j with
          | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
              exact absurd (h.symm ▸ List.getElem_mem (by simp at hi; omega)) hnd.1
          | succ j' =>
              simp only [List.getElem_cons_succ] at h
              exact congrArg Nat.succ (ih hnd.2 i' j' (by simp at hi; omega) (by simp at hj; omega) h)
private theorem s1EdgeKey_inj (d : Nat) (e₁ e₂ : Fin (s1NumEdges d))
    (h : (s1ValidEdgeKeys d)[e₁.val]'e₁.isLt = (s1ValidEdgeKeys d)[e₂.val]'e₂.isLt) :
    e₁ = e₂ :=
  Fin.ext (nodup_getElem_inj (s1ValidEdgeKeys d) (s1ValidEdgeKeys_nodup d) e₁.val e₂.val e₁.isLt e₂.isLt h)
private theorem s1ZGraph_deg_le_12 (d : Nat) (v : Fin (s1NumVerts d)) :
    (incEdges (s1ZGraph d) v).length ≤ 12 := by
  unfold incEdges
  let keyOf (e : Fin (s1NumEdges d)) := (s1ValidEdgeKeys d)[e.val]'e.isLt
  let pU (k : Nat) (e : Fin (s1NumEdges d)) : Bool :=
    ((keyOf e).1 == k) && (uEp (s1ZGraph d) e == v)
  let pV (k : Nat) (e : Fin (s1NumEdges d)) : Bool :=
    ((keyOf e).1 == k) && (vEp (s1ZGraph d) e == v)
  have hU_le1 : ∀ k, ((List.finRange (s1NumEdges d)).filter (pU k)).length ≤ 1 := by
    intro k
    apply filter_length_le_one _ (List.nodup_finRange _)
    intro a b _ _ ha hb
    simp only [pU, Bool.and_eq_true, beq_iff_eq] at ha hb
    apply s1EdgeKey_inj d
    exact s1KeyEndpoints_fst_inj d k (keyOf a) (keyOf b)
      (s1EdgeKey_valid_of_idx d a) (s1EdgeKey_valid_of_idx d b) ha.1 hb.1 (ha.2.trans hb.2.symm)
  have hV_le1 : ∀ k, ((List.finRange (s1NumEdges d)).filter (pV k)).length ≤ 1 := by
    intro k
    apply filter_length_le_one _ (List.nodup_finRange _)
    intro a b _ _ ha hb
    simp only [pV, Bool.and_eq_true, beq_iff_eq] at ha hb
    apply s1EdgeKey_inj d
    exact s1KeyEndpoints_snd_inj d k (keyOf a) (keyOf b)
      (s1EdgeKey_valid_of_idx d a) (s1EdgeKey_valid_of_idx d b) ha.1 hb.1 (ha.2.trans hb.2.symm)
  have hkey_lt6 : ∀ e : Fin (s1NumEdges d), (keyOf e).1 < 6 := by
    intro e
    have hv : s1EdgeValid d (keyOf e) = true := s1EdgeKey_valid_of_idx d e
    rcases hk : keyOf e with ⟨k, x, y, t⟩
    rw [hk] at hv
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp
    | _ + 6 => simp [s1EdgeValid] at hv
  let pAll (e : Fin (s1NumEdges d)) : Bool :=
    pU 0 e || pU 1 e || pU 2 e || pU 3 e || pU 4 e || pU 5 e ||
    pV 0 e || pV 1 e || pV 2 e || pV 3 e || pV 4 e || pV 5 e
  have hmono : ((List.finRange (s1NumEdges d)).filter (fun e => uEp (s1ZGraph d) e == v || vEp (s1ZGraph d) e == v)).length ≤
      ((List.finRange (s1NumEdges d)).filter pAll).length := by
    apply filter_mono_length
    intro e _ he
    have hk := hkey_lt6 e
    simp only [Bool.or_eq_true, beq_iff_eq] at he
    simp only [pAll, pU, pV, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rcases he with hu | hv
    · have : (keyOf e).1 = 0 ∨ (keyOf e).1 = 1 ∨ (keyOf e).1 = 2 ∨
             (keyOf e).1 = 3 ∨ (keyOf e).1 = 4 ∨ (keyOf e).1 = 5 := by omega
      rcases this with h | h | h | h | h | h <;> simp [h, hu]
    · have : (keyOf e).1 = 0 ∨ (keyOf e).1 = 1 ∨ (keyOf e).1 = 2 ∨
             (keyOf e).1 = 3 ∨ (keyOf e).1 = 4 ∨ (keyOf e).1 = 5 := by omega
      rcases this with h | h | h | h | h | h <;> simp [h, hv]
  have h1 := filter_or_length_le (List.finRange (s1NumEdges d))
    (fun e => pU 0 e || pU 1 e || pU 2 e || pU 3 e || pU 4 e || pU 5 e ||
              pV 0 e || pV 1 e || pV 2 e || pV 3 e || pV 4 e) (pV 5)
  have h2 := filter_or_length_le (List.finRange (s1NumEdges d))
    (fun e => pU 0 e || pU 1 e || pU 2 e || pU 3 e || pU 4 e || pU 5 e ||
              pV 0 e || pV 1 e || pV 2 e || pV 3 e) (pV 4)
  have h3 := filter_or_length_le (List.finRange (s1NumEdges d))
    (fun e => pU 0 e || pU 1 e || pU 2 e || pU 3 e || pU 4 e || pU 5 e ||
              pV 0 e || pV 1 e || pV 2 e) (pV 3)
  have h4 := filter_or_length_le (List.finRange (s1NumEdges d))
    (fun e => pU 0 e || pU 1 e || pU 2 e || pU 3 e || pU 4 e || pU 5 e ||
              pV 0 e || pV 1 e) (pV 2)
  have h5 := filter_or_length_le (List.finRange (s1NumEdges d))
    (fun e => pU 0 e || pU 1 e || pU 2 e || pU 3 e || pU 4 e || pU 5 e || pV 0 e) (pV 1)
  have h6 := filter_or_length_le (List.finRange (s1NumEdges d))
    (fun e => pU 0 e || pU 1 e || pU 2 e || pU 3 e || pU 4 e || pU 5 e) (pV 0)
  have h7 := filter_or_length_le (List.finRange (s1NumEdges d))
    (fun e => pU 0 e || pU 1 e || pU 2 e || pU 3 e || pU 4 e) (pU 5)
  have h8 := filter_or_length_le (List.finRange (s1NumEdges d))
    (fun e => pU 0 e || pU 1 e || pU 2 e || pU 3 e) (pU 4)
  have h9 := filter_or_length_le (List.finRange (s1NumEdges d))
    (fun e => pU 0 e || pU 1 e || pU 2 e) (pU 3)
  have h10 := filter_or_length_le (List.finRange (s1NumEdges d))
    (fun e => pU 0 e || pU 1 e) (pU 2)
  have h11 := filter_or_length_le (List.finRange (s1NumEdges d)) (pU 0) (pU 1)
  have hu0 := hU_le1 0; have hu1 := hU_le1 1; have hu2 := hU_le1 2
  have hu3 := hU_le1 3; have hu4 := hU_le1 4; have hu5 := hU_le1 5
  have hv0 := hV_le1 0; have hv1 := hV_le1 1; have hv2 := hV_le1 2
  have hv3 := hV_le1 3; have hv4 := hV_le1 4; have hv5 := hV_le1 5
  dsimp only [pAll] at hmono
  omega
/-- Left rough boundary `B₁` (`x = 0`, `y` even) and right rough boundary `B₂` (`x = d`, `d + y` even). -/
def s1LeftBoundaryPred (d : Nat) (v : Fin (s1NumVerts d)) : Bool :=
  (s1VertX d v == 0) && (s1VertY d v % 2 == 0)
def s1RightBoundaryPred (d : Nat) (v : Fin (s1NumVerts d)) : Bool :=
  (s1VertX d v == d) && ((d + s1VertY d v) % 2 == 0)
def s1Boundary (d : Nat) (v : Fin (s1NumVerts d)) : Bool :=
  s1LeftBoundaryPred d v || s1RightBoundaryPred d v
def s1LeftBoundaryList (d : Nat) : List (Fin (s1NumVerts d)) :=
  (List.finRange (s1NumVerts d)).filter (s1LeftBoundaryPred d)
private theorem mem_s1LeftBoundaryList_iff (d : Nat) (v : Fin (s1NumVerts d)) :
    v ∈ s1LeftBoundaryList d ↔ s1LeftBoundaryPred d v = true := by
  simp [s1LeftBoundaryList]
private theorem s1Boundary_disj (d : Nat) (hd : 3 ≤ d) (v : Fin (s1NumVerts d)) :
    !(s1LeftBoundaryPred d v && s1RightBoundaryPred d v) = true := by
  unfold s1LeftBoundaryPred s1RightBoundaryPred
  cases hx0 : (s1VertX d v == 0) <;> cases hxd : (s1VertX d v == d) <;> simp
  have h1 := beq_iff_eq.mp hx0
  have h2 := beq_iff_eq.mp hxd
  omega
private theorem s1LeftBoundaryList_card_le (d : Nat) (hd : 3 ≤ d) (hodd : d % 2 = 1) :
    (s1LeftBoundaryList d).length ≤ d * d := by
  let cover : List (Fin (s1NumVerts d)) :=
    (List.range ((d + 1) / 2)).flatMap (fun j =>
      (List.range (d + 1)).map (fun t =>
        if h : 2 * j ≤ d ∧ t ≤ d then s1EncodeV d 0 (2 * j) t (Nat.zero_le d) h.1 h.2
        else ⟨0, s1NumVerts_pos d⟩))
  have hsub : ∀ v ∈ s1LeftBoundaryList d, v ∈ cover := by
    intro v hv
    rw [mem_s1LeftBoundaryList_iff] at hv
    simp only [s1LeftBoundaryPred, Bool.and_eq_true, beq_iff_eq] at hv
    have hx := hv.1
    have hy_ev := hv.2
    have hy_le := s1VertY_le d v
    have ht_le := s1VertT_le d v
    have hj_lt : s1VertY d v / 2 < (d + 1) / 2 := by omega
    have hj_eq : 2 * (s1VertY d v / 2) = s1VertY d v := by omega
    simp only [cover, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨s1VertY d v / 2, hj_lt, s1VertT d v, by omega, ?_⟩
    have hcond : 2 * (s1VertY d v / 2) ≤ d ∧ s1VertT d v ≤ d := ⟨by omega, ht_le⟩
    rw [dif_pos hcond]
    apply Fin.ext
    change s1EncodeNat d 0 (2 * (s1VertY d v / 2)) (s1VertT d v) = v.val
    rw [hj_eq, ← hx]
    exact s1EncodeV_decode d v
  have hlen_cov : cover.length = ((d + 1) / 2) * (d + 1) := by
    simp only [cover, List.length_flatMap, List.map_map, Function.comp_def, List.length_map,
      List.length_range]
    have hsum : ∀ (m c : Nat), ((List.range m).map (fun _ => c)).sum = m * c := by
      intro m c
      induction m with
      | zero => simp
      | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [Nat.succ_mul]
    exact hsum ((d + 1) / 2) (d + 1)
  have hnd : (s1LeftBoundaryList d).Nodup := nodup_filter _ _ (List.nodup_finRange _)
  have hle := nodup_length_le_of_subset _ _ hnd hsub
  rw [hlen_cov] at hle
  have hmul : 2 * (((d + 1) / 2) * (d + 1)) = (d + 1) * (d + 1) := by
    rw [← Nat.mul_assoc]
    have : 2 * ((d + 1) / 2) = d + 1 := by omega
    rw [this]
  have hsq : (d + 1) * (d + 1) ≤ 2 * (d * d) := by
    have h3 : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd
    have hexp : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega
  omega
private theorem s1KeyEndpoints_x_step (d : Nat) (key : Nat × Nat × Nat × Nat) (hv : s1EdgeValid d key = true) :
    s1VertX d (s1KeyEndpoints d key hv).2 ≤ s1VertX d (s1KeyEndpoints d key hv).1 + 1 ∧
    s1VertX d (s1KeyEndpoints d key hv).1 ≤ s1VertX d (s1KeyEndpoints d key hv).2 + 1 := by
  rcases key with ⟨k, x, y, t⟩
  match k with
  | 0 | 1 | 3 | 4 =>
      simp only [s1KeyEndpoints, s1VertX_encode]; omega
  | 2 | 5 =>
      simp only [s1KeyEndpoints, s1VertX_encode]; omega
  | _ + 6 =>
      simp [s1EdgeValid] at hv
private theorem s1ZGraph_edge_x_step (d : Nat) (e : Fin (s1NumEdges d)) :
    s1VertX d (vEp (s1ZGraph d) e) ≤ s1VertX d (uEp (s1ZGraph d) e) + 1 ∧
    s1VertX d (uEp (s1ZGraph d) e) ≤ s1VertX d (vEp (s1ZGraph d) e) + 1 :=
  s1KeyEndpoints_x_step d ((s1ValidEdgeKeys d)[e.val]'e.isLt) (s1EdgeKey_valid_of_idx d e)
/-- Graph distance from `B₁` (`x = 0`) to `B₂` (`x = d`) in `s1ZGraph d` is at least `d`. -/
theorem s1ZGraph_dist_ge_d (d : Nat) (x : Fin (s1NumVerts d)) (hx : x ∈ s1LeftBoundaryList d)
    (y : Fin (s1NumVerts d)) (hy : s1RightBoundaryPred d y = true)
    (p : List (Fin (s1NumEdges d))) (hp : isWalk (s1ZGraph d) (fun _ => true) x y p) :
    d ≤ p.length := by
  have hwalk_x : ∀ (a b : Fin (s1NumVerts d)) (w : List (Fin (s1NumEdges d))),
      isWalk (s1ZGraph d) (fun _ => true) a b w → s1VertX d b ≤ s1VertX d a + w.length := by
    intro a b w
    induction w generalizing a with
    | nil =>
        intro hw; simp only [isWalk] at hw; subst hw; simp
    | cons e r ih =>
        intro hw
        rcases hw with ⟨_, ⟨hu, hr⟩ | ⟨hv, hr⟩⟩
        · have hstep := (s1ZGraph_edge_x_step d e).1
          rw [hu] at hstep
          have ihr := ih (vEp (s1ZGraph d) e) hr
          simp; omega
        · have hstep := (s1ZGraph_edge_x_step d e).2
          rw [hv] at hstep
          have ihr := ih (uEp (s1ZGraph d) e) hr
          simp; omega
  have hstep := hwalk_x x y p hp
  rw [mem_s1LeftBoundaryList_iff] at hx
  simp only [s1LeftBoundaryPred, Bool.and_eq_true, beq_iff_eq] at hx
  simp only [s1RightBoundaryPred, Bool.and_eq_true, beq_iff_eq] at hy
  omega
/-- Single-qubit Pauli fault outcome `{I, X, Y, Z}`. -/
inductive Pauli1 where
  | I | X | Y | Z
  deriving DecidableEq, Repr
/-- Does a single-qubit Pauli have a nontrivial `X` component (`X` or `Y`)? -/
def pauli1X : Pauli1 → Bool
  | .X | .Y => true
  | .I | .Z => false
/-- Two-qubit Pauli fault outcome `{I, X, Y, Z}²` (single-qubit locations use the first component;
    non-identity predicate `isFaulty2` holds iff either component is non-identity). -/
abbrev Pauli2 := Pauli1 × Pauli1
def isFaulty2 (p : Pauli2) : Bool :=
  (p.1 != .I) || (p.2 != .I)
/-- Predicate for real `Z`-ancilla coordinates `(x, y)` (`1 ≤ x < d`, `0 ≤ y ≤ d`, `(x+y)` even). -/
def s1IsZAnc (d x y : Nat) : Bool :=
  decide (1 ≤ x ∧ x < d ∧ y ≤ d ∧ (x + y) % 2 = 0)
/-- Predicate for real `X`-ancilla coordinates `(x, y)` (`0 ≤ x ≤ d`, `1 ≤ y < d`, `(x+y)` odd). -/
def s1IsXAnc (d x y : Nat) : Bool :=
  decide (x ≤ d ∧ 1 ≤ y ∧ y < d ∧ (x + y) % 2 = 1)
/-- Data qubit neighbor of `Z`-ancilla `(x, y)` in MBG CNOT layer `layer ∈ {0, 1, 2, 3}`
    (adapted from Supplementary S1 Eqs. (S6)–(S10): `0 = LT`, `1 = RT`, `2 = LB`, `3 = RB`). -/
def s1ZNb (d layer x y : Nat) : Option (Nat × Nat) :=
  if s1IsZAnc d x y then
    match layer with
    | 0 => if 1 ≤ y then some (x - 1, y - 1) else none
    | 1 => if 1 ≤ y then some (x, y - 1) else none
    | 2 => if y < d then some (x - 1, y) else none
    | 3 => if y < d then some (x, y) else none
    | _ => none
  else none
/-- Data qubit neighbor of `X`-ancilla `(x, y)` in MBG CNOT layer `layer ∈ {0, 1, 2, 3}`
    (adapted from Supplementary S1 Eqs. (S6)–(S10): `0 = LT`, `1 = LB`, `2 = RT`, `3 = RB`). -/
def s1XNb (d layer x y : Nat) : Option (Nat × Nat) :=
  if s1IsXAnc d x y then
    match layer with
    | 0 => if 1 ≤ x then some (x - 1, y - 1) else none
    | 1 => if 1 ≤ x then some (x - 1, y) else none
    | 2 => if x < d then some (x, y - 1) else none
    | 3 => if x < d then some (x, y) else none
    | _ => none
  else none
/-- `Z`-ancilla coupled to data qubit `(i, j)` in MBG CNOT layer `layer ∈ {0, 1, 2, 3}` (if any). -/
def s1DataZNb (d layer i j : Nat) : Option (Nat × Nat) :=
  if i < d ∧ j < d then
    match layer with
    | 0 => if (i + j) % 2 = 0 ∧ i + 1 < d then some (i + 1, j + 1) else none
    | 1 => if (i + j) % 2 = 1 ∧ 1 ≤ i then some (i, j + 1) else none
    | 2 => if (i + j) % 2 = 1 ∧ i + 1 < d then some (i + 1, j) else none
    | 3 => if (i + j) % 2 = 0 ∧ 1 ≤ i then some (i, j) else none
    | _ => none
  else none
/-- `X`-ancilla coupled to data qubit `(i, j)` in MBG CNOT layer `layer ∈ {0, 1, 2, 3}` (if any). -/
def s1DataXNb (d layer i j : Nat) : Option (Nat × Nat) :=
  if i < d ∧ j < d then
    match layer with
    | 0 => if (i + j) % 2 = 1 ∧ j + 1 < d then some (i + 1, j + 1) else none
    | 1 => if (i + j) % 2 = 0 ∧ 1 ≤ j then some (i + 1, j) else none
    | 2 => if (i + j) % 2 = 0 ∧ j + 1 < d then some (i, j + 1) else none
    | 3 => if (i + j) % 2 = 1 ∧ 1 ≤ j then some (i, j) else none
    | _ => none
  else none
/-- Every physical circuit location of the `d`-round `[[d², 1, d]]` rotated surface code `Z`-memory
    experiment (adapted from Supplementary S1 of `arXiv:2602.20238`: data `|0⟩` resets, per-round data idles
    during ancilla reset and ancilla measurement ticks, final data `Z`-readout, `Z`/`X`-ancilla
    resets and measurements, 4 MBG CNOT layers, and per-layer boundary/digon idles). -/
inductive S1LocTag where
  | dataInit (i j : Nat)
  | dataReadout (i j : Nat)
  | dataResetIdle (i j t : Nat)
  | dataMeasIdle (i j t : Nat)
  | zReset (x y t : Nat)
  | zMeas (x y t : Nat)
  | xReset (x y t : Nat)
  | xMeas (x y t : Nat)
  | zCnot (layer x y t : Nat)
  | xCnot (layer x y t : Nat)
  | dataLayerIdle (layer i j t : Nat)
  | zLayerIdle (layer x y t : Nat)
  | xLayerIdle (layer x y t : Nat)
  deriving DecidableEq, Repr
/-- Validity predicate for a physical S1 circuit location at distance `d`. -/
def s1LocValid (d : Nat) : S1LocTag → Bool
  | .dataInit i j => decide (i < d ∧ j < d)
  | .dataReadout i j => decide (i < d ∧ j < d)
  | .dataResetIdle i j t => decide (i < d ∧ j < d ∧ t < d)
  | .dataMeasIdle i j t => decide (i < d ∧ j < d ∧ t < d)
  | .zReset x y t => s1IsZAnc d x y && decide (t < d)
  | .zMeas x y t => s1IsZAnc d x y && decide (t < d)
  | .xReset x y t => s1IsXAnc d x y && decide (t < d)
  | .xMeas x y t => s1IsXAnc d x y && decide (t < d)
  | .zCnot l x y t => decide (l < 4 ∧ t < d) && (s1ZNb d l x y).isSome
  | .xCnot l x y t => decide (l < 4 ∧ t < d) && (s1XNb d l x y).isSome
  | .dataLayerIdle l i j t =>
      decide (l < 4 ∧ i < d ∧ j < d ∧ t < d) &&
      (s1DataZNb d l i j).isNone && (s1DataXNb d l i j).isNone
  | .zLayerIdle l x y t => decide (l < 4 ∧ t < d) && s1IsZAnc d x y && (s1ZNb d l x y).isNone
  | .xLayerIdle l x y t => decide (l < 4 ∧ t < d) && s1IsXAnc d x y && (s1XNb d l x y).isNone
/-- Complete duplicate-free enumeration of all valid physical locations of the S1 circuit. -/
def s1PhysLocs (d : Nat) : List S1LocTag :=
  let dataPairs := (List.range d).flatMap (fun i => (List.range d).map (fun j => (i, j)))
  let facePairs := (List.range (d + 1)).flatMap (fun x => (List.range (d + 1)).map (fun y => (x, y)))
  let rounds := List.range d
  let layers := List.range 4
  let allRaw : List S1LocTag :=
    (dataPairs.map fun (i, j) => .dataInit i j) ++
    (dataPairs.map fun (i, j) => .dataReadout i j) ++
    (rounds.flatMap fun t => dataPairs.map fun (i, j) => .dataResetIdle i j t) ++
    (rounds.flatMap fun t => dataPairs.map fun (i, j) => .dataMeasIdle i j t) ++
    (rounds.flatMap fun t => facePairs.map fun (x, y) => .zReset x y t) ++
    (rounds.flatMap fun t => facePairs.map fun (x, y) => .zMeas x y t) ++
    (rounds.flatMap fun t => facePairs.map fun (x, y) => .xReset x y t) ++
    (rounds.flatMap fun t => facePairs.map fun (x, y) => .xMeas x y t) ++
    (layers.flatMap fun l => rounds.flatMap fun t => facePairs.map fun (x, y) => .zCnot l x y t) ++
    (layers.flatMap fun l => rounds.flatMap fun t => facePairs.map fun (x, y) => .xCnot l x y t) ++
    (layers.flatMap fun l => rounds.flatMap fun t => dataPairs.map fun (i, j) => .dataLayerIdle l i j t) ++
    (layers.flatMap fun l => rounds.flatMap fun t => facePairs.map fun (x, y) => .zLayerIdle l x y t) ++
    (layers.flatMap fun l => rounds.flatMap fun t => facePairs.map fun (x, y) => .xLayerIdle l x y t)
  allRaw.filter (s1LocValid d)
abbrev s1NumPhysLocs (d : Nat) : Nat := (s1PhysLocs d).length
private theorem nodup_append_of_disj {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ a, a ∈ l₁ → a ∉ l₂) : (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
      rw [List.nodup_cons] at h₁
      simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
      refine ⟨⟨h₁.1, hdisj x (List.mem_cons_self ..)⟩,
        ih h₁.2 (fun a ha => hdisj a (List.mem_cons_of_mem x ha))⟩
private theorem s1PairGrid_nodup (m n : Nat) :
    ((List.range m).flatMap (fun i => (List.range n).map (fun j => (i, j)))).Nodup := by
  apply nodup_flatMap_of_inj _ _ List.nodup_range
  · intro i _
    exact nodup_map_of_inj _ (fun _ _ h => by injection h) _ List.nodup_range
  · intro i₁ _ i₂ _ hne b hb₁ hb₂
    rw [List.mem_map] at hb₁ hb₂
    obtain ⟨j₁, _, rfl⟩ := hb₁; obtain ⟨j₂, _, h⟩ := hb₂
    injection h with hi _; exact hne hi.symm
private theorem s1PhysLocs_nodup (d : Nat) : (s1PhysLocs d).Nodup := by
  unfold s1PhysLocs
  apply nodup_filter
  let dataPairs := (List.range d).flatMap (fun i => (List.range d).map (fun j => (i, j)))
  let facePairs := (List.range (d + 1)).flatMap (fun x => (List.range (d + 1)).map (fun y => (x, y)))
  have hdp : dataPairs.Nodup := s1PairGrid_nodup d d
  have hfp : facePairs.Nodup := s1PairGrid_nodup (d + 1) (d + 1)
  have hrf : ∀ (f : Nat → Nat → Nat → S1LocTag),
      (∀ t₁ x₁ y₁ t₂ x₂ y₂, f t₁ x₁ y₁ = f t₂ x₂ y₂ → t₁ = t₂ ∧ x₁ = x₂ ∧ y₁ = y₂) →
      ∀ (pairs : List (Nat × Nat)), pairs.Nodup →
      ((List.range d).flatMap (fun t => pairs.map (fun (x, y) => f t x y))).Nodup := by
    intro f hf pairs hp
    apply nodup_flatMap_of_inj _ _ List.nodup_range
    · intro t _
      exact nodup_map_of_inj _ (fun a b h => by
        rcases a with ⟨x₁, y₁⟩; rcases b with ⟨x₂, y₂⟩
        have ⟨_, hx, hy⟩ := hf t x₁ y₁ t x₂ y₂ h; subst hx; subst hy; rfl) _ hp
    · intro t₁ _ t₂ _ hne b hb₁ hb₂
      rw [List.mem_map] at hb₁ hb₂
      obtain ⟨⟨x₁, y₁⟩, _, rfl⟩ := hb₁; obtain ⟨⟨x₂, y₂⟩, _, h⟩ := hb₂
      exact hne (hf t₂ x₂ y₂ t₁ x₁ y₁ h).1.symm
  have hlrf : ∀ (f : Nat → Nat → Nat → Nat → S1LocTag),
      (∀ l₁ t₁ x₁ y₁ l₂ t₂ x₂ y₂, f l₁ t₁ x₁ y₁ = f l₂ t₂ x₂ y₂ → l₁ = l₂ ∧ t₁ = t₂ ∧ x₁ = x₂ ∧ y₁ = y₂) →
      ∀ (pairs : List (Nat × Nat)), pairs.Nodup →
      ((List.range 4).flatMap (fun l => (List.range d).flatMap (fun t => pairs.map (fun (x, y) => f l t x y)))).Nodup := by
    intro f hf pairs hp
    apply nodup_flatMap_of_inj _ _ List.nodup_range
    · intro l _
      exact hrf (fun t x y => f l t x y)
        (fun t₁ x₁ y₁ t₂ x₂ y₂ h => (hf l t₁ x₁ y₁ l t₂ x₂ y₂ h).2) pairs hp
    · intro l₁ _ l₂ _ hne b hb₁ hb₂
      rw [List.mem_flatMap] at hb₁ hb₂
      obtain ⟨t₁, _, hb₁⟩ := hb₁; rw [List.mem_map] at hb₁; obtain ⟨⟨x₁, y₁⟩, _, rfl⟩ := hb₁
      obtain ⟨t₂, _, hb₂⟩ := hb₂; rw [List.mem_map] at hb₂; obtain ⟨⟨x₂, y₂⟩, _, h⟩ := hb₂
      exact hne (hf l₂ t₂ x₂ y₂ l₁ t₁ x₁ y₁ h).1.symm
  have h1 : (dataPairs.map fun (i, j) => S1LocTag.dataInit i j).Nodup :=
    nodup_map_of_inj _ (fun a b h => by rcases a with ⟨i₁, j₁⟩; rcases b with ⟨i₂, j₂⟩; injection h with h1 h2; subst h1; subst h2; rfl) _ hdp
  have h2 : (dataPairs.map fun (i, j) => S1LocTag.dataReadout i j).Nodup :=
    nodup_map_of_inj _ (fun a b h => by rcases a with ⟨i₁, j₁⟩; rcases b with ⟨i₂, j₂⟩; injection h with h1 h2; subst h1; subst h2; rfl) _ hdp
  have h3a := hrf (fun t i j => .dataResetIdle i j t) (fun _ _ _ _ _ _ h => by injection h with hi hj ht; exact ⟨ht, hi, hj⟩) dataPairs hdp
  have h3b := hrf (fun t i j => .dataMeasIdle i j t) (fun _ _ _ _ _ _ h => by injection h with hi hj ht; exact ⟨ht, hi, hj⟩) dataPairs hdp
  have h4 := hrf (fun t x y => .zReset x y t) (fun _ _ _ _ _ _ h => by injection h with hx hy ht; exact ⟨ht, hx, hy⟩) facePairs hfp
  have h5 := hrf (fun t x y => .zMeas x y t) (fun _ _ _ _ _ _ h => by injection h with hx hy ht; exact ⟨ht, hx, hy⟩) facePairs hfp
  have h6 := hrf (fun t x y => .xReset x y t) (fun _ _ _ _ _ _ h => by injection h with hx hy ht; exact ⟨ht, hx, hy⟩) facePairs hfp
  have h7 := hrf (fun t x y => .xMeas x y t) (fun _ _ _ _ _ _ h => by injection h with hx hy ht; exact ⟨ht, hx, hy⟩) facePairs hfp
  have h8 := hlrf (fun l t x y => .zCnot l x y t) (fun _ _ _ _ _ _ _ _ h => by injection h with hl hx hy ht; exact ⟨hl, ht, hx, hy⟩) facePairs hfp
  have h9 := hlrf (fun l t x y => .xCnot l x y t) (fun _ _ _ _ _ _ _ _ h => by injection h with hl hx hy ht; exact ⟨hl, ht, hx, hy⟩) facePairs hfp
  have h10 := hlrf (fun l t i j => .dataLayerIdle l i j t) (fun _ _ _ _ _ _ _ _ h => by injection h with hl hi hj ht; exact ⟨hl, ht, hi, hj⟩) dataPairs hdp
  have h11 := hlrf (fun l t x y => .zLayerIdle l x y t) (fun _ _ _ _ _ _ _ _ h => by injection h with hl hx hy ht; exact ⟨hl, ht, hx, hy⟩) facePairs hfp
  have h12 := hlrf (fun l t x y => .xLayerIdle l x y t) (fun _ _ _ _ _ _ _ _ h => by injection h with hl hx hy ht; exact ⟨hl, ht, hx, hy⟩) facePairs hfp
  let ctorTag : S1LocTag → Nat
    | .dataInit .. => 0 | .dataReadout .. => 1 | .dataResetIdle .. => 2 | .dataMeasIdle .. => 3
    | .zReset .. => 4 | .zMeas .. => 5 | .xReset .. => 6 | .xMeas .. => 7
    | .zCnot .. => 8 | .xCnot .. => 9 | .dataLayerIdle .. => 10
    | .zLayerIdle .. => 11 | .xLayerIdle .. => 12
  have happ : ∀ (l₁ l₂ : List S1LocTag) (k : Nat),
      l₁.Nodup → l₂.Nodup → (∀ a ∈ l₁, ctorTag a < k) → (∀ b ∈ l₂, ctorTag b = k) →
      (l₁ ++ l₂).Nodup ∧ (∀ x ∈ l₁ ++ l₂, ctorTag x < k + 1) := by
    intro l₁ l₂ k hn₁ hn₂ hlt heq
    constructor
    · exact nodup_append_of_disj hn₁ hn₂ (fun a ha hb => by have := hlt a ha; have := heq a hb; omega)
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · have := hlt x h; omega
      · have := heq x h; omega
  have ht1 : ∀ a ∈ dataPairs.map (fun (i, j) => S1LocTag.dataInit i j), ctorTag a < 1 := by
    intro a ha; rw [List.mem_map] at ha; obtain ⟨⟨i, j⟩, _, rfl⟩ := ha; simp [ctorTag]
  have ht2 : ∀ a ∈ dataPairs.map (fun (i, j) => S1LocTag.dataReadout i j), ctorTag a = 1 := by
    intro a ha; rw [List.mem_map] at ha; obtain ⟨⟨i, j⟩, _, rfl⟩ := ha; rfl
  have htr : ∀ (f : Nat → Nat → Nat → S1LocTag) (k : Nat) (pairs : List (Nat × Nat)),
      (∀ t x y, ctorTag (f t x y) = k) →
      ∀ a ∈ (List.range d).flatMap (fun t => pairs.map (fun (x, y) => f t x y)), ctorTag a = k := by
    intro f k pairs hf a ha
    rw [List.mem_flatMap] at ha; obtain ⟨t, _, ha⟩ := ha
    rw [List.mem_map] at ha; obtain ⟨⟨x, y⟩, _, rfl⟩ := ha; exact hf t x y
  have htlr : ∀ (f : Nat → Nat → Nat → Nat → S1LocTag) (k : Nat) (pairs : List (Nat × Nat)),
      (∀ l t x y, ctorTag (f l t x y) = k) →
      ∀ a ∈ (List.range 4).flatMap (fun l => (List.range d).flatMap (fun t => pairs.map (fun (x, y) => f l t x y))),
        ctorTag a = k := by
    intro f k pairs hf a ha
    rw [List.mem_flatMap] at ha; obtain ⟨l, _, ha⟩ := ha
    rw [List.mem_flatMap] at ha; obtain ⟨t, _, ha⟩ := ha
    rw [List.mem_map] at ha; obtain ⟨⟨x, y⟩, _, rfl⟩ := ha; exact hf l t x y
  have s2 := happ _ _ 1 h1 h2 ht1 ht2
  have s3a := happ _ _ 2 s2.1 h3a s2.2 (htr (fun t i j => .dataResetIdle i j t) 2 dataPairs fun _ _ _ => rfl)
  have s3b := happ _ _ 3 s3a.1 h3b s3a.2 (htr (fun t i j => .dataMeasIdle i j t) 3 dataPairs fun _ _ _ => rfl)
  have s4 := happ _ _ 4 s3b.1 h4 s3b.2 (htr (fun t x y => .zReset x y t) 4 facePairs fun _ _ _ => rfl)
  have s5 := happ _ _ 5 s4.1 h5 s4.2 (htr (fun t x y => .zMeas x y t) 5 facePairs fun _ _ _ => rfl)
  have s6 := happ _ _ 6 s5.1 h6 s5.2 (htr (fun t x y => .xReset x y t) 6 facePairs fun _ _ _ => rfl)
  have s7 := happ _ _ 7 s6.1 h7 s6.2 (htr (fun t x y => .xMeas x y t) 7 facePairs fun _ _ _ => rfl)
  have s8 := happ _ _ 8 s7.1 h8 s7.2 (htlr (fun l t x y => .zCnot l x y t) 8 facePairs fun _ _ _ _ => rfl)
  have s9 := happ _ _ 9 s8.1 h9 s8.2 (htlr (fun l t x y => .xCnot l x y t) 9 facePairs fun _ _ _ _ => rfl)
  have s10 := happ _ _ 10 s9.1 h10 s9.2 (htlr (fun l t i j => .dataLayerIdle l i j t) 10 dataPairs fun _ _ _ _ => rfl)
  have s11 := happ _ _ 11 s10.1 h11 s10.2 (htlr (fun l t x y => .zLayerIdle l x y t) 11 facePairs fun _ _ _ _ => rfl)
  have s12 := happ _ _ 12 s11.1 h12 s11.2 (htlr (fun l t x y => .xLayerIdle l x y t) 12 facePairs fun _ _ _ _ => rfl)
  exact s12.1
private theorem mem_s1PhysLocs_iff (d : Nat) (tag : S1LocTag) :
    tag ∈ s1PhysLocs d ↔ s1LocValid d tag = true := by
  constructor
  · intro h; unfold s1PhysLocs at h; exact (List.mem_filter.mp h).2
  · intro hv
    unfold s1PhysLocs
    rw [List.mem_filter]
    refine ⟨?_, hv⟩
    cases tag with
    | dataInit i j =>
        simp only [s1LocValid, decide_eq_true_eq] at hv
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
        left; left; left; left; left; left; left; left; left; left; left; left
        exact ⟨(i, j), ⟨i, hv.1, j, hv.2, rfl⟩, rfl⟩
    | dataReadout i j =>
        simp only [s1LocValid, decide_eq_true_eq] at hv
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
        left; left; left; left; left; left; left; left; left; left; left; right
        exact ⟨(i, j), ⟨i, hv.1, j, hv.2, rfl⟩, rfl⟩
    | dataResetIdle i j t =>
        simp only [s1LocValid, decide_eq_true_eq] at hv
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
        left; left; left; left; left; left; left; left; left; left; right
        exact ⟨t, hv.2.2, (i, j), ⟨i, hv.1, j, hv.2.1, rfl⟩, rfl⟩
    | dataMeasIdle i j t =>
        simp only [s1LocValid, decide_eq_true_eq] at hv
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
        left; left; left; left; left; left; left; left; left; right
        exact ⟨t, hv.2.2, (i, j), ⟨i, hv.1, j, hv.2.1, rfl⟩, rfl⟩
    | zReset x y t =>
        simp only [s1LocValid, s1IsZAnc, Bool.and_eq_true, decide_eq_true_eq] at hv
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
        left; left; left; left; left; left; left; left; right
        exact ⟨t, hv.2, (x, y), ⟨x, by omega, y, by omega, rfl⟩, rfl⟩
    | zMeas x y t =>
        simp only [s1LocValid, s1IsZAnc, Bool.and_eq_true, decide_eq_true_eq] at hv
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
        left; left; left; left; left; left; left; right
        exact ⟨t, hv.2, (x, y), ⟨x, by omega, y, by omega, rfl⟩, rfl⟩
    | xReset x y t =>
        simp only [s1LocValid, s1IsXAnc, Bool.and_eq_true, decide_eq_true_eq] at hv
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
        left; left; left; left; left; left; right
        exact ⟨t, hv.2, (x, y), ⟨x, by omega, y, by omega, rfl⟩, rfl⟩
    | xMeas x y t =>
        simp only [s1LocValid, s1IsXAnc, Bool.and_eq_true, decide_eq_true_eq] at hv
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
        left; left; left; left; left; right
        exact ⟨t, hv.2, (x, y), ⟨x, by omega, y, by omega, rfl⟩, rfl⟩
    | zCnot l x y t =>
        simp only [s1LocValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        have hz : s1IsZAnc d x y = true := by
          unfold s1ZNb at hv; split at hv <;> simp_all
        simp only [s1IsZAnc, decide_eq_true_eq] at hz
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
        left; left; left; left; right
        exact ⟨l, hv.1.1, t, hv.1.2, (x, y), ⟨x, by omega, y, by omega, rfl⟩, rfl⟩
    | xCnot l x y t =>
        simp only [s1LocValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        have hx : s1IsXAnc d x y = true := by
          unfold s1XNb at hv; split at hv <;> simp_all
        simp only [s1IsXAnc, decide_eq_true_eq] at hx
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
        left; left; left; right
        exact ⟨l, hv.1.1, t, hv.1.2, (x, y), ⟨x, by omega, y, by omega, rfl⟩, rfl⟩
    | dataLayerIdle l i j t =>
        simp only [s1LocValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
        left; left; right
        exact ⟨l, hv.1.1.1, t, hv.1.1.2.2.2, (i, j), ⟨i, hv.1.1.2.1, j, hv.1.1.2.2.1, rfl⟩, rfl⟩
    | zLayerIdle l x y t =>
        simp only [s1LocValid, s1IsZAnc, Bool.and_eq_true, decide_eq_true_eq] at hv
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
        left; right
        exact ⟨l, hv.1.1.1, t, hv.1.1.2, (x, y), ⟨x, by omega, y, by omega, rfl⟩, rfl⟩
    | xLayerIdle l x y t =>
        simp only [s1LocValid, s1IsXAnc, Bool.and_eq_true, decide_eq_true_eq] at hv
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
        right
        exact ⟨l, hv.1.1.1, t, hv.1.1.2, (x, y), ⟨x, by omega, y, by omega, rfl⟩, rfl⟩
set_option maxHeartbeats 800000 in
/-- Lookup function converting a configuration `cfg : Fin (s1NumPhysLocs d) → Pauli2` to a
    tag-indexed Pauli fault map `S1LocTag → Pauli2` (returning `(I, I)` for invalid tags). -/
def s1CfgLookup (d : Nat) (cfg : Fin (s1NumPhysLocs d) → Pauli2) (tag : S1LocTag) : Pauli2 :=
  match (List.finRange (s1NumPhysLocs d)).find? (fun ℓ => (s1PhysLocs d)[ℓ.val]'ℓ.isLt == tag) with
  | some ℓ => cfg ℓ
  | none => (.I, .I)
/-- Extract the two Pauli-`X` bits `(b1, b2)` from a configuration `cfg` at tag `tag`. -/
def s1CfgBit (d : Nat) (cfg : Fin (s1NumPhysLocs d) → Pauli2) (port : Bool) (tag : S1LocTag) : Bool :=
  let p := s1CfgLookup d cfg tag
  if port then pauli1X p.2 else pauli1X p.1
/-- Output of the literal Pauli-`X`-frame simulator for the `d`-round S1 MBG circuit:
    - `mZ x y t`: `Z`-ancilla measurement outcome at face `(x, y)` in round `t < d`
    - `mData i j`: final `Z`-basis data readout at `(i, j)` after round `d - 1`. -/
structure S1SimOut where
  mZ : Nat → Nat → Nat → Bool
  mData : Nat → Nat → Bool
/-- One MBG CNOT layer (`layer ∈ {0, 1, 2, 3}`) in round `t` of the Pauli-`X`-frame simulator,
    parameterized directly by the two Pauli-`X` fault-bit functions `b1 b2 : S1LocTag → Bool`.
    - Ideal CNOTs act simultaneously on disjoint pairs:
      `Z(x,y) ↦ Z(x,y) ⊕ D(s1ZNb layer x y)` and `D(i,j) ↦ D(i,j) ⊕ X(s1DataXNb layer i j)`.
    - Post-layer faults inject `b1`/`b2` on each CNOT's control/target or `b1` on each idle qubit. -/
def s1StepLayer (d : Nat) (b1 b2 : S1LocTag → Bool) (t layer : Nat)
    (st : (Nat → Nat → Bool) × (Nat → Nat → Bool) × (Nat → Nat → Bool)) :
    (Nat → Nat → Bool) × (Nat → Nat → Bool) × (Nat → Nat → Bool) :=
  let (xD, xZ, xX) := st
  let xZ' := fun x y =>
    if s1IsZAnc d x y then
      match s1ZNb d layer x y with
      | some (i, j) => xor (xor (xZ x y) (xD i j)) (b2 (.zCnot layer x y t))
      | none => xor (xZ x y) (b1 (.zLayerIdle layer x y t))
    else false
  let xD' := fun i j =>
    if i < d ∧ j < d then
      let cnotD := match s1DataXNb d layer i j with
        | some (x, y) => xor (xD i j) (xX x y)
        | none => xD i j
      let faultD := match s1DataZNb d layer i j with
        | some (x, y) => b1 (.zCnot layer x y t)
        | none => match s1DataXNb d layer i j with
          | some (x, y) => b2 (.xCnot layer x y t)
          | none => b1 (.dataLayerIdle layer i j t)
      xor cnotD faultD
    else false
  let xX' := fun x y =>
    if s1IsXAnc d x y then
      let faultX := if (s1XNb d layer x y).isSome then b1 (.xCnot layer x y t) else b1 (.xLayerIdle layer x y t)
      xor (xX x y) faultX
    else false
  (xD', xZ', xX')
/-- One full syndrome-extraction round `t` of the S1 MBG circuit:
    ancilla reset + data reset-tick idle → 4 MBG CNOT layers → `Z`/`X`-ancilla measurement +
    data measurement-tick idle. -/
def s1RunRound (d : Nat) (b1 b2 : S1LocTag → Bool) (t : Nat) (xData : Nat → Nat → Bool) :
    (Nat → Nat → Bool) × (Nat → Nat → Bool) :=
  let xD0 := fun i j =>
    if i < d ∧ j < d then xor (xData i j) (b1 (.dataResetIdle i j t))
    else false
  let xZ0 := fun x y => if s1IsZAnc d x y then b1 (.zReset x y t) else false
  let xX0 := fun x y => if s1IsXAnc d x y then b1 (.xReset x y t) else false
  let st1 := s1StepLayer d b1 b2 t 0 (xD0, xZ0, xX0)
  let st2 := s1StepLayer d b1 b2 t 1 st1
  let st3 := s1StepLayer d b1 b2 t 2 st2
  let (xD4, xZ4, _) := s1StepLayer d b1 b2 t 3 st3
  let xD5 := fun i j =>
    if i < d ∧ j < d then xor (xD4 i j) (b1 (.dataMeasIdle i j t))
    else false
  let mZt := fun x y => if s1IsZAnc d x y then xor (xZ4 x y) (b1 (.zMeas x y t)) else false
  (xD5, mZt)
/-- Run rounds `0, 1, ..., n - 1` sequentially, returning `(xData_after_n, mZ)`. -/
def s1RunRounds (d : Nat) (b1 b2 : S1LocTag → Bool) :
    Nat → (Nat → Nat → Bool) × (Nat → Nat → Nat → Bool)
  | 0 =>
      (fun i j => if i < d ∧ j < d then b1 (.dataInit i j) else false,
       fun _ _ _ => false)
  | n + 1 =>
      let (xDPrev, mZPrev) := s1RunRounds d b1 b2 n
      let (xDNext, mZn) := s1RunRound d b1 b2 n xDPrev
      (xDNext, fun x y t => if t == n then mZn x y else mZPrev x y t)
/-- Complete `d`-round S1 MBG circuit simulation in the Pauli-`X` frame. -/
def s1SimBits (d : Nat) (b1 b2 : S1LocTag → Bool) : S1SimOut :=
  let (xDFinal, mZ) := s1RunRounds d b1 b2 d
  { mZ := mZ
    mData := fun i j => if i < d ∧ j < d then xor (xDFinal i j) (b1 (.dataReadout i j)) else false }
/-- Physical simulator `s1Simulate d cfg` taking a circuit-level Pauli configuration. -/
def s1Simulate (d : Nat) (cfg : Fin (s1NumPhysLocs d) → Pauli2) : S1SimOut :=
  s1SimBits d (s1CfgBit d cfg false) (s1CfgBit d cfg true)
/-- `Z`-stabilizer data parity at face `(x, y)` (for final `Z`-basis data readout comparison). -/
def s1ZStabData (d : Nat) (mData : Nat → Nat → Bool) (x y : Nat) : Bool :=
  let b0 := if 1 ≤ x ∧ 1 ≤ y then mData (x - 1) (y - 1) else false
  let b1 := if x < d ∧ 1 ≤ y then mData x (y - 1) else false
  let b2 := if 1 ≤ x ∧ y < d then mData (x - 1) y else false
  let b3 := if x < d ∧ y < d then mData x y else false
  xor (xor b0 b1) (xor b2 b3)
/-- Physical `Z`-detector outcome at spacetime vertex `v = (x, y, t)` (adapted from Supplementary S1 Eq. (S12)
    plus final `Z`-basis data readout comparison at `t = d`). -/
def s1PhysDetZOf (d : Nat) (out : S1SimOut) (v : Fin (s1NumVerts d)) : Bool :=
  let x := s1VertX d v
  let y := s1VertY d v
  let t := s1VertT d v
  if s1IsZAnc d x y then
    if t == 0 then out.mZ x y 0
    else if t < d then xor (out.mZ x y t) (out.mZ x y (t - 1))
    else xor (s1ZStabData d out.mData x y) (out.mZ x y (d - 1))
  else false
/-- Physical logical `Z̄_L` readout parity `⊕_{j=0}^{d-1} mData(0, j)`. -/
def s1PhysLogicalZOf (d : Nat) (out : S1SimOut) : Bool :=
  (List.range d).foldl (fun acc j => xor acc (out.mData 0 j)) false
/-- Left-boundary (`B₁`) parity of an edge subset `A : Fin E → Bool`: XOR of
    `xor (B₁ (uEp G e)) (B₁ (vEp G e))` over all edges `e` with `A e = true`. -/
def leftBoundaryParity {V E : Nat} (G : FinGraph V E) (B₁ : Fin V → Bool) (A : Fin E → Bool) : Bool :=
  (List.finRange E).foldl (fun acc e =>
    if A e then xor acc (xor (B₁ (uEp G e)) (B₁ (vEp G e))) else acc) false
private theorem leftBoundaryParity_eq_degSum_mod2 {V E : Nat} (G : FinGraph V E) (B₁ : Fin V → Bool)
    (A : Fin E → Bool) :
    leftBoundaryParity G B₁ A =
    ((List.finRange V).foldl (fun acc v => acc + if B₁ v then degE G A v else 0) 0 % 2 == 1) := by
  have hdeg : ∀ (v : Fin V) (l : List (Fin E)),
      l.countP (fun e => A e && (uEp G e == v || vEp G e == v)) =
      l.foldl (fun acc e => acc + if A e && (uEp G e == v || vEp G e == v) then 1 else 0) 0 := by
    intro v l
    have hgen : ∀ (k : Nat),
        k + l.countP (fun e => A e && (uEp G e == v || vEp G e == v)) =
        l.foldl (fun acc e => acc + if A e && (uEp G e == v || vEp G e == v) then 1 else 0) k := by
      induction l with
      | nil => intro k; simp
      | cons e es ih =>
          intro k
          rw [List.countP_cons, List.foldl_cons]
          cases A e && (uEp G e == v || vEp G e == v)
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih k
          · simp only [↓reduceIte, ← ih (k + 1)]; omega
    have h0 := hgen 0; simpa using h0
  have hswap : ∀ (lv : List (Fin V)) (le : List (Fin E)),
      lv.foldl (fun acc v => acc + if B₁ v then le.countP (fun e => A e && (uEp G e == v || vEp G e == v)) else 0) 0 =
      le.foldl (fun acc e => acc + if A e then lv.countP (fun v => B₁ v && (uEp G e == v || vEp G e == v)) else 0) 0 := by
    intro lv le
    have hadd_v : ∀ (l : List (Fin V)) (f : Fin V → Nat) (k : Nat),
        l.foldl (fun acc v => acc + f v) k = k + l.foldl (fun acc v => acc + f v) 0 := by
      intro l f
      induction l with
      | nil => intro k; simp
      | cons x xs ih =>
          intro k
          rw [List.foldl_cons, List.foldl_cons, ih (k + f x), ih (0 + f x)]
          omega
    have hadd_e : ∀ (l : List (Fin E)) (f : Fin E → Nat) (k : Nat),
        l.foldl (fun acc e => acc + f e) k = k + l.foldl (fun acc e => acc + f e) 0 := by
      intro l f
      induction l with
      | nil => intro k; simp
      | cons x xs ih =>
          intro k
          rw [List.foldl_cons, List.foldl_cons, ih (k + f x), ih (0 + f x)]
          omega
    induction lv with
    | nil =>
        simp only [List.foldl_nil, List.countP_nil]
        have hzero : ∀ (l : List (Fin E)) (k : Nat),
            l.foldl (fun acc e => acc + if A e then 0 else 0) k = k := by
          intro l; induction l with
          | nil => intro k; rfl
          | cons e es ih => intro k; rw [List.foldl_cons]; cases A e <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> exact ih k
        exact (hzero le 0).symm
    | cons v vs ih =>
        rw [List.foldl_cons, hadd_v vs _ (0 + _), ih]
        simp only [Nat.zero_add]
        have hcomb : ∀ (l : List (Fin E)),
            (if B₁ v then l.countP (fun e => A e && (uEp G e == v || vEp G e == v)) else 0) +
            l.foldl (fun acc e => acc + if A e then vs.countP (fun w => B₁ w && (uEp G e == w || vEp G e == w)) else 0) 0 =
            l.foldl (fun acc e => acc + if A e then (v :: vs).countP (fun w => B₁ w && (uEp G e == w || vEp G e == w)) else 0) 0 := by
          intro l
          induction l with
          | nil => simp
          | cons e es ihe =>
              rw [List.countP_cons, List.foldl_cons, List.foldl_cons,
                  hadd_e es _ (0 + _), hadd_e es _ (0 + _), List.countP_cons]
              simp only [Nat.zero_add]
              cases hB : B₁ v
              · simp only [hB, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at ihe ⊢
                cases hA : A e <;> cases hI : (uEp G e == v || vEp G e == v) <;>
                  simp only [hA, hI, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
                             Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add] <;>
                  omega
              · simp only [hB, ↓reduceIte] at ihe ⊢
                cases hA : A e <;> cases hI : (uEp G e == v || vEp G e == v) <;>
                  simp only [hA, hI, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
                             Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add] <;>
                  omega
        exact hcomb le
  have hedge_cnt : ∀ (e : Fin E),
      ((List.finRange V).countP (fun v => B₁ v && (uEp G e == v || vEp G e == v))) % 2 =
      if xor (B₁ (uEp G e)) (B₁ (vEp G e)) then 1 else 0 := by
    intro e
    have hne : uEp G e ≠ vEp G e := G.ep_ne e
    have hcnt : ∀ (l : List (Fin V)), l.Nodup →
        l.countP (fun v => B₁ v && (uEp G e == v || vEp G e == v)) =
        (if uEp G e ∈ l ∧ B₁ (uEp G e) then 1 else 0) +
        (if vEp G e ∈ l ∧ B₁ (vEp G e) then 1 else 0) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons w ws ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [List.countP_cons, ih hnd.2]
          by_cases hu : uEp G e = w
          · have hv : vEp G e ≠ w := fun h => hne (hu.trans h.symm)
            have hbu : (uEp G e == w) = true := beq_iff_eq.mpr hu
            have hbv : (vEp G e == w) = false := beq_false_of_ne hv
            have hun : uEp G e ∉ ws := by rw [hu]; exact hnd.1
            have hvm : (vEp G e ∈ w :: ws) ↔ (vEp G e ∈ ws) := by simp [List.mem_cons, hv]
            simp only [hbu, hbv, Bool.true_or, Bool.and_true, List.mem_cons, hu, true_or, true_and,
                       hun, hnd.1, false_and, hvm, ↓reduceIte]
            cases hBw : B₁ w <;> simp [hBw] <;> omega
          · by_cases hv : vEp G e = w
            · have hbu : (uEp G e == w) = false := beq_false_of_ne hu
              have hbv : (vEp G e == w) = true := beq_iff_eq.mpr hv
              have hvn : vEp G e ∉ ws := by rw [hv]; exact hnd.1
              have hum : (uEp G e ∈ w :: ws) ↔ (uEp G e ∈ ws) := by simp [List.mem_cons, hu]
              simp only [hbu, hbv, Bool.false_or, Bool.and_true, List.mem_cons, hv, true_or, true_and,
                         hvn, hnd.1, false_and, hum, ↓reduceIte]
              cases hBw : B₁ w <;> simp [hBw] <;> omega
            · have hbu : (uEp G e == w) = false := beq_false_of_ne hu
              have hbv : (vEp G e == w) = false := beq_false_of_ne hv
              have hum : (uEp G e ∈ w :: ws) ↔ (uEp G e ∈ ws) := by simp [List.mem_cons, hu]
              have hvm : (vEp G e ∈ w :: ws) ↔ (vEp G e ∈ ws) := by simp [List.mem_cons, hv]
              simp only [hbu, hbv, Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                         Nat.add_zero, hum, hvm]
    rw [hcnt (List.finRange V) (List.nodup_finRange V)]
    simp only [List.mem_finRange, true_and]
    cases B₁ (uEp G e) <;> cases B₁ (vEp G e) <;> rfl
  unfold leftBoundaryParity degE
  rw [hswap (List.finRange V) (List.finRange E)]
  have hfold_mod2 : ∀ (l : List (Fin E)) (b : Bool) (k : Nat),
      (k % 2 == 1) = b →
      l.foldl (fun acc e => if A e then xor acc (xor (B₁ (uEp G e)) (B₁ (vEp G e))) else acc) b =
      (l.foldl (fun acc e => acc + if A e then (List.finRange V).countP (fun v => B₁ v && (uEp G e == v || vEp G e == v)) else 0) k % 2 == 1) := by
    intro l
    induction l with
    | nil => intro b k hk; exact hk.symm
    | cons e es ih =>
        intro b k hk
        rw [List.foldl_cons, List.foldl_cons]
        apply ih
        have he := hedge_cnt e
        cases hA : A e
        · simpa using hk
        · simp only [↓reduceIte]
          have hmod : (k + (List.finRange V).countP (fun v => B₁ v && (uEp G e == v || vEp G e == v))) % 2 =
                      (k % 2 + ((List.finRange V).countP (fun v => B₁ v && (uEp G e == v || vEp G e == v)) % 2)) % 2 := by
            omega
          rw [hmod, he]
          have hk2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
          rcases hk2 with hk0 | hk1
          · cases hB : xor (B₁ (uEp G e)) (B₁ (vEp G e)) <;> cases b <;> simp [hk0] at hk ⊢
          · cases hB : xor (B₁ (uEp G e)) (B₁ (vEp G e)) <;> cases b <;> simp [hk1] at hk ⊢
  exact hfold_mod2 (List.finRange E) false 0 rfl
/-- Physical Union-Find corrected `Z`-memory logical failure event:
    simulate the encoded circuit `s1Simulate d cfg`, extract physical `Z`-detectors
    `s1PhysDetZOf`, run syndrome-only `ufDecode` on `s1ZGraph d`, and XOR the physical
    `Z̄_L` readout parity with the `B₁`-boundary parity of the UF correction. -/
def s1PhysUFLogicalFailure (d : Nat) (cfg : Fin (s1NumPhysLocs d) → Pauli2) : Bool :=
  let out := s1Simulate d cfg
  let syn := s1PhysDetZOf d out
  let corr := ufDecode (s1ZGraph d) (s1Boundary d) syn
  xor (s1PhysLogicalZOf d out) (leftBoundaryParity (s1ZGraph d) (s1LeftBoundaryPred d) corr)
/-- Exact detector-edge key flipped by a single Pauli-`X` fault on port `port` (`false` = `.1`,
    `true` = `.2`) of physical circuit location `tag`. -/
def s1PortEdgeKey (d : Nat) (tag : S1LocTag) (port : Bool) : Option (Nat × Nat × Nat × Nat) :=
  match tag, port with
  | .dataInit i j, false =>
      some (if (i + j) % 2 == 0 then (0, i, j, 0) else (1, i, j + 1, 0))
  | .dataReadout i j, false =>
      some (if (i + j) % 2 == 0 then (0, i, j, d) else (1, i, j + 1, d))
  | .dataResetIdle i j t, false =>
      some (if (i + j) % 2 == 0 then (0, i, j, t) else (1, i, j + 1, t))
  | .dataMeasIdle i j t, false =>
      some (if (i + j) % 2 == 0 then (0, i, j, t + 1) else (1, i, j + 1, t + 1))
  | .zReset x y t, false => some (2, x, y, t)
  | .zMeas x y t, false => some (2, x, y, t)
  | .zLayerIdle _ x y t, false => some (2, x, y, t)
  | .zCnot _ x y t, true => some (2, x, y, t)
  | .zCnot 0 x y t, false => some (3, x - 1, y - 1, t)
  | .zCnot 1 x y t, false => some (4, x, y, t)
  | .zCnot 2 x y t, false => some (1, x - 1, y + 1, t + 1)
  | .zCnot 3 x y t, false => some (0, x, y, t + 1)
  | .xCnot 0 x y t, false => if 1 ≤ x then some (1, x - 1, y, t) else none
  | .xCnot 1 x y t, false => if 1 ≤ x ∧ x < d then some (5, x, y - 1, t) else none
  | .xCnot 2 x y t, false => if x < d then some (1, x, y + 1, t + 1) else none
  | .xCnot 0 x y t, true => if 1 ≤ x then some (1, x - 1, y, t) else none
  | .xCnot 1 x y t, true => if 1 ≤ x then some (3, x - 1, y, t) else none
  | .xCnot 2 x y t, true => if x < d then some (3, x, y - 1, t) else none
  | .xCnot 3 x y t, true => if x < d then some (1, x, y + 1, t + 1) else none
  | .dataLayerIdle 0 i j t, false =>
      some (if (i + j) % 2 == 0 then (3, i, j, t) else (1, i, j + 1, t))
  | .dataLayerIdle 1 i j t, false =>
      some (if (i + j) % 2 == 0 then (3, i, j, t) else (4, i, j + 1, t))
  | .dataLayerIdle 2 i j t, false =>
      some (if (i + j) % 2 == 0 then (3, i, j, t) else (1, i, j + 1, t + 1))
  | .dataLayerIdle 3 i j t, false =>
      some (if (i + j) % 2 == 0 then (0, i, j, t + 1) else (1, i, j + 1, t + 1))
  | _, _ => none
/-- Lookup the `Fin (s1NumEdges d)` index corresponding to an edge key (if valid). -/
def s1FindEdge (d : Nat) (key : Nat × Nat × Nat × Nat) : Option (Fin (s1NumEdges d)) :=
  (List.finRange (s1NumEdges d)).find? (fun e => (s1ValidEdgeKeys d)[e.val]'e.isLt == key)
private theorem s1_list_find?_some {α : Type} {p : α → Bool} {l : List α} {a : α}
    (h : l.find? p = some a) : p a = true := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
      simp only [List.find?] at h
      cases hx : p x
      · rw [hx] at h; exact ih h
      · rw [hx] at h; cases h; exact hx
private theorem s1FindEdge_some_iff (d : Nat) (key : Nat × Nat × Nat × Nat) (e : Fin (s1NumEdges d)) :
    s1FindEdge d key = some e ↔ (s1ValidEdgeKeys d)[e.val]'e.isLt = key := by
  constructor
  · intro h
    have hf := s1_list_find?_some h
    exact beq_iff_eq.mp hf
  · intro h
    unfold s1FindEdge
    have hmem : e ∈ List.finRange (s1NumEdges d) := List.mem_finRange e
    have hsat : ((s1ValidEdgeKeys d)[e.val]'e.isLt == key) = true := beq_iff_eq.mpr h
    cases hf : (List.finRange (s1NumEdges d)).find? (fun e' => (s1ValidEdgeKeys d)[e'.val]'e'.isLt == key) with
    | none =>
        have hfalse := List.find?_eq_none.mp hf e hmem
        simp [hsat] at hfalse
    | some e' =>
        have hf' := s1_list_find?_some hf
        have he' := beq_iff_eq.mp hf'
        have : e' = e := s1EdgeKey_inj d e' e (he'.trans h.symm)
        subst this; rfl
private theorem s1FindEdge_of_valid (d : Nat) (key : Nat × Nat × Nat × Nat) (hv : s1EdgeValid d key = true) :
    ∃ e : Fin (s1NumEdges d), (s1ValidEdgeKeys d)[e.val]'e.isLt = key := by
  have hmem : key ∈ s1ValidEdgeKeys d := by
    unfold s1ValidEdgeKeys
    rw [List.mem_filter]
    refine ⟨?_, hv⟩
    rcases key with ⟨k, x, y, t⟩
    unfold s1RawEdgeKeys
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    match k with
    | 0 =>
        simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        exact ⟨0, by omega, x, by omega, y, by omega, t, by omega, rfl⟩
    | 1 =>
        simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        exact ⟨1, by omega, x, by omega, y, by omega, t, by omega, rfl⟩
    | 2 =>
        simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        exact ⟨2, by omega, x, by omega, y, by omega, t, by omega, rfl⟩
    | 3 =>
        simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        exact ⟨3, by omega, x, by omega, y, by omega, t, by omega, rfl⟩
    | 4 =>
        simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        exact ⟨4, by omega, x, by omega, y, by omega, t, by omega, rfl⟩
    | 5 =>
        simp only [s1EdgeValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        exact ⟨5, by omega, x, by omega, y, by omega, t, by omega, rfl⟩
    | _ + 6 => simp [s1EdgeValid] at hv
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  exact ⟨⟨i, hi⟩, heq⟩
/-- Exact Pauli-dependent edge flip contribution of physical location `tag` with outcome `p`. -/
def s1PhysLocPauliEdge (d : Nat) (tag : S1LocTag) (p : Pauli2) (e : Fin (s1NumEdges d)) : Bool :=
  let key := (s1ValidEdgeKeys d)[e.val]'e.isLt
  xor (pauli1X p.1 && (s1PortEdgeKey d tag false == some key))
      (pauli1X p.2 && (s1PortEdgeKey d tag true == some key))
private theorem s1NumEdges_eq (d : Nat) : s1NumEdges d = (s1ValidEdgeKeys d).length := rfl
private theorem s1NumPhysLocs_eq (d : Nat) : s1NumPhysLocs d = (s1PhysLocs d).length := rfl
/-- Exact `𝔽₂`-XOR detector-edge parity `s1PhysEdgeParity d cfg e` induced by physical
    circuit-level Pauli fault configuration `cfg`. -/
def s1PhysEdgeParity (d : Nat) (cfg : Fin (s1NumPhysLocs d) → Pauli2) (e : Fin (s1NumEdges d)) : Bool :=
  (List.finRange (s1NumPhysLocs d)).foldl
    (fun acc ℓ => xor acc (s1PhysLocPauliEdge d ((s1PhysLocs d)[ℓ.val]'(s1NumPhysLocs_eq d ▸ ℓ.isLt)) (cfg ℓ) e)) false
/-- Helper converting two optional edges to a list of length at most 2 (keeps `s1PhysLocs` opaque). -/
def s1Opt2ToList {α : Type} (o1 o2 : Option α) : List α :=
  match o1, o2 with
  | none, none => []
  | some e1, none => [e1]
  | none, some e2 => [e2]
  | some e1, some e2 => [e1, e2]
private theorem s1Opt2ToList_len_le {α : Type} (o1 o2 : Option α) :
    (s1Opt2ToList o1 o2).length ≤ 2 := by
  cases o1 <;> cases o2 <;> simp [s1Opt2ToList]
/-- Static support list `phi ℓ` of detector edges possibly flipped by physical location `ℓ` (`|phi ℓ| ≤ K = 2`). -/
def s1PhysLocSupport (d : Nat) (ℓ : Fin (s1NumPhysLocs d)) : List (Fin (s1NumEdges d)) :=
  let tag := (s1PhysLocs d)[ℓ.val]'(s1NumPhysLocs_eq d ▸ ℓ.isLt)
  s1Opt2ToList ((s1PortEdgeKey d tag false).bind (s1FindEdge d))
               ((s1PortEdgeKey d tag true).bind (s1FindEdge d))
/-- Explicit candidate-location cover of size `≤ 6` for every valid detector-edge key `key`,
    proving uniform edge multiplicity `M = 6` with zero location aggregation. -/
def s1EdgeCandidateLocs (d : Nat) (key : Nat × Nat × Nat × Nat) : List S1LocTag :=
  match key with
  | (0, x, y, t) =>
      let lStart := if t == 0 then S1LocTag.dataInit x y
                    else S1LocTag.dataMeasIdle x y (t - 1)
      let lEnd := if t == d then S1LocTag.dataReadout x y
                  else S1LocTag.dataResetIdle x y t
      let lPrev := if 1 ≤ x then S1LocTag.zCnot 3 x y (t - 1)
                   else S1LocTag.dataLayerIdle 3 x y (t - 1)
      [lStart, lEnd, lPrev]
  | (1, x, y, t) =>
      let lStart := if t == 0 then S1LocTag.dataInit x (y - 1)
                    else S1LocTag.dataMeasIdle x (y - 1) (t - 1)
      let lEnd := if t == d then S1LocTag.dataReadout x (y - 1)
                  else S1LocTag.dataResetIdle x (y - 1) t
      let l0 := if y < d then S1LocTag.xCnot 0 (x + 1) y t
                else S1LocTag.dataLayerIdle 0 x (y - 1) t
      let l2 := if x + 1 < d then S1LocTag.zCnot 2 (x + 1) (y - 1) (t - 1)
                else S1LocTag.dataLayerIdle 2 x (y - 1) (t - 1)
      let l3 := if 1 ≤ y - 1 then S1LocTag.xCnot 3 x (y - 1) (t - 1)
                else S1LocTag.dataLayerIdle 3 x (y - 1) (t - 1)
      let l2x := S1LocTag.xCnot 2 x (y - 1) (t - 1)
      [lStart, lEnd, l0, l2, l3, l2x]
  | (2, x, y, t) =>
      let zL (l : Nat) := if (s1ZNb d l x y).isSome then S1LocTag.zCnot l x y t
                          else S1LocTag.zLayerIdle l x y t
      [.zReset x y t, .zMeas x y t, zL 0, zL 1, zL 2, zL 3]
  | (3, x, y, t) =>
      let l0 := if x + 1 < d then S1LocTag.zCnot 0 (x + 1) (y + 1) t
                else S1LocTag.dataLayerIdle 0 x y t
      let l1 := if 1 ≤ y then S1LocTag.xCnot 1 (x + 1) y t
                else S1LocTag.dataLayerIdle 1 x y t
      let l2 := if y + 1 < d then S1LocTag.xCnot 2 x (y + 1) t
                else S1LocTag.dataLayerIdle 2 x y t
      [l0, l1, l2]
  | (4, x, y, t) =>
      let l1 := if 1 ≤ x then S1LocTag.zCnot 1 x y t
                else S1LocTag.dataLayerIdle 1 x (y - 1) t
      [l1]
  | (5, x, y, t) =>
      [.xCnot 1 x (y + 1) t]
  | _ => []
private theorem s1EdgeCandidateLocs_length_le_6 (d : Nat) (key : Nat × Nat × Nat × Nat) :
    (s1EdgeCandidateLocs d key).length ≤ 6 := by
  rcases key with ⟨k, x, y, t⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [s1EdgeCandidateLocs]
  | _ + 6 => simp [s1EdgeCandidateLocs]
private theorem s1PortEdgeKey_mem_candidates (d : Nat) (tag : S1LocTag) (hval : s1LocValid d tag = true)
    (port : Bool) (key : Nat × Nat × Nat × Nat) (hkey : s1PortEdgeKey d tag port = some key) :
    tag ∈ s1EdgeCandidateLocs d key := by
  cases tag with
  | dataInit i j =>
      cases port
      · simp only [s1PortEdgeKey, Option.some.injEq] at hkey
        subst hkey
        by_cases hev : (i + j) % 2 = 0
        · simp [hev, s1EdgeCandidateLocs]
        · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
          simp [hmod, s1EdgeCandidateLocs]
      · simp [s1PortEdgeKey] at hkey
  | dataReadout i j =>
      cases port
      · simp only [s1PortEdgeKey, Option.some.injEq] at hkey
        subst hkey
        by_cases hev : (i + j) % 2 = 0
        · simp [hev, s1EdgeCandidateLocs]
        · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
          simp [hmod, s1EdgeCandidateLocs]
      · simp [s1PortEdgeKey] at hkey
  | dataResetIdle i j t =>
      cases port
      · simp only [s1PortEdgeKey, Option.some.injEq] at hkey
        subst hkey
        simp only [s1LocValid, decide_eq_true_eq] at hval
        have htd : (t == d) = false := beq_false_of_ne (by omega)
        by_cases hev : (i + j) % 2 = 0
        · simp [hev, s1EdgeCandidateLocs, htd]
        · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
          simp [hmod, s1EdgeCandidateLocs, htd]
      · simp [s1PortEdgeKey] at hkey
  | dataMeasIdle i j t =>
      cases port
      · simp only [s1PortEdgeKey, Option.some.injEq] at hkey
        subst hkey
        simp only [s1LocValid, decide_eq_true_eq] at hval
        have ht0 : (t + 1 == 0) = false := beq_false_of_ne (by omega)
        by_cases hev : (i + j) % 2 = 0
        · simp [hev, s1EdgeCandidateLocs, ht0]
        · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
          simp [hmod, s1EdgeCandidateLocs, ht0]
      · simp [s1PortEdgeKey] at hkey
  | zReset x y t =>
      cases port
      · simp only [s1PortEdgeKey, Option.some.injEq] at hkey; subst hkey
        simp [s1EdgeCandidateLocs]
      · simp [s1PortEdgeKey] at hkey
  | zMeas x y t =>
      cases port
      · simp only [s1PortEdgeKey, Option.some.injEq] at hkey; subst hkey
        simp [s1EdgeCandidateLocs]
      · simp [s1PortEdgeKey] at hkey
  | xReset x y t => cases port <;> simp [s1PortEdgeKey] at hkey
  | xMeas x y t => cases port <;> simp [s1PortEdgeKey] at hkey
  | zLayerIdle l x y t =>
      cases port
      · simp only [s1PortEdgeKey, Option.some.injEq] at hkey; subst hkey
        simp only [s1LocValid, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hval
        have hnone : (s1ZNb d l x y).isSome = false := by rw [hval.2]; rfl
        have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
        rcases hl with rfl | rfl | rfl | rfl <;> simp [s1EdgeCandidateLocs, hnone]
      · simp [s1PortEdgeKey] at hkey
  | xLayerIdle l x y t => cases port <;> simp [s1PortEdgeKey] at hkey
  | zCnot l x y t =>
      simp only [s1LocValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hz : s1IsZAnc d x y = true := by unfold s1ZNb at hval; split at hval <;> simp_all
      have hz' := hz
      simp only [s1IsZAnc, decide_eq_true_eq] at hz'
      cases port
      · have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
        rcases hl with rfl | rfl | rfl | rfl
        · simp only [s1PortEdgeKey, Option.some.injEq] at hkey; subst hkey
          have hy1 : 1 ≤ y := by unfold s1ZNb at hval; simp only [hz, ↓reduceIte] at hval; split at hval <;> simp_all
          have h1 : x - 1 + 1 = x := by omega
          have h2 : y - 1 + 1 = y := by omega
          simp [s1EdgeCandidateLocs, h1, h2, hz'.2.1]
        · simp only [s1PortEdgeKey, Option.some.injEq] at hkey; subst hkey
          simp [s1EdgeCandidateLocs, hz'.1]
        · simp only [s1PortEdgeKey, Option.some.injEq] at hkey; subst hkey
          have h1 : x - 1 + 1 = x := by omega
          simp [s1EdgeCandidateLocs, h1, hz'.2.1]
        · simp only [s1PortEdgeKey, Option.some.injEq] at hkey; subst hkey
          simp [s1EdgeCandidateLocs, hz'.1]
      · simp only [s1PortEdgeKey, Option.some.injEq] at hkey; subst hkey
        have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
        rcases hl with rfl | rfl | rfl | rfl <;> simp [s1EdgeCandidateLocs, hval.2]
  | xCnot l x y t =>
      simp only [s1LocValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hx : s1IsXAnc d x y = true := by unfold s1XNb at hval; split at hval <;> simp_all
      have hx' := hx
      simp only [s1IsXAnc, decide_eq_true_eq] at hx'
      have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      cases port
      · rcases hl with rfl | rfl | rfl | rfl
        · simp only [s1PortEdgeKey] at hkey; split at hkey
          · cases hkey
            have h1 : x - 1 + 1 = x := by omega
            simp [s1EdgeCandidateLocs, hx'.2.2.1, h1]
          · cases hkey
        · simp only [s1PortEdgeKey] at hkey; split at hkey
          · cases hkey
            have h1 : y - 1 + 1 = y := by omega
            simp [s1EdgeCandidateLocs, h1]
          · cases hkey
        · simp only [s1PortEdgeKey] at hkey; split at hkey
          · cases hkey; simp [s1EdgeCandidateLocs]
          · cases hkey
        · simp [s1PortEdgeKey] at hkey
      · rcases hl with rfl | rfl | rfl | rfl
        · simp only [s1PortEdgeKey] at hkey; split at hkey
          · cases hkey
            have h1 : x - 1 + 1 = x := by omega
            simp [s1EdgeCandidateLocs, hx'.2.2.1, h1]
          · cases hkey
        · simp only [s1PortEdgeKey] at hkey; split at hkey
          · cases hkey
            have h1 : x - 1 + 1 = x := by omega
            simp [s1EdgeCandidateLocs, hx'.2.1, h1]
          · cases hkey
        · simp only [s1PortEdgeKey] at hkey; split at hkey
          · cases hkey
            have h1 : y - 1 + 1 = y := by omega
            simp [s1EdgeCandidateLocs, h1, hx'.2.2.1]
          · cases hkey
        · simp only [s1PortEdgeKey] at hkey; split at hkey
          · cases hkey
            simp [s1EdgeCandidateLocs, hx'.2.1]
          · cases hkey
  | dataLayerIdle l i j t =>
      cases port
      · simp only [s1LocValid, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hval
        obtain ⟨⟨⟨hl4, hi, hj, ht⟩, hdz⟩, hdx⟩ := hval
        have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
        rcases hl with rfl | rfl | rfl | rfl
        · simp only [s1PortEdgeKey, Option.some.injEq] at hkey; subst hkey
          by_cases hev : (i + j) % 2 = 0
          · have hnot : ¬ (i + 1 < d) := by
              intro hc; unfold s1DataZNb at hdz; simp [hi, hj, hev, hc] at hdz
            simp [hev, s1EdgeCandidateLocs, hnot]
          · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
            have hnot : ¬ (j + 1 < d) := by
              intro hc; unfold s1DataXNb at hdx; simp [hi, hj, (by omega : (i + j) % 2 = 1), hc] at hdx
            simp [hmod, s1EdgeCandidateLocs, hnot]
        · simp only [s1PortEdgeKey, Option.some.injEq] at hkey; subst hkey
          by_cases hev : (i + j) % 2 = 0
          · have hnot : ¬ (1 ≤ j) := by
              intro hc; unfold s1DataXNb at hdx; simp [hi, hj, hev, hc] at hdx
            simp [hev, s1EdgeCandidateLocs, hnot]
          · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
            have hnot : ¬ (1 ≤ i) := by
              intro hc; unfold s1DataZNb at hdz; simp [hi, hj, (by omega : (i + j) % 2 = 1), hc] at hdz
            simp [hmod, s1EdgeCandidateLocs, hnot]
        · simp only [s1PortEdgeKey, Option.some.injEq] at hkey; subst hkey
          by_cases hev : (i + j) % 2 = 0
          · have hnot : ¬ (j + 1 < d) := by
              intro hc; unfold s1DataXNb at hdx; simp [hi, hj, hev, hc] at hdx
            simp [hev, s1EdgeCandidateLocs, hnot]
          · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
            have hnot : ¬ (i + 1 < d) := by
              intro hc; unfold s1DataZNb at hdz; simp [hi, hj, (by omega : (i + j) % 2 = 1), hc] at hdz
            simp [hmod, s1EdgeCandidateLocs, hnot]
        · simp only [s1PortEdgeKey, Option.some.injEq] at hkey; subst hkey
          by_cases hev : (i + j) % 2 = 0
          · have hnot : ¬ (1 ≤ i) := by
              intro hc; unfold s1DataZNb at hdz; simp [hi, hj, hev, hc] at hdz
            simp [hev, s1EdgeCandidateLocs, hnot]
          · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
            have hnot : ¬ (1 ≤ j) := by
              intro hc; unfold s1DataXNb at hdx; simp [hi, hj, (by omega : (i + j) % 2 = 1), hc] at hdx
            simp [hmod, s1EdgeCandidateLocs, hnot]
      · simp [s1PortEdgeKey] at hkey
private theorem getElem_mem_of_fin {α : Type} (l : List α) (i : Fin l.length) :
    l[i.val]'i.isLt ∈ l := List.getElem_mem i.isLt
private theorem s1PhysLoc_valid (d : Nat) (ℓ : Fin (s1NumPhysLocs d)) :
    s1LocValid d ((s1PhysLocs d)[ℓ.val]'(s1NumPhysLocs_eq d ▸ ℓ.isLt)) = true :=
  (mem_s1PhysLocs_iff d _).mp (List.getElem_mem (s1NumPhysLocs_eq d ▸ ℓ.isLt))
private theorem s1PhysCircuitMap_preimage_card_le (d : Nat) (e₀ : Fin (s1NumEdges d)) :
    ((List.finRange (s1NumPhysLocs d)).filter (fun ℓ => (s1PhysLocSupport d ℓ).contains e₀)).length ≤ 6 := by
  let key₀ := (s1ValidEdgeKeys d)[e₀.val]'(s1NumEdges_eq d ▸ e₀.isLt)
  let pre := (List.finRange (s1NumPhysLocs d)).filter (fun ℓ => (s1PhysLocSupport d ℓ).contains e₀)
  let mapped := pre.map (fun ℓ => (s1PhysLocs d)[ℓ.val]'(s1NumPhysLocs_eq d ▸ ℓ.isLt))
  have hnd_pre : pre.Nodup := nodup_filter _ _ (List.nodup_finRange _)
  have hnd_mapped : mapped.Nodup := by
    apply nodup_map_of_inj _ _ _ hnd_pre
    intro a b hab
    exact Fin.ext (nodup_getElem_inj (s1PhysLocs d) (s1PhysLocs_nodup d) a.val b.val
      (s1NumPhysLocs_eq d ▸ a.isLt) (s1NumPhysLocs_eq d ▸ b.isLt) hab)
  have hsub : ∀ tag ∈ mapped, tag ∈ s1EdgeCandidateLocs d key₀ := by
    intro tag hmem
    rw [List.mem_map] at hmem
    obtain ⟨ℓ, hℓpre, htag⟩ := hmem
    have hval : s1LocValid d tag = true := by rw [← htag]; exact s1PhysLoc_valid d ℓ
    have hcont : (s1PhysLocSupport d ℓ).contains e₀ = true := (List.mem_filter.mp hℓpre).2
    unfold s1PhysLocSupport at hcont
    dsimp only at hcont
    rw [htag] at hcont
    have hopt : ∀ (o1 o2 : Option (Fin (s1NumEdges d))),
        (s1Opt2ToList o1 o2).contains e₀ = true → o1 = some e₀ ∨ o2 = some e₀ := by
      intro o1 o2 hc
      cases o1 with
      | none =>
          cases o2 with
          | none => simp [s1Opt2ToList] at hc
          | some v2 => simp [s1Opt2ToList] at hc; exact Or.inr (congrArg some hc.symm)
      | some v1 =>
          cases o2 with
          | none => simp [s1Opt2ToList] at hc; exact Or.inl (congrArg some hc.symm)
          | some v2 =>
              simp only [s1Opt2ToList, List.contains_eq_mem, List.mem_cons, List.not_mem_nil,
                or_false, decide_eq_true_eq] at hc
              rcases hc with h | h
              · exact Or.inl (congrArg some h.symm)
              · exact Or.inr (congrArg some h.symm)
    have hor := hopt _ _ hcont
    rcases hor with h | h
    · cases hk : s1PortEdgeKey d tag false with
      | none => rw [hk] at h; cases h
      | some k =>
          rw [hk] at h; simp only [Option.bind_some] at h
          have hkeq : key₀ = k := (s1FindEdge_some_iff d k e₀).mp h
          rw [hkeq]; exact s1PortEdgeKey_mem_candidates d tag hval false k hk
    · cases hk : s1PortEdgeKey d tag true with
      | none => rw [hk] at h; cases h
      | some k =>
          rw [hk] at h; simp only [Option.bind_some] at h
          have hkeq : key₀ = k := (s1FindEdge_some_iff d k e₀).mp h
          rw [hkeq]; exact s1PortEdgeKey_mem_candidates d tag hval true k hk
  have hle := nodup_length_le_of_subset mapped (s1EdgeCandidateLocs d key₀) hnd_mapped hsub
  have hlen : mapped.length = pre.length := List.length_map ..
  rw [hlen] at hle
  exact Nat.le_trans hle (s1EdgeCandidateLocs_length_le_6 d key₀)
/-- Concrete `CircuitFaultMap` for the encoded physical circuit with `K = 2` and `M = 6`
    (zero location aggregation). -/
def s1PhysCircuitMap (d : Nat) : CircuitFaultMap (s1NumPhysLocs d) (s1NumEdges d) where
  phi := s1PhysLocSupport d
  K := 2
  M := 6
  K_pos := by omega
  M_pos := by omega
  phi_card_le := fun ℓ => s1Opt2ToList_len_le _ _
  preimage_card_le := s1PhysCircuitMap_preimage_card_le d
set_option maxHeartbeats 800000 in
private theorem s1PhysEdgeParity_sub_induced (d : Nat) (cfg : Fin (s1NumPhysLocs d) → Pauli2)
    (e : Fin (s1NumEdges d)) (he : s1PhysEdgeParity d cfg e = true) :
    inducedEdge (s1PhysCircuitMap d) (fun ℓ => isFaulty2 (cfg ℓ)) e = true := by
  have hfold_exists : ∀ {α : Type} (f : α → Bool) (l : List α) (init : Bool),
      l.foldl (fun acc x => xor acc (f x)) init = true →
      init = true ∨ ∃ x ∈ l, f x = true := by
    intro α f l
    induction l with
    | nil => intro init h; exact Or.inl h
    | cons a t ih =>
        intro init h
        simp only [List.foldl_cons] at h
        rcases ih _ h with h1 | ⟨x, hxt, hx⟩
        · cases init <;> cases ha : f a <;> simp_all
        · exact Or.inr ⟨x, List.mem_cons_of_mem a hxt, hx⟩
  unfold s1PhysEdgeParity at he
  rcases hfold_exists _ (List.finRange (s1NumPhysLocs d)) false he with hf | ⟨ℓ, _, hℓ⟩
  · cases hf
  · unfold inducedEdge
    rw [List.any_eq_true]
    refine ⟨ℓ, List.mem_finRange ℓ, ?_⟩
    simp only [Bool.and_eq_true]
    unfold s1PhysLocPauliEdge at hℓ
    dsimp only at hℓ
    have hxor_and : ∀ a b c d : Bool, xor (a && b) (c && d) = true → (a = true ∧ b = true) ∨ (c = true ∧ d = true) := by
      decide
    let tag := (s1PhysLocs d)[ℓ.val]'ℓ.isLt
    let key := (s1ValidEdgeKeys d)[e.val]'e.isLt
    have hor' := hxor_and (pauli1X (cfg ℓ).1) (s1PortEdgeKey d tag false == some key)
                          (pauli1X (cfg ℓ).2) (s1PortEdgeKey d tag true == some key) hℓ
    have hor : (pauli1X (cfg ℓ).1 = true ∧ s1PortEdgeKey d tag false = some key) ∨
               (pauli1X (cfg ℓ).2 = true ∧ s1PortEdgeKey d tag true = some key) := by
      rcases hor' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, beq_iff_eq.mp h2⟩
      · exact Or.inr ⟨h1, beq_iff_eq.mp h2⟩
    have hfind : s1FindEdge d key = some e :=
      (s1FindEdge_some_iff d key e).mpr rfl
    have hmem_opt1 : ∀ (o2 : Option (Fin (s1NumEdges d))), (s1Opt2ToList (some e) o2).contains e = true := by
      intro o2; cases o2 <;> simp [s1Opt2ToList]
    have hmem_opt2 : ∀ (o1 : Option (Fin (s1NumEdges d))), (s1Opt2ToList o1 (some e)).contains e = true := by
      intro o1; cases o1 <;> simp [s1Opt2ToList]
    rcases hor with ⟨hx, hk⟩ | ⟨hx, hk⟩
    · constructor
      · rcases hc : cfg ℓ with ⟨p1, p2⟩; rw [hc] at hx; cases p1 <;> simp_all [pauli1X, isFaulty2]
      · unfold s1PhysCircuitMap s1PhysLocSupport; dsimp only
        change (s1Opt2ToList ((s1PortEdgeKey d tag false).bind (s1FindEdge d))
                             ((s1PortEdgeKey d tag true).bind (s1FindEdge d))).contains e = true
        rw [hk, Option.bind_some, hfind]
        exact hmem_opt1 _
    · constructor
      · rcases hc : cfg ℓ with ⟨p1, p2⟩; rw [hc] at hx; cases p2 <;> simp_all [pauli1X, isFaulty2]
      · unfold s1PhysCircuitMap s1PhysLocSupport; dsimp only
        change (s1Opt2ToList ((s1PortEdgeKey d tag false).bind (s1FindEdge d))
                             ((s1PortEdgeKey d tag true).bind (s1FindEdge d))).contains e = true
        rw [hk, Option.bind_some, hfind]
        exact hmem_opt2 _
private theorem bool_xor4 (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
private theorem s1StepLayer_xor (d t layer : Nat)
    (b1 b2 b1' b2' : S1LocTag → Bool)
    (xD xZ xX xD' xZ' xX' : Nat → Nat → Bool) :
    let (rD, rZ, rX) := s1StepLayer d b1 b2 t layer (xD, xZ, xX)
    let (rD', rZ', rX') := s1StepLayer d b1' b2' t layer (xD', xZ', xX')
    s1StepLayer d (fun k => xor (b1 k) (b1' k)) (fun k => xor (b2 k) (b2' k)) t layer
      (fun i j => xor (xD i j) (xD' i j),
       fun x y => xor (xZ x y) (xZ' x y),
       fun x y => xor (xX x y) (xX' x y)) =
    (fun i j => xor (rD i j) (rD' i j),
     fun x y => xor (rZ x y) (rZ' x y),
     fun x y => xor (rX x y) (rX' x y)) := by
  dsimp only [s1StepLayer]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j
    by_cases h : i < d ∧ j < d
    · simp only [h, and_self, ↓reduceIte]
      cases s1DataXNb d layer i j <;> cases s1DataZNb d layer i j <;>
        simp only [bool_xor4]
    · simp only [h, ↓reduceIte]; rfl
  · funext x y
    by_cases h : s1IsZAnc d x y = true
    · simp only [h, ↓reduceIte]
      cases s1ZNb d layer x y <;> simp only [bool_xor4]
    · simp only [h, ↓reduceIte]; rfl
  · funext x y
    by_cases h : s1IsXAnc d x y = true
    · simp only [h, ↓reduceIte]
      cases (s1XNb d layer x y).isSome <;> simp only [↓reduceIte, Bool.false_eq_true, bool_xor4]
    · simp only [h, ↓reduceIte]; rfl
private theorem s1RunRound_xor (d t : Nat) (b1 b2 b1' b2' : S1LocTag → Bool)
    (xD xD' : Nat → Nat → Bool) :
    let (rD, mZ) := s1RunRound d b1 b2 t xD
    let (rD', mZ') := s1RunRound d b1' b2' t xD'
    s1RunRound d (fun k => xor (b1 k) (b1' k)) (fun k => xor (b2 k) (b2' k)) t
      (fun i j => xor (xD i j) (xD' i j)) =
    (fun i j => xor (rD i j) (rD' i j), fun x y => xor (mZ x y) (mZ' x y)) := by
  let xD0 := fun i j => if i < d ∧ j < d then xor (xD i j) (b1 (.dataResetIdle i j t)) else false
  let xD0' := fun i j => if i < d ∧ j < d then xor (xD' i j) (b1' (.dataResetIdle i j t)) else false
  let xZ0 := fun x y => if s1IsZAnc d x y then b1 (.zReset x y t) else false
  let xZ0' := fun x y => if s1IsZAnc d x y then b1' (.zReset x y t) else false
  let xX0 := fun x y => if s1IsXAnc d x y then b1 (.xReset x y t) else false
  let xX0' := fun x y => if s1IsXAnc d x y then b1' (.xReset x y t) else false
  have h0D : (fun i j => if i < d ∧ j < d then xor (xor (xD i j) (xD' i j))
      (xor (b1 (.dataResetIdle i j t)) (b1' (.dataResetIdle i j t))) else false) =
      (fun i j => xor (xD0 i j) (xD0' i j)) := by
    funext i j; dsimp only [xD0, xD0']
    by_cases h : i < d ∧ j < d
    · simp only [h, and_self, ↓reduceIte, bool_xor4]
    · simp only [h, ↓reduceIte]; rfl
  have h0Z : (fun x y => if s1IsZAnc d x y then xor (b1 (.zReset x y t)) (b1' (.zReset x y t)) else false) =
      (fun x y => xor (xZ0 x y) (xZ0' x y)) := by
    funext x y; dsimp only [xZ0, xZ0']
    by_cases h : s1IsZAnc d x y = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true, Bool.xor_false]
  have h0X : (fun x y => if s1IsXAnc d x y then xor (b1 (.xReset x y t)) (b1' (.xReset x y t)) else false) =
      (fun x y => xor (xX0 x y) (xX0' x y)) := by
    funext x y; dsimp only [xX0, xX0']
    by_cases h : s1IsXAnc d x y = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true, Bool.xor_false]
  rcases h1 : s1StepLayer d b1 b2 t 0 (xD0, xZ0, xX0) with ⟨d1, z1, x1⟩
  rcases h1' : s1StepLayer d b1' b2' t 0 (xD0', xZ0', xX0') with ⟨d1', z1', x1'⟩
  rcases h2 : s1StepLayer d b1 b2 t 1 (d1, z1, x1) with ⟨d2, z2, x2⟩
  rcases h2' : s1StepLayer d b1' b2' t 1 (d1', z1', x1') with ⟨d2', z2', x2'⟩
  rcases h3 : s1StepLayer d b1 b2 t 2 (d2, z2, x2) with ⟨d3, z3, x3⟩
  rcases h3' : s1StepLayer d b1' b2' t 2 (d2', z2', x2') with ⟨d3', z3', x3'⟩
  rcases h4 : s1StepLayer d b1 b2 t 3 (d3, z3, x3) with ⟨d4, z4, x4⟩
  rcases h4' : s1StepLayer d b1' b2' t 3 (d3', z3', x3') with ⟨d4', z4', x4'⟩
  have s1 := s1StepLayer_xor d t 0 b1 b2 b1' b2' xD0 xZ0 xX0 xD0' xZ0' xX0'
  rw [h1, h1'] at s1; dsimp only at s1
  have s2 := s1StepLayer_xor d t 1 b1 b2 b1' b2' d1 z1 x1 d1' z1' x1'
  rw [h2, h2'] at s2; dsimp only at s2
  have s3 := s1StepLayer_xor d t 2 b1 b2 b1' b2' d2 z2 x2 d2' z2' x2'
  rw [h3, h3'] at s3; dsimp only at s3
  have s4 := s1StepLayer_xor d t 3 b1 b2 b1' b2' d3 z3 x3 d3' z3' x3'
  rw [h4, h4'] at s4; dsimp only at s4
  have hlhs : s1RunRound d b1 b2 t xD =
      (fun i j => if i < d ∧ j < d then xor (d4 i j) (b1 (.dataMeasIdle i j t)) else false,
       fun x y => if s1IsZAnc d x y then xor (z4 x y) (b1 (.zMeas x y t)) else false) := by
    unfold s1RunRound
    change (let st1 := s1StepLayer d b1 b2 t 0 (xD0, xZ0, xX0)
            let st2 := s1StepLayer d b1 b2 t 1 st1
            let st3 := s1StepLayer d b1 b2 t 2 st2
            let (xD4, xZ4, _) := s1StepLayer d b1 b2 t 3 st3
            (fun i j => if i < d ∧ j < d then xor (xD4 i j) (b1 (.dataMeasIdle i j t)) else false,
             fun x y => if s1IsZAnc d x y then xor (xZ4 x y) (b1 (.zMeas x y t)) else false)) = _
    rw [h1]; try dsimp only
    rw [h2]; try dsimp only
    rw [h3]; try dsimp only
    rw [h4]
  have hlhs' : s1RunRound d b1' b2' t xD' =
      (fun i j => if i < d ∧ j < d then xor (d4' i j) (b1' (.dataMeasIdle i j t)) else false,
       fun x y => if s1IsZAnc d x y then xor (z4' x y) (b1' (.zMeas x y t)) else false) := by
    unfold s1RunRound
    change (let st1 := s1StepLayer d b1' b2' t 0 (xD0', xZ0', xX0')
            let st2 := s1StepLayer d b1' b2' t 1 st1
            let st3 := s1StepLayer d b1' b2' t 2 st2
            let (xD4, xZ4, _) := s1StepLayer d b1' b2' t 3 st3
            (fun i j => if i < d ∧ j < d then xor (xD4 i j) (b1' (.dataMeasIdle i j t)) else false,
             fun x y => if s1IsZAnc d x y then xor (xZ4 x y) (b1' (.zMeas x y t)) else false)) = _
    rw [h1']; try dsimp only
    rw [h2']; try dsimp only
    rw [h3']; try dsimp only
    rw [h4']
  have hcomb : s1RunRound d (fun k => xor (b1 k) (b1' k)) (fun k => xor (b2 k) (b2' k)) t
      (fun i j => xor (xD i j) (xD' i j)) =
      (fun i j => if i < d ∧ j < d then xor (xor (d4 i j) (d4' i j)) (xor (b1 (.dataMeasIdle i j t)) (b1' (.dataMeasIdle i j t))) else false,
       fun x y => if s1IsZAnc d x y then xor (xor (z4 x y) (z4' x y)) (xor (b1 (.zMeas x y t)) (b1' (.zMeas x y t))) else false) := by
    unfold s1RunRound
    rw [h0D, h0Z, h0X]; try dsimp only
    rw [s1]; try dsimp only
    rw [s2]; try dsimp only
    rw [s3]; try dsimp only
    rw [s4]
  rw [hlhs, hlhs', hcomb]
  refine Prod.ext ?_ ?_
  · funext i j
    by_cases h : i < d ∧ j < d
    · simp only [h, and_self, ↓reduceIte, bool_xor4]
    · simp only [h, ↓reduceIte]; rfl
  · funext x y
    by_cases h : s1IsZAnc d x y = true
    · simp only [h, ↓reduceIte, bool_xor4]
    · simp only [h, ↓reduceIte]; rfl
private theorem s1RunRounds_xor (d : Nat) (b1 b2 b1' b2' : S1LocTag → Bool) (n : Nat) :
    let (rD, mZ) := s1RunRounds d b1 b2 n
    let (rD', mZ') := s1RunRounds d b1' b2' n
    s1RunRounds d (fun k => xor (b1 k) (b1' k)) (fun k => xor (b2 k) (b2' k)) n =
    (fun i j => xor (rD i j) (rD' i j), fun x y t => xor (mZ x y t) (mZ' x y t)) := by
  induction n with
  | zero =>
      dsimp only [s1RunRounds]
      refine Prod.ext (by funext i j; by_cases h : i < d ∧ j < d <;> simp only [h, and_self, ↓reduceIte, Bool.xor_false]) (by funext x y t; rfl)
  | succ n ih =>
      rcases hp : s1RunRounds d b1 b2 n with ⟨rD, mZ⟩
      rcases hp' : s1RunRounds d b1' b2' n with ⟨rD', mZ'⟩
      rw [hp, hp'] at ih
      rcases hr : s1RunRound d b1 b2 n rD with ⟨nD, nM⟩
      rcases hr' : s1RunRound d b1' b2' n rD' with ⟨nD', nM'⟩
      have hrr := s1RunRound_xor d n b1 b2 b1' b2' rD rD'
      rw [hr, hr'] at hrr
      dsimp only [s1RunRounds]
      rw [ih, hp, hp', hrr, hr, hr']
      refine Prod.ext rfl ?_
      funext x y t
      by_cases ht : (t == n) = true <;> simp only [ht, ↓reduceIte, Bool.false_eq_true]
private theorem s1SimBits_xor (d : Nat) (b1 b2 b1' b2' : S1LocTag → Bool) :
    let o := s1SimBits d b1 b2
    let o' := s1SimBits d b1' b2'
    s1SimBits d (fun k => xor (b1 k) (b1' k)) (fun k => xor (b2 k) (b2' k)) =
    { mZ := fun x y t => xor (o.mZ x y t) (o'.mZ x y t)
      mData := fun i j => xor (o.mData i j) (o'.mData i j) } := by
  dsimp only [s1SimBits]
  rw [s1RunRounds_xor]
  congr 1
  funext i j
  by_cases h : i < d ∧ j < d
  · simp only [h, and_self, ↓reduceIte, bool_xor4]
  · simp only [h, ↓reduceIte]; rfl
private theorem s1SimBits_zero (d : Nat) :
    s1SimBits d (fun _ => false) (fun _ => false) =
    { mZ := fun _ _ _ => false, mData := fun _ _ => false } := by
  have h := s1SimBits_xor d (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
  have hfn : (fun _ : S1LocTag => xor false false) = (fun _ => false) := rfl
  rw [hfn] at h
  cases ho : s1SimBits d (fun _ => false) (fun _ => false) with
  | mk mZ mData =>
      rw [ho] at h
      congr 1
      · funext x y t
        have := congrArg (fun s => s.mZ x y t) h
        dsimp only at this; rw [Bool.xor_self] at this; exact this
      · funext i j
        have := congrArg (fun s => s.mData i j) h
        dsimp only at this; rw [Bool.xor_self] at this; exact this
private theorem s1ZStabData_xor (d : Nat) (m1 m2 : Nat → Nat → Bool) (x y : Nat) :
    s1ZStabData d (fun i j => xor (m1 i j) (m2 i j)) x y =
    xor (s1ZStabData d m1 x y) (s1ZStabData d m2 x y) := by
  have hif : ∀ (P : Prop) [Decidable P] (a b : Bool),
      (if P then xor a b else false) = xor (if P then a else false) (if P then b else false) := by
    intro P _ a b; by_cases h : P <;> simp [h]
  have h8 : ∀ a1 a2 b1 b2 c1 c2 d1 d2 : Bool,
      xor (xor (xor a1 a2) (xor b1 b2)) (xor (xor c1 c2) (xor d1 d2)) =
      xor (xor (xor a1 b1) (xor c1 d1)) (xor (xor a2 b2) (xor c2 d2)) := by
    intro a1 a2 b1 b2 c1 c2 d1 d2
    rw [bool_xor4 a1 a2 b1 b2, bool_xor4 c1 c2 d1 d2, bool_xor4]
  unfold s1ZStabData
  dsimp only
  rw [hif, hif, hif, hif]
  exact h8 _ _ _ _ _ _ _ _
private theorem s1PhysDetZOf_xor (d : Nat) (o1 o2 : S1SimOut) (v : Fin (s1NumVerts d)) :
    s1PhysDetZOf d { mZ := fun x y t => xor (o1.mZ x y t) (o2.mZ x y t)
                     mData := fun i j => xor (o1.mData i j) (o2.mData i j) } v =
    xor (s1PhysDetZOf d o1 v) (s1PhysDetZOf d o2 v) := by
  unfold s1PhysDetZOf
  dsimp only
  split
  · split
    · rfl
    · split
      · cases o1.mZ _ _ _ <;> cases o2.mZ _ _ _ <;> cases o1.mZ _ _ _ <;> cases o2.mZ _ _ _ <;> rfl
      · rw [s1ZStabData_xor]
        cases s1ZStabData d o1.mData _ _ <;> cases s1ZStabData d o2.mData _ _ <;>
        cases o1.mZ _ _ _ <;> cases o2.mZ _ _ _ <;> rfl
  · rfl
private theorem s1PhysLogicalZOf_xor (d : Nat) (o1 o2 : S1SimOut) :
    s1PhysLogicalZOf d { mZ := fun x y t => xor (o1.mZ x y t) (o2.mZ x y t)
                         mData := fun i j => xor (o1.mData i j) (o2.mData i j) } =
    xor (s1PhysLogicalZOf d o1) (s1PhysLogicalZOf d o2) := by
  unfold s1PhysLogicalZOf
  dsimp only
  have hfold : ∀ (l : List Nat) (a b : Bool),
      l.foldl (fun acc j => xor acc (xor (o1.mData 0 j) (o2.mData 0 j))) (xor a b) =
      xor (l.foldl (fun acc j => xor acc (o1.mData 0 j)) a)
          (l.foldl (fun acc j => xor acc (o2.mData 0 j)) b) := by
    intro l
    induction l with
    | nil => intro a b; rfl
    | cons j js ih =>
        intro a b
        simp only [List.foldl_cons]
        have hstep : xor (xor a b) (xor (o1.mData 0 j) (o2.mData 0 j)) =
            xor (xor a (o1.mData 0 j)) (xor b (o2.mData 0 j)) := by
          cases a <;> cases b <;> cases o1.mData 0 j <;> cases o2.mData 0 j <;> rfl
        rw [hstep, ih]
  exact hfold (List.range d) false false
/-- Step-by-step decomposition of `s1RunRound` into 4 single-layer steps, preventing exponential
    term blowup from unfolding all 4 `s1StepLayer` calls simultaneously. -/
private theorem s1RunRound_eq_steps (d t : Nat) (b1 b2 : S1LocTag → Bool) (xD : Nat → Nat → Bool)
    (st1 st2 st3 st4 : (Nat → Nat → Bool) × (Nat → Nat → Bool) × (Nat → Nat → Bool))
    (h1 : s1StepLayer d b1 b2 t 0
      (fun i j => if i < d ∧ j < d then xor (xD i j) (b1 (.dataResetIdle i j t)) else false,
       fun x y => if s1IsZAnc d x y then b1 (.zReset x y t) else false,
       fun x y => if s1IsXAnc d x y then b1 (.xReset x y t) else false) = st1)
    (h2 : s1StepLayer d b1 b2 t 1 st1 = st2)
    (h3 : s1StepLayer d b1 b2 t 2 st2 = st3)
    (h4 : s1StepLayer d b1 b2 t 3 st3 = st4) :
    s1RunRound d b1 b2 t xD =
    (fun i j => if i < d ∧ j < d then xor (st4.1 i j) (b1 (.dataMeasIdle i j t)) else false,
     fun x y => if s1IsZAnc d x y then xor (st4.2.1 x y) (b1 (.zMeas x y t)) else false) := by
  unfold s1RunRound
  dsimp only
  rw [h1, h2, h3, h4]
private theorem s1StepLayer_noiseless (d t l : Nat) (b1 b2 : S1LocTag → Bool)
    (xD xZ : Nat → Nat → Bool)
    (hxD0 : ∀ i j, ¬ (i < d ∧ j < d) → xD i j = false)
    (hb_zc1 : ∀ x y, b1 (.zCnot l x y t) = false)
    (hb_zc2 : ∀ x y, b2 (.zCnot l x y t) = false)
    (hb_xc1 : ∀ x y, b1 (.xCnot l x y t) = false)
    (hb_xc2 : ∀ x y, b2 (.xCnot l x y t) = false)
    (hb_di : ∀ i j, b1 (.dataLayerIdle l i j t) = false)
    (hb_zi : ∀ x y, b1 (.zLayerIdle l x y t) = false)
    (hb_xi : ∀ x y, b1 (.xLayerIdle l x y t) = false) :
    s1StepLayer d b1 b2 t l (xD, xZ, fun (_ _ : Nat) => false) =
    (xD,
     fun x y => if s1IsZAnc d x y then
       match s1ZNb d l x y with
       | some (i, j) => xor (xZ x y) (xD i j)
       | none => xZ x y
     else false,
     fun (_ _ : Nat) => false) := by
  unfold s1StepLayer
  simp only [hb_zc1, hb_zc2, hb_xc1, hb_xc2, hb_di, hb_zi, hb_xi, Bool.xor_false, Bool.false_xor, ite_self]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j
    by_cases h : i < d ∧ j < d
    · simp only [h, ↓reduceIte]
      cases s1DataXNb d l i j <;> cases s1DataZNb d l i j <;> simp
    · simp only [h, ↓reduceIte]; exact (hxD0 i j h).symm
  · funext x y
    by_cases hz : s1IsZAnc d x y = true
    · simp only [hz, ↓reduceIte]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
  · funext x y; rfl
private theorem s1RunRound_noiseless (d t : Nat) (b1 b2 : S1LocTag → Bool)
    (xData : Nat → Nat → Bool)
    (hxD0 : ∀ i j, ¬ (i < d ∧ j < d) → xData i j = false)
    (hb_ridle : ∀ i j, b1 (.dataResetIdle i j t) = false)
    (hb_midle : ∀ i j, b1 (.dataMeasIdle i j t) = false)
    (hb_zr : ∀ x y, b1 (.zReset x y t) = false)
    (hb_zm : ∀ x y, b1 (.zMeas x y t) = false)
    (hb_xr : ∀ x y, b1 (.xReset x y t) = false)
    (hb_zc1 : ∀ l x y, b1 (.zCnot l x y t) = false)
    (hb_zc2 : ∀ l x y, b2 (.zCnot l x y t) = false)
    (hb_xc1 : ∀ l x y, b1 (.xCnot l x y t) = false)
    (hb_xc2 : ∀ l x y, b2 (.xCnot l x y t) = false)
    (hb_di : ∀ l i j, b1 (.dataLayerIdle l i j t) = false)
    (hb_zi : ∀ l x y, b1 (.zLayerIdle l x y t) = false)
    (hb_xi : ∀ l x y, b1 (.xLayerIdle l x y t) = false) :
    s1RunRound d b1 b2 t xData =
    (xData, fun x y => if s1IsZAnc d x y then s1ZStabData d xData x y else false) := by
  have hxDeq : (fun i j => if i < d ∧ j < d then xor (xData i j) (b1 (.dataResetIdle i j t)) else false) = xData := by
    funext i j; simp only [hb_ridle, Bool.xor_false]
    split
    · rfl
    · exact (hxD0 i j ‹_›).symm
  have hz0 : (fun x y => if s1IsZAnc d x y then b1 (.zReset x y t) else false) = fun _ _ => false := by
    funext x y; simp only [hb_zr, ite_self]
  have hx0 : (fun x y => if s1IsXAnc d x y then b1 (.xReset x y t) else false) = fun _ _ => false := by
    funext x y; simp only [hb_xr, ite_self]
  let z1 := fun x y => if s1IsZAnc d x y then match s1ZNb d 0 x y with | some (i, j) => xor false (xData i j) | none => false else false
  let z2 := fun x y => if s1IsZAnc d x y then match s1ZNb d 1 x y with | some (i, j) => xor (z1 x y) (xData i j) | none => z1 x y else false
  let z3 := fun x y => if s1IsZAnc d x y then match s1ZNb d 2 x y with | some (i, j) => xor (z2 x y) (xData i j) | none => z2 x y else false
  let z4 := fun x y => if s1IsZAnc d x y then match s1ZNb d 3 x y with | some (i, j) => xor (z3 x y) (xData i j) | none => z3 x y else false
  have h1 : s1StepLayer d b1 b2 t 0
      (fun i j => if i < d ∧ j < d then xor (xData i j) (b1 (.dataResetIdle i j t)) else false,
       fun x y => if s1IsZAnc d x y then b1 (.zReset x y t) else false,
       fun x y => if s1IsXAnc d x y then b1 (.xReset x y t) else false) = (xData, z1, fun _ _ => false) := by
    rw [hxDeq, hz0, hx0]
    exact s1StepLayer_noiseless d t 0 b1 b2 xData (fun _ _ => false) hxD0 (hb_zc1 0) (hb_zc2 0) (hb_xc1 0) (hb_xc2 0) (hb_di 0) (hb_zi 0) (hb_xi 0)
  have h2 := s1StepLayer_noiseless d t 1 b1 b2 xData z1 hxD0 (hb_zc1 1) (hb_zc2 1) (hb_xc1 1) (hb_xc2 1) (hb_di 1) (hb_zi 1) (hb_xi 1)
  have h3 := s1StepLayer_noiseless d t 2 b1 b2 xData z2 hxD0 (hb_zc1 2) (hb_zc2 2) (hb_xc1 2) (hb_xc2 2) (hb_di 2) (hb_zi 2) (hb_xi 2)
  have h4 := s1StepLayer_noiseless d t 3 b1 b2 xData z3 hxD0 (hb_zc1 3) (hb_zc2 3) (hb_xc1 3) (hb_xc2 3) (hb_di 3) (hb_zi 3) (hb_xi 3)
  rw [s1RunRound_eq_steps d t b1 b2 xData _ _ _ _ h1 h2 h3 h4]
  refine Prod.ext ?_ ?_
  · funext i j; simp only [hb_midle, Bool.xor_false]
    split
    · rfl
    · exact (hxD0 i j ‹_›).symm
  · funext x y
    simp only [hb_zm, Bool.xor_false]
    by_cases hz : s1IsZAnc d x y = true
    · simp only [hz, ↓reduceIte, z4, z3, z2, z1]
      have hz' := hz; simp only [s1IsZAnc, decide_eq_true_eq] at hz'
      unfold s1ZNb s1ZStabData
      simp only [hz, ↓reduceIte, hz'.1, hz'.2.1, true_and]
      by_cases hy1 : 1 ≤ y <;> by_cases hyd : y < d <;> simp only [hy1, hyd, ↓reduceIte, Bool.xor_false, Bool.false_xor] <;>
      cases xData (x - 1) (y - 1) <;> cases xData x (y - 1) <;> cases xData (x - 1) y <;> cases xData x y <;> rfl
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
private theorem s1RunRounds_zero_prefix (d : Nat) (b1 b2 : S1LocTag → Bool) (n : Nat)
    (hinit : ∀ i j, b1 (.dataInit i j) = false)
    (hprev : ∀ t < n,
      (∀ i j, b1 (.dataResetIdle i j t) = false) ∧
      (∀ i j, b1 (.dataMeasIdle i j t) = false) ∧
      (∀ x y, b1 (.zReset x y t) = false) ∧ (∀ x y, b1 (.zMeas x y t) = false) ∧
      (∀ x y, b1 (.xReset x y t) = false) ∧
      (∀ l x y, b1 (.zCnot l x y t) = false) ∧ (∀ l x y, b2 (.zCnot l x y t) = false) ∧
      (∀ l x y, b1 (.xCnot l x y t) = false) ∧ (∀ l x y, b2 (.xCnot l x y t) = false) ∧
      (∀ l i j, b1 (.dataLayerIdle l i j t) = false) ∧
      (∀ l x y, b1 (.zLayerIdle l x y t) = false) ∧ (∀ l x y, b1 (.xLayerIdle l x y t) = false)) :
    s1RunRounds d b1 b2 n = (fun _ _ => false, fun _ _ _ => false) := by
  induction n with
  | zero =>
      dsimp only [s1RunRounds]
      refine Prod.ext (by funext i j; simp [hinit]) rfl
  | succ n ih =>
      have ih' := ih (fun t ht => hprev t (by omega))
      dsimp only [s1RunRounds]
      rw [ih']
      obtain ⟨h1a, h1b, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hprev n (by omega)
      rw [s1RunRound_noiseless d n b1 b2 (fun _ _ => false) (fun _ _ _ => rfl) h1a h1b h2 h3 h4 h5 h6 h7 h8 h9 h10 h11]
      refine Prod.ext rfl ?_
      funext x y t; simp [s1ZStabData]
private theorem s1RunRounds_noiseless_suffix (d : Nat) (b1 b2 : S1LocTag → Bool) (n m : Nat) (hnm : n ≤ m)
    (hxD0 : ∀ i j, ¬ (i < d ∧ j < d) → (s1RunRounds d b1 b2 n).1 i j = false)
    (hsuf : ∀ t, n ≤ t → t < m →
      (∀ i j, b1 (.dataResetIdle i j t) = false) ∧
      (∀ i j, b1 (.dataMeasIdle i j t) = false) ∧
      (∀ x y, b1 (.zReset x y t) = false) ∧ (∀ x y, b1 (.zMeas x y t) = false) ∧
      (∀ x y, b1 (.xReset x y t) = false) ∧
      (∀ l x y, b1 (.zCnot l x y t) = false) ∧ (∀ l x y, b2 (.zCnot l x y t) = false) ∧
      (∀ l x y, b1 (.xCnot l x y t) = false) ∧ (∀ l x y, b2 (.xCnot l x y t) = false) ∧
      (∀ l i j, b1 (.dataLayerIdle l i j t) = false) ∧
      (∀ l x y, b1 (.zLayerIdle l x y t) = false) ∧ (∀ l x y, b1 (.xLayerIdle l x y t) = false)) :
    s1RunRounds d b1 b2 m =
    ((s1RunRounds d b1 b2 n).1,
     fun x y t => if n ≤ t ∧ t < m then
       (if s1IsZAnc d x y then s1ZStabData d (s1RunRounds d b1 b2 n).1 x y else false)
     else (s1RunRounds d b1 b2 n).2 x y t) := by
  induction m with
  | zero =>
      have hn0 : n = 0 := by omega
      subst hn0
      cases s1RunRounds d b1 b2 0; simp
  | succ m ih =>
      by_cases hlt : n ≤ m
      · have ih' := ih hlt (fun t h1 h2 => hsuf t h1 (by omega))
        dsimp only [s1RunRounds]
        rw [ih']
        obtain ⟨h1a, h1b, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hsuf m hlt (by omega)
        rw [s1RunRound_noiseless d m b1 b2 _ hxD0 h1a h1b h2 h3 h4 h5 h6 h7 h8 h9 h10 h11]
        refine Prod.ext rfl ?_
        funext x y t
        by_cases htm : t = m
        · subst htm; simp [hlt]
        · have hb : (t == m) = false := beq_false_of_ne htm
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          by_cases h1' : n ≤ t ∧ t < m
          · have h2' : n ≤ t ∧ t < m + 1 := ⟨h1'.1, by omega⟩
            simp [h1', h2']
          · have h2' : ¬ (n ≤ t ∧ t < m + 1) := by omega
            simp [h1', h2']
      · have heq : n = m + 1 := by omega
        subst heq
        cases s1RunRounds d b1 b2 (m + 1)
        refine Prod.ext rfl ?_
        funext x y t
        have : ¬ (m + 1 ≤ t ∧ t < m + 1) := by omega
        simp [this]
/-- Single-bit basis fault indicator on `S1LocTag`. -/
def s1BasisB1 (tag : S1LocTag) (port : Bool) : S1LocTag → Bool :=
  fun k => !port && (k == tag)
def s1BasisB2 (tag : S1LocTag) (port : Bool) : S1LocTag → Bool :=
  fun k => port && (k == tag)
/-- Exact syndrome of a single edge `e` (or `none` = zero edges) at vertex `v`. -/
def s1KeySyndrome (d : Nat) (okey : Option (Nat × Nat × Nat × Nat)) (v : Fin (s1NumVerts d)) : Bool :=
  match okey with
  | none => false
  | some key =>
      match s1FindEdge d key with
      | none => false
      | some e =>
          if s1Boundary d v then false
          else (uEp (s1ZGraph d) e == v) || (vEp (s1ZGraph d) e == v)
/-- Exact `B₁`-boundary parity of a single edge `e` (or `none` = zero edges). -/
def s1KeyB1Parity (d : Nat) (okey : Option (Nat × Nat × Nat × Nat)) : Bool :=
  match okey with
  | none => false
  | some key =>
      match s1FindEdge d key with
      | none => false
      | some e =>
          xor (s1LeftBoundaryPred d (uEp (s1ZGraph d) e))
              (s1LeftBoundaryPred d (vEp (s1ZGraph d) e))
private theorem syndrome_single_edge (d : Nat) (e₀ : Fin (s1NumEdges d)) (v : Fin (s1NumVerts d)) :
    syndrome (s1ZGraph d) (s1Boundary d) (fun e => e == e₀) v =
    if s1Boundary d v then false
    else (uEp (s1ZGraph d) e₀ == v) || (vEp (s1ZGraph d) e₀ == v) := by
  unfold syndrome degE
  cases hb : s1Boundary d v
  · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    have hcp : ∀ (l : List (Fin (s1NumEdges d))) (p : Fin (s1NumEdges d) → Bool),
        l.Nodup →
        l.countP (fun e => (e == e₀) && p e) = if e₀ ∈ l ∧ p e₀ = true then 1 else 0 := by
      intro l p
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [List.countP_cons, ih hnd.2]
          by_cases ha : a = e₀
          · subst ha
            have hnot : ¬ (a ∈ t ∧ p a = true) := fun h => hnd.1 h.1
            simp only [beq_self_eq_true, Bool.true_and, hnot, ↓reduceIte, List.mem_cons_self, true_and]
            cases p a <;> rfl
          · have hba : (a == e₀) = false := beq_false_of_ne ha
            have hne : e₀ ≠ a := Ne.symm ha
            simp [hba, List.mem_cons, hne]
    rw [hcp _ _ (List.nodup_finRange _)]
    simp only [List.mem_finRange, true_and]
    cases (uEp (s1ZGraph d) e₀ == v) || (vEp (s1ZGraph d) e₀ == v) <;> rfl
  · simp only [Bool.not_true, Bool.false_and, ↓reduceIte]
private theorem leftBoundaryParity_single_edge (d : Nat) (e₀ : Fin (s1NumEdges d)) :
    leftBoundaryParity (s1ZGraph d) (s1LeftBoundaryPred d) (fun e => e == e₀) =
    xor (s1LeftBoundaryPred d (uEp (s1ZGraph d) e₀))
        (s1LeftBoundaryPred d (vEp (s1ZGraph d) e₀)) := by
  unfold leftBoundaryParity
  have hfold : ∀ (l : List (Fin (s1NumEdges d))) (init : Bool),
      l.Nodup →
      l.foldl (fun acc e =>
        if (e == e₀) then xor acc (xor (s1LeftBoundaryPred d (uEp (s1ZGraph d) e))
                                       (s1LeftBoundaryPred d (vEp (s1ZGraph d) e)))
        else acc) init =
      if e₀ ∈ l then xor init (xor (s1LeftBoundaryPred d (uEp (s1ZGraph d) e₀))
                                    (s1LeftBoundaryPred d (vEp (s1ZGraph d) e₀)))
      else init := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons a t ih =>
        intro init hnd
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2]
        by_cases ha : a = e₀
        · subst ha; simp [hnd.1]
        · have hba : (a == e₀) = false := beq_false_of_ne ha
          have hne : e₀ ≠ a := Ne.symm ha
          simp [hba, List.mem_cons, hne]
  rw [hfold _ false (List.nodup_finRange _)]
  simp [List.mem_finRange]
private theorem syndrome_xor {V E : Nat} (G : FinGraph V E) (isBdy : Fin V → Bool)
    (f g : Fin E → Bool) (v : Fin V) :
    syndrome G isBdy (fun e => xor (f e) (g e)) v =
    xor (syndrome G isBdy f v) (syndrome G isBdy g v) := by
  unfold syndrome degE
  cases hb : isBdy v
  · simp only [Bool.not_false, Bool.true_and]
    have hcp : ∀ (l : List (Fin E)) (q : Fin E → Bool),
        (l.countP (fun e => (xor (f e) (g e)) && q e) % 2 == 1) =
        xor (l.countP (fun e => f e && q e) % 2 == 1)
            (l.countP (fun e => g e && q e) % 2 == 1) := by
      intro l q
      induction l with
      | nil => rfl
      | cons e es ih =>
          simp only [List.countP_cons]
          have hstep : ∀ (a b c : Nat) (x y z : Bool),
              (a % 2 == 1) = xor (b % 2 == 1) (c % 2 == 1) →
              ((a + if (xor x y && z) then 1 else 0) % 2 == 1) =
              xor ((b + if (x && z) then 1 else 0) % 2 == 1)
                  ((c + if (y && z) then 1 else 0) % 2 == 1) := by
            intro a b c x y z h
            cases x <;> cases y <;> cases z <;> simp only [Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.true_xor,
              Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;>
            (have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega) <;>
            (have hb' : b % 2 = 0 ∨ b % 2 = 1 := by omega) <;>
            (have hc' : c % 2 = 0 ∨ c % 2 = 1 := by omega) <;>
            rcases ha with ha | ha <;> rcases hb' with hb' | hb' <;> rcases hc' with hc' | hc' <;>
            simp_all [Nat.add_mod]
          exact hstep _ _ _ (f e) (g e) (q e) ih
    exact hcp (List.finRange E) _
  · rfl
private theorem leftBoundaryParity_xor {V E : Nat} (G : FinGraph V E) (isB1 : Fin V → Bool)
    (f g : Fin E → Bool) :
    leftBoundaryParity G isB1 (fun e => xor (f e) (g e)) =
    xor (leftBoundaryParity G isB1 f) (leftBoundaryParity G isB1 g) := by
  unfold leftBoundaryParity
  have hfold : ∀ (l : List (Fin E)) (a b : Bool),
      l.foldl (fun acc e => if xor (f e) (g e) then xor acc (xor (isB1 (uEp G e)) (isB1 (vEp G e))) else acc) (xor a b) =
      xor (l.foldl (fun acc e => if f e then xor acc (xor (isB1 (uEp G e)) (isB1 (vEp G e))) else acc) a)
          (l.foldl (fun acc e => if g e then xor acc (xor (isB1 (uEp G e)) (isB1 (vEp G e))) else acc) b) := by
    intro l; induction l with
    | nil => intro a b; rfl
    | cons e es ih =>
        intro a b; simp only [List.foldl_cons]
        have hs : (if xor (f e) (g e) then xor (xor a b) (xor (isB1 (uEp G e)) (isB1 (vEp G e))) else xor a b) =
            xor (if f e then xor a (xor (isB1 (uEp G e)) (isB1 (vEp G e))) else a)
                (if g e then xor b (xor (isB1 (uEp G e)) (isB1 (vEp G e))) else b) := by
          cases a <;> cases b <;> cases f e <;> cases g e <;> cases isB1 (uEp G e) <;> cases isB1 (vEp G e) <;> rfl
        rw [hs, ih]
  exact hfold (List.finRange E) false false
private theorem s1KeySyndrome_of_valid (d : Nat) (key : Nat × Nat × Nat × Nat)
    (hv : s1EdgeValid d key = true) (v : Fin (s1NumVerts d)) :
    s1KeySyndrome d (some key) v =
    if s1Boundary d v then false
    else ((s1KeyEndpoints d key hv).1 == v) || ((s1KeyEndpoints d key hv).2 == v) := by
  obtain ⟨e, he⟩ := s1FindEdge_of_valid d key hv
  have hfind : s1FindEdge d key = some e := (s1FindEdge_some_iff d key e).mpr he
  unfold s1KeySyndrome
  dsimp only
  rw [hfind]
  simp only [uEp, vEp, s1ZGraph]
  have hep : s1KeyEndpoints d ((s1ValidEdgeKeys d)[e.val]'e.isLt) (s1EdgeKey_valid_of_idx d e) =
      s1KeyEndpoints d key hv := by
    congr 1
  rw [hep]
private theorem s1KeyB1Parity_of_valid (d : Nat) (key : Nat × Nat × Nat × Nat)
    (hv : s1EdgeValid d key = true) :
    s1KeyB1Parity d (some key) =
    xor (s1LeftBoundaryPred d (s1KeyEndpoints d key hv).1)
        (s1LeftBoundaryPred d (s1KeyEndpoints d key hv).2) := by
  obtain ⟨e, he⟩ := s1FindEdge_of_valid d key hv
  have hfind : s1FindEdge d key = some e := (s1FindEdge_some_iff d key e).mpr he
  unfold s1KeyB1Parity
  dsimp only
  rw [hfind]
  simp only [uEp, vEp, s1ZGraph]
  have hep : s1KeyEndpoints d ((s1ValidEdgeKeys d)[e.val]'e.isLt) (s1EdgeKey_valid_of_idx d e) =
      s1KeyEndpoints d key hv := by
    congr 1
  rw [hep]
private theorem s1Boundary_false_of_isZAnc (d : Nat) (v : Fin (s1NumVerts d))
    (hz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true) :
    s1Boundary d v = false := by
  simp only [s1IsZAnc, decide_eq_true_eq] at hz
  unfold s1Boundary s1LeftBoundaryPred s1RightBoundaryPred
  have h1 : (s1VertX d v == 0) = false := beq_false_of_ne (by omega)
  have h2 : (s1VertX d v == d) = false := beq_false_of_ne (by omega)
  simp [h1, h2]
private theorem s1EncodeV_beq_iff (d x y t : Nat) (hx : x ≤ d) (hy : y ≤ d) (ht : t ≤ d)
    (v : Fin (s1NumVerts d)) :
    (s1EncodeV d x y t hx hy ht == v) = decide (s1VertX d v = x ∧ s1VertY d v = y ∧ s1VertT d v = t) := by
  by_cases h : s1VertX d v = x ∧ s1VertY d v = y ∧ s1VertT d v = t
  · simp only [h, and_self, decide_true, beq_iff_eq]
    apply Fin.ext
    change s1EncodeNat d x y t = v.val
    rw [← h.1, ← h.2.1, ← h.2.2]
    exact s1EncodeV_decode d v
  · simp only [h, decide_false]
    apply beq_false_of_ne
    intro heq
    apply h
    rw [← heq]
    exact ⟨s1VertX_encode d x y t hx hy ht, s1VertY_encode d x y t hx hy ht, s1VertT_encode d x y t hx hy ht⟩
private theorem s1PhysLogicalZ_point (d i₀ j₀ : Nat) (hj₀ : j₀ < d) :
    s1PhysLogicalZOf d { mZ := fun _ _ _ => false
                         mData := fun i j => decide (i = i₀ ∧ j = j₀) } =
    decide (i₀ = 0) := by
  unfold s1PhysLogicalZOf
  dsimp only
  have hfold : ∀ (l : List Nat) (init : Bool), l.Nodup →
      l.foldl (fun acc j => xor acc (decide (0 = i₀ ∧ j = j₀))) init =
      if i₀ = 0 ∧ j₀ ∈ l then !init else init := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons a t ih =>
        intro init hnd
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2]
        by_cases hi : i₀ = 0
        · subst hi
          by_cases ha : a = j₀
          · subst ha; simp [hnd.1]
          · have hne : j₀ ≠ a := Ne.symm ha
            simp [ha, List.mem_cons, hne]
        · have h0 : ¬ (0 = i₀) := Ne.symm hi
          simp [hi, h0]
  rw [hfold _ false List.nodup_range]
  simp [List.mem_range, hj₀]
private theorem s1ZStabData_point (d i₀ j₀ x y : Nat) (hi₀ : i₀ < d) (hj₀ : j₀ < d)
    (hz : s1IsZAnc d x y = true) :
    s1ZStabData d (fun i j => decide (i = i₀ ∧ j = j₀)) x y =
    if (i₀ + j₀) % 2 = 0 then
      decide ((x = i₀ ∧ y = j₀) ∨ (x = i₀ + 1 ∧ y = j₀ + 1))
    else
      decide ((x = i₀ ∧ y = j₀ + 1) ∨ (x = i₀ + 1 ∧ y = j₀)) := by
  simp only [s1IsZAnc, decide_eq_true_eq] at hz
  rcases hz with ⟨_, _, _, hpar⟩
  unfold s1ZStabData
  have h0 : (if 1 ≤ x ∧ 1 ≤ y then decide (x - 1 = i₀ ∧ y - 1 = j₀) else false) =
      decide (x = i₀ + 1 ∧ y = j₀ + 1) := by
    by_cases h : x = i₀ + 1 ∧ y = j₀ + 1 <;> simp [h] <;> omega
  have h1 : (if x < d ∧ 1 ≤ y then decide (x = i₀ ∧ y - 1 = j₀) else false) =
      decide (x = i₀ ∧ y = j₀ + 1) := by
    by_cases h : x = i₀ ∧ y = j₀ + 1 <;> simp [h, hi₀] <;> omega
  have h2 : (if 1 ≤ x ∧ y < d then decide (x - 1 = i₀ ∧ y = j₀) else false) =
      decide (x = i₀ + 1 ∧ y = j₀) := by
    by_cases h : x = i₀ + 1 ∧ y = j₀ <;> simp [h, hj₀] <;> omega
  have h3 : (if x < d ∧ y < d then decide (x = i₀ ∧ y = j₀) else false) =
      decide (x = i₀ ∧ y = j₀) := by
    by_cases h : x = i₀ ∧ y = j₀ <;> simp [h, hi₀, hj₀]
  rw [h0, h1, h2, h3]
  by_cases hev : (i₀ + j₀) % 2 = 0
  · have h1f : ¬ (x = i₀ ∧ y = j₀ + 1) := by intro ⟨hx, hy⟩; omega
    have h2f : ¬ (x = i₀ + 1 ∧ y = j₀) := by intro ⟨hx, hy⟩; omega
    simp only [hev, ↓reduceIte, h1f, h2f, decide_false, Bool.xor_false, Bool.false_xor]
    by_cases ha : x = i₀ ∧ y = j₀ <;> by_cases hb : x = i₀ + 1 ∧ y = j₀ + 1 <;> simp [ha, hb] <;> omega
  · have h0f : ¬ (x = i₀ + 1 ∧ y = j₀ + 1) := by intro ⟨hx, hy⟩; omega
    have h3f : ¬ (x = i₀ ∧ y = j₀) := by intro ⟨hx, hy⟩; omega
    simp only [hev, ↓reduceIte, h0f, h3f, decide_false, Bool.xor_false, Bool.false_xor]
    by_cases ha : x = i₀ ∧ y = j₀ + 1 <;> by_cases hb : x = i₀ + 1 ∧ y = j₀ <;> simp [ha, hb] <;> omega
private theorem s1RunRound_unfold (d t : Nat) (b1 b2 : S1LocTag → Bool) (xD : Nat → Nat → Bool) :
    s1RunRound d b1 b2 t xD =
    let s0 := (fun i j => if i < d ∧ j < d then xor (xD i j) (b1 (.dataResetIdle i j t)) else false,
               fun x y => if s1IsZAnc d x y then b1 (.zReset x y t) else false,
               fun x y => if s1IsXAnc d x y then b1 (.xReset x y t) else false)
    let s4 := s1StepLayer d b1 b2 t 3 (s1StepLayer d b1 b2 t 2 (s1StepLayer d b1 b2 t 1 (s1StepLayer d b1 b2 t 0 s0)))
    (fun i j => if i < d ∧ j < d then xor (s4.1 i j) (b1 (.dataMeasIdle i j t)) else false,
     fun x y => if s1IsZAnc d x y then xor (s4.2.1 x y) (b1 (.zMeas x y t)) else false) := rfl
private theorem s1StepLayer_noiseless_gen (d t l : Nat) (b1 b2 : S1LocTag → Bool)
    (xD xZ xX : Nat → Nat → Bool)
    (hb_zc1 : ∀ x y, b1 (.zCnot l x y t) = false)
    (hb_zc2 : ∀ x y, b2 (.zCnot l x y t) = false)
    (hb_xc1 : ∀ x y, b1 (.xCnot l x y t) = false)
    (hb_xc2 : ∀ x y, b2 (.xCnot l x y t) = false)
    (hb_di : ∀ i j, b1 (.dataLayerIdle l i j t) = false)
    (hb_zi : ∀ x y, b1 (.zLayerIdle l x y t) = false)
    (hb_xi : ∀ x y, b1 (.xLayerIdle l x y t) = false) :
    s1StepLayer d b1 b2 t l (xD, xZ, xX) =
    (fun i j => if i < d ∧ j < d then
       match s1DataXNb d l i j with
       | some (x, y) => xor (xD i j) (xX x y)
       | none => xD i j
     else false,
     fun x y => if s1IsZAnc d x y then
       match s1ZNb d l x y with
       | some (i, j) => xor (xZ x y) (xD i j)
       | none => xZ x y
     else false,
     fun x y => if s1IsXAnc d x y then xX x y else false) := by
  unfold s1StepLayer
  simp only [hb_zc1, hb_zc2, hb_xc1, hb_xc2, hb_di, hb_zi, hb_xi, Bool.xor_false, ite_self]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j
    by_cases h : i < d ∧ j < d
    · simp only [h, ↓reduceIte]
      cases s1DataXNb d l i j <;> cases s1DataZNb d l i j <;> simp
    · simp only [h, ↓reduceIte]
  · funext x y
    by_cases hz : s1IsZAnc d x y = true
    · simp only [hz, ↓reduceIte]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
  · funext x y
    by_cases hx : s1IsXAnc d x y = true
    · simp only [hx, ↓reduceIte]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
private theorem s1StepLayer_noiseless_zOnly (d t l : Nat) (b1 b2 : S1LocTag → Bool)
    (xZ : Nat → Nat → Bool)
    (hb_zc1 : ∀ x y, b1 (.zCnot l x y t) = false)
    (hb_zc2 : ∀ x y, b2 (.zCnot l x y t) = false)
    (hb_xc1 : ∀ x y, b1 (.xCnot l x y t) = false)
    (hb_xc2 : ∀ x y, b2 (.xCnot l x y t) = false)
    (hb_di : ∀ i j, b1 (.dataLayerIdle l i j t) = false)
    (hb_zi : ∀ x y, b1 (.zLayerIdle l x y t) = false)
    (hb_xi : ∀ x y, b1 (.xLayerIdle l x y t) = false) :
    s1StepLayer d b1 b2 t l (fun _ _ => false, xZ, fun _ _ => false) =
    (fun _ _ => false, fun a b => if s1IsZAnc d a b then xZ a b else false, fun _ _ => false) := by
  rw [s1StepLayer_noiseless_gen d t l b1 b2 (fun _ _ => false) xZ (fun _ _ => false)
    hb_zc1 hb_zc2 hb_xc1 hb_xc2 hb_di hb_zi hb_xi]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j
    by_cases h : i < d ∧ j < d
    · simp only [h, ↓reduceIte]; cases s1DataXNb d l i j <;> rfl
    · simp [h]
  · funext a b
    by_cases hza : s1IsZAnc d a b = true
    · simp only [hza, ↓reduceIte]; cases s1ZNb d l a b <;> simp
    · simp [hza]
  · funext a b; simp
private theorem s1StepLayer_noiseless_zero (d t l : Nat) (b1 b2 : S1LocTag → Bool)
    (hb_zc1 : ∀ x y, b1 (.zCnot l x y t) = false)
    (hb_zc2 : ∀ x y, b2 (.zCnot l x y t) = false)
    (hb_xc1 : ∀ x y, b1 (.xCnot l x y t) = false)
    (hb_xc2 : ∀ x y, b2 (.xCnot l x y t) = false)
    (hb_di : ∀ i j, b1 (.dataLayerIdle l i j t) = false)
    (hb_zi : ∀ x y, b1 (.zLayerIdle l x y t) = false)
    (hb_xi : ∀ x y, b1 (.xLayerIdle l x y t) = false) :
    s1StepLayer d b1 b2 t l (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
    (fun _ _ => false, fun _ _ => false, fun _ _ => false) := by
  rw [s1StepLayer_noiseless_zOnly d t l b1 b2 (fun _ _ => false)
    hb_zc1 hb_zc2 hb_xc1 hb_xc2 hb_di hb_zi hb_xi]
  refine Prod.ext rfl (Prod.ext (by funext a b; simp) rfl)
private theorem s1RunRound_single_data_after (d t l₀ i₀ j₀ : Nat) (b1 b2 : S1LocTag → Bool)
    (hi₀ : i₀ < d) (hj₀ : j₀ < d) (hl₀ : l₀ < 4)
    (hb_ridle : ∀ i j, b1 (.dataResetIdle i j t) = false)
    (hb_midle : ∀ i j, b1 (.dataMeasIdle i j t) = false)
    (hb_zr : ∀ x y, b1 (.zReset x y t) = false)
    (hb_zm : ∀ x y, b1 (.zMeas x y t) = false)
    (hb_xr : ∀ x y, b1 (.xReset x y t) = false)
    (hb_other : ∀ l, l ≠ l₀ →
      (∀ x y, b1 (.zCnot l x y t) = false) ∧ (∀ x y, b2 (.zCnot l x y t) = false) ∧
      (∀ x y, b1 (.xCnot l x y t) = false) ∧ (∀ x y, b2 (.xCnot l x y t) = false) ∧
      (∀ i j, b1 (.dataLayerIdle l i j t) = false) ∧
      (∀ x y, b1 (.zLayerIdle l x y t) = false) ∧ (∀ x y, b1 (.xLayerIdle l x y t) = false))
    (hstep_l₀ : s1StepLayer d b1 b2 t l₀ (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
      (fun i j => decide (i = i₀ ∧ j = j₀), fun _ _ => false, fun _ _ => false)) :
    s1RunRound d b1 b2 t (fun _ _ => false) =
    (fun i j => decide (i = i₀ ∧ j = j₀),
     fun a b => if s1IsZAnc d a b then
       xor (if l₀ < 1 then match s1ZNb d 1 a b with | some (i, j) => decide (i = i₀ ∧ j = j₀) | none => false else false)
      (xor (if l₀ < 2 then match s1ZNb d 2 a b with | some (i, j) => decide (i = i₀ ∧ j = j₀) | none => false else false)
           (if l₀ < 3 then match s1ZNb d 3 a b with | some (i, j) => decide (i = i₀ ∧ j = j₀) | none => false else false))
     else false) := by
  let pt : Nat → Nat → Bool := fun i j => decide (i = i₀ ∧ j = j₀)
  have hpt0 : ∀ i j, ¬ (i < d ∧ j < d) → pt i j = false := by
    intro i j hij; dsimp only [pt]; by_cases h : i = i₀ ∧ j = j₀ <;> simp [h] <;> omega
  have hpt_eq : (fun i j => if i < d ∧ j < d then xor (pt i j) (b1 (.dataMeasIdle i j t)) else false) = pt := by
    funext i j; simp only [hb_midle, Bool.xor_false]
    split
    · rfl
    · exact (hpt0 i j ‹_›).symm
  have hstep0_zero : ∀ l, l ≠ l₀ →
      s1StepLayer d b1 b2 t l (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
      (fun _ _ => false, fun _ _ => false, fun _ _ => false) := by
    intro l hne
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb_other l hne
    exact s1StepLayer_noiseless_zero d t l b1 b2 h1 h2 h3 h4 h5 h6 h7
  have hstep_pt : ∀ l (xZ : Nat → Nat → Bool), l ≠ l₀ →
      s1StepLayer d b1 b2 t l (pt, xZ, fun (_ _ : Nat) => false) =
      (pt, fun (a b : Nat) => if s1IsZAnc d a b then
        match s1ZNb d l a b with | some (i, j) => xor (xZ a b) (pt i j) | none => xZ a b
       else false, fun (_ _ : Nat) => false) := by
    intro l xZ hne
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb_other l hne
    rw [s1StepLayer_noiseless_gen d t l b1 b2 pt xZ (fun (_ _ : Nat) => false) h1 h2 h3 h4 h5 h6 h7]
    refine Prod.ext ?_ (Prod.ext rfl (by funext a b; simp))
    funext i j; by_cases h : i < d ∧ j < d
    · simp only [h, ↓reduceIte]; cases s1DataXNb d l i j <;> simp
    · simp [h, hpt0 i j h]
  rw [s1RunRound_unfold]; dsimp only
  have hi0 : (fun i j => if i < d ∧ j < d then xor false (b1 (.dataResetIdle i j t)) else false) =
      fun _ _ => false := by funext i j; simp [hb_ridle]
  have hz0 : (fun a b => if s1IsZAnc d a b then b1 (.zReset a b t) else false) = fun _ _ => false := by
    funext a b; simp [hb_zr]
  have hx0 : (fun a b => if s1IsXAnc d a b then b1 (.xReset a b t) else false) = fun _ _ => false := by
    funext a b; simp [hb_xr]
  rw [hi0, hz0, hx0]
  have hl : l₀ = 0 ∨ l₀ = 1 ∨ l₀ = 2 ∨ l₀ = 3 := by omega
  rcases hl with rfl | rfl | rfl | rfl
  · rw [hstep_l₀, hstep_pt 1 _ (by omega), hstep_pt 2 _ (by omega), hstep_pt 3 _ (by omega)]
    refine Prod.ext hpt_eq ?_
    funext a b; by_cases hza : s1IsZAnc d a b = true
    · simp only [hza, ↓reduceIte, hb_zm, Bool.xor_false, (by omega : 0 < 1), (by omega : 0 < 2), (by omega : 0 < 3), pt]
      cases h1 : s1ZNb d 1 a b <;> cases h2 : s1ZNb d 2 a b <;> cases h3 : s1ZNb d 3 a b <;> simp [Bool.xor_assoc]
    · simp [hza]
  · rw [hstep0_zero 0 (by omega), hstep_l₀, hstep_pt 2 _ (by omega), hstep_pt 3 _ (by omega)]
    refine Prod.ext hpt_eq ?_
    funext a b; by_cases hza : s1IsZAnc d a b = true
    · simp only [hza, ↓reduceIte, hb_zm, Bool.xor_false, (by omega : ¬ (1 < 1)), (by omega : 1 < 2), (by omega : 1 < 3), pt]
      cases h2 : s1ZNb d 2 a b <;> cases h3 : s1ZNb d 3 a b <;> simp
    · simp [hza]
  · rw [hstep0_zero 0 (by omega), hstep0_zero 1 (by omega), hstep_l₀, hstep_pt 3 _ (by omega)]
    refine Prod.ext hpt_eq ?_
    funext a b; by_cases hza : s1IsZAnc d a b = true
    · simp only [hza, ↓reduceIte, hb_zm, Bool.xor_false, (by omega : ¬ (2 < 1)), (by omega : ¬ (2 < 2)), (by omega : 2 < 3), pt]
      cases h3 : s1ZNb d 3 a b <;> simp
    · simp [hza]
  · rw [hstep0_zero 0 (by omega), hstep0_zero 1 (by omega), hstep0_zero 2 (by omega), hstep_l₀]
    refine Prod.ext hpt_eq ?_
    funext a b; by_cases hza : s1IsZAnc d a b = true
    · simp [hza, hb_zm]
    · simp [hza]
private theorem s1RunRound_single_z_after (d t l₀ x y : Nat) (b1 b2 : S1LocTag → Bool)
    (hz : s1IsZAnc d x y = true) (hl₀ : l₀ < 4)
    (hb_ridle : ∀ i j, b1 (.dataResetIdle i j t) = false)
    (hb_midle : ∀ i j, b1 (.dataMeasIdle i j t) = false)
    (hb_zr : ∀ a b, b1 (.zReset a b t) = false)
    (hb_zm : ∀ a b, b1 (.zMeas a b t) = false)
    (hb_xr : ∀ a b, b1 (.xReset a b t) = false)
    (hb_other : ∀ l, l ≠ l₀ →
      (∀ a b, b1 (.zCnot l a b t) = false) ∧ (∀ a b, b2 (.zCnot l a b t) = false) ∧
      (∀ a b, b1 (.xCnot l a b t) = false) ∧ (∀ a b, b2 (.xCnot l a b t) = false) ∧
      (∀ i j, b1 (.dataLayerIdle l i j t) = false) ∧
      (∀ a b, b1 (.zLayerIdle l a b t) = false) ∧ (∀ a b, b1 (.xLayerIdle l a b t) = false))
    (hstep_l₀ : s1StepLayer d b1 b2 t l₀ (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
      (fun _ _ => false, fun a b => decide (a = x ∧ b = y), fun _ _ => false)) :
    s1RunRound d b1 b2 t (fun _ _ => false) =
    (fun _ _ => false, fun a b => decide (a = x ∧ b = y)) := by
  have hstep_z : ∀ l xZ, l ≠ l₀ →
      s1StepLayer d b1 b2 t l (fun _ _ => false, xZ, fun _ _ => false) =
      (fun _ _ => false, fun a b => if s1IsZAnc d a b then xZ a b else false, fun _ _ => false) := by
    intro l xZ hne
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb_other l hne
    exact s1StepLayer_noiseless_zOnly d t l b1 b2 xZ h1 h2 h3 h4 h5 h6 h7
  have hstep_0 : ∀ l, l ≠ l₀ →
      s1StepLayer d b1 b2 t l (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
      (fun _ _ => false, fun _ _ => false, fun _ _ => false) := by
    intro l hne; rw [hstep_z l _ hne]; refine Prod.ext rfl (Prod.ext (by funext a b; simp) rfl)
  rw [s1RunRound_unfold]; dsimp only
  have hi0 : (fun i j => if i < d ∧ j < d then xor false (b1 (.dataResetIdle i j t)) else false) =
      fun _ _ => false := by funext i j; simp [hb_ridle]
  have hm0 : (fun i j => if i < d ∧ j < d then xor false (b1 (.dataMeasIdle i j t)) else false) =
      fun _ _ => false := by funext i j; simp [hb_midle]
  have hz0 : (fun a b => if s1IsZAnc d a b then b1 (.zReset a b t) else false) = fun _ _ => false := by
    funext a b; simp [hb_zr]
  have hx0 : (fun a b => if s1IsXAnc d a b then b1 (.xReset a b t) else false) = fun _ _ => false := by
    funext a b; simp [hb_xr]
  rw [hi0, hz0, hx0]
  have hl : l₀ = 0 ∨ l₀ = 1 ∨ l₀ = 2 ∨ l₀ = 3 := by omega
  rcases hl with rfl | rfl | rfl | rfl <;> (
    try rw [hstep_l₀]
    repeat (rw [hstep_0 _ (by omega)])
    try rw [hstep_l₀]
    repeat (rw [hstep_z _ _ (by omega)])
    refine Prod.ext hm0 ?_
    funext a b; by_cases hab : a = x ∧ b = y
    · rcases hab with ⟨rfl, rfl⟩; simp [hz, hb_zm]
    · simp [hab, hb_zm])
/-- Helper: injecting a single control-data Z-fault at `(i₀, j₀)` via `zCnot l x y t` (`port = false`). -/
private theorem s1StepLayer_zCnot_ctrl (d t l x y i₀ j₀ : Nat)
    (hi₀ : i₀ < d) (hj₀ : j₀ < d)
    (hnb : s1DataZNb d l i₀ j₀ = some (x, y))
    (huniq : ∀ i j, i < d → j < d → s1DataZNb d l i j = some (x, y) → i = i₀ ∧ j = j₀) :
    s1StepLayer d (s1BasisB1 (.zCnot l x y t) false) (s1BasisB2 (.zCnot l x y t) false) t l
      (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
    (fun i j => decide (i = i₀ ∧ j = j₀), fun _ _ => false, fun _ _ => false) := by
  unfold s1StepLayer
  simp only [s1BasisB1, s1BasisB2, Bool.not_false, Bool.true_and, Bool.false_and,
    Bool.false_xor, Bool.xor_false, ite_self]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j
    by_cases h : i = i₀ ∧ j = j₀
    · rcases h with ⟨hi, hj⟩; rw [hi, hj]
      simp only [hi₀, hj₀, and_self, ↓reduceIte, hnb, beq_self_eq_true, decide_true]
      cases s1DataXNb d l i₀ j₀ with
      | none => rfl
      | some p => rcases p with ⟨u, v⟩; rfl
    · simp only [h, decide_false]
      by_cases hij : i < d ∧ j < d
      · simp only [hij, ↓reduceIte]
        have hfz : ∀ u v, s1DataZNb d l i j = some (u, v) →
            (S1LocTag.zCnot l u v t == S1LocTag.zCnot l x y t) = false := by
          intro u v hdz; apply beq_false_of_ne; intro he; injection he with _ h1 h2 _
          subst h1; subst h2; exact h (huniq i j hij.1 hij.2 hdz)
        cases s1DataXNb d l i j with
        | none =>
          cases hdz : s1DataZNb d l i j with
          | none => rfl
          | some p => rcases p with ⟨u, v⟩; simp [hfz u v hdz]
        | some p1 =>
          rcases p1 with ⟨u1, v1⟩
          cases hdz : s1DataZNb d l i j with
          | none => rfl
          | some p => rcases p with ⟨u, v⟩; simp [hfz u v hdz]
      · simp [hij]
  · funext a b; by_cases hza : s1IsZAnc d a b = true
    · simp only [hza, ↓reduceIte]; cases s1ZNb d l a b with | none => rfl | some p => rcases p with ⟨u, v⟩; rfl
    · simp [hza]
  · funext a b; by_cases hxa : s1IsXAnc d a b = true <;> simp [hxa]
/-- Helper: injecting a single control X-ancilla Z-fault at `(x, y)` via `xCnot l x y t` (`port = false`). -/
private theorem s1StepLayer_xCnot_ctrl (d t l x y : Nat)
    (hx : s1IsXAnc d x y = true) (hnb : (s1XNb d l x y).isSome = true) :
    s1StepLayer d (s1BasisB1 (.xCnot l x y t) false) (s1BasisB2 (.xCnot l x y t) false) t l
      (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
    (fun _ _ => false, fun _ _ => false, fun a b => decide (a = x ∧ b = y)) := by
  unfold s1StepLayer
  simp only [s1BasisB1, s1BasisB2, Bool.not_false, Bool.true_and, Bool.false_and,
    Bool.false_xor, Bool.xor_false, ite_self]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j; by_cases hij : i < d ∧ j < d
    · simp only [hij, ↓reduceIte]; cases s1DataXNb d l i j <;> cases s1DataZNb d l i j <;> rfl
    · simp [hij]
  · funext a b; by_cases hza : s1IsZAnc d a b = true
    · simp only [hza, ↓reduceIte]; cases s1ZNb d l a b <;> rfl
    · simp [hza]
  · funext a b
    by_cases h : a = x ∧ b = y
    · rcases h with ⟨ha, hb⟩; rw [ha, hb]; simp [hx, hnb]
    · have hne : (S1LocTag.xCnot l a b t == S1LocTag.xCnot l x y t) = false := by
        apply beq_false_of_ne; intro he; injection he with _ h1 h2 _; exact h ⟨h1, h2⟩
      by_cases hxa : s1IsXAnc d a b = true
      · simp only [hxa, ↓reduceIte, h, decide_false]; cases s1XNb d l a b <;> simp [hne]
      · simp [h, hxa]
/-- Helper: injecting a single target-data Z-fault at `(i₀, j₀)` via `xCnot l x y t` (`port = true`). -/
private theorem s1StepLayer_xCnot_tgt (d t l x y i₀ j₀ : Nat)
    (hi₀ : i₀ < d) (hj₀ : j₀ < d)
    (hnb : s1DataXNb d l i₀ j₀ = some (x, y))
    (huniq : ∀ i j, i < d → j < d → s1DataXNb d l i j = some (x, y) → i = i₀ ∧ j = j₀) :
    s1StepLayer d (s1BasisB1 (.xCnot l x y t) true) (s1BasisB2 (.xCnot l x y t) true) t l
      (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
    (fun i j => decide (i = i₀ ∧ j = j₀), fun _ _ => false, fun _ _ => false) := by
  unfold s1StepLayer
  simp only [s1BasisB1, s1BasisB2, Bool.not_true, Bool.true_and, Bool.false_and,
    Bool.false_xor, Bool.xor_false, ite_self]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i j
    by_cases h : i = i₀ ∧ j = j₀
    · rcases h with ⟨hi, hj⟩; rw [hi, hj]
      have hdz_none : s1DataZNb d l i₀ j₀ = none := by
        rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by
          cases l with
          | zero => left; rfl
          | succ l1 => cases l1 with
            | zero => right; left; rfl
            | succ l2 => cases l2 with
              | zero => right; right; left; rfl
              | succ l3 => cases l3 with
                | zero => right; right; right; rfl
                | succ _ =>
                  unfold s1DataXNb at hnb
                  simp only [hi₀, hj₀, and_self, ↓reduceIte] at hnb
                  contradiction) with rfl | rfl | rfl | rfl <;>
        (unfold s1DataXNb at hnb; unfold s1DataZNb;
         simp only [hi₀, hj₀, and_self, ↓reduceIte] at hnb ⊢;
         split at hnb <;> try contradiction) <;>
        (split <;> first | omega | rfl)
      simp only [hi₀, hj₀, and_self, ↓reduceIte, hnb, hdz_none, beq_self_eq_true, decide_true]
      rfl
    · simp only [h, decide_false]
      by_cases hij : i < d ∧ j < d
      · simp only [hij, ↓reduceIte]
        have hfx : ∀ u v, s1DataXNb d l i j = some (u, v) →
            (S1LocTag.xCnot l u v t == S1LocTag.xCnot l x y t) = false := by
          intro u v hdx; apply beq_false_of_ne; intro he; injection he with _ h1 h2 _
          subst h1; subst h2; exact h (huniq i j hij.1 hij.2 hdx)
        cases s1DataZNb d l i j with
        | none =>
          cases hdx : s1DataXNb d l i j with
          | none => rfl
          | some p => rcases p with ⟨u, v⟩; simp [hfx u v hdx]
        | some p1 =>
          rcases p1 with ⟨u1, v1⟩
          cases hdx : s1DataXNb d l i j with
          | none => rfl
          | some p => rcases p with ⟨u, v⟩; simp [hfx u v hdx]
      · simp [hij]
  · funext a b; by_cases hza : s1IsZAnc d a b = true
    · simp only [hza, ↓reduceIte]; cases s1ZNb d l a b with | none => rfl | some p => rcases p with ⟨u, v⟩; rfl
    · simp [hza]
  · funext a b; by_cases hxa : s1IsXAnc d a b = true <;> simp [hxa]
set_option maxHeartbeats 1200000 in
/-- Fundamental single-fault equivalence lemma: for EVERY valid physical location `tag` of the S1
    circuit (at any distance `d ≥ 3`) and EVERY port `port ∈ {false, true}`, the literal circuit
    simulation `s1SimBits` on the single-bit fault `(tag, port)` produces the EXACT same
    `Z`-detector syndrome AND the EXACT same logical `Z̄_L` readout parity as the single edge
    `s1PortEdgeKey d tag port` in `s1ZGraph d`! -/
theorem s1_single_fault_equiv (d : Nat) (hd : 3 ≤ d) (tag : S1LocTag)
    (hval : s1LocValid d tag = true) (port : Bool) :
    let out := s1SimBits d (s1BasisB1 tag port) (s1BasisB2 tag port)
    (∀ v : Fin (s1NumVerts d), s1PhysDetZOf d out v = s1KeySyndrome d (s1PortEdgeKey d tag port) v) ∧
    s1PhysLogicalZOf d out = s1KeyB1Parity d (s1PortEdgeKey d tag port) := by
  have hround_isolated : ∀ (t₀ : Nat) (ht₀ : t₀ < d) (b1 b2 : S1LocTag → Bool),
      (∀ i j, b1 (.dataInit i j) = false) →
      (∀ i j, b1 (.dataReadout i j) = false) →
      (∀ t, t ≠ t₀ →
        (∀ i j, b1 (.dataResetIdle i j t) = false) ∧
        (∀ i j, b1 (.dataMeasIdle i j t) = false) ∧
        (∀ x y, b1 (.zReset x y t) = false) ∧ (∀ x y, b1 (.zMeas x y t) = false) ∧
        (∀ x y, b1 (.xReset x y t) = false) ∧
        (∀ l x y, b1 (.zCnot l x y t) = false) ∧ (∀ l x y, b2 (.zCnot l x y t) = false) ∧
        (∀ l x y, b1 (.xCnot l x y t) = false) ∧ (∀ l x y, b2 (.xCnot l x y t) = false) ∧
        (∀ l i j, b1 (.dataLayerIdle l i j t) = false) ∧
        (∀ l x y, b1 (.zLayerIdle l x y t) = false) ∧ (∀ l x y, b1 (.xLayerIdle l x y t) = false)) →
      (∀ i j, ¬ (i < d ∧ j < d) → (s1RunRound d b1 b2 t₀ (fun _ _ => false)).1 i j = false) →
      let out := s1SimBits d b1 b2
      (∀ v : Fin (s1NumVerts d),
        s1PhysDetZOf d out v =
        if s1IsZAnc d (s1VertX d v) (s1VertY d v) then
          if s1VertT d v == t₀ then (s1RunRound d b1 b2 t₀ (fun _ _ => false)).2 (s1VertX d v) (s1VertY d v)
          else if s1VertT d v == t₀ + 1 then
            xor (s1ZStabData d (s1RunRound d b1 b2 t₀ (fun _ _ => false)).1 (s1VertX d v) (s1VertY d v))
                ((s1RunRound d b1 b2 t₀ (fun _ _ => false)).2 (s1VertX d v) (s1VertY d v))
          else false
        else false) ∧
      s1PhysLogicalZOf d out =
        (List.range d).foldl (fun acc j => xor acc ((s1RunRound d b1 b2 t₀ (fun _ _ => false)).1 0 j)) false := by
    intro t₀ ht₀ b1 b2 hinit hro hother hxD_oob
    rcases hr : s1RunRound d b1 b2 t₀ (fun _ _ => false) with ⟨xD_after, mZ_t0⟩
    dsimp only at hxD_oob ⊢
    have hpref := s1RunRounds_zero_prefix d b1 b2 t₀ hinit (fun t ht => hother t (by omega))
    have hstep : s1RunRounds d b1 b2 (t₀ + 1) =
        (xD_after, fun x y t => if t == t₀ then mZ_t0 x y else false) := by
      dsimp only [s1RunRounds]
      rw [hpref, hr]
    have hxD_oob' : ∀ i j, ¬ (i < d ∧ j < d) → (s1RunRounds d b1 b2 (t₀ + 1)).1 i j = false := by
      rw [hstep]; rw [hr] at hxD_oob; exact hxD_oob
    have hsuf := s1RunRounds_noiseless_suffix d b1 b2 (t₀ + 1) d (by omega) hxD_oob'
      (fun t h1 _ => hother t (by omega))
    rw [hstep] at hsuf
    dsimp only at hsuf
    have hout : s1SimBits d b1 b2 =
        { mZ := fun x y t =>
            if t₀ + 1 ≤ t ∧ t < d then
              (if s1IsZAnc d x y then s1ZStabData d xD_after x y else false)
            else if t == t₀ then mZ_t0 x y else false
          mData := xD_after } := by
      unfold s1SimBits
      rw [hsuf]
      dsimp only
      congr 1
      funext i j
      by_cases h : i < d ∧ j < d
      · simp [h, hro]
      · rw [hr] at hxD_oob; simp [h]; exact hxD_oob i j h
    constructor
    · intro v
      rw [hout]
      unfold s1PhysDetZOf
      dsimp only
      by_cases hz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
      · simp only [hz, ↓reduceIte]
        have htv := s1VertT_le d v
        by_cases ht_eq : s1VertT d v = t₀
        · rw [ht_eq]
          by_cases h0 : t₀ = 0
          · subst h0; simp
          · have hb0 : (t₀ == 0) = false := beq_false_of_ne h0
            have hb1 : (t₀ - 1 == t₀) = false := beq_false_of_ne (by omega)
            have hlt1 : ¬ (t₀ + 1 ≤ t₀) := by omega
            have hlt2 : ¬ (t₀ + 1 ≤ t₀ - 1) := by omega
            simp [hb0, ht₀, hlt1, hlt2, hb1]
        · have hb_t0 : (s1VertT d v == t₀) = false := beq_false_of_ne ht_eq
          simp only [hb_t0, Bool.false_eq_true, ↓reduceIte]
          by_cases ht_next : s1VertT d v = t₀ + 1
          · rw [ht_next]
            have hb0 : (t₀ + 1 == 0) = false := by simp
            simp only [hb0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            by_cases hltd : t₀ + 1 < d
            · have hnot : ¬ (t₀ + 1 ≤ t₀ ∧ t₀ < d) := by omega
              simp [hltd, hnot]
            · have heqd : t₀ + 1 = d := by omega
              have hdm1 : d - 1 = t₀ := by omega
              have hnot : ¬ (t₀ + 1 ≤ t₀ ∧ t₀ < d) := by omega
              simp [hltd, hdm1, hnot]
          · have hb_t1 : (s1VertT d v == t₀ + 1) = false := beq_false_of_ne ht_next
            simp only [hb_t1, Bool.false_eq_true, ↓reduceIte]
            by_cases h0 : s1VertT d v = 0
            · rw [h0]
              have hnot : ¬ (t₀ + 1 ≤ 0 ∧ 0 < d) := by omega
              have hb0 : (0 == t₀) = false := beq_false_of_ne (by omega)
              simp [hnot, hb0]
            · have hb0 : (s1VertT d v == 0) = false := beq_false_of_ne h0
              simp only [hb0, Bool.false_eq_true, ↓reduceIte]
              by_cases hltd : s1VertT d v < d
              · simp only [hltd, ↓reduceIte]
                by_cases hge : t₀ + 2 ≤ s1VertT d v
                · have h1 : t₀ + 1 ≤ s1VertT d v ∧ s1VertT d v < d := ⟨by omega, hltd⟩
                  have h2 : t₀ + 1 ≤ s1VertT d v - 1 ∧ s1VertT d v - 1 < d := ⟨by omega, by omega⟩
                  simp [h1, h2]
                · have h1 : ¬ (t₀ + 1 ≤ s1VertT d v) := by omega
                  have h2 : ¬ (t₀ + 1 ≤ s1VertT d v - 1) := by omega
                  have hb1 : (s1VertT d v - 1 == t₀) = false := beq_false_of_ne (by omega)
                  simp [h1, h2, hb_t0, hb1]
              · simp only [hltd, ↓reduceIte]
                have htd : s1VertT d v = d := by omega
                have h1 : t₀ + 1 ≤ d - 1 ∧ d - 1 < d := by omega
                simp [h1]
      · simp [hz]
    · rw [hout]; rfl
  have hsyn_nonZ : ∀ (okey : Option (Nat × Nat × Nat × Nat)) (v : Fin (s1NumVerts d)),
      s1IsZAnc d (s1VertX d v) (s1VertY d v) = false →
      s1KeySyndrome d okey v = false := by
    intro okey v hnz
    cases okey with
    | none => rfl
    | some key =>
        unfold s1KeySyndrome
        dsimp only
        cases hf : s1FindEdge d key with
        | none => rfl
        | some e =>
            dsimp only
            by_cases hb : s1Boundary d v = true
            · simp [hb]
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]
              have hkey_val := s1EdgeKey_valid_of_idx d e
              have hpar : ∀ (u : Fin (s1NumVerts d)),
                  (u = uEp (s1ZGraph d) e ∨ u = vEp (s1ZGraph d) e) →
                  s1Boundary d u = false → s1IsZAnc d (s1VertX d u) (s1VertY d u) = true := by
                intro u hu hbu
                have hpar_ep : (s1VertX d u + s1VertY d u) % 2 = 0 := by
                  simp only [uEp, vEp, s1ZGraph] at hu
                  have hpar_key : ∀ (ek : Nat × Nat × Nat × Nat) (hv : s1EdgeValid d ek = true),
                      (u = (s1KeyEndpoints d ek hv).1 ∨ u = (s1KeyEndpoints d ek hv).2) →
                      (s1VertX d u + s1VertY d u) % 2 = 0 := by
                    intro ⟨k, x, y, t⟩ hv hu'
                    match k with
                    | 0 | 1 | 2 | 3 | 4 | 5 =>
                        simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
                        rcases hu' with rfl | rfl <;>
                        simp only [s1KeyEndpoints, s1VertX_encode, s1VertY_encode] <;> omega
                    | _ + 6 => simp [s1EdgeValid] at hv
                  exact hpar_key _ hkey_val hu
                have hxle := s1VertX_le d u
                have hyle := s1VertY_le d u
                have hx0 : s1VertX d u ≠ 0 := by
                  intro hx0; unfold s1Boundary s1LeftBoundaryPred at hbu
                  have hy2 : s1VertY d u % 2 = 0 := by omega
                  simp [hx0, hy2] at hbu
                have hxd : s1VertX d u ≠ d := by
                  intro hxd; unfold s1Boundary s1RightBoundaryPred at hbu
                  have hy2 : (d + s1VertY d u) % 2 = 0 := by omega
                  simp [hxd, hy2] at hbu
                simp only [s1IsZAnc, decide_eq_true_eq]; omega
              cases hu : (uEp (s1ZGraph d) e == v)
              · cases hv' : (vEp (s1ZGraph d) e == v)
                · rfl
                · have hveq := beq_iff_eq.mp hv'
                  have := hpar v (Or.inr hveq.symm) (by cases s1Boundary d v <;> simp_all)
                  rw [this] at hnz; cases hnz
              · have hueq := beq_iff_eq.mp hu
                have := hpar v (Or.inl hueq.symm) (by cases s1Boundary d v <;> simp_all)
                rw [this] at hnz; cases hnz
  cases tag with
  | dataInit i j =>
      cases port
      · -- Data init X fault at (i, j) before round 0
        simp only [s1LocValid, decide_eq_true_eq] at hval
        have hsuf := s1RunRounds_noiseless_suffix d (s1BasisB1 (.dataInit i j) false)
          (s1BasisB2 (.dataInit i j) false) 0 d (by omega)
          (by intro a b hab; simp [s1RunRounds, hab])
          (by intro t _ _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl)
        have hout : s1SimBits d (s1BasisB1 (.dataInit i j) false) (s1BasisB2 (.dataInit i j) false) =
            { mZ := fun x y t => if t < d then (if s1IsZAnc d x y then s1ZStabData d (fun a b => decide (a = i ∧ b = j)) x y else false) else false
              mData := fun a b => decide (a = i ∧ b = j) } := by
          unfold s1SimBits
          rw [hsuf]
          dsimp only
          have h0 : (s1RunRounds d (s1BasisB1 (.dataInit i j) false) (s1BasisB2 (.dataInit i j) false) 0).1 =
              fun a b => decide (a = i ∧ b = j) := by
            funext a b; dsimp only [s1RunRounds, s1BasisB1]
            by_cases h : a = i ∧ b = j <;> simp [h, hval.1, hval.2]
          rw [h0]
          congr 1
          · funext x y t; simp [s1RunRounds]
          · funext a b; by_cases h : a = i ∧ b = j <;> simp [h, hval.1, hval.2, s1BasisB1]
        by_cases hev : (i + j) % 2 = 0
        · have hk : s1PortEdgeKey d (.dataInit i j) false = some (0, i, j, 0) := by simp [s1PortEdgeKey, hev]
          have hkv : s1EdgeValid d (0, i, j, 0) = true := by simp [s1EdgeValid, hev, hval.1, hval.2]
          constructor
          · intro v; rw [hout, hk, s1KeySyndrome_of_valid d _ hkv v]
            by_cases hz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hz]
              unfold s1PhysDetZOf; simp only [hz, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              by_cases ht0 : s1VertT d v = 0
              · rw [ht0]; simp only [beq_self_eq_true, ↓reduceIte, (by omega : 0 < d)]
                rw [s1ZStabData_point d i j _ _ hval.1 hval.2 hz]; simp [hev]
              · have hb0 : (s1VertT d v == 0) = false := beq_false_of_ne ht0
                simp only [hb0, Bool.false_eq_true, ↓reduceIte]
                by_cases hltd : s1VertT d v < d
                · simp [hltd, (by omega : s1VertT d v - 1 < d), ht0]
                · simp [hltd, (by omega : d - 1 < d), ht0]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hz
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [s1PhysDetZOf, hnz]
          · rw [hout, hk, s1KeyB1Parity_of_valid d _ hkv]
            have hlog := s1PhysLogicalZ_point d i j hval.2
            unfold s1PhysLogicalZOf at hlog ⊢; dsimp only at hlog ⊢; rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hi0 : i = 0
            · subst hi0; have hj2 : j % 2 = 0 := by omega
              simp [hj2]
            · simp [hi0, beq_false_of_ne hi0]
        · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
          have hk : s1PortEdgeKey d (.dataInit i j) false = some (1, i, j + 1, 0) := by simp [s1PortEdgeKey, hmod]
          have hkv : s1EdgeValid d (1, i, j + 1, 0) = true := by
            simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          constructor
          · intro v; rw [hout, hk, s1KeySyndrome_of_valid d _ hkv v]
            by_cases hz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hz]
              unfold s1PhysDetZOf; simp only [hz, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              by_cases ht0 : s1VertT d v = 0
              · rw [ht0]; simp only [beq_self_eq_true, ↓reduceIte, (by omega : 0 < d)]
                rw [s1ZStabData_point d i j _ _ hval.1 hval.2 hz]; simp [hev]
              · have hb0 : (s1VertT d v == 0) = false := beq_false_of_ne ht0
                simp only [hb0, Bool.false_eq_true, ↓reduceIte]
                by_cases hltd : s1VertT d v < d
                · simp [hltd, (by omega : s1VertT d v - 1 < d), ht0]
                · simp [hltd, (by omega : d - 1 < d), ht0]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hz
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [s1PhysDetZOf, hnz]
          · rw [hout, hk, s1KeyB1Parity_of_valid d _ hkv]
            have hlog := s1PhysLogicalZ_point d i j hval.2
            unfold s1PhysLogicalZOf at hlog ⊢; dsimp only at hlog ⊢; rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hi0 : i = 0
            · subst hi0; have hj2 : (j + 1) % 2 = 0 := by omega
              simp [hj2]
            · simp [hi0, beq_false_of_ne hi0]
      · -- port = true on dataInit: unused second port → zero fault
        have hzero : s1SimBits d (s1BasisB1 (.dataInit i j) true) (s1BasisB2 (.dataInit i j) true) =
            { mZ := fun _ _ _ => false, mData := fun _ _ => false } := by
          have hb1 : s1BasisB1 (.dataInit i j) true = fun _ => false := by funext k; rfl
          have hsuf := s1RunRounds_zero_prefix d (s1BasisB1 (.dataInit i j) true) (s1BasisB2 (.dataInit i j) true) d
            (by intros; rfl) (by intro t _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl)
          unfold s1SimBits; rw [hsuf]; simp [s1BasisB1]
        rw [hzero]; simp [s1PortEdgeKey, s1KeySyndrome, s1KeyB1Parity, s1PhysDetZOf, s1ZStabData, s1PhysLogicalZOf]
        have hfold0 : ∀ l : List Nat, l.foldl (fun acc (_ : Nat) => acc) false = false := by
          intro l; induction l with | nil => rfl | cons _ t ih => exact ih
        exact hfold0 (List.range d)
  | dataReadout i j =>
      cases port
      · simp only [s1LocValid, decide_eq_true_eq] at hval
        have hpref := s1RunRounds_zero_prefix d (s1BasisB1 (.dataReadout i j) false)
          (s1BasisB2 (.dataReadout i j) false) d
          (by intros; rfl) (by intro t _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl)
        have hout : s1SimBits d (s1BasisB1 (.dataReadout i j) false) (s1BasisB2 (.dataReadout i j) false) =
            { mZ := fun _ _ _ => false, mData := fun a b => decide (a = i ∧ b = j) } := by
          unfold s1SimBits; rw [hpref]; dsimp only; congr 1
          funext a b; by_cases h : a = i ∧ b = j <;> simp [h, hval.1, hval.2, s1BasisB1]
        by_cases hev : (i + j) % 2 = 0
        · have hk : s1PortEdgeKey d (.dataReadout i j) false = some (0, i, j, d) := by simp [s1PortEdgeKey, hev]
          have hkv : s1EdgeValid d (0, i, j, d) = true := by simp [s1EdgeValid, hev, hval.1, hval.2]
          constructor
          · intro v; rw [hout, hk, s1KeySyndrome_of_valid d _ hkv v]
            by_cases hz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hz]
              unfold s1PhysDetZOf; simp only [hz, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              have htv := s1VertT_le d v
              by_cases htd : s1VertT d v = d
              · rw [htd]; have hb0 : (d == 0) = false := beq_false_of_ne (by omega)
                simp only [hb0, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl, Bool.xor_false]
                rw [s1ZStabData_point d i j _ _ hval.1 hval.2 hz]; simp [hev]
              · have hlt : s1VertT d v < d := by omega
                by_cases h0 : s1VertT d v = 0 <;> simp [h0, hlt, htd] <;> omega
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hz
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [s1PhysDetZOf, hnz]
          · rw [hout, hk, s1KeyB1Parity_of_valid d _ hkv, s1PhysLogicalZ_point d i j hval.2]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hi0 : i = 0
            · subst hi0; have hj2 : j % 2 = 0 := by omega
              simp [hj2]
            · simp [hi0, beq_false_of_ne hi0]
        · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
          have hk : s1PortEdgeKey d (.dataReadout i j) false = some (1, i, j + 1, d) := by simp [s1PortEdgeKey, hmod]
          have hkv : s1EdgeValid d (1, i, j + 1, d) = true := by
            simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          constructor
          · intro v; rw [hout, hk, s1KeySyndrome_of_valid d _ hkv v]
            by_cases hz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hz]
              unfold s1PhysDetZOf; simp only [hz, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              have htv := s1VertT_le d v
              by_cases htd : s1VertT d v = d
              · rw [htd]; have hb0 : (d == 0) = false := beq_false_of_ne (by omega)
                simp only [hb0, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl, Bool.xor_false]
                rw [s1ZStabData_point d i j _ _ hval.1 hval.2 hz]; simp [hev]
              · have hlt : s1VertT d v < d := by omega
                by_cases h0 : s1VertT d v = 0 <;> simp [h0, hlt, htd] <;> omega
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hz
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [s1PhysDetZOf, hnz]
          · rw [hout, hk, s1KeyB1Parity_of_valid d _ hkv, s1PhysLogicalZ_point d i j hval.2]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hi0 : i = 0
            · subst hi0; have hj2 : (j + 1) % 2 = 0 := by omega
              simp [hj2]
            · simp [hi0, beq_false_of_ne hi0]
      · have hsuf := s1RunRounds_zero_prefix d (s1BasisB1 (.dataReadout i j) true) (s1BasisB2 (.dataReadout i j) true) d
          (by intros; rfl) (by intro t _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl)
        have hzero : s1SimBits d (s1BasisB1 (.dataReadout i j) true) (s1BasisB2 (.dataReadout i j) true) =
            { mZ := fun _ _ _ => false, mData := fun _ _ => false } := by
          unfold s1SimBits; rw [hsuf]; simp [s1BasisB1]
        rw [hzero]; simp [s1PortEdgeKey, s1KeySyndrome, s1KeyB1Parity, s1PhysDetZOf, s1ZStabData, s1PhysLogicalZOf]
        have hfold0 : ∀ l : List Nat, l.foldl (fun acc (_ : Nat) => acc) false = false := by
          intro l; induction l with | nil => rfl | cons _ t ih => exact ih
        exact hfold0 (List.range d)
  | dataResetIdle i j t =>
      cases port
      · simp only [s1LocValid, decide_eq_true_eq] at hval
        obtain ⟨hi, hj, htd⟩ := hval
        have hrr : s1RunRound d (s1BasisB1 (.dataResetIdle i j t) false) (s1BasisB2 (.dataResetIdle i j t) false) t (fun _ _ => false) =
            (fun a b => decide (a = i ∧ b = j),
             fun x y => if s1IsZAnc d x y then s1ZStabData d (fun a b => decide (a = i ∧ b = j)) x y else false) := by
          have hstep0 := s1RunRound_noiseless d t (fun _ => false) (fun _ => false)
            (fun a b => decide (a = i ∧ b = j)) (by intro a b hab; by_cases h : a = i ∧ b = j <;> simp [h] <;> omega)
            (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
            (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
          unfold s1RunRound at hstep0 ⊢
          have hinit_eq : (fun a b => if a < d ∧ b < d then xor false (s1BasisB1 (.dataResetIdle i j t) false (.dataResetIdle a b t)) else false) =
              (fun a b => if a < d ∧ b < d then xor (decide (a = i ∧ b = j)) false else false) := by
            funext a b; by_cases h : a = i ∧ b = j <;> simp [h, hi, hj, s1BasisB1]
          have hzr : (fun x y => if s1IsZAnc d x y then s1BasisB1 (.dataResetIdle i j t) false (.zReset x y t) else false) =
              (fun x y => if s1IsZAnc d x y then false else false) := rfl
          have hlayer_eq : ∀ l st,
              s1StepLayer d (s1BasisB1 (.dataResetIdle i j t) false) (s1BasisB2 (.dataResetIdle i j t) false) t l st =
              s1StepLayer d (fun _ => false) (fun _ => false) t l st := by
            intro l ⟨xD, xZ, xX⟩; unfold s1StepLayer; rfl
          dsimp only at hstep0 ⊢
          rw [hinit_eq, hzr, hlayer_eq, hlayer_eq, hlayer_eq, hlayer_eq]
          exact hstep0
        have hiso := hround_isolated t htd (s1BasisB1 (.dataResetIdle i j t) false) (s1BasisB2 (.dataResetIdle i j t) false)
          (by intros; rfl) (by intros; rfl)
          (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
              simp [s1BasisB1, s1BasisB2, ht'])
          (by rw [hrr]; intro a b hab; by_cases h : a = i ∧ b = j <;> simp [h] <;> omega)
        rw [hrr] at hiso
        by_cases hev : (i + j) % 2 = 0
        · have hk : s1PortEdgeKey d (.dataResetIdle i j t) false = some (0, i, j, t) := by simp [s1PortEdgeKey, hev]
          have hkv : s1EdgeValid d (0, i, j, t) = true := by simp [s1EdgeValid, hev, hi, hj, (by omega : t ≤ d)]
          constructor
          · intro v; rw [hiso.1 v, hk, s1KeySyndrome_of_valid d _ hkv v]
            by_cases hz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hz]; simp only [hz, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, Bool.xor_self]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              by_cases htt : s1VertT d v = t
              · rw [htt]; simp only [beq_self_eq_true, ↓reduceIte]
                rw [s1ZStabData_point d i j _ _ hi hj hz]; simp [hev]
              · have hbt : (s1VertT d v == t) = false := beq_false_of_ne htt
                simp [hbt, htt]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hz
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
          · rw [hiso.2, hk, s1KeyB1Parity_of_valid d _ hkv]
            have hlog := s1PhysLogicalZ_point d i j hj
            unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hi0 : i = 0
            · subst hi0; have hj2 : j % 2 = 0 := by omega
              simp [hj2]
            · simp [hi0, beq_false_of_ne hi0]
        · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
          have hk : s1PortEdgeKey d (.dataResetIdle i j t) false = some (1, i, j + 1, t) := by simp [s1PortEdgeKey, hmod]
          have hkv : s1EdgeValid d (1, i, j + 1, t) = true := by
            simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          constructor
          · intro v; rw [hiso.1 v, hk, s1KeySyndrome_of_valid d _ hkv v]
            by_cases hz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hz]; simp only [hz, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, Bool.xor_self]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              by_cases htt : s1VertT d v = t
              · rw [htt]; simp only [beq_self_eq_true, ↓reduceIte]
                rw [s1ZStabData_point d i j _ _ hi hj hz]; simp [hev]
              · have hbt : (s1VertT d v == t) = false := beq_false_of_ne htt
                simp [hbt, htt]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hz
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
          · rw [hiso.2, hk, s1KeyB1Parity_of_valid d _ hkv]
            have hlog := s1PhysLogicalZ_point d i j hj
            unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hi0 : i = 0
            · subst hi0; have hj2 : (j + 1) % 2 = 0 := by omega
              simp [hj2]
            · simp [hi0, beq_false_of_ne hi0]
      · have hsuf := s1RunRounds_zero_prefix d (s1BasisB1 (.dataResetIdle i j t) true) (s1BasisB2 (.dataResetIdle i j t) true) d
          (by intros; rfl) (by intro t' _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl)
        have hzero : s1SimBits d (s1BasisB1 (.dataResetIdle i j t) true) (s1BasisB2 (.dataResetIdle i j t) true) =
            { mZ := fun _ _ _ => false, mData := fun _ _ => false } := by
          unfold s1SimBits; rw [hsuf]; simp [s1BasisB1]
        rw [hzero]; simp [s1PortEdgeKey, s1KeySyndrome, s1KeyB1Parity, s1PhysDetZOf, s1ZStabData, s1PhysLogicalZOf]
        have hfold0 : ∀ l : List Nat, l.foldl (fun acc (_ : Nat) => acc) false = false := by
          intro l; induction l with | nil => rfl | cons _ t ih => exact ih
        exact hfold0 (List.range d)
  | dataMeasIdle i j t =>
      cases port
      · simp only [s1LocValid, decide_eq_true_eq] at hval
        obtain ⟨hi, hj, htd⟩ := hval
        have hrr : s1RunRound d (s1BasisB1 (.dataMeasIdle i j t) false) (s1BasisB2 (.dataMeasIdle i j t) false) t (fun _ _ => false) =
            (fun a b => decide (a = i ∧ b = j), fun _ _ => false) := by
          rw [s1RunRound_unfold]; dsimp only
          have h0 : (fun a b => if a < d ∧ b < d then xor false (s1BasisB1 (.dataMeasIdle i j t) false (.dataResetIdle a b t)) else false) =
              fun _ _ => false := by funext a b; simp only [s1BasisB1]; split <;> rfl
          have hZ0 : (fun x y => if s1IsZAnc d x y then s1BasisB1 (.dataMeasIdle i j t) false (.zReset x y t) else false) =
              fun _ _ => false := by funext x y; simp only [s1BasisB1]; split <;> rfl
          have hX0 : (fun x y => if s1IsXAnc d x y then s1BasisB1 (.dataMeasIdle i j t) false (.xReset x y t) else false) =
              fun _ _ => false := by funext x y; simp only [s1BasisB1]; split <;> rfl
          have hst : ∀ l,
              s1StepLayer d (s1BasisB1 (.dataMeasIdle i j t) false) (s1BasisB2 (.dataMeasIdle i j t) false) t l
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
              (fun _ _ => false, fun _ _ => false, fun _ _ => false) := fun l =>
            s1StepLayer_noiseless_zero d t l _ _
              (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
              (by intros; rfl) (by intros; rfl) (by intros; rfl)
          rw [h0, hZ0, hX0, hst 0, hst 1, hst 2, hst 3]
          dsimp only
          ext a b
          · by_cases h : a = i ∧ b = j <;> simp [h, hi, hj, s1BasisB1]
          · simp [s1BasisB1]
        have hiso := hround_isolated t htd (s1BasisB1 (.dataMeasIdle i j t) false) (s1BasisB2 (.dataMeasIdle i j t) false)
          (by intros; rfl) (by intros; rfl)
          (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
              simp [s1BasisB1, s1BasisB2, ht'])
          (by rw [hrr]; intro a b hab; by_cases h : a = i ∧ b = j <;> simp [h] <;> omega)
        rw [hrr] at hiso
        by_cases hev : (i + j) % 2 = 0
        · have hk : s1PortEdgeKey d (.dataMeasIdle i j t) false = some (0, i, j, t + 1) := by simp [s1PortEdgeKey, hev]
          have hkv : s1EdgeValid d (0, i, j, t + 1) = true := by simp [s1EdgeValid, hev, hi, hj, (by omega : t + 1 ≤ d)]
          constructor
          · intro v; rw [hiso.1 v, hk, s1KeySyndrome_of_valid d _ hkv v]
            by_cases hz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hz]; simp only [hz, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, Bool.xor_false]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              by_cases htt : s1VertT d v = t + 1
              · rw [htt]; simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne (by omega : t + 1 ≠ t)]
                rw [s1ZStabData_point d i j _ _ hi hj hz]; simp [hev]
              · have hbt1 : (s1VertT d v == t + 1) = false := beq_false_of_ne htt
                by_cases htt0 : s1VertT d v = t
                · rw [htt0]; simp [htt0, (by omega : t ≠ t + 1)]
                · have hbt0 : (s1VertT d v == t) = false := beq_false_of_ne htt0
                  simp [hbt0, hbt1, htt]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hz
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
          · rw [hiso.2, hk, s1KeyB1Parity_of_valid d _ hkv]
            have hlog := s1PhysLogicalZ_point d i j hj
            unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hi0 : i = 0
            · subst hi0; have hj2 : j % 2 = 0 := by omega
              simp [hj2]
            · simp [hi0, beq_false_of_ne hi0]
        · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
          have hk : s1PortEdgeKey d (.dataMeasIdle i j t) false = some (1, i, j + 1, t + 1) := by simp [s1PortEdgeKey, hmod]
          have hkv : s1EdgeValid d (1, i, j + 1, t + 1) = true := by
            simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          constructor
          · intro v; rw [hiso.1 v, hk, s1KeySyndrome_of_valid d _ hkv v]
            by_cases hz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hz]; simp only [hz, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, Bool.xor_false]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              by_cases htt : s1VertT d v = t + 1
              · rw [htt]; simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne (by omega : t + 1 ≠ t)]
                rw [s1ZStabData_point d i j _ _ hi hj hz]; simp [hev]
              · have hbt1 : (s1VertT d v == t + 1) = false := beq_false_of_ne htt
                by_cases htt0 : s1VertT d v = t
                · rw [htt0]; simp [htt0, (by omega : t ≠ t + 1)]
                · have hbt0 : (s1VertT d v == t) = false := beq_false_of_ne htt0
                  simp [hbt0, hbt1, htt]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hz
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
          · rw [hiso.2, hk, s1KeyB1Parity_of_valid d _ hkv]
            have hlog := s1PhysLogicalZ_point d i j hj
            unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hi0 : i = 0
            · subst hi0; have hj2 : (j + 1) % 2 = 0 := by omega
              simp [hj2]
            · simp [hi0, beq_false_of_ne hi0]
      · have hsuf := s1RunRounds_zero_prefix d (s1BasisB1 (.dataMeasIdle i j t) true) (s1BasisB2 (.dataMeasIdle i j t) true) d
          (by intros; rfl) (by intro t' _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl)
        have hzero : s1SimBits d (s1BasisB1 (.dataMeasIdle i j t) true) (s1BasisB2 (.dataMeasIdle i j t) true) =
            { mZ := fun _ _ _ => false, mData := fun _ _ => false } := by
          unfold s1SimBits; rw [hsuf]; simp [s1BasisB1]
        rw [hzero]; simp [s1PortEdgeKey, s1KeySyndrome, s1KeyB1Parity, s1PhysDetZOf, s1ZStabData, s1PhysLogicalZOf]
        have hfold0 : ∀ l : List Nat, l.foldl (fun acc (_ : Nat) => acc) false = false := by
          intro l; induction l with | nil => rfl | cons _ t ih => exact ih
        exact hfold0 (List.range d)
  | zReset x y t =>
      cases port
      · simp only [s1LocValid, Bool.and_eq_true, decide_eq_true_eq] at hval
        obtain ⟨hz, htd⟩ := hval
        have hz' := hz; simp only [s1IsZAnc, decide_eq_true_eq] at hz'
        have hrr : s1RunRound d (s1BasisB1 (.zReset x y t) false) (s1BasisB2 (.zReset x y t) false) t (fun _ _ => false) =
            (fun _ _ => false, fun a b => decide (a = x ∧ b = y)) := by
          rw [s1RunRound_unfold]; dsimp only
          have h0 : (fun i j => if i < d ∧ j < d then xor false (s1BasisB1 (.zReset x y t) false (.dataResetIdle i j t)) else false) =
              fun _ _ => false := by funext i j; simp only [s1BasisB1]; split <;> rfl
          have hX0 : (fun a b => if s1IsXAnc d a b then s1BasisB1 (.zReset x y t) false (.xReset a b t) else false) =
              fun _ _ => false := by funext a b; simp only [s1BasisB1]; split <;> rfl
          have hst : ∀ l xZ,
              s1StepLayer d (s1BasisB1 (.zReset x y t) false) (s1BasisB2 (.zReset x y t) false) t l
                (fun _ _ => false, xZ, fun _ _ => false) =
              (fun _ _ => false, fun a b => if s1IsZAnc d a b then xZ a b else false, fun _ _ => false) := fun l xZ =>
            s1StepLayer_noiseless_zOnly d t l _ _ xZ
              (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
              (by intros; rfl) (by intros; rfl) (by intros; rfl)
          rw [h0, hX0, hst, hst, hst, hst]
          refine Prod.ext (by funext a b; simp [s1BasisB1]) ?_
          funext a b; by_cases hab : a = x ∧ b = y
          · rcases hab with ⟨rfl, rfl⟩; simp only [hz, ↓reduceIte, s1BasisB1, Bool.not_false, Bool.true_and, beq_self_eq_true, decide_true]; rfl
          · have hneq : (S1LocTag.zReset a b t == S1LocTag.zReset x y t) = false := by
              apply beq_false_of_ne; intro h; injection h with h1 h2 _; exact hab ⟨h1, h2⟩
            simp only [hab, decide_false, s1BasisB1, Bool.not_false, Bool.true_and, hneq]
            split <;> rfl
        have hiso := hround_isolated t htd (s1BasisB1 (.zReset x y t) false) (s1BasisB2 (.zReset x y t) false)
          (by intros; rfl) (by intros; rfl)
          (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
              simp [s1BasisB1, s1BasisB2, ht'])
          (by rw [hrr]; intros; rfl)
        rw [hrr] at hiso
        have hkv : s1EdgeValid d (2, x, y, t) = true := by
          simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
        constructor
        · intro v; rw [hiso.1 v, s1PortEdgeKey, s1KeySyndrome_of_valid d _ hkv v]
          by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
          · rw [s1Boundary_false_of_isZAnc d v hzv]
            simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, s1ZStabData, Bool.false_xor]
            rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
            by_cases ht1 : s1VertT d v = t
            · rw [ht1]; simp
            · by_cases ht2 : s1VertT d v = t + 1
              · rw [ht2]; simp [beq_false_of_ne (by omega : t + 1 ≠ t)]
              · simp [beq_false_of_ne ht1, beq_false_of_ne ht2, ht1, ht2]
          · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
            rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
        · rw [hiso.2, s1PortEdgeKey, s1KeyB1Parity_of_valid d _ hkv]
          simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode,
            beq_false_of_ne (by omega : x ≠ 0), Bool.false_and, Bool.xor_false]
          have hfold0 : ∀ l : List Nat, l.foldl (fun acc (_ : Nat) => acc) false = false := by
            intro l; induction l with | nil => rfl | cons _ t ih => exact ih
          exact hfold0 (List.range d)
      · have hsuf := s1RunRounds_zero_prefix d (s1BasisB1 (.zReset x y t) true) (s1BasisB2 (.zReset x y t) true) d
          (by intros; rfl) (by intro t' _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl)
        have hzero : s1SimBits d (s1BasisB1 (.zReset x y t) true) (s1BasisB2 (.zReset x y t) true) =
            { mZ := fun _ _ _ => false, mData := fun _ _ => false } := by
          unfold s1SimBits; rw [hsuf]; simp [s1BasisB1]
        rw [hzero]; simp [s1PortEdgeKey, s1KeySyndrome, s1KeyB1Parity, s1PhysDetZOf, s1ZStabData, s1PhysLogicalZOf]
        have hfold0 : ∀ l : List Nat, l.foldl (fun acc (_ : Nat) => acc) false = false := by
          intro l; induction l with | nil => rfl | cons _ t ih => exact ih
        exact hfold0 (List.range d)
  | zMeas x y t =>
      cases port
      · simp only [s1LocValid, Bool.and_eq_true, decide_eq_true_eq] at hval
        obtain ⟨hz, htd⟩ := hval
        have hz' := hz; simp only [s1IsZAnc, decide_eq_true_eq] at hz'
        have hrr : s1RunRound d (s1BasisB1 (.zMeas x y t) false) (s1BasisB2 (.zMeas x y t) false) t (fun _ _ => false) =
            (fun _ _ => false, fun a b => decide (a = x ∧ b = y)) := by
          rw [s1RunRound_unfold]; dsimp only
          have h0 : (fun i j => if i < d ∧ j < d then xor false (s1BasisB1 (.zMeas x y t) false (.dataResetIdle i j t)) else false) =
              fun _ _ => false := by funext i j; simp only [s1BasisB1]; split <;> rfl
          have hZ0 : (fun a b => if s1IsZAnc d a b then s1BasisB1 (.zMeas x y t) false (.zReset a b t) else false) =
              fun _ _ => false := by funext a b; simp only [s1BasisB1]; split <;> rfl
          have hX0 : (fun a b => if s1IsXAnc d a b then s1BasisB1 (.zMeas x y t) false (.xReset a b t) else false) =
              fun _ _ => false := by funext a b; simp only [s1BasisB1]; split <;> rfl
          have hst : ∀ l xZ,
              s1StepLayer d (s1BasisB1 (.zMeas x y t) false) (s1BasisB2 (.zMeas x y t) false) t l
                (fun _ _ => false, xZ, fun _ _ => false) =
              (fun _ _ => false, fun a b => if s1IsZAnc d a b then xZ a b else false, fun _ _ => false) := fun l xZ =>
            s1StepLayer_noiseless_zOnly d t l _ _ xZ
              (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
              (by intros; rfl) (by intros; rfl) (by intros; rfl)
          rw [h0, hZ0, hX0, hst, hst, hst, hst]
          refine Prod.ext (by funext a b; simp [s1BasisB1]) ?_
          funext a b; by_cases hab : a = x ∧ b = y
          · rcases hab with ⟨rfl, rfl⟩; simp [hz, s1BasisB1]
          · have hneq : (S1LocTag.zMeas a b t == S1LocTag.zMeas x y t) = false := by
              apply beq_false_of_ne; intro h; injection h with h1 h2 _; exact hab ⟨h1, h2⟩
            simp [hab, hneq, s1BasisB1]
        have hiso := hround_isolated t htd (s1BasisB1 (.zMeas x y t) false) (s1BasisB2 (.zMeas x y t) false)
          (by intros; rfl) (by intros; rfl)
          (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
              simp [s1BasisB1, s1BasisB2, ht'])
          (by rw [hrr]; intros; rfl)
        rw [hrr] at hiso
        have hkv : s1EdgeValid d (2, x, y, t) = true := by
          simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
        constructor
        · intro v; rw [hiso.1 v, s1PortEdgeKey, s1KeySyndrome_of_valid d _ hkv v]
          by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
          · rw [s1Boundary_false_of_isZAnc d v hzv]
            simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, s1ZStabData, Bool.false_xor]
            rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
            by_cases ht1 : s1VertT d v = t
            · rw [ht1]; simp
            · by_cases ht2 : s1VertT d v = t + 1
              · rw [ht2]; simp [beq_false_of_ne (by omega : t + 1 ≠ t)]
              · simp [beq_false_of_ne ht1, beq_false_of_ne ht2, ht1, ht2]
          · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
            rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
        · rw [hiso.2, s1PortEdgeKey, s1KeyB1Parity_of_valid d _ hkv]
          simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode,
            beq_false_of_ne (by omega : x ≠ 0), Bool.false_and, Bool.xor_false]
          have hfold0 : ∀ l : List Nat, l.foldl (fun acc (_ : Nat) => acc) false = false := by
            intro l; induction l with | nil => rfl | cons _ t ih => exact ih
          exact hfold0 (List.range d)
      · have hsuf := s1RunRounds_zero_prefix d (s1BasisB1 (.zMeas x y t) true) (s1BasisB2 (.zMeas x y t) true) d
          (by intros; rfl) (by intro t' _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl)
        have hzero : s1SimBits d (s1BasisB1 (.zMeas x y t) true) (s1BasisB2 (.zMeas x y t) true) =
            { mZ := fun _ _ _ => false, mData := fun _ _ => false } := by
          unfold s1SimBits; rw [hsuf]; simp [s1BasisB1]
        rw [hzero]; simp [s1PortEdgeKey, s1KeySyndrome, s1KeyB1Parity, s1PhysDetZOf, s1ZStabData, s1PhysLogicalZOf]
        have hfold0 : ∀ l : List Nat, l.foldl (fun acc (_ : Nat) => acc) false = false := by
          intro l; induction l with | nil => rfl | cons _ t ih => exact ih
        exact hfold0 (List.range d)
  | xMeas x y t =>
      cases port with
      | false =>
        have hsuf := s1RunRounds_zero_prefix d (s1BasisB1 (.xMeas x y t) false) (s1BasisB2 (.xMeas x y t) false) d
          (by intros; rfl) (by intro t' _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl)
        have hzero : s1SimBits d (s1BasisB1 (.xMeas x y t) false) (s1BasisB2 (.xMeas x y t) false) =
            { mZ := fun _ _ _ => false, mData := fun _ _ => false } := by
          unfold s1SimBits; rw [hsuf]; dsimp only; congr 1; funext i j; by_cases h : i < d ∧ j < d <;> simp [h, s1BasisB1] <;> rfl
        rw [hzero]; simp [s1PortEdgeKey, s1KeySyndrome, s1KeyB1Parity, s1PhysDetZOf, s1ZStabData, s1PhysLogicalZOf]
        have hfold0 : ∀ l : List Nat, l.foldl (fun acc (_ : Nat) => acc) false = false := by
          intro l; induction l with | nil => rfl | cons _ t ih => exact ih
        exact hfold0 (List.range d)
      | true =>
        have hsuf := s1RunRounds_zero_prefix d (s1BasisB1 (.xMeas x y t) true) (s1BasisB2 (.xMeas x y t) true) d
          (by intros; rfl) (by intro t' _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl)
        have hzero : s1SimBits d (s1BasisB1 (.xMeas x y t) true) (s1BasisB2 (.xMeas x y t) true) =
            { mZ := fun _ _ _ => false, mData := fun _ _ => false } := by
          unfold s1SimBits; rw [hsuf]; simp [s1BasisB1]
        rw [hzero]; simp [s1PortEdgeKey, s1KeySyndrome, s1KeyB1Parity, s1PhysDetZOf, s1ZStabData, s1PhysLogicalZOf]
        have hfold0 : ∀ l : List Nat, l.foldl (fun acc (_ : Nat) => acc) false = false := by
          intro l; induction l with | nil => rfl | cons _ t ih => exact ih
        exact hfold0 (List.range d)
  | zLayerIdle l x y t =>
      cases port
      · simp only [s1LocValid, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hval
        obtain ⟨⟨⟨hl4, htd⟩, hz⟩, hnone⟩ := hval
        have hz' := hz; simp only [s1IsZAnc, decide_eq_true_eq] at hz'
        have hrr : s1RunRound d (s1BasisB1 (.zLayerIdle l x y t) false) (s1BasisB2 (.zLayerIdle l x y t) false) t (fun _ _ => false) =
            (fun _ _ => false, fun a b => decide (a = x ∧ b = y)) := by
          have hst_ne : ∀ k xZ, k ≠ l →
              s1StepLayer d (s1BasisB1 (.zLayerIdle l x y t) false) (s1BasisB2 (.zLayerIdle l x y t) false) t k
                (fun _ _ => false, xZ, fun _ _ => false) =
              (fun _ _ => false, fun a b => if s1IsZAnc d a b then xZ a b else false, fun _ _ => false) := fun k xZ hk =>
            s1StepLayer_noiseless_zOnly d t k _ _ xZ
              (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
              (by intros; rfl) (by intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]; apply beq_false_of_ne; intro h; injection h with h1; exact hk h1) (by intros; rfl)
          have hst_eq : ∀ xZ,
              s1StepLayer d (s1BasisB1 (.zLayerIdle l x y t) false) (s1BasisB2 (.zLayerIdle l x y t) false) t l
                (fun _ _ => false, xZ, fun _ _ => false) =
              (fun _ _ => false, fun a b => if s1IsZAnc d a b then xor (xZ a b) (decide (a = x ∧ b = y)) else false, fun _ _ => false) := by
            intro xZ; unfold s1StepLayer; dsimp only
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · funext i j
              by_cases h : i < d ∧ j < d
              · simp only [h, ↓reduceIte]; cases s1DataXNb d l i j <;> cases s1DataZNb d l i j <;> rfl
              · simp [h]
            · funext a b; by_cases hza : s1IsZAnc d a b = true
              · simp only [hza, ↓reduceIte]
                by_cases hab : a = x ∧ b = y
                · rcases hab with ⟨rfl, rfl⟩; simp [hnone, s1BasisB1]
                · have hneq : (S1LocTag.zLayerIdle l a b t == S1LocTag.zLayerIdle l x y t) = false := by
                    apply beq_false_of_ne; intro h; injection h with _ h1 h2 _; exact hab ⟨h1, h2⟩
                  cases s1ZNb d l a b <;> simp [hab, hneq, s1BasisB1, s1BasisB2]
              · simp [hza]
            · funext a b
              by_cases hxa : s1IsXAnc d a b = true
              · simp only [hxa, ↓reduceIte]; cases s1XNb d l a b <;> rfl
              · simp [hxa]
          rw [s1RunRound_unfold]; dsimp only
          have h0 : (fun i j => if i < d ∧ j < d then xor false (s1BasisB1 (.zLayerIdle l x y t) false (.dataResetIdle i j t)) else false) =
              fun _ _ => false := by funext i j; simp [s1BasisB1]
          have hZ0 : (fun a b => if s1IsZAnc d a b then s1BasisB1 (.zLayerIdle l x y t) false (.zReset a b t) else false) =
              fun _ _ => false := by funext a b; simp [s1BasisB1]
          have hX0 : (fun a b => if s1IsXAnc d a b then s1BasisB1 (.zLayerIdle l x y t) false (.xReset a b t) else false) =
              fun _ _ => false := by funext a b; simp [s1BasisB1]
          rw [h0, hZ0, hX0]
          have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
          rcases hl with rfl | rfl | rfl | rfl <;> (
            try rw [hst_eq]
            repeat (rw [hst_ne _ _ (by omega)])
            try rw [hst_eq]
            repeat (rw [hst_ne _ _ (by omega)])
            refine Prod.ext (by funext a b; simp [s1BasisB1]) ?_
            funext a b; by_cases hab : a = x ∧ b = y
            · rcases hab with ⟨rfl, rfl⟩; simp [hz, s1BasisB1]
            · simp [hab, s1BasisB1])
        have hiso := hround_isolated t htd (s1BasisB1 (.zLayerIdle l x y t) false) (s1BasisB2 (.zLayerIdle l x y t) false)
          (by intros; rfl) (by intros; rfl)
          (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
              simp [s1BasisB1, s1BasisB2, ht'])
          (by rw [hrr]; intros; rfl)
        rw [hrr] at hiso
        have hkv : s1EdgeValid d (2, x, y, t) = true := by
          simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
        constructor
        · intro v; rw [hiso.1 v, s1PortEdgeKey, s1KeySyndrome_of_valid d _ hkv v]
          by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
          · rw [s1Boundary_false_of_isZAnc d v hzv]
            simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, s1ZStabData, Bool.false_xor]
            rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
            by_cases ht1 : s1VertT d v = t
            · rw [ht1]; simp
            · by_cases ht2 : s1VertT d v = t + 1
              · rw [ht2]; simp [beq_false_of_ne (by omega : t + 1 ≠ t)]
              · simp [beq_false_of_ne ht1, beq_false_of_ne ht2, ht1, ht2]
          · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
            rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
        · rw [hiso.2, s1PortEdgeKey, s1KeyB1Parity_of_valid d _ hkv]
          simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode,
            beq_false_of_ne (by omega : x ≠ 0), Bool.false_and, Bool.xor_false]
          have hfold0 : ∀ l : List Nat, l.foldl (fun acc (_ : Nat) => acc) false = false := by
            intro l; induction l with | nil => rfl | cons _ t ih => exact ih
          exact hfold0 (List.range d)
      · have hsuf := s1RunRounds_zero_prefix d (s1BasisB1 (.zLayerIdle l x y t) true) (s1BasisB2 (.zLayerIdle l x y t) true) d
          (by intros; rfl) (by intro t' _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl)
        have hzero : s1SimBits d (s1BasisB1 (.zLayerIdle l x y t) true) (s1BasisB2 (.zLayerIdle l x y t) true) =
            { mZ := fun _ _ _ => false, mData := fun _ _ => false } := by
          unfold s1SimBits; rw [hsuf]; simp [s1BasisB1]
        rw [hzero]; simp [s1PortEdgeKey, s1KeySyndrome, s1KeyB1Parity, s1PhysDetZOf, s1ZStabData, s1PhysLogicalZOf]
        have hfold0 : ∀ l : List Nat, l.foldl (fun acc (_ : Nat) => acc) false = false := by
          intro l; induction l with | nil => rfl | cons _ t ih => exact ih
        exact hfold0 (List.range d)
  | xReset x y t =>
      cases port
      · -- X-ancilla reset fault injects the full X-plaquette stabilizer of (x, y) in MBG order,
        simp only [s1LocValid, Bool.and_eq_true, decide_eq_true_eq] at hval
        obtain ⟨hx, htd⟩ := hval
        have hx' := hx; simp only [s1IsXAnc, decide_eq_true_eq] at hx'
        let xD_plaq : Nat → Nat → Bool := fun i j =>
          (1 ≤ x && decide (i = x - 1 ∧ j = y - 1)) ||
          (1 ≤ x && decide (i = x - 1 ∧ j = y)) ||
          (x < d && decide (i = x ∧ j = y - 1)) ||
          (x < d && decide (i = x ∧ j = y))
        let mZ_plaq : Nat → Nat → Bool := fun a b =>
          if s1IsZAnc d a b then s1ZStabData d xD_plaq a b else false
        have hrr : s1RunRound d (s1BasisB1 (.xReset x y t) false) (s1BasisB2 (.xReset x y t) false) t (fun _ _ => false) =
            (xD_plaq, fun _ _ => false) := by
          let ptX : Nat → Nat → Bool := fun a b => decide (a = x ∧ b = y)
          let d1 : Nat → Nat → Bool := fun i j => 1 ≤ x && decide (i = x - 1 ∧ j = y - 1)
          let d2 : Nat → Nat → Bool := fun i j => d1 i j || (1 ≤ x && decide (i = x - 1 ∧ j = y))
          let d3 : Nat → Nat → Bool := fun i j => d2 i j || (x < d && decide (i = x ∧ j = y - 1))
          let z2 : Nat → Nat → Bool := fun a b => s1IsZAnc d a b && decide (1 ≤ x ∧ a = x - 1 ∧ b = y)
          let z3 : Nat → Nat → Bool := fun a b =>
            xor (z2 a b) (s1IsZAnc d a b && decide (1 ≤ x ∧ a = x ∧ b = y - 1))
          have hstep0 : s1StepLayer d (s1BasisB1 (.xReset x y t) false) (s1BasisB2 (.xReset x y t) false) t 0
              (fun _ _ => false, fun _ _ => false, ptX) = (d1, fun _ _ => false, ptX) := by
            rw [s1StepLayer_noiseless_gen d t 0 _ _ _ _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)]
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · funext i j; dsimp only [d1, ptX]
              by_cases h : 1 ≤ x ∧ i = x - 1 ∧ j = y - 1
              · rcases h with ⟨hx1, hi, hj⟩; rw [hi, hj]
                have hij : x - 1 < d ∧ y - 1 < d := by omega
                have hp : (x - 1 + (y - 1)) % 2 = 1 ∧ y - 1 + 1 < d := by omega
                simp [hij, s1DataXNb, hp, hx1, (by omega : x - 1 + 1 = x), (by omega : y - 1 + 1 = y), (by omega : y < d)]
              · by_cases hij : i < d ∧ j < d
                · simp only [hij, ↓reduceIte, s1DataXNb]
                  by_cases hc : (i + j) % 2 = 1 ∧ j + 1 < d
                  · have hne : ¬ (i + 1 = x ∧ j + 1 = y) := by omega
                    by_cases hx1 : 1 ≤ x <;> simp [hc, h, hne, hx1] <;> omega
                  · by_cases hx1 : 1 ≤ x <;> simp [hc, h, hx1] <;> omega
                · by_cases hx1 : 1 ≤ x <;> simp [hij, h, hx1] <;> omega
            · funext a b
              by_cases hza : s1IsZAnc d a b = true
              · simp only [hza, ↓reduceIte]; cases s1ZNb d 0 a b <;> rfl
              · simp [hza]
            · funext a b; dsimp only [ptX]; by_cases hab : a = x ∧ b = y
              · rcases hab with ⟨rfl, rfl⟩; simp [hx]
              · simp [hab]
          have hstep1 : s1StepLayer d (s1BasisB1 (.xReset x y t) false) (s1BasisB2 (.xReset x y t) false) t 1
              (d1, fun _ _ => false, ptX) = (d2, z2, ptX) := by
            rw [s1StepLayer_noiseless_gen d t 1 _ _ _ _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)]
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · funext i j; dsimp only [d2, d1, ptX]
              by_cases h1 : 1 ≤ x ∧ i = x - 1 ∧ j = y
              · rcases h1 with ⟨hx1, hi, hj⟩; rw [hi, hj]
                have hij : x - 1 < d ∧ y < d := by omega
                have hp : (x - 1 + y) % 2 = 0 ∧ 1 ≤ y := by omega
                have h0 : ¬ (y = y - 1) := by omega
                simp [hx1, h0, hij, s1DataXNb, hp, (by omega : x - 1 + 1 = x)]
              · by_cases hij : i < d ∧ j < d
                · simp only [hij, ↓reduceIte, s1DataXNb]
                  by_cases hc : (i + j) % 2 = 0 ∧ 1 ≤ j
                  · have hne : ¬ (i + 1 = x ∧ j = y) := by omega
                    by_cases hx1 : 1 ≤ x <;> simp [hc, h1, hne, hx1] <;> omega
                  · by_cases hx1 : 1 ≤ x <;> simp [hc, h1, hx1] <;> omega
                · have h0 : ¬ (1 ≤ x ∧ i = x - 1 ∧ j = y - 1) := by omega
                  by_cases hx1 : 1 ≤ x <;> simp [hij, h0, h1, hx1] <;> omega
            · funext a b; dsimp only [z2, d1]
              by_cases hza : s1IsZAnc d a b = true
              · have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
                simp only [hza, ↓reduceIte, s1ZNb, Bool.true_and]
                by_cases hb1 : 1 ≤ b
                · simp only [hb1, ↓reduceIte, Bool.false_xor]
                  by_cases hx1 : 1 ≤ x
                  · have heq : (a = x - 1 ∧ b - 1 = y - 1) ↔ (a = x - 1 ∧ b = y) := by omega
                    simp [hx1, heq]
                  · simp [hx1]
                · have hne : ¬ (1 ≤ x ∧ a = x - 1 ∧ b = y) := by omega
                  simp [hb1, hne]
              · simp [hza]
            · funext a b; dsimp only [ptX]; by_cases hab : a = x ∧ b = y
              · rcases hab with ⟨rfl, rfl⟩; simp [hx]
              · simp [hab]
          have hstep2 : s1StepLayer d (s1BasisB1 (.xReset x y t) false) (s1BasisB2 (.xReset x y t) false) t 2
              (d2, z2, ptX) = (d3, z3, ptX) := by
            rw [s1StepLayer_noiseless_gen d t 2 _ _ _ _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)]
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · funext i j; dsimp only [d3, d2, d1, ptX]
              by_cases h2 : x < d ∧ i = x ∧ j = y - 1
              · rcases h2 with ⟨hxd, hi, hj⟩; rw [hi, hj]
                have hij : x < d ∧ y - 1 < d := by omega
                have hp : (x + (y - 1)) % 2 = 0 ∧ y - 1 + 1 < d := by omega
                have h0 : ¬ (1 ≤ x ∧ x = x - 1 ∧ y - 1 = y - 1) := by omega
                have h1 : ¬ (1 ≤ x ∧ x = x - 1 ∧ y - 1 = y) := by omega
                by_cases hx1 : 1 ≤ x <;> simp [hxd, h0, h1, hx1, hij, s1DataXNb, hp, (by omega : y - 1 + 1 = y), (by omega : y < d)] <;> omega
              · by_cases hij : i < d ∧ j < d
                · simp only [hij, ↓reduceIte, s1DataXNb]
                  by_cases hc : (i + j) % 2 = 0 ∧ j + 1 < d
                  · have hne : ¬ (i = x ∧ j + 1 = y) := by omega
                    by_cases hxd : x < d <;> simp [hc, h2, hne, hxd] <;> omega
                  · by_cases hxd : x < d <;> simp [hc, h2, hxd] <;> omega
                · have h0 : ¬ (1 ≤ x ∧ i = x - 1 ∧ j = y - 1) := by omega
                  have h1 : ¬ (1 ≤ x ∧ i = x - 1 ∧ j = y) := by omega
                  by_cases hx1 : 1 ≤ x <;> by_cases hxd : x < d <;> simp [hij, h0, h1, h2, hx1, hxd] <;> omega
            · funext a b; dsimp only [z3, z2, d2, d1]
              by_cases hza : s1IsZAnc d a b = true
              · have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
                simp only [hza, ↓reduceIte, s1ZNb, Bool.true_and]
                by_cases hbd : b < d
                · simp only [hbd, ↓reduceIte]
                  have hne2 : ¬ (1 ≤ x ∧ a - 1 = x - 1 ∧ b = y) := by omega
                  by_cases hx1 : 1 ≤ x
                  · have heq : (a - 1 = x - 1 ∧ b = y - 1) ↔ (a = x ∧ b = y - 1) := by omega
                    have hne2' : ¬ (a - 1 = x - 1 ∧ b = y) := by omega
                    simp [hx1, hne2', heq]
                  · simp [hx1]
                · have hne : ¬ (1 ≤ x ∧ a = x ∧ b = y - 1) := by omega
                  simp [hbd, hne]
              · simp [hza]
            · funext a b; dsimp only [ptX]; by_cases hab : a = x ∧ b = y
              · rcases hab with ⟨rfl, rfl⟩; simp [hx]
              · simp [hab]
          have hstep3 : s1StepLayer d (s1BasisB1 (.xReset x y t) false) (s1BasisB2 (.xReset x y t) false) t 3
              (d3, z3, ptX) = (xD_plaq, fun _ _ => false, ptX) := by
            rw [s1StepLayer_noiseless_gen d t 3 _ _ _ _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)]
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · funext i j; dsimp only [xD_plaq, d3, d2, d1, ptX]
              by_cases h3 : x < d ∧ i = x ∧ j = y
              · rcases h3 with ⟨hxd, hi, hj⟩; rw [hi, hj]
                have hij : x < d ∧ y < d := by omega
                have hp : (x + y) % 2 = 1 ∧ 1 ≤ y := by omega
                have h0 : ¬ (1 ≤ x ∧ x = x - 1 ∧ y = y - 1) := by omega
                have h1 : ¬ (1 ≤ x ∧ x = x - 1 ∧ y = y) := by omega
                have h2 : ¬ (y = y - 1) := by omega
                by_cases hx1 : 1 ≤ x <;> simp [hxd, h0, h1, h2, hx1, hij, s1DataXNb, hp] <;> omega
              · by_cases hij : i < d ∧ j < d
                · simp only [hij, ↓reduceIte, s1DataXNb]
                  by_cases hc : (i + j) % 2 = 1 ∧ 1 ≤ j
                  · have hne : ¬ (i = x ∧ j = y) := by omega
                    by_cases hxd : x < d <;> simp [hc, h3, hne, hxd] <;> omega
                  · by_cases hxd : x < d <;> simp [hc, h3, hxd] <;> omega
                · have h0 : ¬ (1 ≤ x ∧ i = x - 1 ∧ j = y - 1) := by omega
                  have h1 : ¬ (1 ≤ x ∧ i = x - 1 ∧ j = y) := by omega
                  have h2 : ¬ (x < d ∧ i = x ∧ j = y - 1) := by omega
                  by_cases hx1 : 1 ≤ x <;> by_cases hxd : x < d <;> simp [hij, h0, h1, h2, h3, hx1, hxd] <;> omega
            · funext a b; dsimp only [z3, z2, d3, d2, d1]
              by_cases hza : s1IsZAnc d a b = true
              · have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
                simp only [hza, ↓reduceIte, s1ZNb, Bool.true_and]
                by_cases hbd : b < d
                · simp only [hbd, ↓reduceIte]
                  have hne0 : ¬ (1 ≤ x ∧ a = x - 1 ∧ b = y - 1) := by omega
                  by_cases hA : 1 ≤ x ∧ a = x - 1 ∧ b = y
                  · have hneC : ¬ (a = x ∧ b = y - 1) := by omega
                    by_cases hxd : x < d <;> simp [hA, hne0, hneC, hxd] <;> omega
                  · by_cases hC : 1 ≤ x ∧ a = x ∧ b = y - 1
                    · have hxd : x < d := by omega
                      have hneA' : ¬ (a = x - 1 ∧ b = y) := by omega
                      simp [hA, hC, hxd, hne0, hneA'] <;> omega
                    · by_cases h1 : a = x - 1 ∧ b = y <;> by_cases h2 : a = x ∧ b = y - 1 <;>
                      by_cases hx1 : 1 ≤ x <;> by_cases hxd : x < d <;> simp [h1, h2, hA, hC, hne0, hx1, hxd] <;> omega
                · have hneA : ¬ (1 ≤ x ∧ a = x - 1 ∧ b = y) := by omega
                  have hneC : ¬ (1 ≤ x ∧ a = x ∧ b = y - 1) := by omega
                  simp [hbd, hneA, hneC]
              · simp [hza]
            · funext a b; dsimp only [ptX]; by_cases hab : a = x ∧ b = y
              · rcases hab with ⟨rfl, rfl⟩; simp [hx]
              · simp [hab]
          rw [s1RunRound_unfold]; dsimp only
          have h0 : (fun i j => if i < d ∧ j < d then xor false (s1BasisB1 (.xReset x y t) false (.dataResetIdle i j t)) else false) =
              fun _ _ => false := by funext i j; simp only [s1BasisB1]; split <;> rfl
          have hZ0 : (fun a b => if s1IsZAnc d a b then s1BasisB1 (.xReset x y t) false (.zReset a b t) else false) =
              fun _ _ => false := by funext a b; simp only [s1BasisB1]; split <;> rfl
          have hX0 : (fun a b => if s1IsXAnc d a b then s1BasisB1 (.xReset x y t) false (.xReset a b t) else false) =
              ptX := by
            funext a b; dsimp only [ptX]
            by_cases hab : a = x ∧ b = y
            · rcases hab with ⟨rfl, rfl⟩; simp [hx, s1BasisB1]
            · have hne : (S1LocTag.xReset a b t == S1LocTag.xReset x y t) = false := by
                apply beq_false_of_ne; intro h; injection h with h1 h2 _; exact hab ⟨h1, h2⟩
              simp [hab, hne, s1BasisB1]
          rw [h0, hZ0, hX0, hstep0, hstep1, hstep2, hstep3]
          refine Prod.ext (by
            funext a b; dsimp only
            by_cases h : a < d ∧ b < d
            · rw [if_pos h]; exact Bool.xor_false _
            · rw [if_neg h]; symm; simp [xD_plaq]; omega) ?_
          funext a b; simp only [s1BasisB1]; split <;> rfl
        have hcomm : ∀ a b, s1IsZAnc d a b = true → s1ZStabData d xD_plaq a b = false := by
          intro a b hza
          simp only [s1IsZAnc, decide_eq_true_eq] at hza
          unfold s1ZStabData
          have hval : ∀ p q, xD_plaq p q =
              ((1 ≤ x && decide (p = x - 1 ∧ q = y - 1)) ||
               (1 ≤ x && decide (p = x - 1 ∧ q = y)) ||
               (x < d && decide (p = x ∧ q = y - 1)) ||
               (x < d && decide (p = x ∧ q = y))) := fun _ _ => rfl
          have heval : ∀ p q,
              (p = x - 1 ∧ 1 ≤ x ∧ (q = y - 1 ∨ q = y) → xD_plaq p q = true) ∧
              (p = x ∧ x < d ∧ (q = y - 1 ∨ q = y) → xD_plaq p q = true) ∧
              (¬ (1 ≤ x ∧ p = x - 1 ∧ (q = y - 1 ∨ q = y)) ∧ ¬ (x < d ∧ p = x ∧ (q = y - 1 ∨ q = y)) → xD_plaq p q = false) := by
            intro p q; rw [hval]
            refine ⟨?_, ?_, ?_⟩
            · rintro ⟨rfl, hx1, rfl | rfl⟩ <;> simp [hx1]
            · rintro ⟨rfl, hxd, rfl | rfl⟩ <;> simp [hxd]
            · rintro ⟨h1, h2⟩
              have c1 : (1 ≤ x && decide (p = x - 1 ∧ q = y - 1)) = false := by
                by_cases h : 1 ≤ x ∧ p = x - 1 ∧ q = y - 1; · exact absurd ⟨h.1, h.2.1, Or.inl h.2.2⟩ h1
                · by_cases hx1 : 1 ≤ x <;> simp [hx1] <;> omega
              have c2 : (1 ≤ x && decide (p = x - 1 ∧ q = y)) = false := by
                by_cases h : 1 ≤ x ∧ p = x - 1 ∧ q = y; · exact absurd ⟨h.1, h.2.1, Or.inr h.2.2⟩ h1
                · by_cases hx1 : 1 ≤ x <;> simp [hx1] <;> omega
              have c3 : (x < d && decide (p = x ∧ q = y - 1)) = false := by
                by_cases h : x < d ∧ p = x ∧ q = y - 1; · exact absurd ⟨h.1, h.2.1, Or.inl h.2.2⟩ h2
                · by_cases hxd : x < d <;> simp [hxd] <;> omega
              have c4 : (x < d && decide (p = x ∧ q = y)) = false := by
                by_cases h : x < d ∧ p = x ∧ q = y; · exact absurd ⟨h.1, h.2.1, Or.inr h.2.2⟩ h2
                · by_cases hxd : x < d <;> simp [hxd] <;> omega
              rw [c1, c2, c3, c4]; rfl
          by_cases hA : a = x - 1 ∧ b = y
          · rw [hA.1, hA.2]
            have hx1 : 1 ≤ x := by omega
            rw [(heval (x - 1 - 1) (y - 1)).2.2 (by omega), (heval (x - 1) (y - 1)).1 (by omega),
                (heval (x - 1 - 1) y).2.2 (by omega), (heval (x - 1) y).1 (by omega)]
            simp [hx'.2.1, hx'.2.2.1]
          · by_cases hB : a = x + 1 ∧ b = y
            · rw [hB.1, hB.2]
              have hxd : x < d := by omega
              have hx1 : x + 1 - 1 = x := by omega
              rw [hx1, (heval x (y - 1)).2.1 (by omega), (heval (x + 1) (y - 1)).2.2 (by omega),
                  (heval x y).2.1 (by omega), (heval (x + 1) y).2.2 (by omega)]
              simp [hx'.2.1, hx'.2.2.1]
            · by_cases hC : a = x ∧ b = y - 1
              · rcases hC with ⟨ha, hb⟩; rw [ha, hb]
                have hx1 : 1 ≤ x := by omega
                have hxd : x < d := by omega
                by_cases hy1 : 1 ≤ y - 1
                · rw [(heval (x - 1) (y - 1 - 1)).2.2 (by omega), (heval x (y - 1 - 1)).2.2 (by omega),
                      (heval (x - 1) (y - 1)).1 (by omega), (heval x (y - 1)).2.1 (by omega)]
                  simp [hx1, hxd, (by omega : y - 1 < d)]
                · rw [(heval (x - 1) (y - 1)).1 (by omega), (heval x (y - 1)).2.1 (by omega)]
                  simp [hy1, hx1, hxd, (by omega : y - 1 < d)]
              · by_cases hD : a = x ∧ b = y + 1
                · rcases hD with ⟨ha, hb⟩; rw [ha, hb]
                  have hx1 : 1 ≤ x := by omega
                  have hxd : x < d := by omega
                  have hy1 : y + 1 - 1 = y := by omega
                  rw [hy1, (heval (x - 1) y).1 (by omega), (heval x y).2.1 (by omega),
                      (heval (x - 1) (y + 1)).2.2 (by omega), (heval x (y + 1)).2.2 (by omega)]
                  simp [hx1, hxd, (by omega : 1 ≤ y + 1)]
                · rw [(heval (a - 1) (b - 1)).2.2 (by omega), (heval a (b - 1)).2.2 (by omega),
                      (heval (a - 1) b).2.2 (by omega), (heval a b).2.2 (by omega)]
                  simp
        have hiso := hround_isolated t htd (s1BasisB1 (.xReset x y t) false) (s1BasisB2 (.xReset x y t) false)
          (by intros; rfl) (by intros; rfl)
          (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
              simp [s1BasisB1, s1BasisB2, ht'])
          (by rw [hrr]; intro i j hij; dsimp only [xD_plaq]
              by_cases c0 : 1 ≤ x ∧ i = x - 1 ∧ j = y - 1; · omega
              by_cases c1 : 1 ≤ x ∧ i = x - 1 ∧ j = y; · omega
              by_cases c2 : x < d ∧ i = x ∧ j = y - 1; · omega
              by_cases c3 : x < d ∧ i = x ∧ j = y; · omega
              by_cases hx1 : 1 ≤ x <;> by_cases hxd : x < d <;> simp [c0, c1, c2, c3, hx1, hxd] <;> omega)
        rw [hrr] at hiso
        have hpk : s1PortEdgeKey d (.xReset x y t) false = none := rfl
        constructor
        · intro v; rw [hiso.1 v, hpk]; simp only [s1KeySyndrome]
          by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
          · simp [hzv, hcomm _ _ hzv]
          · simp [hzv]
        · rw [hiso.2, hpk]; simp only [s1KeyB1Parity]
          have hcol0 : ∀ j, xD_plaq 0 j = ((x == 0 || x == 1) && (j == y - 1 || j == y)) := by
            intro j; dsimp only [xD_plaq]
            by_cases hx0 : x = 0
            · subst hx0; simp [(by omega : 0 < d)]; by_cases h1 : j = y - 1 <;> by_cases h2 : j = y <;> simp [h1, h2]
            · by_cases hx1 : x = 1
              · subst hx1; by_cases h1 : j = y - 1 <;> by_cases h2 : j = y <;> simp [h1, h2]
              · have hb0 : (x == 0) = false := beq_false_of_ne hx0
                have hb1 : (x == 1) = false := beq_false_of_ne hx1
                by_cases h1 : 1 ≤ x <;> by_cases h2 : x < d <;>
                simp [hb0, hb1, h1, h2] <;> omega
          have hfold2 : ∀ (l : List Nat) (init : Bool), l.Nodup →
              l.foldl (fun acc j => xor acc (xD_plaq 0 j)) init =
              if (x == 0 || x == 1) then
                xor init (xor (decide (y - 1 ∈ l)) (decide (y ∈ l)))
              else init := by
            intro l; induction l with
            | nil => intro init _; simp
            | cons a r ih =>
                intro init hnd
                rw [List.nodup_cons] at hnd
                rw [List.foldl_cons, ih _ hnd.2, hcol0 a]
                by_cases hx01 : (x == 0 || x == 1) = true
                · simp only [hx01, ↓reduceIte, Bool.true_and]
                  by_cases h1 : a = y - 1
                  · subst h1
                    have hne : y - 1 ≠ y := by omega
                    have hne' : ¬ (y = y - 1) := by omega
                    simp [hne, hne', hnd.1, List.mem_cons]
                  · by_cases h2 : a = y
                    · rw [h2] at hnd; rw [h2]
                      have hne : y - 1 ≠ y := by omega
                      have hne' : ¬ (y = y - 1) := by omega
                      simp [hnd.1, List.mem_cons, hne, hne']
                    · simp [beq_false_of_ne h1, beq_false_of_ne h2, List.mem_cons, Ne.symm h1, Ne.symm h2]
                · simp [hx01]
          rw [hfold2 (List.range d) false List.nodup_range]
          have hm1 : y - 1 ∈ List.range d := by rw [List.mem_range]; omega
          have hm2 : y ∈ List.range d := by rw [List.mem_range]; omega
          simp [hm1, hm2]
      · have hsuf := s1RunRounds_zero_prefix d (s1BasisB1 (.xReset x y t) true) (s1BasisB2 (.xReset x y t) true) d
          (by intros; rfl) (by intro t' _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl)
        have hzero : s1SimBits d (s1BasisB1 (.xReset x y t) true) (s1BasisB2 (.xReset x y t) true) =
            { mZ := fun _ _ _ => false, mData := fun _ _ => false } := by
          unfold s1SimBits; rw [hsuf]; simp [s1BasisB1]
        rw [hzero]; simp [s1PortEdgeKey, s1KeySyndrome, s1KeyB1Parity, s1PhysDetZOf, s1ZStabData, s1PhysLogicalZOf]
        have hfold0 : ∀ l : List Nat, l.foldl (fun acc (_ : Nat) => acc) false = false := by
          intro l; induction l with | nil => rfl | cons _ t ih => exact ih
        exact hfold0 (List.range d)
  | xLayerIdle l x y t =>
      cases port
      · simp only [s1LocValid, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hval
        obtain ⟨⟨⟨hl4, htd⟩, hx⟩, hnone⟩ := hval
        have hx' := hx; simp only [s1IsXAnc, decide_eq_true_eq] at hx'
        have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
        have hx_bdy : (l = 0 ∨ l = 1) ∧ x = 0 ∨ (l = 2 ∨ l = 3) ∧ x = d := by
          unfold s1XNb at hnone; simp only [hx, ↓reduceIte] at hnone
          rcases hl with rfl | rfl | rfl | rfl
          · by_cases h : 1 ≤ x
            · simp [h] at hnone
            · left; exact ⟨Or.inl rfl, by omega⟩
          · by_cases h : 1 ≤ x
            · simp [h] at hnone
            · left; exact ⟨Or.inr rfl, by omega⟩
          · by_cases h : x < d
            · simp [h] at hnone
            · right; exact ⟨Or.inl rfl, by omega⟩
          · by_cases h : x < d
            · simp [h] at hnone
            · right; exact ⟨Or.inr rfl, by omega⟩
        rcases hx_bdy with ⟨hl01, hx0⟩ | ⟨hl23, hxd⟩
        · subst hx0
          let xD_dig : Nat → Nat → Bool := fun i j =>
            decide (i = 0 ∧ (j = y - 1 ∨ j = y))
          have hrr : s1RunRound d (s1BasisB1 (.xLayerIdle l 0 y t) false) (s1BasisB2 (.xLayerIdle l 0 y t) false) t (fun _ _ => false) =
              (xD_dig, fun _ _ => false) := by
            let ptX : Nat → Nat → Bool := fun a b => decide (a = 0 ∧ b = y)
            let d2 : Nat → Nat → Bool := fun i j => decide (i = 0 ∧ j = y - 1)
            have hstep_inj : s1StepLayer d (s1BasisB1 (.xLayerIdle l 0 y t) false) (s1BasisB2 (.xLayerIdle l 0 y t) false) t l
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) = (fun _ _ => false, fun _ _ => false, ptX) := by
              unfold s1StepLayer; dsimp only
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · funext i j
                by_cases h : i < d ∧ j < d
                · simp only [h, ↓reduceIte]; cases s1DataXNb d l i j <;> cases s1DataZNb d l i j <;> rfl
                · simp [h]
              · funext a b
                by_cases hza : s1IsZAnc d a b = true
                · simp only [hza, ↓reduceIte]; cases s1ZNb d l a b <;> rfl
                · simp [hza]
              · funext a b; dsimp only [ptX]; by_cases hab : a = 0 ∧ b = y
                · rcases hab with ⟨rfl, rfl⟩; simp [hx, hnone, s1BasisB1]
                · have hne : (S1LocTag.xLayerIdle l a b t == S1LocTag.xLayerIdle l 0 y t) = false := by
                    apply beq_false_of_ne; intro h; injection h with _ h1 h2 _; exact hab ⟨h1, h2⟩
                  by_cases hxa : s1IsXAnc d a b = true
                  · simp only [hxa, ↓reduceIte, hab, decide_false, s1BasisB1, Bool.not_false, Bool.true_and]
                    cases s1XNb d l a b
                    · simp [hne]
                    · rfl
                  · simp [hxa, hab]
            have hstep0_z : l ≠ 0 → s1StepLayer d (s1BasisB1 (.xLayerIdle l 0 y t) false) (s1BasisB2 (.xLayerIdle l 0 y t) false) t 0
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) = (fun _ _ => false, fun _ _ => false, fun _ _ => false) := fun hne =>
              s1StepLayer_noiseless_zero d t 0 _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]; apply beq_false_of_ne; intro h; injection h with h1; exact hne h1.symm)
            have hstep1_pt : l ≠ 1 → s1StepLayer d (s1BasisB1 (.xLayerIdle l 0 y t) false) (s1BasisB2 (.xLayerIdle l 0 y t) false) t 1
                (fun _ _ => false, fun _ _ => false, ptX) = (fun _ _ => false, fun _ _ => false, ptX) := by
              intro hne
              rw [s1StepLayer_noiseless_gen d t 1 _ _ _ _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]; apply beq_false_of_ne; intro h; injection h with h1; exact hne h1.symm)]
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · funext i j; dsimp only [ptX]; by_cases hij : i < d ∧ j < d
                · simp only [hij, ↓reduceIte, s1DataXNb]
                  by_cases hc : (i + j) % 2 = 0 ∧ 1 ≤ j
                  · simp [hc, (by omega : ¬ (i + 1 = 0 ∧ j = y))]
                  · simp [hc]
                · simp [hij]
              · funext a b
                by_cases hza : s1IsZAnc d a b = true
                · simp only [hza, ↓reduceIte]; cases s1ZNb d 1 a b <;> rfl
                · simp [hza]
              · funext a b; dsimp only [ptX]; by_cases hab : a = 0 ∧ b = y
                · rcases hab with ⟨rfl, rfl⟩; simp [hx]
                · simp [hab]
            have hstep2 : s1StepLayer d (s1BasisB1 (.xLayerIdle l 0 y t) false) (s1BasisB2 (.xLayerIdle l 0 y t) false) t 2
                (fun _ _ => false, fun _ _ => false, ptX) = (d2, fun _ _ => false, ptX) := by
              rw [s1StepLayer_noiseless_gen d t 2 _ _ _ _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]; apply beq_false_of_ne; intro h; injection h with h1; rcases hl01 with rfl | rfl <;> omega)]
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · funext i j; dsimp only [d2, ptX]; by_cases h : i = 0 ∧ j = y - 1
                · rcases h with ⟨hi, hj⟩; rw [hi, hj]
                  simp [s1DataXNb, (by omega : 0 < d), (by omega : y - 1 < d), (by omega : y < d), (by omega : (y - 1) % 2 = 0), (by omega : y - 1 + 1 < d), (by omega : y - 1 + 1 = y)]
                · by_cases hij : i < d ∧ j < d
                  · simp only [hij, ↓reduceIte, s1DataXNb]
                    by_cases hc : (i + j) % 2 = 0 ∧ j + 1 < d
                    · simp [hc, h]; omega
                    · simp [hc, h]
                  · simp [hij, h]
              · funext a b
                by_cases hza : s1IsZAnc d a b = true
                · simp only [hza, ↓reduceIte]; cases s1ZNb d 2 a b <;> rfl
                · simp [hza]
              · funext a b; dsimp only [ptX]; by_cases hab : a = 0 ∧ b = y
                · rcases hab with ⟨rfl, rfl⟩; simp [hx]
                · simp [hab]
            have hstep3 : s1StepLayer d (s1BasisB1 (.xLayerIdle l 0 y t) false) (s1BasisB2 (.xLayerIdle l 0 y t) false) t 3
                (d2, fun _ _ => false, ptX) = (xD_dig, fun _ _ => false, ptX) := by
              rw [s1StepLayer_noiseless_gen d t 3 _ _ _ _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]; apply beq_false_of_ne; intro h; injection h with h1; rcases hl01 with rfl | rfl <;> omega)]
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · funext i j; dsimp only [xD_dig, d2, ptX]; by_cases h3 : i = 0 ∧ j = y
                · rcases h3 with ⟨hi, hj⟩; rw [hi, hj]
                  simp [s1DataXNb, (by omega : 0 < d), hx'.2.1, hx'.2.2.1, hx'.2.2.2, (by omega : y % 2 = 1)]; omega
                · by_cases hij : i < d ∧ j < d
                  · simp only [hij, ↓reduceIte, s1DataXNb]; by_cases hc : (i + j) % 2 = 1 ∧ 1 ≤ j
                    · by_cases h2 : i = 0 ∧ j = y - 1 <;> simp [and_or_left, hc, h2, h3] <;> omega
                    · simp only [hc, ↓reduceIte, Bool.xor_false]
                      by_cases h2 : i = 0 ∧ j = y - 1 <;> simp [and_or_left, h2, h3]
                  · have hne : ¬ (i = 0 ∧ (j = y - 1 ∨ j = y)) := by
                      rintro ⟨rfl, rfl | rfl⟩ <;> exact hij ⟨by omega, by omega⟩
                    have h2 : ¬ (i = 0 ∧ j = y - 1) := by
                      rintro ⟨rfl, rfl⟩; exact hij ⟨by omega, by omega⟩
                    simp [hij, h2, h3, hne]
              · funext a b; dsimp only [d2]; by_cases hza : s1IsZAnc d a b = true
                · have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
                  simp only [hza, ↓reduceIte, s1ZNb]; by_cases hbd : b < d <;> simp [hbd] <;> omega
                · simp [hza]
              · funext a b; dsimp only [ptX]; by_cases hab : a = 0 ∧ b = y
                · rcases hab with ⟨rfl, rfl⟩; simp [hx]
                · simp [hab]
            rw [s1RunRound_unfold]; dsimp only
            have hi0 : (fun i j => if i < d ∧ j < d then xor false (s1BasisB1 (.xLayerIdle l 0 y t) false (.dataResetIdle i j t)) else false) =
                fun _ _ => false := by funext i j; simp only [s1BasisB1]; split <;> (try split) <;> rfl
            have hz0 : (fun a b => if s1IsZAnc d a b then s1BasisB1 (.xLayerIdle l 0 y t) false (.zReset a b t) else false) =
                fun _ _ => false := by funext a b; simp only [s1BasisB1]; split <;> rfl
            have hx0 : (fun a b => if s1IsXAnc d a b then s1BasisB1 (.xLayerIdle l 0 y t) false (.xReset a b t) else false) =
                fun _ _ => false := by funext a b; simp only [s1BasisB1]; split <;> rfl
            rw [hi0, hz0, hx0]
            rcases hl01 with rfl | rfl
            · rw [hstep_inj, hstep1_pt (by omega), hstep2, hstep3]
              refine Prod.ext (by
                funext a b; dsimp only
                by_cases h : a < d ∧ b < d
                · rw [if_pos h]; exact Bool.xor_false _
                · rw [if_neg h]; symm; simp [xD_dig]; omega) ?_; funext a b; simp only [s1BasisB1]; split <;> rfl
            · rw [hstep0_z (by omega), hstep_inj, hstep2, hstep3]
              refine Prod.ext (by
                funext a b; dsimp only
                by_cases h : a < d ∧ b < d
                · rw [if_pos h]; exact Bool.xor_false _
                · rw [if_neg h]; symm; simp [xD_dig]; omega) ?_; funext a b; simp only [s1BasisB1]; split <;> rfl
          have hcomm : ∀ a b, s1IsZAnc d a b = true → s1ZStabData d xD_dig a b = false := by
            intro a b hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza
            unfold s1ZStabData; dsimp only [xD_dig]
            by_cases ha1 : a = 1
            · subst ha1
              by_cases hby : b = y
              · subst hby; simp [hx'.2.1, hx'.2.2.1, hx'.2.2.2]
              · have h1 : ¬ (b - 1 = y - 1 ∨ b - 1 = y) := by omega
                have h2 : ¬ (b = y - 1 ∨ b = y) := by omega
                simp [h1, h2]
            · have h1 : a - 1 ≠ 0 := by omega
              have h2 : a ≠ 0 := by omega
              simp [h1, h2]
          have hiso := hround_isolated t htd (s1BasisB1 (.xLayerIdle l 0 y t) false) (s1BasisB2 (.xLayerIdle l 0 y t) false)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro i j hij; dsimp only [xD_dig]
                have h : ¬ (i = 0 ∧ (j = y - 1 ∨ j = y)) := by
                  rintro ⟨rfl, rfl | rfl⟩ <;> exact hij ⟨by omega, by omega⟩
                simp [h])
          rw [hrr] at hiso
          have hpk : s1PortEdgeKey d (.xLayerIdle l 0 y t) false = none := rfl
          constructor
          · intro v; rw [hiso.1 v, hpk]; simp only [s1KeySyndrome]
            by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · simp [hzv, hcomm _ _ hzv]
            · simp [hzv]
          · rw [hiso.2, hpk]; simp only [s1KeyB1Parity]
            have hfold2 : ∀ (ls : List Nat) (init : Bool), ls.Nodup →
                ls.foldl (fun acc j => xor acc (xD_dig 0 j)) init =
                xor init (xor (decide (y - 1 ∈ ls)) (decide (y ∈ ls))) := by
              intro ls; induction ls with
              | nil => intro init _; simp
              | cons a r ih =>
                  intro init hnd; rw [List.nodup_cons] at hnd
                  rw [List.foldl_cons, ih _ hnd.2]
                  dsimp only [xD_dig]
                  by_cases h1 : a = y - 1
                  · subst h1
                    have hne : y - 1 ≠ y := by omega
                    have hne' : ¬ (y = y - 1) := by omega
                    simp [hne, hne', hnd.1, List.mem_cons]
                  · by_cases h2 : a = y
                    · rw [h2] at hnd; rw [h2]
                      have hne : y - 1 ≠ y := by omega
                      have hne' : ¬ (y = y - 1) := by omega
                      simp [hnd.1, List.mem_cons, hne, hne']
                    · simp [h1, h2, List.mem_cons, Ne.symm h1, Ne.symm h2]
            rw [hfold2 (List.range d) false List.nodup_range]
            have hm1 : y - 1 ∈ List.range d := by rw [List.mem_range]; omega
            have hm2 : y ∈ List.range d := by rw [List.mem_range]; omega
            simp [hm1, hm2]
        · subst x
          have hrr : s1RunRound d (s1BasisB1 (.xLayerIdle l d y t) false) (s1BasisB2 (.xLayerIdle l d y t) false) t (fun _ _ => false) =
              (fun _ _ => false, fun _ _ => false) := by
            let ptX : Nat → Nat → Bool := fun a b => decide (a = d ∧ b = y)
            have hstep_inj : s1StepLayer d (s1BasisB1 (.xLayerIdle l d y t) false) (s1BasisB2 (.xLayerIdle l d y t) false) t l
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) = (fun _ _ => false, fun _ _ => false, ptX) := by
              unfold s1StepLayer; dsimp only
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · funext i j
                by_cases h : i < d ∧ j < d
                · simp only [h, ↓reduceIte]; cases s1DataXNb d l i j <;> cases s1DataZNb d l i j <;> rfl
                · simp [h]
              · funext a b
                by_cases hza : s1IsZAnc d a b = true
                · simp only [hza, ↓reduceIte]; cases s1ZNb d l a b <;> rfl
                · simp [hza]
              · funext a b; dsimp only [ptX]; by_cases hab : a = d ∧ b = y
                · rw [hab.1, hab.2]; simp [hx, hnone, s1BasisB1]
                · have hne : (S1LocTag.xLayerIdle l a b t == S1LocTag.xLayerIdle l d y t) = false := by
                    apply beq_false_of_ne; intro h; injection h with _ h1 h2 _; exact hab ⟨h1, h2⟩
                  by_cases hxa : s1IsXAnc d a b = true
                  · simp only [hxa, ↓reduceIte, hab, decide_false, s1BasisB1, Bool.not_false, Bool.true_and]
                    cases s1XNb d l a b
                    · simp [hne]
                    · rfl
                  · simp [hxa, hab]
            have hstep_z : ∀ k, k ≠ l → s1StepLayer d (s1BasisB1 (.xLayerIdle l d y t) false) (s1BasisB2 (.xLayerIdle l d y t) false) t k
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) = (fun _ _ => false, fun _ _ => false, fun _ _ => false) := fun k hne =>
              s1StepLayer_noiseless_zero d t k _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]; apply beq_false_of_ne; intro h; injection h with h1; exact hne h1)
            have hstep3_pt : l ≠ 3 → s1StepLayer d (s1BasisB1 (.xLayerIdle l d y t) false) (s1BasisB2 (.xLayerIdle l d y t) false) t 3
                (fun _ _ => false, fun _ _ => false, ptX) = (fun _ _ => false, fun _ _ => false, ptX) := by
              intro hne
              rw [s1StepLayer_noiseless_gen d t 3 _ _ _ _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]; apply beq_false_of_ne; intro h; injection h with h1; exact hne h1.symm)]
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · funext i j; dsimp only [ptX]; by_cases hij : i < d ∧ j < d
                · simp only [hij, ↓reduceIte, s1DataXNb]
                  by_cases hc : (i + j) % 2 = 1 ∧ 1 ≤ j
                  · have hne : i ≠ d := by omega
                    simp [hc, hne]
                  · simp [hc]
                · simp [hij]
              · funext a b
                by_cases hza : s1IsZAnc d a b = true
                · simp only [hza, ↓reduceIte]; cases s1ZNb d 3 a b <;> rfl
                · simp [hza]
              · funext a b; dsimp only [ptX]; by_cases hab : a = d ∧ b = y
                · rcases hab with ⟨rfl, rfl⟩; simp [hx]
                · simp [hab]
            rw [s1RunRound_unfold]; dsimp only
            have hi0 : (fun i j => if i < d ∧ j < d then xor false (s1BasisB1 (.xLayerIdle l d y t) false (.dataResetIdle i j t)) else false) =
                fun _ _ => false := by funext i j; simp only [s1BasisB1]; split <;> (try split) <;> rfl
            have hz0 : (fun a b => if s1IsZAnc d a b then s1BasisB1 (.xLayerIdle l d y t) false (.zReset a b t) else false) =
                fun _ _ => false := by funext a b; simp only [s1BasisB1]; split <;> rfl
            have hx0 : (fun a b => if s1IsXAnc d a b then s1BasisB1 (.xLayerIdle l d y t) false (.xReset a b t) else false) =
                fun _ _ => false := by funext a b; simp only [s1BasisB1]; split <;> rfl
            rw [hi0, hz0, hx0]
            rcases hl23 with rfl | rfl
            · rw [hstep_z 0 (by omega), hstep_z 1 (by omega), hstep_inj, hstep3_pt (by omega)]
              refine Prod.ext (by funext a b; simp [s1BasisB1]) ?_; funext a b; simp only [s1BasisB1]; split <;> rfl
            · rw [hstep_z 0 (by omega), hstep_z 1 (by omega), hstep_z 2 (by omega), hstep_inj]
              refine Prod.ext (by funext a b; simp [s1BasisB1]) ?_; funext a b; simp only [s1BasisB1]; split <;> rfl
          have hiso := hround_isolated t htd (s1BasisB1 (.xLayerIdle l d y t) false) (s1BasisB2 (.xLayerIdle l d y t) false)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intros; rfl)
          rw [hrr] at hiso
          have hpk : s1PortEdgeKey d (.xLayerIdle l d y t) false = none := rfl
          constructor
          · intro v; rw [hiso.1 v, hpk]; simp only [s1KeySyndrome]; simp [s1ZStabData]
          · rw [hiso.2, hpk]; simp only [s1KeyB1Parity]
            have hfold0 : ∀ ls : List Nat, ls.foldl (fun acc (_ : Nat) => xor acc false) false = false := by
              intro ls; induction ls with | nil => rfl | cons _ r ih => rw [List.foldl_cons, Bool.xor_false]; exact ih
            exact hfold0 (List.range d)
      · have hsuf := s1RunRounds_zero_prefix d (s1BasisB1 (.xLayerIdle l x y t) true) (s1BasisB2 (.xLayerIdle l x y t) true) d
          (by intros; rfl) (by intro t' _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl)
        have hzero : s1SimBits d (s1BasisB1 (.xLayerIdle l x y t) true) (s1BasisB2 (.xLayerIdle l x y t) true) =
            { mZ := fun _ _ _ => false, mData := fun _ _ => false } := by
          unfold s1SimBits; rw [hsuf]; simp [s1BasisB1]
        rw [hzero]; simp [s1PortEdgeKey, s1KeySyndrome, s1KeyB1Parity, s1PhysDetZOf, s1ZStabData, s1PhysLogicalZOf]
        have hfold0 : ∀ ls : List Nat, ls.foldl (fun acc (_ : Nat) => acc) false = false := by
          intro ls; induction ls with | nil => rfl | cons _ r ih => simp only [List.foldl_cons]; exact ih
        exact hfold0 (List.range d)
  | zCnot l x y t =>
      simp only [s1LocValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨⟨hl4, htd⟩, hnb⟩ := hval
      have hz : s1IsZAnc d x y = true := by unfold s1ZNb at hnb; split at hnb <;> simp_all
      have hz' := hz; simp only [s1IsZAnc, decide_eq_true_eq] at hz'
      have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      cases port
      · -- port = false: control data qubit fault after layer l
        rcases hl with rfl | rfl | rfl | rfl
        · -- l = 0: D(x-1, y-1) (even) after localList0 → hits Z(x-1, y-1) at localList3 (t) and Z(x, y) at t+1 → k = 3 at (x-1, y-1, t)
          have hy1 : 1 ≤ y := by unfold s1ZNb at hnb; simp only [hz, ↓reduceIte] at hnb; split at hnb <;> simp_all
          have hrr : s1RunRound d (s1BasisB1 (.zCnot 0 x y t) false) (s1BasisB2 (.zCnot 0 x y t) false) t (fun _ _ => false) =
              (fun i j => decide (i = x - 1 ∧ j = y - 1),
               fun a b => if s1IsZAnc d a b then decide (a = x - 1 ∧ b = y - 1) else false) := by
            have hstep0 : s1StepLayer d (s1BasisB1 (.zCnot 0 x y t) false) (s1BasisB2 (.zCnot 0 x y t) false) t 0
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
                (fun i j => decide (i = x - 1 ∧ j = y - 1), fun _ _ => false, fun _ _ => false) :=
              s1StepLayer_zCnot_ctrl d t 0 x y (x - 1) (y - 1) (by omega) (by omega)
                (by simp [s1DataZNb, (by omega : x - 1 < d), (by omega : y - 1 < d),
                          (by omega : (x - 1 + (y - 1)) % 2 = 0), (by omega : x - 1 + 1 = x),
                          hz'.2.1, (by omega : y - 1 + 1 = y)])
                (by intro i j hi hj hdz; simp only [s1DataZNb, hi, hj, and_self, ↓reduceIte] at hdz; split at hdz
                    · injection hdz with hp; injection hp with h1 h2; omega
                    · contradiction)
            rw [s1RunRound_single_data_after d t 0 (x - 1) (y - 1) _ _ (by omega) (by omega) (by omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro l' hne; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]
                      apply beq_false_of_ne; intro h; injection h; omega
                    all_goals intros; rfl)
                hstep0]
            refine Prod.ext rfl ?_
            funext a b
            by_cases hza : s1IsZAnc d a b = true
            · simp only [hza, ↓reduceIte, (by omega : 0 < 1), (by omega : 0 < 2), (by omega : 0 < 3)]
              have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
              unfold s1ZNb; simp only [hza, ↓reduceIte]
              by_cases hb1 : 1 ≤ b <;> by_cases hbd : b < d <;>
              simp only [hb1, hbd, ↓reduceIte, Bool.xor_false, Bool.false_xor]
              · have h1 : ¬ (a = x - 1 ∧ b - 1 = y - 1) := by omega
                have h2 : ¬ (a - 1 = x - 1 ∧ b = y - 1) := by omega
                simp [h1, h2]
              · have h1 : ¬ (a = x - 1 ∧ b - 1 = y - 1) := by omega
                have h3 : ¬ (a = x - 1 ∧ b = y - 1) := by omega
                simp [h1, h3]
              · have h2 : ¬ (a - 1 = x - 1 ∧ b = y - 1) := by omega
                simp [h2]
              · have h3 : ¬ (a = x - 1 ∧ b = y - 1) := by omega
                simp [h3]
            · simp [hza]
          have hiso := hround_isolated t htd (s1BasisB1 (.zCnot 0 x y t) false) (s1BasisB2 (.zCnot 0 x y t) false)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro i j hij; by_cases h : i = x - 1 ∧ j = y - 1 <;> simp [h] <;> omega)
          rw [hrr] at hiso
          have hkv : s1EdgeValid d (3, x - 1, y - 1, t) = true := by
            simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          constructor
          · intro v; rw [hiso.1 v, s1PortEdgeKey, s1KeySyndrome_of_valid d _ hkv v]
            by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hzv]
              simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              have hx1 : x - 1 + 1 = x := by omega
              have hy1' : y - 1 + 1 = y := by omega
              rw [hx1, hy1']
              by_cases ht1 : s1VertT d v = t
              · rw [ht1]; simp
              · by_cases ht2 : s1VertT d v = t + 1
                · rw [ht2]
                  simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                  rw [s1ZStabData_point d (x - 1) (y - 1) _ _ (by omega) (by omega) hzv]
                  simp only [(by omega : (x - 1 + (y - 1)) % 2 = 0), ↓reduceIte, hx1, hy1']
                  by_cases h1 : s1VertX d v = x - 1 ∧ s1VertY d v = y - 1 <;>
                  by_cases h2 : s1VertX d v = x ∧ s1VertY d v = y <;> simp [h1, h2] <;> omega
                · simp [beq_false_of_ne ht1, beq_false_of_ne ht2, ht1, ht2]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
          · rw [hiso.2, s1PortEdgeKey, s1KeyB1Parity_of_valid d _ hkv]
            have hlog := s1PhysLogicalZ_point d (x - 1) (y - 1) (by omega)
            unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hx1 : x - 1 = 0
            · have hy2 : (y - 1) % 2 = 0 := by omega
              simp [hx1, hy2]
            · simp [hx1, beq_false_of_ne hx1]
        · -- l = 1: D(x, y-1) (odd) after localList1 → hits Z(x+1, y-1) at localList2 (t) and Z(x, y) at t+1 → k = 4 at (x, y, t)
          have hy1 : 1 ≤ y := by unfold s1ZNb at hnb; simp only [hz, ↓reduceIte] at hnb; split at hnb <;> simp_all
          have hrr : s1RunRound d (s1BasisB1 (.zCnot 1 x y t) false) (s1BasisB2 (.zCnot 1 x y t) false) t (fun _ _ => false) =
              (fun i j => decide (i = x ∧ j = y - 1),
               fun a b => if s1IsZAnc d a b then decide (a = x + 1 ∧ b = y - 1) else false) := by
            have hstep1 : s1StepLayer d (s1BasisB1 (.zCnot 1 x y t) false) (s1BasisB2 (.zCnot 1 x y t) false) t 1
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
                (fun i j => decide (i = x ∧ j = y - 1), fun _ _ => false, fun _ _ => false) :=
              s1StepLayer_zCnot_ctrl d t 1 x y x (y - 1) hz'.2.1 (by omega)
                (by simp [s1DataZNb, hz'.2.1, (by omega : y - 1 < d), hz'.1,
                          (by omega : (x + (y - 1)) % 2 = 1), (by omega : y - 1 + 1 = y)])
                (by intro i j hi hj hdz; simp only [s1DataZNb, hi, hj, and_self, ↓reduceIte] at hdz; split at hdz
                    · injection hdz with hp; injection hp with h1 h2; omega
                    · contradiction)
            rw [s1RunRound_single_data_after d t 1 x (y - 1) _ _ hz'.2.1 (by omega) (by omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro l' hne; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]
                      apply beq_false_of_ne; intro h; injection h; omega
                    all_goals intros; rfl)
                hstep1]
            refine Prod.ext rfl ?_
            funext a b
            by_cases hza : s1IsZAnc d a b = true
            · simp only [hza, ↓reduceIte, (by omega : ¬ (1 < 1)), (by omega : 1 < 2), (by omega : 1 < 3), Bool.false_xor]
              have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
              unfold s1ZNb; simp only [hza, ↓reduceIte]
              by_cases hbd : b < d
              · simp only [hbd, ↓reduceIte]
                have h3 : ¬ (a = x ∧ b = y - 1) := by omega
                have h2 : (a - 1 = x ∧ b = y - 1) ↔ (a = x + 1 ∧ b = y - 1) := by omega
                simp [h3, h2]
              · have h2 : ¬ (a = x + 1 ∧ b = y - 1) := by omega
                simp [hbd, h2]
            · simp [hza]
          have hiso := hround_isolated t htd (s1BasisB1 (.zCnot 1 x y t) false) (s1BasisB2 (.zCnot 1 x y t) false)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro i j hij; by_cases h : i = x ∧ j = y - 1 <;> simp [h] <;> omega)
          rw [hrr] at hiso
          have hkv : s1EdgeValid d (4, x, y, t) = true := by
            simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          constructor
          · intro v; rw [hiso.1 v, s1PortEdgeKey, s1KeySyndrome_of_valid d _ hkv v]
            by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hzv]
              simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              by_cases ht1 : s1VertT d v = t
              · rw [ht1]; simp
              · by_cases ht2 : s1VertT d v = t + 1
                · rw [ht2]
                  simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                  rw [s1ZStabData_point d x (y - 1) _ _ hz'.2.1 (by omega) hzv]
                  simp only [(by omega : (x + (y - 1)) % 2 = 1), (by omega : ¬ ((x + (y - 1)) % 2 = 0)),
                             ↓reduceIte, (by omega : y - 1 + 1 = y)]
                  by_cases h1 : s1VertX d v = x ∧ s1VertY d v = y <;>
                  by_cases h2 : s1VertX d v = x + 1 ∧ s1VertY d v = y - 1 <;> simp [h1, h2] <;> omega
                · simp [beq_false_of_ne ht1, beq_false_of_ne ht2, ht1, ht2]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
          · rw [hiso.2, s1PortEdgeKey, s1KeyB1Parity_of_valid d _ hkv]
            have hlog := s1PhysLogicalZ_point d x (y - 1) (by omega)
            unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode,
              beq_false_of_ne (by omega : x ≠ 0), Bool.false_and, Bool.xor_false, decide_false]
            simp [beq_false_of_ne (by omega : x + 1 ≠ 0)]; omega
        · -- l = 2: D(x-1, y) (odd) after localList2 → misses both Z's at round t, hits both at t+1 → k = 1 at (x-1, y+1, t+1)
          have hyd : y < d := by unfold s1ZNb at hnb; simp only [hz, ↓reduceIte] at hnb; split at hnb <;> simp_all
          have hrr : s1RunRound d (s1BasisB1 (.zCnot 2 x y t) false) (s1BasisB2 (.zCnot 2 x y t) false) t (fun _ _ => false) =
              (fun i j => decide (i = x - 1 ∧ j = y), fun _ _ => false) := by
            have hstep2 : s1StepLayer d (s1BasisB1 (.zCnot 2 x y t) false) (s1BasisB2 (.zCnot 2 x y t) false) t 2
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
                (fun i j => decide (i = x - 1 ∧ j = y), fun _ _ => false, fun _ _ => false) :=
              s1StepLayer_zCnot_ctrl d t 2 x y (x - 1) y (by omega) hyd
                (by simp [s1DataZNb, (by omega : x - 1 < d), hyd, (by omega : (x - 1 + y) % 2 = 1),
                          (by omega : x - 1 + 1 = x), hz'.2.1])
                (by intro i j hi hj hdz; simp only [s1DataZNb, hi, hj, and_self, ↓reduceIte] at hdz; split at hdz
                    · injection hdz with hp; injection hp with h1 h2; omega
                    · contradiction)
            rw [s1RunRound_single_data_after d t 2 (x - 1) y _ _ (by omega) hyd (by omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro l' hne; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]
                      apply beq_false_of_ne; intro h; injection h; omega
                    all_goals intros; rfl)
                hstep2]
            refine Prod.ext rfl ?_
            funext a b
            by_cases hza : s1IsZAnc d a b = true
            · simp only [hza, ↓reduceIte, (by omega : ¬ (2 < 1)), (by omega : ¬ (2 < 2)), (by omega : 2 < 3), Bool.false_xor]
              have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
              unfold s1ZNb; simp only [hza, ↓reduceIte]
              by_cases hbd : b < d
              · have h3 : ¬ (a = x - 1 ∧ b = y) := by omega
                simp [hbd, h3]
              · simp [hbd]
            · simp [hza]
          have hiso := hround_isolated t htd (s1BasisB1 (.zCnot 2 x y t) false) (s1BasisB2 (.zCnot 2 x y t) false)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro i j hij; by_cases h : i = x - 1 ∧ j = y <;> simp [h] <;> omega)
          rw [hrr] at hiso
          have hkv : s1EdgeValid d (1, x - 1, y + 1, t + 1) = true := by
            simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          constructor
          · intro v; rw [hiso.1 v, s1PortEdgeKey, s1KeySyndrome_of_valid d _ hkv v]
            by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hzv]
              simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, Bool.xor_false]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              have hx1 : x - 1 + 1 = x := by omega
              rw [hx1]
              by_cases ht2 : s1VertT d v = t + 1
              · rw [ht2]; simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                rw [s1ZStabData_point d (x - 1) y _ _ (by omega) hyd hzv]
                simp [(by omega : (x - 1 + y) % 2 ≠ 0), hx1]; omega
              · simp [beq_false_of_ne ht2, ht2]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
          · rw [hiso.2, s1PortEdgeKey, s1KeyB1Parity_of_valid d _ hkv]
            have hlog := s1PhysLogicalZ_point d (x - 1) y hyd
            unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hx1 : x - 1 = 0
            · have hy2 : (y + 1) % 2 = 0 := by omega
              simp [hx1, hy2]
            · simp [hx1, beq_false_of_ne hx1]
        · -- l = 3: D(x, y) (even) after localList3 → misses both Z's at round t, hits both at t+1 → k = 0 at (x, y, t+1)
          have hyd : y < d := by unfold s1ZNb at hnb; simp only [hz, ↓reduceIte] at hnb; split at hnb <;> simp_all
          have hrr : s1RunRound d (s1BasisB1 (.zCnot 3 x y t) false) (s1BasisB2 (.zCnot 3 x y t) false) t (fun _ _ => false) =
              (fun i j => decide (i = x ∧ j = y), fun _ _ => false) := by
            have hstep3 : s1StepLayer d (s1BasisB1 (.zCnot 3 x y t) false) (s1BasisB2 (.zCnot 3 x y t) false) t 3
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
                (fun i j => decide (i = x ∧ j = y), fun _ _ => false, fun _ _ => false) :=
              s1StepLayer_zCnot_ctrl d t 3 x y x y hz'.2.1 hyd
                (by simp [s1DataZNb, hz'.2.1, hyd, hz'.1, hz'.2.2.2])
                (by intro i j hi hj hdz; simp only [s1DataZNb, hi, hj, and_self, ↓reduceIte] at hdz; split at hdz
                    · injection hdz with hp; injection hp with h1 h2; exact ⟨h1, h2⟩
                    · contradiction)
            rw [s1RunRound_single_data_after d t 3 x y _ _ hz'.2.1 hyd (by omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro l' hne; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]
                      apply beq_false_of_ne; intro h; injection h; omega
                    all_goals intros; rfl)
                hstep3]
            refine Prod.ext rfl ?_
            funext a b; simp
          have hiso := hround_isolated t htd (s1BasisB1 (.zCnot 3 x y t) false) (s1BasisB2 (.zCnot 3 x y t) false)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro i j hij; by_cases h : i = x ∧ j = y <;> simp [h] <;> omega)
          rw [hrr] at hiso
          have hkv : s1EdgeValid d (0, x, y, t + 1) = true := by
            simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          constructor
          · intro v; rw [hiso.1 v, s1PortEdgeKey, s1KeySyndrome_of_valid d _ hkv v]
            by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hzv]
              simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, Bool.xor_false]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              by_cases ht2 : s1VertT d v = t + 1
              · rw [ht2]; simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                rw [s1ZStabData_point d x y _ _ hz'.2.1 hyd hzv]; simp [hz'.2.2.2]
              · simp [beq_false_of_ne ht2, ht2]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
          · rw [hiso.2, s1PortEdgeKey, s1KeyB1Parity_of_valid d _ hkv]
            have hlog := s1PhysLogicalZ_point d x y hyd
            unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode,
              beq_false_of_ne (by omega : x ≠ 0), Bool.false_and, Bool.xor_false, decide_false]
            simp [beq_false_of_ne (by omega : x + 1 ≠ 0)]; omega
      · -- port = true: target Z-ancilla (x, y) fault after layer l → flips mZ(x,y,t) → k = 2 at (x, y, t)
        have hrr : s1RunRound d (s1BasisB1 (.zCnot l x y t) true) (s1BasisB2 (.zCnot l x y t) true) t (fun _ _ => false) =
            (fun _ _ => false, fun a b => decide (a = x ∧ b = y)) := by
          have hstep_l : s1StepLayer d (s1BasisB1 (.zCnot l x y t) true) (s1BasisB2 (.zCnot l x y t) true) t l
              (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
              (fun _ _ => false, fun a b => decide (a = x ∧ b = y), fun _ _ => false) := by
            unfold s1StepLayer
            simp only [s1BasisB1, s1BasisB2, Bool.not_true, Bool.true_and, Bool.false_and,
              Bool.false_xor, Bool.xor_false, ite_self]
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · funext i j
              by_cases hij : i < d ∧ j < d
              · simp only [hij, ↓reduceIte]; cases s1DataXNb d l i j <;> cases s1DataZNb d l i j <;> rfl
              · simp [hij]
            · funext a b
              by_cases hab : a = x ∧ b = y
              · rcases hab with ⟨rfl, rfl⟩
                simp only [hz, ↓reduceIte, decide_true]
                cases hnb' : s1ZNb d l a b with
                | none => rw [hnb'] at hnb; simp at hnb
                | some p => rcases p with ⟨u, v⟩; simp
              · have hneq : (S1LocTag.zCnot l a b t == S1LocTag.zCnot l x y t) = false := by
                  apply beq_false_of_ne; intro h; injection h with _ h1 h2 _; exact hab ⟨h1, h2⟩
                by_cases hza : s1IsZAnc d a b = true
                · simp only [hab, hza, ↓reduceIte, decide_false]
                  cases s1ZNb d l a b with
                  | none => rfl
                  | some p => rcases p with ⟨u, v⟩; exact hneq
                · simp [hab, hza]
            · funext a b; by_cases hxa : s1IsXAnc d a b = true <;> simp [hxa]
          exact s1RunRound_single_z_after d t l x y _ _ hz hl4
            (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
            (by intro l' hne; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intros; rfl
                · intro a b; simp only [s1BasisB2, Bool.true_and]
                  apply beq_false_of_ne; intro h; injection h; omega
                all_goals intros; rfl)
            hstep_l
        have hiso := hround_isolated t htd (s1BasisB1 (.zCnot l x y t) true) (s1BasisB2 (.zCnot l x y t) true)
          (by intros; rfl) (by intros; rfl)
          (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
              simp [s1BasisB1, s1BasisB2, ht'])
          (by rw [hrr]; intros; rfl)
        rw [hrr] at hiso
        have hkv : s1EdgeValid d (2, x, y, t) = true := by
          simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
        constructor
        · intro v; rw [hiso.1 v, s1PortEdgeKey, s1KeySyndrome_of_valid d _ hkv v]
          by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
          · rw [s1Boundary_false_of_isZAnc d v hzv]
            simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, s1ZStabData, Bool.false_xor]
            rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
            by_cases ht1 : s1VertT d v = t
            · rw [ht1]; simp
            · by_cases ht2 : s1VertT d v = t + 1
              · rw [ht2]; simp [beq_false_of_ne (by omega : t + 1 ≠ t)]
              · simp [beq_false_of_ne ht1, beq_false_of_ne ht2, ht1, ht2]
          · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
            rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
        · rw [hiso.2, s1PortEdgeKey, s1KeyB1Parity_of_valid d _ hkv]
          simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode,
            beq_false_of_ne (by omega : x ≠ 0), Bool.false_and, Bool.xor_false]
          have hfold0 : ∀ ls : List Nat, ls.foldl (fun acc (_ : Nat) => acc) false = false := by
            intro ls; induction ls with | nil => rfl | cons _ r ih => rw [List.foldl_cons]; exact ih
          exact hfold0 (List.range d)
  | xCnot l x y t =>
      simp only [s1LocValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨⟨hl4, htd⟩, hnb⟩ := hval
      have hx : s1IsXAnc d x y = true := by unfold s1XNb at hnb; split at hnb <;> simp_all
      have hx' := hx; simp only [s1IsXAnc, decide_eq_true_eq] at hx'
      have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      cases port
      · -- port = false: control X-ancilla (x, y) fault after layer l
        rcases hl with rfl | rfl | rfl | rfl
        · -- l = 0: X(x, y) after localList0 (1 ≤ x) propagates to LB, RT, RB = plaquette XOR LT → same detectors & Z̄_L as LT=(x-1, y-1) → k = 1 at (x-1, y, t)
          have hx1 : 1 ≤ x := by unfold s1XNb at hnb; simp only [hx, ↓reduceIte] at hnb; split at hnb <;> simp_all
          let xD_after : Nat → Nat → Bool := fun i j =>
            decide (i = x - 1 ∧ j = y) ||
            (x < d && decide (i = x ∧ j = y - 1)) ||
            (x < d && decide (i = x ∧ j = y))
          let mZ_after : Nat → Nat → Bool := fun a b =>
            if s1IsZAnc d a b then decide ((a = x - 1 ∧ b = y) ∨ (a = x ∧ b = y - 1)) else false
          have hrr : s1RunRound d (s1BasisB1 (.xCnot 0 x y t) false) (s1BasisB2 (.xCnot 0 x y t) false) t (fun _ _ => false) =
              (xD_after, mZ_after) := by
            let ptX : Nat → Nat → Bool := fun a b => decide (a = x ∧ b = y)
            let xD1 : Nat → Nat → Bool := fun i j => decide (i = x - 1 ∧ j = y)
            let xD2 : Nat → Nat → Bool := fun i j => decide (i = x - 1 ∧ j = y) || (x < d && decide (i = x ∧ j = y - 1))
            have hstep0 : s1StepLayer d (s1BasisB1 (.xCnot 0 x y t) false) (s1BasisB2 (.xCnot 0 x y t) false) t 0
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
                (fun _ _ => false, fun _ _ => false, ptX) :=
              s1StepLayer_xCnot_ctrl d t 0 x y hx hnb
            have hnl : ∀ l' xD xZ xX, l' ≠ 0 →
                s1StepLayer d (s1BasisB1 (.xCnot 0 x y t) false) (s1BasisB2 (.xCnot 0 x y t) false) t l' (xD, xZ, xX) = _ :=
              fun l' xD xZ xX hne => s1StepLayer_noiseless_gen d t l' _ _ xD xZ xX
                (by intros; rfl) (by intros; rfl)
                (by intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]
                    apply beq_false_of_ne; intro h; injection h; omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
            have hXkeep : (fun a b => if s1IsXAnc d a b then ptX a b else false) = ptX := by
              funext a b; dsimp only [ptX]; by_cases h : a = x ∧ b = y
              · rcases h with ⟨rfl, rfl⟩; simp [hx]
              · simp [h]
            have hstep1 : s1StepLayer d (s1BasisB1 (.xCnot 0 x y t) false) (s1BasisB2 (.xCnot 0 x y t) false) t 1
                (fun _ _ => false, fun _ _ => false, ptX) = (xD1, fun _ _ => false, ptX) := by
              rw [hnl 1 _ _ _ (by omega)]
              refine Prod.ext ?_ (Prod.ext ?_ hXkeep)
              · funext i j; dsimp only [xD1, ptX]
                by_cases hij : i < d ∧ j < d
                · simp only [hij, ↓reduceIte, s1DataXNb, Bool.false_xor]
                  by_cases hc : (i + j) % 2 = 0 ∧ 1 ≤ j
                  · simp only [hc, ↓reduceIte]
                    by_cases h1 : i = x - 1 ∧ j = y
                    · rcases h1 with ⟨rfl, rfl⟩; simp [(by omega : x - 1 + 1 = x)]
                    · simp [h1, (by omega : ¬ (i + 1 = x ∧ j = y))]; omega
                  · simp only [hc, ↓reduceIte]
                    have h1 : ¬ (i = x - 1 ∧ j = y) := by rintro ⟨rfl, rfl⟩; exact hc ⟨by omega, by omega⟩
                    simp [h1]
                · simp only [hij, ↓reduceIte]
                  have h1 : ¬ (i = x - 1 ∧ j = y) := by rintro ⟨rfl, rfl⟩; exact hij ⟨by omega, by omega⟩
                  simp [h1]
              · funext a b; by_cases hza : s1IsZAnc d a b = true
                · simp only [hza, ↓reduceIte]; cases s1ZNb d 1 a b with | none => rfl | some p => rcases p with ⟨u, v⟩; rfl
                · simp [hza]
            have hstep2 : s1StepLayer d (s1BasisB1 (.xCnot 0 x y t) false) (s1BasisB2 (.xCnot 0 x y t) false) t 2
                (xD1, fun _ _ => false, ptX) = (xD2, fun _ _ => false, ptX) := by
              rw [hnl 2 _ _ _ (by omega)]
              refine Prod.ext ?_ (Prod.ext ?_ hXkeep)
              · funext i j; dsimp only [xD1, xD2, ptX]
                by_cases hij : i < d ∧ j < d
                · simp only [hij, ↓reduceIte, s1DataXNb]
                  by_cases hc : (i + j) % 2 = 0 ∧ j + 1 < d
                  · simp only [hc, ↓reduceIte]
                    by_cases h1 : i = x - 1 ∧ j = y
                    · rcases h1 with ⟨rfl, rfl⟩; simp [(by omega : ¬ (x - 1 = x))]
                    · by_cases h2 : i = x ∧ j = y - 1
                      · rcases h2 with ⟨rfl, rfl⟩; simp [hij.1, (by omega : y - 1 + 1 = y)]; omega
                      · simp [h1, h2, (by omega : ¬ (i = x ∧ j + 1 = y))]; omega
                  · simp only [hc, ↓reduceIte, Bool.xor_false]
                    have h2 : ¬ (x < d ∧ i = x ∧ j = y - 1) := by rintro ⟨_, rfl, rfl⟩; exact hc ⟨by omega, by omega⟩
                    by_cases h1 : i = x - 1 ∧ j = y <;> simp [h1, h2] <;> omega
                · simp only [hij, ↓reduceIte]
                  by_cases h1 : i = x - 1 ∧ j = y; · omega
                  by_cases h2 : x < d ∧ i = x ∧ j = y - 1; · omega
                  simp_all
              · funext a b; dsimp only [xD1]
                by_cases hza : s1IsZAnc d a b = true
                · simp only [hza, ↓reduceIte]
                  have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
                  unfold s1ZNb; simp only [hza, ↓reduceIte]
                  by_cases hbd : b < d <;> simp [hbd] <;> omega
                · simp [hza]
            have hstep3 : s1StepLayer d (s1BasisB1 (.xCnot 0 x y t) false) (s1BasisB2 (.xCnot 0 x y t) false) t 3
                (xD2, fun _ _ => false, ptX) = (xD_after, mZ_after, ptX) := by
              rw [hnl 3 _ _ _ (by omega)]
              refine Prod.ext ?_ (Prod.ext ?_ hXkeep)
              · funext i j; dsimp only [xD2, xD_after, ptX]
                by_cases hij : i < d ∧ j < d
                · simp only [hij, ↓reduceIte, s1DataXNb]
                  by_cases hc : (i + j) % 2 = 1 ∧ 1 ≤ j
                  · simp only [hc, ↓reduceIte]
                    by_cases h3 : i = x ∧ j = y
                    · rcases h3 with ⟨rfl, rfl⟩
                      simp [hij.1, (by omega : ¬ (i = i - 1)), (by omega : ¬ (j = j - 1))]; omega
                    · simp [h3]
                  · simp only [hc, ↓reduceIte, Bool.xor_false]
                    have h3 : ¬ (x < d ∧ i = x ∧ j = y) := by rintro ⟨_, rfl, rfl⟩; exact hc ⟨by omega, by omega⟩
                    by_cases hxd : x < d <;> simp [hxd, h3] <;> omega
                · simp only [hij, ↓reduceIte]
                  by_cases h1 : i = x - 1 ∧ j = y; · omega
                  by_cases h2 : x < d ∧ i = x ∧ j = y - 1; · omega
                  by_cases h3 : x < d ∧ i = x ∧ j = y; · omega
                  simp_all
              · funext a b; dsimp only [xD2, mZ_after]
                by_cases hza : s1IsZAnc d a b = true
                · simp only [hza, ↓reduceIte]
                  have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
                  unfold s1ZNb; simp only [hza, ↓reduceIte]
                  by_cases hbd : b < d
                  · simp only [hbd, ↓reduceIte, Bool.false_xor]
                    by_cases c1 : a = x - 1 ∧ b = y
                    · rcases c1 with ⟨rfl, rfl⟩; simp
                    · by_cases c2 : a = x ∧ b = y - 1
                      · rcases c2 with ⟨rfl, rfl⟩; simp [hza'.2.1]
                      · simp [c1, c2]
                  · simp only [hbd, ↓reduceIte]
                    have hne : ¬ ((a = x - 1 ∧ b = y) ∨ (a = x ∧ b = y - 1)) := by omega
                    simp [hne]
                · simp [hza]
            rw [s1RunRound_unfold]; dsimp only
            have hi0 : (fun i j => if i < d ∧ j < d then xor false (s1BasisB1 (.xCnot 0 x y t) false (.dataResetIdle i j t)) else false) = fun _ _ => false := by funext i j; simp [s1BasisB1]
            have hz0 : (fun a b => if s1IsZAnc d a b then s1BasisB1 (.xCnot 0 x y t) false (.zReset a b t) else false) = fun _ _ => false := by funext a b; simp [s1BasisB1]
            have hx0 : (fun a b => if s1IsXAnc d a b then s1BasisB1 (.xCnot 0 x y t) false (.xReset a b t) else false) = fun _ _ => false := by funext a b; simp [s1BasisB1]
            rw [hi0, hz0, hx0, hstep0, hstep1, hstep2, hstep3]
            refine Prod.ext (by
              funext a b; dsimp only
              by_cases h : a < d ∧ b < d
              · rw [if_pos h]; exact Bool.xor_false _
              · rw [if_neg h]; symm; simp [xD_after]; omega) ?_
            funext a b; dsimp only [mZ_after]
            have hneq : (S1LocTag.zMeas a b t == S1LocTag.xCnot 0 x y t) = false := rfl
            by_cases hza : s1IsZAnc d a b = true <;> simp [hza, s1BasisB1, hneq]
          have hstab : ∀ a b, s1IsZAnc d a b = true →
              s1ZStabData d xD_after a b = decide ((a = x - 1 ∧ b = y) ∨ (a = x ∧ b = y - 1)) := by
            intro a b hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza
            have hlt : (if 1 ≤ b then xD_after (a - 1) (b - 1) else false) =
                (decide (a = x ∧ b = y + 1) || (x < d && decide (a = x + 1 ∧ b = y))) := by
              by_cases hb1 : 1 ≤ b <;> dsimp only [xD_after] <;> simp only [hb1, ↓reduceIte]
              · have h1 : (a - 1 = x - 1 ∧ b - 1 = y) ↔ (a = x ∧ b = y + 1) := by omega
                have h2 : (a - 1 = x ∧ b - 1 = y - 1) ↔ (a = x + 1 ∧ b = y) := by omega
                have h3 : ¬ (a - 1 = x ∧ b - 1 = y) := by omega
                simp [h1, h2, h3]
              · have h1 : ¬ (a = x ∧ b = y + 1) := by omega
                have h2 : ¬ (a = x + 1 ∧ b = y) := by omega
                simp [h1, h2]
            have hrt : (if 1 ≤ b then xD_after a (b - 1) else false) =
                (x < d && decide (a = x ∧ b = y + 1)) := by
              by_cases hb1 : 1 ≤ b <;> dsimp only [xD_after] <;> simp only [hb1, ↓reduceIte]
              · have h1 : ¬ (a = x - 1 ∧ b - 1 = y) := by omega
                have h2 : ¬ (a = x ∧ b - 1 = y - 1) := by omega
                have h3 : (a = x ∧ b - 1 = y) ↔ (a = x ∧ b = y + 1) := by omega
                simp [h1, h2, h3]
              · have h3 : ¬ (a = x ∧ b = y + 1) := by omega
                simp [h3]
            have hlb : (if b < d then xD_after (a - 1) b else false) =
                (x < d && decide (a = x + 1 ∧ b = y)) := by
              by_cases hbd : b < d <;> dsimp only [xD_after] <;> simp only [hbd, ↓reduceIte]
              · have h1 : ¬ (a - 1 = x - 1 ∧ b = y) := by omega
                have h2 : ¬ (a - 1 = x ∧ b = y - 1) := by omega
                have h3 : (a - 1 = x ∧ b = y) ↔ (a = x + 1 ∧ b = y) := by omega
                simp [h1, h2, h3]
              · have h3 : ¬ (a = x + 1 ∧ b = y) := by omega
                simp [h3]
            have hrb : (if b < d then xD_after a b else false) =
                decide ((a = x - 1 ∧ b = y) ∨ (a = x ∧ b = y - 1)) := by
              by_cases hbd : b < d <;> dsimp only [xD_after] <;> simp only [hbd, ↓reduceIte]
              · have h3 : ¬ (a = x ∧ b = y) := by omega
                by_cases hxd : x < d
                · by_cases h1 : a = x - 1 ∧ b = y <;> simp [hxd, h3, h1]
                · have h2 : ¬ (a = x ∧ b = y - 1) := by omega
                  simp [hxd, h2, h3]
              · have hne : ¬ ((a = x - 1 ∧ b = y) ∨ (a = x ∧ b = y - 1)) := by omega
                simp [hne]
            unfold s1ZStabData; simp only [hza.1, hza.2.1, true_and]
            rw [hlt, hrt, hlb, hrb]
            by_cases hxd : x < d
            · by_cases c1 : a = x ∧ b = y + 1 <;> by_cases c2 : a = x + 1 ∧ b = y <;> simp [hxd, c1, c2] <;> omega
            · have hc1 : ¬ (a = x ∧ b = y + 1) := by omega
              simp [hxd, hc1]
          have hiso := hround_isolated t htd (s1BasisB1 (.xCnot 0 x y t) false) (s1BasisB2 (.xCnot 0 x y t) false)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro i j hij; dsimp only [xD_after]
                by_cases h1 : i = x - 1 ∧ j = y; · omega
                by_cases h2 : x < d ∧ i = x ∧ j = y - 1; · omega
                by_cases h3 : x < d ∧ i = x ∧ j = y; · omega
                simp_all)
          rw [hrr] at hiso
          have hkv : s1EdgeValid d (1, x - 1, y, t) = true := by
            simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          constructor
          · intro v; rw [hiso.1 v, s1PortEdgeKey]; simp only [hx1, ↓reduceIte]
            rw [s1KeySyndrome_of_valid d _ hkv v]
            by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hzv]
              simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, mZ_after]
              rw [hstab _ _ hzv, Bool.xor_self, s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              have hx1' : x - 1 + 1 = x := by omega
              rw [hx1']
              by_cases ht1 : s1VertT d v = t
              · rw [ht1]; simp
              · simp [beq_false_of_ne ht1, ht1]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
          · rw [hiso.2, s1PortEdgeKey]; simp only [hx1, ↓reduceIte]
            rw [s1KeyB1Parity_of_valid d _ hkv]
            have hcol : ∀ j, xD_after 0 j = decide (x = 1 ∧ j = y) := by
              intro j; dsimp only [xD_after]
              by_cases hx1' : x = 1
              · subst hx1'; simp
              · simp [hx1']; omega
            have hlog : (List.range d).foldl (fun acc j => xor acc (xD_after 0 j)) false = decide (x = 1) := by
              have hpt := s1PhysLogicalZ_point d (x - 1) y hx'.2.2.1
              unfold s1PhysLogicalZOf at hpt; dsimp only at hpt
              have hfeq : (fun acc j => xor acc (xD_after 0 j)) = (fun acc j => xor acc (decide (0 = x - 1 ∧ j = y))) := by
                funext acc j; rw [hcol j]; congr 1; by_cases h : x = 1 ∧ j = y <;> simp [h] <;> omega
              rw [hfeq, hpt]; by_cases h : x = 1 <;> simp [h] <;> omega
            rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hx1' : x = 1
            · subst hx1'
              have hy2 : y % 2 = 0 := by omega
              simp [hy2]
            · simp [hx1', beq_false_of_ne (by omega : x - 1 ≠ 0), beq_false_of_ne (by omega : x - 1 + 1 ≠ 0)]
        · -- l = 1: X(x, y) after localList1 (1 ≤ x) — THE MBG HOOK ERROR!
          have hx1 : 1 ≤ x := by unfold s1XNb at hnb; simp only [hx, ↓reduceIte] at hnb; split at hnb <;> simp_all
          let xD_hook : Nat → Nat → Bool := fun i j =>
            (x < d && decide (i = x ∧ j = y - 1)) || (x < d && decide (i = x ∧ j = y))
          let mZ_hook : Nat → Nat → Bool := fun a b =>
            if s1IsZAnc d a b then decide (x < d ∧ a = x ∧ b = y - 1) else false
          have hrr : s1RunRound d (s1BasisB1 (.xCnot 1 x y t) false) (s1BasisB2 (.xCnot 1 x y t) false) t (fun _ _ => false) =
              (xD_hook, mZ_hook) := by
            let ptX : Nat → Nat → Bool := fun a b => decide (a = x ∧ b = y)
            let xD2 : Nat → Nat → Bool := fun i j => x < d && decide (i = x ∧ j = y - 1)
            have hnl : ∀ l' xD xZ xX, l' ≠ 1 →
                s1StepLayer d (s1BasisB1 (.xCnot 1 x y t) false) (s1BasisB2 (.xCnot 1 x y t) false) t l' (xD, xZ, xX) = _ :=
              fun l' xD xZ xX hne => s1StepLayer_noiseless_gen d t l' _ _ xD xZ xX
                (by intros; rfl) (by intros; rfl)
                (by intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]
                    apply beq_false_of_ne; intro h; injection h; omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
            have hXkeep : (fun a b => if s1IsXAnc d a b then ptX a b else false) = ptX := by
              funext a b; dsimp only [ptX]; by_cases h : a = x ∧ b = y
              · rcases h with ⟨rfl, rfl⟩; simp [hx]
              · simp [h]
            have hstep0 : s1StepLayer d (s1BasisB1 (.xCnot 1 x y t) false) (s1BasisB2 (.xCnot 1 x y t) false) t 0
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) := by
              rw [hnl 0 _ _ _ (by omega)]
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · funext i j; by_cases hij : i < d ∧ j < d
                · simp only [hij, ↓reduceIte]; cases s1DataXNb d 0 i j with | none => rfl | some p => rcases p with ⟨u, v⟩; rfl
                · simp [hij]
              · funext a b; by_cases hza : s1IsZAnc d a b = true
                · simp only [hza, ↓reduceIte]; cases s1ZNb d 0 a b with | none => rfl | some p => rcases p with ⟨u, v⟩; rfl
                · simp [hza]
              · funext a b; by_cases hxa : s1IsXAnc d a b = true <;> simp [hxa]
            have hstep1 : s1StepLayer d (s1BasisB1 (.xCnot 1 x y t) false) (s1BasisB2 (.xCnot 1 x y t) false) t 1
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
                (fun _ _ => false, fun _ _ => false, ptX) :=
              s1StepLayer_xCnot_ctrl d t 1 x y hx hnb
            have hstep2 : s1StepLayer d (s1BasisB1 (.xCnot 1 x y t) false) (s1BasisB2 (.xCnot 1 x y t) false) t 2
                (fun _ _ => false, fun _ _ => false, ptX) = (xD2, fun _ _ => false, ptX) := by
              rw [hnl 2 _ _ _ (by omega)]
              refine Prod.ext ?_ (Prod.ext ?_ hXkeep)
              · funext i j; dsimp only [xD2, ptX]
                by_cases hij : i < d ∧ j < d
                · simp only [hij, ↓reduceIte, s1DataXNb, Bool.false_xor]
                  by_cases hc : (i + j) % 2 = 0 ∧ j + 1 < d
                  · simp only [hc, ↓reduceIte]
                    by_cases h2 : i = x ∧ j = y - 1
                    · rcases h2 with ⟨rfl, rfl⟩; simp [hij.1, (by omega : y - 1 + 1 = y)]
                    · simp [h2, (by omega : ¬ (i = x ∧ j + 1 = y))]; omega
                  · simp only [hc, ↓reduceIte]
                    have h2 : ¬ (x < d ∧ i = x ∧ j = y - 1) := by rintro ⟨_, rfl, rfl⟩; exact hc ⟨by omega, by omega⟩
                    by_cases hxd : x < d <;> simp [hxd, h2] <;> omega
                · simp only [hij, ↓reduceIte]
                  by_cases h2 : x < d ∧ i = x ∧ j = y - 1; · omega
                  simp_all
              · funext a b; by_cases hza : s1IsZAnc d a b = true
                · simp only [hza, ↓reduceIte]; cases s1ZNb d 2 a b with | none => rfl | some p => rcases p with ⟨u, v⟩; rfl
                · simp [hza]
            have hstep3 : s1StepLayer d (s1BasisB1 (.xCnot 1 x y t) false) (s1BasisB2 (.xCnot 1 x y t) false) t 3
                (xD2, fun _ _ => false, ptX) = (xD_hook, mZ_hook, ptX) := by
              rw [hnl 3 _ _ _ (by omega)]
              refine Prod.ext ?_ (Prod.ext ?_ hXkeep)
              · funext i j; dsimp only [xD2, xD_hook, ptX]
                by_cases hij : i < d ∧ j < d
                · simp only [hij, ↓reduceIte, s1DataXNb]
                  by_cases hc : (i + j) % 2 = 1 ∧ 1 ≤ j
                  · simp only [hc, ↓reduceIte]
                    by_cases h3 : i = x ∧ j = y
                    · rcases h3 with ⟨rfl, rfl⟩; simp [hij.1, (by omega : ¬ (j = j - 1))]; omega
                    · simp [h3]
                  · simp only [hc, ↓reduceIte, Bool.xor_false]
                    have h3 : ¬ (x < d ∧ i = x ∧ j = y) := by rintro ⟨_, rfl, rfl⟩; exact hc ⟨by omega, by omega⟩
                    by_cases hxd : x < d <;> simp [hxd, h3] <;> omega
                · simp only [hij, ↓reduceIte]
                  by_cases h2 : x < d ∧ i = x ∧ j = y - 1; · omega
                  by_cases h3 : x < d ∧ i = x ∧ j = y; · omega
                  simp_all
              · funext a b; dsimp only [xD2, mZ_hook]
                by_cases hza : s1IsZAnc d a b = true
                · simp only [hza, ↓reduceIte]
                  have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
                  unfold s1ZNb; simp only [hza, ↓reduceIte]
                  by_cases hbd : b < d
                  · simp only [hbd, ↓reduceIte, Bool.false_xor]
                    by_cases hxd : x < d <;> simp [hxd]
                  · simp only [hbd, ↓reduceIte]
                    have hne : ¬ (x < d ∧ a = x ∧ b = y - 1) := by omega
                    simp [hne]
                · simp [hza]
            rw [s1RunRound_unfold]; dsimp only
            have hi0 : (fun i j => if i < d ∧ j < d then xor false (s1BasisB1 (.xCnot 1 x y t) false (.dataResetIdle i j t)) else false) = fun _ _ => false := by funext i j; simp [s1BasisB1]
            have hz0 : (fun a b => if s1IsZAnc d a b then s1BasisB1 (.xCnot 1 x y t) false (.zReset a b t) else false) = fun _ _ => false := by funext a b; simp [s1BasisB1]
            have hx0 : (fun a b => if s1IsXAnc d a b then s1BasisB1 (.xCnot 1 x y t) false (.xReset a b t) else false) = fun _ _ => false := by funext a b; simp [s1BasisB1]
            rw [hi0, hz0, hx0, hstep0, hstep1, hstep2, hstep3]
            refine Prod.ext (by
              funext a b; dsimp only
              by_cases h : a < d ∧ b < d
              · rw [if_pos h]; exact Bool.xor_false _
              · rw [if_neg h]; symm; simp [xD_hook]; omega) ?_
            funext a b; dsimp only [mZ_hook]
            have hneq : (S1LocTag.zMeas a b t == S1LocTag.xCnot 1 x y t) = false := rfl
            by_cases hza : s1IsZAnc d a b = true <;> simp [hza, s1BasisB1, hneq]
          have hstab : ∀ a b, s1IsZAnc d a b = true →
              s1ZStabData d xD_hook a b = decide (x < d ∧ ((a = x ∧ b = y - 1) ∨ (a = x ∧ b = y + 1))) := by
            intro a b hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza
            by_cases hxd : x < d
            · have hlt : (if 1 ≤ b then xD_hook (a - 1) (b - 1) else false) = decide (a = x + 1 ∧ b = y) := by
                by_cases hb1 : 1 ≤ b <;> dsimp only [xD_hook] <;> simp only [hb1, hxd, ↓reduceIte, Bool.true_and]
                · have h1 : (a - 1 = x ∧ b - 1 = y - 1) ↔ (a = x + 1 ∧ b = y) := by omega
                  have h2 : ¬ (a - 1 = x ∧ b - 1 = y) := by omega
                  simp [h1, h2]
                · have h1 : ¬ (a = x + 1 ∧ b = y) := by omega
                  simp [h1]
              have hrt : (if 1 ≤ b then xD_hook a (b - 1) else false) = decide (a = x ∧ b = y + 1) := by
                by_cases hb1 : 1 ≤ b <;> dsimp only [xD_hook] <;> simp only [hb1, hxd, ↓reduceIte, Bool.true_and]
                · have h1 : ¬ (a = x ∧ b - 1 = y - 1) := by omega
                  have h2 : (a = x ∧ b - 1 = y) ↔ (a = x ∧ b = y + 1) := by omega
                  simp [h1, h2]
                · have h2 : ¬ (a = x ∧ b = y + 1) := by omega
                  simp [h2]
              have hlb : (if b < d then xD_hook (a - 1) b else false) = decide (a = x + 1 ∧ b = y) := by
                by_cases hbd : b < d <;> dsimp only [xD_hook] <;> simp only [hbd, hxd, ↓reduceIte, Bool.true_and]
                · have h1 : ¬ (a - 1 = x ∧ b = y - 1) := by omega
                  have h2 : (a - 1 = x ∧ b = y) ↔ (a = x + 1 ∧ b = y) := by omega
                  simp [h1, h2]
                · have h2 : ¬ (a = x + 1 ∧ b = y) := by omega
                  simp [h2]
              have hrb : (if b < d then xD_hook a b else false) = decide (a = x ∧ b = y - 1) := by
                by_cases hbd : b < d <;> dsimp only [xD_hook] <;> simp only [hbd, hxd, ↓reduceIte, Bool.true_and]
                · have h2 : ¬ (a = x ∧ b = y) := by omega
                  simp [h2]
                · have h1 : ¬ (a = x ∧ b = y - 1) := by omega
                  simp [h1]
              unfold s1ZStabData; simp only [hza.1, hza.2.1, true_and]
              rw [hlt, hrt, hlb, hrb]
              simp only [hxd, true_and]
              by_cases c0 : a = x + 1 ∧ b = y <;> by_cases c1 : a = x ∧ b = y - 1 <;> by_cases c2 : a = x ∧ b = y + 1 <;> simp [c0, c1, c2] <;> omega
            · unfold s1ZStabData; dsimp only [xD_hook]; simp [hxd]
          have hiso := hround_isolated t htd (s1BasisB1 (.xCnot 1 x y t) false) (s1BasisB2 (.xCnot 1 x y t) false)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro i j hij; dsimp only [xD_hook]
                by_cases h2 : x < d ∧ i = x ∧ j = y - 1; · omega
                by_cases h3 : x < d ∧ i = x ∧ j = y; · omega
                simp_all)
          rw [hrr] at hiso
          have hcol0 : ∀ j, xD_hook 0 j = false := by
            intro j; dsimp only [xD_hook]
            have h0x : ¬ (0 = x) := by omega
            simp [h0x]
          have hlog0 : (List.range d).foldl (fun acc j => xor acc (xD_hook 0 j)) false = false := by
            have hfeq : (fun acc j => xor acc (xD_hook 0 j)) = (fun acc (_ : Nat) => xor acc false) := by
              funext acc j; rw [hcol0 j]
            rw [hfeq]
            have hfold0 : ∀ ls : List Nat, ls.foldl (fun acc (_ : Nat) => xor acc false) false = false := by
              intro ls; induction ls with | nil => rfl | cons _ r ih => rw [List.foldl_cons, Bool.xor_false]; exact ih
            exact hfold0 (List.range d)
          by_cases hxd : x < d
          · have hkv : s1EdgeValid d (5, x, y - 1, t) = true := by
              simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
            constructor
            · intro v; rw [hiso.1 v, s1PortEdgeKey]; simp only [hx1, hxd, and_self, ↓reduceIte]
              rw [s1KeySyndrome_of_valid d _ hkv v]
              by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
              · rw [s1Boundary_false_of_isZAnc d v hzv]
                simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, mZ_hook]
                rw [hstab _ _ hzv, s1EncodeV_beq_iff, s1EncodeV_beq_iff]
                have hy2 : y - 1 + 2 = y + 1 := by omega
                rw [hy2]
                by_cases ht1 : s1VertT d v = t
                · rw [ht1]; simp [hxd]
                · by_cases ht2 : s1VertT d v = t + 1
                  · rw [ht2]; simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hxd, true_and]
                    by_cases c1 : s1VertX d v = x ∧ s1VertY d v = y - 1 <;>
                    by_cases c2 : s1VertX d v = x ∧ s1VertY d v = y + 1 <;> simp [c1, c2] <;> omega
                  · simp [beq_false_of_ne ht1, beq_false_of_ne ht2, ht1, ht2]
              · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
                rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
            · rw [hiso.2, hlog0, s1PortEdgeKey]; simp only [hx1, hxd, and_self, ↓reduceIte]
              rw [s1KeyB1Parity_of_valid d _ hkv]
              simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode,
                beq_false_of_ne (by omega : x ≠ 0), Bool.false_and, Bool.xor_false]
          · constructor
            · intro v; rw [hiso.1 v, s1PortEdgeKey]; simp only [hxd, and_false, ↓reduceIte, s1KeySyndrome]
              by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
              · simp [hzv, mZ_hook, hstab _ _ hzv, hxd]
              · simp [hzv]
            · rw [hiso.2, hlog0, s1PortEdgeKey]; simp [hxd, s1KeyB1Parity]
        · -- l = 2: X(x, y) after localList2 (x < d) propagates ONLY to RB=(x, y) at localList3 → k = 1 at (x, y+1, t+1)
          have hxd : x < d := by unfold s1XNb at hnb; simp only [hx, ↓reduceIte] at hnb; split at hnb <;> simp_all
          have hrr : s1RunRound d (s1BasisB1 (.xCnot 2 x y t) false) (s1BasisB2 (.xCnot 2 x y t) false) t (fun _ _ => false) =
              (fun i j => decide (i = x ∧ j = y), fun _ _ => false) := by
            let ptX : Nat → Nat → Bool := fun a b => decide (a = x ∧ b = y)
            have hnl : ∀ l' xD xZ xX, l' ≠ 2 →
                s1StepLayer d (s1BasisB1 (.xCnot 2 x y t) false) (s1BasisB2 (.xCnot 2 x y t) false) t l' (xD, xZ, xX) = _ :=
              fun l' xD xZ xX hne => s1StepLayer_noiseless_gen d t l' _ _ xD xZ xX
                (by intros; rfl) (by intros; rfl)
                (by intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]
                    apply beq_false_of_ne; intro h; injection h; omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
            have hstep_zero : ∀ l', l' ≠ 2 →
                s1StepLayer d (s1BasisB1 (.xCnot 2 x y t) false) (s1BasisB2 (.xCnot 2 x y t) false) t l'
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) := by
              intro l' hne; rw [hnl l' _ _ _ hne]
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · funext i j; by_cases hij : i < d ∧ j < d
                · simp only [hij, ↓reduceIte]; cases s1DataXNb d l' i j with | none => rfl | some p => rcases p with ⟨u, v⟩; rfl
                · simp [hij]
              · funext a b; by_cases hza : s1IsZAnc d a b = true
                · simp only [hza, ↓reduceIte]; cases s1ZNb d l' a b with | none => rfl | some p => rcases p with ⟨u, v⟩; rfl
                · simp [hza]
              · funext a b; by_cases hxa : s1IsXAnc d a b = true <;> simp [hxa]
            have hstep2 : s1StepLayer d (s1BasisB1 (.xCnot 2 x y t) false) (s1BasisB2 (.xCnot 2 x y t) false) t 2
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
                (fun _ _ => false, fun _ _ => false, ptX) :=
              s1StepLayer_xCnot_ctrl d t 2 x y hx hnb
            have hstep3 : s1StepLayer d (s1BasisB1 (.xCnot 2 x y t) false) (s1BasisB2 (.xCnot 2 x y t) false) t 3
                (fun _ _ => false, fun _ _ => false, ptX) =
                (fun i j => decide (i = x ∧ j = y), fun _ _ => false, ptX) := by
              rw [hnl 3 _ _ _ (by omega)]
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · funext i j; dsimp only [ptX]
                by_cases hij : i < d ∧ j < d
                · simp only [hij, ↓reduceIte, s1DataXNb, Bool.false_xor]
                  by_cases h : i = x ∧ j = y
                  · rcases h with ⟨rfl, rfl⟩; simp [hx'.2.1, hx'.2.2.2]
                  · simp only [h, decide_false]
                    by_cases hc : (i + j) % 2 = 1 ∧ 1 ≤ j <;> simp [hc, h]
                · simp only [hij, ↓reduceIte]; by_cases h : i = x ∧ j = y <;> simp [h] <;> omega
              · funext a b; by_cases hza : s1IsZAnc d a b = true
                · simp only [hza, ↓reduceIte]; cases s1ZNb d 3 a b with | none => rfl | some p => rcases p with ⟨u, v⟩; rfl
                · simp [hza]
              · funext a b; dsimp only [ptX]; by_cases h : a = x ∧ b = y
                · rcases h with ⟨rfl, rfl⟩; simp [hx]
                · simp [h]
            rw [s1RunRound_unfold]; dsimp only
            have hi0 : (fun i j => if i < d ∧ j < d then xor false (s1BasisB1 (.xCnot 2 x y t) false (.dataResetIdle i j t)) else false) = fun _ _ => false := by funext i j; simp [s1BasisB1]
            have hz0 : (fun a b => if s1IsZAnc d a b then s1BasisB1 (.xCnot 2 x y t) false (.zReset a b t) else false) = fun _ _ => false := by funext a b; simp [s1BasisB1]
            have hx0 : (fun a b => if s1IsXAnc d a b then s1BasisB1 (.xCnot 2 x y t) false (.xReset a b t) else false) = fun _ _ => false := by funext a b; simp [s1BasisB1]
            rw [hi0, hz0, hx0, hstep_zero 0 (by omega), hstep_zero 1 (by omega), hstep2, hstep3]
            refine Prod.ext (by
              funext a b; dsimp only
              by_cases h : a < d ∧ b < d
              · rw [if_pos h]; exact Bool.xor_false _
              · rw [if_neg h]; symm; simp; omega) ?_
            funext a b; simp [s1BasisB1]
          have hiso := hround_isolated t htd (s1BasisB1 (.xCnot 2 x y t) false) (s1BasisB2 (.xCnot 2 x y t) false)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro i j hij; by_cases h : i = x ∧ j = y <;> simp [h] <;> omega)
          rw [hrr] at hiso
          have hkv : s1EdgeValid d (1, x, y + 1, t + 1) = true := by
            simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          constructor
          · intro v; rw [hiso.1 v, s1PortEdgeKey]; simp only [hxd, ↓reduceIte]
            rw [s1KeySyndrome_of_valid d _ hkv v]
            by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hzv]
              simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, Bool.xor_false]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              by_cases ht2 : s1VertT d v = t + 1
              · rw [ht2]; simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                rw [s1ZStabData_point d x y _ _ hxd hx'.2.2.1 hzv]
                rw [if_neg (by omega : ¬ ((x + y) % 2 = 0))]
                by_cases h1 : s1VertX d v = x ∧ s1VertY d v = y + 1 <;> simp [h1]
              · simp [beq_false_of_ne ht2, ht2]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
          · rw [hiso.2, s1PortEdgeKey]; simp only [hxd, ↓reduceIte]
            rw [s1KeyB1Parity_of_valid d _ hkv]
            have hlog := s1PhysLogicalZ_point d x y hx'.2.2.1
            unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hx0 : x = 0
            · subst hx0
              have hy2 : (y + 1) % 2 = 0 := by omega
              simp [hy2]
            · simp [hx0, beq_false_of_ne hx0]
        · -- l = 3: X(x, y) after localList3 does not touch any data qubit or Z-ancilla → 0 edges!
          have hrr : s1RunRound d (s1BasisB1 (.xCnot 3 x y t) false) (s1BasisB2 (.xCnot 3 x y t) false) t (fun _ _ => false) =
              (fun _ _ => false, fun _ _ => false) := by
            have hstep_zero : ∀ l', l' ≠ 3 →
                s1StepLayer d (s1BasisB1 (.xCnot 3 x y t) false) (s1BasisB2 (.xCnot 3 x y t) false) t l'
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) := by
              intro l' hne
              rw [s1StepLayer_noiseless_gen d t l' _ _ _ _ _
                (by intros; rfl) (by intros; rfl)
                (by intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]
                    apply beq_false_of_ne; intro h; injection h; omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)]
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · funext i j; by_cases hij : i < d ∧ j < d
                · simp only [hij, ↓reduceIte]; cases s1DataXNb d l' i j with | none => rfl | some p => rcases p with ⟨u, v⟩; rfl
                · simp [hij]
              · funext a b; by_cases hza : s1IsZAnc d a b = true
                · simp only [hza, ↓reduceIte]; cases s1ZNb d l' a b with | none => rfl | some p => rcases p with ⟨u, v⟩; rfl
                · simp [hza]
              · funext a b; by_cases hxa : s1IsXAnc d a b = true <;> simp [hxa]
            have hstep3 : s1StepLayer d (s1BasisB1 (.xCnot 3 x y t) false) (s1BasisB2 (.xCnot 3 x y t) false) t 3
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
                (fun _ _ => false, fun _ _ => false, fun a b => decide (a = x ∧ b = y)) :=
              s1StepLayer_xCnot_ctrl d t 3 x y hx hnb
            rw [s1RunRound_unfold]; dsimp only
            have hi0 : (fun i j => if i < d ∧ j < d then xor false (s1BasisB1 (.xCnot 3 x y t) false (.dataResetIdle i j t)) else false) = fun _ _ => false := by funext i j; simp [s1BasisB1]
            have hz0 : (fun a b => if s1IsZAnc d a b then s1BasisB1 (.xCnot 3 x y t) false (.zReset a b t) else false) = fun _ _ => false := by funext a b; simp [s1BasisB1]
            have hx0 : (fun a b => if s1IsXAnc d a b then s1BasisB1 (.xCnot 3 x y t) false (.xReset a b t) else false) = fun _ _ => false := by funext a b; simp [s1BasisB1]
            rw [hi0, hz0, hx0, hstep_zero 0 (by omega), hstep_zero 1 (by omega), hstep_zero 2 (by omega), hstep3]
            refine Prod.ext (by funext a b; simp [s1BasisB1]) ?_
            funext a b; simp [s1BasisB1]
          have hiso := hround_isolated t htd (s1BasisB1 (.xCnot 3 x y t) false) (s1BasisB2 (.xCnot 3 x y t) false)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intros; rfl)
          rw [hrr] at hiso
          have hpk : s1PortEdgeKey d (.xCnot 3 x y t) false = none := rfl
          constructor
          · intro v; rw [hiso.1 v, hpk]; simp only [s1KeySyndrome]; simp [s1ZStabData]
          · rw [hiso.2, hpk]; simp only [s1KeyB1Parity]
            have hfold0 : ∀ ls : List Nat, ls.foldl (fun acc (_ : Nat) => xor acc false) false = false := by
              intro ls; induction ls with | nil => rfl | cons _ r ih => rw [List.foldl_cons, Bool.xor_false]; exact ih
            exact hfold0 (List.range d)
      · -- port = true: target data qubit fault after layer l of xCnot
        rcases hl with rfl | rfl | rfl | rfl
        · -- l = 0: D(x-1, y-1) (odd) after localList0 → hits Z(x-1, y) at localList1 and Z(x, y-1) at localList2 → k = 1 at (x-1, y, t)
          have hx1 : 1 ≤ x := by unfold s1XNb at hnb; simp only [hx, ↓reduceIte] at hnb; split at hnb <;> simp_all
          have hrr : s1RunRound d (s1BasisB1 (.xCnot 0 x y t) true) (s1BasisB2 (.xCnot 0 x y t) true) t (fun _ _ => false) =
              (fun i j => decide (i = x - 1 ∧ j = y - 1),
               fun a b => if s1IsZAnc d a b then s1ZStabData d (fun i j => decide (i = x - 1 ∧ j = y - 1)) a b else false) := by
            have hstep0 : s1StepLayer d (s1BasisB1 (.xCnot 0 x y t) true) (s1BasisB2 (.xCnot 0 x y t) true) t 0
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
                (fun i j => decide (i = x - 1 ∧ j = y - 1), fun _ _ => false, fun _ _ => false) :=
              s1StepLayer_xCnot_tgt d t 0 x y (x - 1) (y - 1) (by omega) (by omega)
                (by simp [s1DataXNb, (by omega : x - 1 < d), (by omega : y - 1 < d),
                          (by omega : (x - 1 + (y - 1)) % 2 = 1), (by omega : y - 1 + 1 = y),
                          hx'.2.2.1, (by omega : x - 1 + 1 = x)])
                (by intro i j hi hj hdx; simp only [s1DataXNb, hi, hj, and_self, ↓reduceIte] at hdx; split at hdx
                    · injection hdx with hp; injection hp with h1 h2; omega
                    · contradiction)
            rw [s1RunRound_single_data_after d t 0 (x - 1) (y - 1) _ _ (by omega) (by omega) (by omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro l' hne; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intros; rfl
                    · intros; rfl
                    · intros; rfl
                    · intro a b; simp only [s1BasisB2, Bool.true_and]
                      apply beq_false_of_ne; intro h; injection h; omega
                    all_goals intros; rfl)
                hstep0]
            refine Prod.ext rfl ?_
            funext a b
            by_cases hza : s1IsZAnc d a b = true
            · simp only [hza, ↓reduceIte, (by omega : 0 < 1), (by omega : 0 < 2), (by omega : 0 < 3)]
              have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
              rw [s1ZStabData_point d (x - 1) (y - 1) a b (by omega) (by omega) hza]
              rw [if_neg (by omega : ¬ ((x - 1 + (y - 1)) % 2 = 0))]
              simp only [(by omega : x - 1 + 1 = x), (by omega : y - 1 + 1 = y)]
              unfold s1ZNb; simp only [hza, ↓reduceIte]
              have h3 : ¬ (a = x - 1 ∧ b = y - 1) := by omega
              by_cases hb1 : 1 ≤ b <;> by_cases hbd : b < d <;>
              simp only [hb1, hbd, ↓reduceIte, Bool.xor_false, Bool.false_xor, h3, decide_false]
              · have h1 : (a = x - 1 ∧ b - 1 = y - 1) ↔ (a = x - 1 ∧ b = y) := by omega
                have h2 : (a - 1 = x - 1 ∧ b = y - 1) ↔ (a = x ∧ b = y - 1) := by omega
                simp only [h1, h2]
                by_cases c1 : a = x - 1 ∧ b = y <;> by_cases c2 : a = x ∧ b = y - 1 <;> simp [c1, c2] <;> omega
              · have h1 : (a = x - 1 ∧ b - 1 = y - 1) ↔ (a = x - 1 ∧ b = y) := by omega
                have h2 : ¬ (a = x ∧ b = y - 1) := by omega
                simp [h1, h2]
              · have h1 : ¬ (a = x - 1 ∧ b = y) := by omega
                have h2 : (a - 1 = x - 1 ∧ b = y - 1) ↔ (a = x ∧ b = y - 1) := by omega
                simp [h1, h2]
              · have h1 : ¬ (a = x - 1 ∧ b = y) := by omega
                have h2 : ¬ (a = x ∧ b = y - 1) := by omega
                simp [h1, h2]
            · simp [hza]
          have hiso := hround_isolated t htd (s1BasisB1 (.xCnot 0 x y t) true) (s1BasisB2 (.xCnot 0 x y t) true)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro i j hij; by_cases h : i = x - 1 ∧ j = y - 1 <;> simp [h] <;> omega)
          rw [hrr] at hiso
          have hkv : s1EdgeValid d (1, x - 1, y, t) = true := by
            simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          constructor
          · intro v; rw [hiso.1 v, s1PortEdgeKey]; simp only [hx1, ↓reduceIte]
            rw [s1KeySyndrome_of_valid d _ hkv v]
            by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hzv]
              simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, Bool.xor_self]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              have hx1' : x - 1 + 1 = x := by omega
              rw [hx1']
              by_cases ht1 : s1VertT d v = t
              · rw [ht1]; simp only [beq_self_eq_true, ↓reduceIte]
                rw [s1ZStabData_point d (x - 1) (y - 1) _ _ (by omega) (by omega) hzv]
                rw [if_neg (by omega : ¬ ((x - 1 + (y - 1)) % 2 = 0))]
                simp only [hx1', (by omega : y - 1 + 1 = y)]
                by_cases h1 : s1VertX d v = x - 1 ∧ s1VertY d v = y <;> simp [h1]
              · simp [beq_false_of_ne ht1, ht1]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
          · rw [hiso.2, s1PortEdgeKey]; simp only [hx1, ↓reduceIte]
            rw [s1KeyB1Parity_of_valid d _ hkv]
            have hlog := s1PhysLogicalZ_point d (x - 1) (y - 1) (by omega)
            unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hx1' : x - 1 = 0
            · have hy2 : y % 2 = 0 := by omega
              simp [hx1', hy2]
            · simp [hx1', beq_false_of_ne hx1']
        · -- l = 1: D(x-1, y) (even) after localList1 → hits Z(x-1, y) at localList3 (t) and Z(x, y+1) at t+1 → k = 3 at (x-1, y, t)
          have hx1 : 1 ≤ x := by unfold s1XNb at hnb; simp only [hx, ↓reduceIte] at hnb; split at hnb <;> simp_all
          have hrr : s1RunRound d (s1BasisB1 (.xCnot 1 x y t) true) (s1BasisB2 (.xCnot 1 x y t) true) t (fun _ _ => false) =
              (fun i j => decide (i = x - 1 ∧ j = y),
               fun a b => if s1IsZAnc d a b then decide (a = x - 1 ∧ b = y) else false) := by
            have hstep1 : s1StepLayer d (s1BasisB1 (.xCnot 1 x y t) true) (s1BasisB2 (.xCnot 1 x y t) true) t 1
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
                (fun i j => decide (i = x - 1 ∧ j = y), fun _ _ => false, fun _ _ => false) :=
              s1StepLayer_xCnot_tgt d t 1 x y (x - 1) y (by omega) hx'.2.2.1
                (by simp [s1DataXNb, (by omega : x - 1 < d), hx'.2.2.1, hx'.2.1,
                          (by omega : (x - 1 + y) % 2 = 0), (by omega : x - 1 + 1 = x)])
                (by intro i j hi hj hdx; simp only [s1DataXNb, hi, hj, and_self, ↓reduceIte] at hdx; split at hdx
                    · injection hdx with hp; injection hp with h1 h2; omega
                    · contradiction)
            rw [s1RunRound_single_data_after d t 1 (x - 1) y _ _ (by omega) hx'.2.2.1 (by omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro l' hne; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intros; rfl
                    · intros; rfl
                    · intros; rfl
                    · intro a b; simp only [s1BasisB2, Bool.true_and]
                      apply beq_false_of_ne; intro h; injection h; omega
                    all_goals intros; rfl)
                hstep1]
            refine Prod.ext rfl ?_
            funext a b
            by_cases hza : s1IsZAnc d a b = true
            · simp only [hza, ↓reduceIte, (by omega : ¬ (1 < 1)), (by omega : 1 < 2), (by omega : 1 < 3), Bool.false_xor]
              have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
              unfold s1ZNb; simp only [hza, ↓reduceIte]
              by_cases hb1 : 1 ≤ b <;> by_cases hbd : b < d <;>
              simp only [hb1, hbd, ↓reduceIte, Bool.xor_false, Bool.false_xor] <;>
              by_cases hab : a = x - 1 ∧ b = y <;> simp [hab] <;> omega
            · simp [hza]
          have hiso := hround_isolated t htd (s1BasisB1 (.xCnot 1 x y t) true) (s1BasisB2 (.xCnot 1 x y t) true)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro i j hij; by_cases h : i = x - 1 ∧ j = y <;> simp [h] <;> omega)
          rw [hrr] at hiso
          have hkv : s1EdgeValid d (3, x - 1, y, t) = true := by
            simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          constructor
          · intro v; rw [hiso.1 v, s1PortEdgeKey]; simp only [hx1, ↓reduceIte]
            rw [s1KeySyndrome_of_valid d _ hkv v]
            by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hzv]
              simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              have hx1' : x - 1 + 1 = x := by omega
              rw [hx1']
              by_cases ht1 : s1VertT d v = t
              · rw [ht1]; simp
              · by_cases ht2 : s1VertT d v = t + 1
                · rw [ht2]
                  simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                  rw [s1ZStabData_point d (x - 1) y _ _ (by omega) hx'.2.2.1 hzv]
                  simp only [(by omega : (x - 1 + y) % 2 = 0), ↓reduceIte, hx1']
                  by_cases h1 : s1VertX d v = x - 1 ∧ s1VertY d v = y <;>
                  by_cases h2 : s1VertX d v = x ∧ s1VertY d v = y + 1 <;> simp [h1, h2] <;> omega
                · simp [beq_false_of_ne ht1, beq_false_of_ne ht2, ht1, ht2]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
          · rw [hiso.2, s1PortEdgeKey]; simp only [hx1, ↓reduceIte]
            rw [s1KeyB1Parity_of_valid d _ hkv]
            have hlog := s1PhysLogicalZ_point d (x - 1) y hx'.2.2.1
            unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hx1' : x - 1 = 0
            · have hy2 : y % 2 = 0 := by omega
              simp [hx1', hy2]
            · simp [hx1', beq_false_of_ne hx1']
        · -- l = 2: D(x, y-1) (even) after localList2 → hits Z(x, y-1) at localList3 (t) and Z(x+1, y) at t+1 → k = 3 at (x, y-1, t)
          have hxd : x < d := by unfold s1XNb at hnb; simp only [hx, ↓reduceIte] at hnb; split at hnb <;> simp_all
          have hrr : s1RunRound d (s1BasisB1 (.xCnot 2 x y t) true) (s1BasisB2 (.xCnot 2 x y t) true) t (fun _ _ => false) =
              (fun i j => decide (i = x ∧ j = y - 1),
               fun a b => if s1IsZAnc d a b then decide (a = x ∧ b = y - 1) else false) := by
            have hstep2 : s1StepLayer d (s1BasisB1 (.xCnot 2 x y t) true) (s1BasisB2 (.xCnot 2 x y t) true) t 2
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
                (fun i j => decide (i = x ∧ j = y - 1), fun _ _ => false, fun _ _ => false) :=
              s1StepLayer_xCnot_tgt d t 2 x y x (y - 1) hxd (by omega)
                (by simp [s1DataXNb, hxd, (by omega : y - 1 < d), (by omega : (x + (y - 1)) % 2 = 0),
                          (by omega : y - 1 + 1 = y), hx'.2.2.1])
                (by intro i j hi hj hdx; simp only [s1DataXNb, hi, hj, and_self, ↓reduceIte] at hdx; split at hdx
                    · injection hdx with hp; injection hp with h1 h2; omega
                    · contradiction)
            rw [s1RunRound_single_data_after d t 2 x (y - 1) _ _ hxd (by omega) (by omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro l' hne; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intros; rfl
                    · intros; rfl
                    · intros; rfl
                    · intro a b; simp only [s1BasisB2, Bool.true_and]
                      apply beq_false_of_ne; intro h; injection h; omega
                    all_goals intros; rfl)
                hstep2]
            refine Prod.ext rfl ?_
            funext a b
            by_cases hza : s1IsZAnc d a b = true
            · simp only [hza, ↓reduceIte, (by omega : ¬ (2 < 1)), (by omega : ¬ (2 < 2)), (by omega : 2 < 3), Bool.false_xor]
              have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
              unfold s1ZNb; simp only [hza, ↓reduceIte]
              by_cases hb1 : 1 ≤ b <;> by_cases hbd : b < d <;>
              simp only [hb1, hbd, ↓reduceIte, Bool.xor_false, Bool.false_xor] <;>
              by_cases hab : a = x ∧ b = y - 1 <;> simp [hab] <;> omega
            · simp [hza]
          have hiso := hround_isolated t htd (s1BasisB1 (.xCnot 2 x y t) true) (s1BasisB2 (.xCnot 2 x y t) true)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro i j hij; by_cases h : i = x ∧ j = y - 1 <;> simp [h] <;> omega)
          rw [hrr] at hiso
          have hkv : s1EdgeValid d (3, x, y - 1, t) = true := by
            simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          constructor
          · intro v; rw [hiso.1 v, s1PortEdgeKey]; simp only [hxd, ↓reduceIte]
            rw [s1KeySyndrome_of_valid d _ hkv v]
            by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hzv]
              simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              have hy1' : y - 1 + 1 = y := by omega
              rw [hy1']
              by_cases ht1 : s1VertT d v = t
              · rw [ht1]; simp
              · by_cases ht2 : s1VertT d v = t + 1
                · rw [ht2]
                  simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                  rw [s1ZStabData_point d x (y - 1) _ _ hxd (by omega) hzv]
                  simp only [(by omega : (x + (y - 1)) % 2 = 0), ↓reduceIte, hy1']
                  by_cases h1 : s1VertX d v = x ∧ s1VertY d v = y - 1 <;>
                  by_cases h2 : s1VertX d v = x + 1 ∧ s1VertY d v = y <;> simp [h1, h2] <;> omega
                · simp [beq_false_of_ne ht1, beq_false_of_ne ht2, ht1, ht2]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
          · rw [hiso.2, s1PortEdgeKey]; simp only [hxd, ↓reduceIte]
            rw [s1KeyB1Parity_of_valid d _ hkv]
            have hlog := s1PhysLogicalZ_point d x (y - 1) (by omega)
            unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hx0 : x = 0
            · subst hx0
              have hy2 : (y - 1) % 2 = 0 := by omega
              simp [hy2]
            · simp [hx0, beq_false_of_ne hx0]
        · -- l = 3: D(x, y) (odd) after localList3 → misses both at round t, hits both at t+1 → k = 1 at (x, y+1, t+1)
          have hxd : x < d := by unfold s1XNb at hnb; simp only [hx, ↓reduceIte] at hnb; split at hnb <;> simp_all
          have hrr : s1RunRound d (s1BasisB1 (.xCnot 3 x y t) true) (s1BasisB2 (.xCnot 3 x y t) true) t (fun _ _ => false) =
              (fun i j => decide (i = x ∧ j = y), fun _ _ => false) := by
            have hstep3 : s1StepLayer d (s1BasisB1 (.xCnot 3 x y t) true) (s1BasisB2 (.xCnot 3 x y t) true) t 3
                (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
                (fun i j => decide (i = x ∧ j = y), fun _ _ => false, fun _ _ => false) :=
              s1StepLayer_xCnot_tgt d t 3 x y x y hxd hx'.2.2.1
                (by simp [s1DataXNb, hxd, hx'.2.2.1, hx'.2.1, hx'.2.2.2])
                (by intro i j hi hj hdx; simp only [s1DataXNb, hi, hj, and_self, ↓reduceIte] at hdx; split at hdx
                    · injection hdx with hp; injection hp with h1 h2; exact ⟨h1, h2⟩
                    · contradiction)
            rw [s1RunRound_single_data_after d t 3 x y _ _ hxd hx'.2.2.1 (by omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro l' hne; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intros; rfl
                    · intros; rfl
                    · intros; rfl
                    · intro a b; simp only [s1BasisB2, Bool.true_and]
                      apply beq_false_of_ne; intro h; injection h; omega
                    all_goals intros; rfl)
                hstep3]
            refine Prod.ext rfl ?_
            funext a b; simp
          have hiso := hround_isolated t htd (s1BasisB1 (.xCnot 3 x y t) true) (s1BasisB2 (.xCnot 3 x y t) true)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro i j hij; by_cases h : i = x ∧ j = y <;> simp [h] <;> omega)
          rw [hrr] at hiso
          have hkv : s1EdgeValid d (1, x, y + 1, t + 1) = true := by
            simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          constructor
          · intro v; rw [hiso.1 v, s1PortEdgeKey]; simp only [hxd, ↓reduceIte]
            rw [s1KeySyndrome_of_valid d _ hkv v]
            by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
            · rw [s1Boundary_false_of_isZAnc d v hzv]
              simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, Bool.xor_false]
              rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
              by_cases ht2 : s1VertT d v = t + 1
              · rw [ht2]; simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                rw [s1ZStabData_point d x y _ _ hxd hx'.2.2.1 hzv]
                rw [if_neg (by omega : ¬ ((x + y) % 2 = 0))]
                by_cases h1 : s1VertX d v = x ∧ s1VertY d v = y + 1 <;> simp [h1]
              · simp [beq_false_of_ne ht2, ht2]
            · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
              rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
          · rw [hiso.2, s1PortEdgeKey]; simp only [hxd, ↓reduceIte]
            rw [s1KeyB1Parity_of_valid d _ hkv]
            have hlog := s1PhysLogicalZ_point d x y hx'.2.2.1
            unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
            simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
            by_cases hx0 : x = 0
            · subst hx0
              have hy2 : (y + 1) % 2 = 0 := by omega
              simp [hy2]
            · simp [hx0, beq_false_of_ne hx0]
  | dataLayerIdle l i j t =>
      cases port
      · simp only [s1LocValid, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hval
        obtain ⟨⟨⟨hl4, hi, hj, htd⟩, hdz⟩, hdx⟩ := hval
        have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
        have hstep_idle : ∀ l₀ : Nat, l₀ < 4 →
            s1DataZNb d l₀ i j = none → s1DataXNb d l₀ i j = none →
            s1StepLayer d (s1BasisB1 (.dataLayerIdle l₀ i j t) false) (s1BasisB2 (.dataLayerIdle l₀ i j t) false) t l₀
              (fun _ _ => false, fun _ _ => false, fun _ _ => false) =
              (fun a b => decide (a = i ∧ b = j), fun _ _ => false, fun _ _ => false) := by
          intro l₀ _ hdz' hdx'
          unfold s1StepLayer
          simp only [s1BasisB1, s1BasisB2, Bool.not_false, Bool.true_and, Bool.false_and,
            Bool.false_xor, Bool.xor_false, ite_self]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · funext a b
            by_cases h : a = i ∧ b = j
            · rcases h with ⟨rfl, rfl⟩; simp [hi, hj, hdz', hdx']
            · simp only [h, decide_false]
              by_cases hab : a < d ∧ b < d
              · simp only [hab, ↓reduceIte]
                have hne : (S1LocTag.dataLayerIdle l₀ a b t == S1LocTag.dataLayerIdle l₀ i j t) = false := by
                  apply beq_false_of_ne; intro he; injection he with _ h1 h2 _; exact h ⟨h1, h2⟩
                cases s1DataXNb d l₀ a b with
                | none =>
                  cases s1DataZNb d l₀ a b with
                  | none => simp [hne]
                  | some p => rcases p with ⟨u, v⟩; rfl
                | some p1 =>
                  rcases p1 with ⟨u1, v1⟩
                  cases s1DataZNb d l₀ a b with
                  | none => simp [hne]
                  | some p => rcases p with ⟨u, v⟩; rfl
              · simp [hab]
          · funext a b; by_cases hza : s1IsZAnc d a b = true
            · simp only [hza, ↓reduceIte]; cases s1ZNb d l₀ a b with | none => rfl | some p => rcases p with ⟨u, v⟩; rfl
            · simp [hza]
          · funext a b; by_cases hxa : s1IsXAnc d a b = true <;> simp [hxa]
        rcases hl with rfl | rfl | rfl | rfl
        · -- l = 0: even (i, j) → k = 3 at (i, j, t); odd (i, j) → k = 1 at (i, j+1, t)
          have hrr : s1RunRound d (s1BasisB1 (.dataLayerIdle 0 i j t) false) (s1BasisB2 (.dataLayerIdle 0 i j t) false) t (fun _ _ => false) =
              (fun a b => decide (a = i ∧ b = j),
               fun a b => if s1IsZAnc d a b then
                 if (i + j) % 2 = 0 then decide (a = i ∧ b = j)
                 else s1ZStabData d (fun p q => decide (p = i ∧ q = j)) a b
               else false) := by
            rw [s1RunRound_single_data_after d t 0 i j _ _ hi hj (by omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro l' hne; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intros; rfl
                    · intros; rfl
                    · intros; rfl
                    · intros; rfl
                    · intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]
                      apply beq_false_of_ne; intro h; injection h; omega
                    all_goals intros; rfl)
                (hstep_idle 0 (by omega) hdz hdx)]
            refine Prod.ext rfl ?_
            funext a b
            by_cases hza : s1IsZAnc d a b = true
            · simp only [hza, ↓reduceIte, (by omega : 0 < 1), (by omega : 0 < 2), (by omega : 0 < 3)]
              have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
              unfold s1ZNb; simp only [hza, ↓reduceIte]
              by_cases hev : (i + j) % 2 = 0
              · simp only [hev, ↓reduceIte]
                have h2 : ¬ (a - 1 = i ∧ b = j) := by omega
                by_cases hb1 : 1 ≤ b <;> by_cases hbd : b < d <;>
                simp only [hb1, hbd, ↓reduceIte, Bool.xor_false, Bool.false_xor]
                · have h1 : ¬ (a = i ∧ b - 1 = j) := by omega
                  simp [h1, h2]
                · have h1 : ¬ (a = i ∧ b - 1 = j) := by omega
                  have h3 : ¬ (a = i ∧ b = j) := by omega
                  simp [h1, h3]
                · simp [h2]
                · have h3 : ¬ (a = i ∧ b = j) := by omega
                  simp [h3]
              · simp only [hev, ↓reduceIte]
                rw [s1ZStabData_point d i j a b hi hj hza]; simp only [hev, ↓reduceIte]
                have h3 : ¬ (a = i ∧ b = j) := by omega
                by_cases hb1 : 1 ≤ b <;> by_cases hbd : b < d <;>
                simp only [hb1, hbd, ↓reduceIte, Bool.xor_false, Bool.false_xor, h3, decide_false]
                · have h1 : (a = i ∧ b - 1 = j) ↔ (a = i ∧ b = j + 1) := by omega
                  have h2 : (a - 1 = i ∧ b = j) ↔ (a = i + 1 ∧ b = j) := by omega
                  simp only [h1, h2]
                  by_cases c1 : a = i ∧ b = j + 1 <;> by_cases c2 : a = i + 1 ∧ b = j <;> simp [c1, c2] <;> omega
                · have h1 : (a = i ∧ b - 1 = j) ↔ (a = i ∧ b = j + 1) := by omega
                  have h2 : ¬ (a = i + 1 ∧ b = j) := by omega
                  simp [h1, h2]
                · have h1 : ¬ (a = i ∧ b = j + 1) := by omega
                  have h2 : (a - 1 = i ∧ b = j) ↔ (a = i + 1 ∧ b = j) := by omega
                  simp [h1, h2]
                · have h1 : ¬ (a = i ∧ b = j + 1) := by omega
                  have h2 : ¬ (a = i + 1 ∧ b = j) := by omega
                  simp [h1, h2]
            · simp [hza]
          have hiso := hround_isolated t htd (s1BasisB1 (.dataLayerIdle 0 i j t) false) (s1BasisB2 (.dataLayerIdle 0 i j t) false)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro a b hab; by_cases h : a = i ∧ b = j <;> simp [h] <;> omega)
          rw [hrr] at hiso
          by_cases hev : (i + j) % 2 = 0
          · have hk : s1PortEdgeKey d (.dataLayerIdle 0 i j t) false = some (3, i, j, t) := by simp [s1PortEdgeKey, hev]
            have hkv : s1EdgeValid d (3, i, j, t) = true := by simp [s1EdgeValid, hev, hi, hj, htd]
            constructor
            · intro v; rw [hiso.1 v, hk, s1KeySyndrome_of_valid d _ hkv v]
              by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
              · rw [s1Boundary_false_of_isZAnc d v hzv]; simp only [hzv, hev, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true]
                rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
                by_cases ht1 : s1VertT d v = t
                · rw [ht1]; simp
                · by_cases ht2 : s1VertT d v = t + 1
                  · rw [ht2]; simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                    rw [s1ZStabData_point d i j _ _ hi hj hzv]; simp only [hev, ↓reduceIte]
                    by_cases h1 : s1VertX d v = i ∧ s1VertY d v = j <;>
                    by_cases h2 : s1VertX d v = i + 1 ∧ s1VertY d v = j + 1 <;> simp [h1, h2] <;> omega
                  · simp [beq_false_of_ne ht1, beq_false_of_ne ht2, ht1, ht2]
              · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
                rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
            · rw [hiso.2, hk, s1KeyB1Parity_of_valid d _ hkv]
              have hlog := s1PhysLogicalZ_point d i j hj; unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
              simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
              by_cases hi0 : i = 0
              · subst hi0
                have hj2 : j % 2 = 0 := by omega
                simp [hj2]
              · simp [hi0, beq_false_of_ne hi0]
          · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
            have hk : s1PortEdgeKey d (.dataLayerIdle 0 i j t) false = some (1, i, j + 1, t) := by simp [s1PortEdgeKey, hmod]
            have hkv : s1EdgeValid d (1, i, j + 1, t) = true := by
              simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
            constructor
            · intro v; rw [hiso.1 v, hk, s1KeySyndrome_of_valid d _ hkv v]
              by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
              · rw [s1Boundary_false_of_isZAnc d v hzv]; simp only [hzv, hev, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, Bool.xor_self]
                rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
                by_cases ht1 : s1VertT d v = t
                · rw [ht1]; simp only [beq_self_eq_true, ↓reduceIte]
                  rw [s1ZStabData_point d i j _ _ hi hj hzv]; simp [hev]
                · simp [beq_false_of_ne ht1, ht1]
              · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
                rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
            · rw [hiso.2, hk, s1KeyB1Parity_of_valid d _ hkv]
              have hlog := s1PhysLogicalZ_point d i j hj; unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
              simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
              by_cases hi0 : i = 0
              · subst hi0
                have hj2 : (j + 1) % 2 = 0 := by omega
                simp [hj2]
              · simp [hi0, beq_false_of_ne hi0]
        · -- l = 1: even (i, j) → k = 3 at (i, j, t); odd (i, j) → k = 4 at (i, j+1, t)
          have hrr : s1RunRound d (s1BasisB1 (.dataLayerIdle 1 i j t) false) (s1BasisB2 (.dataLayerIdle 1 i j t) false) t (fun _ _ => false) =
              (fun a b => decide (a = i ∧ b = j),
               fun a b => if s1IsZAnc d a b then
                 if (i + j) % 2 = 0 then decide (a = i ∧ b = j)
                 else decide (a = i + 1 ∧ b = j)
               else false) := by
            rw [s1RunRound_single_data_after d t 1 i j _ _ hi hj (by omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro l' hne; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intros; rfl
                    · intros; rfl
                    · intros; rfl
                    · intros; rfl
                    · intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]
                      apply beq_false_of_ne; intro h; injection h; omega
                    all_goals intros; rfl)
                (hstep_idle 1 (by omega) hdz hdx)]
            refine Prod.ext rfl ?_
            funext a b
            by_cases hza : s1IsZAnc d a b = true
            · simp only [hza, ↓reduceIte, (by omega : ¬ (1 < 1)), (by omega : 1 < 2), (by omega : 1 < 3), Bool.false_xor]
              have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
              unfold s1ZNb; simp only [hza, ↓reduceIte]
              by_cases hev : (i + j) % 2 = 0
              · simp only [hev, ↓reduceIte]
                by_cases hb1 : 1 ≤ b <;> by_cases hbd : b < d <;>
                simp only [hb1, hbd, ↓reduceIte, Bool.xor_false, Bool.false_xor] <;>
                by_cases hab : a = i ∧ b = j <;> simp [hab] <;> omega
              · simp only [hev, ↓reduceIte]
                have h3 : decide (a = i ∧ b = j) = false := decide_eq_false (by omega)
                by_cases hb1 : 1 ≤ b <;> by_cases hbd : b < d <;>
                simp only [hb1, hbd, ↓reduceIte, h3, Bool.xor_false, Bool.false_xor]
                · have h2 : (a - 1 = i ∧ b = j) ↔ (a = i + 1 ∧ b = j) := by omega
                  simp [h2]
                · have h2 : ¬ (a = i + 1 ∧ b = j) := by omega
                  simp [h2]
                · have h2 : (a - 1 = i ∧ b = j) ↔ (a = i + 1 ∧ b = j) := by omega
                  simp [h2]
                · have h2 : ¬ (a = i + 1 ∧ b = j) := by omega
                  simp [h2]
            · simp [hza]
          have hiso := hround_isolated t htd (s1BasisB1 (.dataLayerIdle 1 i j t) false) (s1BasisB2 (.dataLayerIdle 1 i j t) false)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro a b hab; by_cases h : a = i ∧ b = j <;> simp [h] <;> omega)
          rw [hrr] at hiso
          by_cases hev : (i + j) % 2 = 0
          · have hk : s1PortEdgeKey d (.dataLayerIdle 1 i j t) false = some (3, i, j, t) := by simp [s1PortEdgeKey, hev]
            have hkv : s1EdgeValid d (3, i, j, t) = true := by simp [s1EdgeValid, hev, hi, hj, htd]
            constructor
            · intro v; rw [hiso.1 v, hk, s1KeySyndrome_of_valid d _ hkv v]
              by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
              · rw [s1Boundary_false_of_isZAnc d v hzv]; simp only [hzv, hev, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true]
                rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
                by_cases ht1 : s1VertT d v = t
                · rw [ht1]; simp
                · by_cases ht2 : s1VertT d v = t + 1
                  · rw [ht2]; simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                    rw [s1ZStabData_point d i j _ _ hi hj hzv]; simp only [hev, ↓reduceIte]
                    by_cases h1 : s1VertX d v = i ∧ s1VertY d v = j <;>
                    by_cases h2 : s1VertX d v = i + 1 ∧ s1VertY d v = j + 1 <;> simp [h1, h2] <;> omega
                  · simp [beq_false_of_ne ht1, beq_false_of_ne ht2, ht1, ht2]
              · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
                rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
            · rw [hiso.2, hk, s1KeyB1Parity_of_valid d _ hkv]
              have hlog := s1PhysLogicalZ_point d i j hj; unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
              simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
              by_cases hi0 : i = 0
              · subst hi0
                have hj2 : j % 2 = 0 := by omega
                simp [hj2]
              · simp [hi0, beq_false_of_ne hi0]
          · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
            have hk : s1PortEdgeKey d (.dataLayerIdle 1 i j t) false = some (4, i, j + 1, t) := by simp [s1PortEdgeKey, hmod]
            have hkv : s1EdgeValid d (4, i, j + 1, t) = true := by
              simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
            constructor
            · intro v; rw [hiso.1 v, hk, s1KeySyndrome_of_valid d _ hkv v]
              by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
              · rw [s1Boundary_false_of_isZAnc d v hzv]; simp only [hzv, hev, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true]
                rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
                by_cases ht1 : s1VertT d v = t
                · rw [ht1]; simp
                · by_cases ht2 : s1VertT d v = t + 1
                  · rw [ht2]; simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                    rw [s1ZStabData_point d i j _ _ hi hj hzv]; simp only [hev, ↓reduceIte]
                    by_cases h1 : s1VertX d v = i ∧ s1VertY d v = j + 1 <;>
                    by_cases h2 : s1VertX d v = i + 1 ∧ s1VertY d v = j <;> simp [h1, h2] <;> omega
                  · simp [beq_false_of_ne ht1, beq_false_of_ne ht2, ht1, ht2]
              · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
                rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
            · rw [hiso.2, hk, s1KeyB1Parity_of_valid d _ hkv]
              have hlog := s1PhysLogicalZ_point d i j hj; unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
              simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
              by_cases hi0 : i = 0
              · subst hi0
                have hj2 : (j + 1) % 2 = 0 := by omega
                simp [hj2]
              · simp [hi0, beq_false_of_ne hi0]
        · -- l = 2: even (i, j) → k = 3 at (i, j, t); odd (i, j) → k = 1 at (i, j+1, t+1)
          have hrr : s1RunRound d (s1BasisB1 (.dataLayerIdle 2 i j t) false) (s1BasisB2 (.dataLayerIdle 2 i j t) false) t (fun _ _ => false) =
              (fun a b => decide (a = i ∧ b = j),
               fun a b => if s1IsZAnc d a b then
                 if (i + j) % 2 = 0 then decide (a = i ∧ b = j) else false
               else false) := by
            rw [s1RunRound_single_data_after d t 2 i j _ _ hi hj (by omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro l' hne; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intros; rfl
                    · intros; rfl
                    · intros; rfl
                    · intros; rfl
                    · intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]
                      apply beq_false_of_ne; intro h; injection h; omega
                    all_goals intros; rfl)
                (hstep_idle 2 (by omega) hdz hdx)]
            refine Prod.ext rfl ?_
            funext a b
            by_cases hza : s1IsZAnc d a b = true
            · simp only [hza, ↓reduceIte, (by omega : ¬ (2 < 1)), (by omega : ¬ (2 < 2)), (by omega : 2 < 3), Bool.false_xor]
              have hza' := hza; simp only [s1IsZAnc, decide_eq_true_eq] at hza'
              unfold s1ZNb; simp only [hza, ↓reduceIte]
              by_cases hev : (i + j) % 2 = 0
              · simp only [hev, ↓reduceIte]
                by_cases hb1 : 1 ≤ b <;> by_cases hbd : b < d <;>
                simp only [hb1, hbd, ↓reduceIte, Bool.xor_false, Bool.false_xor] <;>
                by_cases hab : a = i ∧ b = j <;> simp [hab] <;> omega
              · simp only [hev, ↓reduceIte]
                have h3 : decide (a = i ∧ b = j) = false := decide_eq_false (by omega)
                by_cases hb1 : 1 ≤ b <;> by_cases hbd : b < d <;>
                simp only [hb1, hbd, ↓reduceIte, h3, Bool.xor_false, Bool.false_xor] <;> rfl
            · simp [hza]
          have hiso := hround_isolated t htd (s1BasisB1 (.dataLayerIdle 2 i j t) false) (s1BasisB2 (.dataLayerIdle 2 i j t) false)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro a b hab; by_cases h : a = i ∧ b = j <;> simp [h] <;> omega)
          rw [hrr] at hiso
          by_cases hev : (i + j) % 2 = 0
          · have hk : s1PortEdgeKey d (.dataLayerIdle 2 i j t) false = some (3, i, j, t) := by simp [s1PortEdgeKey, hev]
            have hkv : s1EdgeValid d (3, i, j, t) = true := by simp [s1EdgeValid, hev, hi, hj, htd]
            constructor
            · intro v; rw [hiso.1 v, hk, s1KeySyndrome_of_valid d _ hkv v]
              by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
              · rw [s1Boundary_false_of_isZAnc d v hzv]; simp only [hzv, hev, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true]
                rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
                by_cases ht1 : s1VertT d v = t
                · rw [ht1]; simp
                · by_cases ht2 : s1VertT d v = t + 1
                  · rw [ht2]; simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                    rw [s1ZStabData_point d i j _ _ hi hj hzv]; simp only [hev, ↓reduceIte]
                    by_cases h1 : s1VertX d v = i ∧ s1VertY d v = j <;>
                    by_cases h2 : s1VertX d v = i + 1 ∧ s1VertY d v = j + 1 <;> simp [h1, h2] <;> omega
                  · simp [beq_false_of_ne ht1, beq_false_of_ne ht2, ht1, ht2]
              · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
                rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
            · rw [hiso.2, hk, s1KeyB1Parity_of_valid d _ hkv]
              have hlog := s1PhysLogicalZ_point d i j hj; unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
              simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
              by_cases hi0 : i = 0
              · subst hi0
                have hj2 : j % 2 = 0 := by omega
                simp [hj2]
              · simp [hi0, beq_false_of_ne hi0]
          · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
            have hk : s1PortEdgeKey d (.dataLayerIdle 2 i j t) false = some (1, i, j + 1, t + 1) := by simp [s1PortEdgeKey, hmod]
            have hkv : s1EdgeValid d (1, i, j + 1, t + 1) = true := by
              simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
            constructor
            · intro v; rw [hiso.1 v, hk, s1KeySyndrome_of_valid d _ hkv v]
              by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
              · rw [s1Boundary_false_of_isZAnc d v hzv]; simp only [hzv, hev, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, Bool.xor_false]
                rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
                by_cases ht2 : s1VertT d v = t + 1
                · rw [ht2]; simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                  rw [s1ZStabData_point d i j _ _ hi hj hzv]; simp [hev]
                · simp [beq_false_of_ne ht2, ht2]
              · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
                rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
            · rw [hiso.2, hk, s1KeyB1Parity_of_valid d _ hkv]
              have hlog := s1PhysLogicalZ_point d i j hj; unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
              simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
              by_cases hi0 : i = 0
              · subst hi0
                have hj2 : (j + 1) % 2 = 0 := by omega
                simp [hj2]
              · simp [hi0, beq_false_of_ne hi0]
        · -- l = 3: even (i, j) → k = 0 at (i, j, t+1); odd (i, j) → k = 1 at (i, j+1, t+1)
          have hrr : s1RunRound d (s1BasisB1 (.dataLayerIdle 3 i j t) false) (s1BasisB2 (.dataLayerIdle 3 i j t) false) t (fun _ _ => false) =
              (fun a b => decide (a = i ∧ b = j), fun _ _ => false) := by
            rw [s1RunRound_single_data_after d t 3 i j _ _ hi hj (by omega)
                (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
                (by intro l' hne; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intros; rfl
                    · intros; rfl
                    · intros; rfl
                    · intros; rfl
                    · intro a b; simp only [s1BasisB1, Bool.not_false, Bool.true_and]
                      apply beq_false_of_ne; intro h; injection h; omega
                    all_goals intros; rfl)
                (hstep_idle 3 (by omega) hdz hdx)]
            refine Prod.ext rfl ?_
            funext a b; simp
          have hiso := hround_isolated t htd (s1BasisB1 (.dataLayerIdle 3 i j t) false) (s1BasisB2 (.dataLayerIdle 3 i j t) false)
            (by intros; rfl) (by intros; rfl)
            (by intro t' ht'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
                simp [s1BasisB1, s1BasisB2, ht'])
            (by rw [hrr]; intro a b hab; by_cases h : a = i ∧ b = j <;> simp [h] <;> omega)
          rw [hrr] at hiso
          by_cases hev : (i + j) % 2 = 0
          · have hk : s1PortEdgeKey d (.dataLayerIdle 3 i j t) false = some (0, i, j, t + 1) := by simp [s1PortEdgeKey, hev]
            have hkv : s1EdgeValid d (0, i, j, t + 1) = true := by simp [s1EdgeValid, hev, hi, hj, (by omega : t + 1 ≤ d)]
            constructor
            · intro v; rw [hiso.1 v, hk, s1KeySyndrome_of_valid d _ hkv v]
              by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
              · rw [s1Boundary_false_of_isZAnc d v hzv]; simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, Bool.xor_false]
                rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
                by_cases ht2 : s1VertT d v = t + 1
                · rw [ht2]; simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                  rw [s1ZStabData_point d i j _ _ hi hj hzv]; simp [hev]
                · simp [beq_false_of_ne ht2, ht2]
              · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
                rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
            · rw [hiso.2, hk, s1KeyB1Parity_of_valid d _ hkv]
              have hlog := s1PhysLogicalZ_point d i j hj; unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
              simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
              by_cases hi0 : i = 0
              · subst hi0
                have hj2 : j % 2 = 0 := by omega
                simp [hj2]
              · simp [hi0, beq_false_of_ne hi0]
          · have hmod : ((i + j) % 2 == 0) = false := beq_false_of_ne hev
            have hk : s1PortEdgeKey d (.dataLayerIdle 3 i j t) false = some (1, i, j + 1, t + 1) := by simp [s1PortEdgeKey, hmod]
            have hkv : s1EdgeValid d (1, i, j + 1, t + 1) = true := by
              simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
            constructor
            · intro v; rw [hiso.1 v, hk, s1KeySyndrome_of_valid d _ hkv v]
              by_cases hzv : s1IsZAnc d (s1VertX d v) (s1VertY d v) = true
              · rw [s1Boundary_false_of_isZAnc d v hzv]; simp only [hzv, ↓reduceIte, s1KeyEndpoints, Bool.false_eq_true, Bool.xor_false]
                rw [s1EncodeV_beq_iff, s1EncodeV_beq_iff]
                by_cases ht2 : s1VertT d v = t + 1
                · rw [ht2]; simp only [beq_false_of_ne (by omega : t + 1 ≠ t), beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                  rw [s1ZStabData_point d i j _ _ hi hj hzv]; simp [hev]
                · simp [beq_false_of_ne ht2, ht2]
              · have hnz : s1IsZAnc d (s1VertX d v) (s1VertY d v) = false := Bool.eq_false_iff.mpr hzv
                rw [← s1KeySyndrome_of_valid d _ hkv v, hsyn_nonZ _ v hnz]; simp [hnz]
            · rw [hiso.2, hk, s1KeyB1Parity_of_valid d _ hkv]
              have hlog := s1PhysLogicalZ_point d i j hj; unfold s1PhysLogicalZOf at hlog; dsimp only at hlog; rw [hlog]
              simp only [s1KeyEndpoints, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode]
              by_cases hi0 : i = 0
              · subst hi0
                have hj2 : (j + 1) % 2 = 0 := by omega
                simp [hj2]
              · simp [hi0, beq_false_of_ne hi0]
      · have hsuf := s1RunRounds_zero_prefix d (s1BasisB1 (.dataLayerIdle l i j t) true) (s1BasisB2 (.dataLayerIdle l i j t) true) d
          (by intros; rfl) (by intro t' _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl)
        have hzero : s1SimBits d (s1BasisB1 (.dataLayerIdle l i j t) true) (s1BasisB2 (.dataLayerIdle l i j t) true) =
            { mZ := fun _ _ _ => false, mData := fun _ _ => false } := by
          unfold s1SimBits; rw [hsuf]; simp [s1BasisB1]
        rw [hzero]; simp [s1PortEdgeKey, s1KeySyndrome, s1KeyB1Parity, s1PhysDetZOf, s1ZStabData, s1PhysLogicalZOf]
        have hfold0 : ∀ ls : List Nat, ls.foldl (fun acc (_ : Nat) => acc) false = false := by
          intro ls; induction ls with | nil => rfl | cons _ r ih => exact ih
        exact hfold0 (List.range d)
/-- Exact equivalence of physical `Z`-detectors and `s1ZGraph` syndrome for ALL `d ≥ 3` and ALL
    physical circuit-level Pauli fault configurations `cfg`. -/
theorem s1Phys_detZ_and_logicalZ_equiv (d : Nat) (hd : 3 ≤ d)
    (cfg : Fin (s1NumPhysLocs d) → Pauli2) :
    (∀ v : Fin (s1NumVerts d),
      s1PhysDetZOf d (s1Simulate d cfg) v =
      syndrome (s1ZGraph d) (s1Boundary d) (s1PhysEdgeParity d cfg) v) ∧
    s1PhysLogicalZOf d (s1Simulate d cfg) =
    leftBoundaryParity (s1ZGraph d) (s1LeftBoundaryPred d) (s1PhysEdgeParity d cfg) := by
  let locBit (ℓ : Fin (s1NumPhysLocs d)) (port : Bool) (tag : S1LocTag) : Bool :=
    ((if port then pauli1X (cfg ℓ).2 else pauli1X (cfg ℓ).1) && (tag == (s1PhysLocs d)[ℓ.val]'(s1NumPhysLocs_eq d ▸ ℓ.isLt)))
  let foldBit (l : List (Fin (s1NumPhysLocs d))) (port : Bool) (tag : S1LocTag) : Bool :=
    l.foldl (fun acc ℓ => xor acc (locBit ℓ port tag)) false
  let foldEdge (l : List (Fin (s1NumPhysLocs d))) (e : Fin (s1NumEdges d)) : Bool :=
    l.foldl (fun acc ℓ => xor acc (s1PhysLocPauliEdge d ((s1PhysLocs d)[ℓ.val]'(s1NumPhysLocs_eq d ▸ ℓ.isLt)) (cfg ℓ) e)) false
  have hsyn0_all : ∀ v, syndrome (s1ZGraph d) (s1Boundary d) (fun _ => false) v = false := by
    intro v; unfold syndrome degE
    have hf : ∀ ls : List (Fin (s1NumEdges d)), ls.foldl (fun acc _ => acc) 0 = 0 := by
      intro ls; induction ls with | nil => rfl | cons _ r ih => exact ih
    simp [hf]
  have hlb0_all : leftBoundaryParity (s1ZGraph d) (s1LeftBoundaryPred d) (fun _ => false) = false := by
    unfold leftBoundaryParity
    have hf : ∀ ls : List (Fin (s1NumEdges d)), ls.foldl (fun acc _ => acc) false = false := by
      intro ls; induction ls with | nil => rfl | cons _ r ih => exact ih
    simpa using hf (List.finRange (s1NumEdges d))
  have hind : ∀ l : List (Fin (s1NumPhysLocs d)),
      let out := s1SimBits d (foldBit l false) (foldBit l true)
      (∀ v, s1PhysDetZOf d out v = syndrome (s1ZGraph d) (s1Boundary d) (foldEdge l) v) ∧
      s1PhysLogicalZOf d out = leftBoundaryParity (s1ZGraph d) (s1LeftBoundaryPred d) (foldEdge l) := by
    intro l
    induction hlen : l.length generalizing l with
    | zero =>
        cases l with
        | cons _ _ => simp at hlen
        | nil =>
        have h0 : s1SimBits d (foldBit [] false) (foldBit [] true) =
            { mZ := fun _ _ _ => false, mData := fun _ _ => false } := s1SimBits_zero d
        constructor
        · intro v; rw [h0]; dsimp only [foldEdge, List.foldl_nil]
          rw [hsyn0_all v]; simp [s1PhysDetZOf, s1ZStabData]
        · rw [h0]; dsimp only [foldEdge, List.foldl_nil]
          rw [hlb0_all]; unfold s1PhysLogicalZOf
          have hf : ∀ ls : List Nat, ls.foldl (fun acc _ => xor acc false) false = false := by
            intro ls; induction ls with | nil => rfl | cons _ r ih => exact ih
          exact hf (List.range d)
    | succ n ih_n =>
        have hne : l ≠ [] := by intro h; subst h; simp at hlen
        have hsplit : l = l.dropLast ++ [l.getLast hne] := (dropLast_append_getLast_eq l hne).symm
        let xs := l.dropLast
        let ℓ := l.getLast hne
        have ih := ih_n xs (by simp [xs, hlen])
        rw [hsplit]
        have hb_app : ∀ port, foldBit (xs ++ [ℓ]) port =
            fun tag => xor (foldBit xs port tag) (locBit ℓ port tag) := by
          intro port; funext tag; simp [foldBit, List.foldl_append]
        have he_app : foldEdge (xs ++ [ℓ]) =
            fun e => xor (foldEdge xs e) (s1PhysLocPauliEdge d ((s1PhysLocs d)[ℓ.val]'(s1NumPhysLocs_eq d ▸ ℓ.isLt)) (cfg ℓ) e) := by
          funext e; simp [foldEdge, List.foldl_append]
        rw [hb_app false, hb_app true, he_app, s1SimBits_xor]
        let tag := (s1PhysLocs d)[ℓ.val]'(s1NumPhysLocs_eq d ▸ ℓ.isLt)
        have hval : s1LocValid d tag = true := (mem_s1PhysLocs_iff d tag).mp (List.getElem_mem (s1NumPhysLocs_eq d ▸ ℓ.isLt))
        have hsingle : ∀ port : Bool,
            let bit := if port then pauli1X (cfg ℓ).2 else pauli1X (cfg ℓ).1
            let b1 := fun k => if port then false else (bit && (k == tag))
            let b2 := fun k => if port then (bit && (k == tag)) else false
            let edgeF := fun e : Fin (s1NumEdges d) =>
              bit && (s1PortEdgeKey d tag port == some ((s1ValidEdgeKeys d)[e.val]'(s1NumEdges_eq d ▸ e.isLt)))
            (∀ v, s1PhysDetZOf d (s1SimBits d b1 b2) v = syndrome (s1ZGraph d) (s1Boundary d) edgeF v) ∧
            s1PhysLogicalZOf d (s1SimBits d b1 b2) = leftBoundaryParity (s1ZGraph d) (s1LeftBoundaryPred d) edgeF := by
          intro port
          cases hbit : (if port then pauli1X (cfg ℓ).2 else pauli1X (cfg ℓ).1)
          · -- bit = false → both sides zero
            have h0 : s1SimBits d (fun _ => false) (fun _ => false) =
                { mZ := fun _ _ _ => false, mData := fun _ _ => false } := s1SimBits_zero d
            have hb1 : (fun k => if port then false else (false && (k == tag))) = fun _ => false := by
              funext k; cases port <;> rfl
            have hb2 : (fun k => if port then (false && (k == tag)) else false) = fun _ => false := by
              funext k; cases port <;> rfl
            dsimp only; rw [hb1, hb2, h0]
            constructor
            · intro v
              simpa [s1PhysDetZOf, s1ZStabData] using (hsyn0_all v).symm
            · have hf : ∀ ls : List Nat, ls.foldl (fun acc _ => acc) false = false := by
                intro ls; induction ls with | nil => rfl | cons _ r ih => exact ih
              simpa [s1PhysLogicalZOf, hf] using hlb0_all.symm
          · -- bit = true → matches `s1_single_fault_equiv`!
            have hb1 : (fun k => if port then false else (true && (k == tag))) = s1BasisB1 tag port := by
              funext k; cases port <;> rfl
            have hb2 : (fun k => if port then (true && (k == tag)) else false) = s1BasisB2 tag port := by
              funext k; cases port <;> rfl
            dsimp only; rw [hb1, hb2]
            have hse := s1_single_fault_equiv d hd tag hval port
            cases hpk : s1PortEdgeKey d tag port with
            | none =>
                rw [hpk] at hse
                constructor
                · intro v; rw [hse.1 v]
                  simpa [s1KeySyndrome] using (hsyn0_all v).symm
                · rw [hse.2]
                  simpa [s1KeyB1Parity] using hlb0_all.symm
            | some key =>
                rw [hpk] at hse
                cases hfe : s1FindEdge d key with
                | none =>
                    have hne : ∀ e : Fin (s1NumEdges d), (some key == some ((s1ValidEdgeKeys d)[e.val]'(s1NumEdges_eq d ▸ e.isLt))) = false := by
                      intro e; apply beq_false_of_ne; intro h; injection h with hk
                      have := (s1FindEdge_some_iff d key e).mpr hk.symm
                      rw [hfe] at this; cases this
                    constructor
                    · intro v; rw [hse.1 v]
                      simpa [s1KeySyndrome, hfe, hne] using (hsyn0_all v).symm
                    · rw [hse.2]
                      simpa [s1KeyB1Parity, hfe, hne] using hlb0_all.symm
                | some e₀ =>
                    have hkey_eq : (s1ValidEdgeKeys d)[e₀.val]'(s1NumEdges_eq d ▸ e₀.isLt) = key := (s1FindEdge_some_iff d key e₀).mp hfe
                    have hfeq : (fun e : Fin (s1NumEdges d) =>
                        true && (some key == some ((s1ValidEdgeKeys d)[e.val]'(s1NumEdges_eq d ▸ e.isLt)))) = (fun e => e == e₀) := by
                      funext e
                      by_cases he : e = e₀
                      · subst he; simp [hkey_eq]
                      · have hne : key ≠ (s1ValidEdgeKeys d)[e.val]'(s1NumEdges_eq d ▸ e.isLt) := by
                          intro hk; exact he (s1EdgeKey_inj d e e₀ (hk.symm.trans hkey_eq.symm))
                        simp [beq_false_of_ne he, beq_false_of_ne hne]
                    rw [hfeq]
                    constructor
                    · intro v; rw [hse.1 v, syndrome_single_edge]; simp [s1KeySyndrome, hfe]
                    · rw [hse.2, leftBoundaryParity_single_edge]; simp [s1KeyB1Parity, hfe]
        have hloc_eq :
            (∀ v, s1PhysDetZOf d (s1SimBits d (locBit ℓ false) (locBit ℓ true)) v =
                  syndrome (s1ZGraph d) (s1Boundary d) (s1PhysLocPauliEdge d tag (cfg ℓ)) v) ∧
            s1PhysLogicalZOf d (s1SimBits d (locBit ℓ false) (locBit ℓ true)) =
            leftBoundaryParity (s1ZGraph d) (s1LeftBoundaryPred d) (s1PhysLocPauliEdge d tag (cfg ℓ)) := by
          have hs0 := hsingle false
          have hs1 := hsingle true
          have hb1_split : locBit ℓ false = fun k => xor (locBit ℓ false k) false := by funext k; simp
          have hb2_split : locBit ℓ true = fun k => xor false (locBit ℓ true k) := by funext k; simp
          have hsim_split := s1SimBits_xor d (locBit ℓ false) (fun _ => false) (fun _ => false) (locBit ℓ true)
          rw [← hb1_split, ← hb2_split] at hsim_split
          constructor
          · intro v
            rw [hsim_split, s1PhysDetZOf_xor]
            have h0 := hs0.1 v; have h1 := hs1.1 v
            simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
            dsimp only [locBit]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [h0, h1, ← syndrome_xor]
            rfl
          · rw [hsim_split, s1PhysLogicalZOf_xor]
            have h0 := hs0.2; have h1 := hs1.2
            simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
            dsimp only [locBit]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [h0, h1, ← leftBoundaryParity_xor]
            rfl
        constructor
        · intro v
          rw [s1PhysDetZOf_xor, ih.1 v, hloc_eq.1 v, ← syndrome_xor]
        · rw [s1PhysLogicalZOf_xor, ih.2, hloc_eq.2, ← leftBoundaryParity_xor]
  have hbit_eq : ∀ port : Bool, foldBit (List.finRange (s1NumPhysLocs d)) port = s1CfgBit d cfg port := by
    intro port; funext tag
    have hfold : ∀ (l : List (Fin (s1NumPhysLocs d))) (init : Bool),
        (l.map (fun ℓ => (s1PhysLocs d)[ℓ.val]'(s1NumPhysLocs_eq d ▸ ℓ.isLt))).Nodup →
        l.foldl (fun acc ℓ => xor acc (locBit ℓ port tag)) init =
        match l.find? (fun ℓ => (s1PhysLocs d)[ℓ.val]'(s1NumPhysLocs_eq d ▸ ℓ.isLt) == tag) with
        | some ℓ => xor init (if port then pauli1X (cfg ℓ).2 else pauli1X (cfg ℓ).1)
        | none => init := by
      intro l
      induction l with
      | nil => intro init _; simp
      | cons a t ih =>
          intro init hnd
          simp only [List.map_cons, List.nodup_cons] at hnd
          rw [List.foldl_cons, ih _ hnd.2]
          simp only [List.find?]
          by_cases ha : (s1PhysLocs d)[a.val]'(s1NumPhysLocs_eq d ▸ a.isLt) = tag
          · have hba : ((s1PhysLocs d)[a.val]'(s1NumPhysLocs_eq d ▸ a.isLt) == tag) = true := beq_iff_eq.mpr ha
            have hba' : (tag == (s1PhysLocs d)[a.val]'(s1NumPhysLocs_eq d ▸ a.isLt)) = true := beq_iff_eq.mpr ha.symm
            have hnone : t.find? (fun ℓ => (s1PhysLocs d)[ℓ.val]'(s1NumPhysLocs_eq d ▸ ℓ.isLt) == tag) = none := by
              rw [List.find?_eq_none]
              intro ℓ hℓ; simp only [beq_iff_eq]
              intro heq; apply hnd.1
              rw [List.mem_map]; exact ⟨ℓ, hℓ, heq.trans ha.symm⟩
            simp [hba, hba', hnone, locBit]
          · have hba : ((s1PhysLocs d)[a.val]'(s1NumPhysLocs_eq d ▸ a.isLt) == tag) = false := beq_false_of_ne ha
            have hba' : (tag == (s1PhysLocs d)[a.val]'(s1NumPhysLocs_eq d ▸ a.isLt)) = false := beq_false_of_ne (Ne.symm ha)
            simp [hba, hba', locBit]
    have hnd_map : ((List.finRange (s1NumPhysLocs d)).map (fun ℓ => (s1PhysLocs d)[ℓ.val]'(s1NumPhysLocs_eq d ▸ ℓ.isLt))).Nodup := by
      apply nodup_map_of_inj _ _ _ (List.nodup_finRange _)
      intro a b hab
      exact Fin.ext (nodup_getElem_inj (s1PhysLocs d) (s1PhysLocs_nodup d) a.val b.val (s1NumPhysLocs_eq d ▸ a.isLt) (s1NumPhysLocs_eq d ▸ b.isLt) hab)
    dsimp only [foldBit]
    rw [hfold _ false hnd_map]
    unfold s1CfgBit s1CfgLookup
    cases (List.finRange (s1NumPhysLocs d)).find? (fun ℓ => (s1PhysLocs d)[ℓ.val]'(s1NumPhysLocs_eq d ▸ ℓ.isLt) == tag) with
    | none => cases port <;> rfl
    | some ℓ => simp
  have hfin := hind (List.finRange (s1NumPhysLocs d))
  rw [hbit_eq false, hbit_eq true] at hfin
  exact hfin
private theorem s1PhysUFLogicalFailure_eq_ufLogicalFailure (d : Nat) (hd : 3 ≤ d)
    (cfg : Fin (s1NumPhysLocs d) → Pauli2) :
    s1PhysUFLogicalFailure d cfg =
    ufLogicalFailure (s1ZGraph d) (s1Boundary d) (s1LeftBoundaryPred d) (s1PhysEdgeParity d cfg) := by
  have ⟨hdet, hlog⟩ := s1Phys_detZ_and_logicalZ_equiv d hd cfg
  unfold s1PhysUFLogicalFailure ufLogicalFailure
  dsimp only
  have hsyn : s1PhysDetZOf d (s1Simulate d cfg) =
      syndrome (s1ZGraph d) (s1Boundary d) (s1PhysEdgeParity d cfg) := funext hdet
  rw [hsyn, hlog, ← leftBoundaryParity_xor]
  exact leftBoundaryParity_eq_degSum_mod2 (s1ZGraph d) (s1LeftBoundaryPred d)
    (ufResidual (s1ZGraph d) (s1Boundary d) (s1PhysEdgeParity d cfg))
private theorem s1_d3_all_locations_verified :
    ∀ (tag : S1LocTag), tag ∈ s1PhysLocs 3 → ∀ (port : Bool),
      let out := s1SimBits 3 (s1BasisB1 tag port) (s1BasisB2 tag port)
      (∀ v : Fin (s1NumVerts 3), s1PhysDetZOf 3 out v = s1KeySyndrome 3 (s1PortEdgeKey 3 tag port) v) ∧
      s1PhysLogicalZOf 3 out = s1KeyB1Parity 3 (s1PortEdgeKey 3 tag port) :=
  fun tag hmem port => s1_single_fault_equiv 3 (by omega) tag ((mem_s1PhysLocs_iff 3 tag).mp hmem) port
private theorem s1KeyEndpoints_isZAnc_or_boundary (d : Nat) (key : Nat × Nat × Nat × Nat)
    (hv : s1EdgeValid d key = true) :
    let (u, v) := s1KeyEndpoints d key hv
    (s1IsZAnc d (s1VertX d u) (s1VertY d u) = true ∨ s1Boundary d u = true) ∧
    (s1IsZAnc d (s1VertX d v) (s1VertY d v) = true ∨ s1Boundary d v = true) := by
  have hpt : ∀ x y t (hx : x ≤ d) (hy : y ≤ d) (ht : t ≤ d),
      (x + y) % 2 = 0 →
      let u := s1EncodeV d x y t hx hy ht
      s1IsZAnc d (s1VertX d u) (s1VertY d u) = true ∨ s1Boundary d u = true := by
    intro x y t hx hy ht hpar
    dsimp only
    by_cases hx0 : x = 0
    · subst hx0; right; simp [s1Boundary, s1LeftBoundaryPred, s1VertX_encode, s1VertY_encode, (by omega : y % 2 = 0)]
    · by_cases hxd : x = d
      · subst hxd; right; simp [s1Boundary, s1RightBoundaryPred, s1VertX_encode, s1VertY_encode, hpar]
      · left; simp only [s1IsZAnc, s1VertX_encode, s1VertY_encode, decide_eq_true_eq]; omega
  rcases key with ⟨k, x, y, t⟩
  match k with
  | 0 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      exact ⟨hpt x y t (by omega) (by omega) (by omega) (by omega),
             hpt (x + 1) (y + 1) t (by omega) (by omega) (by omega) (by omega)⟩
  | 1 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      exact ⟨hpt x y t (by omega) (by omega) (by omega) (by omega),
             hpt (x + 1) (y - 1) t (by omega) (by omega) (by omega) (by omega)⟩
  | 2 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      exact ⟨hpt x y t (by omega) (by omega) (by omega) (by omega),
             hpt x y (t + 1) (by omega) (by omega) (by omega) (by omega)⟩
  | 3 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      exact ⟨hpt x y t (by omega) (by omega) (by omega) (by omega),
             hpt (x + 1) (y + 1) (t + 1) (by omega) (by omega) (by omega) (by omega)⟩
  | 4 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      exact ⟨hpt (x + 1) (y - 1) t (by omega) (by omega) (by omega) (by omega),
             hpt x y (t + 1) (by omega) (by omega) (by omega) (by omega)⟩
  | 5 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      exact ⟨hpt x y t (by omega) (by omega) (by omega) (by omega),
             hpt x (y + 2) (t + 1) (by omega) (by omega) (by omega) (by omega)⟩
  | k + 6 => simp [s1EdgeValid] at hv
private theorem syndrome_single_edge_gen {n' E' : Nat} (G' : FinGraph n' E') (B' : Fin n' → Bool)
    (e₀ : Fin E') (u : Fin n') :
    syndrome G' B' (fun e => e == e₀) u =
    if B' u then false else (uEp G' e₀ == u) || (vEp G' e₀ == u) := by
  unfold syndrome degE
  by_cases hB : B' u = true
  · simp [hB]
  · have hBf : B' u = false := Bool.eq_false_iff.mpr hB
    simp only [hBf, ↓reduceIte, Bool.not_false, Bool.true_and]
    have hcountP : ∀ (l : List (Fin E')) (p : Fin E' → Bool), l.Nodup →
        l.countP (fun e => (e == e₀) && p e) = if e₀ ∈ l ∧ p e₀ = true then 1 else 0 := by
      intro l p hnd
      induction l with
      | nil => simp
      | cons a t ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.countP_cons, List.mem_cons]
          by_cases ha : a = e₀
          · subst ha
            have hnt : ¬ (a ∈ t) := hnd.1
            have hft : t.countP (fun e => (e == a) && p e) = 0 := by
              rw [ih hnd.2]; simp [hnt]
            rw [hft]; cases hp : p a <;> simp
          · simp [beq_false_of_ne ha, ih hnd.2, Ne.symm ha]
    rw [hcountP (List.finRange E') (fun e => (uEp G' e == u) || (vEp G' e == u)) (List.nodup_finRange E')]
    cases hm : ((uEp G' e₀ == u) || (vEp G' e₀ == u)) <;> simp [List.mem_finRange]
private theorem leftBoundaryParity_single_edge_gen {n' E' : Nat} (G' : FinGraph n' E') (B1' : Fin n' → Bool)
    (e₀ : Fin E') :
    leftBoundaryParity G' B1' (fun e => e == e₀) =
    xor (B1' (uEp G' e₀)) (B1' (vEp G' e₀)) := by
  unfold leftBoundaryParity
  have hfold : ∀ (l : List (Fin E')) (init : Bool), l.Nodup →
      l.foldl (fun acc e => if (e == e₀) then xor acc (xor (B1' (uEp G' e)) (B1' (vEp G' e))) else acc) init =
      if e₀ ∈ l then xor init (xor (B1' (uEp G' e₀)) (B1' (vEp G' e₀))) else init := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons a t ih =>
        intro init hnd
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2]
        by_cases ha : a = e₀
        · subst ha; simp [hnd.1]
        · simp [beq_false_of_ne ha, Ne.symm ha]
  rw [hfold (List.finRange E') false (List.nodup_finRange E')]
  simp [List.mem_finRange]
/-- Physical `Z`-detector syndrome lifted onto any Definition-2 detector graph `G'` whose
    interior `Z`-ancilla detectors are embedded via `emb : Fin (s1NumVerts d) → Fin n'`. -/
def s1Def2PhysSyn (d n' : Nat) (B' : Fin n' → Bool) (emb : Fin (s1NumVerts d) → Fin n')
    (out : S1SimOut) (u : Fin n') : Bool :=
  if B' u then false
  else match (List.finRange (s1NumVerts d)).find?
      (fun v => s1IsZAnc d (s1VertX d v) (s1VertY d v) && (emb v == u)) with
    | some v => s1PhysDetZOf d out v
    | none => false
private theorem s1Def2PhysSyn_xor (d n' : Nat) (B' : Fin n' → Bool) (emb : Fin (s1NumVerts d) → Fin n')
    (o₁ o₂ : S1SimOut) (u : Fin n') :
    s1Def2PhysSyn d n' B' emb
      { mZ := fun x y t => xor (o₁.mZ x y t) (o₂.mZ x y t)
        mData := fun i j => xor (o₁.mData i j) (o₂.mData i j) } u =
    xor (s1Def2PhysSyn d n' B' emb o₁ u) (s1Def2PhysSyn d n' B' emb o₂ u) := by
  unfold s1Def2PhysSyn
  cases hB : B' u
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (List.finRange (s1NumVerts d)).find?
        (fun v => s1IsZAnc d (s1VertX d v) (s1VertY d v) && (emb v == u)) with
    | none => rfl
    | some v => exact s1PhysDetZOf_xor d o₁ o₂ v
  · simp
/-- Physical UF logical failure evaluated on an arbitrary Definition-2 detector graph `G'`
    decoded solely from the encoded physical `Z`-detector outcomes `s1Simulate d cfg`. -/
def s1Def2UFLogicalFailure (d n' E' : Nat) (G' : FinGraph n' E')
    (B1' B2' : Fin n' → Bool) (emb : Fin (s1NumVerts d) → Fin n')
    (cfg : Fin (s1NumPhysLocs d) → Pauli2) : Bool :=
  let out := s1Simulate d cfg
  let B' := fun u => B1' u || B2' u
  let syn := s1Def2PhysSyn d n' B' emb out
  let corr := ufDecode G' B' syn
  xor (s1PhysLogicalZOf d out) (leftBoundaryParity G' B1' corr)
private theorem s1_every_edge_realized (d : Nat) (e : Fin (s1NumEdges d)) :
    ∃ tag, tag ∈ s1PhysLocs d ∧ ∃ port key,
      s1PortEdgeKey d tag port = some key ∧ s1FindEdge d key = some e := by
  let key := (s1ValidEdgeKeys d)[e.val]'e.isLt
  have hval : s1EdgeValid d key = true := s1EdgeKey_valid_of_idx d e
  have hfe : s1FindEdge d key = some e := (s1FindEdge_some_iff d key e).mpr rfl
  rcases hkey : key with ⟨k, x, y, t⟩
  rw [hkey] at hval hfe
  match k with
  | 0 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
      obtain ⟨hpar, hx, hy, ht⟩ := hval
      by_cases htd : t < d
      · refine ⟨.dataResetIdle x y t, (mem_s1PhysLocs_iff d _).mpr ?_, false, (0, x, y, t), ?_, hfe⟩
        · simp [s1LocValid, hx, hy, htd]
        · simp [s1PortEdgeKey, hpar]
      · have hteq : t = d := by omega
        subst t
        refine ⟨.dataReadout x y, (mem_s1PhysLocs_iff d _).mpr ?_, false, (0, x, y, d), ?_, hfe⟩
        · simp [s1LocValid, hx, hy]
        · simp [s1PortEdgeKey, hpar]
  | 1 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
      obtain ⟨hpar, hx, hy1, hyd, ht⟩ := hval
      have hpar' : ((x + (y - 1)) % 2 == 0) = false := beq_false_of_ne (by omega)
      have hy_eq : y - 1 + 1 = y := by omega
      by_cases htd : t < d
      · refine ⟨.dataResetIdle x (y - 1) t, (mem_s1PhysLocs_iff d _).mpr ?_, false, (1, x, y, t), ?_, hfe⟩
        · simp only [s1LocValid, decide_eq_true_eq]; omega
        · simp [s1PortEdgeKey, hy_eq]; omega
      · have hteq : t = d := by omega
        subst t
        refine ⟨.dataReadout x (y - 1), (mem_s1PhysLocs_iff d _).mpr ?_, false, (1, x, y, d), ?_, hfe⟩
        · simp only [s1LocValid, decide_eq_true_eq]; omega
        · simp [s1PortEdgeKey, hy_eq]; omega
  | 2 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
      obtain ⟨hpar, hx1, hxd, hyd, ht⟩ := hval
      refine ⟨.zReset x y t, (mem_s1PhysLocs_iff d _).mpr ?_, false, (2, x, y, t), rfl, hfe⟩
      simp only [s1LocValid, s1IsZAnc, Bool.and_eq_true, decide_eq_true_eq]; omega
  | 3 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
      obtain ⟨hpar, hx, hy, ht⟩ := hval
      by_cases hx1 : x + 1 < d
      · refine ⟨.zCnot 0 (x + 1) (y + 1) t, (mem_s1PhysLocs_iff d _).mpr ?_, false, (3, x, y, t), ?_, hfe⟩
        · simp only [s1LocValid, s1ZNb, s1IsZAnc, Bool.and_eq_true, decide_eq_true_eq]
          have hza : 1 ≤ x + 1 ∧ x + 1 < d ∧ y + 1 ≤ d ∧ (x + 1 + (y + 1)) % 2 = 0 := by omega
          have hy1 : 1 ≤ y + 1 := by omega
          simp [hza, hy1, ht]
        · simp [s1PortEdgeKey]
      · refine ⟨.dataLayerIdle 0 x y t, (mem_s1PhysLocs_iff d _).mpr ?_, false, (3, x, y, t), ?_, hfe⟩
        · simp only [s1LocValid, s1DataZNb, s1DataXNb, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨by omega, hx, hy, ht⟩, ?_⟩, ?_⟩
          · simp [hx, hy, hx1]
          · have hpar1 : ¬((x + y) % 2 = 1) := by omega
            simp [hx, hy, hpar1]
        · simp [s1PortEdgeKey, hpar]
  | 4 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
      obtain ⟨hpar, hx, hy1, hyd, ht⟩ := hval
      by_cases hx1 : 1 ≤ x
      · refine ⟨.zCnot 1 x y t, (mem_s1PhysLocs_iff d _).mpr ?_, false, (4, x, y, t), rfl, hfe⟩
        simp only [s1LocValid, s1ZNb, s1IsZAnc, Bool.and_eq_true, decide_eq_true_eq]
        have hza : 1 ≤ x ∧ x < d ∧ y ≤ d ∧ (x + y) % 2 = 0 := by omega
        simp [hza, hy1, ht]
      · have hx0 : x = 0 := by omega
        subst hx0
        have hpar' : ((0 + (y - 1)) % 2 == 0) = false := beq_false_of_ne (by omega)
        have hy_eq : y - 1 + 1 = y := by omega
        refine ⟨.dataLayerIdle 1 0 (y - 1) t, (mem_s1PhysLocs_iff d _).mpr ?_, false, (4, 0, y, t), ?_, hfe⟩
        · simp only [s1LocValid, s1DataZNb, s1DataXNb, Bool.and_eq_true, decide_eq_true_eq]
          have hylt : y - 1 < d := by omega
          have hpar0 : ¬((y - 1) % 2 = 0) := by omega
          refine ⟨⟨⟨by omega, hx, hylt, ht⟩, ?_⟩, ?_⟩
          · simp [hx, hylt]
          · simp [hx, hylt, hpar0]
        · simp [s1PortEdgeKey, hy_eq]; omega
  | 5 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
      obtain ⟨hpar, hx1, hxd, hy2, ht⟩ := hval
      refine ⟨.xCnot 1 x (y + 1) t, (mem_s1PhysLocs_iff d _).mpr ?_, false, (5, x, y, t), ?_, hfe⟩
      · simp only [s1LocValid, s1XNb, s1IsXAnc, Bool.and_eq_true, decide_eq_true_eq]
        have hxa : x ≤ d ∧ 1 ≤ y + 1 ∧ y + 1 < d ∧ (x + (y + 1)) % 2 = 1 := by omega
        simp [hxa, hx1, ht]
      · simp [s1PortEdgeKey, hx1, hxd]
  | _ + 6 => simp [s1EdgeValid] at hval
private theorem s1_every_edge_has_interior (d : Nat) (hd : 3 ≤ d) (e : Fin (s1NumEdges d)) :
    s1IsZAnc d (s1VertX d (uEp (s1ZGraph d) e)) (s1VertY d (uEp (s1ZGraph d) e)) = true ∨
    s1IsZAnc d (s1VertX d (vEp (s1ZGraph d) e)) (s1VertY d (vEp (s1ZGraph d) e)) = true := by
  have hval : s1EdgeValid d ((s1ValidEdgeKeys d)[e.val]'e.isLt) = true := s1EdgeKey_valid_of_idx d e
  change s1IsZAnc d (s1VertX d (s1KeyEndpoints d _ hval).1) (s1VertY d (s1KeyEndpoints d _ hval).1) = true ∨
         s1IsZAnc d (s1VertX d (s1KeyEndpoints d _ hval).2) (s1VertY d (s1KeyEndpoints d _ hval).2) = true
  generalize hkey : (s1ValidEdgeKeys d)[e.val]'e.isLt = key at hval ⊢
  rcases key with ⟨k, x, y, t⟩
  match k with
  | 0 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
      simp only [s1KeyEndpoints, s1VertX_encode, s1VertY_encode, s1IsZAnc, decide_eq_true_eq]
      by_cases hx1 : 1 ≤ x
      · left; omega
      · right; omega
  | 1 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
      simp only [s1KeyEndpoints, s1VertX_encode, s1VertY_encode, s1IsZAnc, decide_eq_true_eq]
      by_cases hx1 : 1 ≤ x
      · left; omega
      · right; omega
  | 2 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
      simp only [s1KeyEndpoints, s1VertX_encode, s1VertY_encode, s1IsZAnc, decide_eq_true_eq]
      left; omega
  | 3 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
      simp only [s1KeyEndpoints, s1VertX_encode, s1VertY_encode, s1IsZAnc, decide_eq_true_eq]
      by_cases hx1 : 1 ≤ x
      · left; omega
      · right; omega
  | 4 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
      simp only [s1KeyEndpoints, s1VertX_encode, s1VertY_encode, s1IsZAnc, decide_eq_true_eq]
      by_cases hx1 : 1 ≤ x
      · right; omega
      · left; omega
  | 5 =>
      simp only [s1EdgeValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
      simp only [s1KeyEndpoints, s1VertX_encode, s1VertY_encode, s1IsZAnc, decide_eq_true_eq]
      left; omega
  | _ + 6 => simp [s1EdgeValid] at hval
private theorem s1_ufRunState_B_int_eq (d : Nat) (σ : Fin (s1NumVerts d) → Bool)
    (hσ0 : ∀ v, s1IsZAnc d (s1VertX d v) (s1VertY d v) = false → σ v = false) :
    ∀ t : Nat,
      ufRunState (s1ZGraph d) (s1Boundary d) σ t =
      ufRunState (s1ZGraph d) (fun v => !s1IsZAnc d (s1VertX d v) (s1VertY d v)) σ t := by
  let B_int : Fin (s1NumVerts d) → Bool := fun v => !s1IsZAnc d (s1VertX d v) (s1VertY d v)
  have hdummy_iso : ∀ (F : Fin (s1NumEdges d) → Bool) (v w : Fin (s1NumVerts d)),
      s1IsZAnc d (s1VertX d v) (s1VertY d v) = false → s1Boundary d v = false →
      reachIn (s1ZGraph d) F v w = true → w = v := by
    intro F v w hvZ hvB hr
    obtain ⟨wl, hwl⟩ := (reachIn_iff_isWalk (s1ZGraph d) F v w).mp hr
    cases wl with
    | nil => cases hwl; rfl
    | cons e rest =>
        exfalso
        obtain ⟨_, hdir⟩ := hwl
        have hor := s1KeyEndpoints_isZAnc_or_boundary d ((s1ValidEdgeKeys d)[e.val]'e.isLt) (s1EdgeKey_valid_of_idx d e)
        rcases hpair : s1KeyEndpoints d ((s1ValidEdgeKeys d)[e.val]'e.isLt) (s1EdgeKey_valid_of_idx d e) with ⟨eu, ev⟩
        rw [hpair] at hor
        rcases hdir with ⟨hu, _⟩ | ⟨hv, _⟩
        · change (s1KeyEndpoints d _ _).1 = v at hu
          rw [hpair] at hu; dsimp only at hu; subst hu
          rcases hor.1 with h1 | h1 <;> simp [hvZ, hvB] at h1
        · change (s1KeyEndpoints d _ _).2 = v at hv
          rw [hpair] at hv; dsimp only at hv; subst hv
          rcases hor.2 with h1 | h1 <;> simp [hvZ, hvB] at h1
  have hact_eq : ∀ (st : UFState (s1NumEdges d)) (v : Fin (s1NumVerts d)),
      ufStateActive (s1ZGraph d) (s1Boundary d) σ st v =
      ufStateActive (s1ZGraph d) B_int σ st v := by
    intro st v
    unfold ufStateActive
    cases hZ : s1IsZAnc d (s1VertX d v) (s1VertY d v) with
    | false =>
        have hBint : B_int v = true := by simp [B_int, hZ]
        have hrhs : (List.finRange (s1NumVerts d)).all (fun w => !reachIn (s1ZGraph d) st.F v w || !B_int w) = false := by
          cases h : (List.finRange (s1NumVerts d)).all (fun w => !reachIn (s1ZGraph d) st.F v w || !B_int w)
          · rfl
          · exfalso; have := (List.all_eq_true.mp h) v (List.mem_finRange v); simp [reachIn_refl, hBint] at this
        rw [hrhs, Bool.false_and]
        cases hB : s1Boundary d v with
        | true =>
            have hlhs : (List.finRange (s1NumVerts d)).all (fun w => !reachIn (s1ZGraph d) st.F v w || !s1Boundary d w) = false := by
              cases h : (List.finRange (s1NumVerts d)).all (fun w => !reachIn (s1ZGraph d) st.F v w || !s1Boundary d w)
              · rfl
              · exfalso; have := (List.all_eq_true.mp h) v (List.mem_finRange v); simp [reachIn_refl, hB] at this
            rw [hlhs, Bool.false_and]
        | false =>
            have hcard0 : cardV (fun w => reachIn (s1ZGraph d) st.F v w && σ w) = 0 := by
              simp only [cardV, List.countP_eq_zero]
              intro w _; simp only [Bool.and_eq_true, not_and]
              intro hr hsw
              have hweq := hdummy_iso st.F v w hZ hB hr
              subst w; rw [hσ0 v hZ] at hsw; cases hsw
            rw [hcard0]; simp
    | true =>
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true']
        constructor
        · intro h w
          cases hr : reachIn (s1ZGraph d) st.F v w
          · exact Or.inl rfl
          · right
            have hBw : s1Boundary d w = false := (h w).resolve_left (by simp [hr])
            cases hwZ : s1IsZAnc d (s1VertX d w) (s1VertY d w) with
            | true => simp [B_int, hwZ]
            | false =>
                exfalso
                have hveq := hdummy_iso st.F w v hwZ hBw (by rw [reachIn_symm]; exact hr)
                subst hveq; rw [hZ] at hwZ; cases hwZ
        · intro h w
          cases hr : reachIn (s1ZGraph d) st.F v w
          · exact Or.inl rfl
          · right
            have hBiw : B_int w = false := (h w).resolve_left (by simp [hr])
            have hwZ : s1IsZAnc d (s1VertX d w) (s1VertY d w) = true := by
              cases hz : s1IsZAnc d (s1VertX d w) (s1VertY d w) <;> simp_all [B_int]
            exact s1Boundary_false_of_isZAnc d w hwZ
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
      change ufRunState (s1ZGraph d) (s1Boundary d) σ t = ufRunState (s1ZGraph d) B_int σ t at ih
      change UFState.mk
               (fun e => min 2 ((ufRunState (s1ZGraph d) (s1Boundary d) σ t).g e +
                 ufStateDeltaG (s1ZGraph d) (s1Boundary d) σ (ufRunState (s1ZGraph d) (s1Boundary d) σ t) e))
               (extendForest (s1ZGraph d) _ (ufRunState (s1ZGraph d) (s1Boundary d) σ t).F) =
             UFState.mk
               (fun e => min 2 ((ufRunState (s1ZGraph d) B_int σ t).g e +
                 ufStateDeltaG (s1ZGraph d) B_int σ (ufRunState (s1ZGraph d) B_int σ t) e))
               (extendForest (s1ZGraph d) _ (ufRunState (s1ZGraph d) B_int σ t).F)
      rw [ih]
      have hdg : ∀ e, ufStateDeltaG (s1ZGraph d) (s1Boundary d) σ (ufRunState (s1ZGraph d) B_int σ t) e =
                      ufStateDeltaG (s1ZGraph d) B_int σ (ufRunState (s1ZGraph d) B_int σ t) e := by
        intro e; unfold ufStateDeltaG; rw [hact_eq, hact_eq]
      simp [hdg]
      rfl
private theorem syndrome_foldl_xor {n E : Nat} (G : FinGraph n E) (B : Fin n → Bool)
    {α : Type} (f : α → Bool) (g : α → Fin E) (l : List α) (u : Fin n) :
    syndrome G B (fun e' => l.foldl (fun acc x => xor acc (f x && (e' == g x))) false) u =
    l.foldl (fun acc x => xor acc (if f x then syndrome G B (fun e' => e' == g x) u else false)) false := by
  have hshift : ∀ (h : α → Bool) (ls : List α) (init : Bool),
      ls.foldl (fun acc x => xor acc (h x)) init = xor init (ls.foldl (fun acc x => xor acc (h x)) false) := by
    intro h ls; induction ls with
    | nil => intro init; simp
    | cons a t ih => intro init; simp only [List.foldl_cons, Bool.false_xor]; rw [ih, ih (h a), Bool.xor_assoc]
  induction l with
  | nil => simp [syndrome, degE]
  | cons a t ih =>
      have hfn : (fun e' => (a :: t).foldl (fun acc x => xor acc (f x && (e' == g x))) false) =
          fun e' => xor (f a && (e' == g a)) (t.foldl (fun acc x => xor acc (f x && (e' == g x))) false) := by
        funext e'; simp only [List.foldl_cons, Bool.false_xor]; exact hshift _ t _
      rw [hfn, syndrome_xor, ih]
      simp only [List.foldl_cons, Bool.false_xor]
      rw [hshift (fun x => if f x then syndrome G B (fun e' => e' == g x) u else false) t _]
      congr 1
      cases f a
      · simp [syndrome, degE]
      · have htrue : (fun e' => true && (e' == g a)) = (fun e' => e' == g a) := by funext e'; simp
        rw [htrue]; simp; exact (hshift _ t _).symm
private theorem foldl_xor_congr {α : Type} (l : List α) (f1 f2 : α → Bool)
    (h : ∀ x ∈ l, f1 x = f2 x) (init : Bool) :
    l.foldl (fun acc x => xor acc (f1 x)) init = l.foldl (fun acc x => xor acc (f2 x)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
      simp only [List.foldl_cons]
      rw [h a (List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
set_option maxHeartbeats 1200000 in
/-- **Uniform-Threshold Universal Definition-2 Boundary-Invariance Transfer Theorem**:
    For ANY finite simple detector graph `G'` (`FinGraph n' E'`) realizing Definition 2 of
    `arXiv:2602.20238`—with any compatible boundary-vertex convention (per-face, per-edge, or merged boundary
    super-vertices of arbitrary degree `Ω(d²)` and arbitrary edge preimage multiplicity, with ZERO
    degree/multiplicity/boundary-cardinality assumptions on `G'`)—having disjoint left/right
    boundaries `B1'`, `B2'` and matching the encoded circuit simulator `s1Simulate` on single-fault
    interior `Z`-detectors and left-boundary logical parity, the concrete Delfosse–Nickerson UF
    decoder run on `G'` from the encoded physical detector outcomes achieves linear effective
    distance `η = 1 > log₃ 2` with `c = 1 / 14` and the **EXACT SAME UNIFORM THRESHOLD**
    `p₀ = p0_const R 12 2 6 = (2^140 · 1728^14)⁻¹ > 0` (independent of `d`, `μ`, and `G'`). -/
theorem s1_def2_boundary_invariant_transfer
    {R : Type} [F : LinearOrderedField R]
    (d : Nat) (hd : 3 ≤ d) (hodd : d % 2 = 1)
    {n' E' : Nat} (G' : FinGraph n' E')
    (B1' B2' : Fin n' → Bool)
    (hB_disj : ∀ u, !(B1' u && B2' u) = true)
    (emb : Fin (s1NumVerts d) → Fin n')
    (hemb_int : ∀ v, s1IsZAnc d (s1VertX d v) (s1VertY d v) = true → (B1' (emb v) || B2' (emb v)) = false)
    (hemb_inj : ∀ v₁ v₂, s1IsZAnc d (s1VertX d v₁) (s1VertY d v₁) = true →
      s1IsZAnc d (s1VertX d v₂) (s1VertY d v₂) = true → emb v₁ = emb v₂ → v₁ = v₂)
    (portEdge' : S1LocTag → Bool → Option (Fin E'))
    (hcompat_syn : ∀ tag, tag ∈ s1PhysLocs d → ∀ port u,
      s1Def2PhysSyn d n' (fun u => B1' u || B2' u) emb
        (s1SimBits d (s1BasisB1 tag port) (s1BasisB2 tag port)) u =
      match portEdge' tag port with
      | none => false
      | some e' => syndrome G' (fun u => B1' u || B2' u) (fun e => e == e') u)
    (hcompat_log : ∀ tag, tag ∈ s1PhysLocs d → ∀ port,
      s1PhysLogicalZOf d (s1SimBits d (s1BasisB1 tag port) (s1BasisB2 tag port)) =
      match portEdge' tag port with
      | none => false
      | some e' => leftBoundaryParity G' B1' (fun e => e == e'))
    (hrealize : ∀ e' : Fin E', ∃ tag, tag ∈ s1PhysLocs d ∧ ∃ port, portEdge' tag port = some e')
    (μ : FinProb (Fin (s1NumPhysLocs d) → Pauli2) R)
    (p : R) (hp0 : F.le F.zero p) (hp_lt : F.lt p (p0_const R 12 2 6))
    (hloc : ∀ S : List (Fin (s1NumPhysLocs d)), S.Nodup →
      F.le (prob μ (fun cfg => ∀ ℓ ∈ S, isFaulty2 (cfg ℓ) = true)) (fPow p S.length)) :
    F.lt F.zero (p0_const R 12 2 6) ∧
    F.le (prob μ (fun cfg => s1Def2UFLogicalFailure d n' E' G' B1' B2' emb cfg = true))
         (fPow (fDiv p (p0_const R 12 2 6)) ((d + 13) / 14)) ∧
    F.le (fPow (prob μ (fun cfg => s1Def2UFLogicalFailure d n' E' G' B1' B2' emb cfg = true)) 14)
         (fPow (fDiv p (p0_const R 12 2 6)) d) := by
  let B' : Fin n' → Bool := fun u => B1' u || B2' u
  let B_int : Fin (s1NumVerts d) → Bool := fun v => !s1IsZAnc d (s1VertX d v) (s1VertY d v)
  have hBint_iff : ∀ v, B_int v = false ↔ s1IsZAnc d (s1VertX d v) (s1VertY d v) = true := by
    intro v; simp [B_int]
  have hfind_emb : ∀ v, s1IsZAnc d (s1VertX d v) (s1VertY d v) = true →
      (List.finRange (s1NumVerts d)).find?
        (fun w => s1IsZAnc d (s1VertX d w) (s1VertY d w) && (emb w == emb v)) = some v := by
    intro v hz
    cases hf : (List.finRange (s1NumVerts d)).find?
        (fun w => s1IsZAnc d (s1VertX d w) (s1VertY d w) && (emb w == emb v)) with
    | none =>
        have hnone := List.find?_eq_none.mp hf v (List.mem_finRange v)
        simp [hz] at hnone
    | some w =>
        have hw := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        exact congrArg some (hemb_inj w v hw.1 hz hw.2)
  have hsame_of_pair : ∀ (tag : S1LocTag) (htag : tag ∈ s1PhysLocs d) (port : Bool)
      (key : Nat × Nat × Nat × Nat) (e : Fin (s1NumEdges d)) (e' : Fin E'),
      s1PortEdgeKey d tag port = some key → s1FindEdge d key = some e →
      portEdge' tag port = some e' →
      SameIntEp (s1ZGraph d) B_int G' B' emb e e' ∧
      leftBoundaryParity (s1ZGraph d) (s1LeftBoundaryPred d) (fun e0 => e0 == e) =
      leftBoundaryParity G' B1' (fun e0 => e0 == e') := by
    intro tag htag port key e e' hk hfe hpe
    have hse := s1_single_fault_equiv d hd tag ((mem_s1PhysLocs_iff d tag).mp htag) port
    have hcs := hcompat_syn tag htag port
    have hcl := hcompat_log tag htag port
    rw [hpe] at hcs hcl
    dsimp only at hcs hcl
    have hkeq : (s1ValidEdgeKeys d)[e.val]'e.isLt = key := (s1FindEdge_some_iff d key e).mp hfe
    have hsyn_pair : ∀ v, s1IsZAnc d (s1VertX d v) (s1VertY d v) = true →
        ((uEp (s1ZGraph d) e = v ∨ vEp (s1ZGraph d) e = v) ↔
         (uEp G' e' = emb v ∨ vEp G' e' = emb v)) := by
      intro v hvZ
      have h1 := hcs (emb v)
      unfold s1Def2PhysSyn at h1
      have hBe : B' (emb v) = false := hemb_int v hvZ
      dsimp only [B'] at hBe
      simp only [hBe, hfind_emb v hvZ, Bool.false_eq_true, ↓reduceIte] at h1
      rw [hse.1 v, hk] at h1
      have hks : s1KeySyndrome d (some key) v = syndrome (s1ZGraph d) (s1Boundary d) (fun e0 => e0 == e) v := by
        rw [syndrome_single_edge_gen]
        simp only [s1KeySyndrome, hfe]
      rw [hks, syndrome_single_edge_gen, syndrome_single_edge_gen] at h1
      simp only [s1Boundary_false_of_isZAnc d v hvZ, hBe, Bool.false_eq_true, ↓reduceIte] at h1
      have hiff := Bool.eq_iff_iff.mp h1
      simp only [Bool.or_eq_true, beq_iff_eq] at hiff
      exact hiff
    have hpre_ep : ∀ x' : Fin n', (x' = uEp G' e' ∨ x' = vEp G' e') → B' x' = false →
        ∃ v : Fin (s1NumVerts d), B_int v = false ∧ emb v = x' := by
      intro x' hx' hBx'
      have h1 := hcs x'
      rw [syndrome_single_edge_gen] at h1
      dsimp only [B'] at hBx'
      simp only [hBx', Bool.false_eq_true, ↓reduceIte] at h1
      have htrue : ((uEp G' e' == x') || (vEp G' e' == x')) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq]
        exact hx'.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
      rw [htrue] at h1
      unfold s1Def2PhysSyn at h1
      simp only [hBx', Bool.false_eq_true, ↓reduceIte] at h1
      cases hf : (List.finRange (s1NumVerts d)).find?
          (fun v => s1IsZAnc d (s1VertX d v) (s1VertY d v) && (emb v == x')) with
      | none => rw [hf] at h1; cases h1
      | some v =>
          have hv := List.find?_some hf
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          exact ⟨v, (hBint_iff v).mpr hv.1, hv.2⟩
    have hpre_u : B' (uEp G' e') = false → ∃ v, B_int v = false ∧ emb v = uEp G' e' :=
      hpre_ep (uEp G' e') (Or.inl rfl)
    have hpre_v : B' (vEp G' e') = false → ∃ v, B_int v = false ∧ emb v = vEp G' e' :=
      hpre_ep (vEp G' e') (Or.inr rfl)
    have hbdry_eq : (B_int (uEp (s1ZGraph d) e) || B_int (vEp (s1ZGraph d) e)) =
                    (B' (uEp G' e') || B' (vEp G' e')) := by
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro h1
        cases h2 : (B' (uEp G' e') || B' (vEp G' e'))
        · exfalso
          have hBu2 : B' (uEp G' e') = false := by cases h : B' (uEp G' e') <;> simp_all
          have hBv2 : B' (vEp G' e') = false := by cases h : B' (vEp G' e') <;> simp_all
          obtain ⟨v1, hv1B, hv1e⟩ := hpre_u hBu2
          obtain ⟨v2, hv2B, hv2e⟩ := hpre_v hBv2
          have hv1Z := (hBint_iff v1).mp hv1B
          have hv2Z := (hBint_iff v2).mp hv2B
          have hne12 : v1 ≠ v2 := fun h => G'.ep_ne e' (hv1e.symm.trans ((congrArg emb h).trans hv2e))
          have hmem1 := (hsyn_pair v1 hv1Z).mpr (Or.inl hv1e.symm)
          have hmem2 := (hsyn_pair v2 hv2Z).mpr (Or.inr hv2e.symm)
          rcases hmem1 with ha | ha <;> rcases hmem2 with hb | hb
          · exact hne12 (ha.symm.trans hb)
          · rw [ha, hb, hv1B, hv2B] at h1; cases h1
          · rw [hb, ha, hv1B, hv2B] at h1; cases h1
          · exact hne12 (ha.symm.trans hb)
        · rfl
      · intro h2
        cases h1 : (B_int (uEp (s1ZGraph d) e) || B_int (vEp (s1ZGraph d) e))
        · exfalso
          have hBu1 : B_int (uEp (s1ZGraph d) e) = false := by cases h : B_int (uEp (s1ZGraph d) e) <;> simp_all
          have hBv1 : B_int (vEp (s1ZGraph d) e) = false := by cases h : B_int (vEp (s1ZGraph d) e) <;> simp_all
          have huZ := (hBint_iff _).mp hBu1
          have hvZ := (hBint_iff _).mp hBv1
          have hne12 : emb (uEp (s1ZGraph d) e) ≠ emb (vEp (s1ZGraph d) e) :=
            fun h => (s1ZGraph d).ep_ne e (hemb_inj _ _ huZ hvZ h)
          have hmem1 := (hsyn_pair _ huZ).mp (Or.inl rfl)
          have hmem2 := (hsyn_pair _ hvZ).mp (Or.inr rfl)
          have hBeu : B' (emb (uEp (s1ZGraph d) e)) = false := hemb_int _ huZ
          have hBev : B' (emb (vEp (s1ZGraph d) e)) = false := hemb_int _ hvZ
          rcases hmem1 with ha | ha <;> rcases hmem2 with hb | hb
          · exact hne12 (ha.symm.trans hb)
          · rw [ha, hb, hBeu, hBev] at h2; cases h2
          · rw [hb, ha, hBeu, hBev] at h2; cases h2
          · exact hne12 (ha.symm.trans hb)
        · rfl
    refine ⟨⟨fun v hBv => hsyn_pair v ((hBint_iff v).mp hBv), hbdry_eq, hpre_u, hpre_v⟩, ?_⟩
    rw [← hcl, hse.2, hk, leftBoundaryParity_single_edge_gen]
    simp [s1KeyB1Parity, hfe]
  have hfwd_full : ∀ e : Fin (s1NumEdges d),
      ∃ e' : Fin E', SameIntEp (s1ZGraph d) B_int G' B' emb e e' ∧
        leftBoundaryParity (s1ZGraph d) (s1LeftBoundaryPred d) (fun e0 => e0 == e) =
        leftBoundaryParity G' B1' (fun e0 => e0 == e') := by
    intro e
    obtain ⟨tag, htag, port, key, hk, hfe⟩ := s1_every_edge_realized d e
    have hint := s1_every_edge_has_interior d hd e
    have hse := s1_single_fault_equiv d hd tag ((mem_s1PhysLocs_iff d tag).mp htag) port
    have hex_v : ∃ v, s1IsZAnc d (s1VertX d v) (s1VertY d v) = true ∧
        s1PhysDetZOf d (s1SimBits d (s1BasisB1 tag port) (s1BasisB2 tag port)) v = true := by
      rcases hint with huZ | hvZ
      · refine ⟨uEp (s1ZGraph d) e, huZ, ?_⟩
        rw [hse.1, hk]; simp [s1KeySyndrome, hfe, syndrome_single_edge_gen, s1Boundary_false_of_isZAnc d _ huZ]
      · refine ⟨vEp (s1ZGraph d) e, hvZ, ?_⟩
        rw [hse.1, hk]; simp [s1KeySyndrome, hfe, syndrome_single_edge_gen, s1Boundary_false_of_isZAnc d _ hvZ]
    obtain ⟨v, hvZ, hdetv⟩ := hex_v
    have hcs := hcompat_syn tag htag port (emb v)
    cases hpe : portEdge' tag port with
    | none =>
        rw [hpe] at hcs
        unfold s1Def2PhysSyn at hcs
        simp only [hemb_int v hvZ, hfind_emb v hvZ, hdetv, Bool.false_eq_true, ↓reduceIte] at hcs
        cases hcs
    | some e' =>
        exact ⟨e', hsame_of_pair tag htag port key e e' hk hfe hpe⟩
  have hbwd_full : ∀ e' : Fin E', (B' (uEp G' e') = false ∨ B' (vEp G' e') = false) →
      ∃ e : Fin (s1NumEdges d), SameIntEp (s1ZGraph d) B_int G' B' emb e e' ∧
        leftBoundaryParity (s1ZGraph d) (s1LeftBoundaryPred d) (fun e0 => e0 == e) =
        leftBoundaryParity G' B1' (fun e0 => e0 == e') := by
    intro e' hint'
    obtain ⟨tag, htag, port, hpe⟩ := hrealize e'
    have hse := s1_single_fault_equiv d hd tag ((mem_s1PhysLocs_iff d tag).mp htag) port
    have hex_x' : ∃ x' : Fin n', B' x' = false ∧
        syndrome G' B' (fun e0 => e0 == e') x' = true := by
      rcases hint' with hu' | hv'
      · refine ⟨uEp G' e', hu', ?_⟩; rw [syndrome_single_edge_gen]; simp [hu']
      · refine ⟨vEp G' e', hv', ?_⟩; rw [syndrome_single_edge_gen]; simp [hv']
    obtain ⟨x', hBx', hsynx'⟩ := hex_x'
    have hcs := hcompat_syn tag htag port x'
    rw [hpe] at hcs
    dsimp only at hcs
    dsimp only [B'] at hBx' hsynx'
    rw [hsynx'] at hcs
    unfold s1Def2PhysSyn at hcs
    simp only [hBx', Bool.false_eq_true, ↓reduceIte] at hcs
    cases hf : (List.finRange (s1NumVerts d)).find?
        (fun v => s1IsZAnc d (s1VertX d v) (s1VertY d v) && (emb v == x')) with
    | none => rw [hf] at hcs; cases hcs
    | some v =>
        rw [hf] at hcs; dsimp only at hcs
        rw [hse.1 v] at hcs
        cases hk : s1PortEdgeKey d tag port with
        | none => simp [hk, s1KeySyndrome] at hcs
        | some key =>
            cases hfe : s1FindEdge d key with
            | none => simp [hk, s1KeySyndrome, hfe] at hcs
            | some e =>
                exact ⟨e, hsame_of_pair tag htag port key e e' hk hfe hpe⟩
  exact uf_linear_effective_distance
    (s1ZGraph d) 12 (by omega) (s1ZGraph_deg_le_12 d)
    (s1PhysCircuitMap d) d (by omega)
    (s1Boundary d) (s1LeftBoundaryList d) (s1RightBoundaryPred d)
    (s1LeftBoundaryList_card_le d hd hodd)
    (s1ZGraph_dist_ge_d d)
    μ (fun cfg ℓ => isFaulty2 (cfg ℓ)) (s1PhysEdgeParity d)
    (s1PhysEdgeParity_sub_induced d)
    p hp0 hp_lt hloc
    (fun cfg => s1Def2UFLogicalFailure d n' E' G' B1' B2' emb cfg = true)
    (by
      intro cfg _ hfail
      let N : Fin (s1NumEdges d) → Bool := s1PhysEdgeParity d cfg
      let out := s1Simulate d cfg
      let syn : Fin (s1NumVerts d) → Bool := syndrome (s1ZGraph d) (s1Boundary d) N
      let syn' : Fin n' → Bool := s1Def2PhysSyn d n' B' emb out
      let D' : Fin E' → Bool := ufDecode G' B' syn'
      have hphys := s1Phys_detZ_and_logicalZ_equiv d hd cfg
      have hsyn_zero : ∀ v, s1IsZAnc d (s1VertX d v) (s1VertY d v) = false → syn v = false := by
        intro v hvZ
        unfold syn
        rw [← hphys.1 v]
        unfold s1PhysDetZOf; simp [hvZ]
      have hσ_eq : ∀ v, B_int v = false → syn' (emb v) = syn v := by
        intro v hBv
        have hvZ := (hBint_iff v).mp hBv
        unfold syn
        rw [← hphys.1 v]
        unfold syn' s1Def2PhysSyn out
        have hBe : B' (emb v) = false := hemb_int v hvZ
        simp [hBe, hfind_emb v hvZ]
      have hσ2_zero : ∀ u', B' u' = false → (∀ v, B_int v = false → emb v ≠ u') → syn' u' = false := by
        intro u' hBu' hnone
        unfold syn' s1Def2PhysSyn
        simp only [hBu', Bool.false_eq_true, ↓reduceIte]
        have hf : (List.finRange (s1NumVerts d)).find?
            (fun v => s1IsZAnc d (s1VertX d v) (s1VertY d v) && (emb v == u')) = none := by
          rw [List.find?_eq_none]
          intro v _
          cases hvZ : s1IsZAnc d (s1VertX d v) (s1VertY d v)
          · simp
          · simp [beq_false_of_ne (hnone v ((hBint_iff v).mpr hvZ))]
        rw [hf]
      have hinv := ufRunState_boundary_invariant
        (s1ZGraph d) B_int syn G' B' syn' emb
        (fun v hBv => hemb_int v ((hBint_iff v).mp hBv))
        (fun u v hBu hBv => hemb_inj u v ((hBint_iff u).mp hBu) ((hBint_iff v).mp hBv))
        hσ_eq hσ2_zero
        (fun e _ => let ⟨e', h, _⟩ := hfwd_full e; ⟨e', h⟩)
        (fun e' h => let ⟨e, h, _⟩ := hbwd_full e' h; ⟨e, h⟩)
      let fwdMap : Fin (s1NumEdges d) → Fin E' := fun e => Classical.choose (hfwd_full e)
      have hfwd_spec : ∀ e, SameIntEp (s1ZGraph d) B_int G' B' emb e (fwdMap e) :=
        fun e => (Classical.choose_spec (hfwd_full e)).1
      let N' : Fin E' → Bool := fun e' =>
        (List.finRange (s1NumEdges d)).foldl (fun acc e => xor acc (N e && (e' == fwdMap e))) false
      have hN_fold : N = fun e0 => (List.finRange (s1NumEdges d)).foldl (fun acc e => xor acc (N e && (e0 == e))) false := by
        funext e0
        have haux : ∀ (l : List (Fin (s1NumEdges d))) (init : Bool), l.Nodup →
            l.foldl (fun acc e => xor acc (N e && (e0 == e))) init =
            if e0 ∈ l then xor init (N e0) else init := by
          intro l; induction l with
          | nil => intro init _; simp
          | cons a t ih =>
              intro init hnd; rw [List.nodup_cons] at hnd
              rw [List.foldl_cons, ih _ hnd.2]
              by_cases h : e0 = a
              · subst h; simp [hnd.1]
              · simp [beq_false_of_ne h, h]
        rw [haux _ false (List.nodup_finRange _)]; simp
      have hsyn'_eq : syn' = syndrome G' B' N' := by
        funext u
        cases hBu : B' u with
        | true =>
            unfold syn' s1Def2PhysSyn syndrome; simp [hBu]
        | false =>
            by_cases hex : ∃ v, B_int v = false ∧ emb v = u
            · obtain ⟨v, hBv, rfl⟩ := hex
              have hvZ := (hBint_iff v).mp hBv
              rw [hσ_eq v hBv]
              have hsyn_fold : syn v = syndrome (s1ZGraph d) (s1Boundary d)
                  (fun e0 => (List.finRange (s1NumEdges d)).foldl (fun acc e => xor acc (N e && (e0 == e))) false) v :=
                congrArg (fun f => syndrome (s1ZGraph d) (s1Boundary d) f v) hN_fold
              rw [hsyn_fold, syndrome_foldl_xor (s1ZGraph d) (s1Boundary d) N (fun x => x),
                  syndrome_foldl_xor G' B' N fwdMap]
              apply foldl_xor_congr
              intro a _
              cases N a
              · rfl
              · simp only [↓reduceIte, syndrome_single_edge_gen, s1Boundary_false_of_isZAnc d v hvZ, hBu, Bool.false_eq_true]
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.or_eq_true, beq_iff_eq]
                exact (hfwd_spec a).1 v hBv
            · have hnone : ∀ v, B_int v = false → emb v ≠ u := fun v hv heq => hex ⟨v, hv, heq⟩
              rw [hσ2_zero u hBu hnone, syndrome_foldl_xor G' B' N fwdMap]
              have hzero : ∀ (l : List (Fin (s1NumEdges d))) (init : Bool),
                  (∀ e ∈ l, syndrome G' B' (fun e' => e' == fwdMap e) u = false) →
                  l.foldl (fun acc e => xor acc (if N e then syndrome G' B' (fun e' => e' == fwdMap e) u else false)) init = init := by
                intro l; induction l with
                | nil => intro init _; rfl
                | cons a t ih =>
                    intro init hall
                    rw [List.foldl_cons, hall a (by simp)]
                    simp only [ite_self, Bool.xor_false]
                    exact ih init (fun e he => hall e (List.mem_cons_of_mem a he))
              symm; apply hzero
              intro e _
              rw [syndrome_single_edge_gen]
              simp only [hBu, Bool.false_eq_true, ↓reduceIte]
              have hnu : u ≠ uEp G' (fwdMap e) := by
                intro heq; subst heq
                obtain ⟨v, hBv, hv⟩ := (hfwd_spec e).2.2.1 hBu
                exact hnone v hBv hv
              have hnv : u ≠ vEp G' (fwdMap e) := by
                intro heq; subst heq
                obtain ⟨v, hBv, hv⟩ := (hfwd_spec e).2.2.2 hBu
                exact hnone v hBv hv
              simp [beq_false_of_ne hnu.symm, beq_false_of_ne hnv.symm]
      have hD'_syn : ∀ u, B' u = false → syndrome G' B' D' u = syn' u := by
        intro u hBu
        unfold D' ufDecode
        rw [hsyn'_eq]
        exact ufPeelEdge_syndrome_correct G' B'
          (ufRunState_acyclic G' B' (syndrome G' B' N') (2 * E' + 1))
          (syndrome G' B' N')
          (fun v hcomp => by
            have hna := ufRunState_halts G' B' N' v
            unfold ufStateActive at hna
            have hbf : (List.finRange n').all (fun w => !reachIn G' (ufRunState G' B' (syndrome G' B' N') (2 * E' + 1)).F v w || !B' w) = true := by
              rw [List.all_eq_true]; intro w _
              cases hr : reachIn G' _ v w
              · simp
              · simp [hcomp w hr]
            rw [hbf, Bool.true_and] at hna
            have hne1 : cardV (fun w => reachIn G' (ufRunState G' B' (syndrome G' B' N') (2 * E' + 1)).F v w && syndrome G' B' N' w) % 2 ≠ 1 :=
              fun h => by rw [beq_iff_eq.mpr h] at hna; cases hna
            omega)
          u hBu
      have hD'_has_int : ∀ e', D' e' = true → B' (uEp G' e') = false ∨ B' (vEp G' e') = false := by
        intro e' hDe'
        have hFe' : (ufRunState G' B' syn' (2 * E' + 1)).F e' = true :=
          ufPeelEdge_in_F G' B' _ _ e' hDe'
        have hg2 : (ufRunState G' B' syn' (2 * E' + 1)).g e' = 2 :=
          ufRunState_F_full G' B' syn' (2 * E' + 1) e' hFe'
        cases hu : B' (uEp G' e') <;> cases hv : B' (vEp G' e')
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso; have hg0 := (hinv (2 * E' + 1)).2.2 e' hu hv; omega
      let liftEdge : Fin E' → Fin (s1NumEdges d) → Bool := fun e' e =>
        if h : D' e' = true then
          e == Classical.choose (hbwd_full e' (hD'_has_int e' h))
        else false
      let D : Fin (s1NumEdges d) → Bool := fun e =>
        (List.finRange E').foldl (fun acc e' => xor acc (liftEdge e' e)) false
      have hD_merged : ∀ e, D e = true →
          reachIn (s1ZGraph d) (ufRunState (s1ZGraph d) (s1Boundary d) syn (2 * s1NumEdges d + 1)).F
            (uEp (s1ZGraph d) e) (vEp (s1ZGraph d) e) = true := by
        intro e hDe
        have hfold_ex : ∀ (l : List (Fin E')) (init : Bool),
            l.foldl (fun acc e' => xor acc (liftEdge e' e)) init = true →
            init = true ∨ ∃ e' ∈ l, liftEdge e' e = true := by
          intro l; induction l with
          | nil => intro init h; exact Or.inl h
          | cons a t ih =>
              intro init h; simp only [List.foldl_cons] at h
              rcases ih _ h with h1 | ⟨x, hxt, hx⟩
              · cases init <;> cases ha : liftEdge a e <;> simp_all
              · exact Or.inr ⟨x, List.mem_cons_of_mem a hxt, hx⟩
        rcases hfold_ex (List.finRange E') false hDe with hf | ⟨e', _, hle'⟩
        · cases hf
        · dsimp only [liftEdge] at hle'
          split at hle'
          · rename_i hDe'
            have he_eq : e = Classical.choose (hbwd_full e' (hD'_has_int e' hDe')) := beq_iff_eq.mp hle'
            have hsame : SameIntEp (s1ZGraph d) B_int G' B' emb e e' := by
              rw [he_eq]; exact (Classical.choose_spec (hbwd_full e' (hD'_has_int e' hDe'))).1
            let T := max (2 * s1NumEdges d + 1) (2 * E' + 1)
            have hT1 : T = (2 * s1NumEdges d + 1) + (T - (2 * s1NumEdges d + 1)) := by omega
            have hT2 : T = (2 * E' + 1) + (T - (2 * E' + 1)) := by omega
            have hst1 : ufRunState (s1ZGraph d) (s1Boundary d) syn T =
                ufRunState (s1ZGraph d) (s1Boundary d) syn (2 * s1NumEdges d + 1) := by
              rw [hT1]; exact ufRunState_stationary_of_idle (s1ZGraph d) (s1Boundary d) syn
                (2 * s1NumEdges d + 1) (ufRunState_halts (s1ZGraph d) (s1Boundary d) N) _
            have hst2 : ufRunState G' B' syn' T = ufRunState G' B' syn' (2 * E' + 1) := by
              rw [hT2, hsyn'_eq]
              exact ufRunState_stationary_of_idle G' B' (syndrome G' B' N')
                (2 * E' + 1) (ufRunState_halts G' B' N') _
            have hg2' : (ufRunState G' B' syn' (2 * E' + 1)).g e' = 2 :=
              ufRunState_F_full G' B' syn' (2 * E' + 1) e' (ufPeelEdge_in_F G' B' _ _ e' hDe')
            have hg2 : (ufRunState (s1ZGraph d) (s1Boundary d) syn (2 * s1NumEdges d + 1)).g e = 2 := by
              rw [← hst1, s1_ufRunState_B_int_eq d syn hsyn_zero T, (hinv T).1 e e' hsame, hst2, hg2']
            exact ufRunState_full_merged (s1ZGraph d) (s1Boundary d) syn (2 * s1NumEdges d + 1) e hg2
          · cases hle'
      have hD_even : ∀ x, s1Boundary d x = false → degE (s1ZGraph d) (fun e => xor (N e) (D e)) x % 2 = 0 := by
        intro x hBx
        cases hxZ : s1IsZAnc d (s1VertX d x) (s1VertY d x) with
        | false =>
            have hdeg0 : degE (s1ZGraph d) (fun e => xor (N e) (D e)) x = 0 := by
              simp only [degE, List.countP_eq_zero]
              intro e _; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, not_and]
              intro _ hor
              have hkey := s1KeyEndpoints_isZAnc_or_boundary d ((s1ValidEdgeKeys d)[e.val]'e.isLt) (s1EdgeKey_valid_of_idx d e)
              rcases hpair : s1KeyEndpoints d ((s1ValidEdgeKeys d)[e.val]'e.isLt) (s1EdgeKey_valid_of_idx d e) with ⟨eu, ev⟩
              rw [hpair] at hkey
              rcases hor with hu | hv
              · change (s1KeyEndpoints d _ _).1 = x at hu; rw [hpair] at hu; dsimp only at hu; subst hu
                rcases hkey.1 with h1 | h1 <;> simp [hxZ, hBx] at h1
              · change (s1KeyEndpoints d _ _).2 = x at hv; rw [hpair] at hv; dsimp only at hv; subst hv
                rcases hkey.2 with h1 | h1 <;> simp [hxZ, hBx] at h1
            rw [hdeg0]
        | true =>
            have hsynD : syndrome (s1ZGraph d) (s1Boundary d) D x = syndrome G' B' D' (emb x) := by
              have hshift : ∀ (f : Fin E' → Bool) (ls : List (Fin E')) (init : Bool),
                  ls.foldl (fun acc e' => xor acc (f e')) init = xor init (ls.foldl (fun acc e' => xor acc (f e')) false) := by
                intro f ls; induction ls with
                | nil => intro init; simp
                | cons a t ih => intro init; simp only [List.foldl_cons, Bool.false_xor]; rw [ih, ih (f a), Bool.xor_assoc]
              have hD'_fold : D' = fun e0 => (List.finRange E').foldl (fun acc e' => xor acc (D' e' && (e0 == e'))) false := by
                funext e0
                have haux : ∀ (l : List (Fin E')) (init : Bool), l.Nodup →
                    l.foldl (fun acc e' => xor acc (D' e' && (e0 == e'))) init =
                    if e0 ∈ l then xor init (D' e0) else init := by
                  intro l; induction l with
                  | nil => intro init _; simp
                  | cons a t ih =>
                      intro init hnd; rw [List.nodup_cons] at hnd
                      rw [List.foldl_cons, ih _ hnd.2]
                      by_cases h : e0 = a
                      · subst h; simp [hnd.1]
                      · simp [beq_false_of_ne h, h]
                rw [haux _ false (List.nodup_finRange _)]; simp
              have hind : ∀ l : List (Fin E'),
                  syndrome (s1ZGraph d) (s1Boundary d) (fun e => l.foldl (fun acc e' => xor acc (liftEdge e' e)) false) x =
                  syndrome G' B' (fun e0 => l.foldl (fun acc e' => xor acc (D' e' && (e0 == e'))) false) (emb x) := by
                intro l; induction l with
                | nil => simp [syndrome, degE]
                | cons a t ih =>
                    have hf1 : (fun e => (a :: t).foldl (fun acc e' => xor acc (liftEdge e' e)) false) =
                        fun e => xor (liftEdge a e) (t.foldl (fun acc e' => xor acc (liftEdge e' e)) false) := by
                      funext e; simp only [List.foldl_cons, Bool.false_xor]; exact hshift _ t _
                    have hf2 : (fun e0 => (a :: t).foldl (fun acc e' => xor acc (D' e' && (e0 == e'))) false) =
                        fun e0 => xor (D' a && (e0 == a)) (t.foldl (fun acc e' => xor acc (D' e' && (e0 == e'))) false) := by
                      funext e0; simp only [List.foldl_cons, Bool.false_xor]; exact hshift _ t _
                    rw [hf1, hf2, syndrome_xor, syndrome_xor, ih]
                    congr 1
                    by_cases hDa : D' a = true
                    · have hle : liftEdge a = fun e => e == Classical.choose (hbwd_full a (hD'_has_int a hDa)) := by
                        funext e; simp [liftEdge, hDa]
                      have hde : (fun e0 => D' a && (e0 == a)) = fun e0 => e0 == a := by
                        funext e0; simp [hDa]
                      rw [hle, hde, syndrome_single_edge_gen, syndrome_single_edge_gen]
                      have hBe : B' (emb x) = false := hemb_int x hxZ
                      simp only [hBx, hBe, Bool.false_eq_true, ↓reduceIte]
                      apply Bool.eq_iff_iff.mpr
                      simp only [Bool.or_eq_true, beq_iff_eq]
                      have h1 := (Classical.choose_spec (hbwd_full a (hD'_has_int a hDa))).1.1 x ((hBint_iff x).mpr hxZ)
                      exact h1
                    · have hDaf : D' a = false := Bool.eq_false_iff.mpr hDa
                      have hle : liftEdge a = fun _ => false := by funext e; simp [liftEdge, hDaf]
                      have hde : (fun e0 => D' a && (e0 == a)) = fun _ => false := by funext e0; simp [hDaf]
                      rw [hle, hde]; simp [syndrome, degE]
              rw [show syndrome G' B' D' (emb x) =
                    syndrome G' B' (fun e0 => (List.finRange E').foldl (fun acc e' => xor acc (D' e' && (e0 == e'))) false) (emb x)
                  from congrArg (fun f => syndrome G' B' f (emb x)) hD'_fold]
              exact hind (List.finRange E')
            have hsyn_eq : syndrome (s1ZGraph d) (s1Boundary d) D x = syndrome (s1ZGraph d) (s1Boundary d) N x := by
              rw [hsynD, hD'_syn (emb x) (hemb_int x hxZ), hσ_eq x ((hBint_iff x).mpr hxZ)]
            have hsyn_xor : syndrome (s1ZGraph d) (s1Boundary d) (fun e => xor (N e) (D e)) x = false := by
              rw [syndrome_xor, hsyn_eq, Bool.xor_self]
            unfold syndrome at hsyn_xor
            simp only [hBx, Bool.false_eq_true, ↓reduceIte] at hsyn_xor
            have hne1 : degE (s1ZGraph d) (fun e => xor (N e) (D e)) x % 2 ≠ 1 :=
              fun h => by rw [beq_iff_eq.mpr h] at hsyn_xor; cases hsyn_xor
            omega
      have hD_lb : leftBoundaryParity (s1ZGraph d) (s1LeftBoundaryPred d) D =
          leftBoundaryParity G' B1' D' := by
        have hshift : ∀ (f : Fin E' → Bool) (ls : List (Fin E')) (init : Bool),
            ls.foldl (fun acc e' => xor acc (f e')) init = xor init (ls.foldl (fun acc e' => xor acc (f e')) false) := by
          intro f ls; induction ls with
          | nil => intro init; simp
          | cons a t ih => intro init; simp only [List.foldl_cons, Bool.false_xor]; rw [ih, ih (f a), Bool.xor_assoc]
        have hD'_fold : D' = fun e0 => (List.finRange E').foldl (fun acc e' => xor acc (D' e' && (e0 == e'))) false := by
          funext e0
          have haux : ∀ (l : List (Fin E')) (init : Bool), l.Nodup →
              l.foldl (fun acc e' => xor acc (D' e' && (e0 == e'))) init =
              if e0 ∈ l then xor init (D' e0) else init := by
            intro l; induction l with
            | nil => intro init _; simp
            | cons a t ih =>
                intro init hnd; rw [List.nodup_cons] at hnd
                rw [List.foldl_cons, ih _ hnd.2]
                by_cases h : e0 = a
                · subst h; simp [hnd.1]
                · simp [beq_false_of_ne h, h]
          rw [haux _ false (List.nodup_finRange _)]; simp
        have hlb0 : ∀ {V E : Nat} (Gr : FinGraph V E) (B1 : Fin V → Bool),
            leftBoundaryParity Gr B1 (fun _ => false) = false := by
          intro V E Gr B1; unfold leftBoundaryParity
          have hf : ∀ ls : List (Fin E), ls.foldl (fun acc (_ : Fin E) => acc) false = false := by
            intro ls; induction ls with | nil => rfl | cons _ t ih => exact ih
          simpa using hf (List.finRange E)
        have hind : ∀ l : List (Fin E'),
            leftBoundaryParity (s1ZGraph d) (s1LeftBoundaryPred d) (fun e => l.foldl (fun acc e' => xor acc (liftEdge e' e)) false) =
            leftBoundaryParity G' B1' (fun e0 => l.foldl (fun acc e' => xor acc (D' e' && (e0 == e'))) false) := by
          intro l; induction l with
          | nil => simp [hlb0]
          | cons a t ih =>
              have hf1 : (fun e => (a :: t).foldl (fun acc e' => xor acc (liftEdge e' e)) false) =
                  fun e => xor (liftEdge a e) (t.foldl (fun acc e' => xor acc (liftEdge e' e)) false) := by
                funext e; simp only [List.foldl_cons, Bool.false_xor]; exact hshift _ t _
              have hf2 : (fun e0 => (a :: t).foldl (fun acc e' => xor acc (D' e' && (e0 == e'))) false) =
                  fun e0 => xor (D' a && (e0 == a)) (t.foldl (fun acc e' => xor acc (D' e' && (e0 == e'))) false) := by
                funext e0; simp only [List.foldl_cons, Bool.false_xor]; exact hshift _ t _
              rw [hf1, hf2, leftBoundaryParity_xor, leftBoundaryParity_xor, ih]
              congr 1
              by_cases hDa : D' a = true
              · have hle : liftEdge a = fun e => e == Classical.choose (hbwd_full a (hD'_has_int a hDa)) := by
                  funext e; simp [liftEdge, hDa]
                have hde : (fun e0 => D' a && (e0 == a)) = fun e0 => e0 == a := by
                  funext e0; simp [hDa]
                rw [hle, hde]
                exact (Classical.choose_spec (hbwd_full a (hD'_has_int a hDa))).2
              · have hDaf : D' a = false := Bool.eq_false_iff.mpr hDa
                have hle : liftEdge a = fun _ => false := by funext e; simp [liftEdge, hDaf]
                have hde : (fun e0 => D' a && (e0 == a)) = fun _ => false := by funext e0; simp [hDaf]
                rw [hle, hde, hlb0, hlb0]
        rw [show leftBoundaryParity G' B1' D' =
              leftBoundaryParity G' B1' (fun e0 => (List.finRange E').foldl (fun acc e' => xor acc (D' e' && (e0 == e'))) false)
            from congrArg (fun f => leftBoundaryParity G' B1' f) hD'_fold]
        exact hind (List.finRange E')
      have hD_fail : ((List.finRange (s1NumVerts d)).foldl
          (fun acc x => acc + if s1LeftBoundaryPred d x then degE (s1ZGraph d) (fun e => xor (N e) (D e)) x else 0) 0 % 2 == 1) = true := by
        rw [← leftBoundaryParity_eq_degSum_mod2 (s1ZGraph d) (s1LeftBoundaryPred d) (fun e => xor (N e) (D e))]
        rw [leftBoundaryParity_xor, hD_lb, ← hphys.2]
        exact hfail
      refine ⟨mkUFTrace (s1ZGraph d) (s1Boundary d) N,
        mkUFTrace_valid (s1ZGraph d) (s1Boundary d) N,
        mkUFTrace_forestValid (s1ZGraph d) (s1Boundary d) N, ?_⟩
      obtain ⟨u, v, w, hB1u, hB2v, hw⟩ :=
        general_correction_failure_implies_spanning_walk
          (s1ZGraph d) (s1Boundary d) (s1LeftBoundaryPred d) (s1RightBoundaryPred d)
          (fun _ => rfl) (s1Boundary_disj d hd) N D hD_merged hD_even hD_fail
      exact ⟨u, (mem_s1LeftBoundaryList_iff d u).mpr hB1u, v, hB2v, w, hw⟩)
/-- Simple duplicate-elimination helper on lists with decidable equality. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t => let r := dedupList t; if a ∈ r then r else a :: r
private theorem mem_dedupList {α : Type} [DecidableEq α] (a : α) (l : List α) :
    a ∈ dedupList l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons x t ih =>
      simp only [dedupList]
      by_cases hx : x ∈ dedupList t
      · simp only [hx, ↓reduceIte, List.mem_cons]
        exact ⟨fun h => Or.inr (ih.mp h), fun h => h.elim (fun h => h ▸ hx) (fun h => ih.mpr h)⟩
      · simp only [hx, ↓reduceIte, List.mem_cons, ih]
private theorem dedupList_nodup {α : Type} [DecidableEq α] (l : List α) : (dedupList l).Nodup := by
  induction l with
  | nil => simp [dedupList]
  | cons x t ih =>
      simp only [dedupList]
      by_cases hx : x ∈ dedupList t
      · simp only [hx, ↓reduceIte]; exact ih
      · simp only [hx, ↓reduceIte]; exact List.nodup_cons.mpr ⟨hx, ih⟩
/-- Number of vertices of the merged-boundary Definition-2 graph `s1MergedZGraph d`:
    all `s1NumVerts d` vertices plus 2 merged boundary super-vertices `bL` and `bR`
    (each of degree `Ω(d²)`). -/
def s1MergedNumVerts (d : Nat) : Nat := s1NumVerts d + 2
def s1MergedBL (d : Nat) : Fin (s1MergedNumVerts d) :=
  ⟨s1NumVerts d, by unfold s1MergedNumVerts; omega⟩
def s1MergedBR (d : Nat) : Fin (s1MergedNumVerts d) :=
  ⟨s1NumVerts d + 1, by unfold s1MergedNumVerts; omega⟩
def s1MergedEmb (d : Nat) (v : Fin (s1NumVerts d)) : Fin (s1MergedNumVerts d) :=
  ⟨v.val, by unfold s1MergedNumVerts; omega⟩
def s1MergedMapV (d : Nat) (v : Fin (s1NumVerts d)) : Fin (s1MergedNumVerts d) :=
  if s1LeftBoundaryPred d v then s1MergedBL d
  else if s1RightBoundaryPred d v then s1MergedBR d
  else s1MergedEmb d v
def s1MergedB1 (d : Nat) (u : Fin (s1MergedNumVerts d)) : Bool :=
  u.val == s1NumVerts d
def s1MergedB2 (d : Nat) (u : Fin (s1MergedNumVerts d)) : Bool :=
  u.val == s1NumVerts d + 1
def s1NormPair {n : Nat} (a b : Fin n) : Fin n × Fin n :=
  if a.val ≤ b.val then (a, b) else (b, a)
def s1MergedEdgePairOf (d : Nat) (e : Fin (s1NumEdges d)) :
    Fin (s1MergedNumVerts d) × Fin (s1MergedNumVerts d) :=
  s1NormPair (s1MergedMapV d (uEp (s1ZGraph d) e)) (s1MergedMapV d (vEp (s1ZGraph d) e))
/-- Duplicate-free list of simple edges of `s1MergedZGraph d`, collapsing all parallel boundary
    edges (e.g. `(0, 0, 0, 1)` and `(3, 0, 0, 0)` at `d = 3` merge into a single edge incident
    to `(1, 1, 1)` and the merged left boundary super-vertex `bL`). -/
def s1MergedEdgePairs (d : Nat) : List (Fin (s1MergedNumVerts d) × Fin (s1MergedNumVerts d)) :=
  dedupList (((List.finRange (s1NumEdges d)).map (s1MergedEdgePairOf d)).filter (fun p => p.1 != p.2))
/-- Concrete merged-boundary Definition-2 detector graph `s1MergedZGraph d`:
    two merged boundary super-vertices `bL`, `bR` of degree `Ω(d²)` with all parallel
    boundary edges collapsed. -/
def s1MergedZGraph (d : Nat) : FinGraph (s1MergedNumVerts d) (s1MergedEdgePairs d).length where
  ep e := (s1MergedEdgePairs d)[e.val]'e.isLt
  ep_ne e := by
    have hmem : (s1MergedEdgePairs d)[e.val]'e.isLt ∈ s1MergedEdgePairs d := List.getElem_mem e.isLt
    unfold s1MergedEdgePairs at hmem
    rw [mem_dedupList, List.mem_filter] at hmem
    intro heq
    have hne := hmem.2
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne heq
/-- Physical UF logical failure evaluated on the concrete merged-boundary Definition-2 graph
    `s1MergedZGraph d` (two super-vertices `bL`, `bR` of degree `Ω(d²)`). -/
def s1MergedUFLogicalFailure (d : Nat) (cfg : Fin (s1NumPhysLocs d) → Pauli2) : Bool :=
  s1Def2UFLogicalFailure d (s1MergedNumVerts d) (s1MergedEdgePairs d).length
    (s1MergedZGraph d) (s1MergedB1 d) (s1MergedB2 d) (s1MergedEmb d) cfg
def s1MergedPortEdge (d : Nat) (tag : S1LocTag) (port : Bool) : Option (Fin (s1MergedEdgePairs d).length) :=
  match s1PortEdgeKey d tag port with
  | none => none
  | some key =>
      match s1FindEdge d key with
      | none => none
      | some e =>
          (List.finRange (s1MergedEdgePairs d).length).find? (fun e' =>
            (s1MergedEdgePairs d)[e'.val]'e'.isLt == s1MergedEdgePairOf d e)
/-- **Concrete Merged-Boundary Main Theorem**:
    The concrete merged-boundary Definition-2 graph `s1MergedZGraph d` (with 2 merged boundary
    super-vertices of degree `Ω(d²)` and collapsed parallel boundary edges) satisfies the exact
    same uniform linear-effective-distance bound (`η = 1 > log₃ 2`, `c = 1 / 14`,
    `p₀ = (2^140 · 1728^14)⁻¹ > 0`) as `s1ZGraph d`. -/
theorem s1_merged_boundary_main_theorem
    {R : Type} [F : LinearOrderedField R]
    (d : Nat) (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (μ : FinProb (Fin (s1NumPhysLocs d) → Pauli2) R)
    (p : R) (hp0 : F.le F.zero p) (hp_lt : F.lt p (p0_const R 12 2 6))
    (hloc : ∀ S : List (Fin (s1NumPhysLocs d)), S.Nodup →
      F.le (prob μ (fun cfg => ∀ ℓ ∈ S, isFaulty2 (cfg ℓ) = true)) (fPow p S.length)) :
    F.lt F.zero (p0_const R 12 2 6) ∧
    F.le (prob μ (fun cfg => s1MergedUFLogicalFailure d cfg = true))
         (fPow (fDiv p (p0_const R 12 2 6)) ((d + 13) / 14)) ∧
    F.le (fPow (prob μ (fun cfg => s1MergedUFLogicalFailure d cfg = true)) 14)
         (fPow (fDiv p (p0_const R 12 2 6)) d) := by
  have hemb_inj : ∀ v₁ v₂ : Fin (s1NumVerts d), s1MergedEmb d v₁ = s1MergedEmb d v₂ → v₁ = v₂ := by
    intro v₁ v₂ h
    exact Fin.ext (congrArg (fun x : Fin (s1MergedNumVerts d) => x.val) h)
  have hmap_ne : ∀ e : Fin (s1NumEdges d),
      s1MergedMapV d (uEp (s1ZGraph d) e) ≠ s1MergedMapV d (vEp (s1ZGraph d) e) := by
    intro e heq
    have hval := s1EdgeKey_valid_of_idx d e
    have hor := s1KeyEndpoints_isZAnc_or_boundary d ((s1ValidEdgeKeys d)[e.val]'e.isLt) hval
    have hor_uv : (s1IsZAnc d (s1VertX d (uEp (s1ZGraph d) e)) (s1VertY d (uEp (s1ZGraph d) e)) = true ∨
                   s1Boundary d (uEp (s1ZGraph d) e) = true) ∧
                  (s1IsZAnc d (s1VertX d (vEp (s1ZGraph d) e)) (s1VertY d (vEp (s1ZGraph d) e)) = true ∨
                   s1Boundary d (vEp (s1ZGraph d) e) = true) := by
      rcases hpair : s1KeyEndpoints d ((s1ValidEdgeKeys d)[e.val]'e.isLt) hval with ⟨eu, ev⟩
      rw [hpair] at hor
      dsimp only [uEp, vEp, s1ZGraph]
      rw [hpair]
      exact hor
    have hint := s1_every_edge_has_interior d hd e
    have hmap_int : ∀ v, s1IsZAnc d (s1VertX d v) (s1VertY d v) = true →
        s1MergedMapV d v = s1MergedEmb d v := by
      intro v hvZ
      have hB := s1Boundary_false_of_isZAnc d v hvZ
      unfold s1Boundary at hB
      have hL : s1LeftBoundaryPred d v = false := by cases h : s1LeftBoundaryPred d v <;> simp_all
      have hR : s1RightBoundaryPred d v = false := by cases h : s1RightBoundaryPred d v <;> simp_all
      simp [s1MergedMapV, hL, hR]
    have hmap_bdry_ge : ∀ v, s1Boundary d v = true → s1NumVerts d ≤ (s1MergedMapV d v).val := by
      intro v hBv
      unfold s1MergedMapV
      cases hL : s1LeftBoundaryPred d v
      · have hR : s1RightBoundaryPred d v = true := by unfold s1Boundary at hBv; simp [hL] at hBv; exact hBv
        simp [hR, s1MergedBR]
      · simp [s1MergedBL]
    rcases hint with huZ | hvZ
    · rw [hmap_int _ huZ] at heq
      rcases hor_uv.2 with hvZ' | hvB
      · rw [hmap_int _ hvZ'] at heq
        exact (s1ZGraph d).ep_ne e (hemb_inj _ _ heq)
      · have hge := hmap_bdry_ge _ hvB
        have hlt : (s1MergedEmb d (uEp (s1ZGraph d) e)).val < s1NumVerts d := (uEp (s1ZGraph d) e).isLt
        rw [heq] at hlt; omega
    · rw [hmap_int _ hvZ] at heq
      rcases hor_uv.1 with huZ' | huB
      · rw [hmap_int _ huZ'] at heq
        exact (s1ZGraph d).ep_ne e (hemb_inj _ _ heq)
      · have hge := hmap_bdry_ge _ huB
        have hlt : (s1MergedEmb d (vEp (s1ZGraph d) e)).val < s1NumVerts d := (vEp (s1ZGraph d) e).isLt
        rw [← heq] at hlt; omega
  have hpair_ne : ∀ e : Fin (s1NumEdges d), (s1MergedEdgePairOf d e).1 ≠ (s1MergedEdgePairOf d e).2 := by
    intro e; unfold s1MergedEdgePairOf s1NormPair
    split
    · exact hmap_ne e
    · exact Ne.symm (hmap_ne e)
  have hpair_mem : ∀ e : Fin (s1NumEdges d), s1MergedEdgePairOf d e ∈ s1MergedEdgePairs d := by
    intro e
    unfold s1MergedEdgePairs
    rw [mem_dedupList, List.mem_filter, List.mem_map]
    refine ⟨⟨e, List.mem_finRange e, rfl⟩, ?_⟩
    simp [hpair_ne e]
  have hfind_pair : ∀ e : Fin (s1NumEdges d),
      ∃ e' : Fin (s1MergedEdgePairs d).length,
        (List.finRange (s1MergedEdgePairs d).length).find? (fun e' =>
          (s1MergedEdgePairs d)[e'.val]'e'.isLt == s1MergedEdgePairOf d e) = some e' ∧
        (s1MergedEdgePairs d)[e'.val]'e'.isLt = s1MergedEdgePairOf d e := by
    intro e
    obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp (hpair_mem e)
    cases hf : (List.finRange (s1MergedEdgePairs d).length).find? (fun e' =>
        (s1MergedEdgePairs d)[e'.val]'e'.isLt == s1MergedEdgePairOf d e) with
    | none =>
        have hnone := List.find?_eq_none.mp hf ⟨idx, hlt⟩ (List.mem_finRange _)
        simp [heq] at hnone
    | some e' =>
        have hspec := List.find?_some hf
        exact ⟨e', rfl, beq_iff_eq.mp hspec⟩
  have hmap_B1 : ∀ v, s1MergedB1 d (s1MergedMapV d v) = s1LeftBoundaryPred d v := by
    intro v; unfold s1MergedMapV s1MergedB1
    cases hL : s1LeftBoundaryPred d v
    · cases hR : s1RightBoundaryPred d v
      · simp only [Bool.false_eq_true, ↓reduceIte, s1MergedEmb]
        exact beq_false_of_ne (Nat.ne_of_lt v.isLt)
      · simp only [↓reduceIte, s1MergedBR]; exact beq_false_of_ne (Nat.ne_of_gt (Nat.lt_succ_self _))
    · simp [s1MergedBL]
  have hmap_int_eq : ∀ v (u : Fin (s1NumVerts d)),
      s1IsZAnc d (s1VertX d u) (s1VertY d u) = true →
      (s1MergedMapV d v = s1MergedEmb d u ↔ v = u) := by
    intro v u huZ
    have hB := s1Boundary_false_of_isZAnc d u huZ
    have hLu : s1LeftBoundaryPred d u = false := by cases h : s1LeftBoundaryPred d u <;> simp_all [s1Boundary]
    have hRu : s1RightBoundaryPred d u = false := by cases h : s1RightBoundaryPred d u <;> simp_all [s1Boundary]
    constructor
    · intro h
      unfold s1MergedMapV at h
      cases hLv : s1LeftBoundaryPred d v <;> cases hRv : s1RightBoundaryPred d v
      · simp [hLv, hRv] at h
        exact hemb_inj v u h
      · simp [hLv, hRv] at h
        have hv := congrArg (fun x : Fin (s1MergedNumVerts d) => x.val) h; simp [s1MergedBR, s1MergedEmb] at hv; omega
      · simp [hLv] at h
        have hv := congrArg (fun x : Fin (s1MergedNumVerts d) => x.val) h; simp [s1MergedBL, s1MergedEmb] at hv; omega
      · simp [hLv] at h
        have hv := congrArg (fun x : Fin (s1MergedNumVerts d) => x.val) h; simp [s1MergedBL, s1MergedEmb] at hv; omega
    · intro h; subst h; simp [s1MergedMapV, hLu, hRu]
  exact s1_def2_boundary_invariant_transfer d hd hodd
    (s1MergedZGraph d) (s1MergedB1 d) (s1MergedB2 d)
    (fun u => by unfold s1MergedB1 s1MergedB2; by_cases h : u.val = s1NumVerts d <;> simp [h, beq_false_of_ne (by omega : s1NumVerts d ≠ s1NumVerts d + 1)])
    (s1MergedEmb d)
    (fun v _ => by unfold s1MergedB1 s1MergedB2 s1MergedEmb; simp [beq_false_of_ne (Nat.ne_of_lt v.isLt), beq_false_of_ne (by have := v.isLt; omega : v.val ≠ s1NumVerts d + 1)])
    (fun v₁ v₂ _ _ h => hemb_inj v₁ v₂ h)
    (s1MergedPortEdge d)
    (by
      intro tag htag port u
      have hse := s1_single_fault_equiv d hd tag ((mem_s1PhysLocs_iff d tag).mp htag) port
      unfold s1MergedPortEdge
      cases hk : s1PortEdgeKey d tag port with
      | none =>
          dsimp only
          unfold s1Def2PhysSyn
          cases hBu : (s1MergedB1 d u || s1MergedB2 d u)
          · simp only [hBu, Bool.false_eq_true, ↓reduceIte]
            cases (List.finRange (s1NumVerts d)).find? _ with
            | none => rfl
            | some v => dsimp only; rw [hse.1 v, hk]; rfl
          · simp [hBu]
      | some key =>
          dsimp only
          cases hfe : s1FindEdge d key with
          | none =>
              dsimp only
              unfold s1Def2PhysSyn
              cases hBu : (s1MergedB1 d u || s1MergedB2 d u)
              · simp only [hBu, Bool.false_eq_true, ↓reduceIte]
                cases (List.finRange (s1NumVerts d)).find? _ with
                | none => rfl
                | some v => dsimp only; rw [hse.1 v, hk]; simp [s1KeySyndrome, hfe]
              · simp [hBu]
          | some e =>
              dsimp only
              obtain ⟨e', hf', heq'⟩ := hfind_pair e
              rw [hf']
              dsimp only
              rw [syndrome_single_edge_gen]
              unfold s1Def2PhysSyn
              cases hBu : (s1MergedB1 d u || s1MergedB2 d u) with
              | true => simp [hBu]
              | false =>
                  simp only [hBu, Bool.false_eq_true, ↓reduceIte]
                  have hult : u.val < s1NumVerts d := by
                    have h1 : u.val ≠ s1NumVerts d := by
                      intro h; have : s1MergedB1 d u = true := beq_iff_eq.mpr h; simp [this] at hBu
                    have h2 : u.val ≠ s1NumVerts d + 1 := by
                      intro h; have : s1MergedB2 d u = true := beq_iff_eq.mpr h; simp [this] at hBu
                    have hlt := u.isLt; unfold s1MergedNumVerts at hlt; omega
                  let u0 : Fin (s1NumVerts d) := ⟨u.val, hult⟩
                  have hu_emb : s1MergedEmb d u0 = u := Fin.ext rfl
                  have hep_iff : (u = uEp (s1MergedZGraph d) e' ∨ u = vEp (s1MergedZGraph d) e') ↔
                      (u = s1MergedMapV d (uEp (s1ZGraph d) e) ∨ u = s1MergedMapV d (vEp (s1ZGraph d) e)) := by
                    change (u = ((s1MergedEdgePairs d)[e'.val]'e'.isLt).1 ∨ u = ((s1MergedEdgePairs d)[e'.val]'e'.isLt).2) ↔ _
                    rw [heq']; unfold s1MergedEdgePairOf s1NormPair
                    split
                    · exact Iff.rfl
                    · exact ⟨Or.symm, Or.symm⟩
                  cases huZ : s1IsZAnc d (s1VertX d u0) (s1VertY d u0) with
                  | true =>
                      have hfind_u : (List.finRange (s1NumVerts d)).find?
                          (fun v => s1IsZAnc d (s1VertX d v) (s1VertY d v) && (s1MergedEmb d v == u)) = some u0 := by
                        cases hfu : (List.finRange (s1NumVerts d)).find?
                            (fun v => s1IsZAnc d (s1VertX d v) (s1VertY d v) && (s1MergedEmb d v == u)) with
                        | none =>
                            have hnone := List.find?_eq_none.mp hfu u0 (List.mem_finRange u0)
                            simp [huZ, hu_emb] at hnone
                        | some w =>
                            have hw := List.find?_some hfu
                            simp only [Bool.and_eq_true, beq_iff_eq] at hw
                            exact congrArg some (hemb_inj w u0 (hw.2.trans hu_emb.symm))
                      simp only [hBu, Bool.false_eq_true, ↓reduceIte, hfind_u]
                      rw [hse.1 u0, hk]
                      simp only [s1KeySyndrome, hfe, syndrome_single_edge_gen, s1Boundary_false_of_isZAnc d u0 huZ, Bool.false_eq_true, ↓reduceIte]
                      apply Bool.eq_iff_iff.mpr
                      simp only [Bool.or_eq_true, beq_iff_eq]
                      have hep_iff' : (uEp (s1MergedZGraph d) e' = u ∨ vEp (s1MergedZGraph d) e' = u) ↔
                          (s1MergedMapV d (uEp (s1ZGraph d) e) = u ∨ s1MergedMapV d (vEp (s1ZGraph d) e) = u) :=
                        ⟨fun h => (hep_iff.mp (h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))).elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
                         fun h => (hep_iff.mpr (h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))).elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
                      rw [hep_iff', ← hu_emb]
                      constructor
                      · intro h; rcases h with h1 | h1
                        · left; exact (hmap_int_eq _ u0 huZ).mpr h1
                        · right; exact (hmap_int_eq _ u0 huZ).mpr h1
                      · intro h; rcases h with h1 | h1
                        · left; exact (hmap_int_eq _ u0 huZ).mp h1
                        · right; exact (hmap_int_eq _ u0 huZ).mp h1
                  | false =>
                      have hfind_u : (List.finRange (s1NumVerts d)).find?
                          (fun v => s1IsZAnc d (s1VertX d v) (s1VertY d v) && (s1MergedEmb d v == u)) = none := by
                        rw [List.find?_eq_none]
                        intro v _
                        by_cases hv : v = u0
                        · subst hv; simp [huZ]
                        · have hne : s1MergedEmb d v ≠ u := fun h => hv (hemb_inj v u0 (h.trans hu_emb.symm))
                          simp [beq_false_of_ne hne]
                      simp only [hBu, Bool.false_eq_true, ↓reduceIte, hfind_u]
                      symm; apply Bool.eq_false_iff.mpr
                      intro ht
                      simp only [Bool.or_eq_true, beq_iff_eq] at ht
                      have h2 := hep_iff.mp (ht.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
                      have hor := s1KeyEndpoints_isZAnc_or_boundary d ((s1ValidEdgeKeys d)[e.val]'e.isLt) (s1EdgeKey_valid_of_idx d e)
                      have hor_uv : (s1IsZAnc d (s1VertX d (uEp (s1ZGraph d) e)) (s1VertY d (uEp (s1ZGraph d) e)) = true ∨
                                     s1Boundary d (uEp (s1ZGraph d) e) = true) ∧
                                    (s1IsZAnc d (s1VertX d (vEp (s1ZGraph d) e)) (s1VertY d (vEp (s1ZGraph d) e)) = true ∨
                                     s1Boundary d (vEp (s1ZGraph d) e) = true) := by
                        rcases hpair : s1KeyEndpoints d ((s1ValidEdgeKeys d)[e.val]'e.isLt) (s1EdgeKey_valid_of_idx d e) with ⟨eu, ev⟩
                        rw [hpair] at hor
                        dsimp only [uEp, vEp, s1ZGraph]
                        rw [hpair]
                        exact hor
                      have hcontra : ∀ v : Fin (s1NumVerts d),
                          (s1IsZAnc d (s1VertX d v) (s1VertY d v) = true ∨ s1Boundary d v = true) →
                          u = s1MergedMapV d v → False := by
                        intro v hv heq
                        rcases hv with hvZ | hvB
                        · have hB := s1Boundary_false_of_isZAnc d v hvZ
                          have hLv : s1LeftBoundaryPred d v = false := by cases h : s1LeftBoundaryPred d v <;> simp_all [s1Boundary]
                          have hRv : s1RightBoundaryPred d v = false := by cases h : s1RightBoundaryPred d v <;> simp_all [s1Boundary]
                          simp only [s1MergedMapV, hLv, hRv, Bool.false_eq_true, ↓reduceIte] at heq
                          have hveq : u0 = v := Fin.ext (congrArg (fun x : Fin (s1MergedNumVerts d) => x.val) heq)
                          subst hveq; rw [hvZ] at huZ; cases huZ
                        · unfold s1MergedMapV at heq
                          cases hLv : s1LeftBoundaryPred d v
                          · have hRv : s1RightBoundaryPred d v = true := by unfold s1Boundary at hvB; simp [hLv] at hvB; exact hvB
                            simp only [hLv, Bool.false_eq_true, hRv, ↓reduceIte] at heq
                            have hv := congrArg (fun x : Fin (s1MergedNumVerts d) => x.val) heq; simp [s1MergedBR] at hv; omega
                          · simp only [hLv, ↓reduceIte] at heq
                            have hv := congrArg (fun x : Fin (s1MergedNumVerts d) => x.val) heq; simp [s1MergedBL] at hv; omega
                      rcases h2 with h2 | h2
                      · exact hcontra (uEp (s1ZGraph d) e) hor_uv.1 h2
                      · exact hcontra (vEp (s1ZGraph d) e) hor_uv.2 h2)
    (by
      intro tag htag port
      have hse := s1_single_fault_equiv d hd tag ((mem_s1PhysLocs_iff d tag).mp htag) port
      rw [hse.2]
      unfold s1MergedPortEdge
      cases hk : s1PortEdgeKey d tag port with
      | none => rfl
      | some key =>
          dsimp only
          cases hfe : s1FindEdge d key with
          | none => simp [s1KeyB1Parity, hfe]
          | some e =>
              dsimp only
              obtain ⟨e', hf', heq'⟩ := hfind_pair e
              rw [hf']; dsimp only
              simp only [s1KeyB1Parity, hfe, leftBoundaryParity_single_edge_gen]
              change xor (s1LeftBoundaryPred d (uEp (s1ZGraph d) e)) (s1LeftBoundaryPred d (vEp (s1ZGraph d) e)) =
                     xor (s1MergedB1 d ((s1MergedEdgePairs d)[e'.val]'e'.isLt).1)
                         (s1MergedB1 d ((s1MergedEdgePairs d)[e'.val]'e'.isLt).2)
              rw [heq', ← hmap_B1, ← hmap_B1]
              unfold s1MergedEdgePairOf s1NormPair
              split
              · rfl
              · exact Bool.xor_comm _ _)
    (by
      intro e'
      have hmem : (s1MergedEdgePairs d)[e'.val]'e'.isLt ∈ s1MergedEdgePairs d := List.getElem_mem e'.isLt
      unfold s1MergedEdgePairs at hmem
      rw [mem_dedupList, List.mem_filter, List.mem_map] at hmem
      obtain ⟨⟨e, _, heq⟩, _⟩ := hmem
      obtain ⟨tag, htag, port, key, hk, hfe⟩ := s1_every_edge_realized d e
      refine ⟨tag, htag, port, ?_⟩
      unfold s1MergedPortEdge
      rw [hk]; dsimp only; rw [hfe]; dsimp only
      obtain ⟨e'', hf'', heq''⟩ := hfind_pair e
      rw [hf'']
      have heeq : e'' = e' :=
        Fin.ext (nodup_getElem_inj (s1MergedEdgePairs d) (dedupList_nodup _) e''.val e'.val e''.isLt e'.isLt (heq''.trans heq))
      rw [heeq])
    μ p hp0 hp_lt hloc
/-- **Main Theorem (`UFEffectiveDistance.main_theorem`)**:
    For every odd code distance `d ≥ 3` of the `[[d², 1, d]]` rotated surface code `Z`-memory experiment
    (adapted from Supplementary S1 of `arXiv:2602.20238`, McEwen–Bacon–Gidney syndrome extraction circuit, `d` rounds +
    final `Z`-basis data readout), simulated literally in the Pauli-`X` frame (`s1Simulate`) with explicit
    per-tick data idle locations during both ancilla reset (`dataResetIdle`, all `0 ≤ t < d`) and ancilla
    measurement (`dataMeasIdle`, all `0 ≤ t < d`), decoded solely from physical `Z`-detectors by the
    concrete Delfosse–Nickerson Union-Find decoder (`ufDecode`), under every circuit-level local
    stochastic Pauli noise distribution `μ` on all physical circuit locations (`s1PhysLocs d`, with zero
    location aggregation: `K = 2`, `M = 6`, `Δ = 12`) with parameter `p ∈ [0, p₀)` where
    `p₀ = (2^140 · 1728^14)⁻¹ > 0` (independent of `d`, `μ`, and boundary-vertex convention):
      (1) `p₀ > 0`,
      (2) On `s1ZGraph d` (per-face boundary vertices):
          `ℙ[s1PhysUFLogicalFailure] ≤ (p / p₀) ^ ⌈d / 14⌉` and
          `(ℙ[s1PhysUFLogicalFailure])^14 ≤ (p / p₀)^d`,
      (3) On concrete `s1MergedZGraph d` (2 merged boundary super-vertices of degree `Ω(d²)` with
          all parallel boundary edges collapsed):
          `ℙ[s1MergedUFLogicalFailure] ≤ (p / p₀) ^ ⌈d / 14⌉` and
          `(ℙ[s1MergedUFLogicalFailure])^14 ≤ (p / p₀)^d`,
      (4) Universally on ANY finite simple Definition-2 boundary-attachment graph `G'` compatible with
          `s1Simulate` (with zero degree, multiplicity, or boundary-cardinality assumptions on `G'`):
          `ℙ[s1Def2UFLogicalFailure G'] ≤ (p / p₀) ^ ⌈d / 14⌉` and
          `(ℙ[s1Def2UFLogicalFailure G'])^14 ≤ (p / p₀)^d`,
    establishing linear effective distance `η = 1 > log₃ 2` with `c = 1 / 14` uniformly across all
    Definition-2 boundary conventions. -/
theorem main_theorem
    {R : Type} [F : LinearOrderedField R]
    (d : Nat) (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (μ : FinProb (Fin (s1NumPhysLocs d) → Pauli2) R)
    (p : R)
    (hp0 : F.le F.zero p)
    (hp_lt : F.lt p (p0_const R 12 2 6))
    (hloc : ∀ S : List (Fin (s1NumPhysLocs d)), S.Nodup →
      F.le (prob μ (fun cfg => ∀ ℓ ∈ S, isFaulty2 (cfg ℓ) = true)) (fPow p S.length)) :
    F.lt F.zero (p0_const R 12 2 6) ∧
    (F.le (prob μ (fun cfg => s1PhysUFLogicalFailure d cfg = true))
          (fPow (fDiv p (p0_const R 12 2 6)) ((d + 13) / 14)) ∧
     F.le (fPow (prob μ (fun cfg => s1PhysUFLogicalFailure d cfg = true)) 14)
          (fPow (fDiv p (p0_const R 12 2 6)) d)) ∧
    (F.le (prob μ (fun cfg => s1MergedUFLogicalFailure d cfg = true))
          (fPow (fDiv p (p0_const R 12 2 6)) ((d + 13) / 14)) ∧
     F.le (fPow (prob μ (fun cfg => s1MergedUFLogicalFailure d cfg = true)) 14)
          (fPow (fDiv p (p0_const R 12 2 6)) d)) ∧
    (∀ {n' E' : Nat} (G' : FinGraph n' E') (B1' B2' : Fin n' → Bool)
      (_ : ∀ u, !(B1' u && B2' u) = true)
      (emb : Fin (s1NumVerts d) → Fin n')
      (_ : ∀ v, s1IsZAnc d (s1VertX d v) (s1VertY d v) = true → (B1' (emb v) || B2' (emb v)) = false)
      (_ : ∀ v₁ v₂, s1IsZAnc d (s1VertX d v₁) (s1VertY d v₁) = true →
        s1IsZAnc d (s1VertX d v₂) (s1VertY d v₂) = true → emb v₁ = emb v₂ → v₁ = v₂)
      (portEdge' : S1LocTag → Bool → Option (Fin E'))
      (_ : ∀ tag, tag ∈ s1PhysLocs d → ∀ port u,
        s1Def2PhysSyn d n' (fun u => B1' u || B2' u) emb
          (s1SimBits d (s1BasisB1 tag port) (s1BasisB2 tag port)) u =
        match portEdge' tag port with
        | none => false
        | some e' => syndrome G' (fun u => B1' u || B2' u) (fun e => e == e') u)
      (_ : ∀ tag, tag ∈ s1PhysLocs d → ∀ port,
        s1PhysLogicalZOf d (s1SimBits d (s1BasisB1 tag port) (s1BasisB2 tag port)) =
        match portEdge' tag port with
        | none => false
        | some e' => leftBoundaryParity G' B1' (fun e => e == e'))
      (_ : ∀ e' : Fin E', ∃ tag, tag ∈ s1PhysLocs d ∧ ∃ port, portEdge' tag port = some e'),
      F.le (prob μ (fun cfg => s1Def2UFLogicalFailure d n' E' G' B1' B2' emb cfg = true))
           (fPow (fDiv p (p0_const R 12 2 6)) ((d + 13) / 14)) ∧
      F.le (fPow (prob μ (fun cfg => s1Def2UFLogicalFailure d n' E' G' B1' B2' emb cfg = true)) 14)
           (fPow (fDiv p (p0_const R 12 2 6)) d)) := by
  have h1 := uf_linear_effective_distance
    (s1ZGraph d) 12 (by omega) (s1ZGraph_deg_le_12 d)
    (s1PhysCircuitMap d) d (by omega)
    (s1Boundary d) (s1LeftBoundaryList d) (s1RightBoundaryPred d)
    (s1LeftBoundaryList_card_le d hd hodd)
    (s1ZGraph_dist_ge_d d)
    μ (fun cfg ℓ => isFaulty2 (cfg ℓ)) (s1PhysEdgeParity d)
    (s1PhysEdgeParity_sub_induced d)
    p hp0 hp_lt hloc
    (fun cfg => s1PhysUFLogicalFailure d cfg = true)
    (by
      intro cfg _ hfail
      rw [s1PhysUFLogicalFailure_eq_ufLogicalFailure d hd cfg] at hfail
      refine ⟨mkUFTrace (s1ZGraph d) (s1Boundary d) (s1PhysEdgeParity d cfg),
        mkUFTrace_valid (s1ZGraph d) (s1Boundary d) (s1PhysEdgeParity d cfg),
        mkUFTrace_forestValid (s1ZGraph d) (s1Boundary d) (s1PhysEdgeParity d cfg), ?_⟩
      obtain ⟨u, v, w, hB1u, hB2v, hw⟩ :=
        logical_failure_implies_spanning_walk
          (s1ZGraph d) (s1Boundary d) (s1LeftBoundaryPred d) (s1RightBoundaryPred d)
          (fun _ => rfl) (s1Boundary_disj d hd) (s1PhysEdgeParity d cfg) hfail
      exact ⟨u, (mem_s1LeftBoundaryList_iff d u).mpr hB1u, v, hB2v, w, hw⟩)
  have h2 := s1_merged_boundary_main_theorem d hd hodd μ p hp0 hp_lt hloc
  refine ⟨h1.1, ⟨h1.2.1, h1.2.2⟩, ⟨h2.2.1, h2.2.2⟩, ?_⟩
  intro n' E' G' B1' B2' hdisj emb hint hinj portEdge' hcs hcl hreal
  have h3 := s1_def2_boundary_invariant_transfer d hd hodd G' B1' B2' hdisj emb hint hinj portEdge' hcs hcl hreal μ p hp0 hp_lt hloc
  exact ⟨h3.2.1, h3.2.2⟩
end S1SurfaceCode
end UFEffectiveDistance
