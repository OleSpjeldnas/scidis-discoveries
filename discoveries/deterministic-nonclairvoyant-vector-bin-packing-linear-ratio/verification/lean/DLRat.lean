import DLDefs

/-! # Algebraic and Exponential Lemmas in Pure `Rat`

Sections 1 and 3 copied from `datacenter-dvbp-beyond-any-fit-barrier/DVBPRatLemmas.lean`. -/

namespace DVBP

private theorem rat_natCast_le {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) := by
  have hk : m + (n - m) = n := (by omega)
  have hs : ((m + (n - m) : Nat) : Rat) = (m : Rat) + ((n - m : Nat) : Rat) := (by grind); rw [hk] at hs; grind
private theorem rat_natCast_lt {m n : Nat} (h : m < n) : (m : Rat) < (n : Rat) := by
  have := rat_natCast_le (by omega : m + 1 ≤ n); grind
private theorem rat_natCast_sub {m n : Nat} (h : n ≤ m) : ((m - n : Nat) : Rat) = (m : Rat) - (n : Rat) := by
  have hk : (m - n) + n = m := (by omega)
  have hs : (((m - n) + n : Nat) : Rat) = ((m - n : Nat) : Rat) + (n : Rat) := (by grind); rw [hk] at hs; grind
private theorem rat_two_pow (n : Nat) : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ n := by
  induction n with | zero => rfl | succ _ ih => rw [Nat.pow_succ, Rat.pow_succ]; grind
private theorem rat_inv_pos {c : Rat} (hc : 0 < c) : 0 < (1 : Rat) / c := by
  by_cases h : 0 < (1 : Rat) / c; · exact h
  have := Rat.mul_le_mul_of_nonneg_right (by grind : (1 : Rat) / c ≤ 0) (by grind : 0 ≤ c)
  have : ((1 : Rat) / c) * c = 1 := (by grind); grind
private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have := Rat.mul_nonneg ha (by have := rat_inv_pos hb; grind : 0 ≤ (1 : Rat) / b)
  have : a * ((1 : Rat) / b) = a / b := (by grind); grind
private theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := Rat.mul_le_mul_of_nonneg_right h (by grind : 0 ≤ c); have : (b / c) * c = b := (by grind); grind
  · have := Rat.mul_le_mul_of_nonneg_right h (by have := rat_inv_pos hc; grind : 0 ≤ (1 : Rat) / c)
    have : (a * c) * ((1 : Rat) / c) = a := (by grind); have : b * ((1 : Rat) / c) = b / c := (by grind); grind
private theorem rat_div_lt_iff {a b c : Rat} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hlt : a < b * c; · exact hlt
    have := (rat_le_div_iff hc).mpr (by grind : b * c ≤ a); grind
  · by_cases hlt : a / c < b; · exact hlt
    have := (rat_le_div_iff hc).mp (by grind : b ≤ a / c); grind
private theorem rat_mul_lt_mul_of_pos_left {a b c : Rat} (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  by_cases h : c * a < c * b; · exact h
  have := Rat.mul_le_mul_of_nonneg_left (by grind : c * b ≤ c * a) (by have := rat_inv_pos hc; grind : 0 ≤ (1 : Rat) / c)
  have : ((1 : Rat) / c) * (c * b) = b := (by grind); have : ((1 : Rat) / c) * (c * a) = a := (by grind); grind

/-! ## 1. `listSum`, `finSum`, and `listProd` Algebra -/

@[simp] theorem listSum_nil {α : Type} (f : α → Rat) : listSum ([] : List α) f = 0 := by rfl
@[simp] theorem listSum_cons {α : Type} (x : α) (xs : List α) (f : α → Rat) : listSum (x :: xs) f = f x + listSum xs f := by rfl
theorem listSum_append {α : Type} (xs ys : List α) (f : α → Rat) : listSum (xs ++ ys) f = listSum xs f + listSum ys f := by
  induction xs with | nil => simp [listSum]; grind | cons _ _ ih => simp [ih]; grind
theorem listSum_map {α β : Type} (xs : List α) (g : α → β) (f : β → Rat) : listSum (xs.map g) f = listSum xs (fun x => f (g x)) := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]
theorem listSum_add {α : Type} (xs : List α) (f g : α → Rat) : listSum xs (fun x => f x + g x) = listSum xs f + listSum xs g := by
  induction xs with | nil => simp; grind | cons _ _ ih => simp [ih]; grind
theorem listSum_const_mul {α : Type} (c : Rat) (xs : List α) (f : α → Rat) : listSum xs (fun x => c * f x) = c * listSum xs f := by
  induction xs with | nil => simp | cons _ _ ih => simp [ih]; grind
theorem listSum_nonneg {α : Type} {xs : List α} {f : α → Rat} (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ listSum xs f := by
  induction xs with | nil => simp | cons x rest ih => have := h x List.mem_cons_self; have := ih (fun y hy => h y (List.mem_cons_of_mem x hy)); simp; grind
theorem listSum_le_listSum {α : Type} {xs : List α} {f g : α → Rat} (h : ∀ x ∈ xs, f x ≤ g x) : listSum xs f ≤ listSum xs g := by
  induction xs with | nil => simp | cons x rest ih => have := h x List.mem_cons_self; have := ih (fun y hy => h y (List.mem_cons_of_mem x hy)); simp; grind
theorem mem_le_listSum_of_nonneg {α : Type} {x : α} {xs : List α} {f : α → Rat} (hx : x ∈ xs) (hf : ∀ y ∈ xs, 0 ≤ f y) : f x ≤ listSum xs f := by
  induction xs with
  | nil => cases hx
  | cons y rest ih =>
    cases List.mem_cons.mp hx with
    | inl h => subst h; have := listSum_nonneg (fun z hz => hf z (List.mem_cons_of_mem x hz)); simp; grind
    | inr h => have := hf y List.mem_cons_self; have := ih h (fun z hz => hf z (List.mem_cons_of_mem y hz)); simp; grind
theorem fin_le_finSum_of_nonneg {d : Nat} {j : Fin d} {f : Fin d → Rat} (hf : ∀ j' : Fin d, 0 ≤ f j') : f j ≤ finSum d f := by
  exact mem_le_listSum_of_nonneg (List.mem_finRange j) (fun j' _ => hf j')

@[simp] theorem listProd_nil {α : Type} (f : α → Rat) : listProd ([] : List α) f = 1 := by rfl
@[simp] theorem listProd_cons {α : Type} (x : α) (xs : List α) (f : α → Rat) : listProd (x :: xs) f = f x * listProd xs f := by rfl
theorem listProd_append {α : Type} (xs ys : List α) (f : α → Rat) : listProd (xs ++ ys) f = listProd xs f * listProd ys f := by
  induction xs with | nil => simp | cons _ _ ih => simp [ih]; grind
theorem listProd_nonneg {α : Type} {xs : List α} {f : α → Rat} (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ listProd xs f := by
  induction xs with | nil => simp; decide | cons x rest ih => exact Rat.mul_nonneg (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
theorem listProd_pos {α : Type} {xs : List α} {f : α → Rat} (h : ∀ x ∈ xs, 0 < f x) : 0 < listProd xs f := by
  induction xs with
  | nil => simp; decide
  | cons x rest ih => have := rat_mul_lt_mul_of_pos_left (ih (fun y hy => h y (List.mem_cons_of_mem x hy))) (h x List.mem_cons_self); simp only [listProd_cons]; grind
theorem listProd_le_listProd {α : Type} {xs : List α} {f g : α → Rat} (hf : ∀ x ∈ xs, 0 ≤ f x) (hfg : ∀ x ∈ xs, f x ≤ g x) : listProd xs f ≤ listProd xs g := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [listProd_cons]; have hx0 := hf x List.mem_cons_self; have hxg := hfg x List.mem_cons_self
    have hp0 := listProd_nonneg (fun y hy => hf y (List.mem_cons_of_mem x hy))
    have hpg := ih (fun y hy => hf y (List.mem_cons_of_mem x hy)) (fun y hy => hfg y (List.mem_cons_of_mem x hy))
    have := Rat.mul_le_mul_of_nonneg_right hxg hp0; have := Rat.mul_le_mul_of_nonneg_left hpg (by grind : 0 ≤ g x); grind

/-! ## 3. Pure-`Rat` Exponential Upper Bound -/
private def fact : Nat → Nat | 0 => 1 | n + 1 => (n + 1) * fact n
private def scaledExp : Nat → Rat → Rat | 0, _ => 1 | N + 1, S => ((N + 1 : Nat) : Rat) * scaledExp N S + S ^ (N + 1)
private def scaledExp_one_nat : Nat → Nat | 0 => 1 | n + 1 => (n + 1) * scaledExp_one_nat n + 1
private theorem pow_nonneg {S : Rat} (hS : 0 ≤ S) (m : Nat) : 0 ≤ S ^ m := by
  induction m with | zero => rw [Rat.pow_zero]; decide | succ _ ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih hS
private theorem pow_add_first_order {S x : Rat} (hS : 0 ≤ S) (hx : 0 ≤ x) (k : Nat) :
    S ^ (k + 1) + ((k + 1 : Nat) : Rat) * S ^ k * x ≤ (S + x) ^ (k + 1) := by
  induction k with
  | zero => simp [Rat.pow_succ]
  | succ m ih =>
    have hm := Rat.mul_le_mul_of_nonneg_right ih (by grind : 0 ≤ S + x)
    have := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ ((m + 1 : Nat) : Rat)) (pow_nonneg hS m)) (Rat.mul_nonneg hx hx)
    rw [Rat.pow_succ (S + x) (m + 1)]; simp only [Rat.pow_succ] at hm ⊢; grind
private theorem scaledExp_step {S x : Rat} (hS : 0 ≤ S) (hx : 0 ≤ x) (N : Nat) :
    scaledExp (N + 1) S + ((N + 1 : Nat) : Rat) * x * scaledExp N S ≤ scaledExp (N + 1) (S + x) := by
  induction N with
  | zero => simp [scaledExp, Rat.pow_succ]; grind
  | succ m ih =>
    have hm := Rat.mul_le_mul_of_nonneg_left ih (by grind : 0 ≤ ((m + 2 : Nat) : Rat)); have hb := pow_add_first_order hS hx (m + 1)
    change ((m + 2 : Nat) : Rat) * scaledExp (m + 1) S + S ^ (m + 2) + ((m + 2 : Nat) : Rat) * x * (((m + 1 : Nat) : Rat) * scaledExp m S + S ^ (m + 1)) ≤ ((m + 2 : Nat) : Rat) * scaledExp (m + 1) (S + x) + (S + x) ^ (m + 2)
    have hlhs : ((m + 2 : Nat) : Rat) * scaledExp (m + 1) S + S ^ (m + 2) + ((m + 2 : Nat) : Rat) * x * (((m + 1 : Nat) : Rat) * scaledExp m S + S ^ (m + 1)) = ((m + 2 : Nat) : Rat) * (scaledExp (m + 1) S + ((m + 1 : Nat) : Rat) * x * scaledExp m S) + (S ^ (m + 2) + ((m + 2 : Nat) : Rat) * S ^ (m + 1) * x) := (by grind); rw [hlhs]; grind
private theorem fact_mul_prod_le_scaledExp (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x) :
    (fact xs.length : Rat) * listProd xs (fun x => 1 + x) ≤ scaledExp xs.length (listSum xs id) := by
  induction xs with
  | nil => simp [fact, scaledExp]
  | cons x rest ih =>
    have hx0 := hx x List.mem_cons_self; have hrest : ∀ y ∈ rest, 0 ≤ y := fun y hy => hx y (List.mem_cons_of_mem x hy)
    have hS0 : 0 ≤ listSum rest id := listSum_nonneg (f := id) hrest
    have hm := Rat.mul_le_mul_of_nonneg_left (ih hrest) (Rat.mul_nonneg (by grind : 0 ≤ ((rest.length + 1 : Nat) : Rat)) (by grind : 0 ≤ 1 + x))
    have hstep := scaledExp_step hS0 hx0 rest.length; have hp := pow_nonneg hS0 (rest.length + 1)
    have hf : (fact (rest.length + 1) : Rat) = ((rest.length + 1 : Nat) : Rat) * (fact rest.length : Rat) := (by change (((rest.length + 1) * fact rest.length : Nat) : Rat) = _; grind)
    have hxp : scaledExp (rest.length + 1) (listSum rest id) = ((rest.length + 1 : Nat) : Rat) * scaledExp rest.length (listSum rest id) + (listSum rest id) ^ (rest.length + 1) := rfl
    have hlhs : ((rest.length + 1 : Nat) : Rat) * (1 + x) * ((fact rest.length : Rat) * listProd rest (fun y => 1 + y)) = (fact (rest.length + 1) : Rat) * ((1 + x) * listProd rest (fun y => 1 + y)) := by grind
    have hrhs : ((rest.length + 1 : Nat) : Rat) * (1 + x) * scaledExp rest.length (listSum rest id) = ((rest.length + 1 : Nat) : Rat) * scaledExp rest.length (listSum rest id) + ((rest.length + 1 : Nat) : Rat) * x * scaledExp rest.length (listSum rest id) := by grind
    rw [hlhs, hrhs] at hm; have hadd : listSum rest id + x = x + listSum rest id := (by grind); simp only [listProd_cons, listSum_cons, List.length_cons]
    change (fact (rest.length + 1) : Rat) * ((1 + x) * listProd rest (fun y => 1 + y)) ≤ scaledExp (rest.length + 1) (x + listSum rest id); rw [← hadd]; grind
private theorem scaledExp_one_eq (n : Nat) : scaledExp n 1 = (scaledExp_one_nat n : Rat) := by
  induction n with
  | zero => rfl
  | succ k ih => have h1 : (1 : Rat) ^ (k + 1) = 1 := (by clear ih; induction (k + 1) with | zero => rfl | succ _ ihj => rw [Rat.pow_succ, ihj]; grind); simp only [scaledExp, scaledExp_one_nat, ih, h1]; grind
private theorem two_pow_scaledExp_one_le (k : Nat) : 2 ^ k * scaledExp_one_nat (k + 1) ≤ (3 * 2 ^ k - 1) * fact (k + 1) := by
  induction k with
  | zero => decide
  | succ m ih =>
    have h2f : 2 ^ (m + 1) ≤ fact (m + 2) := by
      clear ih; induction m with | zero => decide | succ j ihj => change 2 ^ (j + 2) ≤ (j + 3) * fact (j + 2); have hp : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := (by rw [Nat.pow_succ]; omega); rw [hp]; exact Nat.mul_le_mul (by omega) ihj
    have hm := Nat.mul_le_mul_left (2 * (m + 2)) ih; have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow; have hp2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    change 2 ^ (m + 1) * ((m + 2) * scaledExp_one_nat (m + 1) + 1) ≤ (3 * 2 ^ (m + 1) - 1) * ((m + 2) * fact (m + 1))
    have : 2 ^ (m + 1) * ((m + 2) * scaledExp_one_nat (m + 1) + 1) = 2 * (m + 2) * (2 ^ m * scaledExp_one_nat (m + 1)) + 2 ^ (m + 1) := by grind
    have : (3 * 2 ^ (m + 1) - 1) * ((m + 2) * fact (m + 1)) = 2 * (m + 2) * ((3 * 2 ^ m - 1) * fact (m + 1)) + (m + 2) * fact (m + 1) := (by have hsub : 3 * 2 ^ (m + 1) - 1 = 2 * (3 * 2 ^ m - 1) + 1 := (by omega); rw [hsub]; grind)
    change _ ≤ (m + 2) * fact (m + 1) at h2f; omega
private theorem prod_one_add_le_three_of_sum_le_one (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x) (hsum : listSum xs id ≤ 1) : listProd xs (fun x => 1 + x) ≤ 3 := by
  let pad := 1 - listSum xs id
  have hpad : ∀ y ∈ pad :: xs, 0 ≤ y := fun y hy => by cases List.mem_cons.mp hy with | inl h => subst h; dsimp [pad]; grind | inr h => exact hx y h
  have h1 := fact_mul_prod_le_scaledExp (pad :: xs) hpad
  have hs1 : listSum (pad :: xs) id = 1 := (by simp [pad, id]; grind); rw [hs1, List.length_cons, scaledExp_one_eq] at h1
  have hnat := Nat.le_trans (two_pow_scaledExp_one_le xs.length) (Nat.mul_le_mul_right _ (by omega : 3 * 2 ^ xs.length - 1 ≤ 3 * 2 ^ xs.length))
  have hrat := rat_natCast_le <| Nat.le_of_mul_le_mul_left (by grind : 2 ^ xs.length * scaledExp_one_nat (xs.length + 1) ≤ 2 ^ xs.length * (3 * fact (xs.length + 1))) Nat.one_le_two_pow
  have hfpos : 1 ≤ fact (xs.length + 1) := by induction (xs.length + 1) with | zero => decide | succ _ ih => exact Nat.le_trans (by omega) (Nat.mul_le_mul (m₁ := 1) (n₁ := 1) (by omega) ih)
  have hf0 : 0 < (fact (xs.length + 1) : Rat) := by have := rat_natCast_le hfpos; grind
  have hp0 := listProd_nonneg (xs := xs) (f := fun x => 1 + x) (fun x h => by have := hx x h; grind)
  have hmul := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right (by dsimp [pad]; grind : (1 : Rat) ≤ 1 + pad) hp0) (by grind : 0 ≤ (fact (xs.length + 1) : Rat))
  simp only [listProd_cons] at h1
  have hfin : (fact (xs.length + 1) : Rat) * listProd xs (fun x => 1 + x) ≤ 3 * (fact (xs.length + 1) : Rat) := by grind
  have hinv := Rat.mul_le_mul_of_nonneg_left hfin (by have := rat_inv_pos hf0; grind : 0 ≤ (1 : Rat) / (fact (xs.length + 1) : Rat))
  have : ((1 : Rat) / (fact (xs.length + 1) : Rat)) * ((fact (xs.length + 1) : Rat) * listProd xs (fun x => 1 + x)) = listProd xs (fun x => 1 + x) := by grind
  have : ((1 : Rat) / (fact (xs.length + 1) : Rat)) * (3 * (fact (xs.length + 1) : Rat)) = 3 := (by grind); grind
private theorem split_list_at_cap (xs : List Rat) (c : Rat) (hx : ∀ x ∈ xs, 0 ≤ x) (hc0 : 0 ≤ c) (hclt : c < listSum xs id) :
    ∃ us vs : List Rat, (∀ u ∈ us, 0 ≤ u) ∧ (∀ v ∈ vs, 0 ≤ v) ∧ listSum us id = c ∧ listSum us id + listSum vs id = listSum xs id ∧
      listProd xs (fun x => 1 + x) ≤ listProd us (fun x => 1 + x) * listProd vs (fun x => 1 + x) := by
  induction xs generalizing c with
  | nil => simp at hclt; grind
  | cons x rest ih =>
    have hx0 := hx x List.mem_cons_self; have hrest : ∀ y ∈ rest, 0 ≤ y := fun y hy => hx y (List.mem_cons_of_mem x hy)
    by_cases hcx : c ≤ x
    · refine ⟨[c], (x - c) :: rest, ?_, ?_, by simp [id]; grind, by simp [id]; grind, ?_⟩
      · intro u hu; simp at hu; subst hu; exact hc0
      · intro v hv; simp at hv; cases hv with | inl h => subst h; grind | inr h => exact hrest v h
      · simp only [listProd_cons, listProd_nil]; have hp0 := listProd_nonneg (xs := rest) (f := fun y => 1 + y) (fun y hy => by have := hrest y hy; grind)
        have hmul : 1 + x ≤ (1 + c) * (1 + (x - c)) := (by have := Rat.mul_nonneg hc0 (by grind : 0 ≤ x - c); grind); have := Rat.mul_le_mul_of_nonneg_right hmul hp0; grind
    · obtain ⟨us', vs', hus', hvs', hsum1, hsum2, hprod⟩ := ih (c - x) hrest (by grind) (by simp [id] at hclt; grind)
      refine ⟨x :: us', vs', ?_, hvs', by simp [id, hsum1]; grind, by simp [id] at hsum1 hsum2 ⊢; grind, ?_⟩
      · intro u hu; simp at hu; cases hu with | inl h => subst h; exact hx0 | inr h => exact hus' u h
      · simp only [listProd_cons]; have := Rat.mul_le_mul_of_nonneg_left hprod (by grind : 0 ≤ 1 + x); grind

theorem prod_one_add_le_pow_three (xs : List Rat) (K : Nat) (hnonneg : ∀ x ∈ xs, 0 ≤ x) (hsum : listSum xs id ≤ (K : Rat)) : listProd xs (fun x => 1 + x) ≤ (3 : Rat) ^ K := by
  induction K generalizing xs with
  | zero =>
    have hle1 : listProd xs (fun x => 1 + x) ≤ listProd xs (fun _ => 1) := by
      apply listProd_le_listProd (fun x hx => by have := hnonneg x hx; grind)
      intro x hx; have hxm : id x ≤ listSum xs id := mem_le_listSum_of_nonneg hx hnonneg; dsimp [id] at hxm; grind
    have hone : listProd xs (fun _ => 1) = 1 := (by clear hle1 hsum hnonneg; induction xs with | nil => rfl | cons _ _ ih => simp [ih]); rw [hone] at hle1; exact hle1
  | succ k ih =>
    by_cases hle1 : listSum xs id ≤ 1
    · have h3 := prod_one_add_le_three_of_sum_le_one xs hnonneg hle1
      have : (1 : Rat) ≤ (3 : Rat) ^ k := (by clear ih h3 hle1 hsum hnonneg xs; induction k with | zero => decide | succ _ _ => rw [Rat.pow_succ]; grind); rw [Rat.pow_succ]; grind
    · obtain ⟨us, vs, hus, hvs, _, _, hprod⟩ := split_list_at_cap xs 1 hnonneg (by decide) (by grind)
      have hu3 := prod_one_add_le_three_of_sum_le_one us hus (by grind); have hvk := ih vs hvs (by grind)
      have hpv0 := listProd_nonneg (xs := vs) (f := fun x => 1 + x) (fun v hv => by have := hvs v hv; grind)
      have := Rat.mul_le_mul_of_nonneg_right hu3 hpv0; have := Rat.mul_le_mul_of_nonneg_left hvk (by decide : (0 : Rat) ≤ 3); rw [Rat.pow_succ]; grind

theorem prod_one_add_le_two_pow_even (xs : List Rat) (K : Nat) (hnonneg : ∀ x ∈ xs, 0 ≤ x) (hsum : listSum xs id ≤ (K : Rat)) :
    listProd xs (fun x => 1 + x) ≤ ((2 ^ (2 * K) : Nat) : Rat) := by
  have h3 := prod_one_add_le_pow_three xs K hnonneg hsum
  have : (3 : Rat) ^ K ≤ ((2 ^ (2 * K) : Nat) : Rat) := by
    rw [rat_two_pow]; clear h3 hsum hnonneg xs; induction K with
    | zero => decide
    | succ k ih =>
      have he : 2 * (k + 1) = 2 * k + 2 := (by omega)
      rw [he, Rat.pow_succ (3 : Rat) k, Rat.pow_succ (2 : Rat) (2 * k + 1), Rat.pow_succ (2 : Rat) (2 * k)]; have := pow_nonneg (S := 3) (by decide) k; grind
  grind

/-! ## 4. Pure-`Rat` Greedy Prefix Block-Product Lower Bounds -/
theorem one_add_listSum_le_listProd {α : Type} (xs : List α) (f : α → Rat) (hf : ∀ x ∈ xs, 0 ≤ f x) :
    1 + listSum xs f ≤ listProd xs (fun x => 1 + f x) := by
  induction xs with
  | nil => simp; grind
  | cons x rest ih =>
    have hrest : ∀ y ∈ rest, 0 ≤ f y := fun y hy => hf y (List.mem_cons_of_mem x hy)
    have := Rat.mul_le_mul_of_nonneg_left (ih hrest) (by have := hf x List.mem_cons_self; grind : 0 ≤ 1 + f x)
    have := Rat.mul_nonneg (hf x List.mem_cons_self) (listSum_nonneg hrest); simp only [listSum_cons, listProd_cons]; grind

end DVBP
