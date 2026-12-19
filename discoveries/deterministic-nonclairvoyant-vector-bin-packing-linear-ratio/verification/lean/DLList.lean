import DLRat

/-! # Additional `listSum` / `listProd` / cast lemmas (pure `Rat`, no Mathlib) -/

namespace DVBP

theorem natCast_le' {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; grind
theorem natCast_lt' {m n : Nat} (h : m < n) : (m : Rat) < (n : Rat) := by
  have := natCast_le' (by omega : m + 1 ≤ n); grind
theorem natCast_nonneg' (n : Nat) : (0 : Rat) ≤ (n : Rat) := natCast_le' (Nat.zero_le n)
theorem natCast_pow' (a n : Nat) : ((a ^ n : Nat) : Rat) = (a : Rat) ^ n := by
  induction n with | zero => rfl | succ k ih => rw [Nat.pow_succ, Rat.pow_succ]; grind
theorem natCast_le_iff' {m n : Nat} : (m : Rat) ≤ (n : Rat) ↔ m ≤ n := by
  refine ⟨fun h => ?_, natCast_le'⟩
  by_cases hmn : m ≤ n; · exact hmn
  have := natCast_lt' (by omega : n < m); grind
theorem rpow_nonneg' {x : Rat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with | zero => rw [Rat.pow_zero]; decide | succ _ ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih hx
theorem rpow_pos' {x : Rat} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; decide
  | succ _ ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih hx
theorem one_le_rpow' {x : Rat} (hx : 1 ≤ x) (n : Nat) : 1 ≤ x ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; exact Rat.le_refl
  | succ k ih =>
    rw [Rat.pow_succ]; have := Rat.mul_le_mul_of_nonneg_left hx (by grind : 0 ≤ x ^ k); grind
theorem rpow_add' (x : Rat) (m k : Nat) : x ^ (m + k) = x ^ m * x ^ k := by
  induction k with
  | zero => rw [Nat.add_zero, Rat.pow_zero]; grind
  | succ j ih => rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ]; grind
theorem one_pow' (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with | zero => rfl | succ _ ih => rw [Rat.pow_succ, ih]; grind
theorem rpow_le_rpow_left' {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    have h1 := Rat.mul_le_mul_of_nonneg_right ih hx
    have h2 := Rat.mul_le_mul_of_nonneg_left hxy (rpow_nonneg' (Rat.le_trans hx hxy) k); grind
theorem rpow_le_rpow_right' {x : Rat} (hx : 1 ≤ x) {m n : Nat} (hmn : m ≤ n) : x ^ m ≤ x ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [rpow_add']; have h1 := one_le_rpow' hx k
  have := Rat.mul_le_mul_of_nonneg_left h1 (rpow_nonneg' (by grind : (0 : Rat) ≤ x) m); grind
theorem rpow_mul' (x : Rat) (m n : Nat) : x ^ (m * n) = (x ^ m) ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ k ih => rw [Nat.mul_succ, rpow_add', ih, Rat.pow_succ]

theorem listSum_congr' {α : Type} (xs : List α) {f g : α → Rat} (h : ∀ x ∈ xs, f x = g x) :
    listSum xs f = listSum xs g := by
  induction xs with
  | nil => rfl
  | cons x _ ih => simp only [listSum_cons]; rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]
theorem listProd_congr' {α : Type} (xs : List α) {f g : α → Rat} (h : ∀ x ∈ xs, f x = g x) :
    listProd xs f = listProd xs g := by
  induction xs with
  | nil => rfl
  | cons x _ ih => simp only [listProd_cons]; rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]
theorem listProd_mul' {α : Type} (xs : List α) (f g : α → Rat) :
    listProd xs (fun x => f x * g x) = listProd xs f * listProd xs g := by
  induction xs with | nil => simp | cons _ _ ih => simp only [listProd_cons, ih]; grind
theorem listSum_zero' {α : Type} (xs : List α) : listSum xs (fun _ => 0) = 0 := by
  induction xs with | nil => rfl | cons _ _ ih => simp only [listSum_cons, ih]; grind
theorem listSum_const' {α : Type} (xs : List α) (c : Rat) : listSum xs (fun _ => c) = c * (xs.length : Rat) := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [listSum_cons, ih, List.length_cons]; grind
theorem listProd_const' {α : Type} (xs : List α) (c : Rat) : listProd xs (fun _ => c) = c ^ xs.length := by
  induction xs with
  | nil => simp [Rat.pow_zero]
  | cons _ _ ih => simp only [listProd_cons, ih, List.length_cons, Rat.pow_succ]; grind
theorem listSum_mul_const' {α : Type} (xs : List α) (f : α → Rat) (c : Rat) :
    listSum xs (fun x => f x * c) = listSum xs f * c := by
  induction xs with | nil => simp | cons _ _ ih => simp only [listSum_cons, ih]; grind
theorem listSum_sub' {α : Type} (xs : List α) (f g : α → Rat) :
    listSum xs (fun x => f x - g x) = listSum xs f - listSum xs g := by
  induction xs with | nil => simp only [listSum_nil]; grind | cons _ _ ih => simp only [listSum_cons, ih]; grind
theorem listSum_comm' {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    listSum xs (fun x => listSum ys (fun y => f x y)) = listSum ys (fun y => listSum xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [listSum_nil, listSum_zero']
  | cons x _ ih => simp only [listSum_cons, ih]; rw [← listSum_add]
theorem listSum_le_of_nodup_subset' {α : Type} (s bins : List α) (f : α → Rat)
    (hs : s.Nodup) (hsub : ∀ x ∈ s, x ∈ bins) (hf : ∀ x ∈ bins, 0 ≤ f x) : listSum s f ≤ listSum bins f := by
  induction s generalizing bins with
  | nil => simp only [listSum_nil]; exact listSum_nonneg hf
  | cons x s' ih =>
    rcases List.nodup_cons.mp hs with ⟨hx_notin, hs'⟩
    obtain ⟨b1, b2, rfl⟩ := List.mem_iff_append.mp (hsub x (.head _))
    have hsub' : ∀ y ∈ s', y ∈ b1 ++ b2 := fun y hy => by
      rcases List.mem_append.mp (hsub y (.tail _ hy)) with h1 | h2; · exact List.mem_append_left b2 h1
      rcases List.mem_cons.mp h2 with rfl | h2'; · exact False.elim (hx_notin hy)
      exact List.mem_append_right b1 h2'
    have hf' : ∀ y ∈ b1 ++ b2, 0 ≤ f y := fun y hy => by
      rcases List.mem_append.mp hy with h1 | h2
      · exact hf y (List.mem_append_left _ h1)
      · exact hf y (List.mem_append_right _ (List.mem_cons_of_mem _ h2))
    have hih := ih (b1 ++ b2) hs' hsub' hf'; simp only [listSum_cons, listSum_append] at hih ⊢; grind
theorem length_le_of_nodup_subset' {α : Type} (s bins : List α) (hs : s.Nodup) (hsub : ∀ x ∈ s, x ∈ bins) :
    (s.length : Rat) ≤ (bins.length : Rat) := by
  have h := listSum_le_of_nodup_subset' s bins (fun _ => 1) hs hsub (fun _ _ => by decide)
  rw [listSum_const', listSum_const'] at h; grind
theorem listSum_ite_count' {α : Type} (xs : List α) (p : α → Bool) :
    listSum xs (fun x => if p x then 1 else 0) = ((xs.filter p).length : Rat) := by
  induction xs with
  | nil => simp
  | cons x _ ih =>
    simp only [listSum_cons, ih, List.filter_cons]
    cases p x <;> simp <;> grind
theorem exists_le_of_listSum_le' {α : Type} (xs : List α) (f : α → Rat) (v : Rat)
    (hne : xs ≠ []) (h : listSum xs f ≤ (xs.length : Rat) * v) : ∃ x ∈ xs, f x ≤ v := by
  by_cases hall : ∀ x ∈ xs, v < f x
  · exfalso
    rcases xs with _ | ⟨y, ys⟩; · exact hne rfl
    have h1 := hall y (.head _)
    have h2 : listSum ys (fun _ => v) ≤ listSum ys f :=
      listSum_le_listSum (fun x hx => by have := hall x (.tail _ hx); grind)
    rw [listSum_const'] at h2; simp only [listSum_cons, List.length_cons] at h; grind
  · simp only [Classical.not_forall] at hall
    obtain ⟨x, hx, hxv⟩ := hall; exact ⟨x, hx, by grind⟩
theorem listProd_one_add_ite_eq' (xs : List Nat) (c : Nat) (y : Rat) (hc : c ∈ xs) (hnd : xs.Nodup) :
    listProd xs (fun b => 1 + if b == c then y else 0) = 1 + y := by
  induction xs with
  | nil => cases hc
  | cons x rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hrest⟩
    simp only [listProd_cons]
    by_cases hxc : x = c
    · subst hxc
      have hone : listProd rest (fun b => 1 + if b == x then y else 0) = 1 := by
        rw [listProd_congr' rest (g := fun _ => 1)]
        · rw [listProd_const', one_pow']
        · intro b hb; have : b ≠ x := fun h => hx (h ▸ hb); simp [this]; grind
      rw [hone]; simp
    · have hcr : c ∈ rest := by cases hc with | head => exact absurd rfl hxc | tail _ h => exact h
      rw [ih hcr hrest]; simp [hxc]; grind
theorem pow_filter_le_listProd' {α : Type} (xs : List α) (f : α → Rat) (p : α → Bool) (c : Rat)
    (hc : 1 ≤ c) (hf1 : ∀ x ∈ xs, 1 ≤ f x) (hfc : ∀ x ∈ xs, p x = true → c ≤ f x) :
    c ^ (xs.filter p).length ≤ listProd xs f := by
  induction xs with
  | nil => simp [Rat.pow_zero]
  | cons x rest ih =>
    have ih' := ih (fun y hy => hf1 y (.tail _ hy)) (fun y hy hp => hfc y (.tail _ hy) hp)
    have hP1 : 0 ≤ listProd rest f := listProd_nonneg (fun y hy => by have := hf1 y (.tail _ hy); grind)
    have hc0 : 0 ≤ c ^ (rest.filter p).length := rpow_nonneg' (by grind) _
    simp only [List.filter_cons, listProd_cons]
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := Rat.mul_le_mul_of_nonneg_right (hf1 x (.head _)) hP1; grind
    · simp only [↓reduceIte, List.length_cons, Rat.pow_succ]
      have h1 := Rat.mul_le_mul_of_nonneg_left ih' (by grind : 0 ≤ c)
      have h2 := Rat.mul_le_mul_of_nonneg_right (hfc x (.head _) hpx) hP1; grind
theorem listProd_ge_one' {α : Type} (xs : List α) (f : α → Rat) (h : ∀ x ∈ xs, 1 ≤ f x) : 1 ≤ listProd xs f := by
  have := pow_filter_le_listProd' xs f (fun _ => false) 1 Rat.le_refl h (fun _ _ hp => by cases hp)
  rwa [one_pow'] at this
theorem listProd_le_one' {α : Type} (xs : List α) (f : α → Rat) (h0 : ∀ x ∈ xs, 0 ≤ f x) (h1 : ∀ x ∈ xs, f x ≤ 1) :
    listProd xs f ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [listProd_cons]
    have ih' := ih (fun y hy => h0 y (.tail _ hy)) (fun y hy => h1 y (.tail _ hy))
    have hp := listProd_nonneg (fun y hy => h0 y (.tail _ hy))
    have := Rat.mul_le_mul_of_nonneg_right (h1 x (.head _)) hp; grind

theorem inv_pos' {c : Rat} (hc : 0 < c) : 0 < 1 / c := by
  by_cases h : 0 < 1 / c; · exact h
  have := Rat.mul_le_mul_of_nonneg_right (by grind : 1 / c ≤ 0) (Rat.le_of_lt hc)
  have : (1 / c) * c = 1 := by grind
  grind
theorem div_nonneg' {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have := Rat.mul_nonneg ha (Rat.le_of_lt (inv_pos' hb)); have : a * (1 / b) = a / b := by grind
  grind
theorem div_pos' {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have := Rat.mul_pos ha (inv_pos' hb); have : a * (1 / b) = a / b := by grind
  grind
theorem le_div_iff' {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc); have : (b / c) * c = b := by grind
    grind
  · have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (inv_pos' hc))
    have : (a * c) * (1 / c) = a := by grind
    have : b * (1 / c) = b / c := by grind
    grind
theorem div_le_iff' {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc); have : (a / c) * c = a := by grind
    grind
  · have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (inv_pos' hc))
    have : (b * c) * (1 / c) = b := by grind
    have : a * (1 / c) = a / c := by grind
    grind
theorem lt_div_iff' {a b c : Rat} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h; by_cases h' : a * c < b; · exact h'
    have := (div_le_iff' hc).mpr (by grind : b ≤ a * c); grind
  · intro h; by_cases h' : a < b / c; · exact h'
    have := (div_le_iff' hc).mp (by grind : b / c ≤ a); grind
theorem div_lt_iff' {a b c : Rat} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h; by_cases h' : a < b * c; · exact h'
    have := (le_div_iff' hc).mpr (by grind : b * c ≤ a); grind
  · intro h; by_cases h' : a / c < b; · exact h'
    have := (le_div_iff' hc).mp (by grind : b ≤ a / c); grind
theorem mul_le_mul_both' {a b c e : Rat} (hab : a ≤ b) (hce : c ≤ e) (ha : 0 ≤ a) (hc : 0 ≤ c) : a * c ≤ b * e := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 := Rat.mul_le_mul_of_nonneg_left hce (Rat.le_trans ha hab); grind

end DVBP
