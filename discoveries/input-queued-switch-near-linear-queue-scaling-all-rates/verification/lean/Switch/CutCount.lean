import Switch.Statements
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-! # Karger's bound on the number of small cuts

The induction runs over multigraphs: a finite set `A` of edges with weights `w` and end point maps
`s, t : E → K`. Contracting an edge only changes the end point maps. -/

open scoped BigOperators

namespace Switch

namespace CutCount

variable {E K : Type*} [DecidableEq K]

/-- `S` separates the ends of the edge `e`. -/
def Sep (s t : E → K) (S : Finset K) (e : E) : Prop := ¬ (s e ∈ S ↔ t e ∈ S)

instance (s t : E → K) (S : Finset K) (e : E) : Decidable (Sep s t S e) := by
  unfold Sep; infer_instance

/-- Weight of the edges separated by `S`. -/
def cut (A : Finset E) (w : E → ℝ) (s t : E → K) (S : Finset K) : ℝ :=
  ∑ e ∈ A, if Sep s t S e then w e else 0

/-- Sets of vertices with cut at most `b`. -/
noncomputable def fam (A : Finset E) (w : E → ℝ) (s t : E → K) (C : Finset K) (b : ℝ) :
    Finset (Finset K) :=
  C.powerset.filter (fun S => cut A w s t S ≤ b)

/-- The contraction map sending `v` to `u`. -/
def con (u v : K) (x : K) : K := if x = v then u else x

lemma con_mem_erase {u v : K} (huv : u ≠ v) {S : Finset K} (h : u ∈ S ↔ v ∈ S) (x : K) :
    con u v x ∈ S.erase v ↔ x ∈ S := by
  unfold con
  by_cases hx : x = v
  · subst hx; simp [huv, h]
  · simp [hx]

lemma cut_congr (A : Finset E) (w : E → ℝ) {s t s' t' : E → K} {S S' : Finset K}
    (hs : ∀ e ∈ A, (s' e ∈ S' ↔ s e ∈ S)) (ht : ∀ e ∈ A, (t' e ∈ S' ↔ t e ∈ S)) :
    cut A w s' t' S' = cut A w s t S := by
  unfold cut Sep
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [hs e he, ht e he]

/-- The sets of the family not separating `u, v` inject into the family of the contraction. -/
lemma card_nonsep_le (A : Finset E) (w : E → ℝ) (s t : E → K) (C : Finset K) (b : ℝ)
    {u v : K} (huv : u ≠ v) :
    ((fam A w s t C b).filter (fun S => (u ∈ S ↔ v ∈ S))).card ≤
      (fam A w (con u v ∘ s) (con u v ∘ t) (C.erase v) b).card := by
  refine Finset.card_le_card_of_injOn (fun S => S.erase v) ?_ ?_
  · intro S hS
    simp only [fam, Finset.coe_filter, Finset.mem_filter, Finset.mem_powerset,
      Set.mem_ofPred_eq] at hS ⊢
    obtain ⟨⟨hSC, hb⟩, h⟩ := hS
    refine ⟨Finset.erase_subset_erase v hSC, ?_⟩
    rwa [cut_congr (s' := con u v ∘ s) (t' := con u v ∘ t) A w
      (fun e _ => con_mem_erase huv h (s e))
      (fun e _ => con_mem_erase huv h (t e))]
  · intro S hS S' hS' he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hS hS'
    ext x
    rw [← con_mem_erase huv hS.2 x, ← con_mem_erase huv hS'.2 x]
    simp only at he
    rw [he]

/-- Contraction keeps the minimum cut. -/
lemma con_min (A : Finset E) (w : E → ℝ) (s t : E → K) (C : Finset K) (kap : ℝ)
    {u v : K}
    (hA : ∀ e ∈ A, s e ∈ C ∧ t e ∈ C)
    (hC : ∀ S ⊆ C, S.Nonempty → S ≠ C → kap ≤ cut A w s t S) :
    ∀ S ⊆ C.erase v, S.Nonempty → S ≠ C.erase v →
      kap ≤ cut A w (con u v ∘ s) (con u v ∘ t) S := by
  intro S hS hne hneq
  have key : ∀ x ∈ C, (con u v x ∈ S ↔ x ∈ C.filter (fun x => con u v x ∈ S)) := by
    intro x hx; simp [hx]
  have hfix : ∀ x ∈ C.erase v, con u v x = x := by
    intro x hx; simp [con, (Finset.mem_erase.1 hx).1]
  rw [cut_congr (s' := con u v ∘ s) (t' := con u v ∘ t)
    (S := C.filter (fun x => con u v x ∈ S)) A w
    (fun e he => key _ (hA e he).1) (fun e he => key _ (hA e he).2)]
  refine hC _ (Finset.filter_subset _ _) ?_ ?_
  · obtain ⟨x, hx⟩ := hne
    refine ⟨x, Finset.mem_filter.2 ⟨(Finset.mem_erase.1 (hS hx)).2, ?_⟩⟩
    rwa [hfix x (hS hx)]
  · intro h
    refine hneq (Finset.Subset.antisymm hS fun x hx => ?_)
    have h1 : x ∈ C.filter (fun x => con u v x ∈ S) := by
      rw [h]; exact (Finset.mem_erase.1 hx).2
    have h2 := (Finset.mem_filter.1 h1).2
    rwa [hfix x hx] at h2

/-- Total weight of the non-loops. -/
def tot (A : Finset E) (w : E → ℝ) (s t : E → K) : ℝ := ∑ e ∈ A, if s e ≠ t e then w e else 0

/-- Singletons: every non-loop is cut by exactly two of them. -/
lemma sum_singletons (A : Finset E) (w : E → ℝ) (s t : E → K) (C : Finset K)
    (hA : ∀ e ∈ A, s e ∈ C ∧ t e ∈ C) :
    ∑ x ∈ C, cut A w s t {x} = 2 * tot A w s t := by
  unfold cut tot
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases h : s e = t e
  · simp [Sep, h]
  · have h1 : ∀ x ∈ C, (if Sep s t {x} e then w e else 0) =
        (if s e = x then w e else 0) + (if t e = x then w e else 0) := by
      intro x _
      by_cases h1 : s e = x
      · have h2 : ¬ t e = x := fun h2 => h (h1.trans h2.symm)
        simp [Sep, h1, h2]
      · by_cases h2 : t e = x <;> simp [Sep, h1, h2]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp [hA e he, h, two_mul]

/-- Double counting of the pairs (edge, set not separating it). -/
lemma averaging (A : Finset E) (w : E → ℝ) (s t : E → K) (F : Finset (Finset K)) (b B : ℝ)
    (hw : ∀ e ∈ A, 0 ≤ w e) (hF : ∀ S ∈ F, cut A w s t S ≤ b)
    (hB : ∀ e ∈ A, s e ≠ t e → ((F.filter (fun S => (s e ∈ S ↔ t e ∈ S))).card : ℝ) ≤ B) :
    (F.card : ℝ) * (tot A w s t - b) ≤ tot A w s t * B := by
  have h1 : (F.card : ℝ) * (tot A w s t - b) ≤ ∑ S ∈ F, (tot A w s t - cut A w s t S) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun S hS => by linarith [hF S hS]
  refine h1.trans ?_
  have h2 : ∀ S ∈ F, tot A w s t - cut A w s t S =
      ∑ e ∈ A, if s e ≠ t e then (if (s e ∈ S ↔ t e ∈ S) then w e else 0) else 0 := by
    intro S _
    unfold tot cut
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : s e = t e
    · simp [Sep, h]
    · by_cases h' : (s e ∈ S ↔ t e ∈ S) <;> simp [Sep, h, h']
  rw [Finset.sum_congr rfl h2, Finset.sum_comm, tot, Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  by_cases h : s e = t e
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, ite_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hB e he h) (hw e he)

/-- Arithmetic of the induction step. -/
lemma step_arith {N Z kap P P' : ℝ} {M r : ℕ} (hrM : r ≤ M) (hk : 0 < kap) (hN : 0 ≤ N)
    (hZ : ((M + 1 : ℕ) : ℝ) * kap ≤ 2 * Z) (hP : P * (M + 1 : ℕ) = P' * ((M + 1 - r : ℕ) : ℝ))
    (h : N * (Z - r * kap / 2) ≤ Z * P) : N ≤ P' := by
  have hc : ((M + 1 - r : ℕ) : ℝ) = (M : ℝ) + 1 - r := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc] at hP
  push_cast at hP hZ
  have hr : (r : ℝ) ≤ M := by exact_mod_cast hrM
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by linarith
  have hd : (0 : ℝ) < (M : ℝ) + 1 - r := by linarith
  have hZ0 : 0 < Z := by nlinarith [mul_pos hM hk]
  have h1 : N * r * (((M : ℝ) + 1) * kap) ≤ N * r * (2 * Z) :=
    mul_le_mul_of_nonneg_left hZ (mul_nonneg hN hr0)
  have h2 : N * (Z - r * kap / 2) * ((M : ℝ) + 1) ≤ Z * P * ((M : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right h hM.le
  have h3 : (Z * ((M : ℝ) + 1 - r)) * N ≤ (Z * ((M : ℝ) + 1 - r)) * P' := by
    have : Z * P * ((M : ℝ) + 1) = (Z * ((M : ℝ) + 1 - r)) * P' := by
      rw [mul_assoc, hP]; ring
    nlinarith
  exact le_of_mul_le_mul_left h3 (mul_pos hZ0 hd)

/-- Karger's bound for multigraphs. -/
theorem karger (A : Finset E) (w : E → ℝ) (hw : ∀ e ∈ A, 0 ≤ w e) (kap : ℝ) (hk : 0 < kap)
    (r : ℕ) (hr : 2 ≤ r) : ∀ (M : ℕ) (s t : E → K) (C : Finset K), C.card = M →
      (∀ e ∈ A, s e ∈ C ∧ t e ∈ C) →
      (∀ S ⊆ C, S.Nonempty → S ≠ C → kap ≤ cut A w s t S) →
      ((fam A w s t C (r * kap / 2)).card : ℝ) ≤ 2 ^ r * ((max M r).choose r : ℕ) := by
  have small : ∀ (M : ℕ) (s t : E → K) (C : Finset K), C.card = M → M ≤ r →
      ((fam A w s t C (r * kap / 2)).card : ℝ) ≤ 2 ^ r * ((max M r).choose r : ℕ) := by
    intro M s t C hM hMr
    have h1 : (fam A w s t C (r * kap / 2)).card ≤ 2 ^ r := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_powerset, hM]
      exact Nat.pow_le_pow_right (by norm_num) hMr
    rw [max_eq_right hMr, Nat.choose_self]
    simpa using (by exact_mod_cast h1 : ((fam A w s t C (r * kap / 2)).card : ℝ) ≤ 2 ^ r)
  intro M
  induction M with
  | zero => intro s t C hM _ _; exact small 0 s t C hM (Nat.zero_le _)
  | succ M ih =>
    intro s t C hM hA hC
    by_cases hMr : M + 1 ≤ r
    · exact small _ s t C hM hMr
    have hrM : r ≤ M := by omega
    have hZ : ((M + 1 : ℕ) : ℝ) * kap ≤ 2 * tot A w s t := by
      rw [← sum_singletons A w s t C hA, ← hM, ← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun x hx => ?_
      refine hC _ (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x) ?_
      intro h
      have := congrArg Finset.card h
      rw [Finset.card_singleton] at this
      omega
    have hB : ∀ e ∈ A, s e ≠ t e →
        (((fam A w s t C (r * kap / 2)).filter (fun S => (s e ∈ S ↔ t e ∈ S))).card : ℝ) ≤
          2 ^ r * (M.choose r : ℕ) := by
      intro e he hne
      obtain ⟨hu, hv⟩ := hA e he
      have h1 := ih (con (s e) (t e) ∘ s) (con (s e) (t e) ∘ t) (C.erase (t e))
        (by rw [Finset.card_erase_of_mem hv, hM]; rfl)
        (by
          have : ∀ x ∈ C, con (s e) (t e) x ∈ C.erase (t e) := by
            intro x hx
            unfold con
            split_ifs with h
            · exact Finset.mem_erase.2 ⟨hne, hu⟩
            · exact Finset.mem_erase.2 ⟨h, hx⟩
          exact fun e' he' => ⟨this _ (hA e' he').1, this _ (hA e' he').2⟩)
        (con_min A w s t C kap hA hC)
      rw [max_eq_left hrM] at h1
      exact le_trans (by exact_mod_cast card_nonsep_le A w s t C _ hne) h1
    have h := averaging A w s t (fam A w s t C (r * kap / 2)) (r * kap / 2) _ hw
      (fun S hS => (Finset.mem_filter.1 hS).2) hB
    rw [max_eq_left (by omega : r ≤ M + 1)]
    refine step_arith hrM hk (Nat.cast_nonneg _) hZ ?_ h
    have := Nat.choose_mul_succ_eq M r
    have h' : ((M.choose r : ℕ) : ℝ) * (M + 1 : ℕ) =
        ((M + 1).choose r : ℕ) * ((M + 1 - r : ℕ) : ℝ) := by exact_mod_cast this
    rw [mul_assoc, h', mul_assoc]

/-- The cut of the switch as a multigraph cut. -/
lemma cutw_eq {n : ℕ} (Q : Fin n → Fin n → ℝ) (C S : Finset (Port n)) (hS : S ⊆ C) :
    cutw Q C S = cut
      (Finset.univ.filter (fun e : Fin n × Fin n => (Sum.inl e.1 : Port n) ∈ C ∧
        (Sum.inr e.2 : Port n) ∈ C))
      (fun e => Q e.1 e.2) (fun e => (Sum.inl e.1 : Port n)) (fun e => Sum.inr e.2) S := by
  unfold cutw rect cut Sep
  rw [Finset.sum_filter, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := @hS (Sum.inl i)
  have hj := @hS (Sum.inr j)
  simp only [Finset.mem_sdiff]
  by_cases h1 : (Sum.inl i : Port n) ∈ S <;> by_cases h2 : (Sum.inr j : Port n) ∈ S <;>
    by_cases h3 : (Sum.inl i : Port n) ∈ C <;> by_cases h4 : (Sum.inr j : Port n) ∈ C <;>
    simp_all

/-- Final numerical bound. -/
lemma final_bound {n M r : ℕ} (hn : 1 ≤ n) (hM : M ≤ 2 * n) :
    (2 : ℝ) ^ r * ((max M r).choose r : ℕ) ≤ Real.exp (r * Lam n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hchoose : (((max M r).choose r : ℕ) : ℝ) ≤ (2 * n : ℝ) ^ r := by
    rcases le_total M r with h | h
    · rw [max_eq_right h, Nat.choose_self]
      exact_mod_cast one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * n)
    · rw [max_eq_left h]
      exact_mod_cast (Nat.choose_le_pow M r).trans (Nat.pow_le_pow_left hM r)
  have he : Real.exp (r * Lam n) = Real.exp 1 ^ r * (2 * n : ℝ) ^ r := by
    rw [Real.exp_nat_mul, Lam, Real.exp_add, Real.exp_log (by linarith), mul_pow]
  rw [he]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) h2 r) hchoose (Nat.cast_nonneg _) (by positivity)

end CutCount

open CutCount in
/-- Karger's bound on the number of small cuts. -/
theorem cutCount : CutCountStatement := by
  intro n hn Q C kap hQ hk hC r hr
  have h := karger
    (Finset.univ.filter (fun e : Fin n × Fin n => (Sum.inl e.1 : Port n) ∈ C ∧
        (Sum.inr e.2 : Port n) ∈ C))
    (fun e => Q e.1 e.2) (fun e _ => hQ _ _) kap hk r hr C.card
    (fun e => (Sum.inl e.1 : Port n)) (fun e => Sum.inr e.2) C rfl
    (fun e he => (Finset.mem_filter.1 he).2)
    (fun S hS h1 h2 => by rw [← cutw_eq Q C S hS]; exact hC S hS h1 h2)
  have hcard : C.card ≤ 2 * n := by
    refine (Finset.card_le_univ C).trans ?_
    simp [two_mul]
  refine le_trans (le_of_eq ?_) (h.trans (final_bound hn hcard))
  congr 2
  refine Finset.filter_congr fun S hS => ?_
  rw [cutw_eq Q C S (Finset.mem_powerset.1 hS)]

end Switch
