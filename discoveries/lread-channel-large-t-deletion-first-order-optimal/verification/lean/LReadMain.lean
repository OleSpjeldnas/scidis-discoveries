import LReadChannel
import LReadChebyshev
import LReadIntegerCRC
import LReadCollapse
import LReadAperiodic
import LReadPrimeProduct
import LReadCase3

namespace LRead

open Classical

/-! ## Section 1: Elementary List, Pigeonhole, and Log2 Arithmetic Helpers -/

private theorem sum_map_le_const_m {α : Type} :
    ∀ (L : List α) (f : α → Nat) (c : Nat),
      (∀ a ∈ L, f a ≤ c) → (L.map f).sum ≤ L.length * c
  | [], _, _, _ => by simp
  | a :: as, f, c, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha : f a ≤ c := h a List.mem_cons_self
    have ih := sum_map_le_const_m as f c (fun b hb => h b (List.mem_cons_of_mem a hb))
    omega

private theorem const_le_sum_map {α : Type} :
    ∀ (L : List α) (f : α → Nat) (c : Nat),
      (∀ a ∈ L, c ≤ f a) → L.length * c ≤ (L.map f).sum
  | [], _, _, _ => by simp
  | a :: as, f, c, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha : c ≤ f a := h a List.mem_cons_self
    have ih := const_le_sum_map as f c (fun b hb => h b (List.mem_cons_of_mem a hb))
    omega

private theorem exists_min_of_nonempty {α : Type} (f : α → Nat) :
    ∀ (L : List α), L ≠ [] → ∃ a ∈ L, ∀ b ∈ L, f a ≤ f b
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_cons_self, fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact Nat.le_refl _⟩
  | a :: b :: rest, _ => by
    rcases exists_min_of_nonempty f (b :: rest) (List.cons_ne_nil _ _) with ⟨m, hm, hmin⟩
    by_cases hle : f a ≤ f m
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_refl _
      · exact Nat.le_trans hle (hmin x hx')
    · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hmin x hx'

private theorem exists_max_of_nonempty {α : Type} (f : α → Nat) :
    ∀ (L : List α), L ≠ [] → ∃ a ∈ L, ∀ b ∈ L, f b ≤ f a
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_cons_self, fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact Nat.le_refl _⟩
  | a :: b :: rest, _ => by
    rcases exists_max_of_nonempty f (b :: rest) (List.cons_ne_nil _ _) with ⟨m, hm, hmax⟩
    by_cases hle : f m ≤ f a
    · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_refl _
      · exact Nat.le_trans (hmax x hx') hle
    · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hmax x hx'

private theorem exists_le_avg {α : Type} (L : List α) (f : α → Nat) (hne : L ≠ []) :
    ∃ a ∈ L, L.length * f a ≤ (L.map f).sum := by
  rcases exists_min_of_nonempty f L hne with ⟨a, ha, hmin⟩
  exact ⟨a, ha, const_le_sum_map L f (f a) hmin⟩

private theorem exists_ge_avg {α : Type} (L : List α) (f : α → Nat) (hne : L ≠ []) :
    ∃ a ∈ L, (L.map f).sum ≤ L.length * f a := by
  rcases exists_max_of_nonempty f L hne with ⟨a, ha, hmax⟩
  exact ⟨a, ha, sum_map_le_const_m L f (f a) hmax⟩

private theorem sum_map_add {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_filter_swap {α β : Type} (A : List α) (B : List β) (R : α → β → Bool) :
    (A.map (fun a => (B.filter (fun b => R a b)).length)).sum =
      (B.map (fun b => (A.filter (fun a => R a b)).length)).sum := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
    have h0 : ∀ L : List β, (L.map (fun _ => (0 : Nat))).sum = 0 := by
      intro L; induction L with
      | nil => simp
      | cons _ ts ih => simp [ih]
    exact (h0 B).symm
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hstep : (B.map (fun b => ((a :: as).filter (fun x => R x b)).length)).sum =
        (B.filter (fun b => R a b)).length +
          (B.map (fun b => (as.filter (fun x => R x b)).length)).sum := by
      have h1 : ∀ b, ((a :: as).filter (fun x => R x b)).length =
          (if R a b then 1 else 0) + (as.filter (fun x => R x b)).length := by
        intro b
        simp only [List.filter_cons]
        cases R a b <;> simp <;> omega
      simp only [h1, sum_map_add]
      congr 1
      clear ih h1
      induction B with
      | nil => simp
      | cons b bs ihb =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases R a b <;> simp [ihb] <;> omega
    exact hstep.symm

private theorem length_filter_add_not {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem length_filter_mono {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hpa : p a
    · cases q a <;> simp <;> omega
    · have hqa : q a = true := h a List.mem_cons_self hpa
      rw [hqa]
      simp
      omega

private theorem length_filter_split {α : Type} (L : List α) (p q : α → Bool) :
    (L.filter p).length =
      ((L.filter q).filter p).length + ((L.filter (fun x => !q x)).filter p).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    cases hqa : q a <;> cases hpa : p a <;> simp [hpa, ih] <;> omega

private theorem filter_length_le_one_of_unique {α : Type} {L : List α} (hnd : L.Nodup)
    (p : α → Bool) (huniq : ∀ a ∈ L, ∀ b ∈ L, p a = true → p b = true → a = b) :
    (L.filter p).length ≤ 1 := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 (fun x hx y hy => huniq x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
    · simp only [↓reduceIte, List.length_cons]
      have hzero : (as.filter p).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro b hb hpb
        have hba : a = b := huniq a List.mem_cons_self b (List.mem_cons_of_mem a hb) hpa hpb
        exact hnd.1 (hba ▸ hb)
      omega

private theorem finite_pigeonhole {α : Type} (G : List α) (M : Nat) (hM : 0 < M)
    (F : α → Nat) (hF : ∀ x ∈ G, F x < M) :
    ∃ r < M, G.length ≤ M * (G.filter (fun x => F x == r)).length := by
  have hsum : ((List.range M).map (fun r => (G.filter (fun x => F x == r)).length)).sum = G.length := by
    rw [sum_filter_swap (List.range M) G (fun r x => F x == r)]
    have heach : ∀ x ∈ G, ((List.range M).filter (fun r => F x == r)).length = 1 := by
      intro x hx
      have hlt := hF x hx
      have hge : 1 ≤ ((List.range M).filter (fun r => F x == r)).length := by
        have hmem : F x ∈ (List.range M).filter (fun r => F x == r) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hlt, beq_self_eq_true _⟩
        cases hfl : (List.range M).filter (fun r => F x == r) with
        | nil => simp [hfl] at hmem
        | cons _ _ => simp
      have hle : ((List.range M).filter (fun r => F x == r)).length ≤ 1 :=
        filter_length_le_one_of_unique List.nodup_range (fun r => F x == r) (fun a _ b _ ha hb => by
          have ha' : F x = a := beq_iff_eq.mp ha
          have hb' : F x = b := beq_iff_eq.mp hb
          omega)
      omega
    have hconst : (G.map (fun x => ((List.range M).filter (fun r => F x == r)).length)).sum =
        (G.map (fun _ => (1 : Nat))).sum := by
      congr 1
      exact List.map_congr_left heach
    rw [hconst]
    clear hconst heach hF
    induction G with
    | nil => simp
    | cons _ ts ih => simp [ih]; omega
  have hne : List.range M ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp at hlen
    omega
  rcases exists_ge_avg (List.range M) (fun r => (G.filter (fun x => F x == r)).length) hne with ⟨r, hr, havg⟩
  rw [List.length_range, hsum] at havg
  exact ⟨r, List.mem_range.mp hr, havg⟩

private theorem add_one_le_two_pow : ∀ k : Nat, k + 1 ≤ 2 ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := add_one_le_two_pow k
    rw [Nat.pow_succ]
    omega

private theorem log2_le_of_lt_two_pow {n k : Nat} (h : n < 2 ^ (k + 1)) : Nat.log2 n ≤ k := by
  exact Classical.byContradiction fun hgt => by
    have hge : k + 1 ≤ Nat.log2 n := by omega
    have hne : n ≠ 0 := by
      intro h0; subst h0; simp at hgt
    have h1 : 2 ^ (k + 1) ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by omega) hge
    have h2 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hne
    omega

private theorem log2_le_of_le_two_pow {n k : Nat} (h : n ≤ 2 ^ k) : Nat.log2 n ≤ k := by
  apply log2_le_of_lt_two_pow
  rw [Nat.pow_succ]
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  omega

private theorem le_log2_of_two_pow_le {n k : Nat} (h : 2 ^ k ≤ n) : k ≤ Nat.log2 n := by
  have hne : n ≠ 0 := by
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    omega
  exact Classical.byContradiction fun hlt => by
    have hle : Nat.log2 n + 1 ≤ k := by omega
    have h1 : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
    have h2 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
    omega

private theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact le_log2_of_two_pow_le (Nat.le_trans (Nat.log2_self_le ha) h)

private theorem log2_le_self (n : Nat) : Nat.log2 n ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 := Nat.log2_self_le hn
    have h2 := add_one_le_two_pow (Nat.log2 n)
    omega

private theorem exists_polylog_le (d K : Nat) :
    ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n → K * (Nat.log2 n + 1) ^ d ≤ n := by
  let c := d + 1
  let Q0 := K * c ^ d
  let M0 := c * Q0
  refine ⟨2 ^ M0, fun n hn => ?_⟩
  have hne : n ≠ 0 := by
    have hpos : 0 < 2 ^ M0 := Nat.pow_pos (by omega)
    omega
  let m := Nat.log2 n
  have hm_ge : M0 ≤ m := le_log2_of_two_pow_le hn
  have h2m_le : 2 ^ m ≤ n := Nat.log2_self_le hne
  let q := m / c
  let r := m % c
  have hdiv : c * q + r = m := Nat.div_add_mod m c
  have hr : r < c := Nat.mod_lt m (by omega)
  have hq_ge : Q0 ≤ q := by
    have h1 : c * Q0 ≤ m := hm_ge
    exact (Nat.le_div_iff_mul_le (by omega : 0 < c)).mpr (by rw [Nat.mul_comm]; exact h1)
  have hm1_le : m + 1 ≤ c * 2 ^ q := by
    have h1 : m + 1 ≤ c * (q + 1) := by rw [Nat.mul_succ]; omega
    have h2 : q + 1 ≤ 2 ^ q := add_one_le_two_pow q
    exact Nat.le_trans h1 (Nat.mul_le_mul_left c h2)
  have hpow : (m + 1) ^ d ≤ c ^ d * 2 ^ (q * d) := by
    have h1 : (m + 1) ^ d ≤ (c * 2 ^ q) ^ d := Nat.pow_le_pow_left hm1_le d
    rw [Nat.mul_pow, ← Nat.pow_mul] at h1
    exact h1
  have hK : K * (m + 1) ^ d ≤ Q0 * 2 ^ (q * d) := by
    have h1 := Nat.mul_le_mul_left K hpow
    rw [← Nat.mul_assoc] at h1
    exact h1
  have hQ0_le : Q0 ≤ 2 ^ q := Nat.le_trans hq_ge (Nat.le_trans (Nat.le_succ q) (add_one_le_two_pow q))
  have h2q : Q0 * 2 ^ (q * d) ≤ 2 ^ (c * q) := by
    have h1 : Q0 * 2 ^ (q * d) ≤ 2 ^ q * 2 ^ (q * d) := Nat.mul_le_mul_right _ hQ0_le
    rw [← Nat.pow_add] at h1
    have hexp : q + q * d = c * q := by
      dsimp only [c]
      rw [Nat.succ_mul, Nat.mul_comm q d, Nat.add_comm]
    rw [hexp] at h1
    exact h1
  have hcq_le_m : c * q ≤ m := by omega
  exact Nat.le_trans hK (Nat.le_trans h2q (Nat.le_trans (Nat.pow_le_pow_right (by omega) hcq_le_m) h2m_le))

/-! ## Section 2: Case 3a Greedy Hash Construction -/

private theorem mod_add_inj_lt {Q a r1 r2 : Nat} (hQ : 0 < Q)
    (hr1 : r1 < Q) (hr2 : r2 < Q) (heq : (a + r1) % Q = (a + r2) % Q) : r1 = r2 := by
  have haux : ∀ x y : Nat, x < Q → y < Q → x ≤ y → (a + x) % Q = (a + y) % Q → x = y := by
    intro x y hx hy hxy hmod
    let d := y - x
    have hd : d < Q := by omega
    have hsum : a + y = (a + x) + d := by omega
    rw [hsum] at hmod
    let k := (a + x) / Q
    let m := (a + x) % Q
    have hdiv : Q * k + m = a + x := Nat.div_add_mod (a + x) Q
    have hm : m < Q := Nat.mod_lt _ hQ
    have hrewrite : (a + x) + d = Q * k + (m + d) := by omega
    rw [hrewrite, Nat.mul_add_mod] at hmod
    by_cases hmd : m + d < Q
    · rw [Nat.mod_eq_of_lt hmd] at hmod
      omega
    · have hmd2 : m + d - Q < Q := by omega
      have hmd_eq : (m + d) % Q = m + d - Q := by
        have h1 : m + d = Q * 1 + (m + d - Q) := by omega
        calc (m + d) % Q = (Q * 1 + (m + d - Q)) % Q := congrArg (fun z => z % Q) h1
          _ = (m + d - Q) % Q := Nat.mul_add_mod Q 1 (m + d - Q)
          _ = m + d - Q := Nat.mod_eq_of_lt hmd2
      rw [hmd_eq] at hmod
      omega
  by_cases hle : r1 ≤ r2
  · exact haux r1 r2 hr1 hr2 hle heq
  · exact (haux r2 r1 hr2 hr1 (by omega) heq.symm).symm

private theorem case3a_greedy_H_aux {q : Nat} (Q : Nat) (hQ : 0 < Q)
    (col : Word q → Word q) (val : Word q → Nat) :
    ∀ (S : List (Word q)), S.Nodup →
      ∀ (P : List (Word q × Word q)),
        (∀ p ∈ P, col p.1 ≠ col p.2 ∧ col p.1 ∈ S ∧ col p.2 ∈ S) →
        ∃ H : Word q → Nat,
          Q * (P.filter (fun p => (val p.1 + H (col p.1)) % Q == (val p.2 + H (col p.2)) % Q)).length ≤
            P.length
  | [], _, P, hP => by
    refine ⟨fun _ => 0, ?_⟩
    cases P with
    | nil => simp
    | cons p ps =>
      exfalso
      have := (hP p List.mem_cons_self).2.1
      simp at this
  | c :: S', hnd, P, hP => by
    simp only [List.nodup_cons] at hnd
    let isNew : Word q × Word q → Bool := fun p => (col p.1 == c) || (col p.2 == c)
    let P_old := P.filter (fun p => !isNew p)
    let P_new := P.filter isNew
    have hP_old : ∀ p ∈ P_old, col p.1 ≠ col p.2 ∧ col p.1 ∈ S' ∧ col p.2 ∈ S' := by
      intro p hp
      rcases List.mem_filter.mp hp with ⟨hpP, hnot⟩
      have hmem := hP p hpP
      have hne1 : col p.1 ≠ c := by
        intro heq
        simp only [isNew, heq, beq_self_eq_true, Bool.true_or, Bool.not_true] at hnot
        exact Bool.noConfusion hnot
      have hne2 : col p.2 ≠ c := by
        intro heq
        simp only [isNew, heq, beq_self_eq_true, Bool.or_true, Bool.not_true] at hnot
        exact Bool.noConfusion hnot
      refine ⟨hmem.1, ?_, ?_⟩
      · rcases List.mem_cons.mp hmem.2.1 with h1 | h1
        · exact (hne1 h1).elim
        · exact h1
      · rcases List.mem_cons.mp hmem.2.2 with h2 | h2
        · exact (hne2 h2).elim
        · exact h2
    rcases case3a_greedy_H_aux Q hQ col val S' hnd.2 P_old hP_old with ⟨H0, hH0⟩
    let upd (r : Nat) : Word q → Nat := fun w => if w = c then r else H0 w
    let colPred (H : Word q → Nat) : Word q × Word q → Bool :=
      fun p => (val p.1 + H (col p.1)) % Q == (val p.2 + H (col p.2)) % Q
    have hnew_each : ∀ p ∈ P_new,
        ((List.range Q).filter (fun r => colPred (upd r) p)).length ≤ 1 := by
      intro p hp
      rcases List.mem_filter.mp hp with ⟨hpP, his⟩
      have hne := (hP p hpP).1
      apply filter_length_le_one_of_unique List.nodup_range
      intro r1 hr1 r2 hr2 h1 h2
      have hr1_lt : r1 < Q := List.mem_range.mp hr1
      have hr2_lt : r2 < Q := List.mem_range.mp hr2
      have heq1 : (val p.1 + upd r1 (col p.1)) % Q = (val p.2 + upd r1 (col p.2)) % Q :=
        beq_iff_eq.mp h1
      have heq2 : (val p.1 + upd r2 (col p.1)) % Q = (val p.2 + upd r2 (col p.2)) % Q :=
        beq_iff_eq.mp h2
      simp only [isNew, Bool.or_eq_true, beq_iff_eq] at his
      rcases his with hc1 | hc2
      · have hc2_ne : col p.2 ≠ c := fun h => hne (hc1.trans h.symm)
        simp only [upd, hc1, ↓reduceIte, hc2_ne] at heq1 heq2
        exact mod_add_inj_lt hQ hr1_lt hr2_lt (heq1.trans heq2.symm)
      · have hc1_ne : col p.1 ≠ c := fun h => hne (h.trans hc2.symm)
        simp only [upd, hc2, ↓reduceIte, hc1_ne] at heq1 heq2
        exact mod_add_inj_lt hQ hr1_lt hr2_lt (heq1.symm.trans heq2)
    have hsum_new : ((List.range Q).map (fun r => (P_new.filter (colPred (upd r))).length)).sum ≤
        P_new.length := by
      rw [sum_filter_swap (List.range Q) P_new (fun r p => colPred (upd r) p)]
      have hle := sum_map_le_const_m P_new
        (fun p => ((List.range Q).filter (fun r => colPred (upd r) p)).length) 1 hnew_each
      simpa using hle
    have hne_range : List.range Q ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp at hlen
      omega
    rcases exists_le_avg (List.range Q) (fun r => (P_new.filter (colPred (upd r))).length) hne_range
      with ⟨r, _, hr_avg⟩
    rw [List.length_range] at hr_avg
    have hr_new : Q * (P_new.filter (colPred (upd r))).length ≤ P_new.length :=
      Nat.le_trans hr_avg hsum_new
    have hold_eq : P_old.filter (colPred (upd r)) = P_old.filter (colPred H0) := by
      apply List.filter_congr
      intro p hp
      rcases List.mem_filter.mp hp with ⟨_, hnot⟩
      have hne1 : col p.1 ≠ c := by
        intro heq
        simp only [isNew, heq, beq_self_eq_true, Bool.true_or, Bool.not_true] at hnot
        exact Bool.noConfusion hnot
      have hne2 : col p.2 ≠ c := by
        intro heq
        simp only [isNew, heq, beq_self_eq_true, Bool.or_true, Bool.not_true] at hnot
        exact Bool.noConfusion hnot
      simp only [colPred, upd, hne1, hne2, ↓reduceIte]
    refine ⟨upd r, ?_⟩
    have hsplit := length_filter_split P (colPred (upd r)) isNew
    have hlen_split : P_new.length + P_old.length = P.length := length_filter_add_not P isNew
    dsimp only [P_old, P_new] at hold_eq hH0 hr_new hlen_split
    calc Q * (P.filter (colPred (upd r))).length
        = Q * (P_new.filter (colPred (upd r))).length + Q * (P_old.filter (colPred H0)).length := by
            rw [hsplit, hold_eq, Nat.mul_add]
      _ ≤ P_new.length + P_old.length := Nat.add_le_add hr_new hH0
      _ = P.length := hlen_split

private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then dedupList as else a :: dedupList as

private theorem mem_dedupList {α : Type} [DecidableEq α] :
    ∀ (L : List α) (x : α), x ∈ dedupList L ↔ x ∈ L
  | [], _ => by simp [dedupList]
  | a :: as, x => by
    simp only [dedupList]
    by_cases h : a ∈ as
    · simp only [h, ↓reduceIte, mem_dedupList, List.mem_cons]
      exact ⟨Or.inr, fun hx => hx.elim (fun he => he ▸ h) id⟩
    · simp only [h, ↓reduceIte, List.mem_cons, mem_dedupList]

private theorem dedupList_nodup {α : Type} [DecidableEq α] :
    ∀ (L : List α), (dedupList L).Nodup
  | [] => by simp [dedupList]
  | a :: as => by
    simp only [dedupList]
    by_cases h : a ∈ as
    · simp only [h, ↓reduceIte]; exact dedupList_nodup as
    · simp only [h, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨fun hm => h ((mem_dedupList as a).mp hm), dedupList_nodup as⟩

theorem case3a_greedy_H {q : Nat} (l t N Q : Nat) (hQ : 0 < Q)
    (u v : Word q) (P3a : List (Word q × Word q))
    (hdiff : ∀ p ∈ P3a, collapse l t (u ++ p.1 ++ v) ≠ collapse l t (u ++ p.2 ++ v)) :
    ∃ H : Word q → Nat,
      Q * (P3a.filter (fun p =>
        Phi l t N Q H (u ++ p.1 ++ v) == Phi l t N Q H (u ++ p.2 ++ v))).length ≤ P3a.length := by
  let col : Word q → Word q := fun x => collapse l t (u ++ x ++ v)
  let val : Word q → Nat := fun x => primePowProd (firstPrimes N) (patternLengths l t (u ++ x ++ v))
  let S : List (Word q) := dedupList ((P3a.map (fun p => col p.1)) ++ (P3a.map (fun p => col p.2)))
  have hS_nd : S.Nodup := dedupList_nodup _
  have hP3a : ∀ p ∈ P3a, col p.1 ≠ col p.2 ∧ col p.1 ∈ S ∧ col p.2 ∈ S := by
    intro p hp
    refine ⟨hdiff p hp, ?_, ?_⟩
    · exact (mem_dedupList _ _).mpr (List.mem_append_left _ (List.mem_map_of_mem hp))
    · exact (mem_dedupList _ _).mpr (List.mem_append_right _ (List.mem_map_of_mem hp))
  rcases case3a_greedy_H_aux Q hQ col val S hS_nd P3a hP3a with ⟨H, hH⟩
  exact ⟨H, hH⟩

/-! ## Section 3: Case 3b Prime-Divisor Bound -/

private theorem primePowProd_le_pow_sum_pos :
    ∀ (ps es : List Nat) (M : Nat),
      1 ≤ M →
      (∀ p ∈ ps, p ≤ M) →
      primePowProd ps es ≤ M ^ es.sum
  | [], _, M, hM1, _ => by
    simp only [primePowProd, List.zipWith_nil_left, List.prod_nil]
    exact Nat.one_le_pow _ _ (by omega)
  | _ :: _, [], _, _, _ => by simp [primePowProd]
  | p :: ps, e :: es, M, hM1, hM => by
    simp only [primePowProd, List.zipWith_cons_cons, List.prod_cons, List.sum_cons, Nat.pow_add]
    have hp : p ≤ M := hM p List.mem_cons_self
    have h1 : p ^ e ≤ M ^ e := Nat.pow_le_pow_left hp e
    have h2 : primePowProd ps es ≤ M ^ es.sum :=
      primePowProd_le_pow_sum_pos ps es M hM1 (fun q hq => hM q (List.mem_cons_of_mem p hq))
    exact Nat.mul_le_mul h1 h2

private theorem primePowProd_factor_min :
    ∀ (ps a b : List Nat),
      a.length = b.length →
      primePowProd ps a =
        primePowProd ps (List.zipWith min a b) *
          primePowProd ps (List.zipWith (fun x y => x - min x y) a b)
  | [], _, _, _ => by simp [primePowProd]
  | _ :: _, [], [], _ => by simp [primePowProd]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | p :: ps, x :: xs, y :: ys, h => by
    have ih := primePowProd_factor_min ps xs ys (by simpa using h)
    have hmin : min x y + (x - min x y) = x := Nat.add_sub_of_le (Nat.min_le_left x y)
    have hpow : p ^ x = p ^ (min x y) * p ^ (x - min x y) := by
      rw [← Nat.pow_add, hmin]
    change p ^ x * primePowProd ps xs =
      (p ^ min x y * primePowProd ps (List.zipWith min xs ys)) *
      (p ^ (x - min x y) * primePowProd ps (List.zipWith (fun a b => a - min a b) xs ys))
    rw [hpow, ih]
    ac_rfl

private theorem zipWith_sub_min_sum_le_l1 :
    ∀ (a b : List Nat),
      (List.zipWith (fun x y => x - min x y) a b).sum ≤ l1Norm a b
  | [], _ => by simp [l1Norm]
  | _ :: _, [] => by simp [l1Norm]
  | x :: xs, y :: ys => by
    simp only [l1Norm, List.zipWith_cons_cons, List.sum_cons]
    have ih := zipWith_sub_min_sum_le_l1 xs ys
    have h1 : x - min x y ≤ (if x ≤ y then y - x else x - y) := by
      by_cases hle : x ≤ y
      · simp [Nat.min_eq_left hle, hle]
      · simp [Nat.min_eq_right (Nat.le_of_not_le hle), hle]
    exact Nat.add_le_add h1 ih

private theorem zipWith_sub_min_symm_sum_le_l1 :
    ∀ (a b : List Nat),
      (List.zipWith (fun x y => y - min x y) a b).sum ≤ l1Norm a b
  | [], _ => by simp [l1Norm]
  | _ :: _, [] => by simp [l1Norm]
  | x :: xs, y :: ys => by
    simp only [l1Norm, List.zipWith_cons_cons, List.sum_cons]
    have ih := zipWith_sub_min_symm_sum_le_l1 xs ys
    have h1 : y - min x y ≤ (if x ≤ y then y - x else x - y) := by
      by_cases hle : x ≤ y
      · simp [Nat.min_eq_left hle, hle]
      · simp [Nat.min_eq_right (Nat.le_of_not_le hle), hle]
    exact Nat.add_le_add h1 ih

private theorem dvd_absDiff_of_mod_add_eq {Q a b c : Nat} (hQ : 0 < Q)
    (heq : (a + c) % Q = (b + c) % Q) :
    Q ∣ (if a ≤ b then b - a else a - b) := by
  have haux : ∀ x y : Nat, x ≤ y → (x + c) % Q = (y + c) % Q → Q ∣ (y - x) := by
    intro x y hxy hmod
    let d := y - x
    have hsum : y + c = (x + c) + d := by omega
    rw [hsum] at hmod
    let k1 := (x + c) / Q
    let m1 := (x + c) % Q
    let k2 := d / Q
    let m2 := d % Q
    have hdiv1 : Q * k1 + m1 = x + c := Nat.div_add_mod (x + c) Q
    have hdiv2 : Q * k2 + m2 = d := Nat.div_add_mod d Q
    have hm1 : m1 < Q := Nat.mod_lt _ hQ
    have hm2 : m2 < Q := Nat.mod_lt _ hQ
    have hrew : (x + c) + d = Q * (k1 + k2) + (m1 + m2) := by
      rw [Nat.mul_add]; omega
    rw [hrew, Nat.mul_add_mod] at hmod
    have hm2_zero : m2 = 0 := by
      by_cases hlt : m1 + m2 < Q
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
      · have hlt2 : m1 + m2 - Q < Q := by omega
        have heq2 : (m1 + m2) % Q = m1 + m2 - Q := by
          have h1 : m1 + m2 = Q * 1 + (m1 + m2 - Q) := by omega
          calc (m1 + m2) % Q = (Q * 1 + (m1 + m2 - Q)) % Q := congrArg (fun z => z % Q) h1
            _ = (m1 + m2 - Q) % Q := Nat.mul_add_mod Q 1 (m1 + m2 - Q)
            _ = m1 + m2 - Q := Nat.mod_eq_of_lt hlt2
        rw [heq2] at hmod; omega
    exact Nat.dvd_of_mod_eq_zero hm2_zero
  by_cases hle : a ≤ b
  · simp only [hle, ↓reduceIte]
    exact haux a b hle heq
  · simp only [hle, ↓reduceIte]
    exact haux b a (by omega) heq.symm

private theorem nodup_primes_prod_dvd {Δ : Nat} :
    ∀ {ps : List Nat}, ps.Nodup → (∀ p ∈ ps, IsPrime p) → (∀ p ∈ ps, p ∣ Δ) → ps.prod ∣ Δ
  | [], _, _, _ => by simp
  | p :: ps, hnd, hpr, hdvd => by
    simp only [List.nodup_cons] at hnd
    simp only [List.prod_cons]
    have hp : IsPrime p := hpr p List.mem_cons_self
    have hpd : p ∣ Δ := hdvd p List.mem_cons_self
    have hpsd : ps.prod ∣ Δ :=
      nodup_primes_prod_dvd hnd.2
        (fun q hq => hpr q (List.mem_cons_of_mem p hq))
        (fun q hq => hdvd q (List.mem_cons_of_mem p hq))
    have hcop : Nat.Coprime p ps.prod := by
      apply hp.coprime_of_not_dvd
      intro hdiv
      rcases hp.dvd_prod hdiv with ⟨q, hq, hpq⟩
      have hqp : p = q := hp.eq_of_dvd_prime (hpr q (List.mem_cons_of_mem p hq)) hpq
      exact hnd.1 (hqp ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd hpd hpsd

private theorem pow_lt_prod_of_gt {B : Nat} (hB : 1 ≤ B) :
    ∀ {ps : List Nat}, ps ≠ [] → (∀ p ∈ ps, B < p) → B ^ ps.length < ps.prod
  | [], hne, _ => (hne rfl).elim
  | [p], _, hgt => by
    simp only [List.length_singleton, Nat.pow_one, List.prod_singleton]
    exact hgt p List.mem_cons_self
  | p :: q :: rest, _, hgt => by
    simp only [List.length_cons, Nat.pow_succ, List.prod_cons]
    have hp : B < p := hgt p List.mem_cons_self
    have ih := pow_lt_prod_of_gt hB (ps := q :: rest) (List.cons_ne_nil _ _)
      (fun r hr => hgt r (List.mem_cons_of_mem p hr))
    have hpos : 0 < (q :: rest).prod := by
      have hbp : 0 < B ^ (q :: rest).length := Nat.pow_pos (by omega)
      omega
    calc B ^ (q :: rest).length * B
        < (q :: rest).prod * B := Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ ≤ (q :: rest).prod * p := Nat.mul_le_mul_left _ (by omega)
      _ = p * (q :: rest).prod := Nat.mul_comm _ _

private def case3bReducedDiff {q : Nat} (l t N : Nat) (u v x y : Word q) : Nat :=
  let Lx := patternLengths l t (u ++ x ++ v)
  let Ly := patternLengths l t (u ++ y ++ v)
  let U := primePowProd (firstPrimes N) (List.zipWith (fun a b => a - min a b) Lx Ly)
  let V := primePowProd (firstPrimes N) (List.zipWith (fun a b => b - min a b) Lx Ly)
  if U ≤ V then V - U else U - V

private theorem zipWith_min_comm :
    ∀ (a b : List Nat), List.zipWith min a b = List.zipWith min b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [List.zipWith_cons_cons, Nat.min_comm]
    congr 1
    exact zipWith_min_comm xs ys

private theorem zipWith_sub_min_comm :
    ∀ (a b : List Nat),
      List.zipWith (fun x y => x - min x y) b a = List.zipWith (fun x y => y - min x y) a b
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [List.zipWith_cons_cons, Nat.min_comm]
    congr 1
    exact zipWith_sub_min_comm xs ys

private theorem case3b_reducedDiff_pos_and_le {q : Nat} (l t n : Nat)
    (ht : t + 2 ≤ l) (ht1 : 1 ≤ t)
    (u v x y : Word q) (hu : u.length = l) (hv : v.length = l)
    (hx : x.length = n) (hy : y.length = n) (hne : x ≠ y)
    (hcol : collapse l t (u ++ x ++ v) = collapse l t (u ++ y ++ v)) :
    0 < case3bReducedDiff l t (n + 2 * l) u v x y ∧
    case3bReducedDiff l t (n + 2 * l) u v x y ≤
      (syndromeB n l t) ^ l1Norm (patternLengths l t (u ++ x ++ v)) (patternLengths l t (u ++ y ++ v)) := by
  let N := n + 2 * l
  let wx := u ++ x ++ v
  let wy := u ++ y ++ v
  let Lx := patternLengths l t wx
  let Ly := patternLengths l t wy
  let ps := firstPrimes N
  have hwx_len : wx.length = N := by simp [wx, N, hu, hv, hx]; omega
  have hwy_len : wy.length = N := by simp [wy, N, hu, hv, hy]; omega
  have hLx_eq_Ly : Lx.length = Ly.length := by
    have h1 := patternLengths_collapse_length l t wx ht
    have h2 := patternLengths_collapse_length l t wy ht
    dsimp only [Lx, Ly]
    rw [← h1, ← h2, hcol]
  have hLx_le : Lx.length ≤ ps.length := by
    rw [firstPrimes_length, ← hwx_len]
    exact patternLengths_length_le_word_length l t wx ht
  have hLy_le : Ly.length ≤ ps.length := by
    rw [← hLx_eq_Ly]; exact hLx_le
  have hLx_ne_Ly : Lx ≠ Ly := by
    intro heq
    have hweq : wx = wy := collapse_injective l t ht wx wy hcol heq
    have hux : u ++ x = u ++ y :=
      List.append_inj_left hweq (by simp [hu, hx, hy])
    exact hne (List.append_inj_right hux rfl)
  have hA_ne : primePowProd ps Lx ≠ primePowProd ps Ly := by
    intro heq
    rw [primePowProd_take hLx_le, primePowProd_take hLy_le, ← hLx_eq_Ly] at heq
    have htake_len : (ps.take Lx.length).length = Lx.length := by
      rw [List.length_take, Nat.min_eq_left hLx_le]
    have hnd : (ps.take Lx.length).Nodup :=
      (firstPrimes_nodup N).sublist (List.take_sublist _ _)
    have hpr : ∀ p ∈ ps.take Lx.length, IsPrime p :=
      fun p hp => firstPrimes_isPrime N p (List.mem_of_mem_take hp)
    exact hLx_ne_Ly (primePowProd_inj hnd hpr htake_len.symm (hLx_eq_Ly.symm.trans htake_len.symm) heq)
  let g := primePowProd ps (List.zipWith min Lx Ly)
  let U := primePowProd ps (List.zipWith (fun a b => a - min a b) Lx Ly)
  let V := primePowProd ps (List.zipWith (fun a b => b - min a b) Lx Ly)
  have hA_fac : primePowProd ps Lx = g * U := primePowProd_factor_min ps Lx Ly hLx_eq_Ly
  have hB_fac : primePowProd ps Ly = g * V := by
    have h1 := primePowProd_factor_min ps Ly Lx hLx_eq_Ly.symm
    have hmin_comm : List.zipWith min Ly Lx = List.zipWith min Lx Ly := zipWith_min_comm Ly Lx
    have hsub_comm : List.zipWith (fun a b => a - min a b) Ly Lx =
        List.zipWith (fun a b => b - min a b) Lx Ly := zipWith_sub_min_comm Lx Ly
    rw [hmin_comm, hsub_comm] at h1
    exact h1
  have hUV_ne : U ≠ V := by
    intro h
    apply hA_ne
    rw [hA_fac, hB_fac, h]
  have hpos : 0 < case3bReducedDiff l t N u v x y := by
    dsimp only [case3bReducedDiff]
    change 0 < (if U ≤ V then V - U else U - V)
    by_cases hle : U ≤ V
    · simp only [hle, ↓reduceIte]; omega
    · simp only [hle, ↓reduceIte]; omega
  have hnth_le_B : nthPrime N ≤ syndromeB n l t := by
    unfold syndromeB
    have h1 : nthPrime N ≤ (nthPrime N) ^ t := by
      have hge1 : 1 ≤ nthPrime N := by have := (isPrime_nthPrime N).two_le; omega
      calc nthPrime N = (nthPrime N) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (nthPrime N) ^ t := Nat.pow_le_pow_right (by omega) ht1
    have h2 : 1 ≤ (Nat.log2 n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    calc nthPrime N ≤ (nthPrime N) ^ t := h1
      _ = (nthPrime N) ^ t * 1 := (Nat.mul_one _).symm
      _ ≤ (nthPrime N) ^ t * (Nat.log2 n + 1) ^ 4 := Nat.mul_le_mul_left _ h2
  have hB1 : 1 ≤ syndromeB n l t := by
    have := (isPrime_nthPrime N).two_le
    omega
  have hps_le_B : ∀ p ∈ ps, p ≤ syndromeB n l t :=
    fun p hp => Nat.le_trans (Nat.le_of_lt (firstPrimes_lt_nthPrime N p hp)) hnth_le_B
  have hU_le : U ≤ (syndromeB n l t) ^ l1Norm Lx Ly :=
    Nat.le_trans (primePowProd_le_pow_sum_pos ps _ (syndromeB n l t) hB1 hps_le_B)
      (Nat.pow_le_pow_right hB1 (zipWith_sub_min_sum_le_l1 Lx Ly))
  have hV_le : V ≤ (syndromeB n l t) ^ l1Norm Lx Ly :=
    Nat.le_trans (primePowProd_le_pow_sum_pos ps _ (syndromeB n l t) hB1 hps_le_B)
      (Nat.pow_le_pow_right hB1 (zipWith_sub_min_symm_sum_le_l1 Lx Ly))
  have hle_diff : case3bReducedDiff l t N u v x y ≤ (syndromeB n l t) ^ l1Norm Lx Ly := by
    dsimp only [case3bReducedDiff]
    change (if U ≤ V then V - U else U - V) ≤ _
    by_cases hle : U ≤ V
    · simp only [hle, ↓reduceIte]; omega
    · simp only [hle, ↓reduceIte]; omega
  exact ⟨hpos, hle_diff⟩

private theorem case3b_dvd_of_phi_eq {q : Nat} (l t n Q : Nat)
    (ht : t + 2 ≤ l) (ht1 : 1 ≤ t)
    (hQ_prime : IsPrime Q) (hQ_gt : syndromeB n l t < Q)
    (H : Word q → Nat) (u v x y : Word q)
    (hcol : collapse l t (u ++ x ++ v) = collapse l t (u ++ y ++ v))
    (hphi : Phi l t (n + 2 * l) Q H (u ++ x ++ v) = Phi l t (n + 2 * l) Q H (u ++ y ++ v)) :
    Q ∣ case3bReducedDiff l t (n + 2 * l) u v x y := by
  let N := n + 2 * l
  let wx := u ++ x ++ v
  let wy := u ++ y ++ v
  let Lx := patternLengths l t wx
  let Ly := patternLengths l t wy
  let ps := firstPrimes N
  have hLx_eq_Ly : Lx.length = Ly.length := by
    have h1 := patternLengths_collapse_length l t wx ht
    have h2 := patternLengths_collapse_length l t wy ht
    dsimp only [Lx, Ly]
    rw [← h1, ← h2, hcol]
  unfold Phi at hphi
  rw [hcol] at hphi
  have hdvd_full : Q ∣ (if primePowProd ps Lx ≤ primePowProd ps Ly
      then primePowProd ps Ly - primePowProd ps Lx
      else primePowProd ps Lx - primePowProd ps Ly) :=
    dvd_absDiff_of_mod_add_eq hQ_prime.pos hphi
  let g := primePowProd ps (List.zipWith min Lx Ly)
  let U := primePowProd ps (List.zipWith (fun a b => a - min a b) Lx Ly)
  let V := primePowProd ps (List.zipWith (fun a b => b - min a b) Lx Ly)
  have hA_fac : primePowProd ps Lx = g * U := primePowProd_factor_min ps Lx Ly hLx_eq_Ly
  have hB_fac : primePowProd ps Ly = g * V := by
    have h1 := primePowProd_factor_min ps Ly Lx hLx_eq_Ly.symm
    have hmin_comm : List.zipWith min Ly Lx = List.zipWith min Lx Ly := zipWith_min_comm Ly Lx
    have hsub_comm : List.zipWith (fun a b => a - min a b) Ly Lx =
        List.zipWith (fun a b => b - min a b) Lx Ly := zipWith_sub_min_comm Lx Ly
    rw [hmin_comm, hsub_comm] at h1
    exact h1
  have hdiff_eq : (if primePowProd ps Lx ≤ primePowProd ps Ly
      then primePowProd ps Ly - primePowProd ps Lx
      else primePowProd ps Lx - primePowProd ps Ly) =
      g * case3bReducedDiff l t N u v x y := by
    dsimp only [case3bReducedDiff]
    change (if primePowProd ps Lx ≤ primePowProd ps Ly
      then primePowProd ps Ly - primePowProd ps Lx
      else primePowProd ps Lx - primePowProd ps Ly) =
      g * (if U ≤ V then V - U else U - V)
    rw [hA_fac, hB_fac]
    by_cases hUV : U ≤ V
    · have hgUV : g * U ≤ g * V := Nat.mul_le_mul_left g hUV
      simp only [hUV, hgUV, ↓reduceIte, Nat.mul_sub_left_distrib]
    · by_cases hg : g = 0
      · simp [hg]
      · have hVU : V < U := by omega
        have hgVU : ¬ (g * U ≤ g * V) := by
          have := Nat.mul_lt_mul_of_pos_left hVU (by omega : 0 < g)
          omega
        simp only [hUV, hgVU, ↓reduceIte, Nat.mul_sub_left_distrib]
  rw [hdiff_eq] at hdvd_full
  have hQ_not_mem : Q ∉ ps := by
    intro hmem
    have hlt := firstPrimes_lt_nthPrime N Q hmem
    have hnth_le_B : nthPrime N ≤ syndromeB n l t := by
      unfold syndromeB
      have hge1 : 1 ≤ nthPrime N := by have := (isPrime_nthPrime N).two_le; omega
      have h1 : nthPrime N ≤ (nthPrime N) ^ t := by
        calc nthPrime N = (nthPrime N) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (nthPrime N) ^ t := Nat.pow_le_pow_right (by omega) ht1
      have h2 : 1 ≤ (Nat.log2 n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
      calc nthPrime N ≤ (nthPrime N) ^ t := h1
        _ = (nthPrime N) ^ t * 1 := (Nat.mul_one _).symm
        _ ≤ (nthPrime N) ^ t * (Nat.log2 n + 1) ^ 4 := Nat.mul_le_mul_left _ h2
    omega
  have hnot_dvd_g : ¬ (Q ∣ g) :=
    primePowProd_not_dvd hQ_prime (firstPrimes_isPrime N) hQ_not_mem
  rcases hQ_prime.dvd_mul hdvd_full with h1 | h2
  · exact (hnot_dvd_g h1).elim
  · exact h2

private theorem case3b_dividing_primes_le {q : Nat} (l t n : Nat)
    (ht : t + 2 ≤ l) (ht1 : 1 ≤ t)
    (u v x y : Word q) (hu : u.length = l) (hv : v.length = l)
    (hx : IsGoodWord l t n u v x) (hy : IsGoodWord l t n u v y)
    (hcase : IsCase3Pair l t u v x y)
    (hcol : collapse l t (u ++ x ++ v) = collapse l t (u ++ y ++ v)) :
    ((primesIn (syndromeB n l t) (64 * syndromeB n l t)).filter
      (fun Q => decide (Q ∣ case3bReducedDiff l t (n + 2 * l) u v x y))).length ≤
      2 * t + (D2 n + 10 * l + 2) * D1 n := by
  let B := syndromeB n l t
  let Δ := case3bReducedDiff l t (n + 2 * l) u v x y
  let S := (primesIn B (64 * B)).filter (fun Q => decide (Q ∣ Δ))
  rcases case3b_reducedDiff_pos_and_le l t n ht ht1 u v x y hu hv hx.1 hy.1 hcase.1 hcol
    with ⟨hΔ_pos, hΔ_le⟩
  have hl1 : l1Norm (patternLengths l t (u ++ x ++ v)) (patternLengths l t (u ++ y ++ v)) ≤
      2 * t + (D2 n + 10 * l + 2) * D1 n :=
    case3b_l1Norm_le l t n ht u v x y hu hv hx hy hcase hcol
  have hS_le_l1 : S.length ≤ l1Norm (patternLengths l t (u ++ x ++ v)) (patternLengths l t (u ++ y ++ v)) := by
    refine Classical.byContradiction fun hgt => ?_
    have hne : S ≠ [] := by
      intro h0
      rw [h0] at hgt
      simp at hgt
    have hS_nd : S.Nodup := (primesIn_nodup B (64 * B)).filter _
    have hS_pr : ∀ p ∈ S, IsPrime p := fun p hp =>
      (mem_primesIn.mp (List.mem_filter.mp hp).1).2.2
    have hS_dvd : ∀ p ∈ S, p ∣ Δ := fun p hp =>
      of_decide_eq_true (List.mem_filter.mp hp).2
    have hS_gt : ∀ p ∈ S, B < p := fun p hp =>
      (mem_primesIn.mp (List.mem_filter.mp hp).1).1
    have hprod_dvd : S.prod ∣ Δ := nodup_primes_prod_dvd hS_nd hS_pr hS_dvd
    have hprod_le : S.prod ≤ Δ := Nat.le_of_dvd hΔ_pos hprod_dvd
    have hB1 : 1 ≤ B := by
      unfold B syndromeB
      have h1 : 1 ≤ (nthPrime (n + 2 * l)) ^ t :=
        Nat.one_le_pow _ _ (isPrime_nthPrime _).pos
      have h2 : 1 ≤ (Nat.log2 n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
      exact Nat.mul_le_mul h1 h2
    have hpow_lt : B ^ S.length < S.prod := pow_lt_prod_of_gt hB1 hne hS_gt
    have hpow_le : B ^ l1Norm (patternLengths l t (u ++ x ++ v)) (patternLengths l t (u ++ y ++ v)) ≤
        B ^ S.length :=
      Nat.pow_le_pow_right hB1 (by omega)
    have hΔ_le' : Δ ≤ B ^ l1Norm (patternLengths l t (u ++ x ++ v)) (patternLengths l t (u ++ y ++ v)) := hΔ_le
    omega
  exact Nat.le_trans hS_le_l1 hl1

/-! ## Section 4: Lemma 10 — Joint Choice of Prime Q and Hash H -/

private theorem syndromeB_ge_64 (n l t : Nat) (hl : 5 ≤ l) (ht3 : 3 ≤ t) :
    64 ≤ syndromeB n l t := by
  unfold syndromeB
  have h1 : 12 ≤ nthPrime (n + 2 * l) := by
    have := nthPrime_ge_add_two (n + 2 * l)
    omega
  have h2 : 64 ≤ (nthPrime (n + 2 * l)) ^ t := by
    calc 64 ≤ 12 ^ 3 := by decide
      _ ≤ 12 ^ t := Nat.pow_le_pow_right (by omega) ht3
      _ ≤ (nthPrime (n + 2 * l)) ^ t := Nat.pow_le_pow_left h1 t
  have h3 : 1 ≤ (Nat.log2 n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  calc 64 ≤ (nthPrime (n + 2 * l)) ^ t := h2
    _ = (nthPrime (n + 2 * l)) ^ t * 1 := (Nat.mul_one _).symm
    _ ≤ (nthPrime (n + 2 * l)) ^ t * (Nat.log2 n + 1) ^ 4 := Nat.mul_le_mul_left _ h3

private theorem log2_syndromeB_le (n l t : Nat) (hn : 2 * l + 4 ≤ n) :
    Nat.log2 (syndromeB n l t) + 1 ≤ (8 * t + 11) * (Nat.log2 n + 1) := by
  have hn1 : 1 ≤ n := by omega
  have hnth : nthPrime (n + 2 * l) ≤ 64 * n ^ 2 := by
    have h1 := nthPrime_le (n + 2 * l)
    have h2 : n + 2 * l + 2 ≤ 2 * n := by omega
    have h3 : Nat.log2 (n + 2 * l + 2) + 2 ≤ 4 * n := by
      have := log2_le_self (n + 2 * l + 2)
      omega
    calc nthPrime (n + 2 * l)
        ≤ 8 * (n + 2 * l + 2) * (Nat.log2 (n + 2 * l + 2) + 2) := h1
      _ ≤ 8 * (2 * n) * (4 * n) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 h2) h3
      _ = 64 * n ^ 2 := by
        rw [Nat.pow_two]
        have h64 : 64 = 8 * 2 * 4 := rfl
        rw [h64]; ac_rfl
  have hlog4 : (Nat.log2 n + 1) ^ 4 ≤ 16 * n ^ 4 := by
    have h1 : Nat.log2 n + 1 ≤ 2 * n := by
      have := log2_le_self n; omega
    calc (Nat.log2 n + 1) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 16 * n ^ 4 := by rw [Nat.mul_pow]
  have hB_le : syndromeB n l t ≤ 2 ^ (6 * (t + 1) + (2 * t + 4) * (Nat.log2 n + 1)) := by
    unfold syndromeB
    have h1 : (nthPrime (n + 2 * l)) ^ t ≤ 64 ^ t * n ^ (2 * t) := by
      calc (nthPrime (n + 2 * l)) ^ t ≤ (64 * n ^ 2) ^ t := Nat.pow_le_pow_left hnth t
        _ = 64 ^ t * (n ^ 2) ^ t := Nat.mul_pow 64 (n ^ 2) t
        _ = 64 ^ t * n ^ (2 * t) := by rw [← Nat.pow_mul]
    have h2 : (nthPrime (n + 2 * l)) ^ t * (Nat.log2 n + 1) ^ 4 ≤
        (64 ^ t * 64) * (n ^ (2 * t) * n ^ 4) := by
      have hmul := Nat.mul_le_mul h1 hlog4
      have h16 : 16 ≤ 64 := by omega
      calc (nthPrime (n + 2 * l)) ^ t * (Nat.log2 n + 1) ^ 4
          ≤ (64 ^ t * n ^ (2 * t)) * (16 * n ^ 4) := hmul
        _ = (64 ^ t * 16) * (n ^ (2 * t) * n ^ 4) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (n ^ (2 * t)), Nat.mul_comm (n ^ (2 * t)) 16,
              Nat.mul_assoc, ← Nat.mul_assoc]
        _ ≤ (64 ^ t * 64) * (n ^ (2 * t) * n ^ 4) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h16)
    have h64 : 64 ^ t * 64 = 2 ^ (6 * (t + 1)) := by
      have : 64 = 2 ^ 6 := by decide
      rw [← Nat.pow_succ, this, ← Nat.pow_mul]
    have hn_lt : n ≤ 2 ^ (Nat.log2 n + 1) :=
      Nat.le_of_lt ((Nat.log2_lt (by omega : n ≠ 0)).mp (Nat.lt_succ_self _))
    have hn_pow : n ^ (2 * t) * n ^ 4 ≤ 2 ^ ((2 * t + 4) * (Nat.log2 n + 1)) := by
      rw [← Nat.pow_add]
      calc n ^ (2 * t + 4) ≤ (2 ^ (Nat.log2 n + 1)) ^ (2 * t + 4) :=
            Nat.pow_le_pow_left hn_lt (2 * t + 4)
        _ = 2 ^ ((Nat.log2 n + 1) * (2 * t + 4)) := (Nat.pow_mul _ _ _).symm
        _ = 2 ^ ((2 * t + 4) * (Nat.log2 n + 1)) := by rw [Nat.mul_comm]
    rw [Nat.pow_add]
    exact Nat.le_trans h2 (by rw [h64]; exact Nat.mul_le_mul (Nat.le_refl _) hn_pow)
  have hlogB := log2_le_of_le_two_pow hB_le
  have hm1 : 1 ≤ Nat.log2 n + 1 := by omega
  have h6 : 6 * (t + 1) + 1 ≤ (6 * t + 7) * (Nat.log2 n + 1) := by
    calc 6 * (t + 1) + 1 = (6 * t + 7) * 1 := by omega
      _ ≤ (6 * t + 7) * (Nat.log2 n + 1) := Nat.mul_le_mul_left _ hm1
  have htot : (6 * t + 7) * (Nat.log2 n + 1) + (2 * t + 4) * (Nat.log2 n + 1) =
      (8 * t + 11) * (Nat.log2 n + 1) := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

theorem exists_good_Q_H (q l t : Nat) (hl : 5 ≤ l) (ht_lo : l < 2 * t) (ht_hi : t + 2 ≤ l) :
    ∃ N1 : Nat, ∀ n : Nat, N1 ≤ n →
      ∀ (u v : Word q), u.length = l → v.length = l →
      ∃ Q : Nat, ∃ H : Word q → Nat,
        IsPrime Q ∧
        syndromeB n l t < Q ∧
        Q ≤ 64 * syndromeB n l t ∧
        4 * ((case3Pairs q l t n u v).filter (fun p =>
          decide (Phi l t (n + 2 * l) Q H (u ++ p.1 ++ v) =
                  Phi l t (n + 2 * l) Q H (u ++ p.2 ++ v)))).length ≤
          (goodWords q l t n u v).length := by
  have ht3 : 3 ≤ t := by omega
  have ht1 : 1 ≤ t := by omega
  let C_L1 := 2 * t + 30 * l + 42
  let C_tot := 4 * (9 + (8 * t + 11) * C_L1) * (t + 1) ^ (2 * t + 3)
  let N1 := max (2 * l + 4) (2 ^ C_tot)
  refine ⟨N1, fun n hn u v hu hv => ?_⟩
  have hn_l : 2 * l + 4 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn_pow : 2 ^ C_tot ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hn_t : t ≤ n := by omega
  let N := n + 2 * l
  let B := syndromeB n l t
  let Pr := primesIn B (64 * B)
  let G := goodWords q l t n u v
  let P := case3Pairs q l t n u v
  let isSameCol : Word q × Word q → Bool :=
    fun p => collapse l t (u ++ p.1 ++ v) == collapse l t (u ++ p.2 ++ v)
  let P3b := P.filter isSameCol
  let P3a := P.filter (fun p => !isSameCol p)
  have hB64 : 64 ≤ B := syndromeB_ge_64 n l t hl ht3
  have hpi_mul : 9 * B ≤ (Nat.log2 B + 1) * Pr.length := by
    have h1 := pi_interval_lower_mul B hB64
    rw [pi_sub_eq_primesIn_length (by omega : B ≤ 64 * B)] at h1
    exact h1
  have hPr_ne : Pr ≠ [] := by
    intro h0
    rw [h0] at hpi_mul
    simp at hpi_mul
    omega
  let L1_ub := 2 * t + (D2 n + 10 * l + 2) * D1 n
  have h3b_each : ∀ p ∈ P3b,
      (Pr.filter (fun Q => decide (Q ∣ case3bReducedDiff l t N u v p.1 p.2))).length ≤ L1_ub := by
    intro p hp
    rcases List.mem_filter.mp hp with ⟨hpP, hcol_b⟩
    have hcol : collapse l t (u ++ p.1 ++ v) = collapse l t (u ++ p.2 ++ v) := beq_iff_eq.mp hcol_b
    unfold P case3Pairs at hpP
    rcases List.mem_flatMap.mp hpP with ⟨x, hxG, hp_map⟩
    rcases List.mem_map.mp hp_map with ⟨y, hy_filt, hxy_eq⟩
    rcases List.mem_filter.mp hy_filt with ⟨hyG, hcase_b⟩
    cases hxy_eq
    have hx_good : IsGoodWord l t n u v x := (mem_goodWords_iff).mp hxG
    have hy_good : IsGoodWord l t n u v y := (mem_goodWords_iff).mp hyG
    have hcase : IsCase3Pair l t u v x y := of_decide_eq_true hcase_b
    exact case3b_dividing_primes_le l t n ht_hi ht1 u v x y hu hv hx_good hy_good hcase hcol
  have h3b_sum : (Pr.map (fun Q =>
      (P3b.filter (fun p => decide (Q ∣ case3bReducedDiff l t N u v p.1 p.2))).length)).sum ≤
      P3b.length * L1_ub := by
    rw [sum_filter_swap Pr P3b (fun Q p => decide (Q ∣ case3bReducedDiff l t N u v p.1 p.2))]
    exact sum_map_le_const_m P3b _ L1_ub h3b_each
  rcases exists_le_avg Pr
    (fun Q => (P3b.filter (fun p => decide (Q ∣ case3bReducedDiff l t N u v p.1 p.2))).length)
    hPr_ne with ⟨Q, hQ_mem, hQ_avg⟩
  rcases mem_primesIn.mp hQ_mem with ⟨hQ_gt, hQ_le, hQ_prime⟩
  have h3b_Q : Pr.length *
      (P3b.filter (fun p => decide (Q ∣ case3bReducedDiff l t N u v p.1 p.2))).length ≤
      P.length * L1_ub := by
    have hP3b_le : P3b.length ≤ P.length := List.length_filter_le _ _
    exact Nat.le_trans hQ_avg (Nat.le_trans h3b_sum (Nat.mul_le_mul_right _ hP3b_le))
  have hP3a_diff : ∀ p ∈ P3a, collapse l t (u ++ p.1 ++ v) ≠ collapse l t (u ++ p.2 ++ v) := by
    intro p hp heq
    have hnot := (List.mem_filter.mp hp).2
    simp only [isSameCol, heq, beq_self_eq_true, Bool.not_true] at hnot
    exact Bool.noConfusion hnot
  rcases case3a_greedy_H l t N Q hQ_prime.pos u v P3a hP3a_diff with ⟨H, hH⟩
  refine ⟨Q, H, hQ_prime, hQ_gt, hQ_le, ?_⟩
  let phiEq : Word q × Word q → Bool :=
    fun p => decide (Phi l t N Q H (u ++ p.1 ++ v) = Phi l t N Q H (u ++ p.2 ++ v))
  let c3a := (P3a.filter phiEq).length
  let c3b := (P3b.filter (fun p => decide (Q ∣ case3bReducedDiff l t N u v p.1 p.2))).length
  have hsplit : (P.filter phiEq).length ≤ c3a + c3b := by
    rw [length_filter_split P phiEq isSameCol]
    have h3b_mono : (P3b.filter phiEq).length ≤ c3b := by
      apply length_filter_mono
      intro p hp hphi_b
      have hcol : collapse l t (u ++ p.1 ++ v) = collapse l t (u ++ p.2 ++ v) :=
        beq_iff_eq.mp (List.mem_filter.mp hp).2
      have hphi : Phi l t N Q H (u ++ p.1 ++ v) = Phi l t N Q H (u ++ p.2 ++ v) :=
        of_decide_eq_true hphi_b
      exact decide_eq_true (case3b_dvd_of_phi_eq l t n Q ht_hi ht1 hQ_prime hQ_gt H u v p.1 p.2 hcol hphi)
    dsimp only [c3a, P3a, P3b] at *
    omega
  have hc3a_B : 9 * B * c3a ≤ 9 * P.length := by
    have h1 : B * c3a ≤ P3a.length := by
      have heq_f : P3a.filter phiEq =
          P3a.filter (fun p => Phi l t N Q H (u ++ p.1 ++ v) == Phi l t N Q H (u ++ p.2 ++ v)) := by
        apply List.filter_congr
        intro p _
        dsimp only [phiEq]
        by_cases h : Phi l t N Q H (u ++ p.1 ++ v) = Phi l t N Q H (u ++ p.2 ++ v)
        · simp only [h, decide_true, beq_self_eq_true]
        · simp only [h, decide_false]
          exact (beq_eq_false_iff_ne.mpr h).symm
      have hQ_c3a : Q * c3a ≤ P3a.length := by
        dsimp only [c3a]; rw [heq_f]; exact hH
      exact Nat.le_trans (Nat.mul_le_mul_right c3a (Nat.le_of_lt hQ_gt)) hQ_c3a
    have h2 : P3a.length ≤ P.length := List.length_filter_le _ _
    calc 9 * B * c3a = 9 * (B * c3a) := Nat.mul_assoc 9 B c3a
      _ ≤ 9 * P3a.length := Nat.mul_le_mul_left 9 h1
      _ ≤ 9 * P.length := Nat.mul_le_mul_left 9 h2
  have hc3b_B : 9 * B * c3b ≤ (Nat.log2 B + 1) * L1_ub * P.length := by
    calc 9 * B * c3b ≤ ((Nat.log2 B + 1) * Pr.length) * c3b := Nat.mul_le_mul_right c3b hpi_mul
      _ = (Nat.log2 B + 1) * (Pr.length * c3b) := Nat.mul_assoc _ _ _
      _ ≤ (Nat.log2 B + 1) * (P.length * L1_ub) := Nat.mul_le_mul_left _ h3b_Q
      _ = (Nat.log2 B + 1) * L1_ub * P.length := by
          rw [Nat.mul_comm P.length L1_ub, ← Nat.mul_assoc]
  have htot_B : 9 * B * (P.filter phiEq).length ≤
      (9 + (Nat.log2 B + 1) * L1_ub) * P.length := by
    calc 9 * B * (P.filter phiEq).length
        ≤ 9 * B * (c3a + c3b) := Nat.mul_le_mul_left _ hsplit
      _ = 9 * B * c3a + 9 * B * c3b := Nat.mul_add _ _ _
      _ ≤ 9 * P.length + (Nat.log2 B + 1) * L1_ub * P.length := Nat.add_le_add hc3a_B hc3b_B
      _ = (9 + (Nat.log2 B + 1) * L1_ub) * P.length := (Nat.add_mul _ _ _).symm
  have hP_le : P.length ≤ G.length * ((t + 1) ^ (2 * t + 3) * N ^ t) :=
    case3Pairs_length_le q l t n ht_hi ht1 hn_t u v hu hv
  have hL1_le : L1_ub ≤ C_L1 * (Nat.log2 n + 1) ^ 2 := by
    dsimp only [L1_ub, C_L1, D1, D2]
    let m := Nat.log2 n + 1
    have hm : 1 ≤ m := by omega
    have h1 : 2 * t ≤ 2 * t * m ^ 2 := by
      have : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
      calc 2 * t = 2 * t * 1 := (Nat.mul_one _).symm
        _ ≤ 2 * t * m ^ 2 := Nat.mul_le_mul_left _ this
    have h2 : (12 * m + 10 * l + 2) ≤ (12 + 10 * l + 2) * m := by
      have : 10 * l + 2 ≤ (10 * l + 2) * m := by
        calc 10 * l + 2 = (10 * l + 2) * 1 := (Nat.mul_one _).symm
          _ ≤ (10 * l + 2) * m := Nat.mul_le_mul_left _ hm
      have h12 : (12 + 10 * l + 2) * m = 12 * m + (10 * l + 2) * m := by
        have : 12 + 10 * l + 2 = 12 + (10 * l + 2) := by omega
        rw [this, Nat.add_mul]
      omega
    have h3 : (12 * m + 10 * l + 2) * (3 * m) ≤ (30 * l + 42) * m ^ 2 := by
      calc (12 * m + 10 * l + 2) * (3 * m)
          ≤ ((12 + 10 * l + 2) * m) * (3 * m) := Nat.mul_le_mul_right _ h2
        _ = (30 * l + 42) * (m * m) := by
            have : (12 + 10 * l + 2) * 3 = 30 * l + 42 := by omega
            calc (12 + 10 * l + 2) * m * (3 * m)
                = (12 + 10 * l + 2) * (m * (3 * m)) := Nat.mul_assoc _ _ _
              _ = (12 + 10 * l + 2) * (3 * (m * m)) := by
                  rw [← Nat.mul_assoc m 3 m, Nat.mul_comm m 3, Nat.mul_assoc]
              _ = ((12 + 10 * l + 2) * 3) * (m * m) := (Nat.mul_assoc _ _ _).symm
              _ = (30 * l + 42) * (m * m) := by rw [this]
        _ = (30 * l + 42) * m ^ 2 := by rw [Nat.pow_two]
    have h4 : 2 * t * m ^ 2 + (30 * l + 42) * m ^ 2 = (2 * t + (30 * l + 42)) * m ^ 2 :=
      (Nat.add_mul _ _ _).symm
    have h5 : 2 * t + (30 * l + 42) = 2 * t + 30 * l + 42 := by omega
    have hsum := Nat.add_le_add h1 h3
    rw [h4, h5] at hsum
    exact hsum
  have hlogB : Nat.log2 B + 1 ≤ (8 * t + 11) * (Nat.log2 n + 1) :=
    log2_syndromeB_le n l t hn_l
  have hcoeff : 4 * (9 + (Nat.log2 B + 1) * L1_ub) * (t + 1) ^ (2 * t + 3) ≤
      9 * (Nat.log2 n + 1) ^ 4 := by
    let m := Nat.log2 n + 1
    have hm : 1 ≤ m := by omega
    have hprod : (Nat.log2 B + 1) * L1_ub ≤ (8 * t + 11) * C_L1 * m ^ 3 := by
      calc (Nat.log2 B + 1) * L1_ub
          ≤ ((8 * t + 11) * m) * (C_L1 * m ^ 2) := Nat.mul_le_mul hlogB hL1_le
        _ = (8 * t + 11) * C_L1 * (m * m ^ 2) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc m C_L1, Nat.mul_comm m C_L1,
              Nat.mul_assoc, ← Nat.mul_assoc]
        _ = (8 * t + 11) * C_L1 * m ^ 3 := by
            have : m * m ^ 2 = m ^ 3 := Nat.mul_comm m (m ^ 2)
            rw [this]
    have h9 : 9 ≤ 9 * m ^ 3 := by
      have : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m hm
      calc 9 = 9 * 1 := (Nat.mul_one 9).symm
        _ ≤ 9 * m ^ 3 := Nat.mul_le_mul_left 9 this
    have hbrack : 9 + (Nat.log2 B + 1) * L1_ub ≤ (9 + (8 * t + 11) * C_L1) * m ^ 3 := by
      calc 9 + (Nat.log2 B + 1) * L1_ub
          ≤ 9 * m ^ 3 + (8 * t + 11) * C_L1 * m ^ 3 := Nat.add_le_add h9 hprod
        _ = (9 + (8 * t + 11) * C_L1) * m ^ 3 := (Nat.add_mul _ _ _).symm
    have hlhs : 4 * (9 + (Nat.log2 B + 1) * L1_ub) * (t + 1) ^ (2 * t + 3) ≤ C_tot * m ^ 3 := by
      dsimp only [C_tot]
      calc 4 * (9 + (Nat.log2 B + 1) * L1_ub) * (t + 1) ^ (2 * t + 3)
          ≤ 4 * ((9 + (8 * t + 11) * C_L1) * m ^ 3) * (t + 1) ^ (2 * t + 3) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hbrack)
        _ = 4 * (9 + (8 * t + 11) * C_L1) * (t + 1) ^ (2 * t + 3) * m ^ 3 := by
            rw [← Nat.mul_assoc 4, Nat.mul_assoc (4 * _), Nat.mul_comm (m ^ 3), ← Nat.mul_assoc]
    have hCtot_le_m : C_tot ≤ m := by
      have := le_log2_of_two_pow_le hn_pow
      dsimp only [m]; omega
    calc 4 * (9 + (Nat.log2 B + 1) * L1_ub) * (t + 1) ^ (2 * t + 3)
        ≤ C_tot * m ^ 3 := hlhs
      _ ≤ m * m ^ 3 := Nat.mul_le_mul_right _ hCtot_le_m
      _ = m ^ 4 := Nat.mul_comm m (m ^ 3)
      _ ≤ 9 * m ^ 4 := Nat.le_mul_of_pos_left _ (by omega)
  have hN_le_nth : N ^ t ≤ (nthPrime N) ^ t :=
    Nat.pow_le_pow_left (by have := nthPrime_ge_add_two N; omega) t
  have hB_ge : 4 * (9 + (Nat.log2 B + 1) * L1_ub) * ((t + 1) ^ (2 * t + 3) * N ^ t) ≤ 9 * B := by
    unfold B syndromeB
    calc 4 * (9 + (Nat.log2 B + 1) * L1_ub) * ((t + 1) ^ (2 * t + 3) * N ^ t)
        = (4 * (9 + (Nat.log2 B + 1) * L1_ub) * (t + 1) ^ (2 * t + 3)) * N ^ t :=
          (Nat.mul_assoc _ _ _).symm
      _ ≤ (9 * (Nat.log2 n + 1) ^ 4) * (nthPrime N) ^ t := Nat.mul_le_mul hcoeff hN_le_nth
      _ = 9 * ((nthPrime N) ^ t * (Nat.log2 n + 1) ^ 4) := by
          rw [Nat.mul_assoc, Nat.mul_comm ((Nat.log2 n + 1) ^ 4)]
  have hfinal : 9 * B * (4 * (P.filter phiEq).length) ≤ 9 * B * G.length := by
    calc 9 * B * (4 * (P.filter phiEq).length)
        = 4 * (9 * B * (P.filter phiEq).length) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (9 * B) 4, Nat.mul_assoc]
      _ ≤ 4 * ((9 + (Nat.log2 B + 1) * L1_ub) * P.length) := Nat.mul_le_mul_left 4 htot_B
      _ = (4 * (9 + (Nat.log2 B + 1) * L1_ub)) * P.length := (Nat.mul_assoc _ _ _).symm
      _ ≤ (4 * (9 + (Nat.log2 B + 1) * L1_ub)) * (G.length * ((t + 1) ^ (2 * t + 3) * N ^ t)) :=
            Nat.mul_le_mul_left _ hP_le
      _ = (4 * (9 + (Nat.log2 B + 1) * L1_ub) * ((t + 1) ^ (2 * t + 3) * N ^ t)) * G.length := by
            rw [Nat.mul_comm G.length, ← Nat.mul_assoc]
      _ ≤ (9 * B) * G.length := Nat.mul_le_mul_right G.length hB_ge
  exact Nat.le_of_mul_le_mul_left hfinal (by omega : 0 < 9 * B)

/-! ## Section 5: Alteration and Finite Pigeonhole -/

private theorem length_filter_not_contains_add {α : Type} [BEq α] [LawfulBEq α]
    (G B : List α) (hG_nd : G.Nodup) :
    G.length ≤ (G.filter (fun x => !B.contains x)).length + B.length := by
  have hsplit := length_filter_add_not G (fun x => B.contains x)
  have hle : (G.filter (fun x => B.contains x)).length ≤ B.length := by
    apply length_le_of_inj_mem id (hG_nd.filter _)
    · intro a ha
      have hc := (List.mem_filter.mp ha).2
      exact List.contains_iff_mem.mp hc
    · intro a _ b _ h; exact h
  omega

theorem exists_lread_code_large_n (q l t : Nat) (hq : 2 ≤ q) (hl : 5 ≤ l)
    (ht_lo : l < 2 * t) (ht_hi : t + 2 ≤ l) :
    ∃ N_base : Nat, ∀ n : Nat, N_base ≤ n →
      ∀ (u v : Word q), u.length = l → v.length = l →
      ∃ C : List (Word q),
        IsLReadTDelCode q l t n u v C ∧
        q ^ n ≤ 1024 * ((5 * l + 1) * (64 * q ^ (5 * l))) * syndromeB n l t * C.length := by
  have ht3 : 3 ≤ t := by omega
  have ht2 : 2 ≤ t := by omega
  have ht1 : 1 ≤ t := by omega
  rcases goodWords_card_ge q l t hq ht_hi ht2 with ⟨N_good, hN_good⟩
  rcases exists_good_Q_H q l t hl ht_lo ht_hi with ⟨N1, hN1⟩
  refine ⟨max N_good N1, fun n hn u v hu hv => ?_⟩
  have hn_good : N_good ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hG_card : 3 * q ^ n ≤ 4 * (goodWords q l t n u v).length := hN_good n hn_good u v hu hv
  rcases hN1 n hn1 u v hu hv with ⟨Q, H, hQ_prime, hQ_gt, hQ_le, hbad_card⟩
  let G := goodWords q l t n u v
  let N := n + 2 * l
  let badPairs := (case3Pairs q l t n u v).filter (fun p =>
    decide (Phi l t N Q H (u ++ p.1 ++ v) = Phi l t N Q H (u ++ p.2 ++ v)))
  let badFirsts := badPairs.map Prod.fst
  let G' := G.filter (fun x => !badFirsts.contains x)
  have hG_nd : G.Nodup := goodWords_nodup q l t n u v
  have hG'_nd : G'.Nodup := hG_nd.filter _
  have hG'_card : 3 * G.length ≤ 4 * G'.length := by
    have h1 := length_filter_not_contains_add G badFirsts hG_nd
    have h2 : badFirsts.length = badPairs.length := List.length_map _
    have hbad_card' : 4 * badPairs.length ≤ G.length := hbad_card
    dsimp only [G'] at *
    omega
  have hQ_gt_nth : (nthPrime N) ^ t < Q := by
    have hB_ge : (nthPrime N) ^ t ≤ syndromeB n l t := by
      unfold syndromeB
      have h1 : 1 ≤ (Nat.log2 n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
      calc (nthPrime N) ^ t = (nthPrime N) ^ t * 1 := (Nat.mul_one _).symm
        _ ≤ (nthPrime N) ^ t * (Nat.log2 n + 1) ^ 4 := Nat.mul_le_mul_left _ h1
    omega
  have hG'_sep : ∀ x y R', x ∈ G' → y ∈ G' →
      InDelChannel l t (u ++ x ++ v) R' →
      InDelChannel l t (u ++ y ++ v) R' →
      Psi l t N Q H u v x = Psi l t N Q H u v y → x = y := by
    intro x y R' hx' hy' hchx hchy hpsi
    refine Classical.byContradiction fun hne => ?_
    have hxG : x ∈ G := (List.mem_filter.mp hx').1
    have hyG : y ∈ G := (List.mem_filter.mp hy').1
    have hx_len : x.length = n := ((mem_goodWords_iff).mp hxG).1
    have hy_len : y.length = n := ((mem_goodWords_iff).mp hyG).1
    rcases inDelChannel_dichotomy l t u v x R' hchx with hgood_x | hbad_x
    · exact psi_ne_of_not_both_bad l t n Q hq ht_hi ht1 hQ_prime hQ_gt_nth H u v x y
        hu hv hx_len hy_len hne R' hchx hchy (Or.inl hgood_x) hpsi
    · rcases inDelChannel_dichotomy l t u v y R' hchy with hgood_y | hbad_y
      · exact psi_ne_of_not_both_bad l t n Q hq ht_hi ht1 hQ_prime hQ_gt_nth H u v x y
          hu hv hx_len hy_len hne R' hchx hchy (Or.inr hgood_y) hpsi
      · have hcase : IsCase3Pair l t u v x y := ⟨hne, R', hchx, hchy, hbad_x, hbad_y⟩
        have hpair_mem : (x, y) ∈ case3Pairs q l t n u v := by
          unfold case3Pairs
          apply List.mem_flatMap.mpr
          refine ⟨x, hxG, ?_⟩
          apply List.mem_map.mpr
          refine ⟨y, List.mem_filter.mpr ⟨hyG, decide_eq_true hcase⟩, rfl⟩
        have hphi_eq : Phi l t N Q H (u ++ x ++ v) = Phi l t N Q H (u ++ y ++ v) :=
          congrArg Prod.snd hpsi
        have hbad_mem : (x, y) ∈ badPairs :=
          List.mem_filter.mpr ⟨hpair_mem, decide_eq_true hphi_eq⟩
        have hx_bf : x ∈ badFirsts := List.mem_map.mpr ⟨(x, y), hbad_mem, rfl⟩
        have hx_not := (List.mem_filter.mp hx').2
        rw [List.contains_iff_mem.mpr hx_bf] at hx_not
        exact Bool.noConfusion hx_not
  let C_crc := (5 * l + 1) * (64 * q ^ (5 * l))
  let M := C_crc * Q
  have hC_crc_pos : 0 < C_crc :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  have hM_pos : 0 < M := Nat.mul_pos hC_crc_pos hQ_prime.pos
  let packPsi : Word q → Nat := fun x =>
    (Psi l t N Q H u v x).1 * Q + (Psi l t N Q H u v x).2
  have hpack_lt : ∀ x ∈ G', packPsi x < M := by
    intro x _
    dsimp only [packPsi, Psi, M]
    have h1 : crcICode q l (collapse l t (u ++ x ++ v)) < C_crc :=
      crcICode_lt_explicit (by omega : 1 ≤ q) _
    have h2 : Phi l t N Q H (u ++ x ++ v) < Q := Nat.mod_lt _ hQ_prime.pos
    have h3 : (crcICode q l (collapse l t (u ++ x ++ v)) + 1) * Q ≤ C_crc * Q :=
      Nat.mul_le_mul_right Q h1
    rw [Nat.succ_mul] at h3
    omega
  rcases finite_pigeonhole G' M hM_pos packPsi hpack_lt with ⟨r, _, hr_card⟩
  let C := G'.filter (fun x => packPsi x == r)
  have hC_code : IsLReadTDelCode q l t n u v C := by
    refine ⟨hG'_nd.filter _, ?_, ?_⟩
    · intro x hx
      have hxG : x ∈ G := (List.mem_filter.mp (List.mem_filter.mp hx).1).1
      exact ((mem_goodWords_iff).mp hxG).1
    · intro x y R' hx hy hchx hchy
      have hx' : x ∈ G' := (List.mem_filter.mp hx).1
      have hy' : y ∈ G' := (List.mem_filter.mp hy).1
      have hpx : packPsi x = r := beq_iff_eq.mp (List.mem_filter.mp hx).2
      have hpy : packPsi y = r := beq_iff_eq.mp (List.mem_filter.mp hy).2
      have hpack_eq : packPsi x = packPsi y := hpx.trans hpy.symm
      have hpsi_eq : Psi l t N Q H u v x = Psi l t N Q H u v y := by
        dsimp only [packPsi] at hpack_eq
        have hx2 : (Psi l t N Q H u v x).2 < Q := Nat.mod_lt _ hQ_prime.pos
        have hy2 : (Psi l t N Q H u v y).2 < Q := Nat.mod_lt _ hQ_prime.pos
        have h2 : (Psi l t N Q H u v x).2 = (Psi l t N Q H u v y).2 := by
          have ha : ((Psi l t N Q H u v x).1 * Q + (Psi l t N Q H u v x).2) % Q =
              (Psi l t N Q H u v x).2 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx2]
          have hb : ((Psi l t N Q H u v y).1 * Q + (Psi l t N Q H u v y).2) % Q =
              (Psi l t N Q H u v y).2 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy2]
          rw [← ha, hpack_eq, hb]
        have h1 : (Psi l t N Q H u v x).1 = (Psi l t N Q H u v y).1 := by
          have hmul : (Psi l t N Q H u v x).1 * Q = (Psi l t N Q H u v y).1 * Q := by omega
          exact Nat.eq_of_mul_eq_mul_right hQ_prime.pos hmul
        exact Prod.ext h1 h2
      exact hG'_sep x y R' hx' hy' hchx hchy hpsi_eq
  refine ⟨C, hC_code, ?_⟩
  have h16 : 9 * q ^ n ≤ 16 * M * C.length := by
    calc 9 * q ^ n = 3 * (3 * q ^ n) := by omega
      _ ≤ 3 * (4 * G.length) := Nat.mul_le_mul_left 3 hG_card
      _ = 4 * (3 * G.length) := by omega
      _ ≤ 4 * (4 * G'.length) := Nat.mul_le_mul_left 4 hG'_card
      _ = 16 * G'.length := by omega
      _ ≤ 16 * (M * C.length) := Nat.mul_le_mul_left 16 hr_card
      _ = 16 * M * C.length := (Nat.mul_assoc 16 M C.length).symm
  have hM_le : 16 * M ≤ 1024 * C_crc * syndromeB n l t := by
    dsimp only [M]
    calc 16 * (C_crc * Q) ≤ 16 * (C_crc * (64 * syndromeB n l t)) :=
          Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left C_crc hQ_le)
      _ = 1024 * C_crc * syndromeB n l t := by
          rw [← Nat.mul_assoc C_crc 64, Nat.mul_comm C_crc 64, Nat.mul_assoc 64,
            ← Nat.mul_assoc 16 64, ← Nat.mul_assoc]
  calc q ^ n ≤ 9 * q ^ n := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ 16 * M * C.length := h16
    _ ≤ 1024 * C_crc * syndromeB n l t * C.length := Nat.mul_le_mul_right C.length hM_le

/-! ## Section 6: Main Theorem -/

theorem lread_t_deletion_first_order_optimal
    (q l t : Nat) (hq : 2 ≤ q) (hl : 5 ≤ l)
    (ht_lo : l < 2 * t) (ht_hi : t + 2 ≤ l)
    (u v : Word q) (hu : u.length = l) (hv : v.length = l) :
    ∃ C : Nat → List (Word q),
      (∀ n : Nat, IsLReadTDelCode q l t n u v (C n)) ∧
      (∀ k : Nat, 1 ≤ k →
        ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
          q ^ (n * k) ≤ (C n).length ^ k * n ^ (t * k + 1)) := by
  rcases exists_lread_code_large_n q l t hq hl ht_lo ht_hi with ⟨N_base, hN_base⟩
  let C_crc := (5 * l + 1) * (64 * q ^ (5 * l))
  let C : Nat → List (Word q) := fun n =>
    if h : N_base ≤ n then
      Classical.choose (hN_base n h u v hu hv)
    else
      []
  refine ⟨C, ?_, ?_⟩
  · intro n
    dsimp only [C]
    split
    · rename_i h
      exact (Classical.choose_spec (hN_base n h u v hu hv)).1
    · exact isLReadTDelCode_nil q l t n u v
  · intro k hk
    let K := (1024 * C_crc * 48 ^ t) ^ k
    let d := (t + 4) * k
    rcases exists_polylog_le d K with ⟨N_poly, hN_poly⟩
    refine ⟨max (max N_base (2 * l + 2)) N_poly, fun n hn => ?_⟩
    have hn_base : N_base ≤ n :=
      Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
    have hn_l : 2 * l + 2 ≤ n :=
      Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
    have hn_poly : N_poly ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hcard : q ^ n ≤ 1024 * C_crc * syndromeB n l t * (C n).length := by
      have hspec := (Classical.choose_spec (hN_base n hn_base u v hu hv)).2
      dsimp only [C]
      rw [dite_eq_left hn_base]
      exact hspec
    have hnth : nthPrime (n + 2 * l) ≤ 48 * n * (Nat.log2 n + 1) := by
      have h1 := nthPrime_le (n + 2 * l)
      have h2 : n + 2 * l + 2 ≤ 2 * n := by omega
      have hlog_2n : Nat.log2 (2 * n) ≤ Nat.log2 n + 1 := by
        apply log2_le_of_lt_two_pow
        have hlt : n < 2 ^ (Nat.log2 n + 1) :=
          (Nat.log2_lt (by omega : n ≠ 0)).mp (Nat.lt_succ_self _)
        rw [Nat.pow_succ]
        omega
      have h3 : Nat.log2 (n + 2 * l + 2) + 2 ≤ 3 * (Nat.log2 n + 1) := by
        have hm := log2_mono h2
        omega
      calc nthPrime (n + 2 * l)
          ≤ 8 * (n + 2 * l + 2) * (Nat.log2 (n + 2 * l + 2) + 2) := h1
        _ ≤ 8 * (2 * n) * (3 * (Nat.log2 n + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 8 h2) h3
        _ = 48 * n * (Nat.log2 n + 1) := by
            have h48 : 48 = 8 * 2 * 3 := rfl
            rw [h48]; ac_rfl
    have hB_le : syndromeB n l t ≤ 48 ^ t * n ^ t * (Nat.log2 n + 1) ^ (t + 4) := by
      unfold syndromeB
      calc (nthPrime (n + 2 * l)) ^ t * (Nat.log2 n + 1) ^ 4
          ≤ (48 * n * (Nat.log2 n + 1)) ^ t * (Nat.log2 n + 1) ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hnth t)
        _ = (48 ^ t * n ^ t * (Nat.log2 n + 1) ^ t) * (Nat.log2 n + 1) ^ 4 := by
            rw [Nat.mul_pow, Nat.mul_pow]
        _ = 48 ^ t * n ^ t * ((Nat.log2 n + 1) ^ t * (Nat.log2 n + 1) ^ 4) :=
            Nat.mul_assoc _ _ _
        _ = 48 ^ t * n ^ t * (Nat.log2 n + 1) ^ (t + 4) := by
            rw [← Nat.pow_add]
    have hfactor : 1024 * C_crc * syndromeB n l t ≤
        (1024 * C_crc * 48 ^ t) * n ^ t * (Nat.log2 n + 1) ^ (t + 4) := by
      calc 1024 * C_crc * syndromeB n l t
          ≤ 1024 * C_crc * (48 ^ t * n ^ t * (Nat.log2 n + 1) ^ (t + 4)) :=
            Nat.mul_le_mul_left _ hB_le
        _ = (1024 * C_crc * 48 ^ t) * n ^ t * (Nat.log2 n + 1) ^ (t + 4) := by
            rw [← Nat.mul_assoc (1024 * C_crc), ← Nat.mul_assoc (1024 * C_crc)]
    have hpow_k : q ^ (n * k) ≤
        ((1024 * C_crc * 48 ^ t) * n ^ t * (Nat.log2 n + 1) ^ (t + 4)) ^ k * (C n).length ^ k := by
      rw [Nat.pow_mul]
      calc (q ^ n) ^ k ≤ (1024 * C_crc * syndromeB n l t * (C n).length) ^ k :=
            Nat.pow_le_pow_left hcard k
        _ = (1024 * C_crc * syndromeB n l t) ^ k * (C n).length ^ k := Nat.mul_pow _ _ k
        _ ≤ ((1024 * C_crc * 48 ^ t) * n ^ t * (Nat.log2 n + 1) ^ (t + 4)) ^ k * (C n).length ^ k :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hfactor k)
    have hpoly : K * (Nat.log2 n + 1) ^ d ≤ n := hN_poly n hn_poly
    have hcoeff_k : ((1024 * C_crc * 48 ^ t) * n ^ t * (Nat.log2 n + 1) ^ (t + 4)) ^ k ≤
        n ^ (t * k + 1) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      calc K * n ^ (t * k) * (Nat.log2 n + 1) ^ d
          = n ^ (t * k) * (K * (Nat.log2 n + 1) ^ d) := by
              rw [Nat.mul_comm K (n ^ (t * k)), Nat.mul_assoc]
        _ ≤ n ^ (t * k) * n := Nat.mul_le_mul_left _ hpoly
        _ = n ^ (t * k + 1) := (Nat.pow_succ n (t * k)).symm
    calc q ^ (n * k)
        ≤ ((1024 * C_crc * 48 ^ t) * n ^ t * (Nat.log2 n + 1) ^ (t + 4)) ^ k * (C n).length ^ k := hpow_k
      _ ≤ n ^ (t * k + 1) * (C n).length ^ k := Nat.mul_le_mul_right _ hcoeff_k
      _ = (C n).length ^ k * n ^ (t * k + 1) := Nat.mul_comm _ _

end LRead

theorem lread_t_deletion_first_order_optimal
    (q l t : Nat) (hq : 2 ≤ q) (hl : 5 ≤ l)
    (ht_lo : l < 2 * t) (ht_hi : t + 2 ≤ l)
    (u v : Word q) (hu : u.length = l) (hv : v.length = l) :
    ∃ C : Nat → List (Word q),
      (∀ n : Nat, IsLReadTDelCode q l t n u v (C n)) ∧
      (∀ k : Nat, 1 ≤ k →
        ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
          q ^ (n * k) ≤ (C n).length ^ k * n ^ (t * k + 1)) :=
  LRead.lread_t_deletion_first_order_optimal q l t hq hl ht_lo ht_hi u v hu hv
