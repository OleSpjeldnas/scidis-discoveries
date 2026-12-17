import MRGridH2Square.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.Nodup

/-!
# Characteristic-2 Gabidulin Reduction for `MR(n, n, 1, 1, 2)`

We prove that over any field `F` of characteristic `2`, if `γ : Fin n × Fin n → F`
is non-vanishing on every simple cycle and on every union of two edge-disjoint
simple cycles sharing at most one vertex (`GoodLabeling`), then the two global
parity-check rows `g 0 e = γ e`, `g 1 e = (γ e)^2` yield a maximally recoverable
`MR(n, n, 1, 1, 2)` grid code (`IsMRGridCode n 2 F g`).
-/

namespace MrGridH2

/-- Undirected adjacency of two vertices in the bipartite subgraph `E ⊆ K_{n,n}`. -/
def adj {n : ℕ} (E : Finset (BipartiteEdge n)) (u v : BipartiteVertex n) : Prop :=
  ∃ e ∈ E, (u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1)

lemma adj_symm {n : ℕ} {E : Finset (BipartiteEdge n)} {u v : BipartiteVertex n}
    (h : adj E u v) : adj E v u := by
  rcases h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

lemma adj_ne {n : ℕ} {E : Finset (BipartiteEdge n)} {u v : BipartiteVertex n}
    (h : adj E u v) : u ≠ v := by
  rcases h with ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp

lemma adj_opposite_side {n : ℕ} {E : Finset (BipartiteEdge n)} {u v : BipartiteVertex n}
    (h : adj E u v) : (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
  rcases h with ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp

lemma exists_other_neighbor {n : ℕ} {E : Finset (BipartiteEdge n)}
    {u v : BipartiteVertex n} (hdeg : 2 ≤ deg E u) :
    ∃ w, w ≠ v ∧ adj E u w := by
  unfold deg at hdeg
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (E.filter (fun e => incident u e)).card)
  rw [Finset.mem_filter] at he₁ he₂
  cases u with
  | inl r =>
    have hr1 : e₁.1 = r := by rcases he₁.2 with h | h; exact (Sum.inl.inj h).symm; cases h
    have hr2 : e₂.1 = r := by rcases he₂.2 with h | h; exact (Sum.inl.inj h).symm; cases h
    have hcne : e₁.2 ≠ e₂.2 := by
      intro hc; apply hne; exact Prod.ext (by rw [hr1, hr2]) hc
    by_cases hv : Sum.inr e₁.2 = v
    · refine ⟨Sum.inr e₂.2, ?_, e₂, he₂.1, Or.inl ⟨by rw [hr2], rfl⟩⟩
      intro h2; rw [← hv] at h2; exact hcne (Sum.inr.inj h2).symm
    · exact ⟨Sum.inr e₁.2, hv, e₁, he₁.1, Or.inl ⟨by rw [hr1], rfl⟩⟩
  | inr c =>
    have hc1 : e₁.2 = c := by rcases he₁.2 with h | h; cases h; exact (Sum.inr.inj h).symm
    have hc2 : e₂.2 = c := by rcases he₂.2 with h | h; cases h; exact (Sum.inr.inj h).symm
    have hrne : e₁.1 ≠ e₂.1 := by
      intro hr; apply hne; exact Prod.ext hr (by rw [hc1, hc2])
    by_cases hv : Sum.inl e₁.1 = v
    · refine ⟨Sum.inl e₂.1, ?_, e₂, he₂.1, Or.inr ⟨by rw [hc2], rfl⟩⟩
      intro h2; rw [← hv] at h2; exact hrne (Sum.inl.inj h2).symm
    · exact ⟨Sum.inl e₁.1, hv, e₁, he₁.1, Or.inr ⟨by rw [hc1], rfl⟩⟩

/-- A simple (vertex-disjoint) path in `E` of length `≥ 2`. -/
def IsSimplePath {n : ℕ} (E : Finset (BipartiteEdge n)) (L : List (BipartiteVertex n)) : Prop :=
  L.Nodup ∧ 2 ≤ L.length ∧
  ∀ i : ℕ, (hi : i + 1 < L.length) → adj E L[i] L[i + 1]

lemma isSimplePath_length_le {n : ℕ} {E : Finset (BipartiteEdge n)} {L : List (BipartiteVertex n)}
    (hL : IsSimplePath E L) : L.length ≤ Fintype.card (BipartiteVertex n) := by
  have h1 := hL.1.length_le_card
  simpa using h1

/-- Parity of `isLeft` alternates along any simple path in `K_{n,n}`. -/
lemma isSimplePath_isLeft_parity {n : ℕ} {E : Finset (BipartiteEdge n)}
    {L : List (BipartiteVertex n)} (hL : IsSimplePath E L) :
    ∀ i : ℕ, (hi : i < L.length) →
      L[i].isLeft = if i % 2 = 0 then L[0]'(by have := hL.2.1; omega) |>.isLeft
                    else !(L[0]'(by have := hL.2.1; omega) |>.isLeft) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hadj := hL.2.2 k hk
    have hprev := ih (by omega)
    have hopp := adj_opposite_side hadj
    by_cases hk2 : k % 2 = 0
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp only [hk2, ↓reduceIte] at hprev
      simp only [hk1, one_ne_zero, ↓reduceIte]
      rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hprev
        have hfl : L[k + 1].isLeft = false := by cases h : L[k + 1] <;> simp_all
        rw [hfl, ← hprev]; rfl
      · have hfl : L[k].isLeft = false := by cases h : L[k] <;> simp_all
        rw [hfl] at hprev
        rw [h2, ← hprev]; rfl
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk2, ↓reduceIte] at hprev
      simp only [hk1, ↓reduceIte]
      rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hprev
        have hfl : L[k + 1].isLeft = false := by cases h : L[k + 1] <;> simp_all
        rw [hfl]
        cases h0 : (L[0]'(by have := hL.2.1; omega)).isLeft <;> simp [h0] at hprev ⊢
      · have hfl : L[k].isLeft = false := by cases h : L[k] <;> simp_all
        rw [hfl] at hprev
        rw [h2]
        cases h0 : (L[0]'(by have := hL.2.1; omega)).isLeft <;> simp [h0] at hprev ⊢

/-- Extract a `SimpleCycle n` from a closed simple path `C` of even length `2 * k ≥ 4`
whose `0`-th vertex is a row vertex `Sum.inl _`. -/
lemma simpleCycle_of_closed_list {n : ℕ} {E : Finset (BipartiteEdge n)}
    (L : List (BipartiteVertex n)) (hNodup : L.Nodup)
    (k : ℕ) (hk : 2 ≤ k) (hlen : L.length = 2 * k)
    (h0 : (L[0]'(by omega)).isLeft = true)
    (hstep : ∀ i : ℕ, (hi : i + 1 < L.length) → adj E L[i] L[i + 1])
    (hwrap : adj E (L[L.length - 1]'(by omega)) (L[0]'(by omega))) :
    ∃ C : SimpleCycle n, C.edges ⊆ E := by
  have hpath : IsSimplePath E L := ⟨hNodup, by omega, hstep⟩
  have hleft : ∀ i : ℕ, (hi : i < L.length) → L[i].isLeft = (i % 2 == 0) := by
    intro i hi
    rw [isSimplePath_isLeft_parity hpath i hi, h0]
    by_cases h : i % 2 = 0 <;> simp [h]
  -- Extract row at `2 * i` and col at `2 * i + 1`
  let getRow (i : Fin k) : Fin n :=
    match h : L[2 * i.val]'(by omega) with
    | Sum.inl r => r
    | Sum.inr _ =>
      False.elim (by
        have := hleft (2 * i.val) (by omega)
        rw [h] at this; simp at this)
  let getCol (i : Fin k) : Fin n :=
    match h : L[2 * i.val + 1]'(by omega) with
    | Sum.inr c => c
    | Sum.inl _ =>
      False.elim (by
        have := hleft (2 * i.val + 1) (by omega)
        rw [h] at this
        have hmod : (2 * i.val + 1) % 2 = 1 := by omega
        simp [hmod] at this)
  have hL_even : ∀ i : Fin k, L[2 * i.val]'(by omega) = Sum.inl (getRow i) := by
    intro i; dsimp only [getRow]
    split
    · assumption
    · rename_i h; exfalso; have := hleft (2 * i.val) (by omega); rw [h] at this; simp at this
  have hL_odd : ∀ i : Fin k, L[2 * i.val + 1]'(by omega) = Sum.inr (getCol i) := by
    intro i; dsimp only [getCol]
    split
    · assumption
    · rename_i h; exfalso; have := hleft (2 * i.val + 1) (by omega); rw [h] at this
      have hmod : (2 * i.val + 1) % 2 = 1 := by omega
      simp [hmod] at this
  have hrows_inj : Function.Injective getRow := by
    intro i j hij
    have heq : L[2 * i.val]'(by omega) = L[2 * j.val]'(by omega) := by
      rw [hL_even i, hL_even j, hij]
    have hidx := (List.Nodup.getElem_inj_iff hNodup).mp heq
    ext; omega
  have hcols_inj : Function.Injective getCol := by
    intro i j hij
    have heq : L[2 * i.val + 1]'(by omega) = L[2 * j.val + 1]'(by omega) := by
      rw [hL_odd i, hL_odd j, hij]
    have hidx := (List.Nodup.getElem_inj_iff hNodup).mp heq
    ext; omega
  let C : SimpleCycle n := ⟨k, hk, getRow, getCol, hrows_inj, hcols_inj⟩
  refine ⟨C, ?_⟩
  intro e he
  rw [SimpleCycle.mem_edges_iff] at he
  rcases he with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hi_lt : i.val < k := i.isLt
    have hadj := hstep (2 * i.val) (by omega)
    rw [hL_even i, hL_odd i] at hadj
    rcases hadj with ⟨e', he', ⟨h1, h2⟩ | ⟨h1, _⟩⟩
    · have : e' = (getRow i, getCol i) := Prod.ext (Sum.inl.inj h1).symm (Sum.inr.inj h2).symm
      rwa [← this]
    · cases h1
  · by_cases hlast : i.val + 1 < k
    · have hnext : C.nextIdx i = ⟨i.val + 1, hlast⟩ := by
        ext; simp [C, SimpleCycle.nextIdx, Nat.mod_eq_of_lt hlast]
      rw [hnext]
      have hadj := hstep (2 * i.val + 1) (by omega)
      have hidx2 : 2 * i.val + 1 + 1 = 2 * (i.val + 1) := by omega
      have hodd := hL_odd i
      have heven := hL_even ⟨i.val + 1, hlast⟩
      simp only [hidx2] at hadj
      rw [hodd, heven] at hadj
      rcases hadj with ⟨e', he', ⟨h1, _⟩ | ⟨h1, h2⟩⟩
      · cases h1
      · have : e' = (getRow ⟨i.val + 1, hlast⟩, getCol i) :=
          Prod.ext (Sum.inl.inj h2).symm (Sum.inr.inj h1).symm
        rwa [← this]
    · have hi_lt : i.val < k := i.isLt
      have hi_eq : i.val + 1 = k := by omega
      have hnext : C.nextIdx i = ⟨0, by omega⟩ := by
        ext; simp [C, SimpleCycle.nextIdx, hi_eq]
      rw [hnext]
      have hidx_last : L.length - 1 = 2 * i.val + 1 := by omega
      have hodd := hL_odd i
      have heven := hL_even ⟨0, by omega⟩
      have hadj : adj E (L[2 * i.val + 1]'(by omega)) (L[0]'(by omega)) := by
        simpa [hidx_last] using hwrap
      rw [hodd] at hadj
      simp only [Nat.mul_zero] at heven
      rw [heven] at hadj
      rcases hadj with ⟨e', he', ⟨h1, _⟩ | ⟨h1, h2⟩⟩
      · cases h1
      · have : e' = (getRow ⟨0, by omega⟩, getCol i) :=
          Prod.ext (Sum.inl.inj h2).symm (Sum.inr.inj h1).symm
        rwa [← this]

/-- If `E` is nonempty and every incident vertex has degree `≥ 2`, then `E` contains a
simple cycle. -/
lemma exists_cycle_of_min_deg_ge_two {n : ℕ} {E : Finset (BipartiteEdge n)}
    (hne : E.Nonempty) (hdeg : ∀ v, 0 < deg E v → 2 ≤ deg E v) :
    ∃ C : SimpleCycle n, C.edges ⊆ E := by
  classical
  -- There exists a simple path of length ≥ 2
  obtain ⟨e₀, he₀⟩ := hne
  have hex_len : ∃ m, ∃ L : List (BipartiteVertex n), IsSimplePath E L ∧ L.length = m := by
    refine ⟨2, [Sum.inl e₀.1, Sum.inr e₀.2], ?_, rfl⟩
    refine ⟨by simp, le_rfl, ?_⟩
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact ⟨e₀, he₀, Or.inl ⟨rfl, rfl⟩⟩
  have hbdd : ∀ m, (∃ L, IsSimplePath E L ∧ L.length = m) → m ≤ Fintype.card (BipartiteVertex n) := by
    rintro m ⟨L, hL, rfl⟩
    exact isSimplePath_length_le hL
  -- Take maximum possible length `M` of a simple path in `E`
  let S : Finset ℕ := (Finset.range (Fintype.card (BipartiteVertex n) + 1)).filter
    (fun m => ∃ L : List (BipartiteVertex n), IsSimplePath E L ∧ L.length = m)
  have hS_ne : S.Nonempty := by
    rcases hex_len with ⟨m, L, hL, rfl⟩
    exact ⟨L.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (isSimplePath_length_le hL)), ⟨L, hL, rfl⟩⟩⟩
  let M := S.max' hS_ne
  have hM_mem : M ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨L, hL, hLM⟩ := (Finset.mem_filter.mp hM_mem).2
  have hLlen : 2 ≤ L.length := hL.2.1
  let v_last := L[L.length - 1]'(by omega)
  let v_prev := L[L.length - 2]'(by omega)
  have hadj_last : adj E v_prev v_last := by
    have := hL.2.2 (L.length - 2) (by omega)
    simpa [v_prev, v_last, show L.length - 2 + 1 = L.length - 1 by omega] using this
  have hpos_last : 0 < deg E v_last := by
    rcases adj_symm hadj_last with ⟨e, he, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, Or.inl h1⟩⟩
    · exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, Or.inr h1⟩⟩
  obtain ⟨w, hw_ne, hadj_w⟩ := exists_other_neighbor (v := v_prev) (hdeg v_last hpos_last)
  -- `w` must already belong to `L`, otherwise `L ++ [w]` is a longer simple path
  have hw_mem : w ∈ L := by
    by_contra hnot
    let L' := L ++ [w]
    have hL' : IsSimplePath E L' := by
      refine ⟨?_, by simp [L']; omega, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hL.1, List.nodup_singleton w, fun x hx y hy heq => by
          rw [List.mem_singleton] at hy; subst hy; subst heq; exact hnot hx⟩
      · intro i hi
        simp only [L', List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < L.length
        · have hi1 : i < L.length := by omega
          simpa [L', List.getElem_append_left hi1, List.getElem_append_left hlt] using hL.2.2 i hlt
        · have heq : i = L.length - 1 := by omega
          subst heq
          have hi1 : L.length - 1 < L.length := by omega
          have hi2 : L.length - 1 + 1 = L.length := by omega
          simp only [L', List.getElem_append_left hi1, hi2, List.getElem_append_right le_rfl,
            Nat.sub_self, List.getElem_singleton]
          exact hadj_w
    have hM1_mem : L'.length ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (isSimplePath_length_le hL')), ⟨L', hL', rfl⟩⟩
    have hle : L'.length ≤ M := Finset.le_max' S _ hM1_mem
    simp [L', hLM] at hle
  -- Find index `j` where `L[j] = w`
  obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hw_mem
  have hj_lt2 : j + 2 < L.length := by
    have hj_ne_last : j ≠ L.length - 1 := by
      intro h; subst h; exact adj_ne hadj_w hj_eq
    have hj_ne_prev : j ≠ L.length - 2 := by
      intro h; subst h; exact hw_ne hj_eq.symm
    omega
  -- Take slice `S_cyc = L.drop j`
  let C_list := L.drop j
  have hC_len : C_list.length = L.length - j := List.length_drop
  have hC_nodup : C_list.Nodup := hL.1.drop
  have hC_step : ∀ i : ℕ, (hi : i + 1 < C_list.length) → adj E C_list[i] C_list[i + 1] := by
    intro i hi
    simp only [C_list, List.getElem_drop]
    have := hL.2.2 (j + i) (by omega)
    simpa [Nat.add_assoc] using this
  have hC_wrap : adj E (C_list[C_list.length - 1]'(by omega)) (C_list[0]'(by omega)) := by
    simp only [C_list, List.getElem_drop, Nat.add_zero]
    have hidx : j + (L.length - j - 1) = L.length - 1 := by omega
    simpa [hC_len, hidx, hj_eq] using hadj_w
  -- `C_list` has even length `≥ 4` because `v_last` and `w` are adjacent (opposite sides)
  have hC_even : C_list.length % 2 = 0 := by
    have hpar_last := isSimplePath_isLeft_parity hL (L.length - 1) (by omega)
    have hpar_j := isSimplePath_isLeft_parity hL j hj_lt
    have hopp := adj_opposite_side hadj_w
    rw [← hj_eq] at hopp
    have hright_imp : ∀ x : BipartiteVertex n, x.isRight = true → x.isLeft = false := by
      rintro (_ | _) h <;> simp at h ⊢
    have hne_side : v_last.isLeft ≠ (L[j]'hj_lt).isLeft := by
      rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, hright_imp _ h2]; decide
      · rw [h2, hright_imp _ h1]; decide
    change (L[L.length - 1]'(by omega)).isLeft ≠ (L[j]'hj_lt).isLeft at hne_side
    rw [hpar_last, hpar_j] at hne_side
    by_cases h1 : (L.length - 1) % 2 = 0 <;> by_cases h2 : j % 2 = 0 <;> simp [h1, h2] at hne_side
    · omega
    · omega
  have hC_ge4 : 4 ≤ C_list.length := by omega
  let k := C_list.length / 2
  have hk : 2 ≤ k := by omega
  have hlen_2k : C_list.length = 2 * k := by omega
  -- If `C_list[0]` is a row vertex, apply `simpleCycle_of_closed_list` directly;
  -- otherwise rotate by 1 so the 0-th vertex is a row vertex.
  by_cases h0 : (C_list[0]'(by omega)).isLeft = true
  · exact simpleCycle_of_closed_list C_list hC_nodup k hk hlen_2k h0 hC_step hC_wrap
  · let R_list := C_list.tail ++ [C_list[0]'(by omega)]
    have hR_len : R_list.length = 2 * k := by
      simp [R_list, hlen_2k]; omega
    have hR_nodup : R_list.Nodup := by
      cases hC : C_list with
      | nil => simp [hC] at hC_ge4
      | cons hd tl =>
        rw [hC] at hC_nodup
        rcases List.nodup_cons.mp hC_nodup with ⟨hnot, htl⟩
        simp only [R_list, hC, List.tail_cons, List.getElem_cons_zero]
        rw [List.nodup_append]
        exact ⟨htl, List.nodup_singleton hd, fun x hx y hy heq => by
          rw [List.mem_singleton] at hy; subst hy; subst heq; exact hnot hx⟩
    have hR_get : ∀ i : ℕ, (hi : i < R_list.length) →
        R_list[i] = if h : i + 1 < C_list.length then C_list[i + 1] else C_list[0]'(by omega) := by
      intro i hi
      by_cases hlt : i + 1 < C_list.length
      · have hi_tail : i < C_list.tail.length := by simp; omega
        rw [dif_pos hlt]
        simp only [R_list, List.getElem_append_left hi_tail, List.getElem_tail]
      · have hi_ge : C_list.tail.length ≤ i := by simp; omega
        rw [dif_neg hlt]
        simp only [R_list, List.getElem_append_right hi_ge, List.getElem_singleton]
    have hR0 : (R_list[0]'(by omega)).isLeft = true := by
      rw [hR_get 0 (by omega), dif_pos (by omega)]
      have hadj0 := hC_step 0 (by omega)
      rcases adj_opposite_side hadj0 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 h0
      · exact h2
    have hR_step : ∀ i : ℕ, (hi : i + 1 < R_list.length) → adj E R_list[i] R_list[i + 1] := by
      intro i hi
      rw [hR_get i (by omega), hR_get (i + 1) hi]
      rw [dif_pos (by omega)]
      by_cases hlt : i + 1 + 1 < C_list.length
      · rw [dif_pos hlt]
        exact hC_step (i + 1) hlt
      · rw [dif_neg hlt]
        have heq : i + 1 = C_list.length - 1 := by omega
        simpa [heq] using hC_wrap
    have hR_wrap : adj E (R_list[R_list.length - 1]'(by omega)) (R_list[0]'(by omega)) := by
      rw [hR_get (R_list.length - 1) (by omega), dif_neg (by omega)]
      rw [hR_get 0 (by omega), dif_pos (by omega)]
      exact hC_step 0 (by omega)
    exact simpleCycle_of_closed_list R_list hR_nodup k hk hR_len hR0 hR_step hR_wrap

/-- Key graph-theoretic primitive: an acyclic subgraph `E` with all even degrees must be empty. -/
lemma even_deg_of_acyclic_eq_empty {n : ℕ} {E : Finset (BipartiteEdge n)}
    (hacyc : Acyclic E) (heven : ∀ v, Even (deg E v)) : E = ∅ := by
  by_contra hne
  have hne' : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have hdeg2 : ∀ v, 0 < deg E v → 2 ≤ deg E v := by
    intro v hpos
    obtain ⟨m, hm⟩ := heven v
    omega
  exact hacyc (exists_cycle_of_min_deg_ge_two hne' hdeg2)

/-- Any row- and column-balanced vector supported on an acyclic edge set is identically zero. -/
lemma balanced_of_acyclic_eq_zero {n : ℕ} {F : Type*} [AddCommGroup F]
    {E : Finset (BipartiteEdge n)} (hacyc : Acyclic E)
    {w : BipartiteEdge n → F} (hsupp : ∀ e, e ∉ E → w e = 0)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, w (i, j) = 0)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, w (i, j) = 0) :
    ∀ e, w e = 0 := by
  classical
  let S : Finset (BipartiteEdge n) := Finset.univ.filter (fun e => w e ≠ 0)
  have hSE : S ⊆ E := by
    intro e he
    by_contra hnot
    exact (Finset.mem_filter.mp he).2 (hsupp e hnot)
  have hS_acyc : Acyclic S := acyclic_mono hSE hacyc
  suffices hS_empty : S = ∅ by
    intro e
    by_contra hne
    have : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩
    rw [hS_empty] at this
    exact Finset.notMem_empty e this
  by_contra hne
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have hnot_deg2 : ¬ ∀ v, 0 < deg S v → 2 ≤ deg S v :=
    fun h => hS_acyc (exists_cycle_of_min_deg_ge_two hS_ne h)
  push_neg at hnot_deg2
  obtain ⟨v, hpos, hlt2⟩ := hnot_deg2
  have hdeg1 : deg S v = 1 := by omega
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hdeg1
  have he₀_mem : e₀ ∈ S.filter (fun e => incident v e) := by rw [he₀]; exact Finset.mem_singleton_self e₀
  have he₀_S : e₀ ∈ S := (Finset.mem_filter.mp he₀_mem).1
  have hw_ne : w e₀ ≠ 0 := (Finset.mem_filter.mp he₀_S).2
  cases v with
  | inl r =>
    have hr : e₀.1 = r := by
      rcases (Finset.mem_filter.mp he₀_mem).2 with h | h
      · exact (Sum.inl.inj h).symm
      · cases h
    have hzero := hrow r
    rw [Finset.sum_eq_single e₀.2] at hzero
    · rw [← hr] at hzero; exact hw_ne hzero
    · intro j _ hj
      by_contra hne'
      have hmem : (r, j) ∈ S.filter (fun e => incident (Sum.inl r) e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩, Or.inl rfl⟩
      rw [he₀, Finset.mem_singleton] at hmem
      exact hj (congrArg Prod.snd hmem)
    · intro h; exact absurd (Finset.mem_univ _) h
  | inr c =>
    have hc : e₀.2 = c := by
      rcases (Finset.mem_filter.mp he₀_mem).2 with h | h
      · cases h
      · exact (Sum.inr.inj h).symm
    have hzero := hcol c
    rw [Finset.sum_eq_single e₀.1] at hzero
    · rw [← hc] at hzero; exact hw_ne hzero
    · intro i _ hi
      by_contra hne'
      have hmem : (i, c) ∈ S.filter (fun e => incident (Sum.inr c) e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩, Or.inr rfl⟩
      rw [he₀, Finset.mem_singleton] at hmem
      exact hi (congrArg Prod.fst hmem)
    · intro h; exact absurd (Finset.mem_univ _) h

/-- In characteristic 2, the indicator of a simple cycle `C` scaled by `α` satisfies
all row and column parity checks. -/
lemma cycle_indicator_row_sum {n : ℕ} {F : Type*} [Ring F] [CharP F 2]
    (C : SimpleCycle n) (α : F) (r : Fin n) :
    ∑ j : Fin n, (if (r, j) ∈ C.edges then α else 0) = 0 := by
  have hfilt : (Finset.univ.filter (fun j : Fin n => (r, j) ∈ C.edges)).card = deg C.edges (Sum.inl r) := by
    unfold deg
    refine Finset.card_bij (fun j _ => (r, j)) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, Or.inl rfl⟩
    · intro j₁ _ j₂ _ h; exact congrArg Prod.snd h
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heC, hinc⟩
      have hr : e.1 = r := by rcases hinc with h | h; exact (Sum.inl.inj h).symm; cases h
      exact ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hr]⟩, Prod.ext hr.symm rfl⟩
  rw [← Finset.sum_filter, Finset.sum_const, hfilt, C.deg_row r]
  split_ifs
  · simp [two_mul, CharTwo.add_self_eq_zero]
  · simp

lemma cycle_indicator_col_sum {n : ℕ} {F : Type*} [Ring F] [CharP F 2]
    (C : SimpleCycle n) (α : F) (c : Fin n) :
    ∑ i : Fin n, (if (i, c) ∈ C.edges then α else 0) = 0 := by
  have hfilt : (Finset.univ.filter (fun i : Fin n => (i, c) ∈ C.edges)).card = deg C.edges (Sum.inr c) := by
    unfold deg
    refine Finset.card_bij (fun i _ => (i, c)) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, Or.inr rfl⟩
    · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heC, hinc⟩
      have hc : e.2 = c := by rcases hinc with h | h; cases h; exact (Sum.inr.inj h).symm
      exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hc]⟩, Prod.ext rfl hc.symm⟩
  rw [← Finset.sum_filter, Finset.sum_const, hfilt, C.deg_col c]
  split_ifs
  · simp [two_mul, CharTwo.add_self_eq_zero]
  · simp

/-- A labeling `γ : Fin n × Fin n → A` is `GoodLabeling` iff it is non-vanishing on every
simple cycle and on every union of two edge-disjoint simple cycles sharing at most one vertex. -/
def GoodLabeling (n : ℕ) (A : Type*) [AddCommMonoid A] (γ : BipartiteEdge n → A) : Prop :=
  (∀ C : SimpleCycle n, ∑ e ∈ C.edges, γ e ≠ 0) ∧
  (∀ C₁ C₂ : SimpleCycle n,
    Disjoint C₁.edges C₂.edges →
    (C₁.vertices ∩ C₂.vertices).card ≤ 1 →
    (∑ e ∈ C₁.edges, γ e) + (∑ e ∈ C₂.edges, γ e) ≠ 0)

/-- Sum over `symmDiff` in characteristic 2 equals the sum of the two sums. -/
lemma sum_symmDiff_charTwo {α : Type*} [DecidableEq α] {F : Type*} [Ring F] [CharP F 2]
    (s t : Finset α) (f : α → F) :
    ∑ x ∈ symmDiff s t, f x = (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h1 : ∑ x ∈ s, f x = (∑ x ∈ s \ t, f x) + (∑ x ∈ s ∩ t, f x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]
  have h2 : ∑ x ∈ t, f x = (∑ x ∈ t \ s, f x) + (∑ x ∈ s ∩ t, f x) := by
    rw [Finset.inter_comm]
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter t s), Finset.sdiff_union_inter]
  rw [symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff, h1, h2]
  have hself : (∑ x ∈ s ∩ t, f x) + (∑ x ∈ s ∩ t, f x) = 0 := CharTwo.add_self_eq_zero _
  calc (∑ x ∈ s \ t, f x) + (∑ x ∈ t \ s, f x)
      = (∑ x ∈ s \ t, f x) + (∑ x ∈ t \ s, f x) + ((∑ x ∈ s ∩ t, f x) + (∑ x ∈ s ∩ t, f x)) := by
          rw [hself, add_zero]
    _ = ((∑ x ∈ s \ t, f x) + (∑ x ∈ s ∩ t, f x)) + ((∑ x ∈ t \ s, f x) + (∑ x ∈ s ∩ t, f x)) := by
          abel

/-- Frobenius linearity for finite sums in a commutative ring of characteristic 2. -/
lemma sum_sq_charTwo {α : Type*} {F : Type*} [CommRing F] [CharP F 2]
    (s : Finset α) (f : α → F) :
    ∑ x ∈ s, (f x) ^ 2 = (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, CharTwo.add_sq]

/-- Main algebraic reduction: over any field `F` of characteristic `2`, a `GoodLabeling` `γ`
gives an `MR(n, n, 1, 1, 2)` grid code via the two Gabidulin global parity-check rows
`g 0 e = γ e` and `g 1 e = (γ e)^2`. -/
theorem goodLabeling_implies_isMRGridCode {n : ℕ} {F : Type*} [Field F] [CharP F 2]
    {γ : BipartiteEdge n → F} (hγ : GoodLabeling n F γ) :
    IsMRGridCode n 2 F (fun t e => if t = 0 then γ e else (γ e) ^ 2) := by
  classical
  intro E hRec w hsupp hcw
  rcases hRec with ⟨E', hE'sub, hE'acyc, hcard⟩
  rcases hcw with ⟨hrow, hcol, hglob⟩
  have hglob0 : ∑ e : BipartiteEdge n, γ e * w e = 0 := by simpa using hglob 0
  have hglob1 : ∑ e : BipartiteEdge n, (γ e) ^ 2 * w e = 0 := by simpa using hglob 1
  let S : Finset (BipartiteEdge n) := Finset.univ.filter (fun e => w e ≠ 0)
  have hSE : S ⊆ E := fun e he => by
    by_contra hnot; exact (Finset.mem_filter.mp he).2 (hsupp e hnot)
  let FS : Finset (BipartiteEdge n) := S ∩ E'
  have hFS_acyc : Acyclic FS := acyclic_mono Finset.inter_subset_right hE'acyc
  have hdiff_le : (S \ FS).card ≤ 2 := by
    have hsub : S \ FS ⊆ E \ E' := by
      intro e he
      rw [Finset.mem_sdiff] at he ⊢
      refine ⟨hSE he.1, fun hE' => he.2 (Finset.mem_inter.mpr ⟨he.1, hE'⟩)⟩
    have h1 : (E \ E').card + E'.card = E.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hE'sub]
    have h2 : (S \ FS).card ≤ (E \ E').card := Finset.card_le_card hsub
    omega
  -- Helper for Case 1: if `S` has an acyclic subset `A ⊆ S` with `(S \ A).card ≤ 1`, then `w = 0`.
  have hCase1 : ∀ A : Finset (BipartiteEdge n), A ⊆ S → Acyclic A → (S \ A).card ≤ 1 → ∀ e, w e = 0 := by
    intro A hAS hA_acyc hle1
    by_cases h0 : (S \ A).card = 0
    · have hSA : S ⊆ A := by
        intro e he
        by_contra hnot
        have : e ∈ S \ A := Finset.mem_sdiff.mpr ⟨he, hnot⟩
        have hpos : 0 < (S \ A).card := Finset.card_pos.mpr ⟨e, this⟩
        omega
      exact balanced_of_acyclic_eq_zero hA_acyc
        (fun e he => by by_contra hne; exact he (hSA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)))
        hrow hcol
    · have h1 : (S \ A).card = 1 := by omega
      obtain ⟨e₁, he₁_eq⟩ := Finset.card_eq_one.mp h1
      have he₁_mem : e₁ ∈ S \ A := by rw [he₁_eq]; exact Finset.mem_singleton_self e₁
      have he₁_S : e₁ ∈ S := (Finset.mem_sdiff.mp he₁_mem).1
      have he₁_notA : e₁ ∉ A := (Finset.mem_sdiff.mp he₁_mem).2
      have hS_eq : S = insert e₁ A := by
        ext e; constructor
        · intro he
          by_cases hA : e ∈ A
          · exact Finset.mem_insert_of_mem hA
          · have : e ∈ S \ A := Finset.mem_sdiff.mpr ⟨he, hA⟩
            rw [he₁_eq, Finset.mem_singleton] at this; subst this; exact Finset.mem_insert_self _ _
        · intro he
          rcases Finset.mem_insert.mp he with rfl | hA
          · exact he₁_S
          · exact hAS hA
      by_cases hS_acyc : Acyclic S
      · exact balanced_of_acyclic_eq_zero hS_acyc
          (fun e he => by by_contra hne; exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
          hrow hcol
      · exfalso
        unfold Acyclic at hS_acyc; push_neg at hS_acyc
        obtain ⟨C₁, hC₁⟩ := hS_acyc
        have he₁_C₁ : e₁ ∈ C₁.edges := by
          by_contra hnot
          have hsubA : C₁.edges ⊆ A := by
            intro e he
            have := hC₁ he; rw [hS_eq, Finset.mem_insert] at this
            rcases this with rfl | hA; exact absurd he hnot; exact hA
          exact hA_acyc ⟨C₁, hsubA⟩
        let α₁ := w e₁
        have hα₁ : α₁ ≠ 0 := (Finset.mem_filter.mp he₁_S).2
        let w' : BipartiteEdge n → F := fun e => w e + (if e ∈ C₁.edges then α₁ else 0)
        have hw'_supp : ∀ e, e ∉ A → w' e = 0 := by
          intro e heA
          by_cases he1 : e = e₁
          · subst he1; simp [w', he₁_C₁, α₁, CharTwo.add_self_eq_zero]
          · have heS : e ∉ S := by rw [hS_eq, Finset.mem_insert]; push_neg; exact ⟨he1, heA⟩
            have hw0 : w e = 0 := by by_contra hne; exact heS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            have heC : e ∉ C₁.edges := fun h => heS (hC₁ h)
            simp [w', hw0, heC]
        have hw'_row : ∀ i, ∑ j, w' (i, j) = 0 := by
          intro i; simp only [w', Finset.sum_add_distrib, hrow i, cycle_indicator_row_sum, add_zero]
        have hw'_col : ∀ j, ∑ i, w' (i, j) = 0 := by
          intro j; simp only [w', Finset.sum_add_distrib, hcol j, cycle_indicator_col_sum, add_zero]
        have hw'_zero := balanced_of_acyclic_eq_zero hA_acyc hw'_supp hw'_row hw'_col
        have hw_eq : ∀ e, w e = if e ∈ C₁.edges then α₁ else 0 := by
          intro e
          have h0 := hw'_zero e
          dsimp [w'] at h0
          rw [CharTwo.add_eq_zero] at h0
          exact h0
        have hsum0 : α₁ * ∑ e ∈ C₁.edges, γ e = 0 := by
          rw [Finset.mul_sum]
          have : ∑ e ∈ C₁.edges, α₁ * γ e = ∑ e : BipartiteEdge n, γ e * w e := by
            rw [show ∑ e ∈ C₁.edges, α₁ * γ e = ∑ e : BipartiteEdge n, if e ∈ C₁.edges then α₁ * γ e else 0 by
              rw [← Finset.sum_filter]; congr 1; ext e; simp]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [hw_eq e]; split_ifs <;> ring
          rw [this, hglob0]
        rcases mul_eq_zero.mp hsum0 with h | h
        · exact hα₁ h
        · exact hγ.1 C₁ h
  -- Dispatch on `(S \ FS).card ≤ 1` vs `= 2`
  by_cases hle1 : (S \ FS).card ≤ 1
  · exact hCase1 FS Finset.inter_subset_left hFS_acyc hle1
  · have hcard2 : (S \ FS).card = 2 := by omega
    obtain ⟨e₁, e₂, he₁₂, hpair⟩ := Finset.card_eq_two.mp hcard2
    have he₁_mem : e₁ ∈ S \ FS := by rw [hpair]; simp
    have he₂_mem : e₂ ∈ S \ FS := by rw [hpair]; simp
    have he₁_S : e₁ ∈ S := (Finset.mem_sdiff.mp he₁_mem).1
    have he₂_S : e₂ ∈ S := (Finset.mem_sdiff.mp he₂_mem).1
    have he₁_notFS : e₁ ∉ FS := (Finset.mem_sdiff.mp he₁_mem).2
    have he₂_notFS : e₂ ∉ FS := (Finset.mem_sdiff.mp he₂_mem).2
    have hS_eq : S = insert e₁ (insert e₂ FS) := by
      ext e; constructor
      · intro he
        by_cases hF : e ∈ FS
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hF)
        · have : e ∈ S \ FS := Finset.mem_sdiff.mpr ⟨he, hF⟩
          rw [hpair, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · intro he
        rcases Finset.mem_insert.mp he with rfl | h
        · exact he₁_S
        · rcases Finset.mem_insert.mp h with rfl | hF
          · exact he₂_S
          · exact Finset.inter_subset_left hF
    -- If `insert e₁ FS` is acyclic, reduce to Case 1
    by_cases hA1 : Acyclic (insert e₁ FS)
    · refine hCase1 (insert e₁ FS) (Finset.insert_subset he₁_S Finset.inter_subset_left) hA1 ?_
      have hsub : S \ insert e₁ FS ⊆ {e₂} := by
        intro e he; rw [Finset.mem_sdiff, hS_eq] at he
        rcases Finset.mem_insert.mp he.1 with rfl | h
        · exact absurd (Finset.mem_insert_self _ _) he.2
        · rcases Finset.mem_insert.mp h with rfl | hF
          · exact Finset.mem_singleton_self _
          · exact absurd (Finset.mem_insert_of_mem hF) he.2
      exact (Finset.card_le_card hsub).trans (by simp)
    -- If `insert e₂ FS` is acyclic, reduce to Case 1
    by_cases hA2 : Acyclic (insert e₂ FS)
    · refine hCase1 (insert e₂ FS) (Finset.insert_subset he₂_S Finset.inter_subset_left) hA2 ?_
      have hsub : S \ insert e₂ FS ⊆ {e₁} := by
        intro e he; rw [Finset.mem_sdiff, hS_eq] at he
        rcases Finset.mem_insert.mp he.1 with rfl | h
        · exact Finset.mem_singleton_self _
        · exact absurd h he.2
      exact (Finset.card_le_card hsub).trans (by simp)
    -- Both `insert e₁ FS` and `insert e₂ FS` contain simple cycles `C₁, C₂`
    exfalso
    unfold Acyclic at hA1 hA2; push_neg at hA1 hA2
    obtain ⟨C₁, hC₁⟩ := hA1
    obtain ⟨C₂, hC₂⟩ := hA2
    have he₁_C₁ : e₁ ∈ C₁.edges := by
      by_contra hnot
      exact hFS_acyc ⟨C₁, fun e he => by
        rcases Finset.mem_insert.mp (hC₁ he) with rfl | hF
        · exact absurd he hnot
        · exact hF⟩
    have he₂_C₂ : e₂ ∈ C₂.edges := by
      by_contra hnot
      exact hFS_acyc ⟨C₂, fun e he => by
        rcases Finset.mem_insert.mp (hC₂ he) with rfl | hF
        · exact absurd he hnot
        · exact hF⟩
    have he₁_notC₂ : e₁ ∉ C₂.edges := fun h => by
      rcases Finset.mem_insert.mp (hC₂ h) with heq | hF
      · exact he₁₂ heq
      · exact he₁_notFS hF
    have he₂_notC₁ : e₂ ∉ C₁.edges := fun h => by
      rcases Finset.mem_insert.mp (hC₁ h) with heq | hF
      · exact he₁₂ heq.symm
      · exact he₂_notFS hF
    let α₁ := w e₁
    let α₂ := w e₂
    have hα₁ : α₁ ≠ 0 := (Finset.mem_filter.mp he₁_S).2
    have hα₂ : α₂ ≠ 0 := (Finset.mem_filter.mp he₂_S).2
    let w' : BipartiteEdge n → F :=
      fun e => w e + (if e ∈ C₁.edges then α₁ else 0) + (if e ∈ C₂.edges then α₂ else 0)
    have hw'_supp : ∀ e, e ∉ FS → w' e = 0 := by
      intro e heF
      by_cases h1 : e = e₁
      · subst h1; simp [w', he₁_C₁, he₁_notC₂, α₁, CharTwo.add_self_eq_zero]
      · by_cases h2 : e = e₂
        · subst h2; simp [w', he₂_notC₁, he₂_C₂, α₂, CharTwo.add_self_eq_zero]
        · have heS : e ∉ S := by
            rw [hS_eq, Finset.mem_insert, Finset.mem_insert]; push_neg; exact ⟨h1, h2, heF⟩
          have hw0 : w e = 0 := by by_contra hne; exact heS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          have hnot1 : e ∉ C₁.edges := fun h => by
            rcases Finset.mem_insert.mp (hC₁ h) with rfl | hF; exact h1 rfl; exact heF hF
          have hnot2 : e ∉ C₂.edges := fun h => by
            rcases Finset.mem_insert.mp (hC₂ h) with rfl | hF; exact h2 rfl; exact heF hF
          simp [w', hw0, hnot1, hnot2]
    have hw'_row : ∀ i, ∑ j, w' (i, j) = 0 := by
      intro i
      simp only [w', Finset.sum_add_distrib, hrow i, cycle_indicator_row_sum, add_zero]
    have hw'_col : ∀ j, ∑ i, w' (i, j) = 0 := by
      intro j
      simp only [w', Finset.sum_add_distrib, hcol j, cycle_indicator_col_sum, add_zero]
    have hw'_zero := balanced_of_acyclic_eq_zero hFS_acyc hw'_supp hw'_row hw'_col
    have hw_eq : ∀ e, w e = (if e ∈ C₁.edges then α₁ else 0) + (if e ∈ C₂.edges then α₂ else 0) := by
      intro e
      have h0 := hw'_zero e
      dsimp [w'] at h0
      rw [add_assoc, CharTwo.add_eq_zero] at h0
      exact h0
    -- Plug `w` into the two global parity checks
    let s₁ : F := ∑ e ∈ C₁.edges, γ e
    let s₂ : F := ∑ e ∈ C₂.edges, γ e
    have hlin0 : α₁ * s₁ + α₂ * s₂ = 0 := by
      have hsum : ∑ e : BipartiteEdge n, γ e * w e = α₁ * s₁ + α₂ * s₂ := by
        simp_rw [hw_eq, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          rw [show ∑ e ∈ C₁.edges, α₁ * γ e = ∑ e : BipartiteEdge n, if e ∈ C₁.edges then α₁ * γ e else 0 by
            rw [← Finset.sum_filter]; congr 1; ext e; simp]
          refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> ring
        · rw [Finset.mul_sum]
          rw [show ∑ e ∈ C₂.edges, α₂ * γ e = ∑ e : BipartiteEdge n, if e ∈ C₂.edges then α₂ * γ e else 0 by
            rw [← Finset.sum_filter]; congr 1; ext e; simp]
          refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> ring
      rw [← hsum, hglob0]
    have hlin1 : α₁ * s₁ ^ 2 + α₂ * s₂ ^ 2 = 0 := by
      have hsum : ∑ e : BipartiteEdge n, (γ e) ^ 2 * w e = α₁ * s₁ ^ 2 + α₂ * s₂ ^ 2 := by
        simp_rw [hw_eq, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [← sum_sq_charTwo C₁.edges γ, Finset.mul_sum]
          rw [show ∑ e ∈ C₁.edges, α₁ * (γ e) ^ 2 = ∑ e : BipartiteEdge n, if e ∈ C₁.edges then α₁ * (γ e) ^ 2 else 0 by
            rw [← Finset.sum_filter]; congr 1; ext e; simp]
          refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> ring
        · rw [← sum_sq_charTwo C₂.edges γ, Finset.mul_sum]
          rw [show ∑ e ∈ C₂.edges, α₂ * (γ e) ^ 2 = ∑ e : BipartiteEdge n, if e ∈ C₂.edges then α₂ * (γ e) ^ 2 else 0 by
            rw [← Finset.sum_filter]; congr 1; ext e; simp]
          refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> ring
      rw [← hsum, hglob1]
    -- Eliminate `α₂`: `s₂ * hlin0 + hlin1 = α₁ * s₁ * (s₁ + s₂) = 0`
    have hcomb : α₁ * s₁ * (s₁ + s₂) = 0 := by
      have hcalc : s₂ * (α₁ * s₁ + α₂ * s₂) + (α₁ * s₁ ^ 2 + α₂ * s₂ ^ 2) = 0 := by
        rw [hlin0, hlin1, mul_zero, add_zero]
      have hring : s₂ * (α₁ * s₁ + α₂ * s₂) + (α₁ * s₁ ^ 2 + α₂ * s₂ ^ 2) =
          α₁ * s₁ * (s₁ + s₂) + (α₂ * s₂ ^ 2 + α₂ * s₂ ^ 2) := by ring
      rw [hring, CharTwo.add_self_eq_zero, add_zero] at hcalc
      exact hcalc
    have hs12 : s₁ + s₂ = 0 := by
      rcases mul_eq_zero.mp hcomb with h | h
      · rcases mul_eq_zero.mp h with h1 | h2
        · exact absurd h1 hα₁
        · exact absurd h2 (hγ.1 C₁)
      · exact h
    -- Now analyze `H = symmDiff C₁.edges C₂.edges`
    let H : Finset (BipartiteEdge n) := symmDiff C₁.edges C₂.edges
    have hH_sub : H ⊆ insert e₁ (insert e₂ FS) := by
      intro e he
      rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
      · rcases Finset.mem_insert.mp (hC₁ h1) with rfl | hF
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hF)
      · rcases Finset.mem_insert.mp (hC₂ h2) with rfl | hF
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hF)
    have hH_even : ∀ v, Even (deg H v) := by
      intro v
      have h1 := deg_symmDiff_mod2 C₁.edges C₂.edges v
      obtain ⟨a, ha⟩ := C₁.even_deg v
      obtain ⟨b, hb⟩ := C₂.even_deg v
      refine ⟨a + b - deg (C₁.edges ∩ C₂.edges) v, ?_⟩
      dsimp only [H]
      omega
    have he₁_H : e₁ ∈ H := Finset.mem_symmDiff.mpr (Or.inl ⟨he₁_C₁, he₁_notC₂⟩)
    have he₂_H : e₂ ∈ H := Finset.mem_symmDiff.mpr (Or.inr ⟨he₂_C₂, he₂_notC₁⟩)
    have hH_sum : ∑ e ∈ H, γ e = 0 := by
      rw [sum_symmDiff_charTwo]; exact hs12
    have hH_not_acyc : ¬ Acyclic H := by
      intro hacyc
      have hemp := even_deg_of_acyclic_eq_empty hacyc hH_even
      rw [hemp] at he₁_H; exact Finset.notMem_empty _ he₁_H
    unfold Acyclic at hH_not_acyc; push_neg at hH_not_acyc
    obtain ⟨D₁, hD₁⟩ := hH_not_acyc
    -- Case A: `D₁.edges = H` -> single simple cycle with `γ(D₁) = 0`, contradiction!
    by_cases hD₁_eq : D₁.edges = H
    · exact hγ.1 D₁ (by rw [hD₁_eq]; exact hH_sum)
    -- Case B: `H' = H \ D₁.edges` is nonempty with all even degrees
    let H' := H \ D₁.edges
    have hH'_ne : H'.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hD₁_eq (Finset.Subset.antisymm hD₁ hemp)
    have hH'_even : ∀ v, Even (deg H' v) := by
      intro v
      have h1 := deg_sdiff hD₁ v
      obtain ⟨a, ha⟩ := hH_even v
      obtain ⟨b, hb⟩ := D₁.even_deg v
      refine ⟨a - b, ?_⟩
      dsimp only [H']
      omega
    have hH'_not_acyc : ¬ Acyclic H' := by
      intro hacyc
      have hemp := even_deg_of_acyclic_eq_empty hacyc hH'_even
      exact Finset.nonempty_iff_ne_empty.mp hH'_ne hemp
    unfold Acyclic at hH'_not_acyc; push_neg at hH'_not_acyc
    obtain ⟨D₂, hD₂⟩ := hH'_not_acyc
    have hD12_disj : Disjoint D₁.edges D₂.edges :=
      Finset.disjoint_of_subset_right hD₂ Finset.disjoint_sdiff
    -- Neither `D₁` nor `D₂` can lie inside `FS`, so between them they partition `{e₁, e₂}`
    have hD₁_hits : e₁ ∈ D₁.edges ∨ e₂ ∈ D₁.edges := by
      by_contra hneither; push_neg at hneither
      refine hFS_acyc ⟨D₁, fun e he => ?_⟩
      rcases Finset.mem_insert.mp (hH_sub (hD₁ he)) with rfl | h
      · exact absurd he hneither.1
      · rcases Finset.mem_insert.mp h with rfl | hF
        · exact absurd he hneither.2
        · exact hF
    have hD₂_hits : e₁ ∈ D₂.edges ∨ e₂ ∈ D₂.edges := by
      by_contra hneither; push_neg at hneither
      refine hFS_acyc ⟨D₂, fun e he => ?_⟩
      rcases Finset.mem_insert.mp (hH_sub (Finset.sdiff_subset (hD₂ he))) with rfl | h
      · exact absurd he hneither.1
      · rcases Finset.mem_insert.mp h with rfl | hF
        · exact absurd he hneither.2
        · exact hF
    -- Both `e₁` and `e₂` are in `D₁.edges ∪ D₂.edges`
    have he12_in_union : e₁ ∈ D₁.edges ∪ D₂.edges ∧ e₂ ∈ D₁.edges ∪ D₂.edges := by
      rcases hD₁_hits with h1 | h1 <;> rcases hD₂_hits with h2 | h2
      · exact absurd h2 (Finset.disjoint_left.mp hD12_disj h1)
      · exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_right _ h2⟩
      · exact ⟨Finset.mem_union_right _ h2, Finset.mem_union_left _ h1⟩
      · exact absurd h2 (Finset.disjoint_left.mp hD12_disj h1)
    -- Therefore `H \ (D₁.edges ∪ D₂.edges) ⊆ FS` and has all even degrees, hence is empty!
    have hH_eq_union : H = D₁.edges ∪ D₂.edges := by
      have hunion_sub : D₁.edges ∪ D₂.edges ⊆ H :=
        Finset.union_subset hD₁ (hD₂.trans Finset.sdiff_subset)
      have hrem_sub : H \ (D₁.edges ∪ D₂.edges) ⊆ FS := by
        intro e he
        rw [Finset.mem_sdiff] at he
        rcases Finset.mem_insert.mp (hH_sub he.1) with rfl | h
        · exact absurd he12_in_union.1 he.2
        · rcases Finset.mem_insert.mp h with rfl | hF
          · exact absurd he12_in_union.2 he.2
          · exact hF
      have hrem_even : ∀ v, Even (deg (H \ (D₁.edges ∪ D₂.edges)) v) := by
        intro v
        have h1 := deg_sdiff hunion_sub v
        have h2 := deg_union_of_disjoint hD12_disj v
        obtain ⟨a, ha⟩ := hH_even v
        obtain ⟨b, hb⟩ := D₁.even_deg v
        obtain ⟨c, hc⟩ := D₂.even_deg v
        refine ⟨a - b - c, ?_⟩; omega
      have hrem_empty := even_deg_of_acyclic_eq_empty (acyclic_mono hrem_sub hFS_acyc) hrem_even
      rw [Finset.sdiff_eq_empty_iff_subset] at hrem_empty
      exact Finset.Subset.antisymm hrem_empty hunion_sub
    -- Moreover, `D₁` and `D₂` can share at most 1 vertex (otherwise two disjoint paths in `FS` form a cycle!)
    have hV_le1 : (D₁.vertices ∩ D₂.vertices).card ≤ 1 := by
      by_contra hgt1
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (D₁.vertices ∩ D₂.vertices).card)
      rw [Finset.mem_inter] at hu hv
      -- Each of `D₁, D₂` contains exactly one of `e₁, e₂`, so erasing that edge leaves a subset of `FS`
      have hD₁_erase : ∃ e₀ ∈ D₁.edges, D₁.edges.erase e₀ ⊆ FS := by
        rcases hD₁_hits with h1 | h1
        · refine ⟨e₁, h1, fun e he => ?_⟩
          have ⟨hne1, heD1⟩ := Finset.mem_erase.mp he
          have hne2 : e ≠ e₂ := by
            intro h; subst h
            rcases hD₂_hits with h2 | h2
            · exact Finset.disjoint_left.mp hD12_disj h1 h2
            · exact Finset.disjoint_left.mp hD12_disj heD1 h2
          rcases Finset.mem_insert.mp (hH_sub (hD₁ heD1)) with rfl | h
          · exact absurd rfl hne1
          · rcases Finset.mem_insert.mp h with rfl | hF
            · exact absurd rfl hne2
            · exact hF
        · refine ⟨e₂, h1, fun e he => ?_⟩
          have ⟨hne2, heD1⟩ := Finset.mem_erase.mp he
          have hne1 : e ≠ e₁ := by
            intro h; subst h
            rcases hD₂_hits with h2 | h2
            · exact Finset.disjoint_left.mp hD12_disj heD1 h2
            · exact Finset.disjoint_left.mp hD12_disj h1 h2
          rcases Finset.mem_insert.mp (hH_sub (hD₁ heD1)) with rfl | h
          · exact absurd rfl hne1
          · rcases Finset.mem_insert.mp h with rfl | hF
            · exact absurd rfl hne2
            · exact hF
      have hD₂_erase : ∃ e₀ ∈ D₂.edges, D₂.edges.erase e₀ ⊆ FS := by
        rcases hD₂_hits with h2 | h2
        · refine ⟨e₁, h2, fun e he => ?_⟩
          have ⟨hne1, heD2⟩ := Finset.mem_erase.mp he
          have hne2 : e ≠ e₂ := by
            intro h; subst h
            rcases hD₁_hits with h1 | h1
            · exact Finset.disjoint_left.mp hD12_disj h1 h2
            · exact Finset.disjoint_left.mp hD12_disj h1 heD2
          rcases Finset.mem_insert.mp (hH_sub (Finset.sdiff_subset (hD₂ heD2))) with rfl | h
          · exact absurd rfl hne1
          · rcases Finset.mem_insert.mp h with rfl | hF
            · exact absurd rfl hne2
            · exact hF
        · refine ⟨e₂, h2, fun e he => ?_⟩
          have ⟨hne2, heD2⟩ := Finset.mem_erase.mp he
          have hne1 : e ≠ e₁ := by
            intro h; subst h
            rcases hD₁_hits with h1 | h1
            · exact Finset.disjoint_left.mp hD12_disj h1 heD2
            · exact Finset.disjoint_left.mp hD12_disj h1 h2
          rcases Finset.mem_insert.mp (hH_sub (Finset.sdiff_subset (hD₂ heD2))) with rfl | h
          · exact absurd rfl hne1
          · rcases Finset.mem_insert.mp h with rfl | hF
            · exact absurd rfl hne2
            · exact hF
      obtain ⟨e₁', he₁'_D1, hsub1⟩ := hD₁_erase
      obtain ⟨e₂', he₂'_D2, hsub2⟩ := hD₂_erase
      obtain ⟨P₁, hP₁_sub, hP₁_u, hP₁_v, hP₁_other⟩ :=
        D₁.exists_path_avoiding_edge he₁'_D1 hu.1 hv.1 huv
      obtain ⟨P₂, hP₂_sub, hP₂_u, hP₂_v, hP₂_other⟩ :=
        D₂.exists_path_avoiding_edge he₂'_D2 hu.2 hv.2 huv
      have hP12_disj : Disjoint P₁ P₂ :=
        hD12_disj.mono (hP₁_sub.trans (Finset.erase_subset _ _)) (hP₂_sub.trans (Finset.erase_subset _ _))
      have hP_sub_FS : P₁ ∪ P₂ ⊆ FS :=
        Finset.union_subset (hP₁_sub.trans hsub1) (hP₂_sub.trans hsub2)
      have hP_even : ∀ x, Even (deg (P₁ ∪ P₂) x) := by
        intro x
        rw [deg_union_of_disjoint hP12_disj]
        by_cases hxu : x = u
        · subst hxu; exact Odd.add_odd hP₁_u hP₂_u
        · by_cases hxv : x = v
          · subst hxv; exact Odd.add_odd hP₁_v hP₂_v
          · exact Even.add (hP₁_other x hxu hxv) (hP₂_other x hxu hxv)
      have hP_empty := even_deg_of_acyclic_eq_empty (acyclic_mono hP_sub_FS hFS_acyc) hP_even
      have hP1_empty : P₁ = ∅ := Finset.union_eq_empty.mp hP_empty |>.1
      rw [hP1_empty, deg_empty] at hP₁_u
      exact Nat.not_odd_zero hP₁_u
    -- Finally, `γ(D₁) + γ(D₂) = γ(H) = 0`, contradicting `hγ.2`!
    have hD12_sum : (∑ e ∈ D₁.edges, γ e) + (∑ e ∈ D₂.edges, γ e) = 0 := by
      rw [← Finset.sum_union hD12_disj, ← hH_eq_union]
      exact hH_sum
    exact hγ.2 D₁ D₂ hD12_disj hV_le1 hD12_sum

end MrGridH2
