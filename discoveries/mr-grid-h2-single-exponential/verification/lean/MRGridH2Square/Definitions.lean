import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Convert

/-!
# Core Definitions for Maximally Recoverable Square Grid Codes `MR(n, n, 1, 1, h)`

This file defines the bipartite graph `K_{n,n}` on `Fin n × Fin n`, simple cycles,
acyclic edge sets, information-theoretically recoverable erasure patterns for
`MR(n, n, a = 1, b = 1, h)` grid codes, and the maximal recoverability condition
`IsMRGridCode`.
-/

namespace MrGridH2

/-- An edge `(i, j)` of the complete bipartite graph `K_{n,n}` (grid cell `(i, j)`). -/
abbrev BipartiteEdge (n : ℕ) := Fin n × Fin n

/-- A vertex of `K_{n,n}`: `Sum.inl i` for row `i`, `Sum.inr j` for column `j`. -/
abbrev BipartiteVertex (n : ℕ) := Fin n ⊕ Fin n

/-- Incidence between a vertex `v` and an edge `e = (i, j)` in `K_{n,n}`. -/
def incident {n : ℕ} (v : BipartiteVertex n) (e : BipartiteEdge n) : Prop :=
  v = Sum.inl e.1 ∨ v = Sum.inr e.2

instance {n : ℕ} (v : BipartiteVertex n) (e : BipartiteEdge n) : Decidable (incident v e) :=
  inferInstanceAs (Decidable (v = Sum.inl e.1 ∨ v = Sum.inr e.2))

/-- Degree of vertex `v` in edge set `E ⊆ K_{n,n}`. -/
def deg {n : ℕ} (E : Finset (BipartiteEdge n)) (v : BipartiteVertex n) : ℕ :=
  (E.filter (fun e => incident v e)).card

lemma deg_empty {n : ℕ} (v : BipartiteVertex n) : deg (∅ : Finset (BipartiteEdge n)) v = 0 := by
  simp [deg]

lemma deg_union_of_disjoint {n : ℕ} {E₁ E₂ : Finset (BipartiteEdge n)}
    (h : Disjoint E₁ E₂) (v : BipartiteVertex n) :
    deg (E₁ ∪ E₂) v = deg E₁ v + deg E₂ v := by
  unfold deg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

lemma deg_sdiff {n : ℕ} {E₁ E₂ : Finset (BipartiteEdge n)}
    (h : E₂ ⊆ E₁) (v : BipartiteVertex n) :
    deg (E₁ \ E₂) v + deg E₂ v = deg E₁ v := by
  have hd : Disjoint (E₁ \ E₂) E₂ := Finset.sdiff_disjoint
  rw [← deg_union_of_disjoint hd, Finset.sdiff_union_of_subset h]

lemma deg_symmDiff_mod2 {n : ℕ} (E₁ E₂ : Finset (BipartiteEdge n)) (v : BipartiteVertex n) :
    deg (symmDiff E₁ E₂) v + 2 * deg (E₁ ∩ E₂) v = deg E₁ v + deg E₂ v := by
  have h1 : deg (E₁ \ E₂) v + deg (E₁ ∩ E₂) v = deg E₁ v := by
    have := deg_union_of_disjoint (E₁ := E₁ \ E₂) (E₂ := E₁ ∩ E₂)
      (Finset.disjoint_sdiff_inter E₁ E₂) v
    rw [Finset.sdiff_union_inter] at this
    omega
  have h2 : deg (E₂ \ E₁) v + deg (E₁ ∩ E₂) v = deg E₂ v := by
    have hcomm : E₁ ∩ E₂ = E₂ ∩ E₁ := Finset.inter_comm E₁ E₂
    have := deg_union_of_disjoint (E₁ := E₂ \ E₁) (E₂ := E₂ ∩ E₁)
      (Finset.disjoint_sdiff_inter E₂ E₁) v
    rw [Finset.sdiff_union_inter] at this
    rw [hcomm, this]
  have h3 : deg (symmDiff E₁ E₂) v = deg (E₁ \ E₂) v + deg (E₂ \ E₁) v := by
    rw [symmDiff_def]
    exact deg_union_of_disjoint disjoint_sdiff_sdiff v
  omega

/-- A simple cycle in `K_{n,n}` of length `2 * len` (`len ≥ 2`), specified by injective
sequences of `len` rows and `len` columns visited in cyclic order
`r₀ - c₀ - r₁ - c₁ - ... - r_{len-1} - c_{len-1} - r₀`. -/
structure SimpleCycle (n : ℕ) where
  len : ℕ
  hlen : 2 ≤ len
  rows : Fin len → Fin n
  cols : Fin len → Fin n
  rows_inj : Function.Injective rows
  cols_inj : Function.Injective cols

namespace SimpleCycle

variable {n : ℕ} (C : SimpleCycle n)

def nextIdx (i : Fin C.len) : Fin C.len :=
  ⟨(i.val + 1) % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩

def prevIdx (i : Fin C.len) : Fin C.len :=
  ⟨(i.val + C.len - 1) % C.len, Nat.mod_lt _ (by have := C.hlen; omega)⟩

lemma nextIdx_ne_self (i : Fin C.len) : C.nextIdx i ≠ i := by
  intro h
  have hval : (i.val + 1) % C.len = i.val := congrArg Fin.val h
  have hlen := C.hlen
  have hi := i.isLt
  by_cases hlt : i.val + 1 < C.len
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have heq : i.val + 1 = C.len := by omega
    rw [heq, Nat.mod_self] at hval; omega

lemma nextIdx_prevIdx (i : Fin C.len) : C.nextIdx (C.prevIdx i) = i := by
  ext
  simp only [nextIdx, prevIdx]
  have hlen := C.hlen
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0]
    simp only [zero_add]
    rw [Nat.mod_eq_of_lt (by omega : C.len - 1 < C.len)]
    have : C.len - 1 + 1 = C.len := by omega
    rw [this, Nat.mod_self]
  · have h1 : i.val + C.len - 1 = (i.val - 1) + C.len := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < C.len)]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

lemma prevIdx_nextIdx (i : Fin C.len) : C.prevIdx (C.nextIdx i) = i := by
  ext
  simp only [nextIdx, prevIdx]
  have hlen := C.hlen
  have hi := i.isLt
  by_cases hlt : i.val + 1 < C.len
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : i.val + 1 + C.len - 1 = i.val + C.len := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.val + 1 = C.len := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : C.len - 1 < C.len)]
    omega

lemma nextIdx_injective : Function.Injective C.nextIdx := by
  intro a b h
  have := congrArg C.prevIdx h
  simpa [prevIdx_nextIdx] using this

/-- The `len` "even" edges `(rows i, cols i)`. -/
def evenEdges : Finset (BipartiteEdge n) :=
  Finset.univ.image (fun i : Fin C.len => (C.rows i, C.cols i))

/-- The `len` "odd" edges `(rows (nextIdx i), cols i)`. -/
def oddEdges : Finset (BipartiteEdge n) :=
  Finset.univ.image (fun i : Fin C.len => (C.rows (C.nextIdx i), C.cols i))

/-- All `2 * len` edges of the simple cycle `C`. -/
def edges : Finset (BipartiteEdge n) :=
  C.evenEdges ∪ C.oddEdges

def rowVertices : Finset (Fin n) := Finset.univ.image C.rows
def colVertices : Finset (Fin n) := Finset.univ.image C.cols

def vertices : Finset (BipartiteVertex n) :=
  C.rowVertices.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
  C.colVertices.map ⟨Sum.inr, Sum.inr_injective⟩

lemma evenEdges_disjoint_oddEdges : Disjoint C.evenEdges C.oddEdges := by
  rw [Finset.disjoint_left]
  intro e he ho
  simp only [evenEdges, oddEdges, Finset.mem_image, Finset.mem_univ, true_and] at he ho
  rcases he with ⟨i, rfl⟩
  rcases ho with ⟨j, hjeq⟩
  have hr : C.rows (C.nextIdx j) = C.rows i := congrArg Prod.fst hjeq
  have hc : C.cols j = C.cols i := congrArg Prod.snd hjeq
  have hji : j = i := C.cols_inj hc
  subst hji
  exact C.nextIdx_ne_self j (C.rows_inj hr)

lemma mem_edges_iff (e : BipartiteEdge n) :
    e ∈ C.edges ↔ (∃ i, e = (C.rows i, C.cols i)) ∨ (∃ i, e = (C.rows (C.nextIdx i), C.cols i)) := by
  simp [edges, evenEdges, oddEdges, eq_comm]

lemma edges_nonempty : C.edges.Nonempty := by
  let i0 : Fin C.len := ⟨0, by have := C.hlen; omega⟩
  exact ⟨(C.rows i0, C.cols i0), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i0))⟩

lemma filter_row_eq (r : Fin n) :
    C.edges.filter (fun e => incident (Sum.inl r) e) =
      if h : ∃ i, C.rows i = r then
        {(r, C.cols h.choose), (r, C.cols (C.prevIdx h.choose))}
      else ∅ := by
  split_ifs with h
  · set j := h.choose
    have hi' : C.rows j = r := h.choose_spec
    ext e
    simp only [Finset.mem_filter, mem_edges_iff, incident, Sum.inl.injEq, reduceCtorEq, or_false,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(⟨k, rfl⟩ | ⟨k, rfl⟩), hr⟩
      · have hkj : k = j := C.rows_inj (hr.symm.trans hi'.symm)
        subst hkj
        left; exact Prod.ext hi' rfl
      · have hkj : C.nextIdx k = j := C.rows_inj (hr.symm.trans hi'.symm)
        have hk : k = C.prevIdx j := by rw [← hkj, C.prevIdx_nextIdx]
        subst hk
        right; exact Prod.ext (by rw [C.nextIdx_prevIdx, hi']) rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨j, Prod.ext hi'.symm rfl⟩, rfl⟩
      · exact ⟨Or.inr ⟨C.prevIdx j, Prod.ext (by rw [C.nextIdx_prevIdx, hi']) rfl⟩, rfl⟩
  · ext e
    simp only [Finset.mem_filter, mem_edges_iff, incident, Sum.inl.injEq, reduceCtorEq, or_false,
      Finset.notMem_empty, iff_false, not_and]
    rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) hr
    · exact h ⟨k, hr.symm⟩
    · exact h ⟨C.nextIdx k, hr.symm⟩

lemma filter_col_eq (c : Fin n) :
    C.edges.filter (fun e => incident (Sum.inr c) e) =
      if h : ∃ i, C.cols i = c then
        {(C.rows h.choose, c), (C.rows (C.nextIdx h.choose), c)}
      else ∅ := by
  split_ifs with h
  · set j := h.choose
    have hi' : C.cols j = c := h.choose_spec
    ext e
    simp only [Finset.mem_filter, mem_edges_iff, incident, Sum.inr.injEq, reduceCtorEq, false_or,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(⟨k, rfl⟩ | ⟨k, rfl⟩), hc⟩
      · have hkj : k = j := C.cols_inj (hc.symm.trans hi'.symm)
        subst hkj
        left; exact Prod.ext rfl hi'
      · have hkj : k = j := C.cols_inj (hc.symm.trans hi'.symm)
        subst hkj
        right; exact Prod.ext rfl hi'
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨j, Prod.ext rfl hi'.symm⟩, rfl⟩
      · exact ⟨Or.inr ⟨j, Prod.ext rfl hi'.symm⟩, rfl⟩
  · ext e
    simp only [Finset.mem_filter, mem_edges_iff, incident, Sum.inr.injEq, reduceCtorEq, false_or,
      Finset.notMem_empty, iff_false, not_and]
    rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) hc
    · exact h ⟨k, hc.symm⟩
    · exact h ⟨k, hc.symm⟩

lemma deg_row (r : Fin n) :
    deg C.edges (Sum.inl r) = if r ∈ C.rowVertices then 2 else 0 := by
  unfold deg
  rw [filter_row_eq]
  by_cases h : ∃ i, C.rows i = r
  · have hr : r ∈ C.rowVertices := by
      simp only [rowVertices, Finset.mem_image, Finset.mem_univ, true_and]
      exact h
    simp only [dif_pos h, if_pos hr]
    rw [Finset.card_pair]
    intro heq
    have hc : C.cols h.choose = C.cols (C.prevIdx h.choose) := congrArg Prod.snd heq
    have hidx : h.choose = C.prevIdx h.choose := C.cols_inj hc
    have hnxt : C.nextIdx h.choose = h.choose := by
      have h1 := congrArg C.nextIdx hidx
      rwa [C.nextIdx_prevIdx] at h1
    exact C.nextIdx_ne_self h.choose hnxt
  · have hr : r ∉ C.rowVertices := by
      simp only [rowVertices, Finset.mem_image, Finset.mem_univ, true_and]
      exact h
    simp [dif_neg h, if_neg hr]

lemma deg_col (c : Fin n) :
    deg C.edges (Sum.inr c) = if c ∈ C.colVertices then 2 else 0 := by
  unfold deg
  rw [filter_col_eq]
  by_cases h : ∃ i, C.cols i = c
  · have hc : c ∈ C.colVertices := by
      simp only [colVertices, Finset.mem_image, Finset.mem_univ, true_and]
      exact h
    simp only [dif_pos h, if_pos hc]
    rw [Finset.card_pair]
    intro heq
    have hr : C.rows h.choose = C.rows (C.nextIdx h.choose) := congrArg Prod.fst heq
    exact C.nextIdx_ne_self h.choose (C.rows_inj hr).symm
  · have hc : c ∉ C.colVertices := by
      simp only [colVertices, Finset.mem_image, Finset.mem_univ, true_and]
      exact h
    simp [dif_neg h, if_neg hc]

lemma even_deg (v : BipartiteVertex n) : Even (deg C.edges v) := by
  cases v with
  | inl r => rw [deg_row]; split_ifs <;> decide
  | inr c => rw [deg_col]; split_ifs <;> decide

lemma mem_vertices_iff (v : BipartiteVertex n) :
    v ∈ C.vertices ↔ 0 < deg C.edges v := by
  cases v with
  | inl r =>
    by_cases hr : r ∈ C.rowVertices <;> simp [vertices, deg_row, hr]
  | inr c =>
    by_cases hc : c ∈ C.colVertices <;> simp [vertices, deg_col, hc]

/-- Vertex `t` (`0 ≤ t < 2 * len`) in the cyclic order around `C`. -/
def cycVtx (t : Fin (2 * C.len)) : BipartiteVertex n :=
  if t.val % 2 = 0 then
    Sum.inl (C.rows ⟨t.val / 2, by omega⟩)
  else
    Sum.inr (C.cols ⟨t.val / 2, by omega⟩)

/-- Edge `t` (`0 ≤ t < 2 * len`) connecting `cycVtx t` and `cycVtx ((t + 1) % (2 * len))`. -/
def cycEdge (t : Fin (2 * C.len)) : BipartiteEdge n :=
  if t.val % 2 = 0 then
    (C.rows ⟨t.val / 2, by omega⟩, C.cols ⟨t.val / 2, by omega⟩)
  else
    (C.rows (C.nextIdx ⟨t.val / 2, by omega⟩), C.cols ⟨t.val / 2, by omega⟩)

lemma cycVtx_injective : Function.Injective C.cycVtx := by
  intro a b h
  unfold cycVtx at h
  by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0 <;> simp only [ha, hb, ↓reduceIte] at h
  · have hr := C.rows_inj (Sum.inl.inj h)
    have hv : a.val / 2 = b.val / 2 := congrArg Fin.val hr
    ext; omega
  · cases h
  · cases h
  · have hc := C.cols_inj (Sum.inr.inj h)
    have hv : a.val / 2 = b.val / 2 := congrArg Fin.val hc
    ext; omega

lemma cycEdge_mem_edges (t : Fin (2 * C.len)) : C.cycEdge t ∈ C.edges := by
  rw [mem_edges_iff]
  unfold cycEdge
  split_ifs
  · exact Or.inl ⟨⟨t.val / 2, by omega⟩, rfl⟩
  · exact Or.inr ⟨⟨t.val / 2, by omega⟩, rfl⟩

lemma cycEdge_injective : Function.Injective C.cycEdge := by
  intro a b h
  unfold cycEdge at h
  split_ifs at h with ha hb
  · have hc := C.cols_inj (congrArg Prod.snd h)
    have hv : a.val / 2 = b.val / 2 := congrArg Fin.val hc
    ext; omega
  · have hc := C.cols_inj (congrArg Prod.snd h)
    have hr := C.rows_inj (congrArg Prod.fst h)
    rw [← hc] at hr
    exact absurd hr.symm (C.nextIdx_ne_self _)
  · have hc := C.cols_inj (congrArg Prod.snd h)
    have hr := C.rows_inj (congrArg Prod.fst h)
    rw [hc] at hr
    exact absurd hr (C.nextIdx_ne_self _)
  · have hc := C.cols_inj (congrArg Prod.snd h)
    have hv : a.val / 2 = b.val / 2 := congrArg Fin.val hc
    ext; omega

lemma cycEdge_surj {e : BipartiteEdge n} (he : e ∈ C.edges) :
    ∃ t : Fin (2 * C.len), C.cycEdge t = e := by
  rw [mem_edges_iff] at he
  rcases he with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨⟨2 * i.val, by omega⟩, ?_⟩
    simp [cycEdge]
  · refine ⟨⟨2 * i.val + 1, by omega⟩, ?_⟩
    have h1 : (2 * i.val + 1) % 2 = 1 := by omega
    have h2 : (2 * i.val + 1) / 2 = i.val := by omega
    simp [cycEdge, h1, h2]

lemma cycVtx_surj {v : BipartiteVertex n} (hv : v ∈ C.vertices) :
    ∃ t : Fin (2 * C.len), C.cycVtx t = v := by
  simp only [vertices, rowVertices, colVertices, Finset.mem_union, Finset.mem_map,
    Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hv
  rcases hv with ⟨r, ⟨i, rfl⟩, rfl⟩ | ⟨c, ⟨i, rfl⟩, rfl⟩
  · exact ⟨⟨2 * i.val, by omega⟩, by simp [cycVtx]⟩
  · refine ⟨⟨2 * i.val + 1, by omega⟩, ?_⟩
    have h1 : (2 * i.val + 1) % 2 = 1 := by omega
    have h2 : (2 * i.val + 1) / 2 = i.val := by omega
    simp [cycVtx, h1, h2]

lemma incident_cycVtx_cycEdge (s t : Fin (2 * C.len)) :
    incident (C.cycVtx s) (C.cycEdge t) ↔
      s = t ∨ s.val = (t.val + 1) % (2 * C.len) := by
  have hlen := C.hlen
  unfold cycVtx cycEdge incident
  split_ifs with hs ht
  · simp only [Sum.inl.injEq, reduceCtorEq, or_false]
    constructor
    · intro h
      have hv : s.val / 2 = t.val / 2 := congrArg Fin.val (C.rows_inj h)
      left; ext; omega
    · rintro (rfl | h)
      · rfl
      · exfalso
        by_cases hlt : t.val + 1 < 2 * C.len
        · rw [Nat.mod_eq_of_lt hlt] at h; omega
        · have : t.val + 1 = 2 * C.len := by omega
          omega
  · simp only [Sum.inl.injEq, reduceCtorEq, or_false]
    constructor
    · intro h
      have hv : s.val / 2 = (t.val / 2 + 1) % C.len := congrArg Fin.val (C.rows_inj h)
      right
      by_cases hlt : t.val + 1 < 2 * C.len
      · rw [Nat.mod_eq_of_lt hlt]
        have hlt2 : t.val / 2 + 1 < C.len := by omega
        rw [Nat.mod_eq_of_lt hlt2] at hv
        omega
      · have heq : t.val + 1 = 2 * C.len := by omega
        rw [heq, Nat.mod_self]
        have heq2 : t.val / 2 + 1 = C.len := by omega
        rw [heq2, Nat.mod_self] at hv
        omega
    · rintro (rfl | h)
      · omega
      · congr 1; ext
        simp only [nextIdx]
        by_cases hlt : t.val + 1 < 2 * C.len
        · rw [Nat.mod_eq_of_lt hlt] at h
          have hlt2 : t.val / 2 + 1 < C.len := by omega
          rw [Nat.mod_eq_of_lt hlt2]; omega
        · have heq : t.val + 1 = 2 * C.len := by omega
          rw [heq, Nat.mod_self] at h
          have heq2 : t.val / 2 + 1 = C.len := by omega
          rw [heq2, Nat.mod_self]; omega
  · simp only [Sum.inr.injEq, reduceCtorEq, false_or]
    constructor
    · intro h
      have hv : s.val / 2 = t.val / 2 := congrArg Fin.val (C.cols_inj h)
      right
      have hlt : t.val + 1 < 2 * C.len := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    · rintro (rfl | h)
      · omega
      · have hlt : t.val + 1 < 2 * C.len := by omega
        rw [Nat.mod_eq_of_lt hlt] at h
        congr 1; simp only [Fin.mk.injEq]; omega
  · simp only [Sum.inr.injEq, reduceCtorEq, false_or]
    constructor
    · intro h
      have hv : s.val / 2 = t.val / 2 := congrArg Fin.val (C.cols_inj h)
      left; ext; omega
    · rintro (rfl | h)
      · rfl
      · exfalso
        by_cases hlt : t.val + 1 < 2 * C.len
        · rw [Nat.mod_eq_of_lt hlt] at h; omega
        · have : t.val + 1 = 2 * C.len := by omega
          rw [this, Nat.mod_self] at h; omega

/-- Given an edge `e₀ ∈ C.edges` and two distinct vertices `u ≠ v` of `C`,
there is a nonempty path `P ⊆ C.edges.erase e₀` whose odd-degree vertices are
precisely `u` and `v`. -/
lemma exists_path_avoiding_edge {e₀ : BipartiteEdge n} (he₀ : e₀ ∈ C.edges)
    {u v : BipartiteVertex n} (hu : u ∈ C.vertices) (hv : v ∈ C.vertices) (huv : u ≠ v) :
    ∃ P : Finset (BipartiteEdge n),
      P ⊆ C.edges.erase e₀ ∧
      Odd (deg P u) ∧ Odd (deg P v) ∧
      ∀ w, w ≠ u → w ≠ v → Even (deg P w) := by
  have hlen := C.hlen
  have h2len : 0 < 2 * C.len := by omega
  obtain ⟨t₀, rfl⟩ := C.cycEdge_surj he₀
  obtain ⟨su, rfl⟩ := C.cycVtx_surj hu
  obtain ⟨sv, rfl⟩ := C.cycVtx_surj hv
  -- Shift indices so that `t₀` becomes `2 * C.len - 1`, breaking the cycle into `0, 1, ..., 2*len-1`
  let shift (x : Fin (2 * C.len)) : ℕ := (x.val + 2 * C.len - (t₀.val + 1) % (2 * C.len)) % (2 * C.len)
  let unshift (k : ℕ) : Fin (2 * C.len) := ⟨(k + t₀.val + 1) % (2 * C.len), Nat.mod_lt _ h2len⟩
  have h_un_sh : ∀ x : Fin (2 * C.len), unshift (shift x) = x := by
    intro x
    ext
    simp only [unshift, shift]
    have h1 : (t₀.val + 1) % (2 * C.len) < 2 * C.len := Nat.mod_lt _ h2len
    have h2 : ((x.val + 2 * C.len - (t₀.val + 1) % (2 * C.len)) % (2 * C.len) + t₀.val + 1) % (2 * C.len) =
              ((x.val + 2 * C.len - (t₀.val + 1) % (2 * C.len)) + (t₀.val + 1) % (2 * C.len)) % (2 * C.len) := by
      rw [Nat.add_assoc, Nat.add_mod, Nat.mod_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    rw [h2, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  have h_sh_un : ∀ k < 2 * C.len, shift (unshift k) = k := by
    intro k hk
    simp only [shift, unshift]
    have h1 : (t₀.val + 1) % (2 * C.len) < 2 * C.len := Nat.mod_lt _ h2len
    have hmod : (k + t₀.val + 1) % (2 * C.len) = (k + (t₀.val + 1) % (2 * C.len)) % (2 * C.len) := by
      rw [Nat.add_assoc, Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    rw [hmod]
    by_cases hlt : k + (t₀.val + 1) % (2 * C.len) < 2 * C.len
    · rw [Nat.mod_eq_of_lt hlt]
      have : k + (t₀.val + 1) % (2 * C.len) + 2 * C.len - (t₀.val + 1) % (2 * C.len) = k + 2 * C.len := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have hge : 2 * C.len ≤ k + (t₀.val + 1) % (2 * C.len) := by omega
      have hlt2 : k + (t₀.val + 1) % (2 * C.len) - 2 * C.len < 2 * C.len := by omega
      have hmod2 : (k + (t₀.val + 1) % (2 * C.len)) % (2 * C.len) =
                   k + (t₀.val + 1) % (2 * C.len) - 2 * C.len := by
        rw [← Nat.mod_eq_of_lt hlt2]
        have : k + (t₀.val + 1) % (2 * C.len) = (k + (t₀.val + 1) % (2 * C.len) - 2 * C.len) + 2 * C.len := by omega
        conv_lhs => rw [this, Nat.add_mod_right]
      rw [hmod2]
      have : k + (t₀.val + 1) % (2 * C.len) - 2 * C.len + 2 * C.len - (t₀.val + 1) % (2 * C.len) = k := by omega
      rw [this, Nat.mod_eq_of_lt hk]
  have hsu_ne_sv : shift su ≠ shift sv := by
    intro h
    apply huv
    have h1 := congrArg unshift h
    rw [h_un_sh, h_un_sh] at h1
    rw [h1]
  let a := min (shift su) (shift sv)
  let b := max (shift su) (shift sv)
  have hab : a < b := by
    have : a ≤ b := min_le_max
    have hne : a ≠ b := by
      dsimp [a, b]
      by_cases hle : shift su ≤ shift sv
      · rw [min_eq_left hle, max_eq_right hle]; exact hsu_ne_sv
      · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)]; exact hsu_ne_sv.symm
    omega
  have hb : b < 2 * C.len := max_lt (Nat.mod_lt _ h2len) (Nat.mod_lt _ h2len)
  -- `P` consists of edges `unshift k` for `k ∈ [a, b)`
  let P : Finset (BipartiteEdge n) := (Finset.Ico a b).image (fun k => C.cycEdge (unshift k))
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · -- P ⊆ C.edges.erase (cycEdge t₀)
    intro e he
    simp only [P, Finset.mem_image, Finset.mem_Ico] at he
    rcases he with ⟨k, ⟨hka, hkb⟩, rfl⟩
    rw [Finset.mem_erase]
    refine ⟨?_, C.cycEdge_mem_edges _⟩
    intro heq
    have hu_eq : unshift k = t₀ := C.cycEdge_injective heq
    have hsh := congrArg shift hu_eq
    rw [h_sh_un k (by omega)] at hsh
    -- shift t₀ = 2 * C.len - 1
    have hst0 : shift t₀ = 2 * C.len - 1 := by
      have : unshift (2 * C.len - 1) = t₀ := by
        ext
        simp only [unshift]
        have : 2 * C.len - 1 + t₀.val + 1 = t₀.val + 2 * C.len := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt t₀.isLt]
      rw [← this, h_sh_un (2 * C.len - 1) (by omega)]
    omega
  -- Helper: compute degree of any vertex in `P`
  all_goals
    have hdeg_P : ∀ w : BipartiteVertex n,
        deg P w =
          if h : ∃ s : Fin (2 * C.len), C.cycVtx s = w then
            let p := shift h.choose
            (if a ≤ p ∧ p < b then 1 else 0) + (if a < p ∧ p ≤ b then 1 else 0)
          else 0 := by
      intro w
      by_cases hw : ∃ s : Fin (2 * C.len), C.cycVtx s = w
      · rw [dif_pos hw]
        set s := hw.choose
        have hs : C.cycVtx s = w := hw.choose_spec
        set p := shift s
        have hp_lt : p < 2 * C.len := Nat.mod_lt _ h2len
        have h_inj : Set.InjOn (fun k => C.cycEdge (unshift k)) (Finset.Ico a b : Set ℕ) := by
          intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.coe_Ico, Set.mem_Ico] at hk₁ hk₂
          have h1 := C.cycEdge_injective heq
          have h2 := congrArg shift h1
          rw [h_sh_un k₁ (by omega), h_sh_un k₂ (by omega)] at h2
          exact h2
        unfold deg
        rw [show P = (Finset.Ico a b).image (fun k => C.cycEdge (unshift k)) from rfl]
        rw [Finset.filter_image, Finset.card_image_of_injOn (h_inj.mono (Finset.filter_subset _ _))]
        have hfilt : (Finset.Ico a b).filter (fun k => incident w (C.cycEdge (unshift k))) =
            (if a ≤ p ∧ p < b then {p} else ∅) ∪ (if a < p ∧ p ≤ b then {p - 1} else ∅) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
          rw [← hs, C.incident_cycVtx_cycEdge]
          constructor
          · rintro ⟨⟨hka, hkb⟩, hinc⟩
            have hk_lt : k < 2 * C.len := by omega
            rcases hinc with heq | hnext
            · left
              have hkp : shift (unshift k) = p := by rw [← heq]
              rw [h_sh_un k hk_lt] at hkp
              subst hkp
              simp [hka, hkb]
            · right
              have hnext' : s = unshift (k + 1) := by
                ext
                simp only [unshift] at hnext ⊢
                rw [hnext, Nat.mod_add_mod]
                congr 1; omega
              have hkp : p = k + 1 := by
                have := congrArg shift hnext'
                simpa [p, h_sh_un (k + 1) (by omega)] using this
              have h1 : a < p ∧ p ≤ b := by omega
              simp [h1]; omega
          · intro hmem
            rcases hmem with h1 | h2
            · split_ifs at h1 with hc
              · rw [Finset.mem_singleton] at h1
                subst h1
                refine ⟨hc, Or.inl ?_⟩
                exact (h_un_sh s).symm
              · simp at h1
            · split_ifs at h2 with hc
              · rw [Finset.mem_singleton] at h2
                subst h2
                refine ⟨⟨by omega, by omega⟩, Or.inr ?_⟩
                have hs_eq : s = unshift p := (h_un_sh s).symm
                rw [hs_eq]
                simp only [unshift]
                rw [Nat.mod_add_mod]
                congr 1; omega
              · simp at h2
        rw [hfilt, Finset.card_union_of_disjoint]
        · by_cases h1 : a ≤ p ∧ p < b <;> by_cases h2 : a < p ∧ p ≤ b <;> simp [h1, h2]
        · by_cases h1 : a ≤ p ∧ p < b <;> by_cases h2 : a < p ∧ p ≤ b <;> simp [h1, h2] <;> omega
      · rw [dif_neg hw]
        unfold deg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he hinc
        have heC : e ∈ C.edges := by
          simp only [P, Finset.mem_image] at he
          rcases he with ⟨k, _, rfl⟩
          exact C.cycEdge_mem_edges _
        have hpos : 0 < deg C.edges w := by
          unfold deg
          exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heC, hinc⟩⟩
        rw [← C.mem_vertices_iff] at hpos
        exact hw (C.cycVtx_surj hpos)
  · -- Odd (deg P (cycVtx su))
    rw [hdeg_P, dif_pos ⟨su, rfl⟩]
    dsimp only
    generalize_proofs hp
    have hch : hp.choose = su := C.cycVtx_injective hp.choose_spec
    rw [hch]
    by_cases hle : shift su ≤ shift sv
    · have ha : a = shift su := min_eq_left hle
      have hb' : b = shift sv := max_eq_right hle
      have h1 : a ≤ shift su ∧ shift su < b := by omega
      have h2 : ¬ (a < shift su ∧ shift su ≤ b) := by omega
      simp [h1, h2]
    · have ha : a = shift sv := min_eq_right (le_of_not_ge hle)
      have hb' : b = shift su := max_eq_left (le_of_not_ge hle)
      have h1 : ¬ (a ≤ shift su ∧ shift su < b) := by omega
      have h2 : a < shift su ∧ shift su ≤ b := by omega
      simp [h1, h2]
  · -- Odd (deg P (cycVtx sv))
    rw [hdeg_P, dif_pos ⟨sv, rfl⟩]
    dsimp only
    generalize_proofs hp
    have hch : hp.choose = sv := C.cycVtx_injective hp.choose_spec
    rw [hch]
    by_cases hle : shift su ≤ shift sv
    · have ha : a = shift su := min_eq_left hle
      have hb' : b = shift sv := max_eq_right hle
      have h1 : ¬ (a ≤ shift sv ∧ shift sv < b) := by omega
      have h2 : a < shift sv ∧ shift sv ≤ b := by omega
      simp [h1, h2]
    · have ha : a = shift sv := min_eq_right (le_of_not_ge hle)
      have hb' : b = shift su := max_eq_left (le_of_not_ge hle)
      have h1 : a ≤ shift sv ∧ shift sv < b := by omega
      have h2 : ¬ (a < shift sv ∧ shift sv ≤ b) := by omega
      simp [h1, h2]
  · -- Even (deg P w) for w ≠ u, w ≠ v
    intro w hwu hwv
    rw [hdeg_P]
    split_ifs with hw
    · set s := hw.choose
      have hs : C.cycVtx s = w := hw.choose_spec
      have hsu : shift s ≠ shift su := by
        intro h; apply hwu; rw [← hs]
        have := congrArg unshift h; rw [h_un_sh, h_un_sh] at this; rw [this]
      have hsv : shift s ≠ shift sv := by
        intro h; apply hwv; rw [← hs]
        have := congrArg unshift h; rw [h_un_sh, h_un_sh] at this; rw [this]
      have hne_a : shift s ≠ a := by
        dsimp [a]; by_cases h : shift su ≤ shift sv
        · rw [min_eq_left h]; exact hsu
        · rw [min_eq_right (le_of_not_ge h)]; exact hsv
      have hne_b : shift s ≠ b := by
        dsimp [b]; by_cases h : shift su ≤ shift sv
        · rw [max_eq_right h]; exact hsv
        · rw [max_eq_left (le_of_not_ge h)]; exact hsu
      by_cases hin : a < shift s ∧ shift s < b
      · have h1 : a ≤ shift s ∧ shift s < b := ⟨by omega, hin.2⟩
        have h2 : a < shift s ∧ shift s ≤ b := ⟨hin.1, by omega⟩
        simp [h1, h2]
      · have h1 : ¬ (a ≤ shift s ∧ shift s < b) := by omega
        have h2 : ¬ (a < shift s ∧ shift s ≤ b) := by omega
        simp [h1, h2]
    · exact ⟨0, rfl⟩

end SimpleCycle

/-- An edge set `E ⊆ K_{n,n}` is acyclic (a forest) iff it contains no simple cycle. -/
def Acyclic {n : ℕ} (E : Finset (BipartiteEdge n)) : Prop :=
  ¬ ∃ C : SimpleCycle n, C.edges ⊆ E

lemma acyclic_mono {n : ℕ} {E₁ E₂ : Finset (BipartiteEdge n)}
    (hsub : E₁ ⊆ E₂) (h : Acyclic E₂) : Acyclic E₁ :=
  fun ⟨C, hC⟩ => h ⟨C, hC.trans hsub⟩

/-- An erasure pattern `E ⊆ [n] × [n]` is information-theoretically recoverable for
`MR(n, n, a = 1, b = 1, h)` iff it contains an acyclic subset `E' ⊆ E` with
`|E| ≤ |E'| + h` (equivalently, its local graphic-matroid rank is at least `|E| - h`). -/
def RecoverablePattern (n h : ℕ) (E : Finset (BipartiteEdge n)) : Prop :=
  ∃ E' ⊆ E, Acyclic E' ∧ E.card ≤ E'.card + h

/-- A vector `w : Fin n × Fin n → F` is a codeword of the `(n, n, 1, 1, h)` grid code
with global parity-check rows `g : Fin h → Fin n × Fin n → F` iff every row sum is `0`,
every column sum is `0`, and every global parity inner product is `0`. -/
def IsCodeword (n h : ℕ) (F : Type*) [CommRing F]
    (g : Fin h → BipartiteEdge n → F) (w : BipartiteEdge n → F) : Prop :=
  (∀ i : Fin n, ∑ j : Fin n, w (i, j) = 0) ∧
  (∀ j : Fin n, ∑ i : Fin n, w (i, j) = 0) ∧
  (∀ t : Fin h, ∑ e : BipartiteEdge n, g t e * w e = 0)

/-- The `(n, n, 1, 1, h)` grid code over `F` with global parity-check rows `g` is
maximally recoverable iff every information-theoretically recoverable erasure pattern `E`
is uniquely recoverable (equivalently, no nonzero codeword is supported on `E`, i.e., the
columns of the parity-check matrix indexed by `E` are linearly independent over `F`). -/
def IsMRGridCode (n h : ℕ) (F : Type*) [Field F]
    (g : Fin h → BipartiteEdge n → F) : Prop :=
  ∀ E : Finset (BipartiteEdge n), RecoverablePattern n h E →
    ∀ w : BipartiteEdge n → F,
      (∀ e, e ∉ E → w e = 0) →
      IsCodeword n h F g w →
      ∀ e, w e = 0

end MrGridH2
