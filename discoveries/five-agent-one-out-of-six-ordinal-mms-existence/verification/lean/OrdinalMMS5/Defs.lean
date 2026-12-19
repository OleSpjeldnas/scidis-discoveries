import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace OrdinalMMS5

open Finset BigOperators

section BasicDefs

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Additive valuation of a bundle `S : Finset M`. -/
def bundleVal (v : M → ℝ) (S : Finset M) : ℝ :=
  ∑ g ∈ S, v g

/-- A complete `k`-partition of `M` (empty bundles allowed, every good allocated to exactly one bundle). -/
def IsPartition (k : ℕ) (A : Fin k → Finset M) : Prop :=
  (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (Finset.univ.biUnion A = Finset.univ)

/-- Bundle `j` induced by a total assignment `p : M → Fin d`. -/
def assignBundle {d : ℕ} (p : M → Fin d) (j : Fin d) : Finset M :=
  Finset.univ.filter (fun g => p g = j)

lemma isPartition_assignBundle {d : ℕ} (p : M → Fin d) :
    IsPartition d (assignBundle p) := by
  constructor
  · intro i j hij
    rw [Finset.disjoint_left]
    intro g hgi hgj
    simp only [assignBundle, Finset.mem_filter, Finset.mem_univ, true_and] at hgi hgj
    exact hij (hgi.symm.trans hgj)
  · ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, assignBundle, Finset.mem_filter, true_and,
      iff_true]
    exact ⟨p g, rfl⟩

/-- Every `IsPartition d P` arises from an assignment `p : M → Fin d`. -/
lemma exists_assign_of_isPartition {d : ℕ} {P : Fin d → Finset M} (hP : IsPartition d P) :
    ∃ p : M → Fin d, ∀ j, assignBundle p j = P j := by
  have hex : ∀ g : M, ∃ j : Fin d, g ∈ P j := by
    intro g
    have hg : g ∈ Finset.univ.biUnion P := by rw [hP.2]; exact Finset.mem_univ g
    simpa [Finset.mem_biUnion] using hg
  choose p hp using hex
  refine ⟨p, fun j => ?_⟩
  ext g
  simp only [assignBundle, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hpg
    rw [← hpg]
    exact hp g
  · intro hgj
    by_contra hne
    exact Finset.disjoint_left.mp (hP.1 (p g) j hne) (hp g) hgj

/-- The 1-out-of-`d` maximin share `MMS^d(v, M)` for a valuation `v` on finite goods `M`. -/
noncomputable def mms (v : M → ℝ) (d : ℕ) (hd : 0 < d) : ℝ :=
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  Finset.univ.sup' Finset.univ_nonempty (fun p : M → Fin d =>
    Finset.univ.inf' Finset.univ_nonempty (fun j : Fin d => bundleVal v (assignBundle p j)))

/-- There exists a `d`-partition achieving `mms v d hd` on every bundle. -/
lemma exists_mms_partition (v : M → ℝ) (d : ℕ) (hd : 0 < d) :
    ∃ P : Fin d → Finset M, IsPartition d P ∧ ∀ j : Fin d, mms v d hd ≤ bundleVal v (P j) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : M → Fin d =>
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin d => bundleVal v (assignBundle p j)))
  refine ⟨assignBundle p, isPartition_assignBundle p, fun j => ?_⟩
  change Finset.univ.sup' Finset.univ_nonempty _ ≤ _
  rw [hp]
  exact Finset.inf'_le (f := fun j : Fin d => bundleVal v (assignBundle p j)) (Finset.mem_univ j)

/-- Any `d`-partition with all bundles `≥ t` witnesses `t ≤ mms v d hd`. -/
lemma le_mms_of_partition (v : M → ℝ) (d : ℕ) (hd : 0 < d)
    {P : Fin d → Finset M} (hP : IsPartition d P) {t : ℝ}
    (ht : ∀ j : Fin d, t ≤ bundleVal v (P j)) :
    t ≤ mms v d hd := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨p, hp⟩ := exists_assign_of_isPartition hP
  have hinf : t ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin d => bundleVal v (assignBundle p j)) := by
    rw [Finset.le_inf'_iff]
    intro j _
    rw [hp j]
    exact ht j
  exact hinf.trans (Finset.le_sup' (f := fun p : M → Fin d =>
    Finset.univ.inf' Finset.univ_nonempty (fun j : Fin d => bundleVal v (assignBundle p j)))
    (Finset.mem_univ p))

lemma mms_nonneg (v : M → ℝ) (hv : ∀ g, 0 ≤ v g) (d : ℕ) (hd : 0 < d) :
    0 ≤ mms v d hd := by
  let P : Fin d → Finset M := fun j => if j.val = 0 then Finset.univ else ∅
  have hP : IsPartition d P := by
    constructor
    · intro i j hij
      by_cases hi : i.val = 0
      · have hj : j.val ≠ 0 := fun h => hij (Fin.ext (hi.trans h.symm))
        simp [P, hi, hj]
      · simp [P, hi]
    · ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨0, hd⟩, by simp [P]⟩
  exact le_mms_of_partition v d hd hP (fun j => Finset.sum_nonneg (fun g _ => hv g))

lemma sum_partition_eq_univ {k : ℕ} (v : M → ℝ) {A : Fin k → Finset M} (hA : IsPartition k A) :
    ∑ i : Fin k, bundleVal v (A i) = ∑ g : M, v g := by
  unfold bundleVal
  rw [← Finset.sum_biUnion (fun i _ j _ hij => hA.1 i j hij), hA.2]

end BasicDefs

/-! ## Normalized Unit-Witness Ordered Instances -/

/-- An ordered valuation on `Fin m`: nonnegative, nonincreasing (`g 0 ≥ g 1 ≥ ... ≥ g (m-1)`),
    and admits a `d`-partition into unit cells (each of value exactly `1`). -/
structure UnitWitness (m d : ℕ) where
  val : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ val i
  antitone : Antitone val
  cell : Fin d → Finset (Fin m)
  cell_part : IsPartition d cell
  cell_val : ∀ j, bundleVal val (cell j) = 1

lemma UnitWitness.total_val {m d : ℕ} (w : UnitWitness m d) :
    ∑ i : Fin m, w.val i = (d : ℝ) := by
  rw [← sum_partition_eq_univ w.val w.cell_part]
  simp [w.cell_val]

/-- Given a valuation `v` with `0 < mms v d hd`, there exists a dominated valuation `w ≤ v`
    that has a `d`-partition with every cell of value exactly `1` (after scaling by `1 / mms`). -/
lemma exists_unit_dominated {M : Type*} [Fintype M] [DecidableEq M]
    (v : M → ℝ) (hv : ∀ g, 0 ≤ v g) (d : ℕ) (hd : 0 < d) (hmms : 0 < mms v d hd) :
    ∃ (v' : M → ℝ) (C : Fin d → Finset M),
      (∀ g, 0 ≤ v' g) ∧
      (∀ g, v' g ≤ v g / mms v d hd) ∧
      IsPartition d C ∧
      (∀ j, bundleVal v' (C j) = 1) := by
  obtain ⟨C, hCpart, hCval⟩ := exists_mms_partition v d hd
  obtain ⟨p, hp⟩ := exists_assign_of_isPartition hCpart
  let v' : M → ℝ := fun g => v g / bundleVal v (C (p g))
  have hCpos : ∀ j, 0 < bundleVal v (C j) := fun j => lt_of_lt_of_le hmms (hCval j)
  refine ⟨v', C, ?_, ?_, hCpart, ?_⟩
  · intro g
    exact div_nonneg (hv g) (le_of_lt (hCpos (p g)))
  · intro g
    exact div_le_div_of_nonneg_left (hv g) hmms (hCval (p g))
  · intro j
    unfold bundleVal v'
    have hmem : ∀ g ∈ C j, p g = j := by
      intro g hg
      rw [← hp j] at hg
      simpa [assignBundle] using hg
    calc ∑ g ∈ C j, v g / bundleVal v (C (p g))
        = ∑ g ∈ C j, v g / bundleVal v (C j) := by
          refine Finset.sum_congr rfl fun g hg => ?_
          rw [hmem g hg]
      _ = (∑ g ∈ C j, v g) / bundleVal v (C j) := (Finset.sum_div _ _ _).symm
      _ = 1 := div_self (ne_of_gt (hCpos j))

/-- Bouveret–Lemaître ordered-instance reduction:
    If every ordered instance on `Fin m` with `n` agents having `UnitWitness m d`
    admits an `n`-partition giving each agent value `≥ 1`, then EVERY instance on an arbitrary
    finite set `M` with arbitrary nonnegative additive valuations admits a `1`-out-of-`d` MMS allocation. -/
theorem reduce_to_ordered_unit_witness {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (h_ord : ∀ (m : ℕ) (w : Fin n → UnitWitness m d),
      ∃ A : Fin n → Finset (Fin m), IsPartition n A ∧
        ∀ i : Fin n, 1 ≤ bundleVal (w i).val (A i)) :
    ∀ {M : Type*} [Fintype M] [DecidableEq M]
      (v : Fin n → M → ℝ) (hv : ∀ i g, 0 ≤ v i g),
      ∃ A : Fin n → Finset M, IsPartition n A ∧
        ∀ i : Fin n, mms (v i) d hd ≤ bundleVal (v i) (A i) := by
  intro M _ _ v hv
  -- Split agents into those with `mms > 0` and those with `mms = 0`.
  -- Actually, if ANY agent has `mms = 0`, we can just replace their valuation by any dummy
  -- unit witness (or give them `∅` and solve for the rest — even simpler: if ALL agents have
  -- `mms > 0`, apply `h_ord`; if some agent has `mms = 0`, we can handle `mms = 0` by induction
  -- on the number of zero-MMS agents, or even simpler: if `Fintype.card M < d`, then EVERY agent
  -- has `mms = 0`, so any partition works! If `Fintype.card M ≥ d`, any agent with `mms = 0`
  -- can be assigned a dummy unit witness putting 1 on the first `d` goods and 0 on the rest!).
  by_cases hcard : Fintype.card M < d
  · -- When `|M| < d`, every `d`-partition has an empty bundle, so `mms (v i) d hd = 0` for all `i`.
    have hmms0 : ∀ i, mms (v i) d hd ≤ 0 := by
      intro i
      obtain ⟨P, hP, hPval⟩ := exists_mms_partition (v i) d hd
      -- By pigeonhole, some `P j` is empty since `∑ |P j| = |M| < d`.
      have hsum : ∑ j : Fin d, (P j).card = Fintype.card M := by
        rw [← Finset.card_biUnion (fun a _ b _ hab => hP.1 a b hab), hP.2, Finset.card_univ]
      have hex0 : ∃ j : Fin d, P j = ∅ := by
        by_contra hall
        push_neg at hall
        have hge : ∀ j : Fin d, 1 ≤ (P j).card := fun j =>
          Nat.succ_le_of_lt (Finset.card_pos.mpr (hall j))
        have hle : d ≤ ∑ j : Fin d, (P j).card := by
          calc d = ∑ _j : Fin d, 1 := by simp
            _ ≤ ∑ j : Fin d, (P j).card := Finset.sum_le_sum (fun j _ => hge j)
        omega
      obtain ⟨j, hj⟩ := hex0
      have := hPval j
      simp [bundleVal, hj] at this
      exact this
    let A : Fin n → Finset M := fun i => if i.val = 0 then Finset.univ else ∅
    refine ⟨A, ?_, fun i => (hmms0 i).trans (Finset.sum_nonneg fun g _ => hv i g)⟩
    constructor
    · intro i j hij
      by_cases hi : i.val = 0
      · have hj : j.val ≠ 0 := fun h => hij (Fin.ext (hi.trans h.symm))
        simp [A, hi, hj]
      · simp [A, hi]
    · ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨0, hn⟩, by simp [A]⟩
  · push_neg at hcard
    set m := Fintype.card M
    -- Fix a bijection `e : Fin m ≃ M`.
    let e : Fin m ≃ M := (Fintype.equivFin M).symm
    -- For each agent `i`, construct a `UnitWitness m d` `w i` and a permutation `π i : Equiv.Perm (Fin m)`
    -- such that `(w i).val k` is the `k`-th largest value of a dominated scaled valuation `v'_i`,
    -- and if `mms (v i) d hd > 0`, then `mms (v i) d hd * (w i).val k ≤ v i (e (π i k))`.
    have h_agent : ∀ i : Fin n, ∃ (wi : UnitWitness m d) (πi : Equiv.Perm (Fin m)),
        0 < mms (v i) d hd → ∀ k : Fin m, mms (v i) d hd * wi.val k ≤ v i (e (πi k)) := by
      intro i
      by_cases hpos : 0 < mms (v i) d hd
      · obtain ⟨v', C, hv'0, hv'le, hCpart, hCval⟩ := exists_unit_dominated (v i) (hv i) d hd hpos
        -- Pull back `v'` to `Fin m` via `e`, then sort in nonincreasing order via `Tuple.sort` on `-v' ∘ e`.
        let u : Fin m → ℝ := fun k => v' (e k)
        let σ : Equiv.Perm (Fin m) := Tuple.sort (fun k => -u k)
        have hanti : Antitone (u ∘ σ) := by
          intro a b hab
          have hmono := Tuple.monotone_sort (fun k => -u k) hab
          simpa [Function.comp] using neg_le_neg hmono
        -- Transport partition `C` to `Fin m` via `σ.symm ∘ e.symm`.
        let φ : M ≃ Fin m := e.symm.trans σ.symm
        let C' : Fin d → Finset (Fin m) := fun j => (C j).map φ.toEmbedding
        have hC'part : IsPartition d C' := by
          constructor
          · intro a b hab
            rw [Finset.disjoint_left]
            intro k hka hkb
            obtain ⟨ga, hga, rfl⟩ := Finset.mem_map.mp hka
            obtain ⟨gb, hgb, hEq⟩ := Finset.mem_map.mp hkb
            have hgab : ga = gb := φ.injective hEq.symm
            subst hgab
            exact Finset.disjoint_left.mp (hCpart.1 a b hab) hga hgb
          · ext k
            simp only [Finset.mem_biUnion, Finset.mem_univ, C', Finset.mem_map,
              Equiv.toEmbedding_apply, true_and, iff_true]
            have hg : φ.symm k ∈ Finset.univ.biUnion C := by rw [hCpart.2]; exact Finset.mem_univ _
            obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hg
            exact ⟨j, φ.symm k, hj, by simp⟩
        have hC'val : ∀ j, bundleVal (u ∘ σ) (C' j) = 1 := by
          intro j
          unfold bundleVal C'
          rw [Finset.sum_map]
          have hcomp : ∀ g ∈ C j, (u ∘ σ) (φ.toEmbedding g) = v' g := by
            intro g _
            simp [Function.comp, u, φ]
          rw [Finset.sum_congr rfl hcomp]
          exact hCval j
        refine ⟨⟨u ∘ σ, fun k => hv'0 (e (σ k)), hanti, C', hC'part, hC'val⟩, σ, fun _ k => ?_⟩
        have hle := hv'le (e (σ k))
        have hmul := (le_div_iff₀ hpos).mp hle
        change mms (v i) d hd * v' (e (σ k)) ≤ v i (e (σ k))
        linarith
      · -- `mms (v i) d hd = 0`: build a dummy `UnitWitness m d` putting `1` on `0..d-1` and `0` on `d..m-1`.
        let val0 : Fin m → ℝ := fun k => if k.val < d then 1 else 0
        let cell0 : Fin d → Finset (Fin m) := fun j =>
          if j.val = 0 then {⟨0, lt_of_lt_of_le hd hcard⟩} ∪ Finset.univ.filter (fun k : Fin m => d ≤ k.val)
          else {⟨j.val, lt_of_lt_of_le j.isLt hcard⟩}
        have hcell0_part : IsPartition d cell0 := by
          constructor
          · intro a b hab
            rw [Finset.disjoint_left]
            intro k hka hkb
            by_cases ha : a.val = 0
            · have hb : b.val ≠ 0 := fun h => hab (Fin.ext (ha.trans h.symm))
              simp only [cell0, ha, ↓reduceIte, hb, Finset.mem_union, Finset.mem_singleton,
                Finset.mem_filter, Finset.mem_univ, true_and] at hka hkb
              rcases hka with rfl | hkd
              · exact hb (congrArg Fin.val hkb).symm
              · exact not_lt.mpr hkd (by rw [hkb]; exact b.isLt)
            · by_cases hb : b.val = 0
              · simp only [cell0, ha, ↓reduceIte, hb, Finset.mem_union, Finset.mem_singleton,
                  Finset.mem_filter, Finset.mem_univ, true_and] at hka hkb
                rcases hkb with rfl | hkd
                · exact ha (by have := congrArg Fin.val hka; simpa using this.symm)
                · exact not_lt.mpr hkd (by rw [hka]; exact a.isLt)
              · simp only [cell0, ha, hb, ↓reduceIte, Finset.mem_singleton] at hka hkb
                exact hab (Fin.ext (by
                  have := congrArg Fin.val (hka.symm.trans hkb)
                  simpa using this))
          · ext k
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
            by_cases hk : k.val < d
            · refine ⟨⟨k.val, hk⟩, ?_⟩
              by_cases hk0 : k.val = 0
              · simp [cell0, hk0]; left; exact Fin.ext hk0
              · simp [cell0, hk0]
            · refine ⟨⟨0, hd⟩, ?_⟩
              simp [cell0, not_lt.mp hk]
        have hcell0_val : ∀ j, bundleVal val0 (cell0 j) = 1 := by
          intro j
          unfold bundleVal cell0
          by_cases hj : j.val = 0
          · simp only [hj, ↓reduceIte]
            rw [Finset.sum_union]
            · have h0 : val0 ⟨0, lt_of_lt_of_le hd hcard⟩ = 1 := by simp [val0, hd]
              have hrest : ∑ x ∈ Finset.univ.filter (fun k : Fin m => d ≤ k.val), val0 x = 0 :=
                Finset.sum_eq_zero fun x hx => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                  simp [val0, not_lt.mpr hx]
              simp [h0, hrest]
            · rw [Finset.disjoint_singleton_left]
              simp [not_le.mpr hd]
          · rw [if_neg hj, Finset.sum_singleton]
            simp [val0, j.isLt]
        refine ⟨⟨val0, fun k => by simp only [val0]; split_ifs <;> norm_num, ?_, cell0, hcell0_part, hcell0_val⟩,
          Equiv.refl _, fun hpos' => (hpos hpos').elim⟩
        intro a b hab
        simp only [val0]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; have : a.val ≤ b.val := hab; omega
        · norm_num
        · exact le_rfl
    choose w π hπ using h_agent
    -- Apply `h_ord` to the ordered unit-witness profile `w`.
    obtain ⟨A_ord, hA_part, hA_val⟩ := h_ord m w
    -- Now reconstruct an allocation `A_real : Fin n → Finset M` via the Bouveret–Lemaître
    -- picking-sequence simulation: process ranks `r = 0, 1, ..., m-1` in order;
    -- the unique agent `i` owning rank `r` in `A_ord` picks their favorite remaining good in `M`!
    -- Since at step `r` only `r` goods have been taken, at least one of `{e (π i 0), ..., e (π i r)}`
    -- is still available, so agent `i` gets a good of value `≥ mms (v i) * (w i).val r`!
    obtain ⟨owner, howner⟩ := exists_assign_of_isPartition hA_part
    -- Define the picking sequence recursively on `r : ℕ` (for `r ≤ m`).
    -- State at step `r`: remaining goods `rem : Finset M` with `rem.card = m - r`,
    -- and partial allocation `alloc : Fin n → Finset M`.
    have h_pick : ∀ (r : ℕ) (hr : r ≤ m),
        ∃ (alloc : Fin n → Finset M) (rem : Finset M),
          (∀ i j, i ≠ j → Disjoint (alloc i) (alloc j)) ∧
          (∀ i, Disjoint (alloc i) rem) ∧
          (Finset.univ.biUnion alloc ∪ rem = Finset.univ) ∧
          rem.card = m - r ∧
          (∀ i, 0 < mms (v i) d hd →
            ∑ k ∈ (A_ord i).filter (fun k : Fin m => k.val < r), mms (v i) d hd * (w i).val k
              ≤ bundleVal (v i) (alloc i)) := by
      intro r
      induction r with
      | zero =>
        intro _
        refine ⟨fun _ => ∅, Finset.univ, fun _ _ _ => Finset.disjoint_empty_left _,
          fun _ => Finset.disjoint_empty_left _, by simp, by simp [m], fun i _ => ?_⟩
        simp [bundleVal]
      | succ r ih =>
        intro hrm
        obtain ⟨alloc, rem, hdisj, hrem_disj, hunion, hcard_rem, hval⟩ := ih (Nat.le_of_succ_le hrm)
        let k0 : Fin m := ⟨r, hrm⟩
        let i0 : Fin n := owner k0
        -- Among the top `r + 1` goods of agent `i0`, namely `S = {e (π i0 k) | k.val ≤ r}`,
        -- since `|S| = r + 1` and `|Finset.univ \ rem| = r`, some good `g* ∈ S ∩ rem` exists!
        let S : Finset M := (Finset.univ.filter (fun k : Fin m => k.val ≤ r)).image (fun k => e (π i0 k))
        have hS_card : S.card = r + 1 := by
          rw [Finset.card_image_of_injective _ (fun a b h => (π i0).injective (e.injective h))]
          have : (Finset.univ.filter (fun k : Fin m => k.val ≤ r)) =
              (Finset.range (r + 1)).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hrm⟩) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hk; exact ⟨k.val, Nat.lt_succ_of_le hk, Fin.ext rfl⟩
            · rintro ⟨a, ha, rfl⟩; exact Nat.lt_succ_iff.mp ha
          rw [this, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        have hne_inter : (S ∩ rem).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hdisj_sr : Disjoint S rem := Finset.disjoint_iff_inter_eq_empty.mpr hempty
          have hle := Finset.card_le_univ (S ∪ rem)
          rw [Finset.card_union_of_disjoint hdisj_sr, hS_card, hcard_rem] at hle
          change r + 1 + (m - r) ≤ m at hle
          omega
        obtain ⟨gstar, hgstar⟩ := hne_inter
        obtain ⟨hgS, hgrem⟩ := Finset.mem_inter.mp hgstar
        obtain ⟨kstar, hkstar_le, rfl⟩ := Finset.mem_image.mp hgS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkstar_le
        -- Assign `gstar = e (π i0 kstar)` to `i0` and remove it from `rem`.
        let alloc' : Fin n → Finset M := Function.update alloc i0 (insert (e (π i0 kstar)) (alloc i0))
        let rem' : Finset M := rem.erase (e (π i0 kstar))
        refine ⟨alloc', rem', ?_, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          by_cases ha : a = i0
          · subst ha
            have hb : b ≠ i0 := hab.symm
            simp only [alloc', Function.update_self, Function.update_of_ne hb,
              Finset.disjoint_insert_left]
            exact ⟨Finset.disjoint_right.mp (hrem_disj b) hgrem, hdisj i0 b hab⟩
          · by_cases hb : b = i0
            · subst hb
              simp only [alloc', Function.update_self, Function.update_of_ne ha,
                Finset.disjoint_insert_right]
              exact ⟨Finset.disjoint_right.mp (hrem_disj a) hgrem, hdisj a i0 hab⟩
            · simp only [alloc', Function.update_of_ne ha, Function.update_of_ne hb]
              exact hdisj a b hab
        · intro a
          by_cases ha : a = i0
          · subst ha
            simp only [alloc', Function.update_self, rem', Finset.disjoint_insert_left]
            exact ⟨Finset.notMem_erase _ _,
              (hrem_disj i0).mono_right (Finset.erase_subset _ _)⟩
          · simp only [alloc', Function.update_of_ne ha, rem']
            exact (hrem_disj a).mono_right (Finset.erase_subset _ _)
        · ext x
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          by_cases hx : x = e (π i0 kstar)
          · subst hx
            exact Or.inl ⟨i0, by simp [alloc']⟩
          · have hx_old : x ∈ Finset.univ.biUnion alloc ∪ rem := by rw [hunion]; exact Finset.mem_univ x
            rcases Finset.mem_union.mp hx_old with hxa | hxr
            · obtain ⟨a, _, hxa⟩ := Finset.mem_biUnion.mp hxa
              refine Or.inl ⟨a, ?_⟩
              by_cases ha : a = i0
              · subst ha; simp [alloc', hxa]
              · simp [alloc', ha, hxa]
            · exact Or.inr (Finset.mem_erase.mpr ⟨hx, hxr⟩)
        · rw [Finset.card_erase_of_mem hgrem, hcard_rem]
          omega
        · intro i hpos
          have hfilt : (A_ord i).filter (fun k : Fin m => k.val < r + 1) =
              if i = i0 then insert k0 ((A_ord i).filter (fun k : Fin m => k.val < r))
              else (A_ord i).filter (fun k : Fin m => k.val < r) := by
            ext k
            have hk0_mem : k0 ∈ A_ord i ↔ i = i0 := by
              rw [← howner i]
              simp [assignBundle, i0, eq_comm]
            split_ifs with hi
            · subst hi
              simp only [Finset.mem_filter, Finset.mem_insert, Nat.lt_succ_iff]
              constructor
              · rintro ⟨hkA, hkle⟩
                rcases eq_or_lt_of_le hkle with hkeq | hklt
                · exact Or.inl (Fin.ext hkeq)
                · exact Or.inr ⟨hkA, hklt⟩
              · rintro (rfl | ⟨hkA, hklt⟩)
                · exact ⟨hk0_mem.mpr rfl, le_rfl⟩
                · exact ⟨hkA, le_of_lt hklt⟩
            · simp only [Finset.mem_filter, Nat.lt_succ_iff]
              constructor
              · rintro ⟨hkA, hkle⟩
                rcases eq_or_lt_of_le hkle with hkeq | hklt
                · exfalso
                  have : k = k0 := Fin.ext hkeq
                  rw [this] at hkA
                  exact hi (hk0_mem.mp hkA)
                · exact ⟨hkA, hklt⟩
              · rintro ⟨hkA, hklt⟩
                exact ⟨hkA, le_of_lt hklt⟩
          rw [hfilt]
          by_cases hi : i = i0
          · subst hi
            simp only [↓reduceIte, alloc', Function.update_self]
            have hk0_not : k0 ∉ (A_ord i0).filter (fun k : Fin m => k.val < r) := by
              simp [k0]
            have hg_not : e (π i0 kstar) ∉ alloc i0 :=
              Finset.disjoint_right.mp (hrem_disj i0) hgrem
            rw [Finset.sum_insert hk0_not]
            unfold bundleVal
            rw [Finset.sum_insert hg_not]
            have hstep : mms (v i0) d hd * (w i0).val k0 ≤ v i0 (e (π i0 kstar)) := by
              have hmono : (w i0).val k0 ≤ (w i0).val kstar := (w i0).antitone hkstar_le
              calc mms (v i0) d hd * (w i0).val k0
                  ≤ mms (v i0) d hd * (w i0).val kstar :=
                    mul_le_mul_of_nonneg_left hmono (le_of_lt hpos)
                _ ≤ v i0 (e (π i0 kstar)) := hπ i0 hpos kstar
            have hprev := hval i0 hpos
            unfold bundleVal at hprev
            linarith
          · simp only [hi, ↓reduceIte, alloc', Function.update_of_ne hi]
            exact hval i hpos
    obtain ⟨alloc, rem, hdisj, _, hunion, hcard_rem, hval⟩ := h_pick m le_rfl
    have hrem_empty : rem = ∅ := Finset.card_eq_zero.mp (by simpa using hcard_rem)
    rw [hrem_empty, Finset.union_empty] at hunion
    refine ⟨alloc, ⟨hdisj, hunion⟩, fun i => ?_⟩
    by_cases hpos : 0 < mms (v i) d hd
    · have hfilt_all : (A_ord i).filter (fun k : Fin m => k.val < m) = A_ord i := by
        ext k; simp
      have hv_i := hval i hpos
      rw [hfilt_all, ← Finset.mul_sum] at hv_i
      have h1 : 1 ≤ ∑ k ∈ A_ord i, (w i).val k := hA_val i
      calc mms (v i) d hd = mms (v i) d hd * 1 := (mul_one _).symm
        _ ≤ mms (v i) d hd * ∑ k ∈ A_ord i, (w i).val k :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
        _ ≤ bundleVal (v i) (alloc i) := hv_i
    · have hmms0 : mms (v i) d hd ≤ 0 := not_lt.mp hpos
      exact hmms0.trans (Finset.sum_nonneg fun g _ => hv i g)

end OrdinalMMS5
