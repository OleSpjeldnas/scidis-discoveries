import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Private-prime links

Formalizes the combinatorial and number-theoretic properties of private-prime links
used in Sections 4, 5, and 6 of the reduction:

* Chinese Remainder Theorem helper on `ℤ` for pairwise coprime moduli (`crt_exists_int`,
  `crt_list_exists_int`).
* `LinkSpec`: a link with `k ≥ 2` distinct endpoints, base modulus `m ≥ 1`,
  fresh prime `q > k` coprime to `m`, and designated endpoint `d : Fin k`.
* `LinkPlacement`: blocker counts (`k - 1` at `d`, `q - 1` at each `e ≠ d`) with
  assigned phases mod `m * q` that are pairwise distinct within each endpoint.
* `link_residue_count_dvd`: if at each day `z` of residue `r` mod `m` (with fixed
  residue mod `L`, `gcd(L, q) = 1`) the number of due blockers of the link is constant
  across `z mod q`, then `q` divides the total count of link blockers using base residue `r`.
* `link_sync_of_single_residue`: if each endpoint uses only one base residue mod `m`,
  then ALL endpoints use the same base residue.
* `link_sync_pair`: for `k = 2`, synchronization holds unconditionally without the
  single-residue hypothesis.
* `link_unique_vacancy`: at a synchronized residue `r`, for every endpoint `e` there is
  a private value `v : Fin q` where `e` is the unique endpoint of the link left free.
* `link_complementary_placement`: explicit converse construction partitioning `Fin q`
  into free sets of size `q - k + 1` (at `d`) and `1` (at each `e ≠ d`).
* `same_base_disjoint_of_coprime`: two blockers with periods `m * q₁` and `m * q₂`
  (`gcd(q₁, q₂) = 1`, `gcd(m, q₁) = 1`, `gcd(m, q₂) = 1`) in the same column cannot
  share a base residue mod `m`.
-/

namespace UnaryPinwheel

/-! ## Chinese Remainder Theorem helpers over ℤ -/

/-- Two-modulus CRT on `ℤ`: if `Nat.Coprime a b` and `a, b > 0`, any pair of residues
    `r₁, r₂ : ℤ` is realized simultaneously by some `z : ℤ`. -/
lemma crt_two_int {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b) (hcop : Nat.Coprime a b)
    (r₁ r₂ : ℤ) :
    ∃ z : ℤ, z % (a : ℤ) = r₁ % (a : ℤ) ∧ z % (b : ℤ) = r₂ % (b : ℤ) := by
  have hgcd : (a : ℤ).gcd (b : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hcop
  have hbez : (a : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) + (b : ℤ) * Int.gcdB (a : ℤ) (b : ℤ) = 1 := by
    have h := Int.gcd_eq_gcd_ab (a : ℤ) (b : ℤ)
    rw [hgcd] at h
    exact h.symm
  let z : ℤ := r₁ + (r₂ - r₁) * ((a : ℤ) * Int.gcdA (a : ℤ) (b : ℤ))
  refine ⟨z, ?_, ?_⟩
  · have hrewrite : z = r₁ + (a : ℤ) * ((r₂ - r₁) * Int.gcdA (a : ℤ) (b : ℤ)) := by
      dsimp only [z]; ring
    rw [hrewrite, Int.add_mul_emod_self_left]
  · have hrewrite : z = r₂ - (r₂ - r₁) * ((b : ℤ) * Int.gcdB (a : ℤ) (b : ℤ)) := by
      dsimp only [z]
      have : (a : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) = 1 - (b : ℤ) * Int.gcdB (a : ℤ) (b : ℤ) := by
        linarith
      rw [this]; ring
    have hrewrite' : z = r₂ + (b : ℤ) * (-((r₂ - r₁) * Int.gcdB (a : ℤ) (b : ℤ))) := by
      rw [hrewrite]; ring
    rw [hrewrite', Int.add_mul_emod_self_left]

/-- Finite-list CRT on `ℤ`: given pairwise coprime positive moduli and target residues,
    there exists a single integer `z : ℤ` realizing all congruences simultaneously. -/
lemma crt_list_int {ι : Type*} (s : Finset ι) (m : ι → ℕ) (r : ι → ℤ)
    (hpos : ∀ i ∈ s, 0 < m i)
    (hpair : (s : Set ι).Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    ∃ z : ℤ, ∀ i ∈ s, z % (m i : ℤ) = r i % (m i : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s ha ih =>
      have hpos_s : ∀ i ∈ s, 0 < m i := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
      have hpair_s : (s : Set ι).Pairwise (fun i j => Nat.Coprime (m i) (m j)) :=
        hpair.mono (Finset.subset_insert a s)
      obtain ⟨z₀, hz₀⟩ := ih hpos_s hpair_s
      let M : ℕ := ∏ i ∈ s, m i
      have hM_pos : 0 < M := by
        have haux : ∀ t : Finset ι, (∀ i ∈ t, 0 < m i) → 0 < ∏ i ∈ t, m i := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _; simp
          | @insert b t hb iht =>
              intro hp
              rw [Finset.prod_insert hb]
              exact Nat.mul_pos (hp b (Finset.mem_insert_self b t))
                (iht fun i hi => hp i (Finset.mem_insert_of_mem hi))
        exact haux s hpos_s
      have hcop_aM : Nat.Coprime (m a) M := by
        have haux : ∀ t : Finset ι, t ⊆ s → Nat.Coprime (m a) (∏ i ∈ t, m i) := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _; simp [Nat.coprime_one_right_eq_true]
          | @insert b t hb iht =>
              intro hsub
              rw [Finset.prod_insert hb]
              have hb_s : b ∈ s := hsub (Finset.mem_insert_self b t)
              have hne : a ≠ b := fun h => ha (h ▸ hb_s)
              exact (hpair (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb_s) hne).mul_right
                (iht ((Finset.subset_insert b t).trans hsub))
        exact haux s (Finset.Subset.refl s)
      obtain ⟨z, hza, hzM⟩ := crt_two_int (hpos a (Finset.mem_insert_self a s)) hM_pos hcop_aM (r a) z₀
      refine ⟨z, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi_s
      · exact hza
      · have hdvd : (m i : ℤ) ∣ (M : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem m hi_s)
        have hmod_eq : z % (m i : ℤ) = z₀ % (m i : ℤ) := by
          have hsub : (M : ℤ) ∣ z - z₀ :=
            Int.dvd_of_emod_eq_zero (by
              rw [Int.sub_emod, hzM, sub_self, Int.zero_emod])
          obtain ⟨t, ht⟩ := hdvd.trans hsub
          have : z = z₀ + (m i : ℤ) * t := by linarith
          rw [this, Int.add_mul_emod_self_left]
        rw [hmod_eq, hz₀ i hi_s]

/-- Two blockers in the same column with periods `m * q₁` and `m * q₂` (where `q₁, q₂` are
    coprime and both coprime to `m`) cannot share a base residue modulo `m`. -/
lemma same_base_disjoint_of_coprime {m q₁ q₂ : ℕ}
    (hm : 0 < m) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop12 : Nat.Coprime q₁ q₂) (hcopm1 : Nat.Coprime m q₁) (hcopm2 : Nat.Coprime m q₂)
    (r v₁ v₂ : ℤ) :
    ∃ z : ℤ, z % (m : ℤ) = r % (m : ℤ) ∧
      z % (q₁ : ℤ) = v₁ % (q₁ : ℤ) ∧
      z % (q₂ : ℤ) = v₂ % (q₂ : ℤ) := by
  obtain ⟨z₁, hz₁m, hz₁q⟩ := crt_two_int hm hq₁ hcopm1 r v₁
  have hcop_mq : Nat.Coprime (m * q₁) q₂ := hcopm2.mul_left hcop12
  obtain ⟨z, hz1, hz2⟩ := crt_two_int (Nat.mul_pos hm hq₁) hq₂ hcop_mq z₁ v₂
  have hsub : ((m * q₁ : ℕ) : ℤ) ∣ z - z₁ :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hz1, sub_self, Int.zero_emod])
  refine ⟨z, ?_, ?_, hz2⟩
  · have hdvd : (m : ℤ) ∣ z - z₁ := (Int.natCast_dvd_natCast.mpr (dvd_mul_right m q₁)).trans hsub
    obtain ⟨t, ht⟩ := hdvd
    have : z = z₁ + (m : ℤ) * t := by linarith
    rw [this, Int.add_mul_emod_self_left, hz₁m]
  · have hdvd : (q₁ : ℤ) ∣ z - z₁ := (Int.natCast_dvd_natCast.mpr (dvd_mul_left q₁ m)).trans hsub
    obtain ⟨t, ht⟩ := hdvd
    have : z = z₁ + (q₁ : ℤ) * t := by linarith
    rw [this, Int.add_mul_emod_self_left, hz₁q]

/-! ## Private-prime link specifications and placements -/

/-- Specification of a private-prime link. -/
structure LinkSpec where
  k : ℕ
  hk : 2 ≤ k
  m : ℕ
  hm : 1 ≤ m
  q : ℕ
  hq_prime : Nat.Prime q
  hk_lt_q : k < q
  hq_cop_m : Nat.Coprime m q
  desig : Fin k

namespace LinkSpec

/-- Number of rigid blockers of this link assigned to endpoint `e`. -/
def blockerCount (L : LinkSpec) (e : Fin L.k) : ℕ :=
  if e = L.desig then L.k - 1 else L.q - 1

lemma blockerCount_lt_q (L : LinkSpec) (e : Fin L.k) : L.blockerCount e < L.q := by
  unfold blockerCount
  split_ifs <;> have := L.hk <;> have := L.hk_lt_q <;> omega

lemma sum_blockerCount (L : LinkSpec) :
    ∑ e : Fin L.k, L.blockerCount e = (L.k - 1) * L.q := by
  unfold blockerCount
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ L.desig)]
  simp only [↓reduceIte]
  have hrest : ∑ e ∈ Finset.univ.erase L.desig, (if e = L.desig then L.k - 1 else L.q - 1) =
      (L.k - 1) * (L.q - 1) := by
    have hcongr : ∀ e ∈ Finset.univ.erase L.desig,
        (if e = L.desig then L.k - 1 else L.q - 1) = L.q - 1 :=
      fun e he => ite_eq_right (Finset.ne_of_mem_erase he)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  rw [hrest]
  have := L.hk; have := L.hk_lt_q
  calc (L.k - 1) + (L.k - 1) * (L.q - 1)
      = (L.k - 1) * (1 + (L.q - 1)) := by ring
    _ = (L.k - 1) * L.q := by congr 1; omega

/-- Index type for all blockers belonging to link `L`. -/
abbrev BlockerIdx (L : LinkSpec) := Σ e : Fin L.k, Fin (L.blockerCount e)

lemma card_blockerIdx (L : LinkSpec) : Fintype.card L.BlockerIdx = (L.k - 1) * L.q := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact L.sum_blockerCount

end LinkSpec

/-- A valid phase assignment for the blockers of a private-prime link `L`,
    given directly by `(basePhase mod m, privPhase mod q)` coordinates. -/
structure LinkPlacement (L : LinkSpec) where
  basePhase : L.BlockerIdx → Fin L.m
  privPhase : L.BlockerIdx → Fin L.q
  hdisj : ∀ (e : Fin L.k) (i j : Fin (L.blockerCount e)),
    basePhase ⟨e, i⟩ = basePhase ⟨e, j⟩ →
    privPhase ⟨e, i⟩ = privPhase ⟨e, j⟩ → i = j

namespace LinkPlacement

variable {L : LinkSpec} (P : LinkPlacement L)

/-- Count of blockers of `L` at endpoint `e` with base residue `r`. -/
def endpointCountAt (e : Fin L.k) (r : Fin L.m) : ℕ :=
  (Finset.univ.filter (fun i : Fin (L.blockerCount e) => P.basePhase ⟨e, i⟩ = r)).card

/-- Total count of blockers of `L` with base residue `r`. -/
def countAt (r : Fin L.m) : ℕ :=
  ∑ e : Fin L.k, P.endpointCountAt e r

/-- Count of blockers of `L` due at coordinates `(r, v)`. -/
def dueCountAt (r : Fin L.m) (v : Fin L.q) : ℕ :=
  (Finset.univ.filter (fun idx : L.BlockerIdx => P.basePhase idx = r ∧ P.privPhase idx = v)).card

lemma sum_dueCountAt_eq_countAt (r : Fin L.m) :
    ∑ v : Fin L.q, P.dueCountAt r v = P.countAt r := by
  unfold dueCountAt countAt endpointCountAt
  have hlhs : ∑ v : Fin L.q,
      (Finset.univ.filter (fun idx : L.BlockerIdx => P.basePhase idx = r ∧ P.privPhase idx = v)).card =
      (Finset.univ.filter (fun idx : L.BlockerIdx => P.basePhase idx = r)).card := by
    have := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun idx : L.BlockerIdx => P.basePhase idx = r))
      (t := (Finset.univ : Finset (Fin L.q)))
      (f := P.privPhase)
      (fun _ _ => Finset.mem_univ _)
    rw [this]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1; ext idx; simp
  rw [hlhs]
  have hrhs : (Finset.univ.filter (fun idx : L.BlockerIdx => P.basePhase idx = r)).card =
      ∑ e : Fin L.k, (Finset.univ.filter (fun i : Fin (L.blockerCount e) => P.basePhase ⟨e, i⟩ = r)).card := by
    simp only [Finset.card_filter]
    exact Fintype.sum_sigma (fun idx : L.BlockerIdx => if P.basePhase idx = r then (1 : ℕ) else 0)
  exact hrhs

lemma sum_countAt_eq_total : ∑ r : Fin L.m, P.countAt r = (L.k - 1) * L.q := by
  unfold countAt endpointCountAt
  rw [Finset.sum_comm]
  calc ∑ e : Fin L.k, ∑ r : Fin L.m,
          (Finset.univ.filter (fun i : Fin (L.blockerCount e) => P.basePhase ⟨e, i⟩ = r)).card
      = ∑ e : Fin L.k, L.blockerCount e := by
          refine Finset.sum_congr rfl fun e _ => ?_
          have := Finset.card_eq_sum_card_fiberwise
            (s := (Finset.univ : Finset (Fin (L.blockerCount e))))
            (t := (Finset.univ : Finset (Fin L.m)))
            (f := fun i => P.basePhase ⟨e, i⟩)
            (fun _ _ => Finset.mem_univ _)
          rw [← this, Finset.card_fin]
    _ = (L.k - 1) * L.q := L.sum_blockerCount

/-- **Divisibility lemma**: if at base residue `r` the number of due blockers of `L` is
    constant across all private values `v : Fin L.q`, then `q` divides `P.countAt r`. -/
lemma countAt_dvd_of_const_due (r : Fin L.m)
    (hconst : ∀ v₁ v₂ : Fin L.q, P.dueCountAt r v₁ = P.dueCountAt r v₂) :
    L.q ∣ P.countAt r := by
  have hv0 : Fin L.q := ⟨0, lt_trans (by omega : 0 < 2) (lt_of_le_of_lt L.hk L.hk_lt_q)⟩
  refine ⟨P.dueCountAt r hv0, ?_⟩
  rw [← P.sum_dueCountAt_eq_countAt r]
  calc ∑ v : Fin L.q, P.dueCountAt r v
      = ∑ _v : Fin L.q, P.dueCountAt r hv0 := Finset.sum_congr rfl fun v _ => hconst v hv0
    _ = L.q * P.dueCountAt r hv0 := by simp

/-- **General synchronization lemma**: if every endpoint uses only a single base residue
    mod `m`, and every base residue has count divisible by `q`, then ALL endpoints use
    the same base residue. -/
lemma sync_of_single_residue
    (hdvd : ∀ r : Fin L.m, L.q ∣ P.countAt r)
    (hsing : ∀ e : Fin L.k, ∃ r : Fin L.m, ∀ i : Fin (L.blockerCount e), P.basePhase ⟨e, i⟩ = r) :
    ∃ r₀ : Fin L.m, ∀ idx : L.BlockerIdx, P.basePhase idx = r₀ := by
  choose rep hrep using hsing
  let r₀ : Fin L.m := rep L.desig
  refine ⟨r₀, ?_⟩
  -- Let S be the set of endpoints whose representative equals r₀.
  let S : Finset (Fin L.k) := Finset.univ.filter (fun e => rep e = r₀)
  have hdesig_mem : L.desig ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hcount_r₀ : P.countAt r₀ = (L.k - 1) + (S.card - 1) * (L.q - 1) := by
    unfold countAt endpointCountAt
    have heach : ∀ e : Fin L.k,
        (Finset.univ.filter (fun i : Fin (L.blockerCount e) => P.basePhase ⟨e, i⟩ = r₀)).card =
          if e ∈ S then L.blockerCount e else 0 := by
      intro e
      by_cases he : rep e = r₀
      · have hmem : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
        simp only [hmem, ↓reduceIte]
        have : Finset.univ.filter (fun i : Fin (L.blockerCount e) => P.basePhase ⟨e, i⟩ = r₀) =
            Finset.univ := by
          ext i; simp [hrep e i, he]
        rw [this, Finset.card_fin]
      · have hmem : e ∉ S := by simp [S, he]
        simp only [hmem, ↓reduceIte]
        have : Finset.univ.filter (fun i : Fin (L.blockerCount e) => P.basePhase ⟨e, i⟩ = r₀) =
            ∅ := by
          ext i; simp [hrep e i, he]
        rw [this, Finset.card_empty]
    simp_rw [heach]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [← Finset.add_sum_erase S L.blockerCount hdesig_mem]
    have h1 : L.blockerCount L.desig = L.k - 1 := by simp [LinkSpec.blockerCount]
    have h2 : ∑ e ∈ S.erase L.desig, L.blockerCount e = (S.card - 1) * (L.q - 1) := by
      have hc : ∀ e ∈ S.erase L.desig, L.blockerCount e = L.q - 1 :=
        fun e he => by simp [LinkSpec.blockerCount, Finset.ne_of_mem_erase he]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem hdesig_mem]
      simp
    rw [h1, h2]
  -- Since q ∣ (k - 1) + (|S| - 1) * (q - 1) ≡ k - |S| (mod q) and 1 ≤ |S| ≤ k < q, we must have |S| = k.
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨L.desig, hdesig_mem⟩
  have hS_le_k : S.card ≤ L.k := (Finset.card_le_univ S).trans (by simp)
  have hdvd_r₀ : L.q ∣ (L.k - 1) + (S.card - 1) * (L.q - 1) := by
    rw [← hcount_r₀]; exact hdvd r₀
  have hS_eq_k : S.card = L.k := by
    by_contra hne
    have hlt : S.card < L.k := by omega
    obtain ⟨t, ht⟩ := hdvd_r₀
    -- (k - 1) + (|S| - 1) * (q - 1) = (|S| - 1) * q + (k - |S|)
    have hdecomp : (L.k - 1) + (S.card - 1) * (L.q - 1) = (S.card - 1) * L.q + (L.k - S.card) := by
      have hk := L.hk; have hkq := L.hk_lt_q
      zify [hk, hkq, hS_pos, hS_le_k, (show 1 ≤ L.k by omega), (show 1 ≤ L.q by omega)]
      ring
    have hdiff_dvd : L.q ∣ L.k - S.card := by
      refine ⟨t - (S.card - 1), ?_⟩
      have : (S.card - 1) ≤ t := by nlinarith [L.hk_lt_q]
      zify [this] at ht hdecomp ⊢
      linarith
    have hpos_diff : 0 < L.k - S.card := by omega
    have hle_q := Nat.le_of_dvd hpos_diff hdiff_dvd
    have := L.hk_lt_q
    omega
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by rw [hS_eq_k, Fintype.card_fin])
  rintro ⟨e, i⟩
  rw [hrep e i]
  have : e ∈ S := by rw [hS_univ]; exact Finset.mem_univ e
  exact (Finset.mem_filter.mp this).2

/-- **Pair link synchronization lemma (`k = 2`)**: no single-residue hypothesis needed!
    The total count is `q`, so divisibility by `q` immediately forces all blockers
    into a single base residue. -/
lemma sync_pair (hk2 : L.k = 2)
    (hdvd : ∀ r : Fin L.m, L.q ∣ P.countAt r) :
    ∃ r₀ : Fin L.m, ∀ idx : L.BlockerIdx, P.basePhase idx = r₀ := by
  have htot : ∑ r : Fin L.m, P.countAt r = L.q := by
    rw [P.sum_countAt_eq_total, hk2]; simp
  have hpos_ex : ∃ r₀ : Fin L.m, 0 < P.countAt r₀ := by
    by_contra hnone
    push Not at hnone
    have hz : ∑ r : Fin L.m, P.countAt r = 0 :=
      Finset.sum_eq_zero fun r _ => by have := hnone r; omega
    have := L.hk_lt_q; omega
  obtain ⟨r₀, hr₀_pos⟩ := hpos_ex
  have hr₀_ge_q : L.q ≤ P.countAt r₀ := Nat.le_of_dvd hr₀_pos (hdvd r₀)
  have hr₀_le_q : P.countAt r₀ ≤ L.q := by
    calc P.countAt r₀ ≤ ∑ r : Fin L.m, P.countAt r :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r₀)
      _ = L.q := htot
  have hr₀_eq : P.countAt r₀ = L.q := by omega
  have hother_zero : ∀ r : Fin L.m, r ≠ r₀ → P.countAt r = 0 := by
    intro r hne
    have hsplit := (Finset.add_sum_erase Finset.univ P.countAt (Finset.mem_univ r₀)).symm
    rw [htot, hr₀_eq] at hsplit
    have hsum0 : ∑ r' ∈ Finset.univ.erase r₀, P.countAt r' = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp hsum0) r (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r⟩)
  refine ⟨r₀, fun idx => ?_⟩
  by_contra hne
  have h0 := hother_zero (P.basePhase idx) hne
  have hge1 : 1 ≤ P.countAt (P.basePhase idx) := by
    unfold countAt endpointCountAt
    calc 1 ≤ (Finset.univ.filter (fun i : Fin (L.blockerCount idx.1) =>
            P.basePhase ⟨idx.1, i⟩ = P.basePhase idx)).card :=
            Finset.card_pos.mpr ⟨idx.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      _ ≤ ∑ e : Fin L.k, (Finset.univ.filter (fun i : Fin (L.blockerCount e) =>
            P.basePhase ⟨e, i⟩ = P.basePhase idx)).card :=
            Finset.single_le_sum (f := fun e : Fin L.k =>
              (Finset.univ.filter (fun i : Fin (L.blockerCount e) =>
                P.basePhase ⟨e, i⟩ = P.basePhase idx)).card)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx.1)
  omega

/-- **Unique vacancy property**: at a synchronized base residue `r₀`, if every private
    value `v : Fin L.q` has the same due count (hence `k - 1`), then for EVERY endpoint `e`
    there exists a private value `v` such that `e` has NO blocker of `L` at `(r₀, v)`
    and every other endpoint `e' ≠ e` HAS exactly one blocker of `L` at `(r₀, v)`. -/
lemma exists_unique_vacancy (r₀ : Fin L.m)
    (hsync : ∀ idx : L.BlockerIdx, P.basePhase idx = r₀)
    (hconst : ∀ v₁ v₂ : Fin L.q, P.dueCountAt r₀ v₁ = P.dueCountAt r₀ v₂)
    (e : Fin L.k) :
    ∃ v : Fin L.q,
      (∀ i : Fin (L.blockerCount e), P.privPhase ⟨e, i⟩ ≠ v) ∧
      (∀ e' : Fin L.k, e' ≠ e → ∃ i : Fin (L.blockerCount e'), P.privPhase ⟨e', i⟩ = v) := by
  -- Every private value has due count exactly k - 1.
  have hdue_eq : ∀ v : Fin L.q, P.dueCountAt r₀ v = L.k - 1 := by
    intro v
    have hcount_r₀ : P.countAt r₀ = (L.k - 1) * L.q := by
      have : ∀ r : Fin L.m, r ≠ r₀ → P.countAt r = 0 := by
        intro r hne
        unfold countAt endpointCountAt
        refine Finset.sum_eq_zero fun e' _ => ?_
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        rw [hsync ⟨e', i⟩]; exact hne.symm
      rw [← P.sum_countAt_eq_total]
      symm
      exact Finset.sum_eq_single r₀ (fun r _ hne => this r hne) (fun h => (h (Finset.mem_univ _)).elim)
    have hsum : L.q * P.dueCountAt r₀ v = (L.k - 1) * L.q := by
      calc L.q * P.dueCountAt r₀ v
          = ∑ _v' : Fin L.q, P.dueCountAt r₀ v := by simp
        _ = ∑ v' : Fin L.q, P.dueCountAt r₀ v' := Finset.sum_congr rfl fun v' _ => hconst v v'
        _ = P.countAt r₀ := P.sum_dueCountAt_eq_countAt r₀
        _ = (L.k - 1) * L.q := hcount_r₀
    have hq_pos : 0 < L.q := lt_trans (by omega : 0 < 2) (lt_of_le_of_lt L.hk L.hk_lt_q)
    exact Nat.eq_of_mul_eq_mul_right hq_pos (by rw [mul_comm]; exact hsum)
  -- Since endpoint e has strictly fewer than q blockers, some private value v is unused by e.
  let used := Finset.univ.image (fun i : Fin (L.blockerCount e) => P.privPhase ⟨e, i⟩)
  have hcard_lt : used.card < (Finset.univ : Finset (Fin L.q)).card := by
    calc used.card ≤ (Finset.univ : Finset (Fin (L.blockerCount e))).card := Finset.card_image_le
      _ = L.blockerCount e := by simp
      _ < L.q := L.blockerCount_lt_q e
      _ = (Finset.univ : Finset (Fin L.q)).card := by simp
  have hne : ((Finset.univ : Finset (Fin L.q)) \ used).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨v, hv⟩ := hne
  have hv_free : ∀ i : Fin (L.blockerCount e), P.privPhase ⟨e, i⟩ ≠ v := by
    intro i hi
    apply (Finset.mem_sdiff.mp hv).2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  -- At (r₀, v), k - 1 blockers are due, all in endpoints ≠ e, and at most one per endpoint.
  let dueEps : Finset (Fin L.k) :=
    (Finset.univ.filter (fun idx : L.BlockerIdx => P.basePhase idx = r₀ ∧ P.privPhase idx = v)).image
      Sigma.fst
  have hdueEps_sub : dueEps ⊆ Finset.univ.erase e := by
    intro e' he'
    obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp he'
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hfree := hv_free (heq ▸ idx.2)
    have hpriv := (Finset.mem_filter.mp hidx).2.2
    subst heq
    exact hfree hpriv
  have hdueEps_card : dueEps.card = L.k - 1 := by
    rw [Finset.card_image_of_injOn]
    · exact hdue_eq v
    · rintro ⟨e₁, i₁⟩ h₁ ⟨e₂, i₂⟩ h₂ heq
      dsimp only at heq; subst heq
      have hp₁ := (Finset.mem_filter.mp h₁).2.2
      have hp₂ := (Finset.mem_filter.mp h₂).2.2
      have hi := P.hdisj e₁ i₁ i₂ (by rw [hsync, hsync]) (hp₁.trans hp₂.symm)
      subst hi; rfl
  have hdueEps_eq : dueEps = Finset.univ.erase e :=
    Finset.eq_of_subset_of_card_le hdueEps_sub (by
      rw [hdueEps_card, Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_fin])
  refine ⟨v, hv_free, fun e' he' => ?_⟩
  have hmem : e' ∈ dueEps := by rw [hdueEps_eq]; exact Finset.mem_erase.mpr ⟨he', Finset.mem_univ e'⟩
  obtain ⟨⟨e'', i⟩, hidx, heq⟩ := Finset.mem_image.mp hmem
  dsimp only at heq; subst heq
  exact ⟨i, (Finset.mem_filter.mp hidx).2.2⟩

end LinkPlacement

/-! ## Completeness: complementary free-set construction -/

/-- Explicit free-set partition of `Fin L.q` for link `L`:
    endpoint `d = L.desig` gets `q - k + 1` free private values;
    every other endpoint `e ≠ d` gets `1` free private value;
    every private value `v : Fin L.q` belongs to a unique endpoint's free set. -/
def freeSetOf (L : LinkSpec) (e : Fin L.k) : Finset (Fin L.q) :=
  let ord : Fin L.k ≃ Fin L.k := Equiv.swap L.desig ⟨0, by have := L.hk; omega⟩
  if he : e = L.desig then
    Finset.univ.filter (fun v : Fin L.q => v.val ≥ L.k - 1)
  else
    {⟨(ord e).val - 1, by
      have hne0 : (ord e).val ≠ 0 := by
        intro h0
        have : ord e = ⟨0, by have := L.hk; omega⟩ := Fin.ext h0
        have heq : e = L.desig := by
          have := congrArg ord.symm this
          simpa [ord] using this
        exact he heq
      have := (ord e).isLt
      have := L.hk_lt_q
      omega⟩}

lemma freeSetOf_disjoint (L : LinkSpec) {e₁ e₂ : Fin L.k} (hne : e₁ ≠ e₂) :
    Disjoint (freeSetOf L e₁) (freeSetOf L e₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  unfold freeSetOf at hv₁ hv₂
  let ord : Fin L.k ≃ Fin L.k := Equiv.swap L.desig ⟨0, by have := L.hk; omega⟩
  by_cases h1 : e₁ = L.desig <;> by_cases h2 : e₂ = L.desig
  · exact hne (h1.trans h2.symm)
  · simp only [h1, h2, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hv₁ hv₂
    have hvval : v.val = (ord e₂).val - 1 := congrArg Fin.val hv₂
    have := (ord e₂).isLt; omega
  · simp only [h1, h2, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hv₁ hv₂
    have hvval : v.val = (ord e₁).val - 1 := congrArg Fin.val hv₁
    have := (ord e₁).isLt; omega
  · simp only [h1, h2, ↓reduceDIte, Finset.mem_singleton] at hv₁ hv₂
    have hval1 : v.val = (ord e₁).val - 1 := congrArg Fin.val hv₁
    have hval2 : v.val = (ord e₂).val - 1 := congrArg Fin.val hv₂
    have hne0_1 : (ord e₁).val ≠ 0 := by
      intro h0
      have : ord e₁ = ⟨0, by have := L.hk; omega⟩ := Fin.ext h0
      exact h1 (by have := congrArg ord.symm this; simpa [ord] using this)
    have hne0_2 : (ord e₂).val ≠ 0 := by
      intro h0
      have : ord e₂ = ⟨0, by have := L.hk; omega⟩ := Fin.ext h0
      exact h2 (by have := congrArg ord.symm this; simpa [ord] using this)
    have hord_eq : ord e₁ = ord e₂ := Fin.ext (by omega)
    exact hne (ord.injective hord_eq)

lemma freeSetOf_compl_card (L : LinkSpec) (e : Fin L.k) :
    ((Finset.univ : Finset (Fin L.q)) \ freeSetOf L e).card = L.blockerCount e := by
  unfold freeSetOf LinkSpec.blockerCount
  by_cases he : e = L.desig
  · simp only [he, ↓reduceDIte, ↓reduceIte]
    have hfilt : (Finset.univ : Finset (Fin L.q)) \
        Finset.univ.filter (fun v : Fin L.q => v.val ≥ L.k - 1) =
        Finset.univ.filter (fun v : Fin L.q => v.val < L.k - 1) := by
      ext v; simp; omega
    rw [hfilt]
    have himg : (Finset.univ.filter (fun v : Fin L.q => v.val < L.k - 1)).image Fin.val =
        Finset.range (L.k - 1) := by
      ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨v, hv, hn⟩ => hn ▸ hv, fun hn => ⟨⟨n, by have := L.hk_lt_q; omega⟩, hn, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  · simp only [he, ↓reduceDIte, ↓reduceIte]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_singleton]

/-- Given any chosen base residue `r₀ : Fin L.m`, construct a synchronized `LinkPlacement`
    using the complementary free sets: on `(r₀, v)` the unique unoccupied endpoint is the
    unique `e` with `v ∈ freeSetOf L e`. -/
noncomputable def complementaryPlacement (L : LinkSpec) (r₀ : Fin L.m) : LinkPlacement L :=
  let priv : ∀ e : Fin L.k, Fin (L.blockerCount e) → Fin L.q := fun e i =>
    let S := (Finset.univ : Finset (Fin L.q)) \ freeSetOf L e
    let hcard : S.card = L.blockerCount e := freeSetOf_compl_card L e
    (S.equivFinOfCardEq hcard).symm i
  { basePhase := fun _ => r₀
    privPhase := fun ⟨e, i⟩ => priv e i
    hdisj := fun e i j _ hp => by
      dsimp only [priv] at hp
      have := congrArg (fun x => (x : Fin L.q)) hp
      exact ((Finset.univ \ freeSetOf L e).equivFinOfCardEq (freeSetOf_compl_card L e)).symm.injective
        (Subtype.ext this) }

lemma complementaryPlacement_free_iff (L : LinkSpec) (r₀ : Fin L.m) (e : Fin L.k) (v : Fin L.q) :
    (∀ i : Fin (L.blockerCount e), (complementaryPlacement L r₀).privPhase ⟨e, i⟩ ≠ v) ↔
      v ∈ freeSetOf L e := by
  let S := (Finset.univ : Finset (Fin L.q)) \ freeSetOf L e
  have hcard : S.card = L.blockerCount e := freeSetOf_compl_card L e
  constructor
  · intro hfree
    by_contra hnot
    have hmem : v ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
    let i := (S.equivFinOfCardEq hcard) ⟨v, hmem⟩
    apply hfree i
    change ((S.equivFinOfCardEq hcard).symm i : Fin L.q) = v
    simp [i]
  · intro hv i heq
    have hmem : ((S.equivFinOfCardEq hcard).symm i : Fin L.q) ∈ S :=
      ((S.equivFinOfCardEq hcard).symm i).2
    change ((S.equivFinOfCardEq hcard).symm i : Fin L.q) = v at heq
    rw [heq] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 hv

lemma freeSetOf_cover (L : LinkSpec) (v : Fin L.q) :
    ∃! e : Fin L.k, v ∈ freeSetOf L e := by
  let ord : Fin L.k ≃ Fin L.k := Equiv.swap L.desig ⟨0, by have := L.hk; omega⟩
  have hex : ∃ e : Fin L.k, v ∈ freeSetOf L e := by
    by_cases hge : v.val ≥ L.k - 1
    · exact ⟨L.desig, by simp only [freeSetOf, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
    · let e : Fin L.k := ord.symm ⟨v.val + 1, by omega⟩
      have hne : e ≠ L.desig := by
        intro heq
        have : ord e = ord L.desig := congrArg ord heq
        simp only [e, Equiv.apply_symm_apply, ord, Equiv.swap_apply_left] at this
        have hval := congrArg Fin.val this
        dsimp only at hval
        omega
      refine ⟨e, ?_⟩
      simp only [freeSetOf, hne, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by simp [e, ord])
  obtain ⟨e₀, he₀⟩ := hex
  refine ⟨e₀, he₀, fun e he => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (freeSetOf_disjoint L hne) he he₀

end UnaryPinwheel

#print axioms UnaryPinwheel.crt_list_int
#print axioms UnaryPinwheel.same_base_disjoint_of_coprime
#print axioms UnaryPinwheel.LinkPlacement.sync_of_single_residue
#print axioms UnaryPinwheel.LinkPlacement.sync_pair
#print axioms UnaryPinwheel.LinkPlacement.exists_unique_vacancy
#print axioms UnaryPinwheel.complementaryPlacement_free_iff
#print axioms UnaryPinwheel.freeSetOf_cover
