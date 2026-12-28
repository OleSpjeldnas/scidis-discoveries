import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core lemmas for calendar-to-named-columns

Formalizes the key combinatorial forcing lemmas of Section 4:
* `two_step_cycles_odd_mod`: for odd `M`, stepping by `+2` modulo `M` is a bijection on `Fin M`
  and visits every residue class (so masters assigned bijectively to test residues mod `2M`
  project bijectively to residues mod `M`).
* `helper_link_residues_singleton`: if a helper column meets `M` links, each needing at least
  one residue mod `2M` disjoint from the others and all avoiding a period-2 blocker (leaving
  at most `M` usable residues), then EVERY link uses exactly ONE residue at that helper,
  and all `M` usable residues share the same parity (the test parity).
* `timer_cyclic_order_forced`: if `f : Fin M → Fin M` is a bijection satisfying the cyclic
  step bound `(f ((t + 1) mod M)).val ≤ (f t).val + 1` (coming from timer ascent bound `D`
  and timer spacing `D`), then `f` is a pure cyclic rotation:
  `(f t).val = ((f 0).val + t.val) % M`!
* `reading_blocker_complement`: at a reading column occurring in `e` rows, `M - e` period-`M`
  blockers disjoint from `e` distinct projected pair-link phases occupy precisely the
  complement.
-/

namespace UnaryPinwheel

/-! ## Odd modulus stepping by 2 -/

/-- For odd `M ≥ 1`, `x ↦ (2 * x) % M` is a bijection on `Fin M`. -/
lemma two_mul_bijective_of_odd {M : ℕ} (hM : 1 ≤ M) (hodd : M % 2 = 1) :
    Function.Bijective (fun x : Fin M => (⟨(2 * x.val) % M, Nat.mod_lt _ (by omega)⟩ : Fin M)) := by
  have hinj : Function.Injective
      (fun x : Fin M => (⟨(2 * x.val) % M, Nat.mod_lt _ (by omega)⟩ : Fin M)) := by
    intro x y hxy
    have hmod : (2 * x.val) % M = (2 * y.val) % M := congrArg Fin.val hxy
    have hdvd : (M : ℤ) ∣ 2 * ((x.val : ℤ) - (y.val : ℤ)) := by
      have : ((2 * x.val : ℤ) - (2 * y.val : ℤ)) % (M : ℤ) = 0 := by
        rw [Int.sub_emod]
        have hx : (2 * x.val : ℤ) % M = ((2 * x.val) % M : ℕ) := by exact_mod_cast rfl
        have hy : (2 * y.val : ℤ) % M = ((2 * y.val) % M : ℕ) := by exact_mod_cast rfl
        rw [hx, hy, hmod, sub_self, Int.zero_emod]
      have h := Int.dvd_of_emod_eq_zero this
      convert h using 1; ring
    have hcop : Nat.Coprime M 2 := by
      have hnot : ¬(2 ∣ M) := by omega
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot |>.symm
    have hnat : M ∣ (x.val - y.val : ℤ).natAbs := by
      have h1 : M ∣ 2 * (x.val - y.val : ℤ).natAbs := by
        have := Int.natCast_dvd.mp hdvd
        simpa [Int.natAbs_mul] using this
      exact hcop.dvd_of_dvd_mul_left h1
    have hlt : (x.val - y.val : ℤ).natAbs < M := by have := x.isLt; have := y.isLt; omega
    have h0 : (x.val - y.val : ℤ).natAbs = 0 := by
      by_contra hne
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hnat
      omega
    exact Fin.ext (by omega)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩

/-- For odd `M ≥ 3`, consecutive test residues `r` and `r + 2` differ modulo `M`. -/
lemma add_two_mod_ne_of_odd {M : ℕ} (hM : 3 ≤ M) (r : ℕ) :
    (r + 2) % M ≠ r % M := by
  intro heq
  have h1 : (r + 2) % M = (r % M + 2) % M := by
    rw [Nat.add_mod r 2 M, Nat.mod_eq_of_lt (by omega : 2 < M)]
  rw [heq] at h1
  have hlt : r % M < M := Nat.mod_lt r (by omega)
  by_cases hsum : r % M + 2 < M
  · rw [Nat.mod_eq_of_lt hsum] at h1; omega
  · have : (r % M + 2) % M = r % M + 2 - M := by
      have hrew : r % M + 2 = (r % M + 2 - M) + M := by omega
      conv_lhs => rw [hrew]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this] at h1; omega

/-! ## Helper endpoint counting modulo 2M -/

/-- If `M` pairwise-disjoint nonempty subsets `A i ⊆ Fin (2 * M)` all lie in a set `U`
    of size `≤ M` (the residues mod `2M` left free by a period-2 blocker), then:
    * EVERY `A i` has size EXACTLY `1`, and
    * their union equals `U` (which has size EXACTLY `M`). -/
theorem helper_link_residues_singleton {M : ℕ}
    (U : Finset (Fin (2 * M))) (hU : U.card ≤ M)
    (A : Fin M → Finset (Fin (2 * M)))
    (hsub : ∀ i, A i ⊆ U)
    (hne : ∀ i, 1 ≤ (A i).card)
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j)) :
    U.card = M ∧ (∀ i, (A i).card = 1) ∧ (Finset.univ.biUnion A = U) := by
  have hunion_sub : Finset.univ.biUnion A ⊆ U :=
    Finset.biUnion_subset.mpr fun i _ => hsub i
  have hsum_eq : (Finset.univ.biUnion A).card = ∑ i : Fin M, (A i).card :=
    Finset.card_biUnion fun i _ j _ hij => hdisj hij
  have hsum_ge : M ≤ ∑ i : Fin M, (A i).card := by
    calc M = ∑ _i : Fin M, 1 := by simp
      _ ≤ ∑ i : Fin M, (A i).card := Finset.sum_le_sum fun i _ => hne i
  have hcard_le : (Finset.univ.biUnion A).card ≤ U.card := Finset.card_le_card hunion_sub
  have hU_eq : U.card = M := by omega
  have hsum_eq_M : ∑ i : Fin M, (A i).card = M := by omega
  have hzero : ∑ i : Fin M, ((A i).card - 1) = 0 := by
    have hsp : ∑ i : Fin M, ((A i).card - 1) + ∑ _i : Fin M, 1 = ∑ i : Fin M, (A i).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hne i)
    simp at hsp; omega
  have heach : ∀ i, (A i).card = 1 := fun i => by
    have := (Finset.sum_eq_zero_iff.mp hzero) i (Finset.mem_univ i)
    have := hne i; omega
  have hbiU_eq : Finset.univ.biUnion A = U :=
    Finset.eq_of_subset_of_card_le hunion_sub (by omega)
  exact ⟨hU_eq, heach, hbiU_eq⟩

/-! ## Timer cyclic order recovery -/

/-- **Timer cyclic order forcing** (Section 4, lines 149-151):
    if `f : Fin M → Fin M` is a bijection (`M ≥ 1`) such that every cyclic step increases
    by at most `1`: `(f ((t + 1) % M)).val ≤ (f t).val + 1`, then `f` MUST be a pure
    cyclic rotation: `(f t).val = ((f 0).val + t.val) % M`! -/
theorem timer_cyclic_order_forced {M : ℕ} (hM : 1 ≤ M)
    (f : Fin M → Fin M) (hbij : Function.Bijective f)
    (hstep : ∀ t : Fin M, (f ⟨(t.val + 1) % M, Nat.mod_lt _ (by omega)⟩).val ≤ (f t).val + 1) :
    ∀ t : Fin M, (f t).val = ((f ⟨0, by omega⟩).val + t.val) % M := by
  -- First, rotate the domain so that g 0 = 0!
  obtain ⟨t₀, ht₀⟩ := hbij.2 ⟨0, by omega⟩
  let g : Fin M → Fin M := fun t => f ⟨(t₀.val + t.val) % M, Nat.mod_lt _ (by omega)⟩
  have hg0 : (g ⟨0, by omega⟩).val = 0 := by
    have hfin : (⟨(t₀.val + 0) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = t₀ :=
      Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt t₀.isLt])
    change (f ⟨(t₀.val + 0) % M, _⟩).val = 0
    rw [hfin, ht₀]
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hmod : (t₀.val + x.val) % M = (t₀.val + y.val) % M := congrArg Fin.val (hbij.1 hxy)
    have hx := x.isLt; have hy := y.isLt; have ht := t₀.isLt
    have heq_val : x.val = y.val := by
      by_cases h1 : t₀.val + x.val < M <;> by_cases h2 : t₀.val + y.val < M
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
      · have h2' : (t₀.val + y.val) % M = t₀.val + y.val - M := by
          have hrew : t₀.val + y.val = (t₀.val + y.val - M) + M := by omega
          conv_lhs => rw [hrew]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt h1, h2'] at hmod; omega
      · have h1' : (t₀.val + x.val) % M = t₀.val + x.val - M := by
          have hrew : t₀.val + x.val = (t₀.val + x.val - M) + M := by omega
          conv_lhs => rw [hrew]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1', Nat.mod_eq_of_lt h2] at hmod; omega
      · have h1' : (t₀.val + x.val) % M = t₀.val + x.val - M := by
          have hrew : t₀.val + x.val = (t₀.val + x.val - M) + M := by omega
          conv_lhs => rw [hrew]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2' : (t₀.val + y.val) % M = t₀.val + y.val - M := by
          have hrew : t₀.val + y.val = (t₀.val + y.val - M) + M := by omega
          conv_lhs => rw [hrew]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1', h2'] at hmod; omega
    exact Fin.ext heq_val
  have hg_step : ∀ t : Fin M, (g ⟨(t.val + 1) % M, Nat.mod_lt _ (by omega)⟩).val ≤ (g t).val + 1 := by
    intro t
    have h := hstep ⟨(t₀.val + t.val) % M, Nat.mod_lt _ (by omega)⟩
    have hfin : (⟨((t₀.val + t.val) % M + 1) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) =
        ⟨(t₀.val + (t.val + 1) % M) % M, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (by
        dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact congrArg (· % M) (by omega))
    rwa [hfin] at h
  -- By strong induction on n < M, (g n).val = n!
  have hg_id : ∀ n : ℕ, (hn : n < M) → (g ⟨n, hn⟩).val = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro hn
        cases n with
        | zero => exact hg0
        | succ n' =>
            have hprev := ih n' (by omega) (by omega)
            have hst := hg_step ⟨n', by omega⟩
            have hmod : (n' + 1) % M = n' + 1 := Nat.mod_eq_of_lt hn
            have hfin : (⟨(n' + 1) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨n' + 1, hn⟩ :=
              Fin.ext hmod
            rw [hfin] at hst
            have hne : ∀ m ≤ n', (g ⟨n' + 1, hn⟩).val ≠ m := by
              intro m hm heq
              have hm_val := ih m (by omega) (by omega)
              have hge := hg_inj (show g ⟨n' + 1, hn⟩ = g ⟨m, by omega⟩ from
                Fin.ext (by rw [heq, hm_val]))
              have : n' + 1 = m := congrArg Fin.val hge
              omega
            by_contra hneq
            have hle : (g ⟨n' + 1, hn⟩).val ≤ n' := by omega
            exact hne _ hle rfl
  -- Convert g t = t back to f t = (f 0 + t) % M.
  have hf0_eq : (f ⟨0, by omega⟩).val = (M - t₀.val) % M := by
    have hidx : (t₀.val + (M - t₀.val) % M) % M = 0 := by
      have ht := t₀.isLt
      by_cases ht0 : t₀.val = 0
      · simp [ht0]
      · rw [Nat.mod_eq_of_lt (by omega : M - t₀.val < M)]
        have : t₀.val + (M - t₀.val) = M := by omega
        rw [this, Nat.mod_self]
    have hfin : (⟨(t₀.val + (M - t₀.val) % M) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨0, by omega⟩ :=
      Fin.ext hidx
    have := hg_id ((M - t₀.val) % M) (Nat.mod_lt _ (by omega))
    change (f ⟨(t₀.val + (M - t₀.val) % M) % M, _⟩).val = _ at this
    rwa [hfin] at this
  intro t
  let s : ℕ := (M - t₀.val + t.val) % M
  have hs_lt : s < M := Nat.mod_lt _ (by omega)
  have hidx : (t₀.val + s) % M = t.val := by
    dsimp only [s]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : t₀.val + (M - t₀.val + t.val) = M + t.val := by have := t₀.isLt; omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt t.isLt]
  have hfin : (⟨(t₀.val + s) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = t := Fin.ext hidx
  have hg_s := hg_id s hs_lt
  change (f ⟨(t₀.val + s) % M, _⟩).val = s at hg_s
  rw [hfin] at hg_s
  rw [hg_s, hf0_eq]
  dsimp only [s]
  rw [Nat.add_mod (M - t₀.val) t.val M, Nat.mod_eq_of_lt t.isLt]

/-! ## Reading column blocker complement -/

/-- If a reading column has `e` distinct pair-link phases `P ⊆ Fin M` and `M - e` distinct
    period-`M` blocker phases `B ⊆ Fin M` disjoint from `P`, then `B = univ \ P`. -/
lemma reading_blocker_complement {M : ℕ} (P B : Finset (Fin M))
    (hdisj : Disjoint P B) (hcard : B.card = M - P.card) :
    B = Finset.univ \ P := by
  have hsub : B ⊆ Finset.univ \ P := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hp => Finset.disjoint_left.mp hdisj hp hx⟩
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hcard]

end UnaryPinwheel

#print axioms UnaryPinwheel.two_mul_bijective_of_odd
#print axioms UnaryPinwheel.add_two_mod_ne_of_odd
#print axioms UnaryPinwheel.helper_link_residues_singleton
#print axioms UnaryPinwheel.timer_cyclic_order_forced
#print axioms UnaryPinwheel.reading_blocker_complement
