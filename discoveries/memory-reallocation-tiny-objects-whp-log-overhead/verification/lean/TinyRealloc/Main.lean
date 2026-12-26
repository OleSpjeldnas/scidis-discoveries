import TinyRealloc.Parameters
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.IntervalCases

/-!
# The main theorem
-/

namespace TinyRealloc

open Finset MeasureTheory

/-! ## The online process -/

/-- Internal state: positions inside the classes and the region maps. -/
abbrev State := (ℕ → ℕ) × (ℕ → Reg)

instance : Nonempty Reg := ⟨⟨0, 0, fun _ _ _ => 0⟩⟩

/-- An update that inserts a new object of positive size or deletes a live object. -/
def WF (F : Live) : Update → Prop
  | .insert i x => F i = 0 ∧ 0 < x
  | .delete i => F i ≠ 0

namespace Par

variable (P : Par) (θ : ℕ)

/-- The update changes the length of an arena. -/
def Cross (F : Live) (u : Update) : Prop :=
  P.cap θ (cnt P.t F (cls P.t (updatedSize F u))) ≠
    P.cap θ (cnt P.t (F.apply u) (cls P.t (updatedSize F u)))

/-- Specification of the reaction to the update `u`. -/
def Reaction (F : Live) (u : Update) (s s' : State) : Prop :=
  Inv P θ (F.apply u) s'.1 s'.2 ∧
    ((∀ j ∈ F.support, scale (F j) < P.hi) → ¬ P.Cross θ F u →
      movedVolume F (F.apply u) (P.addr θ F s.1 s.2) (P.addr θ (F.apply u) s'.1 s'.2) ≤
        (26 * (scale (updatedSize F u) + 1 - P.lo) + 2) * updatedSize F u)

variable {P θ}

/-- Every update has a reaction. -/
theorem step_exists (he : 0 < P.e) {F : Live} {u : Update} (hu : WF F u) {s : State}
    (hI : Inv P θ F s.1 s.2) : ∃ s', P.Reaction θ F u s s' := by
  cases u with
  | insert i x =>
    have h := adj_insert hu.1 hu.2
    obtain ⟨pos', reg', hI', hN⟩ := insert_step he h hI
    refine ⟨(pos', reg'), hI', fun hhi hc => ?_⟩
    unfold movedVolume
    rw [h.inter]
    exact hN.cost he h hhi fun _ => not_not.mp hc
  | delete i =>
    have h := adj_delete hu
    obtain ⟨pos', reg', hI', hN⟩ := delete_step he h hI
    refine ⟨(pos', reg'), hI', fun hhi hc => ?_⟩
    have h1 := hN.cost he h (fun j hj => by
      have := hhi j (h.mem hj)
      rwa [h.same j (h.ne hj)] at this) fun _ => (not_not.mp hc).symm
    refine le_trans (le_of_eq ?_) h1
    unfold movedVolume moved
    rw [inter_comm, h.inter]
    simp only [ne_comm]
    exact sum_congr rfl fun j hj => h.same j (h.ne (mem_filter.mp hj).1)

theorem exists_init (he : 0 < P.e) : ∃ s : State, Inv P θ 0 s.1 s.2 := by
  have h0 : ∀ i, P.slabs 0 i = ∅ := by
    intro i
    refine eq_empty_of_forall_notMem ?_
    rintro ⟨k, s⟩ hs
    have := ((mem_slabs he).mp hs).2
    simp [cnt] at this
  choose reg hreg using fun i => exists_empty (S_pos he i) (P.Lft θ 0 i) (P.Rgt θ 0 i)
  refine ⟨(fun _ => 0, reg), ⟨by simp, by simp⟩, fun i => ?_⟩
  rw [h0]
  exact hreg i

variable (P θ)

/-- Live set and state after a sequence of updates. -/
noncomputable def run (us : List Update) : Live × State :=
  us.foldl (fun q u => (q.1.apply u, Classical.epsilon (P.Reaction θ q.1 u q.2)))
    (0, Classical.epsilon fun s : State => Inv P θ 0 s.1 s.2)

theorem run_append (us : List Update) (u : Update) : P.run θ (us ++ [u]) =
    ((P.run θ us).1.apply u,
      Classical.epsilon (P.Reaction θ (P.run θ us).1 u (P.run θ us).2)) := by
  simp [run]

theorem run_fst (us : List Update) : (P.run θ us).1 = live us := by
  induction us using List.reverseRecOn with
  | nil => rfl
  | append_singleton us u ih => rw [run_append, ih]; simp [live]

end Par

/-- The random offset. -/
noncomputable def uniform (n : ℕ) : Measure (Fin n) := (n : ENNReal)⁻¹ • Measure.count

theorem uniform_univ {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (uniform n) := by
  constructor
  rw [uniform, smul_apply, Measure.count_univ, smul_eq_mul]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

theorem uniform_le {n : ℕ} {s : Set (Fin n)} (hs : s.Subsingleton) :
    uniform n s ≤ (n : ENNReal)⁻¹ := by
  rw [uniform, smul_apply, smul_eq_mul]
  rcases hs.eq_empty_or_singleton with rfl | ⟨a, rfl⟩
  · simp
  · rw [Measure.count_singleton, mul_one]

/-- The allocator for small `ε`. -/
noncomputable def tinyAllocator (P : Par) (hn : 0 < P.n) : RandomizedAllocator :=
  haveI := uniform_univ hn
  { Ω := Fin P.n
    μ := uniform P.n
    place := fun θ us => P.addr θ (live us) (P.run θ us).2.1 (P.run θ us).2.2
    measurable_place := fun _ _ => measurable_of_finite _ }

/-- The allocator for large `ε`. -/
noncomputable def compactAllocator : RandomizedAllocator where
  Ω := Unit
  μ := Measure.dirac ()
  place := fun _ us => compact (live us)
  measurable_place := fun _ _ => measurable_const

/-! ## Admissible sequences -/

theorem live_take_succ {us : List Update} {s : ℕ} (hs : s < us.length) :
    live (us.take (s + 1)) = (live (us.take s)).apply us[s] := by
  rw [live, live, List.take_succ_eq_append_getElem hs, List.foldl_append]
  rfl

section

variable {M : ℕ} {ε : ℝ} {us : List Update}

theorem Legal.wf {F : Live} {u : Update} (h : Legal M ε F u) : WF F u := by
  cases u with
  | insert i x => exact ⟨h.1, h.2.1⟩
  | delete i => exact h

theorem Legal.size_pos {F : Live} {u : Update} (h : Legal M ε F u) : 0 < updatedSize F u := by
  cases u with
  | insert i x => exact h.2.1
  | delete i => exact Nat.pos_of_ne_zero h

/-- Load and size bounds hold at all times. -/
theorem Admissible.bounds (hε' : ε < 1) (h : Admissible M ε us) {s : ℕ}
    (hs : s ≤ us.length) : (volume (live (us.take s)) : ℝ) ≤ (1 - ε) * M ∧
      ∀ j ∈ (live (us.take s)).support, live (us.take s) j ≤ ⌊ε ^ 4 * M⌋₊ := by
  induction s with
  | zero =>
    have : 0 ≤ (1 - ε) * M := mul_nonneg (by linarith) (Nat.cast_nonneg M)
    simpa [live, volume] using this
  | succ s ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := h s (by omega)
    rw [live_take_succ (by omega : s < us.length)]
    generalize live (us.take s) = F at *
    generalize us[s] = u at *
    cases u with
    | insert i x =>
      obtain ⟨h4, h5, h6, h7⟩ := h3
      have ha := adj_insert h4 h5
      refine ⟨by rw [ha.volume]; exact h7, fun j hj => ?_⟩
      rw [ha.support] at hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [ha.size]
        exact Nat.le_floor h6
      · rw [ha.same j (ha.ne hj)]
        exact h2 j hj
    | delete i =>
      have ha := adj_delete h3
      constructor
      · refine le_trans ?_ h1
        rw [ha.volume]
        push_cast
        linarith [(Nat.cast_nonneg (F i) : (0 : ℝ) ≤ F i)]
      · intro j hj
        rw [← ha.same j (ha.ne hj)]
        exact h2 j (ha.mem hj)

theorem Par.run_inv {P : Par} {θ : ℕ} (he : 0 < P.e) (h : Admissible M ε us) {s : ℕ}
    (hs : s ≤ us.length) : Inv P θ (live (us.take s)) (P.run θ (us.take s)).2.1
      (P.run θ (us.take s)).2.2 := by
  induction s with
  | zero => exact Classical.epsilon_spec (Par.exists_init (θ := θ) he)
  | succ s ih =>
    have hs' : s < us.length := by omega
    have h1 := Classical.epsilon_spec (Par.step_exists he (h s hs').wf (ih hs'.le))
    rw [live_take_succ hs', List.take_succ_eq_append_getElem hs', Par.run_append, Par.run_fst]
    exact h1.1

theorem Par.run_cost {P : Par} {θ : ℕ} (he : 0 < P.e) (h : Admissible M ε us) {s : ℕ}
    (hs : s < us.length) (hhi : ∀ j ∈ (live (us.take s)).support,
      scale (live (us.take s) j) < P.hi) (hc : ¬ P.Cross θ (live (us.take s)) us[s]) :
    movedVolume (live (us.take s)) (live (us.take (s + 1)))
        (P.addr θ (live (us.take s)) (P.run θ (us.take s)).2.1 (P.run θ (us.take s)).2.2)
        (P.addr θ (live (us.take (s + 1))) (P.run θ (us.take (s + 1))).2.1
          (P.run θ (us.take (s + 1))).2.2) ≤
      (26 * (scale (updatedSize (live (us.take s)) us[s]) + 1 - P.lo) + 2) *
        updatedSize (live (us.take s)) us[s] := by
  have h1 := Classical.epsilon_spec
    (Par.step_exists he (h s hs).wf (Par.run_inv (θ := θ) he h hs.le))
  rw [live_take_succ hs, List.take_succ_eq_append_getElem hs, Par.run_append, Par.run_fst]
  exact h1.2 hhi hc

/-- At most one random offset is bad for a given update. -/
theorem Par.cross_subsingleton (P : Par) {F : Live} {u : Update} (hu : WF F u) :
    {θ : Fin P.n | P.Cross θ F u}.Subsingleton := by
  have key : ∃ N, ∀ θ : Fin P.n, P.Cross θ F u → P.cap θ N ≠ P.cap θ (N + 1) := by
    cases u with
    | insert i x =>
      refine ⟨cnt P.t F (cls P.t x), fun θ hθ => ?_⟩
      have := (adj_insert hu.1 hu.2).cnt P.t (cls P.t x)
      rw [ite_eq_left rfl] at this
      rw [← this]
      exact hθ
    | delete i =>
      refine ⟨cnt P.t (F.apply (.delete i)) (cls P.t (F i)), fun θ hθ => ?_⟩
      have := (adj_delete hu).cnt P.t (cls P.t (F i))
      rw [ite_eq_left rfl] at this
      rw [← this]
      exact fun h => hθ h.symm
  obtain ⟨N, hN⟩ := key
  intro a ha b hb
  exact Fin.ext (card_le_one.mp (P.card_bad_le_one N) a
    (mem_filter.mpr ⟨mem_range.mpr a.2, hN a ha⟩) b (mem_filter.mpr ⟨mem_range.mpr b.2, hN b hb⟩))

end

/-! ## The theorems -/

/-- One allocator for given `c`, `M` and `ε`. -/
theorem exists_allocator (c : ℝ) (hc : 1 ≤ c) (M : ℕ) (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ A : RandomizedAllocator, ∀ us, Admissible M ε us →
      (∀ ω, ∀ s ≤ us.length, ValidPlacement M (live (us.take s)) (A.place ω (us.take s))) ∧
      ∀ s (hs : s < us.length),
        A.μ {ω | (2 ^ (18 * c) + 107 * c) * Real.log (1 / ε) < A.overhead ω us s hs} ≤
          ENNReal.ofReal ((2 ^ (18 * c) + 107 * c) * ε ^ c) := by
  have hε1 : ε < 1 := by linarith
  have hK : (0 : ℝ) < 2 ^ (18 * c) := Real.rpow_pos_of_pos two_pos _
  rcases lt_or_ge ε (1 / 2 ^ 18) with hs | hl
  · have he := par_e_pos (c := c) hε M
    have hn := par_n_pos (c := c) hε M
    refine ⟨tinyAllocator (par c M ε) hn, fun us hus => ⟨fun θ s hsl => ?_, fun s hsl => ?_⟩⟩
    · obtain ⟨h1, h2⟩ := hus.bounds hε1 hsl
      exact Par.valid he hn (Par.run_inv he hus hsl)
        (fun j hj => scale_lt_size (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)) (h2 j hj))
        (Tot_le_memory hε hs M θ.2 h1)
    · obtain ⟨h1, h2⟩ := hus.bounds hε1 hsl.le
      have hL := hus s hsl
      have hsub : {θ | (2 ^ (18 * c) + 107 * c) * Real.log (1 / ε) <
          (tinyAllocator (par c M ε) hn).overhead θ us s hsl} ⊆
          {θ : Fin (par c M ε).n | (par c M ε).Cross θ (live (us.take s)) us[s]} := by
        intro θ hθ
        by_contra hcr
        rw [Set.mem_ofPred_eq] at hθ
        refine absurd hθ (not_lt.mpr ?_)
        have h3 := Par.run_cost he hus hsl
          (fun j hj => scale_lt_size (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
            (h2 j hj)) hcr
        have hx := hL.size_pos
        have hsc : scale (updatedSize (live (us.take s)) us[s]) < (par c M ε).hi := by
          refine scale_lt_size hx ?_
          generalize live (us.take s) = F at *
          generalize us[s] = u at *
          cases u with
          | insert i x => exact Nat.le_floor hL.2.2.1
          | delete i => exact h2 i (Finsupp.mem_support_iff.mpr hL)
        have h4 := scales_le hc hε hs M
        have h5 : 1 ≤ Real.log (1 / ε) := by
          rw [Real.le_log_iff_exp_le (by positivity)]
          refine (Real.exp_one_lt_d9.le).trans ?_
          rw [le_div_iff₀ hε]
          norm_num at hs
          nlinarith
        unfold RandomizedAllocator.overhead
        rw [div_le_iff₀ (by exact_mod_cast hx)]
        have h6 := Nat.add_le_add_left h3 (updatedSize (live (us.take s)) us[s])
        refine (Nat.cast_le.mpr h6).trans ?_
        have h7 : (26 * (scale (updatedSize (live (us.take s)) us[s]) + 1 - (par c M ε).lo) + 2) ≤
            26 * ((par c M ε).hi - (par c M ε).lo) + 2 := by omega
        have h8 := Nat.add_le_add_left (Nat.mul_le_mul_right
          (updatedSize (live (us.take s)) us[s]) h7) (updatedSize (live (us.take s)) us[s])
        refine (Nat.cast_le.mpr h8).trans ?_
        generalize updatedSize (live (us.take s)) us[s] = x at *
        generalize (par c M ε).hi - (par c M ε).lo = d at *
        have hxR : (0 : ℝ) < x := by exact_mod_cast hx
        push_cast
        have h9 : (x : ℝ) + (26 * d + 2) * x = (26 * d + 3) * x := by ring
        rw [h9]
        refine mul_le_mul_of_nonneg_right ?_ hxR.le
        generalize Real.log (1 / ε) = y at *
        have h10 : 1 ≤ c * y := one_le_mul_of_one_le_of_one_le hc h5
        have h11 : 0 ≤ (2 : ℝ) ^ (18 * c) * y := by positivity
        nlinarith
      refine (measure_mono hsub).trans ((uniform_le (Par.cross_subsingleton _ hL.wf)).trans ?_)
      have h3 : ε ^ (-c) ≤ (par c M ε).n := Nat.le_ceil _
      have h4 : (0 : ℝ) < (par c M ε).n := by exact_mod_cast hn
      have h5 : 0 < ε ^ c := Real.rpow_pos_of_pos hε c
      have h6 : ((par c M ε).n : ℝ)⁻¹ ≤ ε ^ c := by
        rw [Real.rpow_neg hε.le] at h3
        exact inv_le_of_inv_le₀ h5 h3
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos h4]
      refine ENNReal.ofReal_le_ofReal (h6.trans ?_)
      have h7 : (1 : ℝ) ≤ 2 ^ (18 * c) + 107 * c := by linarith
      exact le_mul_of_one_le_left h5.le h7
  · refine ⟨compactAllocator, fun us hus => ⟨fun θ s hsl => ?_, fun s hsl => ?_⟩⟩
    · change ValidPlacement M _ (compact _)
      refine compact_valid ?_
      have h1 := (hus.bounds hε1 hsl).1
      have h2 : (0 : ℝ) ≤ ε * M := by positivity
      have h3 : (volume (live (us.take s)) : ℝ) ≤ M := by linarith
      exact_mod_cast h3
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (1 : ℝ) ≤ 2 ^ (18 * c) * ε ^ c := by
        have h2 : ((2 : ℝ) ^ (18 * c)) = (2 ^ 18) ^ c := by
          rw [Real.rpow_mul two_pos.le]
          norm_num
        rw [h2, ← Real.mul_rpow (by norm_num) hε.le]
        refine Real.one_le_rpow ?_ (by linarith)
        rw [div_le_iff₀ (by norm_num)] at hl
        linarith
      have h3 : 0 ≤ 107 * c * ε ^ c := by positivity
      linarith

/-- **Logarithmic overhead with high probability.**  For every `c ≥ 1` there are a constant `K`
and a randomized allocator for every memory size `M` and every `ε < 1/2` such that, for every
admissible update sequence, all placements are valid and every update has overhead at most
`K log (1/ε)`, except with probability at most `K ε^c`. -/
theorem tiny_objects_whp_log (c : ℝ) (hc : 1 ≤ c) :
    ∃ (K : ℝ) (A : ℕ → ℝ → RandomizedAllocator), 0 < K ∧
      ∀ (M : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 → ∀ us : List Update, Admissible M ε us →
        (∀ ω, ∀ s ≤ us.length,
          ValidPlacement M (live (us.take s)) ((A M ε).place ω (us.take s))) ∧
        ∀ s (hs : s < us.length),
          (A M ε).μ {ω | K * Real.log (1 / ε) < (A M ε).overhead ω us s hs} ≤
            ENNReal.ofReal (K * ε ^ c) := by
  have : Nonempty RandomizedAllocator := ⟨compactAllocator⟩
  choose! A hA using exists_allocator c hc
  exact ⟨2 ^ (18 * c) + 107 * c, A, by positivity, hA⟩

/-- **The target theorem.**  For every `c ≥ 1` the overhead of every update is polylogarithmic in
`1/ε` with probability at least `1 - O(ε^c)`. -/
theorem tiny_objects_whp_polylog (c : ℝ) (hc : 1 ≤ c) :
    ∃ (K : ℝ) (d : ℕ) (A : ℕ → ℝ → RandomizedAllocator), 0 < K ∧
      ∀ (M : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 → ∀ us : List Update, Admissible M ε us →
        (∀ ω, ∀ s ≤ us.length,
          ValidPlacement M (live (us.take s)) ((A M ε).place ω (us.take s))) ∧
        ∀ s (hs : s < us.length),
          (A M ε).μ {ω | K * Real.log (1 / ε) ^ d < (A M ε).overhead ω us s hs} ≤
            ENNReal.ofReal (K * ε ^ c) := by
  obtain ⟨K, A, hK, h⟩ := tiny_objects_whp_log c hc
  exact ⟨K, 1, A, hK, by simpa only [pow_one] using h⟩

/-! ## The hypotheses are satisfiable -/

/-- For arbitrarily small `ε` there are admissible sequences that insert an object of the largest
allowed size `ε⁴ M`, insert a second object, and delete the first one. -/
theorem nonvacuity_witness : ∃ (M : ℕ → ℕ) (ε : ℕ → ℝ) (us : ℕ → List Update), ∀ m,
    0 < ε m ∧ ε m < 1 / 2 ∧ ε m = 1 / (m + 3) ∧ Admissible (M m) (ε m) (us m) ∧
      (us m).length = 3 ∧ .insert 0 3 ∈ us m ∧ ((3 : ℕ) : ℝ) = ε m ^ 4 * M m := by
  refine ⟨fun m => 3 * (m + 3) ^ 4, fun m => 1 / (m + 3),
    fun _ => [.insert 0 3, .insert 1 1, .delete 0], fun m => ?_⟩
  have hm : (0 : ℝ) < m + 3 := by positivity
  have hm3 : (3 : ℝ) ≤ m + 3 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hM : (1 / ((m : ℝ) + 3)) ^ 4 * ((3 * (m + 3) ^ 4 : ℕ) : ℝ) = 3 := by
    push_cast
    field_simp
  have hε : 1 / ((m : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hm3
  have hload : (4 : ℝ) ≤ (1 - 1 / ((m : ℝ) + 3)) * ((3 * (m + 3) ^ 4 : ℕ) : ℝ) := by
    have h1 : (81 : ℝ) ≤ (m + 3) ^ 4 := by
      calc (81 : ℝ) = 3 ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hm3 4
    push_cast
    nlinarith
  have hF1 : live [.insert 0 3] = Finsupp.single 0 3 := by
    ext j
    by_cases hj : j = 0 <;> simp [live, Live.apply, hj]
  refine ⟨by positivity, by linarith, rfl, ?_, rfl, by simp, by rw [hM]; norm_num⟩
  intro s hs
  have hs3 : s < 3 := hs
  interval_cases s
  · refine ⟨by simp [live], by norm_num, by rw [hM]; norm_num, ?_⟩
    simp only [live, volume, List.take_zero, List.foldl_nil, Finsupp.support_zero, sum_empty]
    refine le_trans ?_ hload
    norm_num
  · change Legal _ _ (live [.insert 0 3]) (.insert 1 1)
    rw [hF1]
    refine ⟨by simp, by norm_num, by rw [hM]; norm_num, ?_⟩
    have hv : volume (Finsupp.single 0 3) = 3 := by
      rw [volume, Finsupp.support_single 0 (by norm_num : (3 : ℕ) ≠ 0), sum_singleton]
      simp
    rw [hv]
    refine le_trans ?_ hload
    norm_num
  · change live [.insert 0 3, .insert 1 1] 0 ≠ 0
    simp [live, Live.apply]

end TinyRealloc
