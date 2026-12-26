module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

public section

open Set MeasureTheory

namespace MigrationTreeCopies

structure Instance (M J : Type) where
  release : J → ℝ
  deadline : J → ℝ
  work : J → ℝ
  eligible : J → M → Prop

def Instance.window (I : Instance M J) (j : J) : Set ℝ :=
  Ico (I.release j) (I.deadline j)

def Instance.slack (I : Instance M J) (j : J) : ℝ :=
  I.deadline j - I.release j - I.work j

/-- A finite half-open schedule, with physical lanes projected to original machines. -/
structure IntervalSchedule (I : Instance M J) (original : L → M) where
  count : J → ℕ
  lane : (j : J) → Fin (count j) → L
  start : (j : J) → Fin (count j) → ℝ
  stop : (j : J) → Fin (count j) → ℝ
  eligible : ∀ j i, I.eligible j (original (lane j i))
  in_window : ∀ j i, I.release j ≤ start j i ∧ start j i < stop j i ∧
    stop j i ≤ I.deadline j
  work : ∀ j, (∑ i, (stop j i - start j i)) = I.work j
  disjoint : ∀ j j₂ i i₂, (j ≠ j₂ ∨ i.val ≠ i₂.val) →
    (j = j₂ ∨ lane j i = lane j₂ i₂) →
    Disjoint (Ico (start j i) (stop j i)) (Ico (start j₂ i₂) (stop j₂ i₂))

/-- A fixed physical lane for each job with arbitrary measurable running times. -/
structure Nonmigration (I : Instance M J) (c : ℕ) where
  lane : J → M × Fin c
  runs : J → Set ℝ
  eligible : ∀ j, I.eligible j (lane j).1
  measurable : ∀ j, MeasurableSet (runs j)
  in_window : ∀ j, runs j ⊆ I.window j
  work : ∀ j, volume (runs j) = ENNReal.ofReal (I.work j)
  disjoint : ∀ j j₂, j ≠ j₂ → lane j = lane j₂ → Disjoint (runs j) (runs j₂)

private theorem interval_subset {a b x y : ℝ} (h₁ : x ≤ a) (h₂ : b ≤ y) :
    Ico a b ⊆ Ico x y := fun _ ht => ⟨h₁.trans ht.1, ht.2.trans_le h₂⟩

private theorem interval_disjoint {a b x y : ℝ} (h : b ≤ x) :
    Disjoint (Ico a b) (Ico x y) :=
  Set.disjoint_left.mpr fun _ ht hu => (ht.2.trans_le (h.trans hu.1)).false

/-- A common interval longer than the sum of the slacks forbids a shared lane. -/
theorem forced_overlap {I : Instance M J} {c : ℕ} (S : Nonmigration I c)
    {j q : J} (different : j ≠ q) {a z : ℝ} (positive : a < z)
    (jWork : 0 ≤ I.work j) (qWork : 0 ≤ I.work q)
    (jLeft : I.release j ≤ a) (jRight : z ≤ I.deadline j)
    (qLeft : I.release q ≤ a) (qRight : z ≤ I.deadline q)
    (slack : I.slack j + I.slack q < z - a) : S.lane j ≠ S.lane q := by
  intro same
  have running := measure_union (μ := volume) (S.disjoint j q different same) (S.measurable q)
  rw [S.work j, S.work q, ← ENNReal.ofReal_add jWork qWork] at running
  have common : Ico a z ⊆ I.window j ∩ I.window q :=
    fun x hx => ⟨interval_subset jLeft jRight hx, interval_subset qLeft qRight hx⟩
  have bound := add_le_add (measure_mono (μ := volume) (union_subset_union (S.in_window j) (S.in_window q)))
    (measure_mono (μ := volume) common)
  rw [measure_union_add_inter _ (show MeasurableSet (I.window q) from measurableSet_Ico),
    running, Real.volume_Ico] at bound
  change _ ≤ volume (Ico (I.release j) (I.deadline j)) +
    volume (Ico (I.release q) (I.deadline q)) at bound
  have jLen : 0 ≤ I.deadline j - I.release j := by linarith
  have qLen : 0 ≤ I.deadline q - I.release q := by linarith
  rw [Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_add jLen qLen,
    ← ENNReal.ofReal_add (add_nonneg jWork qWork) (sub_nonneg.mpr positive.le)] at bound
  unfold Instance.slack at slack
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by linarith :
    0 < I.work j + I.work q + (z - a))).mpr (by linarith))) bound

abbrev Machines (k H : ℕ) := Fin k ⊕ Fin H

/-- The child occupies [r,x) and the private block occupies [y,d). -/
structure Job (k H : ℕ) where
  a : Fin k
  b : Fin H
  r : ℤ
  x : ℤ
  y : ℤ
  d : ℤ
  child_pos : r < x
  ordered : x ≤ y
  private_pos : y < d

namespace Job

def child (j : Job k H) : Set ℝ := Ico (j.r : ℝ) (j.x : ℝ)
def block (j : Job k H) : Set ℝ := Ico (j.y : ℝ) (j.d : ℝ)
def window (j : Job k H) : Set ℝ := Ico (j.r : ℝ) (j.d : ℝ)

private theorem child_subset (j : Job k H) : j.child ⊆ j.window :=
  interval_subset le_rfl (by exact_mod_cast j.ordered.trans j.private_pos.le)

private theorem block_subset (j : Job k H) : j.block ⊆ j.window :=
  interval_subset (by exact_mod_cast j.child_pos.le.trans j.ordered) le_rfl

def instanceOf (job : J → Job k H) : Instance (Machines k H) J where
  release j := (job j).r
  deadline j := (job j).d
  work j := ((job j).x : ℝ) - (job j).r + ((job j).d : ℝ) - (job j).y
  eligible j m := m = Sum.inl (job j).a ∨ m = Sum.inr (job j).b

private theorem work_pos (job : J → Job k H) (j : J) : 0 < (instanceOf job).work j := by
  have hx : ((job j).r : ℝ) < (job j).x := by exact_mod_cast (job j).child_pos
  have hy : ((job j).y : ℝ) < (job j).d := by exact_mod_cast (job j).private_pos
  change 0 < _ - _ + _ - _
  linarith

private theorem slack_eq (job : J → Job k H) (j : J) :
    (instanceOf job).slack j = ((job j).y : ℝ) - (job j).x := by
  simp only [Instance.slack, instanceOf]
  ring

private def pieceLane (j : Job k H) : Fin 2 → Machines k H :=
  ![Sum.inr j.b, Sum.inl j.a]
private def pieceStart (j : Job k H) : Fin 2 → ℝ := ![(j.r : ℝ), (j.y : ℝ)]
private def pieceStop (j : Job k H) : Fin 2 → ℝ := ![(j.x : ℝ), (j.d : ℝ)]

/-- The two pieces are the child interval on B and the private block on A. -/
def migratory_schedule (job : J → Job k H)
    (separateB : ∀ j q, j ≠ q → (job j).b = (job q).b →
      Disjoint (job j).child (job q).child)
    (separateA : ∀ j q, j ≠ q → (job j).a = (job q).a →
      Disjoint (job j).block (job q).block) : IntervalSchedule (instanceOf job) id where
  count := fun _ => 2
  lane j := pieceLane (job j)
  start j := pieceStart (job j)
  stop j := pieceStop (job j)
  eligible j i := by fin_cases i <;> simp [pieceLane, instanceOf]
  in_window j i := by
    have hx : ((job j).r : ℝ) < (job j).x := by exact_mod_cast (job j).child_pos
    have hy : ((job j).y : ℝ) < (job j).d := by exact_mod_cast (job j).private_pos
    have hxy : ((job j).x : ℝ) ≤ (job j).y := by exact_mod_cast (job j).ordered
    fin_cases i
    · exact ⟨le_rfl, hx, hxy.trans hy.le⟩
    · exact ⟨hx.le.trans hxy, hy, le_rfl⟩
  work j := by simp [Fin.sum_univ_two, pieceStart, pieceStop, instanceOf]; ring
  disjoint j q i u diff same := by
    fin_cases i <;> fin_cases u
    · have jd : j ≠ q := diff.resolve_right (by simp)
      exact separateB j q jd (Sum.inr.inj (same.resolve_left jd))
    · have jq : j = q := same.resolve_right (by simp [pieceLane])
      subst q
      have h : ((job j).x : ℝ) ≤ (job j).y := by exact_mod_cast (job j).ordered
      exact interval_disjoint h
    · have jq : j = q := same.resolve_right (by simp [pieceLane])
      subst q
      have h : ((job j).x : ℝ) ≤ (job j).y := by exact_mod_cast (job j).ordered
      exact (interval_disjoint h).symm
    · have jd : j ≠ q := diff.resolve_right (by simp)
      exact separateA j q jd (Sum.inl.inj (same.resolve_left jd))

private theorem run_subset (job : J → Job k H) (j : J) :
    Ico ((job j).r : ℝ) ((job j).r + (instanceOf job).work j) ⊆ (job j).window := by
  apply interval_subset le_rfl
  have h : ((job j).x : ℝ) ≤ (job j).y := by exact_mod_cast (job j).ordered
  simp only [instanceOf]
  linarith

/-- On copy a of B, the job can run in a single interval from its release. -/
def nonmigratory_schedule (job : J → Job k H)
    (separate : ∀ j q, j ≠ q → (job j).b = (job q).b → (job j).a = (job q).a →
      Disjoint (job j).window (job q).window) : Nonmigration (instanceOf job) k where
  lane j := (Sum.inr (job j).b, (job j).a)
  runs j := Ico (job j).r ((job j).r + (instanceOf job).work j)
  eligible j := Or.inr rfl
  measurable _ := measurableSet_Ico
  in_window j := run_subset job j
  work j := by rw [Real.volume_Ico]; congr 1; ring
  disjoint j q diff eq :=
    (separate j q diff (Sum.inr.inj (congrArg Prod.fst eq)) (congrArg Prod.snd eq)).mono
      (run_subset job j) (run_subset job q)

end Job

private def Nonmigration.restrict {job : J → Job k H} (S : Nonmigration (Job.instanceOf job) c)
    (f : Q → J) (hf : Function.Injective f) : Nonmigration (Job.instanceOf (job ∘ f)) c where
  lane q := S.lane (f q)
  runs q := S.runs (f q)
  eligible q := S.eligible (f q)
  measurable q := S.measurable (f q)
  in_window q := S.in_window (f q)
  work q := S.work (f q)
  disjoint j q diff := S.disjoint (f j) (f q) (hf.ne diff)

/-- A trace consists of distinct A lanes meeting one common interval with small slack. -/
def Trace {job : J → Job k H} (S : Nonmigration (Job.instanceOf job) c)
    (h : ℕ) (D lo hi : ℤ) : Prop :=
  ∃ a z : ℝ, (lo : ℝ) ≤ a ∧ z ≤ (hi : ℝ) ∧ (D : ℝ) ≤ z - a ∧
    ∃ pick : Fin h → J,
      (∀ i, (S.lane (pick i)).1 = Sum.inl (job (pick i)).a ∧
        ((job (pick i)).r : ℝ) ≤ a ∧ z ≤ (job (pick i)).d ∧
        2 * ((Job.instanceOf job).slack (pick i)) < z - a) ∧
      Function.Injective (S.lane ∘ pick)

structure Gadget (k H h : ℕ) (D hi : ℤ) where
  lo : ℤ
  width : D ≤ hi - lo
  J : Type
  finite : Finite J
  jobs_nonempty : 0 < k → 0 < h → Nonempty J
  job : J → Job k H
  bounds : ∀ j, lo ≤ (job j).r ∧ (job j).d ≤ hi
  level : ∀ j, (job j).b.val < h
  separateB : ∀ j q, j ≠ q → (job j).b = (job q).b → Disjoint (job j).child (job q).child
  separateA : ∀ j q, j ≠ q → (job j).a = (job q).a → Disjoint (job j).block (job q).block
  separateCopy : ∀ j q, j ≠ q → (job j).b = (job q).b → (job j).a = (job q).a →
    Disjoint (job j).window (job q).window
  trace : ∀ c, c < k → ∀ S : Nonmigration (Job.instanceOf job) c, Trace S h D lo hi

private def Gadget.empty (k H : ℕ) (D hi : ℤ) : Gadget k H 0 D hi where
  lo := hi - D
  width := by omega
  J := Fin 0
  finite := inferInstance
  jobs_nonempty := by simp
  job := fun i => i.elim0
  bounds := fun i => i.elim0
  level := fun i => i.elim0
  separateB := fun i => i.elim0
  separateA := fun i => i.elim0
  separateCopy := fun i => i.elim0
  trace _ _ _ := by
    refine ⟨((hi - D : ℤ) : ℝ), (hi : ℝ), le_rfl, le_rfl, ?_, id, (fun i => i.elim0), ?_⟩
    · push_cast; linarith
    · intro i; exact Fin.elim0 i

/-- Children are laid out consecutively by prepending to a suffix. -/
structure Forest (k H h : ℕ) (D e : ℤ) (n : ℕ) where
  lo : ℤ
  lo_le : lo ≤ e
  stop : Fin n → ℤ
  demand : Fin n → ℤ
  child : (i : Fin n) → Gadget k H h (demand i) (stop i)
  base_le : ∀ i, lo ≤ (child i).lo
  end_le : ∀ i, stop i ≤ e
  ordered : ∀ i j, i < j → stop i ≤ (child j).lo
  demand_ge : ∀ i, D ≤ demand i
  slack_lt : ∀ i, 2 * (e - stop i) < demand i

private def Forest.empty (k H h : ℕ) (D e : ℤ) : Forest k H h D e 0 where
  lo := e
  lo_le := le_rfl
  stop := fun i => i.elim0
  demand := fun i => i.elim0
  child := fun i => i.elim0
  base_le := fun i => i.elim0
  end_le := fun i => i.elim0
  ordered := fun i => i.elim0
  demand_ge := fun i => i.elim0
  slack_lt := fun i => i.elim0

private def Forest.prepend (F : Forest k H h D e n) (Dpos : 0 < D)
    (G : Gadget k H h (D + 2 * (e - F.lo)) F.lo) : Forest k H h D e (n + 1) := by
  have gLo : G.lo ≤ F.lo := by have := G.width; have := F.lo_le; omega
  refine {
    lo := G.lo
    lo_le := gLo.trans F.lo_le
    stop := Fin.cases (motive := fun _ => ℤ) F.lo F.stop
    demand := Fin.cases (motive := fun _ => ℤ) (D + 2 * (e - F.lo)) F.demand
    child := Fin.cases (motive := fun i => Gadget k H h
      (Fin.cases (motive := fun _ => ℤ) (D + 2 * (e - F.lo)) F.demand i) (Fin.cases (motive := fun _ => ℤ) F.lo F.stop i)) G F.child
    base_le := ?_, end_le := ?_, ordered := ?_, demand_ge := ?_, slack_lt := ?_ }
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_rfl
    · exact gLo.trans (F.base_le j)
  · intro i
    exact Fin.cases (motive := fun i => Fin.cases (motive := fun _ => ℤ) F.lo F.stop i ≤ e) F.lo_le F.end_le i
  · intro i j hij
    revert hij
    refine Fin.cases ?_ (fun x => ?_) i
    · refine Fin.cases ?_ (fun y _ => F.base_le y) j
      simp
    · refine Fin.cases ?_ (fun y hxy => F.ordered x y (by simpa using hxy)) j
      simp
  · intro i
    refine Fin.cases ?_ (fun j => F.demand_ge j) i
    change D ≤ D + 2 * (e - F.lo)
    have := F.lo_le
    omega
  · intro i
    refine Fin.cases ?_ (fun j => F.slack_lt j) i
    change 2 * (e - F.lo) < D + 2 * (e - F.lo)
    omega

theorem forest_exists (atHeight : ∀ D : ℤ, 0 < D →
    ∃ W : ℤ, D ≤ W ∧ ∀ e : ℤ, ∃ G : Gadget k H h D e, G.lo = e - W)
    {D : ℤ} (Dpos : 0 < D) (n : ℕ) :
    ∃ W : ℤ, 0 ≤ W ∧ ∀ e : ℤ, ∃ F : Forest k H h D e n, F.lo = e - W := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun e => ⟨Forest.empty k H h D e, by simp [Forest.empty]⟩⟩
  | succ n ih =>
    obtain ⟨W, Wnonneg, suffix⟩ := ih
    obtain ⟨V, Vge, head⟩ := atHeight (D + 2 * W) (by omega)
    refine ⟨W + V, by omega, fun e => ?_⟩
    obtain ⟨F, hF⟩ := suffix e
    have eq : D + 2 * W = D + 2 * (e - F.lo) := by omega
    obtain ⟨G, hG⟩ : ∃ G : Gadget k H h (D + 2 * (e - F.lo)) F.lo, G.lo = F.lo - V := by
      rw [← eq]
      exact head F.lo
    refine ⟨F.prepend Dpos G, ?_⟩
    change G.lo = e - (W + V)
    omega

namespace Forest

abbrev Jobs (F : Forest k H h D e k) := Fin k ⊕ ((i : Fin k) × (F.child i).J)

private def rootJob (F : Forest k H h D e k) (Dpos : 0 < D) (b : Fin H)
    {d : ℤ} (endpos : e < d) (i : Fin k) : Job k H where
  a := i
  b := b
  r := (F.child i).lo
  x := F.stop i
  y := e
  d := d
  child_pos := by have := (F.child i).width; have := F.demand_ge i; omega
  ordered := F.end_le i
  private_pos := endpos

def nodeJob (F : Forest k H h D e k) (Dpos : 0 < D) (b : Fin H)
    {d : ℤ} (endpos : e < d) : F.Jobs → Job k H
  | Sum.inl i => F.rootJob Dpos b endpos i
  | Sum.inr ⟨i, j⟩ => (F.child i).job j

private theorem child_windows_disjoint (F : Forest k H h D e k) {i q : Fin k}
    (different : i ≠ q) (j : (F.child i).J) (u : (F.child q).J) :
    Disjoint ((F.child i).job j).window ((F.child q).job u).window := by
  rcases lt_or_gt_of_ne different with before | after
  · exact interval_disjoint (by exact_mod_cast
      ((F.child i).bounds j).2.trans ((F.ordered i q before).trans ((F.child q).bounds u).1))
  · exact (interval_disjoint (by exact_mod_cast
      ((F.child q).bounds u).2.trans ((F.ordered q i after).trans ((F.child i).bounds j).1))).symm

private theorem root_child_disjoint (F : Forest k H h D e k) (Dpos : 0 < D)
    (b : Fin H) {d : ℤ} (endpos : e < d) (i q : Fin k) (j : (F.child q).J) :
    Disjoint (F.rootJob Dpos b endpos i).block ((F.child q).job j).block := by
  apply Disjoint.symm
  apply interval_disjoint
  change (((F.child q).job j).d : ℝ) ≤ (e : ℝ)
  exact_mod_cast ((F.child q).bounds j).2.trans (F.end_le q)

private theorem no_same_B (F : Forest k H h D e k) {b : Fin H} (hb : b.val = h)
    (i : Fin k) (j : (F.child i).J) : b ≠ ((F.child i).job j).b := by
  intro eq
  have := (F.child i).level j
  rw [← eq, hb] at this
  exact (lt_irrefl h) this

theorem node_separateB (F : Forest k H h D e k) (Dpos : 0 < D) (b : Fin H)
    (hb : b.val = h) {d : ℤ} (endpos : e < d) (j q : F.Jobs) (diff : j ≠ q)
    (eq : (F.nodeJob Dpos b endpos j).b = (F.nodeJob Dpos b endpos q).b) :
    Disjoint (F.nodeJob Dpos b endpos j).child (F.nodeJob Dpos b endpos q).child := by
  rcases j with i | ⟨i, j⟩ <;> rcases q with q | ⟨q, u⟩
  · have different : i ≠ q := fun same => diff (congrArg Sum.inl same)
    rcases lt_or_gt_of_ne different with before | after
    · exact interval_disjoint (show ((F.stop i : ℤ) : ℝ) ≤ ((F.child q).lo : ℝ) by
        exact_mod_cast F.ordered i q before)
    · exact (interval_disjoint (show ((F.stop q : ℤ) : ℝ) ≤ ((F.child i).lo : ℝ) by
        exact_mod_cast F.ordered q i after)).symm
  · exact (F.no_same_B hb q u eq).elim
  · exact (F.no_same_B hb i j eq.symm).elim
  · by_cases same : i = q
    · subst q
      exact (F.child i).separateB j u (fun he => diff (by subst u; rfl)) eq
    · exact (F.child_windows_disjoint same j u).mono (Job.child_subset _) (Job.child_subset _)

theorem node_separateA (F : Forest k H h D e k) (Dpos : 0 < D) (b : Fin H)
    {d : ℤ} (endpos : e < d) (j q : F.Jobs) (diff : j ≠ q)
    (eq : (F.nodeJob Dpos b endpos j).a = (F.nodeJob Dpos b endpos q).a) :
    Disjoint (F.nodeJob Dpos b endpos j).block (F.nodeJob Dpos b endpos q).block := by
  rcases j with i | ⟨i, j⟩ <;> rcases q with q | ⟨q, u⟩
  · exact (diff (congrArg Sum.inl eq)).elim
  · exact F.root_child_disjoint Dpos b endpos i q u
  · exact (F.root_child_disjoint Dpos b endpos q i j).symm
  · by_cases same : i = q
    · subst q
      exact (F.child i).separateA j u (fun he => diff (by subst u; rfl)) eq
    · exact (F.child_windows_disjoint same j u).mono (Job.block_subset _) (Job.block_subset _)

theorem node_separateCopy (F : Forest k H h D e k) (Dpos : 0 < D) (b : Fin H)
    (hb : b.val = h) {d : ℤ} (endpos : e < d) (j q : F.Jobs) (diff : j ≠ q)
    (eqB : (F.nodeJob Dpos b endpos j).b = (F.nodeJob Dpos b endpos q).b)
    (eqA : (F.nodeJob Dpos b endpos j).a = (F.nodeJob Dpos b endpos q).a) :
    Disjoint (F.nodeJob Dpos b endpos j).window (F.nodeJob Dpos b endpos q).window := by
  rcases j with i | ⟨i, j⟩ <;> rcases q with q | ⟨q, u⟩
  · exact (diff (congrArg Sum.inl eqA)).elim
  · exact (F.no_same_B hb q u eqB).elim
  · exact (F.no_same_B hb i j eqB.symm).elim
  · by_cases same : i = q
    · subst q
      exact (F.child i).separateCopy j u (fun he => diff (by subst u; rfl)) eqB eqA
    · exact F.child_windows_disjoint same j u

private theorem short_slacks_distinct {job : J → Job k H}
    (S : Nonmigration (Job.instanceOf job) c) {j q : J} (diff : j ≠ q)
    {a z : ℝ} (pos : a < z)
    (hj : ((job j).r : ℝ) ≤ a ∧ z ≤ (job j).d ∧
      2 * (Job.instanceOf job).slack j < z - a)
    (hq : ((job q).r : ℝ) ≤ a ∧ z ≤ (job q).d ∧
      2 * (Job.instanceOf job).slack q < z - a) : S.lane j ≠ S.lane q :=
  forced_overlap S diff pos (Job.work_pos job j).le (Job.work_pos job q).le
    hj.1 hj.2.1 hq.1 hq.2.1 (by linarith [hj.2.2, hq.2.2])

/-- If there are fewer than k copies, some new job must use A. Its child
supplies a common interval and a trace that this job extends by one lane. -/
theorem extend_trace (F : Forest k H h D e k) (Dpos : 0 < D) (b : Fin H)
    {d : ℤ} (endpos : e < d) (large : 2 * (e - F.lo) < d - e)
    {c : ℕ} (few : c < k) (S : Nonmigration (Job.instanceOf (F.nodeJob Dpos b endpos)) c) :
    Trace S (h + 1) D F.lo d := by
  let job := F.nodeJob Dpos b endpos
  have privateOverlap (i : Fin k) : ((job (Sum.inl i)).r : ℝ) ≤ e ∧
      (d : ℝ) ≤ (job (Sum.inl i)).d ∧
      2 * (Job.instanceOf job).slack (Sum.inl i) < (d : ℝ) - e := by
    rw [Job.slack_eq]
    change ((F.child i).lo : ℝ) ≤ e ∧ (d : ℝ) ≤ d ∧
      2 * ((e : ℝ) - F.stop i) < (d : ℝ) - e
    have childLe : (F.child i).lo ≤ F.stop i := (F.rootJob Dpos b endpos i).child_pos.le
    have startLe : F.lo ≤ F.stop i := (F.base_le i).trans childLe
    refine ⟨by exact_mod_cast childLe.trans (F.end_le i), le_rfl, ?_⟩
    exact_mod_cast (show 2 * (e - F.stop i) < d - e by omega)
  have someA : ∃ i : Fin k, (S.lane (Sum.inl i)).1 = Sum.inl i := by
    by_contra! allB
    have onB (i : Fin k) : (S.lane (Sum.inl i)).1 = Sum.inr b :=
      (S.eligible (Sum.inl i)).resolve_left (allB i)
    have inject : Function.Injective (fun i : Fin k => (S.lane (Sum.inl i)).2) := by
      intro i q sameLane
      by_contra diff
      have rd : (Sum.inl i : F.Jobs) ≠ Sum.inl q := fun eq => diff (Sum.inl.inj eq)
      have pos : (e : ℝ) < d := by exact_mod_cast endpos
      exact short_slacks_distinct S rd pos (privateOverlap i) (privateOverlap q)
        (Prod.ext ((onB i).trans (onB q).symm) sameLane)
    have card := Fintype.card_le_of_injective _ inject
    simp only [Fintype.card_fin] at card
    omega
  obtain ⟨i, hi⟩ := someA
  let embed (j : (F.child i).J) : F.Jobs := Sum.inr ⟨i, j⟩
  have embed_inj : Function.Injective embed := by
    intro j q eq
    simpa [embed] using eq
  let childSchedule : Nonmigration (Job.instanceOf (F.child i).job) c := S.restrict embed embed_inj
  obtain ⟨a, z, left, right, length, pick, tight, distinct⟩ :=
    (F.child i).trace c few childSchedule
  have demandReal : (D : ℝ) ≤ F.demand i := by exact_mod_cast F.demand_ge i
  have positive : a < z := by
    have dpos : (0 : ℝ) < D := by exact_mod_cast Dpos
    linarith
  have headTight : ((job (Sum.inl i)).r : ℝ) ≤ a ∧ z ≤ (job (Sum.inl i)).d ∧
      2 * (Job.instanceOf job).slack (Sum.inl i) < z - a := by
    refine ⟨left, right.trans ?_, ?_⟩
    · change (F.stop i : ℝ) ≤ (d : ℝ)
      exact_mod_cast (F.end_le i).trans endpos.le
    · rw [Job.slack_eq]
      change 2 * ((e : ℝ) - F.stop i) < z - a
      have bound : 2 * ((e : ℝ) - F.stop i) < (F.demand i : ℝ) := by
        exact_mod_cast F.slack_lt i
      exact bound.trans_le length
  have leftAll : (F.lo : ℝ) ≤ a := (by exact_mod_cast F.base_le i :
    (F.lo : ℝ) ≤ ((F.child i).lo : ℝ)).trans left
  let path : Fin (h + 1) → F.Jobs := Fin.cases (Sum.inl i) (embed ∘ pick)
  refine ⟨a, z, leftAll, headTight.2.1, demandReal.trans length, path, ?_, ?_⟩
  · intro t
    refine Fin.cases ?_ (fun u => ?_) t
    · exact ⟨hi, headTight⟩
    · exact tight u
  · have headNe (u : Fin h) : S.lane (Sum.inl i) ≠ S.lane (embed (pick u)) :=
      short_slacks_distinct S (by simp [embed]) positive headTight (tight u).2
    intro t u
    refine Fin.cases ?_ (fun t₂ => ?_) t
    · refine Fin.cases (fun _ => rfl) (fun u₂ eq => (headNe u₂ eq).elim) u
    · refine Fin.cases (fun eq => (headNe t₂ eq.symm).elim) (fun u₂ eq => ?_) u
      exact congrArg Fin.succ (distinct eq)

private def assemble (F : Forest k H h D e k) (Dpos : 0 < D) (b : Fin H)
    (hb : b.val = h) {d : ℤ} (endpos : e < d) (large : 2 * (e - F.lo) < d - e)
    (width : D ≤ d - F.lo) : Gadget k H (h + 1) D d where
  lo := F.lo
  width := width
  J := F.Jobs
  finite := by
    let (i : Fin k) : Finite (F.child i).J := (F.child i).finite
    infer_instance
  jobs_nonempty kpos _ := ⟨Sum.inl ⟨0, kpos⟩⟩
  job := F.nodeJob Dpos b endpos
  bounds j := by
    rcases j with i | ⟨i, j⟩
    · exact ⟨F.base_le i, le_rfl⟩
    · have bounds := (F.child i).bounds j
      exact ⟨(F.base_le i).trans bounds.1, bounds.2.trans ((F.end_le i).trans endpos.le)⟩
  level j := by
    rcases j with i | ⟨i, j⟩
    · change b.val < h + 1
      omega
    · exact ((F.child i).level j).trans (Nat.lt_succ_self h)
  separateB := F.node_separateB Dpos b hb endpos
  separateA := F.node_separateA Dpos b endpos
  separateCopy := F.node_separateCopy Dpos b hb endpos
  trace _ few S := F.extend_trace Dpos b endpos large few S

end Forest

/-- The width depends on the height and the requested minimum length, and is
independent of the endpoint. This lets the induction place every child integrally. -/
theorem gadget_exists (k H h : ℕ) (height : h ≤ H) (D : ℤ) (Dpos : 0 < D) :
    ∃ W : ℤ, D ≤ W ∧ ∀ e : ℤ, ∃ G : Gadget k H h D e, G.lo = e - W := by
  induction h generalizing D with
  | zero => exact ⟨D, le_rfl, fun e => ⟨Gadget.empty k H D e, rfl⟩⟩
  | succ h ih =>
    have hH : h < H := by omega
    obtain ⟨W, Wnonneg, children⟩ := forest_exists (ih hH.le) Dpos k
    let T := 2 * W + D
    have Tpos : 0 < T := by dsimp [T]; omega
    refine ⟨W + T, by dsimp [T]; omega, fun e => ?_⟩
    obtain ⟨F, hF⟩ := children (e - T)
    have endpos : e - T < e := by omega
    have large : 2 * (e - T - F.lo) < e - (e - T) := by dsimp [T] at *; omega
    have width : D ≤ e - F.lo := by dsimp [T] at *; omega
    refine ⟨F.assemble Dpos ⟨h, hH⟩ rfl endpos large width, ?_⟩
    change F.lo = e - (W + T)
    omega

/-- A trace of length h gives an injection into the k times c physical A lanes. -/
theorem trace_capacity {job : J → Job k H} {S : Nonmigration (Job.instanceOf job) c}
    (trace : Trace S h D lo hi) : h ≤ k * c := by
  obtain ⟨_, _, _, _, _, pick, tight, distinct⟩ := trace
  let f (i : Fin h) : Fin k × Fin c := ((job (pick i)).a, (S.lane (pick i)).2)
  have injection : Function.Injective f := by
    intro i q eq
    apply distinct
    apply Prod.ext
    · exact (tight i).1.trans ((congrArg (Sum.inl ∘ Prod.fst) eq).trans (tight q).1.symm)
    · change (f i).2 = (f q).2
      exact congrArg Prod.snd eq
  simpa using Fintype.card_le_of_injective f injection

/-- The gadget at height k(k-1)+1 forbids every smaller copy count. -/
theorem gadget_lower_bound (G : Gadget k H (k * (k - 1) + 1) D hi)
    {c : ℕ} (S : Nonmigration (Job.instanceOf G.job) c) : k ≤ c := by
  by_contra! few
  have cap := trace_capacity (G.trace c few S)
  have bound := Nat.mul_le_mul_left k (show c ≤ k - 1 by omega)
  omega

/-- Every job has positive integral work, an integral window starting at a
nonnegative time, and exactly two distinct eligible originals. -/
def IntegralTwoChoice (I : Instance M J) : Prop :=
  ∀ j, ∃ r d p : ℤ, 0 ≤ r ∧ r < d ∧ 0 < p ∧
    I.release j = r ∧ I.deadline j = d ∧ I.work j = p ∧
    ∃ a b : M, a ≠ b ∧ ∀ m, I.eligible j m ↔ m = a ∨ m = b

/-- Feasibility on one copy of each original with two finite pieces per job. -/
def TwoPieceMigration (I : Instance M J) : Prop :=
  ∃ S : IntervalSchedule I id, ∀ j, S.count j = 2

/-- Feasibility with one contiguous half-open interval on a fixed copy per job. -/
def ContiguousNonmigration (I : Instance M J) (c : ℕ) : Prop :=
  ∃ S : Nonmigration I c, ∀ j, S.runs j = Ico (I.release j) (I.release j + I.work j)

theorem exact_family (k : ℕ) (atLeastTwo : 2 ≤ k) :
    ∃ (M J : Type) (machines : Fintype M) (_ : Fintype J) (I : Instance M J),
      @Fintype.card M machines = k ^ 2 + 1 ∧ Nonempty J ∧ IntegralTwoChoice I ∧
      TwoPieceMigration I ∧ ContiguousNonmigration I k ∧
      ∀ c, Nonempty (Nonmigration I c) → k ≤ c := by
  let h := k * (k - 1) + 1
  obtain ⟨W, _, existsGadget⟩ := gadget_exists k h h le_rfl 1 (by norm_num)
  obtain ⟨G, start⟩ := existsGadget W
  have origin : G.lo = 0 := by omega
  have kpos : 0 < k := by omega
  have hpos : 0 < h := by dsimp [h]; omega
  let : Finite G.J := G.finite
  classical
  refine ⟨Machines k h, G.J, inferInstance, Fintype.ofFinite G.J, Job.instanceOf G.job,
    ?_, G.jobs_nonempty kpos hpos, ?_, ?_, ?_, ?_⟩
  · have hk : (k - 1).succ = k := by omega
    have mul := Nat.mul_succ k (k - 1)
    rw [hk] at mul
    simp only [Machines, Fintype.card_sum, Fintype.card_fin, h, pow_two]
    rw [mul]
    omega
  · intro j
    let u := G.job j
    have rnonneg : 0 ≤ u.r := origin ▸ (G.bounds j).1
    refine ⟨u.r, u.d, u.x - u.r + u.d - u.y, rnonneg,
      by have := u.child_pos; have := u.ordered; have := u.private_pos; omega,
      by have := u.child_pos; have := u.private_pos; omega, rfl, rfl, ?_,
      Sum.inl u.a, Sum.inr u.b, by simp, fun _ => Iff.rfl⟩
    change (u.x : ℝ) - u.r + u.d - u.y = ((u.x - u.r + u.d - u.y : ℤ) : ℝ)
    push_cast
    rfl
  · exact ⟨Job.migratory_schedule G.job G.separateB G.separateA, fun _ => rfl⟩
  · exact ⟨Job.nonmigratory_schedule G.job G.separateCopy, fun _ => rfl⟩
  · rintro c ⟨S⟩
    exact gadget_lower_bound G S

/-- The requested growth estimate at k=t². -/
theorem log_square_bound (t : ℕ) (ht : 2 ≤ t) :
    Real.log ((((t ^ 2) ^ 2 + 1 : ℕ) : ℝ)) ≤ 5 * (t : ℝ) := by
  have tt : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have tpos : (0 : ℝ) < t := by linarith
  have one : 1 ≤ (t : ℝ) ^ 4 := one_le_pow₀ (by linarith) (n := 4)
  have fourth : (0 : ℝ) ≤ (t : ℝ) ^ 4 := by positivity
  have lePower : (t : ℝ) ^ 4 + 1 ≤ (t : ℝ) ^ 5 := calc
    _ ≤ (t : ℝ) ^ 4 + (t : ℝ) ^ 4 := add_le_add le_rfl one
    _ = 2 * (t : ℝ) ^ 4 := by ring
    _ ≤ (t : ℝ) * (t : ℝ) ^ 4 := mul_le_mul_of_nonneg_right tt fourth
    _ = (t : ℝ) ^ 5 := by ring
  have arg : ((((t ^ 2) ^ 2 + 1 : ℕ) : ℝ)) = (t : ℝ) ^ 4 + 1 := by push_cast; ring
  rw [arg]
  calc
    Real.log ((t : ℝ) ^ 4 + 1) ≤ Real.log ((t : ℝ) ^ 5) :=
      Real.log_le_log (by positivity) lePower
    _ = 5 * Real.log (t : ℝ) := by rw [Real.log_pow]; norm_num
    _ ≤ 5 * (t : ℝ) := by linarith [Real.log_le_sub_one_of_pos tpos]

/-- There is no absolute logarithmic bound, even for the integral two-choice subclass. -/
theorem no_log_bound_two_choice :
    ¬ ∃ C : ℝ, ∀ (M J : Type) (machines : Fintype M) (_ : Fintype J) (I : Instance M J),
      0 < @Fintype.card M machines → IntegralTwoChoice I → Nonempty (IntervalSchedule I id) →
      ∃ c : ℕ, Nonempty (Nonmigration I c) ∧
        (c : ℝ) ≤ C * (1 + Real.log (@Fintype.card M machines : ℝ)) := by
  rintro ⟨C, uniform⟩
  let Cpos := max C 0
  have hn : 0 ≤ Cpos := le_max_right _ _
  have hC : C ≤ Cpos := le_max_left _ _
  obtain ⟨t, big⟩ := exists_nat_gt (max 2 (6 * Cpos))
  have htR : (2 : ℝ) < t := (le_max_left _ _).trans_lt big
  have ht : 2 ≤ t := by exact_mod_cast htR.le
  have htpos : (0 : ℝ) < t := by linarith
  have htBig : 6 * Cpos < (t : ℝ) := (le_max_right _ _).trans_lt big
  let k := t ^ 2
  have ktwo : 2 ≤ k := by dsimp [k]; nlinarith
  obtain ⟨M, J, machines, jobs, I, card, _, integral, ⟨S, _⟩, _, lower⟩ := exact_family k ktwo
  have cardpos : 0 < @Fintype.card M machines := by rw [card]; omega
  obtain ⟨c, feasible, small⟩ := uniform M J machines jobs I cardpos integral ⟨S⟩
  rw [card] at small
  have logNonnegative : 0 ≤ Real.log ((k ^ 2 + 1 : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have hc : 1 ≤ k ^ 2 + 1 := by omega
    exact_mod_cast hc
  have kgrowth : (k : ℝ) = (t : ℝ) * (t : ℝ) := by simp [k, pow_two]
  have lowerReal : (k : ℝ) ≤ (c : ℝ) := by exact_mod_cast lower c feasible
  have logBound : Real.log ((k ^ 2 + 1 : ℕ) : ℝ) ≤ 5 * (t : ℝ) := log_square_bound t ht
  have contradiction : (c : ℝ) < (k : ℝ) := calc
    (c : ℝ) ≤ C * (1 + Real.log ((k ^ 2 + 1 : ℕ) : ℝ)) := small
    _ ≤ Cpos * (1 + Real.log ((k ^ 2 + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hC (by linarith)
    _ ≤ Cpos * (6 * (t : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hn
    _ = (6 * Cpos) * (t : ℝ) := by ring
    _ < (t : ℝ) * (t : ℝ) := mul_lt_mul_of_pos_right htBig htpos
    _ = (k : ℝ) := kgrowth.symm
  exact (not_lt_of_ge lowerReal) contradiction

/-- No real constant works uniformly over arbitrary finite machine and job types. -/
theorem no_log_bound :
    ¬ ∃ C : ℝ, ∀ (M J : Type) (machines : Fintype M) (_ : Fintype J) (I : Instance M J),
      0 < @Fintype.card M machines → Nonempty (IntervalSchedule I id) →
      ∃ c : ℕ, Nonempty (Nonmigration I c) ∧
        (c : ℝ) ≤ C * (1 + Real.log (@Fintype.card M machines : ℝ)) := by
  rintro ⟨C, uniform⟩
  exact no_log_bound_two_choice ⟨C, fun M J machines jobs I positive _ feasible =>
    uniform M J machines jobs I positive feasible⟩

theorem nonvacuity_witness :
    ∃ (M J : Type) (machines : Fintype M) (_ : Fintype J) (I : Instance M J),
      @Fintype.card M machines = 5 ∧ Nonempty J ∧ IntegralTwoChoice I ∧
      TwoPieceMigration I ∧ ContiguousNonmigration I 2 ∧ ¬ Nonempty (Nonmigration I 1) := by
  obtain ⟨M, J, machines, jobs, I, card, nonempty, integral, migrate, fixed, lower⟩ :=
    exact_family 2 (by decide)
  exact ⟨M, J, machines, jobs, I, card, nonempty, integral, migrate, fixed, fun impossible =>
    (by decide : ¬ 2 ≤ 1) (lower 1 impossible)⟩

end MigrationTreeCopies
