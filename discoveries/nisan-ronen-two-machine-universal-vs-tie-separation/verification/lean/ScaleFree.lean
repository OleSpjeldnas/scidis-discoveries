import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Scale-free mechanisms are optimal on two unrelated machines

`ScaleFree.main`: the best makespan ratio that universally truthful randomized mechanisms reach for all
numbers of jobs equals the best ratio of laws on scale-free truthful mechanisms, and it is at least
`197/125 = 1.576`.
-/

open MeasureTheory Filter Topology Finset

namespace ScaleFree

/-! ### The model -/

abbrev Cost := {r : ℝ // 0 < r}
/-- One machine's report: a positive cost for each job. -/
abbrev Report (m : ℕ) := Fin m → Cost
def load {m : ℕ} (x : Report m) (S : Finset (Fin m)) : ℝ := ∑ i ∈ S, (x i : ℝ)
/-- Makespan when machine one gets `S` and machine two gets the other jobs. -/
noncomputable def makespan {m : ℕ} (x y : Report m) (S : Finset (Fin m)) : ℝ := max (load x S) (load y Sᶜ)
noncomputable def opt {m : ℕ} (x y : Report m) : ℝ :=
  (univ : Finset (Finset (Fin m))).inf' univ_nonempty (makespan x y)

/-- A deterministic truthful mechanism with real payments. -/
structure Mechanism (m : ℕ) where
  alloc : Report m → Report m → Finset (Fin m)
  pay₁ : Report m → Report m → ℝ
  pay₂ : Report m → Report m → ℝ
  truthful₁ : ∀ x x' y, pay₁ x' y - load x (alloc x' y) ≤ pay₁ x y - load x (alloc x y)
  truthful₂ : ∀ x y y', pay₂ x y' - load y (alloc x y')ᶜ ≤ pay₂ x y - load y (alloc x y)ᶜ

def scale {m : ℕ} (c : Cost) (x : Report m) : Report m := fun j => ⟨c.1 * (x j).1, mul_pos c.2 (x j).2⟩
def Mechanism.IsScaleFree {m : ℕ} (M : Mechanism m) : Prop :=
  ∀ c x y, M.alloc (scale c x) (scale c y) = M.alloc x y

/-- `M`, drawn from the report-independent law `μ`, has expected makespan at most `R` times the optimum. -/
structure Guarantee {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ} (M : Ω → Mechanism m) (R : ℝ) :
    Prop where
  meas : ∀ x y S, MeasurableSet {ω | (M ω).alloc x y = S}
  bound : ∀ x y, ∫ ω, makespan x y ((M ω).alloc x y) ∂μ ≤ R * opt x y

/-- Some universally truthful mechanism on `m` jobs has ratio `R`. -/
def Achieves (m : ℕ) (R : ℝ) : Prop := ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
  (_ : IsProbabilityMeasure μ) (M : Ω → Mechanism m), Guarantee μ M R
/-- Some law on scale-free truthful mechanisms on `m` jobs has ratio `R`. -/
def AchievesScaleFree (m : ℕ) (R : ℝ) : Prop := ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
  (_ : IsProbabilityMeasure μ) (M : Ω → Mechanism m), (∀ ω, (M ω).IsScaleFree) ∧ Guarantee μ M R

noncomputable def universalRatio : ℝ := sInf {R | ∀ m, Achieves m R}
noncomputable def scaleFreeRatio : ℝ := sInf {R | ∀ m, AchievesScaleFree m R}

/-! ### Truthful rules on positive rational reports -/

/-- Positive rationals. -/
abbrev PR := {q : ℚ // 0 < q}
abbrev Vec (m : ℕ) := Fin m → PR

noncomputable def rv (x : PR) : ℝ := ((x.1 : ℚ) : ℝ)
lemma rv_pos (x : PR) : 0 < rv x := by unfold rv; exact_mod_cast x.2
lemma rv_between {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : ∃ r : PR, a < rv r ∧ rv r < b := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
  exact ⟨⟨q, by exact_mod_cast ha.trans_lt h1⟩, h1, h2⟩
lemma rv_above (a : ℝ) : ∃ r : PR, a < rv r := by
  obtain ⟨r, h, _⟩ := rv_between (le_max_right a 0) (lt_add_one (max a 0))
  exact ⟨r, (le_max_left _ _).trans_lt h⟩

noncomputable def ld {m : ℕ} (x : Vec m) (S : Finset (Fin m)) : ℝ := ∑ i ∈ S, rv (x i)
noncomputable def ms {m : ℕ} (x y : Vec m) (S : Finset (Fin m)) : ℝ := max (ld x S) (ld y Sᶜ)

lemma ld_nonneg {m : ℕ} (x : Vec m) (S : Finset (Fin m)) : 0 ≤ ld x S :=
  sum_nonneg fun i _ => (rv_pos _).le
lemma ms_nonneg {m : ℕ} (x y : Vec m) (S : Finset (Fin m)) : 0 ≤ ms x y S :=
  (ld_nonneg x S).trans (le_max_left _ _)
lemma le_ld {m : ℕ} (x : Vec m) {S : Finset (Fin m)} {i : Fin m} (h : i ∈ S) : rv (x i) ≤ ld x S :=
  single_le_sum (f := fun i => rv (x i)) (fun i _ => (rv_pos _).le) h

/-- A deterministic truthful mechanism on positive rational reports. -/
structure Rule (m : ℕ) where
  a : Vec m → Vec m → Finset (Fin m)
  p : Vec m → Vec m → ℝ
  q : Vec m → Vec m → ℝ
  ic₁ : ∀ x x' y, p x' y - ld x (a x' y) ≤ p x y - ld x (a x y)
  ic₂ : ∀ x y y', q x y' - ld y (a x y')ᶜ ≤ q x y - ld y (a x y)ᶜ

namespace Rule
variable {m : ℕ} (r : Rule m)

def Full : Prop := ∀ y S, ∃ x, r.a x y = S

open Classical in
noncomputable def price (y : Vec m) (S : Finset (Fin m)) : ℝ :=
  if h : ∃ x, r.a x y = S then r.p h.choose y else 0

lemma price_eq (x y : Vec m) : r.price y (r.a x y) = r.p x y := by
  have h : ∃ x', r.a x' y = r.a x y := ⟨x, rfl⟩
  have hc := h.choose_spec
  unfold price; rw [dif_pos h]
  have h1 := r.ic₁ x h.choose y
  have h2 := r.ic₁ h.choose x y
  rw [hc] at h1 h2
  linarith

lemma best (hf : r.Full) (x y : Vec m) (S : Finset (Fin m)) :
    r.price y S - ld x S ≤ r.price y (r.a x y) - ld x (r.a x y) := by
  obtain ⟨x', rfl⟩ := hf y S
  rw [price_eq, price_eq]; exact r.ic₁ x x' y

noncomputable def marg (y : Vec m) (S : Finset (Fin m)) (j : Fin m) : ℝ :=
  r.price y (insert j S) - r.price y S

lemma of_not_mem (hf : r.Full) {x y : Vec m} {j : Fin m} (h : j ∉ r.a x y) :
    r.marg y (r.a x y) j ≤ rv (x j) := by
  have := r.best hf x y (insert j (r.a x y))
  unfold ld at this; rw [sum_insert h] at this
  unfold marg; linarith

lemma of_mem (hf : r.Full) {x y : Vec m} {j : Fin m} (h : j ∈ r.a x y) :
    rv (x j) ≤ r.marg y ((r.a x y).erase j) j := by
  have := r.best hf x y ((r.a x y).erase j)
  unfold ld at this
  rw [← add_sum_erase _ (fun i => rv (x i)) h] at this
  unfold marg; rw [insert_erase h]; linarith

lemma marg_pos (hf : r.Full) (y : Vec m) {S : Finset (Fin m)} {j : Fin m} (h : j ∉ S) :
    0 < r.marg y S j := by
  obtain ⟨x, hx⟩ := hf y (insert j S)
  have := r.of_mem hf (x := x) (y := y) (j := j) (by rw [hx]; exact mem_insert_self _ _)
  rw [hx, erase_insert h] at this
  exact (rv_pos _).trans_le this

/-- Costs that force the jobs of `S` to machine one and all others except `j` to machine two. -/
lemma force (hf : r.Full) (y : Vec m) {S : Finset (Fin m)} {j : Fin m} (h : j ∉ S) (c : PR) :
    ∃ x : Vec m, x j = c ∧ (rv c < r.marg y S j → r.a x y = insert j S) ∧
      (r.marg y S j < rv c → r.a x y = S) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : PR, ∀ W k, k ∉ W → rv e < r.marg y W k := by
    let f : Finset (Fin m) × Fin m → ℝ := fun z => if z.2 ∉ z.1 then r.marg y z.1 z.2 else 1
    have hp : ∀ z, 0 < f z := fun z => by
      by_cases hz : z.2 ∉ z.1
      · simp only [f, if_pos hz]; exact r.marg_pos hf y hz
      · simp only [f, if_neg hz]; exact one_pos
    haveI : Nonempty (Finset (Fin m) × Fin m) := ⟨(S, j)⟩
    obtain ⟨z, hz⟩ := Finite.exists_min f
    obtain ⟨e, _, he⟩ := rv_between le_rfl (hp z)
    refine ⟨e, fun W k hk => he.trans_le ?_⟩
    have := hz (W, k); simpa only [f, if_pos hk] using this
  obtain ⟨M, hM⟩ : ∃ M : PR, ∀ W k, r.marg y W k < rv M := by
    haveI : Nonempty (Finset (Fin m) × Fin m) := ⟨(S, j)⟩
    obtain ⟨z, hz⟩ := Finite.exists_max fun z : Finset (Fin m) × Fin m => r.marg y z.1 z.2
    obtain ⟨M, hM⟩ := rv_above (r.marg y z.1 z.2)
    exact ⟨M, fun W k => (hz (W, k)).trans_lt hM⟩
  let x : Vec m := fun k => if k = j then c else if k ∈ S then e else M
  have hin : ∀ k ∈ S, k ∈ r.a x y := fun k hk => by
    by_contra hn
    have h1 := r.of_not_mem hf hn
    have hkj : k ≠ j := fun e => h (e ▸ hk)
    simp only [x, if_neg hkj, if_pos hk] at h1
    exact absurd h1 (not_le.2 (he _ _ hn))
  have hout : ∀ k, k ≠ j → k ∉ S → k ∉ r.a x y := fun k hkj hk hn => by
    have h1 := r.of_mem hf hn
    simp only [x, if_neg hkj, if_neg hk] at h1
    exact absurd h1 (not_le.2 (hM _ _))
  have hxj : x j = c := by simp [x]
  refine ⟨x, hxj, fun hc => ?_, fun hc => ?_⟩
  · have hj : j ∈ r.a x y := by
      by_contra hn
      have hS : r.a x y = S := by
        ext k; by_cases hkj : k = j
        · subst hkj; simp [hn, h]
        · exact ⟨fun hk => by_contra fun h' => hout k hkj h' hk, hin k⟩
      have := r.of_not_mem hf hn; rw [hS, hxj] at this; linarith
    ext k; by_cases hkj : k = j
    · subst hkj; simp [hj]
    · simp only [mem_insert, hkj, false_or]
      exact ⟨fun hk => by_contra fun h' => hout k hkj h' hk, hin k⟩
  · have hj : j ∉ r.a x y := by
      intro hn
      have hS : (r.a x y).erase j = S := by
        ext k; by_cases hkj : k = j
        · subst hkj; simp [h]
        · simp only [mem_erase, ne_eq, hkj, not_false_eq_true, true_and]
          exact ⟨fun hk => by_contra fun h' => hout k hkj h' hk, hin k⟩
      have := r.of_mem hf hn; rw [hS, hxj] at this; linarith
    ext k; by_cases hkj : k = j
    · subst hkj; simp [hj, h]
    · exact ⟨fun hk => by_contra fun h' => hout k hkj h' hk, hin k⟩

/-- An outcome persists when machine two's costs rise on `S` and fall elsewhere. -/
lemma persist {x y z : Vec m} (h1 : ∀ k ∈ r.a x y, rv (y k) < rv (z k))
    (h2 : ∀ k ∉ r.a x y, rv (z k) < rv (y k)) : r.a x z = r.a x y := by
  classical
  set S := r.a x y with hS
  set W := r.a x z with hW
  have e1 := r.ic₂ x y z
  have e2 := r.ic₂ x z y
  rw [← hS, ← hW] at e1 e2
  have e3 : ∑ k ∈ Sᶜ, (rv (y k) - rv (z k)) ≤ ∑ k ∈ Wᶜ, (rv (y k) - rv (z k)) := by
    simp only [sum_sub_distrib]; unfold ld at e1 e2; linarith
  have key : ∀ T : Finset (Fin m), ∑ k ∈ T, (rv (y k) - rv (z k)) =
      ∑ k, if k ∈ T then (rv (y k) - rv (z k)) else 0 := fun T => by simp
  rw [key, key] at e3
  by_contra hne
  have : ∑ k, (if k ∈ Wᶜ then (rv (y k) - rv (z k)) else 0) <
      ∑ k, if k ∈ Sᶜ then (rv (y k) - rv (z k)) else 0 := by
    apply sum_lt_sum
    · intro k _
      by_cases a : k ∈ S <;> by_cases b : k ∈ W <;> simp only [mem_compl, a, b, not_true_eq_false,
        not_false_eq_true, if_true, if_false, le_refl]
      · linarith [h1 k a]
      · linarith [h2 k a]
    · have : ∃ k, ¬ (k ∈ W ↔ k ∈ S) := by
        by_contra hh; exact hne (Finset.ext fun k => not_not.1 fun h => hh ⟨k, h⟩)
      obtain ⟨k, hk⟩ := this
      refine ⟨k, mem_univ _, ?_⟩
      by_cases a : k ∈ S <;> by_cases b : k ∈ W <;> simp only [a, b, not_true_eq_false, iff_true, iff_self,
        iff_false, not_false_eq_true] at hk
      · simp only [mem_compl, a, b, not_true_eq_false, not_false_eq_true, if_true, if_false]; linarith [h1 k a]
      · simp only [mem_compl, a, b, not_true_eq_false, not_false_eq_true, if_true, if_false]; linarith [h2 k a]
  linarith

end Rule

/-! ### Each job is decided on its own -/

namespace Rule
variable {m : ℕ} (r : Rule m)

def Small : Prop := ∀ e : ℝ, 0 < e → ∃ y, ∀ S j, j ∉ S → r.marg y S j ≤ e

lemma order (hf : r.Full) {y z : Vec m} {S : Finset (Fin m)} {j : Fin m} (h : j ∉ S)
    (hyz : rv (y j) < rv (z j)) : r.marg y S j ≤ r.marg z S j := by
  classical
  obtain ⟨c, hc1, hc2⟩ := rv_between (rv_pos _).le hyz
  choose u hu using fun k => rv_above (max (rv (y k)) (rv (z k)))
  choose v _ hv using fun k => rv_between le_rfl (lt_min (rv_pos (y k)) (rv_pos (z k)))
  let w : Vec m := fun k => if k = j then c else if k ∈ S then u k else v k
  have wj : w j = c := by simp [w]
  have wS : ∀ k ∈ S, w k = u k := fun k hk => by
    have : k ≠ j := fun e => h (e ▸ hk)
    simp [w, this, hk]
  have wo : ∀ k, k ≠ j → k ∉ S → w k = v k := fun k h1 h2 => by simp [w, h1, h2]
  have s1 : r.marg y S j ≤ r.marg w S j := by
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨t, h1, h2⟩ := rv_between (r.marg_pos hf w h).le hlt
    obtain ⟨x, hx, hx1, _⟩ := r.force hf y h t
    have e := hx1 h2
    have p : r.a x w = insert j S := by
      rw [← e]; apply r.persist <;> intro k hk <;> rw [e] at hk
      · rcases mem_insert.1 hk with rfl | hk
        · rw [wj]; exact hc1
        · rw [wS k hk]; exact (le_max_left _ _).trans_lt (hu k)
      · rw [mem_insert, not_or] at hk
        rw [wo k hk.1 hk.2]; exact (hv k).trans_le (min_le_left _ _)
    have := r.of_mem hf (x := x) (y := w) (j := j) (by rw [p]; exact mem_insert_self _ _)
    rw [p, erase_insert h, hx] at this; linarith
  have s2 : r.marg w S j ≤ r.marg z S j := by
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨t, h1, h2⟩ := rv_between (r.marg_pos hf z h).le hlt
    obtain ⟨x, hx, _, hx1⟩ := r.force hf z h t
    have e := hx1 h1
    have p : r.a x w = S := by
      rw [← e]; apply r.persist <;> intro k hk <;> rw [e] at hk
      · rw [wS k hk]; exact (le_max_right _ _).trans_lt (hu k)
      · by_cases hkj : k = j
        · subst hkj; rw [wj]; exact hc2
        · rw [wo k hkj hk]; exact (hv k).trans_le (min_le_right _ _)
    have := r.of_not_mem hf (x := x) (y := w) (j := j) (by rw [p]; exact h)
    rw [p, hx] at this; linarith
  exact s1.trans s2

lemma cross (hf : r.Full) (hs : r.Small) {y z : Vec m} {S : Finset (Fin m)} {j k : Fin m}
    (h : j ∉ S) (hk : k ∉ S) (hjk : k ≠ j) (hyz : rv (y j) < rv (z j)) :
    r.marg y S j ≤ r.marg z (insert k S) j ∧ r.marg y (insert k S) j ≤ r.marg z S j := by
  classical
  have key : ∀ e : ℝ, 0 < e → r.marg y S j ≤ r.marg z (insert k S) j + e ∧
      r.marg y (insert k S) j ≤ r.marg z S j + e := by
    intro e he
    obtain ⟨y', hy'⟩ := hs e he
    obtain ⟨c, hc1, hc2⟩ := rv_between (rv_pos _).le hyz
    obtain ⟨d, _, hd⟩ := rv_between le_rfl (rv_pos (y' k))
    let w : Vec m := fun i => if i = j then c else d
    have wj : w j = c := by simp [w]
    have wk : w k = d := by simp [w, hjk]
    have j' : j ∉ insert k S := by simp [h, hjk.symm]
    have k' : k ∉ insert j S := by simp [hk, hjk]
    have hdk : rv (w k) < rv (y' k) := by rw [wk]; exact hd
    have hyw : rv (y j) < rv (w j) := by rw [wj]; exact hc1
    have hwz : rv (w j) < rv (z j) := by rw [wj]; exact hc2
    have a1 := (r.order hf hk hdk).trans (hy' S k hk)
    have a2 := (r.order hf k' hdk).trans (hy' _ k k')
    have b1 := r.marg_pos hf w hk
    have b2 := r.marg_pos hf w k'
    have id : r.marg w (insert k S) j + r.marg w S k = r.marg w (insert j S) k + r.marg w S j := by
      unfold marg; rw [Finset.insert_comm j k]; ring
    have c1 := r.order hf h hyw
    have c2 := r.order hf j' hyw
    have c3 := r.order hf h hwz
    have c4 := r.order hf j' hwz
    constructor <;> linarith
  exact ⟨le_of_forall_pos_le_add fun e he => (key e he).1,
    le_of_forall_pos_le_add fun e he => (key e he).2⟩

lemma order_all (hf : r.Full) (hs : r.Small) {j : Fin m} {S T : Finset (Fin m)} (hS : j ∉ S)
    (hT : j ∉ T) {y z : Vec m} (hyz : rv (y j) < rv (z j)) : r.marg y S j ≤ r.marg z T j := by
  classical
  have tr : ∀ {y z : Vec m}, rv (y j) < rv (z j) → ∃ w : Vec m, rv (y j) < rv (w j) ∧
      rv (w j) < rv (z j) := fun {y z} h => by
    obtain ⟨c, h1, h2⟩ := rv_between (rv_pos _).le h
    exact ⟨fun _ => c, h1, h2⟩
  have base : ∀ S : Finset (Fin m), j ∉ S → ∀ y z : Vec m, rv (y j) < rv (z j) →
      r.marg y S j ≤ r.marg z ∅ j ∧ r.marg y ∅ j ≤ r.marg z S j := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun h y z hyz => ⟨r.order hf h hyz, r.order hf h hyz⟩
    | insert k S hk ih =>
      intro h y z hyz
      rw [mem_insert, not_or] at h
      obtain ⟨w, h1, h2⟩ := tr hyz
      exact ⟨(r.cross hf hs h.2 hk (Ne.symm h.1) h1).2.trans (ih h.2 w z h2).1,
        (ih h.2 y w h1).2.trans (r.cross hf hs h.2 hk (Ne.symm h.1) h2).1⟩
  obtain ⟨w, h1, h2⟩ := tr hyz
  exact (base S hS y w h1).1.trans (base T hT w z h2).2

/-- The one-job decision that the rule induces. -/
def dec (j : Fin m) (s t : PR) : Prop :=
  ∃ (y : Vec m) (S : Finset (Fin m)), j ∉ S ∧ rv (y j) < rv t ∧ rv s < r.marg y S j

lemma dec_anti {j : Fin m} {s s' t : PR} (h : rv s' ≤ rv s) : r.dec j s t → r.dec j s' t :=
  fun ⟨y, S, h1, h2, h3⟩ => ⟨y, S, h1, h2, h.trans_lt h3⟩

open Classical in
noncomputable def tbl (x y : Vec m) : Finset (Fin m) := univ.filter fun j => r.dec j (x j) (y j)

def up (s : PR) (n : ℕ) : PR := ⟨s.1 + 1 / ((n : ℚ) + 1), by have := s.2; positivity⟩
def dn (s : PR) (n : ℕ) : PR := ⟨s.1 * (1 - 1 / ((n : ℚ) + 2)), by
  have := s.2
  have : (1 : ℚ) / ((n : ℚ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℚ)]
  apply mul_pos s.2; linarith⟩

lemma rv_up (s : PR) (n : ℕ) : rv (up s n) = rv s + 1 / ((n : ℝ) + 1) := by simp [rv, up]
lemma rv_dn (s : PR) (n : ℕ) : rv (dn s n) = rv s * (1 - 1 / ((n : ℝ) + 2)) := by simp [rv, dn]
attribute [irreducible] up dn
lemma lt_up (s : PR) (n : ℕ) : rv s < rv (up s n) := by
  rw [rv_up]; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith
lemma dn_lt (s : PR) (n : ℕ) : rv (dn s n) < rv s := by
  rw [rv_dn]; have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  nlinarith [rv_pos s]
lemma tendsto_up (s : PR) : Tendsto (fun n => rv (up s n)) atTop (𝓝 (rv s)) := by
  simp only [rv_up]
  simpa using (tendsto_const_nhds (x := rv s)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
lemma tendsto_dn (s : PR) : Tendsto (fun n => rv (dn s n)) atTop (𝓝 (rv s)) := by
  simp only [rv_dn]
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine this.congr fun n => ?_
    push_cast; ring_nf
  simpa using (tendsto_const_nhds (x := rv s)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h)

lemma eventually_tbl (hf : r.Full) (hs : r.Small) (x y : Vec m) :
    ∀ᶠ n in atTop, r.a (fun j => up (x j) n) (fun j => dn (y j) n) = r.tbl x y := by
  classical
  have : ∀ j, ∀ᶠ n in atTop, (j ∈ r.a (fun j => up (x j) n) (fun j => dn (y j) n) ↔
      r.dec j (x j) (y j)) := by
    intro j
    by_cases h : r.dec j (x j) (y j)
    · obtain ⟨y0, S0, h1, h2, h3⟩ := id h
      have E1 : ∀ᶠ n in atTop, rv (up (x j) n) < r.marg y0 S0 j :=
        (tendsto_up (x j)).eventually_lt_const h3
      have E2 : ∀ᶠ n in atTop, rv (y0 j) < rv (dn (y j) n) :=
        (tendsto_dn (y j)).eventually_const_lt h2
      filter_upwards [E1, E2] with n e1 e2
      refine iff_of_true ?_ h
      by_contra hn
      have a1 := r.order_all hf hs (z := fun j => dn (y j) n) h1 hn e2
      have a2 := r.of_not_mem hf hn
      exact absurd (a1.trans a2) (not_le.2 e1)
    · refine Eventually.of_forall fun n => iff_of_false (fun hn => h ?_) h
      have a1 := r.of_mem hf hn
      have a2 := (lt_up (x j) n).trans_le a1
      have a3 := dn_lt (y j) n
      exact ⟨fun j => dn (y j) n, _, notMem_erase j _, a3, a2⟩
  filter_upwards [eventually_all.2 this] with n hn
  ext j; rw [hn j]; simp [tbl]

end Rule

/-! ### Almost every rule has the needed structure -/

/-- A law on truthful rules with expected makespan at most `R` times the cost of every allocation. -/
structure Good {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ} (A : Ω → Rule m) (R : ℝ) :
    Prop where
  meas : ∀ x y S, MeasurableSet {ω | (A ω).a x y = S}
  bound : ∀ x y S, ∫ ω, ms x y ((A ω).a x y) ∂μ ≤ R * ms x y S

namespace Good
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
  {A : Ω → Rule m} {R : ℝ}

lemma meas_pred (h : Good μ A R) (x y : Vec m) (P : Finset (Fin m) → Prop) :
    MeasurableSet {ω | P ((A ω).a x y)} := by
  have : {ω | P ((A ω).a x y)} = ⋃ S ∈ {S | P S}, {ω | (A ω).a x y = S} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun S _ => h.meas x y S

lemma meas_fun (h : Good μ A R) (x y : Vec m) (f : Finset (Fin m) → ℝ) :
    Measurable fun ω => f ((A ω).a x y) := fun s _ => h.meas_pred x y fun S => f S ∈ s

lemma exists_bd (f : Finset (Fin m) → ℝ) : ∃ C, ∀ S, ‖f S‖ ≤ C := by
  obtain ⟨S, hS⟩ := Finite.exists_max fun S => ‖f S‖
  exact ⟨_, hS⟩

lemma integrable (h : Good μ A R) (x y : Vec m) (f : Finset (Fin m) → ℝ) :
    Integrable (fun ω => f ((A ω).a x y)) μ := by
  obtain ⟨C, hC⟩ := exists_bd f
  exact Integrable.of_bound (h.meas_fun x y f).aestronglyMeasurable C (Eventually.of_forall fun ω => hC _)

lemma prob_le (h : Good μ A R) (x y : Vec m) (S : Finset (Fin m)) (P : Finset (Fin m) → Prop) {c : ℝ}
    (hc : ∀ T, P T → c ≤ ms x y T) : c * μ.real {ω | P ((A ω).a x y)} ≤ R * ms x y S := by
  refine le_trans ?_ (h.bound x y S)
  have hm := h.meas_pred x y P
  have e : ∫ ω, {ω | P ((A ω).a x y)}.indicator (fun _ => c) ω ∂μ =
      c * μ.real {ω | P ((A ω).a x y)} := by
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]
  rw [← e]
  refine integral_mono ((integrable_const c).indicator hm) (h.integrable x y _) fun ω => ?_
  by_cases hω : P ((A ω).a x y)
  · simp only [Set.indicator, Set.mem_setOf_eq, hω, if_true]; exact hc _ hω
  · simp only [Set.indicator, Set.mem_setOf_eq, hω, if_false]; exact ms_nonneg _ _ _

lemma ae_not {E : Set Ω} {C : ℝ} (h : ∀ n : ℕ, μ.real E ≤ C * (1 / ((n : ℝ) + 1))) : ∀ᵐ ω ∂μ, ω ∉ E := by
  have h0 : μ.real E ≤ 0 := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    rw [mul_zero] at this
    exact ge_of_tendsto' this h
  have : μ E = 0 := (measureReal_eq_zero_iff).1 (le_antisymm h0 measureReal_nonneg)
  exact measure_eq_zero_iff_ae_notMem.1 this

def inv (n : ℕ) : PR := ⟨1 / ((n : ℚ) + 1), by positivity⟩
def big (n : ℕ) : PR := ⟨(n : ℚ) + 1, by positivity⟩
def half (s : PR) : PR := ⟨s.1 / 2, by have := s.2; positivity⟩
lemma rv_inv (n : ℕ) : rv (inv n) = 1 / ((n : ℝ) + 1) := by simp [rv, inv]
lemma rv_big (n : ℕ) : rv (big n) = (n : ℝ) + 1 := by simp [rv, big]
lemma rv_half (s : PR) : rv (half s) = rv s / 2 := by simp [rv, half]
attribute [irreducible] inv big half

lemma ld_le_card {x : Vec m} {S : Finset (Fin m)} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ S, rv (x i) ≤ c) :
    ld x S ≤ m * c := by
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin m)

lemma ld_mono_set (x : Vec m) {S T : Finset (Fin m)} (h : S ⊆ T) : ld x S ≤ ld x T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => (rv_pos _).le

omit [IsProbabilityMeasure μ] in
lemma eq_of_two {r : Rule m} {x y z : Vec m} {S : Finset (Fin m)} (h1 : r.a x z = S) (h2 : r.a x y ⊆ S)
    (hz : ∀ k ∈ S, rv (z k) < rv (y k)) : r.a x y = S := by
  classical
  have e1 := r.ic₂ x y z
  have e2 := r.ic₂ x z y
  rw [h1] at e1 e2
  set W := r.a x y
  have dec : ∀ u : Vec m, ld u Wᶜ = ld u Sᶜ + ld u (S \ W) := fun u => by
    unfold ld; rw [← sum_union]
    · congr 1; ext k; simp only [mem_compl, mem_union, mem_sdiff]
      by_cases a : k ∈ S <;> by_cases b : k ∈ W <;> simp [a, b]
      exact a (h2 b)
    · rw [disjoint_left]; intro k a b; simp at a b; exact a b.1
  rw [dec] at e1 e2
  by_contra hne
  obtain ⟨k, hk⟩ : (S \ W).Nonempty := by
    rw [sdiff_nonempty]; exact fun h => hne (subset_antisymm h2 h)
  have : ld z (S \ W) < ld y (S \ W) :=
    sum_lt_sum (fun i hi => (hz i (mem_sdiff.1 hi).1).le) ⟨k, hk, hz k (mem_sdiff.1 hk).1⟩
  linarith

lemma ae_full (h : Good μ A R) (hR : 0 ≤ R) : ∀ᵐ ω ∂μ, (A ω).Full := by
  classical
  unfold Rule.Full
  rw [ae_all_iff]; intro y
  rw [ae_all_iff]; intro S
  let x : ℕ → Vec m := fun n k => if k ∈ S then inv n else big n
  let z : ℕ → Vec m := fun n k => if k ∈ S then half (y k) else inv n
  have xi : ∀ n, ∀ k ∈ S, x n k = inv n := fun n k hk => by simp [x, hk]
  have xo : ∀ n k, k ∉ S → x n k = big n := fun n k hk => by simp [x, hk]
  have zi : ∀ n, ∀ k ∈ S, z n k = half (y k) := fun n k hk => by simp [z, hk]
  have zo : ∀ n k, k ∉ S → z n k = inv n := fun n k hk => by simp [z, hk]
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ k, c ≤ rv (y k) / 2 := by
    let f : Option (Fin m) → ℝ := fun o => o.elim 1 fun k => rv (y k) / 2
    obtain ⟨o, ho⟩ := Finite.exists_min f
    refine ⟨f o, ?_, ho none, fun k => ho (some k)⟩
    cases o with
    | none => exact one_pos
    | some k => exact half_pos (rv_pos _)
  have ip : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have il : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have ldx : ∀ n, ld (x n) S ≤ m * (1 / ((n : ℝ) + 1)) := fun n =>
    ld_le_card (ip n).le fun i hi => by rw [xi n i hi, rv_inv]
  have ldz : ∀ n, ld (z n) Sᶜ ≤ m * (1 / ((n : ℝ) + 1)) := fun n =>
    ld_le_card (ip n).le fun i hi => by rw [zo n i (by simpa using hi), rv_inv]
  have key : ∀ n : ℕ, μ.real {ω | ¬ ∃ x, (A ω).a x y = S} ≤
      (R * m / c + R * (m + ld y Sᶜ)) * (1 / ((n : ℝ) + 1)) := by
    intro n
    have p1 := h.prob_le (x n) (z n) S (fun T => T ≠ S) (c := c) (fun T hT => by
      obtain ⟨k, hk⟩ : ∃ k, ¬ (k ∈ T ↔ k ∈ S) := by
        by_contra hh; exact hT (Finset.ext fun k => not_not.1 fun h => hh ⟨k, h⟩)
      by_cases a : k ∈ S
      · have b : k ∈ Tᶜ := by simpa [a] using hk
        refine le_trans ?_ ((le_ld (z n) b).trans (le_max_right _ _))
        rw [zi n k a, rv_half]; exact hc k
      · have b : k ∈ T := by simpa [a] using hk
        refine le_trans ?_ ((le_ld (x n) b).trans (le_max_left _ _))
        rw [xo n k a, rv_big]; linarith [n.cast_nonneg (α := ℝ)])
    have p2 := h.prob_le (x n) y S (fun T => ¬ T ⊆ S) (c := (n : ℝ) + 1) (fun T hT => by
      obtain ⟨k, b, a⟩ := not_subset.1 hT
      refine le_trans ?_ ((le_ld (x n) b).trans (le_max_left _ _))
      rw [xo n k a, rv_big])
    have q1 : ms (x n) (z n) S ≤ m * (1 / ((n : ℝ) + 1)) := max_le (ldx n) (ldz n)
    have q2 : ms (x n) y S ≤ m + ld y Sᶜ := by
      have mn : (0 : ℝ) ≤ m := m.cast_nonneg
      refine max_le ((ldx n).trans ?_) ?_
      · nlinarith [il n, ld_nonneg y Sᶜ]
      · linarith
    have sub : {ω | ¬ ∃ x, (A ω).a x y = S} ⊆
        {ω | (A ω).a (x n) (z n) ≠ S} ∪ {ω | ¬ (A ω).a (x n) y ⊆ S} := by
      intro ω hω
      by_contra hc
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
      exact hω ⟨x n, eq_of_two hc.1 hc.2 fun k hk => by
        rw [zi n k hk, rv_half]; linarith [rv_pos (y k)]⟩
    have u1 := (measureReal_mono sub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    have v1 : μ.real {ω | (A ω).a (x n) (z n) ≠ S} ≤ R * m / c * (1 / ((n : ℝ) + 1)) := by
      have := p1.trans (mul_le_mul_of_nonneg_left q1 hR)
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]; linarith
    have v2 : μ.real {ω | ¬ (A ω).a (x n) y ⊆ S} ≤ R * (m + ld y Sᶜ) * (1 / ((n : ℝ) + 1)) := by
      have := p2.trans (mul_le_mul_of_nonneg_left q2 hR)
      rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
    rw [add_mul]; linarith
  filter_upwards [ae_not key] with ω hω
  simpa using hω

lemma small_of {r : Rule m} (hf : r.Full) {d : PR} {y : Vec m} (h : r.a (fun _ => d) y = ∅)
    (S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S) : r.marg y S j ≤ m * rv d := by
  classical
  have lo : ∀ T : Finset (Fin m), r.price y ∅ ≤ r.price y T := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact le_rfl
    | insert k T hk ih => have := r.marg_pos hf y hk; unfold Rule.marg at this; linarith
  have hi := r.best hf (fun _ => d) y (insert j S)
  rw [h] at hi
  have e : ld (fun _ : Fin m => d) ∅ = 0 := by simp [ld]
  have b : ld (fun _ : Fin m => d) (insert j S) ≤ m * rv d := ld_le_card (rv_pos d).le fun _ _ => le_rfl
  have := lo S
  unfold Rule.marg; linarith

lemma ae_small (h : Good μ A R) (hR : 0 ≤ R) : ∀ᵐ ω ∂μ, (A ω).Small := by
  classical
  have key : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∃ y, (A ω).a (fun _ => inv k) y = ∅ := by
    intro k
    have : ∀ n : ℕ, μ.real {ω | ¬ ∃ y, (A ω).a (fun _ => inv k) y = ∅} ≤
        (R * m / rv (inv k)) * (1 / ((n : ℝ) + 1)) := by
      intro n
      have p := h.prob_le (fun _ => inv k) (fun _ => inv n) ∅ (fun T => T ≠ ∅) (c := rv (inv k))
        (fun T hT => by
          obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hT
          exact (le_ld (fun _ => inv k) hi).trans (le_max_left _ _))
      have q : ms (fun _ : Fin m => inv k) (fun _ => inv n) ∅ ≤ m * (1 / ((n : ℝ) + 1)) := by
        refine max_le ?_ (ld_le_card (by positivity) fun _ _ => (rv_inv n).le)
        simp only [ld, sum_empty]; positivity
      have sub : {ω | ¬ ∃ y, (A ω).a (fun _ => inv k) y = ∅} ⊆
          {ω | (A ω).a (fun _ => inv k) (fun _ => inv n) ≠ ∅} := fun ω hω hc => hω ⟨_, hc⟩
      have u := measureReal_mono sub (measure_ne_top μ _)
      have := p.trans (mul_le_mul_of_nonneg_left q hR)
      rw [div_mul_eq_mul_div, le_div_iff₀ (rv_pos _)]
      nlinarith [rv_pos (inv k)]
    filter_upwards [ae_not this] with ω hω
    simpa using hω
  filter_upwards [h.ae_full hR, ae_all_iff.2 key] with ω hf hω e he
  have t : Tendsto (fun k : ℕ => (m : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (m : ℝ)
  obtain ⟨k, hk⟩ := (t.eventually_lt_const he).exists
  obtain ⟨y, hy⟩ := hω k
  refine ⟨y, fun S j hj => (small_of hf hy S j hj).trans ?_⟩
  rw [rv_inv]; exact hk.le

lemma null_dec (h : Good μ A R) (hR : 0 ≤ R) (j : Fin m) (s t : PR) :
    NullMeasurableSet {ω | (A ω).dec j s t} μ := by
  refine nullMeasurableSet_of_tendsto_indicator atTop
    (As := fun n => {ω | j ∈ (A ω).a (fun _ => Rule.up s n) (fun _ => Rule.dn t n)})
    (fun n => (h.meas_pred _ _ fun S => j ∈ S).nullMeasurableSet) ?_
  filter_upwards [h.ae_full hR, h.ae_small hR] with ω hf hs
  filter_upwards [(A ω).eventually_tbl hf hs (fun _ => s) (fun _ => t)] with n hn
  rw [hn]; simp [Rule.tbl]

lemma tbl_bound (h : Good μ A R) (hR : 0 ≤ R) (x y : Vec m) (S : Finset (Fin m)) :
    ∫ ω, ms x y ((A ω).tbl x y) ∂μ ≤ R * ms x y S := by
  classical
  let X : ℕ → Vec m := fun n j => Rule.up (x j) n
  let Y : ℕ → Vec m := fun n j => Rule.dn (y j) n
  have tx : ∀ T, Tendsto (fun n => ld (X n) T) atTop (𝓝 (ld x T)) := fun T =>
    tendsto_finsetSum _ fun j _ => Rule.tendsto_up (x j)
  have ty : ∀ T, Tendsto (fun n => ld (Y n) T) atTop (𝓝 (ld y T)) := fun T =>
    tendsto_finsetSum _ fun j _ => Rule.tendsto_dn (y j)
  obtain ⟨C, hC⟩ := exists_bd (ms x y)
  have L : Tendsto (fun n => ∫ ω, ms x y ((A ω).a (X n) (Y n)) ∂μ) atTop
      (𝓝 (∫ ω, ms x y ((A ω).tbl x y) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (h.integrable _ _ _).aestronglyMeasurable) (integrable_const C)
      (fun n => Eventually.of_forall fun ω => hC _) ?_
    filter_upwards [h.ae_full hR, h.ae_small hR] with ω hf hs
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(A ω).eventually_tbl hf hs x y] with n hn
    show ms x y ((A ω).tbl x y) = ms x y ((A ω).a (X n) (Y n)); rw [← hn]
  have M : Tendsto (fun n => R * ms (X n) (Y n) S + (ld y univ - ld (Y n) univ)) atTop
      (𝓝 (R * ms x y S + (ld y univ - ld y univ))) :=
    (((tx S).max (ty Sᶜ)).const_mul R).add (tendsto_const_nhds.sub (ty univ))
  rw [sub_self, add_zero] at M
  refine le_of_tendsto_of_tendsto' L M fun n => ?_
  have pt : ∀ T, ms x y T ≤ ms (X n) (Y n) T + (ld y univ - ld (Y n) univ) := fun T => by
    have a1 : ld x T ≤ ld (X n) T := sum_le_sum fun j _ => (Rule.lt_up (x j) n).le
    have a2 : ld (Y n) T ≤ ld y T := sum_le_sum fun j _ => (Rule.dn_lt (y j) n).le
    have a3 : ld (Y n) Tᶜ ≤ ld y Tᶜ := sum_le_sum fun j _ => (Rule.dn_lt (y j) n).le
    have b1 : ld y univ = ld y T + ld y Tᶜ := (sum_add_sum_compl T _).symm
    have b2 : ld (Y n) univ = ld (Y n) T + ld (Y n) Tᶜ := (sum_add_sum_compl T _).symm
    have c1 := le_max_left (ld (X n) T) (ld (Y n) Tᶜ)
    have c2 := le_max_right (ld (X n) T) (ld (Y n) Tᶜ)
    unfold ms; refine max_le ?_ ?_ <;> linarith
  calc ∫ ω, ms x y ((A ω).a (X n) (Y n)) ∂μ
      ≤ ∫ ω, (ms (X n) (Y n) ((A ω).a (X n) (Y n)) + (ld y univ - ld (Y n) univ)) ∂μ :=
        integral_mono (h.integrable _ _ _) ((h.integrable _ _ _).add (integrable_const _)) fun ω => pt _
    _ = ∫ ω, ms (X n) (Y n) ((A ω).a (X n) (Y n)) ∂μ + (ld y univ - ld (Y n) univ) := by
        rw [integral_add (h.integrable _ _ _) (integrable_const _)]; simp
    _ ≤ _ := by linarith [h.bound (X n) (Y n) S]

end Good

/-! ### Reduction to finite decision tables -/

namespace Good
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
  {A : Ω → Rule m} {R : ℝ}

lemma tbl_integrable (h : Good μ A R) (hR : 0 ≤ R) (x y : Vec m) :
    Integrable (fun ω => ms x y ((A ω).tbl x y)) μ := by
  classical
  obtain ⟨C, hC⟩ := exists_bd (ms x y)
  refine Integrable.of_bound ?_ C (Eventually.of_forall fun ω => hC _)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) ω => ms x y ((A ω).a (fun j => Rule.up (x j) n) (fun j => Rule.dn (y j) n)))
    (fun n => (h.integrable _ _ _).aestronglyMeasurable) ?_
  filter_upwards [h.ae_full hR, h.ae_small hR] with ω hf hs
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(A ω).eventually_tbl hf hs x y] with n hn
  rw [← hn]

end Good

def pmul (a b : PR) : PR := ⟨a.1 * b.1, mul_pos a.2 b.2⟩
lemma rv_pmul (a b : PR) : rv (pmul a b) = rv a * rv b := by simp [rv, pmul]
attribute [irreducible] pmul

/-- Decision tables on finitely many levels and ratios. -/
abbrev Tab (m L : ℕ) (ι : Type) := Fin m → Fin L → ι → Bool

noncomputable def bv (b : Bool) : ℝ := if b then 1 else 0
lemma bv_nonneg (b : Bool) : 0 ≤ bv b := by cases b <;> simp [bv]
lemma bv_le (b : Bool) : bv b ≤ 1 := by cases b <;> simp [bv]

/-- The lower bound for the makespan when `j₀` is one job and `J` are other jobs. -/
noncomputable def low {m L : ℕ} {ι : Type} (g : ι → PR) (lv : Fin L → PR) (b : Tab m L ι) (j₀ : Fin m) (J : Finset (Fin m))
    (s₀ s : Fin L) (i₀ i : ι) : ℝ :=
  bv (b j₀ s₀ i₀) * (rv (g i₀) * rv (lv s₀)) + (1 - bv (b j₀ s₀ i₀)) * rv (lv s₀) +
    ∑ j ∈ J, (bv (b j₀ s₀ i₀) * bv (b j s i) * (rv (g i) * rv (lv s)) +
      (1 - bv (b j₀ s₀ i₀)) * (1 - bv (b j s i)) * rv (lv s))

theorem exists_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {m L : ℕ}
    {A : Ω → Rule m} {R : ℝ} (h : Good μ A R) (hR : 0 ≤ R) {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → PR)
    (lv : Fin L → PR) :
    ∃ p : Tab m L ι → ℝ, (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1 ∧
      (∀ b, p b ≠ 0 → ∀ j s i i', rv (g i) ≤ rv (g i') → b j s i' = true → b j s i = true) ∧
      ∀ (j₀ : Fin m) (J : Finset (Fin m)) (s₀ s : Fin L) (i₀ i : ι), j₀ ∉ J →
        ∑ b, p b * low g lv b j₀ J s₀ s i₀ i ≤
            R * max (rv (g i₀) * rv (lv s₀)) (J.card * rv (lv s)) ∧
        ∑ b, p b * low g lv b j₀ J s₀ s i₀ i ≤
            R * max (J.card * (rv (g i) * rv (lv s))) (rv (lv s₀)) := by
  classical
  letI : MeasurableSpace (Tab m L ι) := ⊤
  haveI : MeasurableSingletonClass (Tab m L ι) := ⟨fun _ => trivial⟩
  let c : Ω → Tab m L ι := fun ω j s i => decide ((A ω).dec j (pmul (g i) (lv s)) (lv s))
  have hcs : ∀ b, NullMeasurableSet {ω | c ω = b} μ := by
    intro b
    have : {ω | c ω = b} = ⋂ j, ⋂ s, ⋂ i, {ω | c ω j s i = b j s i} := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_iInter, funext_iff]
    rw [this]
    refine NullMeasurableSet.iInter fun j => NullMeasurableSet.iInter fun s =>
      NullMeasurableSet.iInter fun i => ?_
    have hd := h.null_dec hR j (pmul (g i) (lv s)) (lv s)
    cases hb : b j s i
    · have : {ω | c ω j s i = false} = {ω | (A ω).dec j (pmul (g i) (lv s)) (lv s)}ᶜ := by
        ext ω; simp [c]
      rw [this]; exact hd.compl
    · have : {ω | c ω j s i = true} = {ω | (A ω).dec j (pmul (g i) (lv s)) (lv s)} := by
        ext ω; simp [c]
      rw [this]; exact hd
  have hc : AEMeasurable c μ := by
    refine NullMeasurable.aemeasurable fun s _ => ?_
    have : c ⁻¹' s = ⋃ b ∈ s, {ω | c ω = b} := by ext ω; simp
    rw [this]
    exact NullMeasurableSet.biUnion (Set.to_countable _) fun b _ => hcs b
  haveI : IsProbabilityMeasure (μ.map c) := inferInstance
  have hint : ∀ f : Tab m L ι → ℝ, ∫ ω, f (c ω) ∂μ = ∑ b, (μ.map c).real {b} * f b := fun f => by
    rw [← integral_map (φ := c) (f := f) hc (measurable_from_top.aestronglyMeasurable),
      integral_fintype (Integrable.of_finite)]
    simp [smul_eq_mul]
  have hI : ∀ f : Tab m L ι → ℝ, Integrable (fun ω => f (c ω)) μ := fun f =>
    (Integrable.of_finite (μ := μ.map c) (f := f)).comp_aemeasurable hc
  refine ⟨fun b => (μ.map c).real {b}, fun b => measureReal_nonneg, ?_, ?_, ?_⟩
  · have := hint fun _ => 1
    simpa using this.symm
  · intro b hb j s i i' hg hi'
    have : ∃ ω, c ω = b := by
      by_contra hne
      refine hb ?_
      have e : c ⁻¹' {b} = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun e => hne ⟨ω, e⟩
      show (μ.map c).real {b} = 0
      rw [measureReal_def, Measure.map_apply_of_aemeasurable hc trivial, e]; simp
    obtain ⟨ω, rfl⟩ := this
    simp only [c, decide_eq_true_eq] at hi' ⊢
    refine (A ω).dec_anti ?_ hi'
    rw [rv_pmul, rv_pmul]; exact mul_le_mul_of_nonneg_right hg (rv_pos _).le
  · intro j₀ J s₀ s i₀ i hj
    -- the instance with padding cost `d`
    let x : PR → Vec m := fun d j => if j = j₀ then pmul (g i₀) (lv s₀) else
      if j ∈ J then pmul (g i) (lv s) else d
    let y : PR → Vec m := fun d j => if j = j₀ then lv s₀ else if j ∈ J then lv s else d
    have x0 : ∀ d, x d j₀ = pmul (g i₀) (lv s₀) := fun d => by simp [x]
    have y0 : ∀ d, y d j₀ = lv s₀ := fun d => by simp [y]
    have xJ : ∀ d, ∀ j ∈ J, x d j = pmul (g i) (lv s) := fun d j h => by
      have : j ≠ j₀ := fun e => hj (e ▸ h)
      simp [x, this, h]
    have yJ : ∀ d, ∀ j ∈ J, y d j = lv s := fun d j h => by
      have : j ≠ j₀ := fun e => hj (e ▸ h)
      simp [y, this, h]
    have lower : ∀ d ω, low g lv (c ω) j₀ J s₀ s i₀ i ≤ ms (x d) (y d) ((A ω).tbl (x d) (y d)) := by
      intro d ω
      set T := (A ω).tbl (x d) (y d) with hT
      have mT : ∀ j, j ∈ T ↔ (A ω).dec j (x d j) (y d j) := fun j => by simp [hT, Rule.tbl]
      have b0 : bv (c ω j₀ s₀ i₀) = if j₀ ∈ T then 1 else 0 := by
        have := mT j₀; rw [x0, y0] at this
        simp only [bv, c, decide_eq_true_eq, this]
      have bJ : ∀ j ∈ J, bv (c ω j s i) = if j ∈ T then 1 else 0 := fun j hJ => by
        have := mT j; rw [xJ d j hJ, yJ d j hJ] at this
        simp only [bv, c, decide_eq_true_eq, this]
      by_cases h0 : j₀ ∈ T
      · refine le_trans ?_ (le_max_left _ _)
        have sub : insert j₀ (J.filter (· ∈ T)) ⊆ T := by
          intro k hk; rcases mem_insert.1 hk with rfl | hk
          · exact h0
          · exact (mem_filter.1 hk).2
        refine le_trans (le_of_eq ?_) (Good.ld_mono_set (x d) sub)
        unfold ld low
        rw [sum_insert (by simp [hj]), x0, rv_pmul, b0, if_pos h0, sum_filter]
        simp only [one_mul, sub_self, zero_mul, add_zero]
        congr 1
        refine sum_congr rfl fun j hJ => ?_
        rw [bJ j hJ, xJ d j hJ, rv_pmul]; split_ifs <;> simp
      · refine le_trans ?_ (le_max_right _ _)
        have sub : insert j₀ (J.filter (· ∉ T)) ⊆ Tᶜ := by
          intro k hk; rw [mem_compl]; rcases mem_insert.1 hk with rfl | hk
          · exact h0
          · exact (mem_filter.1 hk).2
        refine le_trans (le_of_eq ?_) (Good.ld_mono_set (y d) sub)
        unfold ld low
        rw [sum_insert (by simp [hj]), y0, b0, if_neg h0, sum_filter]
        simp only [zero_mul, sub_zero, one_mul, zero_add]
        congr 1
        refine sum_congr rfl fun j hJ => ?_
        rw [bJ j hJ, yJ d j hJ]; split_ifs <;> simp
    have main : ∀ d S, ∑ b, (μ.map c).real {b} * low g lv b j₀ J s₀ s i₀ i ≤ R * ms (x d) (y d) S := by
      intro d S
      rw [← hint fun b => low g lv b j₀ J s₀ s i₀ i]
      refine le_trans ?_ (h.tbl_bound hR (x d) (y d) S)
      exact integral_mono (hI fun b => low g lv b j₀ J s₀ s i₀ i) (h.tbl_integrable hR (x d) (y d)) (lower d)
    have cl1 : ∀ d, ld (y d) {j₀}ᶜ ≤ J.card * rv (lv s) + m * rv d := by
      intro d
      have sub : ({j₀}ᶜ : Finset (Fin m)) ⊆ J ∪ (univ \ insert j₀ J) := by
        intro k hk; simp only [mem_compl, mem_singleton] at hk
        simp only [mem_union, Finset.mem_sdiff, mem_univ, true_and, mem_insert, hk, false_or]; exact em _
      refine (Good.ld_mono_set (y d) sub).trans ?_
      have dj : Disjoint J (univ \ insert j₀ J) := by
        rw [disjoint_left]; intro k h1 h2; simp at h2; exact h2.2 h1
      unfold ld; rw [sum_union dj]
      refine add_le_add ?_ ?_
      · rw [sum_congr rfl fun k hk => by rw [yJ d k hk]]; simp
      · exact Good.ld_le_card (rv_pos d).le fun k hk => by
          simp only [Finset.mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hk
          simp [y, hk.1, hk.2]
    have cl2 : ∀ d, ld (x d) {j₀}ᶜ ≤ J.card * (rv (g i) * rv (lv s)) + m * rv d := by
      intro d
      have sub : ({j₀}ᶜ : Finset (Fin m)) ⊆ J ∪ (univ \ insert j₀ J) := by
        intro k hk; simp only [mem_compl, mem_singleton] at hk
        simp only [mem_union, Finset.mem_sdiff, mem_univ, true_and, mem_insert, hk, false_or]; exact em _
      refine (Good.ld_mono_set (x d) sub).trans ?_
      have dj : Disjoint J (univ \ insert j₀ J) := by
        rw [disjoint_left]; intro k h1 h2; simp at h2; exact h2.2 h1
      unfold ld; rw [sum_union dj]
      refine add_le_add ?_ ?_
      · rw [sum_congr rfl fun k hk => by rw [xJ d k hk, rv_pmul]]; simp
      · exact Good.ld_le_card (rv_pos d).le fun k hk => by
          simp only [Finset.mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hk
          simp [x, hk.1, hk.2]
    have lim : ∀ X V : ℝ, (∀ d, X ≤ R * (V + m * rv d)) → X ≤ R * V := by
      intro X V hX
      have t : Tendsto (fun n : ℕ => R * (V + m * rv (Good.inv n))) atTop (𝓝 (R * (V + m * 0))) := by
        simp only [Good.rv_inv]
        exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul _ |>.const_add _).const_mul _
      rw [mul_zero, add_zero] at t
      exact ge_of_tendsto' t fun n => hX _
    have nn : ∀ d, 0 ≤ (m : ℝ) * rv d := fun d => mul_nonneg m.cast_nonneg (rv_pos d).le
    constructor
    · refine lim _ _ fun d => (main d {j₀}).trans (mul_le_mul_of_nonneg_left ?_ hR)
      refine max_le ?_ ((cl1 d).trans (by linarith [le_max_right (rv (g i₀) * rv (lv s₀)) (J.card * rv (lv s))]))
      have : ld (x d) {j₀} = rv (g i₀) * rv (lv s₀) := by simp [ld, x0, rv_pmul]
      rw [this]; linarith [nn d, le_max_left (rv (g i₀) * rv (lv s₀)) (J.card * rv (lv s))]
    · refine lim _ _ fun d => (main d {j₀}ᶜ).trans (mul_le_mul_of_nonneg_left ?_ hR)
      refine max_le ((cl2 d).trans (by linarith [le_max_left (J.card * (rv (g i) * rv (lv s))) (rv (lv s₀))])) ?_
      have : ld (y d) {j₀}ᶜᶜ = rv (lv s₀) := by simp [ld, y0]
      rw [this]; linarith [nn d, le_max_right (J.card * (rv (g i) * rv (lv s))) (rv (lv s₀))]

/-! ### Averages and dyadic blocks -/

/-- The two one-large-many-small functionals. -/
noncomputable def cA (a b M N : ℝ) : ℝ := 1 + a * M + b * N - (1 + b) * M * N
noncomputable def cB (a b M N : ℝ) : ℝ := 1 + a * M + b * N - (1 + a) * M * N
noncomputable def cc (a b M N : ℝ) : ℝ := 1 + a * M + b * N - (1 + min a b) * M * N

/-- If every `n`-subset of `U` has average at most `R`, so does `U`. -/
lemma avg_of_subsets {α : Type*} [DecidableEq α] (U : Finset α) (w : α → ℝ) {n : ℕ} (hn : 0 < n)
    (hU : n ≤ U.card) {R : ℝ} (h : ∀ J ⊆ U, J.card = n → ∑ j ∈ J, w j ≤ n * R) :
    ∑ j ∈ U, w j ≤ U.card * R := by
  have ne : (U.powersetCard n).Nonempty := powersetCard_nonempty.2 hU
  obtain ⟨J, hJ, hmax⟩ := exists_max_image _ (fun J => ∑ j ∈ J, w j) ne
  rw [mem_powersetCard] at hJ
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : ∀ k ∈ U \ J, w k ≤ R := by
    intro k hk
    rw [Finset.mem_sdiff] at hk
    have ex : ∀ i ∈ J, w k ≤ w i := by
      intro i hi
      have hk' : k ∉ J.erase i := fun h => hk.2 (mem_of_mem_erase h)
      have := hmax (insert k (J.erase i)) (by
        rw [mem_powersetCard]
        refine ⟨insert_subset hk.1 ((erase_subset _ _).trans hJ.1), ?_⟩
        rw [card_insert_of_notMem hk', card_erase_of_mem hi, hJ.2]; omega)
      rw [sum_insert hk', ← add_sum_erase J w hi] at this
      linarith
    have := card_nsmul_le_sum J w (w k) ex
    rw [nsmul_eq_mul, hJ.2] at this
    exact le_of_mul_le_mul_left (this.trans (h J hJ.1 hJ.2)) np
  have h1 := h J hJ.1 hJ.2
  have h2 := sum_le_card_nsmul (U \ J) w R hr
  rw [nsmul_eq_mul, card_sdiff_of_subset hJ.1, Nat.cast_sub (card_le_card hJ.1), hJ.2] at h2
  rw [← sum_sdiff hJ.1]; linarith

/-- Averages of dyadic blocks. -/
noncomputable def dy (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, u => p u
  | i + 1, u => (dy p i (2 * u) + dy p i (2 * u + 1)) / 2

lemma dy_mem {p : ℕ → ℝ} (h0 : ∀ s, 0 ≤ p s) (h1 : ∀ s, p s ≤ 1) (i u : ℕ) :
    0 ≤ dy p i u ∧ dy p i u ≤ 1 := by
  induction i generalizing u with
  | zero => exact ⟨h0 u, h1 u⟩
  | succ i ih =>
    have a := ih (2 * u); have b := ih (2 * u + 1)
    simp only [dy]; constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma dy_mono {p q : ℕ → ℝ} (h : ∀ s, p s ≤ q s) (i u : ℕ) : dy p i u ≤ dy q i u := by
  induction i generalizing u with
  | zero => exact h u
  | succ i ih => simp only [dy]; linarith [ih (2 * u), ih (2 * u + 1)]

/-- A bilinear inequality between an earlier and a later level passes to dyadic blocks. -/
lemma dy_bilin {B : Type*} [Fintype B] (p : B → ℝ) (f g : B → ℕ → ℝ) (c₀ c₁ c₂ c₃ C : ℝ) {I : ℕ}
    (h : ∀ t s, t < s → s < 2 ^ I →
      ∑ b, p b * (c₀ + c₁ * f b t + c₂ * g b s + c₃ * f b t * g b s) ≤ C) (i : ℕ) :
    ∀ u v, u < v → (v + 1) * 2 ^ i ≤ 2 ^ I →
      ∑ b, p b * (c₀ + c₁ * dy (f b) i u + c₂ * dy (g b) i v + c₃ * dy (f b) i u * dy (g b) i v) ≤ C := by
  induction i with
  | zero => intro u v huv hv; exact h u v huv (by simpa using hv)
  | succ i ih =>
    intro u v huv hv
    have e : ∀ v', v' ≤ 2 * v + 1 → (v' + 1) * 2 ^ i ≤ 2 ^ I := fun v' hv' => by
      refine le_trans ?_ hv
      rw [pow_succ]; calc (v' + 1) * 2 ^ i ≤ (2 * v + 1 + 1) * 2 ^ i := by gcongr
        _ = _ := by ring
    have h1 := ih (2 * u) (2 * v) (by omega) (e _ (by omega))
    have h2 := ih (2 * u) (2 * v + 1) (by omega) (e _ (by omega))
    have h3 := ih (2 * u + 1) (2 * v) (by omega) (e _ (by omega))
    have h4 := ih (2 * u + 1) (2 * v + 1) (by omega) (e _ (by omega))
    have : ∑ b, p b * (c₀ + c₁ * dy (f b) (i + 1) u + c₂ * dy (g b) (i + 1) v +
        c₃ * dy (f b) (i + 1) u * dy (g b) (i + 1) v) =
        (∑ b, p b * (c₀ + c₁ * dy (f b) i (2 * u) + c₂ * dy (g b) i (2 * v) +
            c₃ * dy (f b) i (2 * u) * dy (g b) i (2 * v)) +
          ∑ b, p b * (c₀ + c₁ * dy (f b) i (2 * u) + c₂ * dy (g b) i (2 * v + 1) +
            c₃ * dy (f b) i (2 * u) * dy (g b) i (2 * v + 1)) +
          ∑ b, p b * (c₀ + c₁ * dy (f b) i (2 * u + 1) + c₂ * dy (g b) i (2 * v) +
            c₃ * dy (f b) i (2 * u + 1) * dy (g b) i (2 * v)) +
          ∑ b, p b * (c₀ + c₁ * dy (f b) i (2 * u + 1) + c₂ * dy (g b) i (2 * v + 1) +
            c₃ * dy (f b) i (2 * u + 1) * dy (g b) i (2 * v + 1))) / 4 := by
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun b _ => ?_
      simp only [dy]; ring
    rw [this]; linarith

lemma sum_range_double (f : ℕ → ℝ) (n : ℕ) :
    ∑ v ∈ range (2 * n), f v = ∑ u ∈ range n, (f (2 * u) + f (2 * u + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]; ring

/-- Some dyadic level has small mean oscillation. -/
lemma exists_level {B κ : Type*} [Fintype B] [Fintype κ] (p : B → ℝ) (hp : ∀ b, 0 ≤ p b)
    (hp1 : ∑ b, p b = 1) (f : B → κ → ℕ → ℝ) (h0 : ∀ b k s, 0 ≤ f b k s) (h1 : ∀ b k s, f b k s ≤ 1)
    {I : ℕ} (hI : 0 < I) :
    ∃ i < I, ∑ u ∈ range (2 ^ (I - (i + 1))), ∑ b, p b * ∑ k,
      ((dy (f b k) i (2 * u) - dy (f b k) i (2 * u + 1)) / 2) ^ 2 ≤
        2 ^ (I - (i + 1)) * ((Fintype.card κ : ℝ) / I) := by
  let Φ : ℕ → ℝ := fun i => (∑ u ∈ range (2 ^ (I - i)), ∑ b, p b * ∑ k, dy (f b k) i u ^ 2) / 2 ^ (I - i)
  have step : ∀ i < I, (∑ u ∈ range (2 ^ (I - (i + 1))), ∑ b, p b * ∑ k,
      ((dy (f b k) i (2 * u) - dy (f b k) i (2 * u + 1)) / 2) ^ 2) / 2 ^ (I - (i + 1)) = Φ i - Φ (i + 1) := by
    intro i hi
    have e : I - i = (I - (i + 1)) + 1 := by omega
    simp only [Φ]
    rw [e, pow_succ, mul_comm (2 ^ _) 2, sum_range_double, pow_succ, eq_sub_iff_add_eq, ← add_div,
      ← sum_add_distrib, div_eq_div_iff (by positivity) (by positivity), sum_mul, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib, sum_mul, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
    have : ∑ k, (((dy (f b k) i (2 * u) - dy (f b k) i (2 * u + 1)) / 2) ^ 2 + dy (f b k) (i + 1) u ^ 2) =
        (∑ k, (dy (f b k) i (2 * u) ^ 2 + dy (f b k) i (2 * u + 1) ^ 2)) / 2 := by
      rw [sum_div]; refine sum_congr rfl fun k _ => ?_
      simp only [dy]; ring
    rw [this]; ring
  have tele : ∑ i ∈ range I, (Φ i - Φ (i + 1)) = Φ 0 - Φ I := sum_range_sub' Φ I
  have a0 : Φ 0 ≤ Fintype.card κ := by
    simp only [Φ]; rw [div_le_iff₀ (by positivity)]
    calc _ ≤ ∑ u ∈ range (2 ^ (I - 0)), (Fintype.card κ : ℝ) := by
          refine sum_le_sum fun u _ => ?_
          calc _ ≤ ∑ b, p b * (Fintype.card κ : ℝ) := by
                refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hp b)
                calc _ ≤ ∑ _k : κ, (1 : ℝ) := sum_le_sum fun k _ => by
                      have := dy_mem (h0 b k) (h1 b k) 0 u; nlinarith [this.1, this.2]
                  _ = _ := by simp
            _ = _ := by rw [← sum_mul, hp1, one_mul]
      _ = _ := by simp [mul_comm]
  have aI : 0 ≤ Φ I := div_nonneg (sum_nonneg fun u _ => sum_nonneg fun b _ =>
    mul_nonneg (hp b) (sum_nonneg fun k _ => sq_nonneg _)) (by positivity)
  have ip : (0 : ℝ) < I := by exact_mod_cast hI
  obtain ⟨i, hi, hle⟩ : ∃ i ∈ range I, Φ i - Φ (i + 1) ≤ (Fintype.card κ : ℝ) / I := by
    refine exists_le_of_sum_le (nonempty_range_iff.2 hI.ne') ?_
    rw [tele]; simp only [sum_const, card_range, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ ip.ne']; linarith
  rw [mem_range] at hi
  refine ⟨i, hi, ?_⟩
  rw [← step i hi, div_le_iff₀ (by positivity)] at hle
  linarith

/-! ### One large job and many small jobs -/

lemma avg_pairs {m n : ℕ} (hn : 0 < n) (hm : n + 1 ≤ m) {R C : ℝ} (hR : 0 ≤ R) (W : Fin m → Fin m → ℝ)
    (h : ∀ j₀ J, j₀ ∉ J → J.card = n → ∑ j ∈ J, W j₀ j ≤ n * R) (hd : ∀ j, W j j ≤ C) :
    ∑ j₀, ∑ j, W j₀ j ≤ m * (m * R + C) := by
  classical
  have : ∀ j₀, ∑ j, W j₀ j ≤ m * R + C := by
    intro j₀
    have hc : (univ.erase j₀).card = m - 1 := by simp
    have a := avg_of_subsets (univ.erase j₀) (W j₀) hn (by rw [hc]; omega) (R := R)
      fun J hJ hJn => h j₀ J (fun hj => by simpa using hJ hj) hJn
    rw [← add_sum_erase univ (W j₀) (mem_univ j₀)]
    rw [hc] at a
    have b : ((m - 1 : ℕ) : ℝ) * R ≤ m * R := by
      refine mul_le_mul_of_nonneg_right ?_ hR
      exact_mod_cast Nat.sub_le _ _
    linarith [hd j₀]
  refine (sum_le_card_nsmul univ _ _ fun j₀ _ => this j₀).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma exists_base {ι : Type} [Fintype ι] (g : ι → PR) : ∃ N : ℕ, 2 ≤ N ∧ ∃ n₁ n₂ : ι → ℕ,
    ∀ i, 0 < n₁ i ∧ 0 < n₂ i ∧ (n₁ i : ℝ) = rv (g i) * N ∧ (n₂ i : ℝ) * rv (g i) = N := by
  classical
  have hq : ∀ i, 0 < (g i).1.num.natAbs ∧ 0 < (g i).1.den ∧
      rv (g i) * (g i).1.den = (g i).1.num.natAbs := fun i => by
    have h0 := Rat.num_pos.2 (g i).2
    refine ⟨by omega, (g i).1.den_pos, ?_⟩
    rw [Nat.cast_natAbs, abs_of_pos h0]
    unfold rv
    exact_mod_cast Rat.mul_den_eq_num (g i).1
  let D : ι → ℕ := fun i => (g i).1.num.natAbs * (g i).1.den
  have hD : ∀ i, 0 < D i := fun i => Nat.mul_pos (hq i).1 (hq i).2.1
  let K : ι → ℕ := fun i => ∏ j ∈ univ.erase i, D j
  have hK : ∀ i, D i * K i = ∏ j, D j := fun i => mul_prod_erase univ D (mem_univ i)
  have hK0 : ∀ i, 0 < K i := fun i => prod_pos fun j _ => hD j
  refine ⟨2 * ∏ j, D j, ?_, fun i => 2 * ((g i).1.num.natAbs * (g i).1.num.natAbs * K i),
    fun i => 2 * ((g i).1.den * (g i).1.den * K i), fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · have : 0 < ∏ j, D j := prod_pos fun j _ => hD j
    omega
  · have := (hq i).1; have := hK0 i; positivity
  · have := (hq i).2.1; have := hK0 i; positivity
  · rw [← hK i]; push_cast [D]; rw [← (hq i).2.2]; ring
  · rw [← hK i]; push_cast [D]; rw [← (hq i).2.2]; ring

def lev (N : ℕ) (hN : 2 ≤ N) (s : ℕ) : PR := ⟨(1 / (N : ℚ)) ^ s, by
  have : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
  positivity⟩
lemma rv_lev (N : ℕ) (hN : 2 ≤ N) (s : ℕ) : rv (lev N hN s) = (1 / (N : ℝ)) ^ s := by simp [rv, lev]
attribute [irreducible] lev

lemma lev_shift (N : ℕ) (hN : 2 ≤ N) {t s : ℕ} (h : t < s) :
    (N : ℝ) * (N : ℝ) ^ (s - t - 1) * rv (lev N hN s) = rv (lev N hN t) := by
  have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [rv_lev, rv_lev, ← pow_succ', show s - t - 1 + 1 = s - t by omega]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show t + d + 1 - t = d + 1 by omega, show t + d + 1 = t + (d + 1) by ring, pow_add (1 / (N : ℝ)),
    mul_left_comm, ← mul_pow]
  rw [mul_one_div_cancel this.ne', one_pow, mul_one]

/-- Level tests: an averaged law satisfies the two inequalities between an earlier and a later level. -/
theorem level_tests {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → PR) {R C : ℝ} (hR : 0 ≤ R)
    (hC : ∀ i k, 1 + 1 / rv (g i) + rv (g k) ≤ C) (L m₀ : ℕ)
    (H : ∀ m, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Ω → Rule m), Good μ A R) :
    ∃ m, m₀ ≤ m ∧ 0 < m ∧ ∃ (B : Type) (_ : Fintype B) (p : B → ℝ) (f : B → ι → ℕ → ℝ),
      (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1 ∧ (∀ b i s, 0 ≤ f b i s) ∧ (∀ b i s, f b i s ≤ 1) ∧
      (∀ b, p b ≠ 0 → ∀ i i' s, rv (g i) ≤ rv (g i') → f b i' s ≤ f b i s) ∧
      (∀ i k t s, t < s → s < L →
        ∑ b, p b * cA (1 / rv (g i)) (rv (g k)) (1 - f b i t) (f b k s) ≤ R + C / m) ∧
      (∀ i k t s, t < s → s < L →
        ∑ b, p b * cB (1 / rv (g i)) (rv (g k)) (1 - f b i s) (f b k t) ≤ R + C / m) := by
  classical
  obtain ⟨N, hN, n₁, n₂, hn⟩ := exists_base g
  have N0 : 0 < N := by omega
  let m := m₀ + 1 + ∑ i, (n₁ i + n₂ i) * N ^ L
  have mp : 0 < m := by simp only [m]; omega
  have hm : ∀ i t s, t < s → s < L → n₁ i * N ^ (s - t - 1) + 1 ≤ m ∧ n₂ i * N ^ (s - t - 1) + 1 ≤ m := by
    intro i t s hts hs
    have a : N ^ (s - t - 1) ≤ N ^ L := Nat.pow_le_pow_right N0 (by omega)
    have b : (n₁ i + n₂ i) * N ^ L ≤ ∑ i, (n₁ i + n₂ i) * N ^ L :=
      single_le_sum (f := fun i => (n₁ i + n₂ i) * N ^ L) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have c1 : n₁ i * N ^ (s - t - 1) ≤ (n₁ i + n₂ i) * N ^ L := Nat.mul_le_mul (by omega) a
    have c2 : n₂ i * N ^ (s - t - 1) ≤ (n₁ i + n₂ i) * N ^ L := Nat.mul_le_mul (by omega) a
    simp only [m]; omega
  obtain ⟨Ω, _, μ, _, A, hA⟩ := H m
  obtain ⟨p, p0, p1, pm, pt⟩ := exists_law hA hR g (fun s : Fin L => lev N hN s)
  have mR : (0 : ℝ) < m := by exact_mod_cast mp
  let f : Tab m L ι → ι → ℕ → ℝ := fun b i s =>
    if h : s < L then (∑ j, bv (b j ⟨s, h⟩ i)) / m else 0
  have fe : ∀ b i s (h : s < L), f b i s = (∑ j, bv (b j ⟨s, h⟩ i)) / m := fun b i s h => by simp [f, h]
  have gp : ∀ i, 0 < rv (g i) := fun i => rv_pos _
  -- averages of a bilinear function
  have bil : ∀ (b : Tab m L ι) (i k : ι) (t s : Fin L) (c₀ c₁ c₂ c₃ : ℝ),
      ∑ j₀, ∑ j, (c₀ + c₁ * bv (b j₀ t i) + c₂ * bv (b j s k) + c₃ * bv (b j₀ t i) * bv (b j s k)) =
        (m : ℝ) * m * (c₀ + c₁ * f b i t + c₂ * f b k s + c₃ * f b i t * f b k s) := by
    intro b i k t s c₀ c₁ c₂ c₃
    rw [fe b i t t.2, fe b k s s.2]
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have fin : ∀ (W : Fin m → Fin m → Tab m L ι → ℝ) (V : Tab m L ι → ℝ) (n : ℕ), 0 < n → n + 1 ≤ m →
      (∀ j₀ J, j₀ ∉ J → J.card = n → ∑ j ∈ J, ∑ b, p b * W j₀ j b ≤ n * R) →
      (∀ j b, W j j b ≤ C) → (∀ b, ∑ j₀, ∑ j, W j₀ j b = (m : ℝ) * m * V b) →
      ∑ b, p b * V b ≤ R + C / m := by
    intro W V n hn0 hnm h1 h2 h3
    have a := avg_pairs hn0 hnm hR (fun j₀ j => ∑ b, p b * W j₀ j b) h1 (C := C) fun j => by
      calc ∑ b, p b * W j j b ≤ ∑ b, p b * C :=
            sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h2 j b) (p0 b)
        _ = C := by rw [← sum_mul, p1, one_mul]
    have e : ∑ j₀, ∑ j, ∑ b, p b * W j₀ j b = (m : ℝ) * m * ∑ b, p b * V b := by
      calc _ = ∑ b, p b * ∑ j₀, ∑ j, W j₀ j b := by
            rw [sum_congr rfl fun j₀ _ => sum_comm, sum_comm]
            refine sum_congr rfl fun b _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun j₀ _ => (mul_sum _ _ _).symm
        _ = _ := by simp only [h3, mul_sum]; exact sum_congr rfl fun b _ => by ring
    rw [e] at a
    have : (m : ℝ) * m * ∑ b, p b * V b ≤ m * m * (R + C / m) := by
      refine a.trans (le_of_eq ?_); field_simp
    exact le_of_mul_le_mul_left this (by positivity)
  refine ⟨m, by simp only [m]; omega, mp, Tab m L ι, inferInstance, p, f, p0, p1, ?_, ?_, ?_, ?_, ?_⟩
  · intro b i s
    by_cases h : s < L
    · rw [fe b i s h]; exact div_nonneg (sum_nonneg fun _ _ => bv_nonneg _) mR.le
    · simp [f, h]
  · intro b i s
    by_cases h : s < L
    · rw [fe b i s h, div_le_one mR]
      exact (sum_le_card_nsmul univ _ 1 fun j _ => bv_le _).trans (by simp)
    · simp [f, h]
  · intro b hb i i' s hg
    by_cases h : s < L
    · rw [fe b i s h, fe b i' s h]
      refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) mR.le
      have := pm b hb j ⟨s, h⟩ i i' hg
      cases h' : b j ⟨s, h⟩ i'
      · simpa [bv] using bv_nonneg _
      · rw [this h']
    · simp [f, h]
  · intro i k t s hts hs
    obtain ⟨h1, -, h3, -⟩ := hn i
    have sh := lev_shift N hN hts
    set ls := rv (lev N hN s) with hls
    have lp : 0 < ls := rv_pos _
    refine fin (fun j₀ j b => cA (1 / rv (g i)) (rv (g k)) (1 - bv (b j₀ ⟨t, hts.trans hs⟩ i)) (bv (b j ⟨s, hs⟩ k)))
      _ (n₁ i * N ^ (s - t - 1)) (by positivity) (hm i t s hts hs).1 ?_ ?_ ?_
    · intro j₀ J hj hJ
      have q := (pt j₀ J ⟨t, hts.trans hs⟩ ⟨s, hs⟩ i k hj).1
      have e1 : (J.card : ℝ) * ls = rv (g i) * rv (lev N hN t) := by
        rw [hJ, ← sh]; push_cast; rw [h3]; ring
      simp only [← hls] at q
      rw [e1, max_self, ← e1] at q
      have e2 : ∀ b : Tab m L ι, low g (fun s : Fin L => lev N hN s) b j₀ J ⟨t, hts.trans hs⟩ ⟨s, hs⟩ i k =
          ls * ∑ j ∈ J, cA (1 / rv (g i)) (rv (g k)) (1 - bv (b j₀ ⟨t, hts.trans hs⟩ i)) (bv (b j ⟨s, hs⟩ k)) := by
        intro b
        have e3 : rv (lev N hN t) = J.card * ls * (1 / rv (g i)) := by rw [e1]; field_simp [(gp i).ne']
        unfold low; simp only [← hls]
        rw [← e1, e3, ← nsmul_eq_mul, ← sum_const, sum_mul, mul_sum, mul_sum, ← sum_add_distrib,
          ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        unfold cA; ring
      rw [sum_comm]
      simp only [e2] at q
      have e4 : ∑ b, p b * (ls * ∑ j ∈ J, cA (1 / rv (g i)) (rv (g k)) (1 - bv (b j₀ ⟨t, hts.trans hs⟩ i))
          (bv (b j ⟨s, hs⟩ k))) = ls * ∑ b, ∑ j ∈ J, p b * cA (1 / rv (g i)) (rv (g k))
            (1 - bv (b j₀ ⟨t, hts.trans hs⟩ i)) (bv (b j ⟨s, hs⟩ k)) := by
        rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
        rw [← mul_sum]; ring
      rw [e4] at q
      rw [← hJ]
      exact le_of_mul_le_mul_left (q.trans (le_of_eq (by ring))) lp
    · intro j b
      refine le_trans ?_ (hC i k)
      have a := bv_nonneg (b j ⟨t, hts.trans hs⟩ i); have a' := bv_le (b j ⟨t, hts.trans hs⟩ i)
      have c := bv_nonneg (b j ⟨s, hs⟩ k); have c' := bv_le (b j ⟨s, hs⟩ k)
      have ap : 0 < 1 / rv (g i) := by have := gp i; positivity
      have bp := gp k
      unfold cA
      nlinarith [mul_nonneg ap.le a, mul_nonneg bp.le (sub_nonneg.2 c'), mul_nonneg c (sub_nonneg.2 a'),
        mul_nonneg bp.le (mul_nonneg c (sub_nonneg.2 a'))]
    · intro b
      have := bil b i k ⟨t, hts.trans hs⟩ ⟨s, hs⟩ (1 + 1 / rv (g i)) (-(1 / rv (g i))) (-1) (1 + rv (g k))
      simp only at this
      rw [← sum_congr rfl fun j₀ _ => sum_congr rfl fun j _ => ?_, this]
      · unfold cA; ring
      · unfold cA; ring
  · intro i k t s hts hs
    obtain ⟨-, h2, -, h4⟩ := hn i
    have sh := lev_shift N hN hts
    set ls := rv (lev N hN s) with hls
    have lp : 0 < ls := rv_pos _
    refine fin (fun j₀ j b => cB (1 / rv (g i)) (rv (g k)) (1 - bv (b j ⟨s, hs⟩ i)) (bv (b j₀ ⟨t, hts.trans hs⟩ k)))
      _ (n₂ i * N ^ (s - t - 1)) (by positivity) (hm i t s hts hs).2 ?_ ?_ ?_
    · intro j₀ J hj hJ
      have q := (pt j₀ J ⟨t, hts.trans hs⟩ ⟨s, hs⟩ k i hj).2
      have e1 : (J.card : ℝ) * (rv (g i) * ls) = rv (lev N hN t) := by
        rw [hJ, ← sh]; push_cast; rw [← h4]; ring
      simp only [← hls] at q
      rw [e1, max_self, ← e1] at q
      have e2 : ∀ b : Tab m L ι, low g (fun s : Fin L => lev N hN s) b j₀ J ⟨t, hts.trans hs⟩ ⟨s, hs⟩ k i =
          (rv (g i) * ls) * ∑ j ∈ J, cB (1 / rv (g i)) (rv (g k)) (1 - bv (b j ⟨s, hs⟩ i))
            (bv (b j₀ ⟨t, hts.trans hs⟩ k)) := by
        intro b
        unfold low; simp only [← hls]
        rw [← e1, ← nsmul_eq_mul, ← sum_const, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
          ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        have := (gp i).ne'
        unfold cB; field_simp; ring
      rw [sum_comm]
      simp only [e2] at q
      have e4 : ∑ b, p b * ((rv (g i) * ls) * ∑ j ∈ J, cB (1 / rv (g i)) (rv (g k)) (1 - bv (b j ⟨s, hs⟩ i))
          (bv (b j₀ ⟨t, hts.trans hs⟩ k))) = (rv (g i) * ls) * ∑ b, ∑ j ∈ J, p b * cB (1 / rv (g i)) (rv (g k))
            (1 - bv (b j ⟨s, hs⟩ i)) (bv (b j₀ ⟨t, hts.trans hs⟩ k)) := by
        rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
        rw [← mul_sum]; ring
      rw [e4] at q
      rw [← hJ]
      exact le_of_mul_le_mul_left (q.trans (le_of_eq (by ring))) (mul_pos (gp i) lp)
    · intro j b
      refine le_trans ?_ (hC i k)
      have a := bv_nonneg (b j ⟨s, hs⟩ i); have a' := bv_le (b j ⟨s, hs⟩ i)
      have c := bv_nonneg (b j ⟨t, hts.trans hs⟩ k); have c' := bv_le (b j ⟨t, hts.trans hs⟩ k)
      have ap : 0 < 1 / rv (g i) := by have := gp i; positivity
      have bp := gp k
      unfold cB
      nlinarith [mul_nonneg ap.le a, mul_nonneg bp.le (sub_nonneg.2 c'), mul_nonneg c (sub_nonneg.2 a'),
        mul_nonneg ap.le (mul_nonneg c (sub_nonneg.2 a'))]
    · intro b
      have := bil b k i ⟨t, hts.trans hs⟩ ⟨s, hs⟩ (1 + 1 / rv (g i)) (rv (g k) - 1 - 1 / rv (g i))
        (-(1 / rv (g i))) (1 + 1 / rv (g i))
      simp only at this
      rw [← sum_congr rfl fun j₀ _ => sum_congr rfl fun j _ => ?_, this]
      · unfold cB; ring
      · unfold cB; ring

/-! ### A law on decreasing curves -/

lemma cA_shift {a b C x₁ x₂ y₁ y₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 1 + a + b ≤ C)
    (hx₁ : 0 ≤ x₁ ∧ x₁ ≤ 1) (hx₂ : 0 ≤ x₂ ∧ x₂ ≤ 1) (hy₁ : 0 ≤ y₁ ∧ y₁ ≤ 1) (hy₂ : 0 ≤ y₂ ∧ y₂ ≤ 1) :
    cA a b (1 - (x₁ + x₂) / 2) ((y₁ + y₂) / 2) ≤
      cA a b (1 - x₁) y₂ + C * (|(x₁ - x₂) / 2| + |(y₁ - y₂) / 2|) := by
  have e : cA a b (1 - (x₁ + x₂) / 2) ((y₁ + y₂) / 2) - cA a b (1 - x₁) y₂ =
      ((x₁ - x₂) / 2) * (a - (1 + b) * ((y₁ + y₂) / 2)) + ((y₁ - y₂) / 2) * (b - (1 + b) * (1 - x₁)) := by
    unfold cA; ring
  have u : |a - (1 + b) * ((y₁ + y₂) / 2)| ≤ C := by rw [abs_le]; constructor <;> nlinarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]
  have v : |b - (1 + b) * (1 - x₁)| ≤ C := by rw [abs_le]; constructor <;> nlinarith [hx₁.1, hx₁.2]
  have h1 := (le_abs_self _).trans_eq (abs_mul ((x₁ - x₂) / 2) (a - (1 + b) * ((y₁ + y₂) / 2)))
  have h2 := (le_abs_self _).trans_eq (abs_mul ((y₁ - y₂) / 2) (b - (1 + b) * (1 - x₁)))
  have h3 := mul_le_mul_of_nonneg_left u (abs_nonneg ((x₁ - x₂) / 2))
  have h4 := mul_le_mul_of_nonneg_left v (abs_nonneg ((y₁ - y₂) / 2))
  linarith

lemma cB_shift {a b C x₁ x₂ y₁ y₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 1 + a + b ≤ C)
    (hx₁ : 0 ≤ x₁ ∧ x₁ ≤ 1) (hx₂ : 0 ≤ x₂ ∧ x₂ ≤ 1) (hy₁ : 0 ≤ y₁ ∧ y₁ ≤ 1) (hy₂ : 0 ≤ y₂ ∧ y₂ ≤ 1) :
    cB a b (1 - (x₁ + x₂) / 2) ((y₁ + y₂) / 2) ≤
      cB a b (1 - x₂) y₁ + C * (|(x₁ - x₂) / 2| + |(y₁ - y₂) / 2|) := by
  have e : cB a b (1 - (x₁ + x₂) / 2) ((y₁ + y₂) / 2) - cB a b (1 - x₂) y₁ =
      -((x₁ - x₂) / 2) * (a - (1 + a) * ((y₁ + y₂) / 2)) + -((y₁ - y₂) / 2) * (b - (1 + a) * (1 - x₂)) := by
    unfold cB; ring
  have u : |a - (1 + a) * ((y₁ + y₂) / 2)| ≤ C := by rw [abs_le]; constructor <;> nlinarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]
  have v : |b - (1 + a) * (1 - x₂)| ≤ C := by rw [abs_le]; constructor <;> nlinarith [hx₂.1, hx₂.2]
  have h1 := (le_abs_self _).trans_eq (abs_mul (-((x₁ - x₂) / 2)) (a - (1 + a) * ((y₁ + y₂) / 2)))
  have h2 := (le_abs_self _).trans_eq (abs_mul (-((y₁ - y₂) / 2)) (b - (1 + a) * (1 - x₂)))
  rw [abs_neg] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left u (abs_nonneg ((x₁ - x₂) / 2))
  have h4 := mul_le_mul_of_nonneg_left v (abs_nonneg ((y₁ - y₂) / 2))
  linarith

lemma abs_le_sq {η d : ℝ} (hη : 0 < η) : |d| ≤ η / 2 + d ^ 2 / (2 * η) := by
  have : η / 2 + d ^ 2 / (2 * η) - |d| = (|d| - η) ^ 2 / (2 * η) := by
    rw [← sq_abs d]; field_simp; ring
  have h : 0 ≤ (|d| - η) ^ 2 / (2 * η) := by positivity
  linarith

/-- The scale-free relaxation: a law on decreasing curves on a finite ratio grid. -/
def Curve {ι : Type} (g : ι → PR) (R : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (p : B → ℝ) (F : B → ι → ℝ), (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1 ∧
    (∀ b i, 0 ≤ F b i ∧ F b i ≤ 1) ∧ (∀ b i i', rv (g i) ≤ rv (g i') → F b i' ≤ F b i) ∧
    ∀ i k, ∑ b, p b * cc (1 / rv (g i)) (rv (g k)) (1 - F b i) (F b k) ≤ R

/-- The hypothesis of the main theorem on positive rational reports. -/
def Laws (R : ℝ) : Prop := ∀ m, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
  (_ : IsProbabilityMeasure μ) (A : Ω → Rule m), Good μ A R

theorem curve_of_laws {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → PR) {R : ℝ} (hR : 0 ≤ R)
    (H : Laws R) {ε : ℝ} (hε : 0 < ε) : Curve g (R + ε) := by
  classical
  have gp : ∀ i, 0 < rv (g i) := fun i => rv_pos _
  have ap : ∀ i, 0 < 1 / rv (g i) := fun i => one_div_pos.2 (gp i)
  let C : ℝ := 1 + ∑ i, 1 / rv (g i) + ∑ k, rv (g k)
  have hC : ∀ i k, 1 + 1 / rv (g i) + rv (g k) ≤ C := fun i k => by
    have h1 := single_le_sum (f := fun i => 1 / rv (g i)) (fun i _ => (ap i).le) (mem_univ i)
    have h2 := single_le_sum (f := fun i => rv (g i)) (fun i _ => (gp i).le) (mem_univ k)
    simp only [C]; linarith
  have Cp : 0 < C := by
    have h1 := sum_nonneg (s := univ) (f := fun i => 1 / rv (g i)) (fun i _ => (ap i).le)
    have h2 := sum_nonneg (s := univ) (f := fun i => rv (g i)) (fun i _ => (gp i).le)
    simp only [C]; linarith
  let η : ℝ := ε / (4 * C)
  have ηp : 0 < η := by positivity
  obtain ⟨I, hI⟩ := exists_nat_gt ((Fintype.card ι : ℝ) / η ^ 2)
  have Ip : (0 : ℝ) < I := lt_of_le_of_lt (by positivity) hI
  have I0 : 0 < I := by exact_mod_cast Ip
  have hI' : (Fintype.card ι : ℝ) / I ≤ η ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hI
    rw [div_le_iff₀ Ip]; linarith
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 * C / ε)
  obtain ⟨m, hm, mp, B, _, p, f, p0, p1, f0, f1, fm, tA, tB⟩ := level_tests g hR hC (2 ^ I) m₀ H
  have mR : (0 : ℝ) < m := by exact_mod_cast mp
  have hCm : C / m ≤ ε / 2 := by
    have : 2 * C / ε < m := hm₀.trans_le (by exact_mod_cast hm)
    rw [div_lt_iff₀ hε] at this
    rw [div_le_iff₀ mR]; linarith
  obtain ⟨i₀, hi₀, osc⟩ := exists_level p p0 p1 f f0 f1 I0
  set n := 2 ^ (I - (i₀ + 1)) with hn
  have n0 : 0 < n := by positivity
  have nR : (0 : ℝ) < n := by exact_mod_cast n0
  have hv : ∀ u : Fin n, (2 * (u : ℕ) + 1 + 1) * 2 ^ i₀ ≤ 2 ^ I := by
    intro u
    have : (u : ℕ) + 1 ≤ n := u.2
    calc (2 * (u : ℕ) + 1 + 1) * 2 ^ i₀ = ((u : ℕ) + 1) * 2 ^ (i₀ + 1) := by ring
      _ ≤ n * 2 ^ (i₀ + 1) := Nat.mul_le_mul_right _ this
      _ = 2 ^ I := by rw [hn, ← pow_add]; congr 1; omega
  -- the two dyadic inequalities
  have dA : ∀ i k (u : Fin n), ∑ b, p b * cA (1 / rv (g i)) (rv (g k)) (1 - dy (f b i) i₀ (2 * u))
      (dy (f b k) i₀ (2 * u + 1)) ≤ R + C / m := by
    intro i k u
    have := dy_bilin p (fun b => f b i) (fun b => f b k) (1 + 1 / rv (g i)) (-(1 / rv (g i))) (-1)
      (1 + rv (g k)) (R + C / m) (I := I) (fun t s hts hs => by
        refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) (tA i k t s hts hs)
        unfold cA; ring) i₀ (2 * u) (2 * u + 1) (by omega) (hv u)
    refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) this
    unfold cA; ring
  have dB : ∀ i k (u : Fin n), ∑ b, p b * cB (1 / rv (g i)) (rv (g k)) (1 - dy (f b i) i₀ (2 * u + 1))
      (dy (f b k) i₀ (2 * u)) ≤ R + C / m := by
    intro i k u
    have := dy_bilin p (fun b => f b k) (fun b => f b i) (1 + 1 / rv (g i)) (rv (g k) - 1 - 1 / rv (g i))
      (-(1 / rv (g i))) (1 + 1 / rv (g i)) (R + C / m) (I := I) (fun t s hts hs => by
        refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) (tB i k t s hts hs)
        unfold cB; ring) i₀ (2 * u) (2 * u + 1) (by omega) (hv u)
    refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) this
    unfold cB; ring
  let δ : B → ι → ℕ → ℝ := fun b i u => (dy (f b i) i₀ (2 * u) - dy (f b i) i₀ (2 * u + 1)) / 2
  have hosc : ∀ i, ∑ u : Fin n, ∑ b, p b * δ b i u ^ 2 ≤ n * η ^ 2 := by
    intro i
    have h1 : ∑ u : Fin n, ∑ b, p b * δ b i u ^ 2 ≤ ∑ u ∈ range n, ∑ b, p b * ∑ k, δ b k u ^ 2 := by
      rw [Finset.sum_range fun u => ∑ b, p b * ∑ k, δ b k u ^ 2]
      refine sum_le_sum fun u _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (p0 b)
      exact single_le_sum (f := fun k => δ b k u ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    refine h1.trans (osc.trans ?_)
    have e : (2 : ℝ) ^ (I - (i₀ + 1)) = n := by rw [hn]; push_cast; rfl
    rw [e]; exact mul_le_mul_of_nonneg_left hI' nR.le
  have dm := fun b i => dy_mem (f0 b i) (f1 b i)
  refine ⟨B × Fin n, inferInstance, fun z => p z.1 / n,
    fun z i => if p z.1 = 0 then 0 else dy (f z.1 i) (i₀ + 1) z.2, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z => div_nonneg (p0 _) nR.le
  · rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, ← sum_div, p1]; field_simp
  · intro z i; dsimp only; split_ifs
    · simp
    · exact dm z.1 i (i₀ + 1) z.2
  · intro z i i' h; dsimp only; split_ifs with h0
    · exact le_rfl
    · exact dy_mono (fun s => fm z.1 h0 i i' s h) _ _
  · intro i k
    have pt : ∀ b (u : Fin n), cc (1 / rv (g i)) (rv (g k)) (1 - dy (f b i) (i₀ + 1) u) (dy (f b k) (i₀ + 1) u) ≤
        (if rv (g k) ≤ 1 / rv (g i) then cA (1 / rv (g i)) (rv (g k)) (1 - dy (f b i) i₀ (2 * u))
            (dy (f b k) i₀ (2 * u + 1)) else
          cB (1 / rv (g i)) (rv (g k)) (1 - dy (f b i) i₀ (2 * u + 1)) (dy (f b k) i₀ (2 * u))) +
        C * (η + (δ b i u ^ 2 + δ b k u ^ 2) / (2 * η)) := by
      intro b u
      have s1 := abs_le_sq (d := δ b i u) ηp
      have s2 := abs_le_sq (d := δ b k u) ηp
      have s3 : C * (|δ b i u| + |δ b k u|) ≤ C * (η + (δ b i u ^ 2 + δ b k u ^ 2) / (2 * η)) := by
        refine mul_le_mul_of_nonneg_left ?_ Cp.le
        rw [add_div]; linarith
      split_ifs with hab
      · have e : ∀ M N, cc (1 / rv (g i)) (rv (g k)) M N = cA (1 / rv (g i)) (rv (g k)) M N := fun M N => by
          unfold cc cA; rw [min_eq_right hab]
        rw [e]
        have := cA_shift (ap i) (gp k) (hC i k) (dm b i i₀ (2 * u)) (dm b i i₀ (2 * u + 1))
          (dm b k i₀ (2 * u)) (dm b k i₀ (2 * u + 1))
        exact this.trans (by simp only [δ] at s3 ⊢; linarith)
      · have e : ∀ M N, cc (1 / rv (g i)) (rv (g k)) M N = cB (1 / rv (g i)) (rv (g k)) M N := fun M N => by
          unfold cc cB; rw [min_eq_left (not_le.1 hab).le]
        rw [e]
        have := cB_shift (ap i) (gp k) (hC i k) (dm b i i₀ (2 * u)) (dm b i i₀ (2 * u + 1))
          (dm b k i₀ (2 * u)) (dm b k i₀ (2 * u + 1))
        exact this.trans (by simp only [δ] at s3 ⊢; linarith)
    have row : ∀ u : Fin n, ∑ b, p b * cc (1 / rv (g i)) (rv (g k)) (1 - dy (f b i) (i₀ + 1) u)
        (dy (f b k) (i₀ + 1) u) ≤ (R + C / m) + C * η +
          C / (2 * η) * (∑ b, p b * δ b i u ^ 2 + ∑ b, p b * δ b k u ^ 2) := by
      intro u
      refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (pt b u) (p0 b)).trans ?_
      have h1 : ∑ b, p b * (if rv (g k) ≤ 1 / rv (g i) then cA (1 / rv (g i)) (rv (g k))
          (1 - dy (f b i) i₀ (2 * u)) (dy (f b k) i₀ (2 * u + 1)) else
          cB (1 / rv (g i)) (rv (g k)) (1 - dy (f b i) i₀ (2 * u + 1)) (dy (f b k) i₀ (2 * u))) ≤ R + C / m := by
        split_ifs
        · exact dA i k u
        · exact dB i k u
      have h2 : ∑ b, p b * (C * (η + (δ b i u ^ 2 + δ b k u ^ 2) / (2 * η))) =
          C * η + C / (2 * η) * (∑ b, p b * δ b i u ^ 2 + ∑ b, p b * δ b k u ^ 2) := by
        rw [← sum_add_distrib, mul_sum]
        have : C * η = ∑ b, p b * (C * η) := by rw [← sum_mul, p1, one_mul]
        rw [this, ← sum_add_distrib]
        exact sum_congr rfl fun b _ => by ring
      simp only [mul_add (p _)] at h2 ⊢
      rw [sum_add_distrib]
      linarith
    have tot : ∑ u : Fin n, ∑ b, p b * cc (1 / rv (g i)) (rv (g k)) (1 - dy (f b i) (i₀ + 1) u)
        (dy (f b k) (i₀ + 1) u) ≤ n * (R + ε) := by
      refine (sum_le_sum fun u _ => row u).trans ?_
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, sum_add_distrib]
      have h3 : C / (2 * η) * (∑ u : Fin n, ∑ b, p b * δ b i u ^ 2 + ∑ u : Fin n, ∑ b, p b * δ b k u ^ 2) ≤
          C / (2 * η) * (n * η ^ 2 + n * η ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (hosc i) (hosc k)) (by positivity)
      have h4 : C / (2 * η) * (n * η ^ 2 + n * η ^ 2) = n * (C * η) := by field_simp; ring
      have h5 : C * η = ε / 4 := by simp only [η]; field_simp
      rw [h4] at h3
      have h6 := mul_le_mul_of_nonneg_left hCm nR.le
      rw [h5] at h3 ⊢
      linarith
    rw [Fintype.sum_prod_type, sum_comm]
    have e : ∀ u : Fin n, ∑ b, p b / n * cc (1 / rv (g i)) (rv (g k))
        (1 - if p b = 0 then 0 else dy (f b i) (i₀ + 1) u) (if p b = 0 then 0 else dy (f b k) (i₀ + 1) u) =
        (∑ b, p b * cc (1 / rv (g i)) (rv (g k)) (1 - dy (f b i) (i₀ + 1) u) (dy (f b k) (i₀ + 1) u)) / n := by
      intro u; rw [sum_div]; refine sum_congr rfl fun b _ => ?_
      by_cases h : p b = 0
      · simp [h]
      · simp only [if_neg h]; ring
    simp only [e]
    rw [← sum_div, div_le_iff₀ nR]; linarith

/-! ### From a ratio grid to all ratios -/

section thresholds
variable {n : ℕ}

/-- Survival values of the threshold index. -/
def U (F : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else if h : k - 1 < n then F ⟨k - 1, by omega⟩ else 0
/-- Law of the threshold index. -/
def pr (F : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ := U F k - U F (k + 1)

lemma U_zero (F : Fin (n + 1) → ℝ) : U F 0 = 1 := by simp [U]
lemma U_last (F : Fin (n + 1) → ℝ) : U F (n + 1) = 0 := by simp [U]
lemma U_succ (F : Fin (n + 1) → ℝ) {i : ℕ} (h : i < n) : U F (i + 1) = F ⟨i, by omega⟩ := by simp [U, h]

lemma pr_nonneg {F : Fin (n + 1) → ℝ} (h01 : ∀ i, 0 ≤ F i ∧ F i ≤ 1) (hF : ∀ i j, i ≤ j → F j ≤ F i)
    (k : Fin (n + 1)) : 0 ≤ pr F k := by
  unfold pr; rw [sub_nonneg]
  obtain ⟨k, hk⟩ := k
  simp only
  by_cases h1 : k < n
  · rw [U_succ F h1]
    cases k with
    | zero => rw [U_zero]; exact (h01 _).2
    | succ k => rw [U_succ F (by omega)]; exact hF _ _ (by simp)
  · have : k = n := by omega
    subst this; rw [U_last]
    cases k with
    | zero => rw [U_zero]; exact zero_le_one
    | succ k => rw [U_succ F (by omega)]; exact (h01 _).1

lemma tail (F : Fin (n + 1) → ℝ) {j : ℕ} (hj : j ≤ n + 1) :
    ∑ k : Fin (n + 1), pr F k * (if j ≤ k then 1 else 0) = U F j := by
  simp only [pr]
  rw [Fin.sum_univ_eq_sum_range (fun k => (U F k - U F (k + 1)) * (if j ≤ k then (1 : ℝ) else 0)) (n + 1)]
  have : ∀ N, j ≤ N → ∑ k ∈ range N, (U F k - U F (k + 1)) * (if j ≤ k then (1 : ℝ) else 0) = U F j - U F N := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      rw [sub_self]; refine sum_eq_zero fun k hk => ?_
      rw [mem_range] at hk; simp [not_le.2 hk]
    | succ N hN ih => rw [sum_range_succ, ih]; simp [hN]
  rw [this _ hj, U_last, sub_zero]

lemma pr_sum (F : Fin (n + 1) → ℝ) : ∑ k, pr F k = 1 := by
  have := tail F (Nat.zero_le _); simpa [U_zero] using this

/-- Probability that the threshold exceeds `r`. -/
noncomputable def G (g : Fin (n + 1) → ℝ) (F : Fin (n + 1) → ℝ) (r : ℝ) : ℝ :=
  ∑ k, pr F k * (if r < g k then 1 else 0)

lemma G_mem {g F : Fin (n + 1) → ℝ} (h01 : ∀ i, 0 ≤ F i ∧ F i ≤ 1) (hF : ∀ i j, i ≤ j → F j ≤ F i) (r : ℝ) :
    0 ≤ G g F r ∧ G g F r ≤ 1 := by
  have h := pr_nonneg h01 hF
  constructor
  · exact sum_nonneg fun k _ => mul_nonneg (h k) (by split_ifs <;> norm_num)
  · rw [← pr_sum F]; exact sum_le_sum fun k _ => by split_ifs <;> simp [h k]

lemma cells {g : Fin (n + 1) → ℝ} (hg : ∀ i j, i < j → g i < g j) (r : ℝ) :
    (r < g 0 ∧ ∀ F, G g F r = 1) ∨ (g (Fin.last n) ≤ r ∧ ∀ F, G g F r = 0) ∨
      ∃ i : ℕ, ∃ h : i < n, g ⟨i, by omega⟩ ≤ r ∧ r < g ⟨i + 1, by omega⟩ ∧ ∀ F, G g F r = F ⟨i, by omega⟩ := by
  have mono : ∀ i j, i ≤ j → g i ≤ g j := fun i j h => by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hg i j h).le
  by_cases h0 : r < g 0
  · left; refine ⟨h0, fun F => ?_⟩
    rw [← pr_sum F]; refine sum_congr rfl fun k _ => ?_
    rw [if_pos (h0.trans_le (mono 0 k (Fin.zero_le k))), mul_one]
  right
  by_cases h1 : g (Fin.last n) ≤ r
  · left; refine ⟨h1, fun F => sum_eq_zero fun k _ => ?_⟩
    rw [if_neg (not_lt.2 ((mono k _ (Fin.le_last k)).trans h1)), mul_zero]
  right
  rw [not_lt] at h0; rw [not_le] at h1
  have ex : ∃ i, ∃ h : i < n + 1, r < g ⟨i, h⟩ := ⟨n, by omega, h1⟩
  classical
  have spec := Nat.find_spec ex
  have least := fun i => Nat.find_min ex (m := i)
  generalize Nat.find ex = j at spec least
  obtain ⟨hj, hlt⟩ := spec
  rcases j with _ | i
  · exact absurd hlt (not_lt.2 h0)
  have hin : i < n := by omega
  have hge : g ⟨i, by omega⟩ ≤ r := by
    by_contra hh; rw [not_le] at hh
    exact least i (by omega) ⟨by omega, hh⟩
  have hlt' : r < g ⟨i + 1, by omega⟩ := hlt
  refine ⟨i, hin, hge, hlt', fun F => ?_⟩
  rw [← U_succ F hin, ← tail F (j := i + 1) (by omega)]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  have : r < g k ↔ i + 1 ≤ (k : ℕ) := by
    constructor
    · intro h; by_contra hh
      exact absurd h (not_lt.2 ((mono k ⟨i, by omega⟩ (by rw [Fin.le_def]; simp; omega)).trans hge))
    · intro h; exact hlt'.trans_le (mono _ _ (by rw [Fin.le_def]; exact h))
  simp only [this]

end thresholds

lemma cc_ge_a {a b M N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M ∧ M ≤ 1) (hN : 0 ≤ N ∧ N ≤ 1) :
    a * M ≤ cc a b M N := by
  have h1 := min_le_right a b
  have h2 : (1 + min a b) * M * N ≤ (1 + b) * M * N := by
    have := mul_nonneg hM.1 hN.1; nlinarith
  unfold cc
  nlinarith [mul_nonneg hb (mul_nonneg hN.1 (sub_nonneg.2 hM.2)), mul_le_one₀ hM.2 hN.1 hN.2]

lemma cc_ge_b {a b M N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M ∧ M ≤ 1) (hN : 0 ≤ N ∧ N ≤ 1) :
    b * N ≤ cc a b M N := by
  have h1 := min_le_left a b
  have h2 : (1 + min a b) * M * N ≤ (1 + a) * M * N := by
    have := mul_nonneg hM.1 hN.1; nlinarith
  unfold cc
  nlinarith [mul_nonneg ha (mul_nonneg hM.1 (sub_nonneg.2 hN.2)), mul_le_one₀ hM.2 hN.1 hN.2]

lemma cc_eq_max (a b M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) : cc a b M N = max (cA a b M N) (cB a b M N) := by
  have h := mul_nonneg hM hN
  rcases le_total a b with hab | hab
  · rw [max_eq_right]
    · unfold cc cB; rw [min_eq_left hab]
    · unfold cA cB; nlinarith
  · rw [max_eq_left]
    · unfold cc cA; rw [min_eq_right hab]
    · unfold cA cB; nlinarith

/-- Replace an arbitrary first ratio by a grid ratio. -/
lemma side_a {n : ℕ} {B : Type} [Fintype B] {g : Fin (n + 1) → ℝ} (g0 : ∀ i, 0 < g i)
    (hg : ∀ i j, i < j → g i < g j) {p : B → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    {F : B → Fin (n + 1) → ℝ} (F01 : ∀ b i, 0 ≤ F b i ∧ F b i ≤ 1) {R τ : ℝ} (hR : 0 ≤ R)
    (hF : ∀ i k, ∑ b, p b * cc (1 / g i) (g k) (1 - F b i) (F b k) ≤ R)
    (h0 : g 0 ≤ τ) (h1 : 1 / g (Fin.last n) ≤ τ) {r : ℝ} (hr : 0 < r) :
    ∃ (i : Fin (n + 1)) (e : B → ℝ), ∑ b, p b * e b ≤ (R + 1) * τ ∧ ∀ b β N, 0 < β → 0 ≤ N → N ≤ 1 →
      cc (1 / r) β (1 - G g (F b) r) N ≤ cc (1 / g i) β (1 - F b i) N + e b := by
  have τ0 : 0 ≤ τ := (g0 0).le.trans h0
  have M01 : ∀ b i, 0 ≤ 1 - F b i ∧ 1 - F b i ≤ 1 := fun b i => ⟨by linarith [(F01 b i).2], by linarith [(F01 b i).1]⟩
  rcases cells hg r with ⟨h, hG⟩ | ⟨h, hG⟩ | ⟨i, hi, h, _, hG⟩
  · refine ⟨0, fun b => 1 - F b 0, ?_, ?_⟩
    · have a : ∑ b, p b * (1 / g 0 * (1 - F b 0)) ≤ R := by
        refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (p0 b)).trans (hF 0 0)
        exact cc_ge_a (one_div_nonneg.2 (g0 0).le) (g0 0).le (M01 b 0) (F01 b 0)
      have e : ∑ b, p b * (1 / g 0 * (1 - F b 0)) = 1 / g 0 * ∑ b, p b * (1 - F b 0) := by
        rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
      rw [e, one_div_mul_eq_div, div_le_iff₀ (g0 0)] at a
      nlinarith
    · intro b β N hβ hN hN'
      rw [hG]
      have m := M01 b 0
      rw [cc_eq_max _ _ (1 - F b 0) N m.1 hN]
      have a : 0 ≤ 1 / g 0 * ((1 - F b 0) * (1 - N)) :=
        mul_nonneg (one_div_nonneg.2 (g0 0).le) (mul_nonneg m.1 (sub_nonneg.2 hN'))
      have a' := mul_le_mul_of_nonneg_left hN' m.1
      refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
      unfold cc cB; simp only [sub_self, mul_zero, zero_mul, add_zero, sub_zero]
      nlinarith
  · refine ⟨Fin.last n, fun _ => τ, ?_, ?_⟩
    · rw [← sum_mul, p1]; nlinarith
    · intro b β N hβ hN hN'
      rw [hG, sub_zero]
      have m := M01 b (Fin.last n)
      have hrg : 1 / r ≤ 1 / g (Fin.last n) := one_div_le_one_div_of_le (g0 _) h
      rw [cc_eq_max _ _ _ N zero_le_one hN, cc_eq_max _ _ _ N m.1 hN]
      set a := 1 / g (Fin.last n)
      have a0 : 0 ≤ a := one_div_nonneg.2 (g0 _).le
      have f := F01 b (Fin.last n)
      have k1 : a * F b (Fin.last n) ≤ τ := by nlinarith [mul_le_mul_of_nonneg_left f.2 a0]
      have k2 := mul_nonneg f.1 hN
      have k3 := mul_nonneg hβ.le k2
      have k4 := mul_nonneg a0 k2
      have k5 := mul_le_mul_of_nonneg_right hrg (sub_nonneg.2 hN')
      refine max_le ?_ ?_
      · refine le_trans ?_ (add_le_add (le_max_left _ _) le_rfl)
        unfold cA; nlinarith
      · refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
        unfold cB; nlinarith
  · refine ⟨⟨i, by omega⟩, fun _ => 0, ?_, ?_⟩
    · simp only [mul_zero, sum_const_zero]; positivity
    · intro b β N hβ hN hN'
      rw [hG, add_zero]
      have m := M01 b ⟨i, by omega⟩
      have hrg : 1 / r ≤ 1 / g ⟨i, by omega⟩ := one_div_le_one_div_of_le (g0 _) h
      rw [cc_eq_max _ _ _ N m.1 hN, cc_eq_max _ _ _ N m.1 hN]
      have k1 := mul_le_mul_of_nonneg_right hrg m.1
      have k2 := mul_le_mul_of_nonneg_right k1 (sub_nonneg.2 hN')
      exact max_le_max (by unfold cA; linarith) (by unfold cB; nlinarith)

/-- Replace an arbitrary second ratio by a grid ratio. -/
lemma side_b {n : ℕ} {B : Type} [Fintype B] {g : Fin (n + 1) → ℝ} (g0 : ∀ i, 0 < g i)
    (hg : ∀ i j, i < j → g i < g j) {p : B → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    {F : B → Fin (n + 1) → ℝ} (F01 : ∀ b i, 0 ≤ F b i ∧ F b i ≤ 1) {R τ θ : ℝ} (hR : 0 ≤ R)
    (hF : ∀ i k, ∑ b, p b * cc (1 / g i) (g k) (1 - F b i) (F b k) ≤ R)
    (h0 : g 0 ≤ τ) (h1 : 1 / g (Fin.last n) ≤ τ) (hθ : 0 ≤ θ)
    (hstep : ∀ i : ℕ, ∀ h : i < n, g ⟨i + 1, by omega⟩ ≤ (1 + θ) * g ⟨i, by omega⟩) {β : ℝ} (hβ : 0 < β) :
    ∃ (k : Fin (n + 1)) (e : B → ℝ), ∑ b, p b * e b ≤ (R + 1) * τ + R * θ ∧ ∀ b a M, 0 < a → 0 ≤ M → M ≤ 1 →
      cc a β M (G g (F b) β) ≤ cc a (g k) M (F b k) + e b := by
  have τ0 : 0 ≤ τ := (g0 0).le.trans h0
  have M01 : ∀ b i, 0 ≤ 1 - F b i ∧ 1 - F b i ≤ 1 := fun b i => ⟨by linarith [(F01 b i).2], by linarith [(F01 b i).1]⟩
  have Rθ : 0 ≤ R * θ := mul_nonneg hR hθ
  have mass : ∀ k, g k * ∑ b, p b * F b k ≤ R := by
    intro k
    refine le_trans (le_of_eq ?_) ((sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (cc_ge_b (one_div_nonneg.2 (g0 k).le) (g0 k).le (M01 b k) (F01 b k)) (p0 b)).trans (hF k k))
    rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
  rcases cells hg β with ⟨h, hG⟩ | ⟨h, hG⟩ | ⟨i, hi, h, h', hG⟩
  · refine ⟨0, fun _ => τ, ?_, ?_⟩
    · rw [← sum_mul, p1]; nlinarith
    · intro b a M ha hM hM'
      rw [hG]
      have f := F01 b 0
      rw [cc_eq_max _ _ M _ hM zero_le_one, cc_eq_max _ _ M _ hM f.1]
      have k1 : g 0 * (1 - F b 0) ≤ τ := by nlinarith [mul_le_mul_of_nonneg_left (M01 b 0).2 (g0 0).le]
      have k2 := mul_nonneg hM (M01 b 0).1
      have k3 := mul_nonneg (g0 0).le k2
      have k4 := mul_nonneg ha.le k2
      have k5 := mul_le_mul_of_nonneg_right h.le (sub_nonneg.2 hM')
      refine max_le ?_ ?_
      · refine le_trans ?_ (add_le_add (le_max_left _ _) le_rfl)
        unfold cA; nlinarith
      · refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
        unfold cB; nlinarith
  · refine ⟨Fin.last n, fun b => F b (Fin.last n), ?_, ?_⟩
    · have a := mass (Fin.last n)
      have s0 : 0 ≤ ∑ b, p b * F b (Fin.last n) := sum_nonneg fun b _ => mul_nonneg (p0 b) (F01 b _).1
      have gl := g0 (Fin.last n)
      rw [div_le_iff₀ gl] at h1
      have : ∑ b, p b * F b (Fin.last n) ≤ R * τ := by
        calc _ ≤ (τ * g (Fin.last n)) * ∑ b, p b * F b (Fin.last n) := le_mul_of_one_le_left s0 h1
          _ = τ * (g (Fin.last n) * ∑ b, p b * F b (Fin.last n)) := by ring
          _ ≤ τ * R := mul_le_mul_of_nonneg_left a τ0
          _ = _ := by ring
      linarith
    · intro b a M ha hM hM'
      rw [hG]
      have f := F01 b (Fin.last n)
      rw [cc_eq_max _ _ M _ hM f.1]
      have k1 := mul_nonneg (g0 (Fin.last n)).le (mul_nonneg f.1 (sub_nonneg.2 hM'))
      have k2 := mul_le_mul_of_nonneg_right hM' f.1
      refine le_trans ?_ (add_le_add (le_max_left _ _) le_rfl)
      unfold cc cA; simp only [mul_zero, add_zero, sub_zero]
      nlinarith
  · refine ⟨⟨i, by omega⟩, fun b => θ * (g ⟨i, by omega⟩ * F b ⟨i, by omega⟩), ?_, ?_⟩
    · have a := mul_le_mul_of_nonneg_left (mass ⟨i, by omega⟩) hθ
      have e : ∑ b, p b * (θ * (g ⟨i, by omega⟩ * F b ⟨i, by omega⟩)) =
          θ * (g ⟨i, by omega⟩ * ∑ b, p b * F b ⟨i, by omega⟩) := by
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun b _ => by ring
      rw [e]; have : 0 ≤ (R + 1) * τ := by positivity
      linarith
    · intro b a M ha hM hM'
      rw [hG]
      have f := F01 b ⟨i, by omega⟩
      have hs := h'.le.trans (hstep i hi)
      have gi := g0 ⟨i, by omega⟩
      set γ := g ⟨i, by omega⟩
      set N := F b ⟨i, by omega⟩
      rw [cc_eq_max _ _ M _ hM f.1, cc_eq_max _ _ M _ hM f.1]
      have k1 := mul_le_mul_of_nonneg_right hs f.1
      have k2 := mul_le_mul_of_nonneg_right k1 (sub_nonneg.2 hM')
      have k3 := mul_nonneg hθ (mul_nonneg gi.le (mul_nonneg f.1 hM))
      refine max_le ?_ ?_
      · refine le_trans ?_ (add_le_add (le_max_left _ _) le_rfl)
        unfold cA; nlinarith
      · refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
        unfold cB; nlinarith

/-- The curve inequality at all positive real ratios. -/
theorem all_ratios {n : ℕ} {B : Type} [Fintype B] {g : Fin (n + 1) → ℝ} (g0 : ∀ i, 0 < g i)
    (hg : ∀ i j, i < j → g i < g j) {p : B → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    {F : B → Fin (n + 1) → ℝ} (F01 : ∀ b i, 0 ≤ F b i ∧ F b i ≤ 1) (Fm : ∀ b i j, i ≤ j → F b j ≤ F b i)
    {R τ θ : ℝ} (hR : 0 ≤ R)
    (hF : ∀ i k, ∑ b, p b * cc (1 / g i) (g k) (1 - F b i) (F b k) ≤ R)
    (h0 : g 0 ≤ τ) (h1 : 1 / g (Fin.last n) ≤ τ) (hθ : 0 ≤ θ)
    (hstep : ∀ i : ℕ, ∀ h : i < n, g ⟨i + 1, by omega⟩ ≤ (1 + θ) * g ⟨i, by omega⟩) {r β : ℝ} (hr : 0 < r)
    (hβ : 0 < β) :
    ∑ b, p b * cc (1 / r) β (1 - G g (F b) r) (G g (F b) β) ≤ R + (2 * (R + 1) * τ + R * θ) := by
  obtain ⟨i, e, he, hi⟩ := side_a g0 hg p0 p1 F01 hR hF h0 h1 hr
  obtain ⟨k, e', he', hk⟩ := side_b g0 hg p0 p1 F01 hR hF h0 h1 hθ hstep hβ
  have pt : ∀ b, cc (1 / r) β (1 - G g (F b) r) (G g (F b) β) ≤
      cc (1 / g i) (g k) (1 - F b i) (F b k) + e' b + e b := fun b => by
    have a := G_mem (g := g) (F01 b) (Fm b) β
    refine (hi b β _ hβ a.1 a.2).trans (add_le_add (hk b _ _ (one_div_pos.2 (g0 i)) ?_ ?_) le_rfl)
    · linarith [(F01 b i).2]
    · linarith [(F01 b i).1]
  refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (pt b) (p0 b)).trans ?_
  simp only [mul_add, sum_add_distrib]
  linarith [hF i k]

/-! ### The lower-bound certificate -/

/-- The seven cost ratios. -/
def gq : Fin 7 → PR
  | 0 => ⟨2/3, by norm_num⟩ | 1 => ⟨5/7, by norm_num⟩ | 2 => ⟨4/5, by norm_num⟩ | 3 => ⟨1, by norm_num⟩
  | 4 => ⟨5/4, by norm_num⟩ | 5 => ⟨7/5, by norm_num⟩ | 6 => ⟨3/2, by norm_num⟩

/-- The certificate weights. -/
noncomputable def wt (i k : Fin 7) : ℝ :=
  match i, k with
    | 0, 0 => 127/800
    | 0, 1 => 49/800
    | 0, 2 => 31/800
    | 0, 3 => 37/800
    | 1, 1 => 7/200
    | 1, 2 => 7/200
    | 1, 3 => 7/200
    | 1, 4 => 1/50
    | 2, 2 => 13/800
    | 2, 3 => 43/800
    | 2, 5 => 1/50
    | 3, 4 => 43/800
    | 3, 5 => 7/200
    | 3, 6 => 37/800
    | 4, 4 => 13/800
    | 4, 5 => 7/200
    | 4, 6 => 31/800
    | 5, 5 => 7/200
    | 5, 6 => 49/800
    | 6, 6 => 127/800
    | _, _ => 0

lemma wt_nonneg (i k : Fin 7) : 0 ≤ wt i k := by
  fin_cases i <;> fin_cases k <;> norm_num [wt]

lemma wt_sum : ∑ i, ∑ k, wt i k = 1 := by
  simp only [Fin.sum_univ_seven, wt]; norm_num

/-- The lower-bound certificate: an exact sum of squares plus one nonnegative product. -/
theorem certificate (F : Fin 7 → ℝ) (h3 : F 3 ≤ F 2) (h4 : F 4 ≤ F 3) :
    197 / 125 ≤ ∑ i, ∑ k, wt i k * cc (1 / rv (gq i)) (rv (gq k)) (1 - F i) (F k) := by
  have g0 : rv (gq 0) = 2 / 3 := by norm_num [rv, gq]
  have g1 : rv (gq 1) = 5 / 7 := by norm_num [rv, gq]
  have g2 : rv (gq 2) = 4 / 5 := by norm_num [rv, gq]
  have g3 : rv (gq 3) = 1 := by norm_num [rv, gq]
  have g4 : rv (gq 4) = 5 / 4 := by norm_num [rv, gq]
  have g5 : rv (gq 5) = 7 / 5 := by norm_num [rv, gq]
  have g6 : rv (gq 6) = 3 / 2 := by norm_num [rv, gq]
  have key : ∑ i, ∑ k, wt i k * cc (1 / rv (gq i)) (rv (gq k)) (1 - F i) (F k) = 197 / 125 +
      9 / 200 * ((F 2 - F 3) * (F 3 - F 4)) +
      ((6607/12000) * ((1) * (1 - F 0) + (5819/13214) * (F 0 - F 1) + (1282/6607) * (F 1 - F 2) + (67/6607) * (F 2 - F 3) + (-1553/6607) * (F 3 - F 4) + (-4801/13214) * (F 4 - F 5) + (-3191/6607) * (F 5 - F 6) + (-4272/6607) * F 6) ^ 2 +
      (233783/2537088) * ((1) * (F 0 - F 1) + (4360358/5844575) * (F 1 - F 2) + (14892058/29222875) * (F 2 - F 3) + (5599798/29222875) * (F 3 - F 4) + (-6934727/29222875) * (F 4 - F 5) + (-18626222/29222875) * (F 5 - F 6) + (-34614212/29222875) * F 6) ^ 2 +
      (96548079/4675660000) * ((1) * (F 1 - F 2) + (337819711/321826930) * (F 2 - F 3) + (747165623/965480790) * (F 3 - F 4) + (516463973/965480790) * (F 4 - F 5) + (-679989397/965480790) * (F 5 - F 6) + (-2316126137/965480790) * F 6) ^ 2 +
      (13974526827/2574615440000) * ((1) * (F 2 - F 3) + (13405486417/13974526827) * (F 3 - F 4) + (14466459337/13974526827) * (F 4 - F 5) + (22037263117/13974526827) * (F 5 - F 6) + (-46826804123/13974526827) * F 6) ^ 2 +
      (700078019/698726341350) * ((1) * (F 3 - F 4) + (11438043047/11201248304) * (F 4 - F 5) + (13530559283/11201248304) * (F 5 - F 6) + (-7818786359/5600624152) * F 6) ^ 2 +
      (90817531953/44804993216000) * ((1) * (F 4 - F 5) + (43646710359/30272510651) * (F 5 - F 6) + (-74255688890/90817531953) * F 6) ^ 2 +
      (13754039064/3784063831375) * ((1) * (F 5 - F 6) + (-2965611217/9169359376) * F 6) ^ 2 +
      (5260387999/687701953200) * ((1) * F 6) ^ 2) := by
    simp only [Fin.sum_univ_seven, wt, zero_mul, add_zero, zero_add, g0, g1, g2, g3, g4, g5, g6, cc]
    norm_num [min_def]
    ring
  rw [key]
  have := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4)
  have sq : (0 : ℝ) ≤ (6607/12000) * ((1) * (1 - F 0) + (5819/13214) * (F 0 - F 1) + (1282/6607) * (F 1 - F 2) + (67/6607) * (F 2 - F 3) + (-1553/6607) * (F 3 - F 4) + (-4801/13214) * (F 4 - F 5) + (-3191/6607) * (F 5 - F 6) + (-4272/6607) * F 6) ^ 2 +
      (233783/2537088) * ((1) * (F 0 - F 1) + (4360358/5844575) * (F 1 - F 2) + (14892058/29222875) * (F 2 - F 3) + (5599798/29222875) * (F 3 - F 4) + (-6934727/29222875) * (F 4 - F 5) + (-18626222/29222875) * (F 5 - F 6) + (-34614212/29222875) * F 6) ^ 2 +
      (96548079/4675660000) * ((1) * (F 1 - F 2) + (337819711/321826930) * (F 2 - F 3) + (747165623/965480790) * (F 3 - F 4) + (516463973/965480790) * (F 4 - F 5) + (-679989397/965480790) * (F 5 - F 6) + (-2316126137/965480790) * F 6) ^ 2 +
      (13974526827/2574615440000) * ((1) * (F 2 - F 3) + (13405486417/13974526827) * (F 3 - F 4) + (14466459337/13974526827) * (F 4 - F 5) + (22037263117/13974526827) * (F 5 - F 6) + (-46826804123/13974526827) * F 6) ^ 2 +
      (700078019/698726341350) * ((1) * (F 3 - F 4) + (11438043047/11201248304) * (F 4 - F 5) + (13530559283/11201248304) * (F 5 - F 6) + (-7818786359/5600624152) * F 6) ^ 2 +
      (90817531953/44804993216000) * ((1) * (F 4 - F 5) + (43646710359/30272510651) * (F 5 - F 6) + (-74255688890/90817531953) * F 6) ^ 2 +
      (13754039064/3784063831375) * ((1) * (F 5 - F 6) + (-2965611217/9169359376) * F 6) ^ 2 +
      (5260387999/687701953200) * ((1) * F 6) ^ 2 := by positivity
  linarith

/-! ### From mechanisms to rules on rational reports -/

lemma opt_le {m : ℕ} (x y : Report m) (S : Finset (Fin m)) : opt x y ≤ makespan x y S :=
  inf'_le _ (mem_univ S)
lemma exists_opt {m : ℕ} (x y : Report m) : ∃ S, opt x y = makespan x y S := by
  obtain ⟨S, _, h⟩ := exists_mem_eq_inf' (univ_nonempty (α := Finset (Fin m))) (makespan x y)
  exact ⟨S, h⟩
lemma load_nonneg {m : ℕ} (x : Report m) (S : Finset (Fin m)) : 0 ≤ load x S := sum_nonneg fun i _ => (x i).2.le
lemma makespan_nonneg {m : ℕ} (x y : Report m) (S : Finset (Fin m)) : 0 ≤ makespan x y S :=
  (load_nonneg x S).trans (le_max_left _ _)

noncomputable def toCost (r : PR) : Cost := ⟨rv r, rv_pos r⟩
noncomputable def Mechanism.toRule {m : ℕ} (M : Mechanism m) : Rule m where
  a x y := M.alloc (fun j => toCost (x j)) (fun j => toCost (y j))
  p x y := M.pay₁ (fun j => toCost (x j)) (fun j => toCost (y j))
  q x y := M.pay₂ (fun j => toCost (x j)) (fun j => toCost (y j))
  ic₁ x x' y := M.truthful₁ (fun j => toCost (x j)) (fun j => toCost (x' j)) (fun j => toCost (y j))
  ic₂ x y y' := M.truthful₂ (fun j => toCost (x j)) (fun j => toCost (y j)) (fun j => toCost (y' j))

lemma ratio_nonneg {R : ℝ} (H : ∀ m, Achieves m R) : 0 ≤ R := by
  obtain ⟨Ω, _, μ, _, M, h⟩ := H 1
  let x : Report 1 := fun _ => ⟨1, one_pos⟩
  have h1 : 0 ≤ R * opt x x := (integral_nonneg fun ω => makespan_nonneg _ _ _).trans (h.bound x x)
  have h2 : 0 < opt x x := by
    obtain ⟨S, hS⟩ := exists_opt x x
    rw [hS]
    by_cases hx : (0 : Fin 1) ∈ S
    · refine lt_of_lt_of_le ?_ (le_max_left _ _)
      exact sum_pos (fun i _ => (x i).2) ⟨0, hx⟩
    · refine lt_of_lt_of_le ?_ (le_max_right _ _)
      exact sum_pos (fun i _ => (x i).2) ⟨0, by simpa using hx⟩
  exact nonneg_of_mul_nonneg_left h1 h2

lemma laws_of_achieves {R : ℝ} (H : ∀ m, Achieves m R) : Laws R := by
  have hR := ratio_nonneg H
  intro m
  obtain ⟨Ω, i1, μ, i2, M, h⟩ := H m
  exact ⟨Ω, i1, μ, i2, fun ω => (M ω).toRule, fun x y S => h.meas _ _ S,
    fun x y S => (h.bound _ _).trans (mul_le_mul_of_nonneg_left (opt_le _ _ S) hR)⟩

/-- The lower bound. -/
theorem lower_bound {R : ℝ} (H : ∀ m, Achieves m R) : 197 / 125 ≤ R := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨B, _, p, F, p0, p1, F01, Fm, hF⟩ := curve_of_laws gq (ratio_nonneg H) (laws_of_achieves H) hε
  have m1 : rv (gq 2) ≤ rv (gq 3) := by norm_num [rv, gq]
  have m2 : rv (gq 3) ≤ rv (gq 4) := by norm_num [rv, gq]
  calc (197 / 125 : ℝ) = ∑ b, p b * (197 / 125) := by rw [← sum_mul, p1, one_mul]
    _ ≤ ∑ b, p b * ∑ i, ∑ k, wt i k * cc (1 / rv (gq i)) (rv (gq k)) (1 - F b i) (F b k) :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (certificate (F b) (Fm b _ _ m1) (Fm b _ _ m2)) (p0 b)
    _ = ∑ i, ∑ k, wt i k * ∑ b, p b * cc (1 / rv (gq i)) (rv (gq k)) (1 - F b i) (F b k) := by
        simp only [mul_sum]
        rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun k _ => sum_congr rfl fun b _ => by ring
    _ ≤ ∑ i, ∑ k, wt i k * (R + ε) :=
        sum_le_sum fun i _ => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hF i k) (wt_nonneg i k)
    _ = R + ε := by simp only [← sum_mul, wt_sum, one_mul]

/-! ### Threshold mechanisms -/

/-- Give job `j` to machine one when `x j < z j * y j`, with critical prices. -/
noncomputable def threshold {m : ℕ} (z : Fin m → Cost) : Mechanism m where
  alloc x y := univ.filter fun j => (x j : ℝ) < z j * y j
  pay₁ x y := ∑ j ∈ univ.filter fun j => (x j : ℝ) < z j * y j, (z j : ℝ) * y j
  pay₂ x y := ∑ j ∈ (univ.filter fun j => (x j : ℝ) < z j * y j)ᶜ, (x j : ℝ) / z j
  truthful₁ x x' y := by
    unfold load
    rw [← sum_sub_distrib, ← sum_sub_distrib, sum_filter, sum_filter]
    refine sum_le_sum fun j _ => ?_
    split_ifs <;> linarith
  truthful₂ x y y' := by
    unfold load
    rw [← sum_sub_distrib, ← sum_sub_distrib, compl_filter, compl_filter, sum_filter, sum_filter]
    refine sum_le_sum fun j _ => ?_
    have h : ∀ t : ℝ, t ≤ (x j : ℝ) / z j ↔ ¬ ((x j : ℝ) < z j * t) := fun t => by
      rw [le_div_iff₀ (z j).2, not_lt, mul_comm]
    have h1 := h (y j); have h2 := h (y' j)
    split_ifs with a b b
    · exact le_rfl
    · have := h1.2 b; linarith
    · have := lt_of_not_ge (h1.not.2 (not_not.2 b)); linarith
    · exact le_rfl

lemma threshold_scaleFree {m : ℕ} (z : Fin m → Cost) : (threshold z).IsScaleFree := by
  intro c x y
  ext j
  simp only [threshold, mem_filter, mem_univ, true_and]
  show c.1 * (x j).1 < (z j : ℝ) * (c.1 * (y j).1) ↔ _
  rw [show (z j : ℝ) * (c.1 * (y j).1) = c.1 * (z j * (y j).1) by ring]
  exact mul_lt_mul_iff_right₀ c.2

/-- A finitely supported law. -/
lemma finite_law {T : Type} [Fintype T] (p : T → ℝ) (p0 : ∀ t, 0 ≤ p t) (p1 : ∑ t, p t = 1) :
    ∃ (_ : MeasurableSpace T) (μ : Measure T) (_ : IsProbabilityMeasure μ), (∀ s : Set T, MeasurableSet s) ∧
      ∀ f : T → ℝ, ∫ t, f t ∂μ = ∑ t, p t * f t := by
  classical
  letI : MeasurableSpace T := ⊤
  haveI : MeasurableSingletonClass T := ⟨fun _ => trivial⟩
  let P : PMF T := PMF.ofFintype (fun t => ENNReal.ofReal (p t)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => p0 t, p1, ENNReal.ofReal_one])
  refine ⟨⊤, P.toMeasure, inferInstance, fun _ => trivial, fun f => ?_⟩
  rw [PMF.integral_eq_sum]
  refine sum_congr rfl fun t _ => ?_
  simp [P, ENNReal.toReal_ofReal (p0 t)]

/-! ### Independent thresholds -/

section product
variable {m n : ℕ} (π : Fin (n + 1) → ℝ)

lemma prod_expect (h : Fin m → Fin (n + 1) → ℝ) :
    ∑ κ : Fin m → Fin (n + 1), (∏ j, π (κ j)) * ∏ j, h j (κ j) = ∏ j, ∑ k, π k * h j k := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun κ _ => prod_mul_distrib.symm

variable (h1 : ∑ k, π k = 1)
include h1

lemma expect_one : ∑ κ : Fin m → Fin (n + 1), ∏ j, π (κ j) = 1 := by
  have := prod_expect π (m := m) fun _ _ => 1
  simpa [h1] using this

lemma expect_single (i : Fin m) (φ : Fin (n + 1) → ℝ) :
    ∑ κ : Fin m → Fin (n + 1), (∏ j, π (κ j)) * φ (κ i) = ∑ k, π k * φ k := by
  classical
  have := prod_expect π (m := m) fun j k => if j = i then φ k else 1
  rw [prod_eq_single i (fun j _ hj => by simp [hj, h1]) (by simp)] at this
  simp only [if_true] at this
  rw [← this]; refine sum_congr rfl fun κ _ => ?_
  have e : ∏ j, (if j = i then φ (κ j) else 1) = φ (κ i) := by
    rw [prod_eq_single i (fun j _ hj => if_neg hj) (by simp), if_pos rfl]
  rw [e]

lemma expect_pair {i k : Fin m} (hik : i ≠ k) (φ ψ : Fin (n + 1) → ℝ) :
    ∑ κ : Fin m → Fin (n + 1), (∏ j, π (κ j)) * (φ (κ i) * ψ (κ k)) = (∑ l, π l * φ l) * ∑ l, π l * ψ l := by
  classical
  have := prod_expect π (m := m) fun j l => if j = i then φ l else if j = k then ψ l else 1
  rw [prod_eq_mul i k hik (fun j _ hj => by simp [hj.1, hj.2, h1]) (by simp) (by simp)] at this
  simp only [if_true, if_neg hik.symm] at this
  rw [← this]; refine sum_congr rfl fun κ _ => ?_
  have e : ∏ j, (if j = i then φ (κ j) else if j = k then ψ (κ j) else 1) = φ (κ i) * ψ (κ k) := by
    rw [prod_eq_mul i k hik (fun j _ hj => by rw [if_neg hj.1, if_neg hj.2]) (by simp) (by simp),
      if_pos rfl, if_neg hik.symm, if_pos rfl]
  rw [e]

lemma expect_cc {i k : Fin m} (hik : i ≠ k) (φ ψ : Fin (n + 1) → ℝ) (a b : ℝ) :
    ∑ κ : Fin m → Fin (n + 1), (∏ j, π (κ j)) * cc a b (1 - φ (κ i)) (ψ (κ k)) =
      cc a b (1 - ∑ l, π l * φ l) (∑ l, π l * ψ l) := by
  have e : ∀ κ : Fin m → Fin (n + 1), (∏ j, π (κ j)) * cc a b (1 - φ (κ i)) (ψ (κ k)) =
      (1 + a) * (∏ j, π (κ j)) - a * ((∏ j, π (κ j)) * φ (κ i)) + (b - (1 + min a b)) * ((∏ j, π (κ j)) * ψ (κ k)) +
        (1 + min a b) * ((∏ j, π (κ j)) * (φ (κ i) * ψ (κ k))) := fun κ => by unfold cc; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [expect_one π h1, expect_single π h1, expect_single π h1, expect_pair π h1 hik]
  unfold cc; ring

end product

/-! ### Makespan of a threshold rule -/

lemma makespan_pair {m : ℕ} (x y : Report m) (S T : Finset (Fin m)) (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (t : Fin m → ℝ) (ht : ∀ j, t j = if j ∈ T then 1 else 0) :
    makespan x y T ≤ ∑ i ∈ S, ∑ k ∈ Sᶜ, makespan x y S * ((x i : ℝ) * y k / (load x S * load y Sᶜ)) *
      cc ((y i : ℝ) / x i) ((x k : ℝ) / y k) (1 - t i) (t k) := by
  classical
  have α0 : 0 < load x S := sum_pos (fun i _ => (x i).2) hS
  have β0 : 0 < load y Sᶜ := sum_pos (fun i _ => (y i).2) hS'
  set α := load x S with hα
  set β := load y Sᶜ with hβ
  set u := makespan x y S with hu
  have hαu : α ≤ u := le_max_left _ _
  have hβu : β ≤ u := le_max_right _ _
  have t0 : ∀ j, 0 ≤ t j := fun j => by rw [ht]; split_ifs <;> norm_num
  have t1 : ∀ j, t j ≤ 1 := fun j => by rw [ht]; split_ifs <;> norm_num
  have w0 : ∀ i k, 0 ≤ u * ((x i : ℝ) * y k / (α * β)) := fun i k =>
    mul_nonneg (α0.le.trans hαu) (div_nonneg (mul_nonneg (x i).2.le (y k).2.le) (mul_pos α0 β0).le)
  -- a double sum splits into the two marginal sums
  have split : ∀ (A C : Fin m → ℝ), (∀ i, 0 ≤ A i) → (∀ k, 0 ≤ C k) →
      ∑ i ∈ S, (x i : ℝ) * A i + ∑ k ∈ Sᶜ, (y k : ℝ) * C k ≤
        ∑ i ∈ S, ∑ k ∈ Sᶜ, u * ((x i : ℝ) * y k / (α * β)) * (A i + C k) := by
    intro A C hA hC
    have e : ∑ i ∈ S, ∑ k ∈ Sᶜ, u * ((x i : ℝ) * y k / (α * β)) * (A i + C k) =
        u / α * ∑ i ∈ S, (x i : ℝ) * A i + u / β * ∑ k ∈ Sᶜ, (y k : ℝ) * C k := by
      have e1 : ∀ i ∈ S, ∑ k ∈ Sᶜ, u * ((x i : ℝ) * y k / (α * β)) * (A i + C k) =
          u / α * ((x i : ℝ) * A i) + (x i : ℝ) * (u / (α * β) * ∑ k ∈ Sᶜ, (y k : ℝ) * C k) := by
        intro i _
        have : ∀ k ∈ Sᶜ, u * ((x i : ℝ) * y k / (α * β)) * (A i + C k) =
            (u / (α * β) * ((x i : ℝ) * A i)) * y k + (x i : ℝ) * (u / (α * β)) * ((y k : ℝ) * C k) :=
          fun k _ => by ring
        rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum]
        have : ∑ k ∈ Sᶜ, (y k : ℝ) = β := rfl
        rw [this]; field_simp
      rw [sum_congr rfl e1, sum_add_distrib, ← mul_sum, ← sum_mul]
      have : ∑ i ∈ S, (x i : ℝ) = α := rfl
      rw [this]; field_simp
    rw [e]
    have a1 : 0 ≤ ∑ i ∈ S, (x i : ℝ) * A i := sum_nonneg fun i _ => mul_nonneg (x i).2.le (hA i)
    have a2 : 0 ≤ ∑ k ∈ Sᶜ, (y k : ℝ) * C k := sum_nonneg fun k _ => mul_nonneg (y k).2.le (hC k)
    exact add_le_add (le_mul_of_one_le_left a1 ((one_le_div α0).2 hαu))
      (le_mul_of_one_le_left a2 ((one_le_div β0).2 hβu))
  have r1 : ∀ i, 0 ≤ (y i : ℝ) / x i := fun i => div_nonneg (y i).2.le (x i).2.le
  have r2 : ∀ i, 0 ≤ (x i : ℝ) / y i := fun i => div_nonneg (x i).2.le (y i).2.le
  have loads : load x T = ∑ i ∈ S, (x i : ℝ) * t i + ∑ k ∈ Sᶜ, (y k : ℝ) * ((x k : ℝ) / y k * t k) ∧
      load y Tᶜ = ∑ i ∈ S, (x i : ℝ) * ((y i : ℝ) / x i * (1 - t i)) + ∑ k ∈ Sᶜ, (y k : ℝ) * (1 - t k) := by
    have h1 : load x T = ∑ j, (x j : ℝ) * t j := by
      simp only [ht, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]; rfl
    have h2 : load y Tᶜ = ∑ j, (y j : ℝ) * (1 - t j) := by
      have : ∀ j, (y j : ℝ) * (1 - t j) = if j ∈ Tᶜ then (y j : ℝ) else 0 := fun j => by
        rw [ht]; by_cases h : j ∈ T <;> simp [h]
      simp only [this, sum_ite_mem, univ_inter]; rfl
    constructor
    · rw [h1, ← sum_add_sum_compl S]; congr 1
      refine sum_congr rfl fun k _ => ?_
      have := (y k).2.ne'; field_simp
    · rw [h2, ← sum_add_sum_compl S]; congr 1
      refine sum_congr rfl fun k _ => ?_
      have := (x k).2.ne'; field_simp
  unfold makespan
  rw [loads.1, loads.2]
  refine max_le ?_ ?_
  · refine (split (fun i => t i) (fun k => (x k : ℝ) / y k * t k) t0 fun k => mul_nonneg (r2 k) (t0 k)).trans ?_
    refine sum_le_sum fun i _ => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (w0 i k)
    have a := min_le_left ((y i : ℝ) / x i) ((x k : ℝ) / y k)
    have b := min_le_right ((y i : ℝ) / x i) ((x k : ℝ) / y k)
    have c := r1 i
    simp only [ht]; unfold cc; split_ifs <;> nlinarith
  · refine (split (fun i => (y i : ℝ) / x i * (1 - t i)) (fun k => 1 - t k)
      (fun i => mul_nonneg (r1 i) (sub_nonneg.2 (t1 i))) fun k => sub_nonneg.2 (t1 k)).trans ?_
    refine sum_le_sum fun i _ => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (w0 i k)
    have a := min_le_left ((y i : ℝ) / x i) ((x k : ℝ) / y k)
    have b := min_le_right ((y i : ℝ) / x i) ((x k : ℝ) / y k)
    have c := r2 k
    simp only [ht]; unfold cc; split_ifs <;> nlinarith

/-! ### The main theorem -/

lemma exists_grid {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) : ∃ (n : ℕ) (g : Fin (n + 1) → PR),
    (∀ i j, i < j → rv (g i) < rv (g j)) ∧ rv (g 0) ≤ τ ∧ 1 / rv (g (Fin.last n)) ≤ τ ∧
    ∀ i : ℕ, ∀ h : i < n, rv (g ⟨i + 1, by omega⟩) ≤ (1 + θ) * rv (g ⟨i, by omega⟩) := by
  obtain ⟨t, ht0, ht⟩ := rv_between le_rfl hθ
  have t0 := t.2
  let q : ℚ := 1 + t.1
  have q0 : (0 : ℚ) < q := by simp only [q]; linarith
  have qr : ((q : ℚ) : ℝ) = 1 + rv t := by simp [q, rv]
  have q1 : (1 : ℝ) < q := by rw [qr]; linarith
  have qp : (0 : ℝ) < q := by linarith
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (1 / τ) q1
  have hK' : 1 / (q : ℝ) ^ K ≤ τ := by
    rw [div_le_iff₀ (by positivity)]; rw [div_lt_iff₀ hτ] at hK; linarith
  let g : Fin (2 * K + 1) → PR := fun k => ⟨q ^ (k : ℕ) / q ^ K, by positivity⟩
  have gv : ∀ k, rv (g k) = (q : ℝ) ^ (k : ℕ) / (q : ℝ) ^ K := fun k => by simp [rv, g]
  refine ⟨2 * K, g, fun i j h => ?_, ?_, ?_, fun i h => ?_⟩
  · rw [gv, gv]; exact div_lt_div_of_pos_right (pow_lt_pow_right₀ q1 h) (by positivity)
  · rw [gv]; simpa using hK'
  · rw [gv]
    have : (q : ℝ) ^ ((Fin.last (2 * K) : Fin (2 * K + 1)) : ℕ) / (q : ℝ) ^ K = (q : ℝ) ^ K := by
      rw [Fin.val_last, two_mul, pow_add]; field_simp
    rw [this]; exact hK'
  · rw [gv, gv]
    simp only
    rw [pow_succ, mul_comm, mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [qr]; linarith

lemma makespan_univ {m : ℕ} (x y : Report m) (T : Finset (Fin m)) (t : Fin m → ℝ)
    (ht : ∀ j, t j = if j ∈ T then 1 else 0) :
    makespan x y T ≤ ∑ i, (x i : ℝ) * (1 + (y i : ℝ) / x i * (1 - t i)) := by
  classical
  refine max_le ?_ ?_
  · calc load x T ≤ load x univ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (x i).2.le
      _ ≤ _ := sum_le_sum fun i _ => by
        have : 0 ≤ (y i : ℝ) / x i := div_nonneg (y i).2.le (x i).2.le
        have h : 0 ≤ (y i : ℝ) / x i * (1 - t i) := by
          refine mul_nonneg this ?_; rw [ht]; split_ifs <;> norm_num
        exact le_mul_of_one_le_right (x i).2.le (by linarith)
  · calc load y Tᶜ ≤ ∑ i, (if i ∈ Tᶜ then (y i : ℝ) else 0) := by
          simp only [sum_ite_mem, univ_inter]; exact le_rfl
      _ ≤ _ := sum_le_sum fun i _ => by
        have h1 := (x i).2; have h2 := (y i).2
        have e : (x i : ℝ) * (1 + (y i : ℝ) / x i * (1 - t i)) = x i + y i * (1 - t i) := by field_simp
        rw [e, ht]; by_cases h : i ∈ T
        · simp [h]; exact h1.le
        · simp [h]; exact h1.le

lemma makespan_empty {m : ℕ} (x y : Report m) (T : Finset (Fin m)) (t : Fin m → ℝ)
    (ht : ∀ j, t j = if j ∈ T then 1 else 0) :
    makespan x y T ≤ ∑ i, (y i : ℝ) * (1 + (x i : ℝ) / y i * t i) := by
  classical
  refine max_le ?_ ?_
  · calc load x T ≤ ∑ i, (if i ∈ T then (x i : ℝ) else 0) := by
          simp only [sum_ite_mem, univ_inter]; exact le_rfl
      _ ≤ _ := sum_le_sum fun i _ => by
        have h1 := (x i).2; have h2 := (y i).2
        have e : (y i : ℝ) * (1 + (x i : ℝ) / y i * t i) = y i + x i * t i := by field_simp
        rw [e, ht]; by_cases h : i ∈ T
        · simp [h]; exact h2.le
        · simp [h]; exact h2.le
  · calc load y Tᶜ ≤ load y univ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (y i).2.le
      _ ≤ _ := sum_le_sum fun i _ => by
        have : 0 ≤ (x i : ℝ) / y i := div_nonneg (x i).2.le (y i).2.le
        have h : 0 ≤ (x i : ℝ) / y i * t i := by
          refine mul_nonneg this ?_; rw [ht]; split_ifs <;> norm_num
        exact le_mul_of_one_le_right (y i).2.le (by linarith)

/-- A law on curves that satisfies the inequality at all ratios gives a scale-free mechanism. -/
theorem mechanism_of_curves {n : ℕ} {B : Type} [Fintype B] {g : Fin (n + 1) → PR}
    (hg : ∀ i j, i < j → rv (g i) < rv (g j)) {p : B → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    {F : B → Fin (n + 1) → ℝ} (F01 : ∀ b i, 0 ≤ F b i ∧ F b i ≤ 1) (Fm : ∀ b i j, i ≤ j → F b j ≤ F b i)
    {R : ℝ} (hF : ∀ r β : ℝ, 0 < r → 0 < β →
      ∑ b, p b * cc (1 / r) β (1 - G (fun k => rv (g k)) (F b) r) (G (fun k => rv (g k)) (F b) β) ≤ R)
    (m : ℕ) : AchievesScaleFree m R := by
  classical
  let γ : Fin (n + 1) → ℝ := fun k => rv (g k)
  have hγ : ∀ i j, i < j → γ i < γ j := hg
  let w : B × (Fin m → Fin (n + 1)) → ℝ := fun z => p z.1 * ∏ j, pr (F z.1) (z.2 j)
  have w0 : ∀ z, 0 ≤ w z := fun z =>
    mul_nonneg (p0 _) (prod_nonneg fun j _ => pr_nonneg (F01 _) (Fm _) _)
  have w1 : ∑ z, w z = 1 := by
    rw [Fintype.sum_prod_type]; simp only [w, ← mul_sum]
    rw [← p1]; refine sum_congr rfl fun b _ => ?_
    rw [expect_one _ (pr_sum (F b)), mul_one]
  obtain ⟨_, μ, hμ, hmeas, hint⟩ := finite_law w w0 w1
  refine ⟨_, _, μ, hμ, fun z => threshold fun j => toCost (g (z.2 j)), fun z => threshold_scaleFree _,
    fun _ _ _ => hmeas _, fun x y => ?_⟩
  obtain ⟨S, hS⟩ := exists_opt x y
  rw [hS, hint fun z => makespan x y ((threshold fun j => toCost (g (z.2 j))).alloc x y), Fintype.sum_prod_type]
  let φ : Fin m → Fin (n + 1) → ℝ := fun j l => if (x j : ℝ) / y j < γ l then 1 else 0
  let T : (Fin m → Fin (n + 1)) → Finset (Fin m) := fun κ => (threshold fun j => toCost (g (κ j))).alloc x y
  have ht : ∀ κ j, φ j (κ j) = if j ∈ T κ then 1 else 0 := by
    intro κ j
    have : (x j : ℝ) / y j < γ (κ j) ↔ j ∈ T κ := by
      rw [div_lt_iff₀ (y j).2]
      exact ⟨fun h => mem_filter.2 ⟨mem_univ _, h⟩, fun h => (mem_filter.1 h).2⟩
    simp only [φ, this]
  have hGφ : ∀ b j, ∑ l, pr (F b) l * φ j l = G γ (F b) ((x j : ℝ) / y j) := fun b j => rfl
  have rp : ∀ j, 0 < (x j : ℝ) / y j := fun j => div_pos (x j).2 (y j).2
  have inv : ∀ j, (y j : ℝ) / x j = 1 / ((x j : ℝ) / y j) := fun j => (one_div_div _ _).symm
  have γ0 : 0 < γ 0 := rv_pos _
  have K1 : ∀ r : ℝ, 0 < r → ∑ b, p b * (1 + 1 / r * (1 - G γ (F b) r)) ≤ R := by
    intro r hr
    have hb : 0 < γ (Fin.last n) := rv_pos _
    refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) (hF r (γ (Fin.last n)) hr hb)
    have : G γ (F b) (γ (Fin.last n)) = 0 := by
      rcases cells hγ (γ (Fin.last n)) with ⟨h, _⟩ | ⟨_, h⟩ | ⟨i, hi, _, h, _⟩
      · rcases (Fin.zero_le (Fin.last n)).eq_or_lt with e | e
        · rw [← e] at h; exact absurd h (lt_irrefl _)
        · exact absurd h (not_lt.2 (hγ _ _ e).le)
      · exact h _
      · rcases (Fin.le_last (⟨i + 1, by omega⟩ : Fin (n + 1))).eq_or_lt with e | e
        · rw [e] at h; exact absurd h (lt_irrefl _)
        · exact absurd h (not_lt.2 (hγ _ _ e).le)
    show _ = p b * cc (1 / r) (γ (Fin.last n)) (1 - G γ (F b) r) (G γ (F b) (γ (Fin.last n)))
    rw [this]; unfold cc; ring
  have K2 : ∀ β : ℝ, 0 < β → ∑ b, p b * (1 + β * G γ (F b) β) ≤ R := by
    intro β hβ
    refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) (hF (γ 0 / 2) β (half_pos γ0) hβ)
    have : G γ (F b) (γ 0 / 2) = 1 := by
      rcases cells hγ (γ 0 / 2) with ⟨_, h⟩ | ⟨h, _⟩ | ⟨i, hi, h, _, _⟩
      · exact h _
      · have : γ 0 ≤ γ (Fin.last n) := by
          rcases (Fin.zero_le (Fin.last n)).eq_or_lt with e | e
          · rw [← e]
          · exact (hγ _ _ e).le
        linarith
      · have : γ 0 ≤ γ ⟨i, by omega⟩ := by
          rcases (Fin.zero_le (⟨i, by omega⟩ : Fin (n + 1))).eq_or_lt with e | e
          · rw [← e]
          · exact (hγ _ _ e).le
        linarith
    show _ = p b * cc (1 / (γ 0 / 2)) β (1 - G γ (F b) (γ 0 / 2)) (G γ (F b) β)
    rw [this]; unfold cc; ring
  have πn : ∀ b (κ : Fin m → Fin (n + 1)), 0 ≤ ∏ j, pr (F b) (κ j) := fun b κ =>
    prod_nonneg fun j _ => pr_nonneg (F01 b) (Fm b) _
  have reorder : ∀ b, ∑ κ, w (b, κ) * makespan x y (T κ) =
      p b * ∑ κ : Fin m → Fin (n + 1), (∏ j, pr (F b) (κ j)) * makespan x y (T κ) := fun b => by
    rw [mul_sum]; exact sum_congr rfl fun κ _ => by simp only [w]; ring
  show ∑ b, ∑ κ, w (b, κ) * makespan x y (T κ) ≤ R * makespan x y S
  simp only [reorder]
  rcases S.eq_empty_or_nonempty with rfl | hSn
  · have pt : ∀ b, ∑ κ : Fin m → Fin (n + 1), (∏ j, pr (F b) (κ j)) * makespan x y (T κ) ≤
        ∑ i, (y i : ℝ) * (1 + (x i : ℝ) / y i * G γ (F b) ((x i : ℝ) / y i)) := by
      intro b
      refine (sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left
        (makespan_empty x y (T κ) (fun j => φ j (κ j)) (ht κ)) (πn b κ)).trans (le_of_eq ?_)
      simp only [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      have e : ∀ κ : Fin m → Fin (n + 1), (∏ j, pr (F b) (κ j)) * ((y i : ℝ) * (1 + (x i : ℝ) / y i * φ i (κ i))) =
          y i * (∏ j, pr (F b) (κ j)) + (y i * ((x i : ℝ) / y i)) * ((∏ j, pr (F b) (κ j)) * φ i (κ i)) := fun κ => by ring
      simp only [e, sum_add_distrib, ← mul_sum]
      rw [expect_one _ (pr_sum _), expect_single _ (pr_sum _), hGφ]; ring
    refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (pt b) (p0 b)).trans ?_
    have e : ∑ b, p b * ∑ i, (y i : ℝ) * (1 + (x i : ℝ) / y i * G γ (F b) ((x i : ℝ) / y i)) =
        ∑ i, (y i : ℝ) * ∑ b, p b * (1 + (x i : ℝ) / y i * G γ (F b) ((x i : ℝ) / y i)) := by
      simp only [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring
    rw [e]
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (K2 _ (rp i)) (y i).2.le).trans (le_of_eq ?_)
    have : makespan x y ∅ = ∑ i, (y i : ℝ) := by
      unfold makespan load; rw [compl_empty, sum_empty]
      exact max_eq_right (sum_nonneg fun i _ => (y i).2.le)
    rw [this, ← sum_mul, mul_comm]
  rcases Sᶜ.eq_empty_or_nonempty with hSe | hSc
  · have hSu : S = univ := by rwa [compl_eq_empty_iff] at hSe
    subst hSu
    have pt : ∀ b, ∑ κ : Fin m → Fin (n + 1), (∏ j, pr (F b) (κ j)) * makespan x y (T κ) ≤
        ∑ i, (x i : ℝ) * (1 + 1 / ((x i : ℝ) / y i) * (1 - G γ (F b) ((x i : ℝ) / y i))) := by
      intro b
      refine (sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left
        (makespan_univ x y (T κ) (fun j => φ j (κ j)) (ht κ)) (πn b κ)).trans (le_of_eq ?_)
      simp only [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← inv]
      have e : ∀ κ : Fin m → Fin (n + 1), (∏ j, pr (F b) (κ j)) * ((x i : ℝ) * (1 + (y i : ℝ) / x i * (1 - φ i (κ i)))) =
          (x i * (1 + (y i : ℝ) / x i)) * (∏ j, pr (F b) (κ j)) -
            (x i * ((y i : ℝ) / x i)) * ((∏ j, pr (F b) (κ j)) * φ i (κ i)) := fun κ => by ring
      simp only [e, sum_sub_distrib, ← mul_sum]
      rw [expect_one _ (pr_sum _), expect_single _ (pr_sum _), hGφ]; ring
    refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (pt b) (p0 b)).trans ?_
    have e : ∑ b, p b * ∑ i, (x i : ℝ) * (1 + 1 / ((x i : ℝ) / y i) * (1 - G γ (F b) ((x i : ℝ) / y i))) =
        ∑ i, (x i : ℝ) * ∑ b, p b * (1 + 1 / ((x i : ℝ) / y i) * (1 - G γ (F b) ((x i : ℝ) / y i))) := by
      simp only [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring
    rw [e]
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (K1 _ (rp i)) (x i).2.le).trans (le_of_eq ?_)
    have : makespan x y univ = ∑ i, (x i : ℝ) := by
      unfold makespan load; rw [compl_univ, sum_empty]
      exact max_eq_left (sum_nonneg fun i _ => (x i).2.le)
    rw [this, ← sum_mul, mul_comm]
  · have α0 : 0 < load x S := sum_pos (fun i _ => (x i).2) hSn
    have β0 : 0 < load y Sᶜ := sum_pos (fun i _ => (y i).2) hSc
    let W : Fin m → Fin m → ℝ := fun i k => makespan x y S * ((x i : ℝ) * y k / (load x S * load y Sᶜ))
    have W0 : ∀ i k, 0 ≤ W i k := fun i k => mul_nonneg (makespan_nonneg _ _ _)
      (div_nonneg (mul_nonneg (x i).2.le (y k).2.le) (mul_pos α0 β0).le)
    have pt : ∀ b, ∑ κ : Fin m → Fin (n + 1), (∏ j, pr (F b) (κ j)) * makespan x y (T κ) ≤
        ∑ i ∈ S, ∑ k ∈ Sᶜ, W i k * cc (1 / ((x i : ℝ) / y i)) ((x k : ℝ) / y k)
          (1 - G γ (F b) ((x i : ℝ) / y i)) (G γ (F b) ((x k : ℝ) / y k)) := by
      intro b
      refine (sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left
        (makespan_pair x y S (T κ) hSn hSc (fun j => φ j (κ j)) (ht κ)) (πn b κ)).trans (le_of_eq ?_)
      simp only [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      have hik : i ≠ k := fun e => (mem_compl.1 hk) (e ▸ hi)
      rw [← inv, ← hGφ b i, ← hGφ b k, ← expect_cc _ (pr_sum (F b)) hik, mul_sum]
      exact sum_congr rfl fun κ _ => by simp only [W]; ring
    refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (pt b) (p0 b)).trans ?_
    have e : ∑ b, p b * ∑ i ∈ S, ∑ k ∈ Sᶜ, W i k * cc (1 / ((x i : ℝ) / y i)) ((x k : ℝ) / y k)
          (1 - G γ (F b) ((x i : ℝ) / y i)) (G γ (F b) ((x k : ℝ) / y k)) =
        ∑ i ∈ S, ∑ k ∈ Sᶜ, W i k * ∑ b, p b * cc (1 / ((x i : ℝ) / y i)) ((x k : ℝ) / y k)
          (1 - G γ (F b) ((x i : ℝ) / y i)) (G γ (F b) ((x k : ℝ) / y k)) := by
      simp only [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun b _ => by ring
    rw [e]
    refine (sum_le_sum fun i _ => sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hF _ _ (rp i) (rp k)) (W0 i k)).trans (le_of_eq ?_)
    have e2 : ∀ i, ∑ k ∈ Sᶜ, W i k * R = (x i : ℝ) * (makespan x y S * R / load x S) := by
      intro i
      have : ∀ k ∈ Sᶜ, W i k * R = (makespan x y S * (x i : ℝ) * R / (load x S * load y Sᶜ)) * y k :=
        fun k _ => by simp only [W]; ring
      rw [sum_congr rfl this, ← mul_sum]
      have : ∑ k ∈ Sᶜ, (y k : ℝ) = load y Sᶜ := rfl
      rw [this]; field_simp
    simp only [e2]; rw [← sum_mul]
    have : ∑ i ∈ S, (x i : ℝ) = load x S := rfl
    rw [this]; field_simp

/-- **Reduction.** A ratio achievable for all job counts is approached by scale-free mechanisms. -/
theorem scaleFree_of_achieves {R : ℝ} (H : ∀ m, Achieves m R) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    AchievesScaleFree m (R + ε) := by
  have hR := ratio_nonneg H
  let R' := R + ε / 2
  have hR' : 0 ≤ R' := by simp only [R']; positivity
  let τ : ℝ := ε / (8 * (R' + 1))
  have hτ : 0 < τ := by positivity
  obtain ⟨n, g, hg, h0, h1, hs⟩ := exists_grid hτ hτ
  obtain ⟨B, _, p, F, p0, p1, F01, Fm, hF⟩ := curve_of_laws g hR (laws_of_achieves H) (half_pos hε)
  have Fm' : ∀ b i j, i ≤ j → F b j ≤ F b i := fun b i j h => Fm b i j (by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hg i j h).le)
  refine mechanism_of_curves hg p0 p1 F01 Fm' (fun r β hr hβ => ?_) m
  refine (all_ratios (g := fun k => rv (g k)) (fun i => rv_pos _) hg p0 p1 F01 Fm' hR' hF h0 h1 hτ.le hs hr hβ).trans ?_
  have e : (R' + 1) * τ = ε / 8 := by simp only [τ]; field_simp
  have : R' * τ ≤ ε / 8 := by rw [← e]; exact mul_le_mul_of_nonneg_right (by linarith) hτ.le
  have : 2 * (R' + 1) * τ = ε / 4 := by rw [mul_assoc, e]; ring
  simp only [R'] at *; linarith

lemma AchievesScaleFree.achieves {m : ℕ} {R : ℝ} : AchievesScaleFree m R → Achieves m R :=
  fun ⟨Ω, i1, μ, i2, M, _, h⟩ => ⟨Ω, i1, μ, i2, M, h⟩

/-- Non-vacuity: giving each job to its cheaper machine has ratio two for every number of jobs. -/
theorem nonvacuity_witness (m : ℕ) : AchievesScaleFree m 2 := by
  classical
  obtain ⟨i1, μ, i2, hm, hint⟩ := finite_law (T := Unit) (fun _ => 1) (fun _ => zero_le_one) (by simp)
  refine ⟨Unit, i1, μ, i2, fun _ => threshold fun _ => ⟨1, one_pos⟩, fun _ => threshold_scaleFree _,
    fun _ _ _ => hm _, fun x y => ?_⟩
  obtain ⟨S, hS⟩ := exists_opt x y
  rw [hint, hS]
  simp only [univ_unique, sum_singleton, one_mul]
  set T := (threshold fun _ => (⟨1, one_pos⟩ : Cost)).alloc x y with hT
  have mT : ∀ j, j ∈ T ↔ (x j : ℝ) < y j := fun j => by simp [hT, threshold]
  have tot : ∀ A : Finset (Fin m), load x A + load y Aᶜ = ∑ j, if j ∈ A then (x j : ℝ) else y j := by
    intro A
    rw [← sum_add_sum_compl A]
    congr 1
    · exact sum_congr rfl fun j hj => (if_pos hj).symm
    · exact sum_congr rfl fun j hj => (if_neg (mem_compl.1 hj)).symm
  have le : load x T + load y Tᶜ ≤ load x S + load y Sᶜ := by
    rw [tot, tot]; refine sum_le_sum fun j _ => ?_
    have := mT j
    split_ifs with a b b
    · exact le_rfl
    · exact (this.1 a).le
    · exact not_lt.1 (this.not.1 a)
    · exact le_rfl
  have a1 := load_nonneg x T; have a2 := load_nonneg y Tᶜ
  have b1 : load x S ≤ makespan x y S := le_max_left _ _
  have b2 : load y Sᶜ ≤ makespan x y S := le_max_right _ _
  exact max_le (by linarith) (by linarith)

/-- **Main theorem.** Over all job counts, scale-free mechanisms are as good as all universally truthful
mechanisms on two unrelated machines, and the common optimal ratio is at least `197/125`. -/
theorem main : universalRatio = scaleFreeRatio ∧ 197 / 125 ≤ universalRatio := by
  have ne : {R | ∀ m, AchievesScaleFree m R}.Nonempty := ⟨2, nonvacuity_witness⟩
  have sub : {R | ∀ m, AchievesScaleFree m R} ⊆ {R | ∀ m, Achieves m R} := fun R h m => (h m).achieves
  have bd : BddBelow {R | ∀ m, Achieves m R} := ⟨197 / 125, fun R h => lower_bound h⟩
  refine ⟨le_antisymm (csInf_le_csInf bd ne sub) (le_csInf (ne.mono sub) fun R h => ?_),
    le_csInf (ne.mono sub) fun R h => lower_bound h⟩
  exact le_of_forall_pos_le_add fun ε hε => csInf_le (bd.mono sub) fun m => scaleFree_of_achieves h hε m

end ScaleFree
