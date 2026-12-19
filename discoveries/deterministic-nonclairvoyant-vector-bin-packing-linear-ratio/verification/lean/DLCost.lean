import DLDefs
import DLRat
import DLList
import DLGrid
import DLPool
import DLAlg
import DLInv

/-! # Feasibility and Cost of `blockPolicy` -/

namespace DVBP

variable {d : Nat}

/-! ## Generic step-integral algebra -/

theorem stepIntegralOn_mono (pts : List Rat) (hs : StrictlySorted pts) (f g : Rat → Rat) (h : ∀ t, f t ≤ g t) :
    stepIntegralOn pts f ≤ stepIntegralOn pts g := by
  induction pts with
  | nil => exact Rat.le_refl
  | cons a rest ih =>
    rcases rest with _ | ⟨b, tl⟩
    · exact Rat.le_refl
    · rcases hs with ⟨hab, hs'⟩
      simp only [stepIntegralOn]
      have := ih hs'
      have := Rat.mul_le_mul_of_nonneg_right (h a) (show (0 : Rat) ≤ b - a by grind)
      grind

theorem stepIntegralOn_add (pts : List Rat) (f g : Rat → Rat) :
    stepIntegralOn pts (fun t => f t + g t) = stepIntegralOn pts f + stepIntegralOn pts g := by
  induction pts with
  | nil => simp [stepIntegralOn]; grind
  | cons a rest ih =>
    rcases rest with _ | ⟨b, tl⟩
    · simp [stepIntegralOn]; grind
    · simp only [stepIntegralOn] at ih ⊢; rw [ih]; grind

theorem stepIntegralOn_const_mul (pts : List Rat) (c : Rat) (f : Rat → Rat) :
    stepIntegralOn pts (fun t => c * f t) = c * stepIntegralOn pts f := by
  induction pts with
  | nil => simp [stepIntegralOn]
  | cons a rest ih =>
    rcases rest with _ | ⟨b, tl⟩
    · simp [stepIntegralOn]
    · simp only [stepIntegralOn] at ih ⊢; rw [ih]; grind

theorem stepIntegralOn_zero (pts : List Rat) : stepIntegralOn pts (fun _ => 0) = 0 := by
  have := stepIntegralOn_const_mul pts 0 (fun _ => 0); simp at this; grind

theorem stepIntegralOn_listSum {α : Type} (pts : List Rat) (xs : List α) (f : α → Rat → Rat) :
    stepIntegralOn pts (fun t => listSum xs (fun x => f x t)) = listSum xs (fun x => stepIntegralOn pts (f x)) := by
  induction xs with
  | nil => simp only [listSum_nil]; exact stepIntegralOn_zero pts
  | cons x rest ih => simp only [listSum_cons]; rw [stepIntegralOn_add, ih]

theorem stepIntegralOn_nonneg (pts : List Rat) (hs : StrictlySorted pts) (f : Rat → Rat) (h : ∀ t, 0 ≤ f t) :
    0 ≤ stepIntegralOn pts f := by
  have := stepIntegralOn_mono pts hs (fun _ => 0) f h; rw [stepIntegralOn_zero] at this; exact this

/-! ## Sums over `Fin` vs. `Nat` indices -/

theorem map_val_finRange (n : Nat) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) (fun i h1 h2 => by simp)

theorem listSum_finRange (n : Nat) (g : Nat → Rat) :
    listSum (List.finRange n) (fun k => g k.val) = listSum (List.range n) g := by
  rw [← map_val_finRange, listSum_map]

/-! ## Run notation at the end of the stream -/

theorem xsR_eq {R : List (Job d)} {k : Nat} (hk : k < R.length) : xsR R k = (R[k]).size := by simp [xsR, obsR, hk]
theorem aR_eq {R : List (Job d)} {k : Nat} (hk : k < R.length) : aR R k = (R[k]).arrival := by simp [aR, obsR, hk]
theorem depR_eq {R : List (Job d)} {k : Nat} (hk : k < R.length) : depR R k = (R[k]).departure := by simp [depR, hk]

theorem run_labels {R : List (Job d)} (hord : ArrivalOrdered R) :
    runDetPolicy (blockPolicy d) R = fun k => labR R k.val := by
  funext k; exact runDetPolicy_blockPolicy R hord k

/-! ## Feasibility -/

theorem blockPolicy_feasible {m M : Rat} (R : List (Job d)) (hinst : ValidInstanceMM d m M R) :
    ValidAssignment R (runDetPolicy (blockPolicy d) R) := by
  have hR := runOK_of_valid hinst
  have hI := inv_run hR R.length (Nat.le_refl _)
  rw [run_labels hinst.2.2.2.1]
  intro b t j
  unfold activeBinLoad
  have hsum : listSum (List.finRange R.length) (fun k : Fin R.length => if labR R k.val = b then xsR R k.val j else 0) ≤ 1 := by
    rw [listSum_finRange (g := fun i => if labR R i = b then xsR R i j else 0)]; exact hI.labSum_le b j
  refine Rat.le_trans (listSum_le_listSum ?_) hsum
  intro k _
  have hx := hR.x0 k.val k.isLt j
  rw [xsR_eq k.isLt] at hx ⊢
  by_cases hkb : labR R k.val = b
  · simp only [hkb, ↓reduceIte, beq_self_eq_true, Bool.true_and]; split <;> grind
  · have : (labR R k.val == b) = false := by simp [hkb]
    simp only [this, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hkb]; exact Rat.le_refl

/-! ## Block bookkeeping at the end of the stream -/

def stF (R : List (Job d)) : St d := stR R R.length
def nBF (R : List (Job d)) : Nat := nbOf (stF R)
def BF (R : List (Job d)) (β : Nat) : BRec := bk (stF R) β
def actR (R : List (Job d)) (k : Nat) (t : Rat) : Bool := if h : k < R.length then (R[k]).isActive t else false
def liveR (R : List (Job d)) (t : Rat) : Bool := (List.range R.length).any (fun k => actR R k t)
def ind (b : Bool) : Rat := if b then 1 else 0
/-- Block `β` has started by time `t`. -/
def Gs (R : List (Job d)) (β : Nat) (t : Rat) : Bool := decide (β < nBF R) && decide ((BF R β).s ≤ t)
/-- `t` lies in the pre-overflow phase of block `β` and some job is alive. -/
def preI (R : List (Job d)) (β : Nat) (t : Rat) : Bool :=
  Gs R β t && (match (BF R β).f with | some f => decide (t < aR R f) | none => true) && liveR R t
/-- `t` is after the overflow arrival of block `β` and some job of `β` is alive. -/
def postI (R : List (Job d)) (β : Nat) (t : Rat) : Bool :=
  match (BF R β).f with
  | some f => decide (aR R f ≤ t) &&
      (List.finRange R.length).any (fun k => (lightR R k.val && blkR R k.val == β) && (R[k]).isActive t)
  | none => false

theorem Rat.le_of_lt_or_eq' {a b : Rat} (h : a = b) : a ≤ b := by rw [h]; exact Rat.le_refl

theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by unfold ind; split <;> decide
theorem ind_le_one (b : Bool) : ind b ≤ 1 := by unfold ind; split <;> decide

theorem length_flatMap_rat {α β : Type} (xs : List α) (g : α → List β) :
    ((xs.flatMap g).length : Rat) = listSum xs (fun x => ((g x).length : Rat)) := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp only [List.flatMap_cons, List.length_append, listSum_cons]; rw [← ih]; grind

theorem isActive_iff' {r : Job d} {t : Rat} : r.isActive t = true ↔ r.arrival ≤ t ∧ t < r.departure := by
  simp only [Job.isActive, Job.activeAt]; exact decide_eq_true_iff

/-- **Pointwise bin count.** Every open bin is a heavy singleton, a base slot of the (unique) block
in its pre-overflow phase, or a slot of a block past its overflow arrival. -/
theorem count_le {m M : Rat} {R : List (Job d)} (hR : RunOK R m M) (t : Rat) :
    (activeBinCount R (fun k => labR R k.val) t : Rat) ≤
      listSum (List.range R.length) (fun k => ind (!lightR R k && actR R k t)) +
      16 * (d : Rat) * listSum (List.range (nBF R)) (fun β => ind (preI R β t)) +
      listSum (List.range (nBF R)) (fun β => 32 * ((BF R β).K : Rat) * ind (postI R β t)) := by
  have hI := inv_run hR R.length (Nat.le_refl _)
  let base : Nat → List Nat := fun β => (List.range (16 * d)).map (fun s => 2 * ((BF R β).boff + s))
  let all : Nat → List Nat := fun β => (List.range (32 * (BF R β).K)).map (fun s => 2 * ((BF R β).boff + s))
  let Lst : List Nat := ((List.range R.length).filter (fun k => !lightR R k && actR R k t)).map (fun k => 2 * k + 1) ++
    (List.range (nBF R)).flatMap (fun β => if preI R β t then base β else []) ++
    (List.range (nBF R)).flatMap (fun β => if postI R β t then all β else [])
  have hsub : ∀ x ∈ activeBinsAt R (fun k => labR R k.val) t, x ∈ Lst := by
    intro x hx
    have hact := (mem_activeBinsAt_iff R _ x t).mp hx
    simp only [binActiveAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hact
    obtain ⟨k, _, hkx, hka⟩ := hact
    have hk := k.isLt
    have hka' := isActive_iff'.mp hka
    have hactR : actR R k.val t = true := by simp only [actR, hk, dite_true]; exact hka
    simp only [Lst, List.mem_append, List.mem_map, List.mem_filter, List.mem_range, List.mem_flatMap]
    cases hl : lightR R k.val
    · left; left
      exact ⟨k.val, ⟨hk, by simp [hl, hactR]⟩, by rw [← hkx, hI.lab_heavy k.val hk hl]⟩
    · obtain ⟨hβ, ⟨L, hL, hb1, hb2, hb3⟩, hs, hdep, _⟩ := hI.job k.val hk hl
      have hak : aR R k.val ≤ t := by rw [aR_eq hk]; exact hka'.1
      by_cases hpost : ∃ f, (BF R (blkR R k.val)).f = some f ∧ aR R f ≤ t
      · right
        obtain ⟨f, hf, hft⟩ := hpost
        refine ⟨blkR R k.val, hβ, ?_⟩
        have hpi : postI R (blkR R k.val) t = true := by
          simp only [postI, hf, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
          exact ⟨hft, k, List.mem_finRange k, ⟨hl, rfl⟩, hka⟩
        simp only [hpi, ↓reduceIte, all, List.mem_map, List.mem_range]
        exact ⟨L - (BF R (blkR R k.val)).boff, by simp only [BF, stF] at hb2 ⊢; omega,
          by rw [← hkx, hL]; simp only [BF, stF] at hb1 ⊢; omega⟩
      · left; right
        refine ⟨blkR R k.val, hβ, ?_⟩
        have hpre : preI R (blkR R k.val) t = true := by
          simp only [preI, Gs, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨hβ, Rat.le_trans hs hak⟩, ?_⟩, ?_⟩
          · rcases hcf : (BF R (blkR R k.val)).f with _ | f
            · rfl
            · simp only [decide_eq_true_eq]
              rcases Classical.em (t < aR R f) with h | h
              · exact h
              · exact absurd ⟨f, hcf, by grind⟩ hpost
          · simp only [liveR, List.any_eq_true, List.mem_range]; exact ⟨k.val, hk, hactR⟩
        simp only [hpre, ↓reduceIte, base, List.mem_map, List.mem_range]
        have hLb : L < (BF R (blkR R k.val)).boff + 16 * d := by
          apply hb3; intro f hf
          rcases Nat.lt_or_ge k.val f with h | h
          · exact h
          · exfalso
            have hfm := hI.fmem _ hβ f hf
            have := hR.ord f k.val h hk
            exact hpost ⟨f, hf, Rat.le_trans this hak⟩
        exact ⟨L - (BF R (blkR R k.val)).boff, by simp only [BF, stF] at hLb hb1 ⊢; omega,
          by rw [← hkx, hL]; simp only [BF, stF] at hb1 ⊢; omega⟩
  have hlen := length_le_of_nodup_subset' _ Lst (activeBinsAt_nodup R _ t) hsub
  unfold activeBinCount
  refine Rat.le_trans hlen (Rat.le_of_lt_or_eq' ?_)
  simp only [Lst, List.length_append, List.length_map]
  have e1 : ((((List.range R.length).filter (fun k => !lightR R k && actR R k t)).length +
      ((List.range (nBF R)).flatMap (fun β => if preI R β t then base β else [])).length +
      ((List.range (nBF R)).flatMap (fun β => if postI R β t then all β else [])).length : Nat) : Rat) =
      (((List.range R.length).filter (fun k => !lightR R k && actR R k t)).length : Rat) +
      (((List.range (nBF R)).flatMap (fun β => if preI R β t then base β else [])).length : Rat) +
      (((List.range (nBF R)).flatMap (fun β => if postI R β t then all β else [])).length : Rat) := by grind
  rw [e1, length_flatMap_rat, length_flatMap_rat, ← listSum_ite_count']
  have e2 : listSum (List.range (nBF R)) (fun β => (((if preI R β t then base β else []).length : Nat) : Rat)) =
      16 * (d : Rat) * listSum (List.range (nBF R)) (fun β => ind (preI R β t)) := by
    rw [← listSum_const_mul]; apply listSum_congr'; intro β _
    simp only [ind, base]; split <;> simp <;> grind
  have e3 : listSum (List.range (nBF R)) (fun β => (((if postI R β t then all β else []).length : Nat) : Rat)) =
      listSum (List.range (nBF R)) (fun β => 32 * ((BF R β).K : Rat) * ind (postI R β t)) := by
    apply listSum_congr'; intro β _
    simp only [ind, all]; split <;> simp <;> grind
  rw [e2, e3]; simp only [ind]

/-! ## Block-chain structure -/

theorem telescope1 (h : Nat → Rat) : ∀ n, listSum (List.range n) (fun β => h β - h (β + 1)) = h 0 - h n := by
  intro n; induction n with
  | zero => simp; grind
  | succ k ih => rw [List.range_succ, listSum_append, ih]; simp [listSum_cons, listSum_nil]; grind

theorem telescope2 (h : Nat → Rat) : ∀ n, listSum (List.range n) (fun β => h β - h (β + 2)) = h 0 + h 1 - h n - h (n + 1) := by
  intro n; induction n with
  | zero => simp; grind
  | succ k ih => rw [List.range_succ, listSum_append, ih]; simp [listSum_cons, listSum_nil]; grind

theorem BF_s_lt {m M : Rat} {R : List (Job d)} (hR : RunOK R m M) (β : Nat) (hβ : β + 1 < nBF R) :
    (BF R β).s < (BF R (β + 1)).s := by
  have hI := inv_run hR R.length (Nat.le_refl _)
  obtain ⟨f, hf, hdep⟩ := hI.close β hβ
  obtain ⟨hfn, _, _, hsf⟩ := hI.fmem β (by simp only [nBF, stF] at hβ; omega) f hf
  have := hR.dur f hfn; have := hR.mpos
  simp only [BF, stF] at hsf hdep ⊢; grind

theorem Gs_mono {m M : Rat} {R : List (Job d)} (hR : RunOK R m M) (β : Nat) (t : Rat)
    (h : Gs R (β + 1) t = true) : Gs R β t = true := by
  simp only [Gs, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have := BF_s_lt hR β h.1
  exact ⟨by omega, by grind⟩

theorem ind_Gs_mono {m M : Rat} {R : List (Job d)} (hR : RunOK R m M) (β : Nat) (t : Rat) :
    ind (Gs R (β + 1) t) ≤ ind (Gs R β t) := by
  cases h : Gs R (β + 1) t
  · exact ind_nonneg _
  · rw [Gs_mono hR β t h]; exact Rat.le_refl

theorem pre_sum_le {m M : Rat} {R : List (Job d)} (hR : RunOK R m M) (t : Rat) :
    listSum (List.range (nBF R)) (fun β => ind (preI R β t)) ≤ ind (liveR R t) := by
  have hI := inv_run hR R.length (Nat.le_refl _)
  have hpt : ∀ β ∈ List.range (nBF R), ind (preI R β t) ≤
      ind (liveR R t) * (ind (Gs R β t) - ind (Gs R (β + 1) t)) := by
    intro β _
    have hmono := ind_Gs_mono hR β t
    have hl0 := ind_nonneg (liveR R t)
    cases hp : preI R β t
    · have e : ind false = 0 := rfl
      rw [e]; exact Rat.mul_nonneg hl0 (by grind)
    · simp only [preI, Bool.and_eq_true] at hp
      obtain ⟨⟨hG, hf⟩, hlive⟩ := hp
      have hG1 : Gs R (β + 1) t = false := by
        cases hG1 : Gs R (β + 1) t
        · rfl
        · exfalso
          simp only [Gs, Bool.and_eq_true, decide_eq_true_eq] at hG1
          obtain ⟨f, hcf, hdep⟩ := hI.close β hG1.1
          have hcf' : (BF R β).f = some f := hcf
          rw [hcf'] at hf; simp only [decide_eq_true_eq] at hf
          obtain ⟨hfn, _, _, _⟩ := hI.fmem β (by simp only [nBF, stF] at hG1; omega) f hcf
          have := hR.dur f hfn; have := hR.mpos
          simp only [BF, stF] at hG1 hdep; grind
      simp only [ind, hG, hG1, hlive, ↓reduceIte]; grind
  refine Rat.le_trans (listSum_le_listSum hpt) ?_
  rw [listSum_const_mul, telescope1 (fun β => ind (Gs R β t))]
  have h0 := ind_le_one (Gs R 0 t); have h1 := ind_nonneg (Gs R (nBF R) t)
  have hl0 := ind_nonneg (liveR R t)
  have := Rat.mul_le_mul_of_nonneg_left (show ind (Gs R 0 t) - ind (Gs R (nBF R) t) ≤ 1 by grind) hl0
  grind

/-- Two-block window of block `β`. -/
def winI (R : List (Job d)) (β : Nat) (t : Rat) : Bool := Gs R β t && !Gs R (β + 2) t

theorem win_sum_le {m M : Rat} {R : List (Job d)} (hR : RunOK R m M) (t : Rat) :
    listSum (List.range (nBF R)) (fun β => ind (winI R β t)) ≤ 2 := by
  have hpt : ∀ β ∈ List.range (nBF R), ind (winI R β t) = ind (Gs R β t) - ind (Gs R (β + 2) t) := by
    intro β _
    simp only [winI]
    cases h2 : Gs R (β + 2) t
    · simp [ind]; grind
    · have h1 := Gs_mono hR β t (Gs_mono hR (β + 1) t h2)
      simp [ind, h1]; grind
  rw [listSum_congr' _ hpt, telescope2 (fun β => ind (Gs R β t))]
  have := ind_le_one (Gs R 0 t); have := ind_le_one (Gs R 1 t)
  have := ind_nonneg (Gs R (nBF R) t); have := ind_nonneg (Gs R (nBF R + 1) t)
  grind

/-! ## Benchmark facts -/

theorem live_le_opt {R : List (Job d)} (mig : Rat → Fin R.length → Nat) (t : Rat) :
    ind (liveR R t) ≤ (activeBinCount R (mig t) t : Rat) := by
  cases hl : liveR R t
  · simp only [ind, Bool.false_eq_true, ↓reduceIte]; exact natCast_nonneg' _
  · simp only [ind, ↓reduceIte]
    simp only [liveR, List.any_eq_true, List.mem_range] at hl
    obtain ⟨k, hk, hact⟩ := hl
    simp only [actR, hk, dite_true] at hact
    have hmem : mig t ⟨k, hk⟩ ∈ activeBinsAt R (mig t) t := by
      rw [mem_activeBinsAt_iff]; simp only [binActiveAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨k, hk⟩, List.mem_finRange _, rfl, hact⟩
    have hpos : 0 < (activeBinsAt R (mig t) t).length := List.length_pos_of_mem hmem
    have := natCast_le' (show 1 ≤ (activeBinsAt R (mig t) t).length by omega)
    simp only [activeBinCount]; have e : ((1 : Nat) : Rat) = 1 := rfl
    grind

theorem coord_le_opt {m M : Rat} {R : List (Job d)} (hR : RunOK R m M) (mig : Rat → Fin R.length → Nat)
    (hmig : ValidMigratorySchedule R mig) (t : Rat) (j : Fin d) :
    listSum (List.range R.length) (fun k => xsR R k j * ind (actR R k t)) ≤ (activeBinCount R (mig t) t : Rat) := by
  have h := activeCoordSum_le_activeBinCount R (mig t) t j
    (fun k => by have := hR.x0 k.val k.isLt j; rw [xsR_eq k.isLt] at this; exact this) (fun b => hmig t b j)
  refine Rat.le_trans (Rat.le_of_lt_or_eq' ?_) h
  rw [← listSum_finRange]
  apply listSum_congr'; intro k _
  simp only [ind, actR, k.isLt, dite_true, xsR_eq k.isLt]
  split <;> grind

/-! ## Per-term integral bounds -/

theorem ind_and (a b : Bool) : ind (a && b) = ind a * ind b := by cases a <;> cases b <;> simp [ind]

theorem grid_sorted (R : List (Job d)) : StrictlySorted (canonicalGrid R) := canonicalGrid_strictlySorted R

/-- Heavy jobs: private bin, cost `dur ≤ 64 ‖x‖₁ dur`. -/
theorem heavy_integral_le {m M : Rat} {R : List (Job d)} (hR : RunOK R m M) (k : Nat) (hk : k < R.length) :
    stepIntegralOn (canonicalGrid R) (fun t => ind (!lightR R k && actR R k t)) ≤
      64 * ((R[k]).l1Norm * (R[k]).duration) := by
  have hdur : 0 ≤ (R[k]).duration := by
    have := hR.dur k hk; have := hR.mpos; rw [aR_eq hk, depR_eq hk] at *; simp only [Job.duration]; grind
  have hl1 : 0 ≤ (R[k]).l1Norm := by
    simp only [Job.l1Norm, finSum]; apply listSum_nonneg; intro j _
    have := hR.x0 k hk j; rwa [xsR_eq hk] at this
  cases hl : lightR R k
  · simp only [Bool.not_false, Bool.true_and]
    have e : (fun t => ind (actR R k t)) = (fun t => if (R[k]).isActive t then 1 else 0) := by
      funext t; simp [ind, actR, hk]
    have hj : stepIntegralOn (canonicalGrid R) (fun t => if (R[k]).isActive t then 1 else 0) = (R[k]).duration :=
      jobIndicator_stepIntegralOn R ⟨k, hk⟩ hdur
    rw [e, hj]
    have hgt : 1 / 64 < (R[k]).l1Norm := by
      simp only [lightR, isLight, decide_eq_false_iff_not] at hl
      simp only [Job.l1Norm]; rw [← xsR_eq hk]; grind
    have := Rat.mul_le_mul_of_nonneg_right (show (1 : Rat) ≤ 64 * (R[k]).l1Norm by grind) hdur
    grind
  · simp only [Bool.not_true, Bool.false_and]
    have e : (fun _ : Rat => ind false) = (fun _ => 0) := by funext t; rfl
    rw [e, stepIntegralOn_zero]
    have := Rat.mul_nonneg hl1 hdur; grind

/-- Post-overflow phase of a block lasts at most `2M`. -/
theorem post_integral_le {m M : Rat} {R : List (Job d)} (hR : RunOK R m M) (β : Nat) (hβ : β < nBF R) :
    stepIntegralOn (canonicalGrid R) (fun t => ind (postI R β t)) ≤
      (match (BF R β).f with | some _ => 2 * M | none => 0) := by
  have hI := inv_run hR R.length (Nat.le_refl _)
  rcases hcf : (BF R β).f with _ | f
  · have e : (fun t => ind (postI R β t)) = (fun _ => 0) := by funext t; simp [postI, hcf, ind]
    rw [e, stepIntegralOn_zero]; exact Rat.le_refl
  · simp only
    have e : (fun t => ind (postI R β t)) = (fun t => if aR R f ≤ t ∧
        (List.finRange R.length).any (fun k => (lightR R k.val && blkR R k.val == β) && (R[k]).isActive t) = true then 1 else 0) := by
      funext t; simp only [postI, hcf, ind, Bool.and_eq_true, decide_eq_true_eq]
    rw [e]
    have hM : 0 ≤ M := by have := hR.mpos; have := hR.mM; grind
    obtain ⟨hfn, _, _, _⟩ := hI.fmem β hβ f hcf
    apply afterCut_stepIntegralOn_le R _ (aR R f) (2 * M) (by grind)
    intro k hP hdep
    simp only [Bool.and_eq_true, beq_iff_eq] at hP
    obtain ⟨hl, hb⟩ := hP
    obtain ⟨_, _, _, hjdep, _⟩ := hI.job k.val k.isLt hl
    have hjdep' : ∀ f', (BF R β).f = some f' → f' ≤ k.val → aR R k.val < depR R f' := by
      rw [← hb]; exact hjdep
    have hk1 := hR.durM k.val k.isLt
    have hf1 := hR.durM f hfn
    rw [depR_eq k.isLt] at hk1
    rcases Nat.lt_or_ge k.val f with h | h
    · have := hR.ord k.val f (by omega) hfn; grind
    · have := hjdep' f hcf h; grind

/-- Every light job of block `β` spends at least `m` inside the window of `β`. -/
theorem job_window {m M : Rat} {R : List (Job d)} (hR : RunOK R m M) (k : Nat) (hk : k < R.length)
    (hl : lightR R k = true) :
    m ≤ stepIntegralOn (canonicalGrid R) (fun t => ind (winI R (blkR R k) t && actR R k t)) := by
  have hI := inv_run hR R.length (Nat.le_refl _)
  obtain ⟨hβ, _, hs, _, hnext⟩ := hI.job k hk hl
  have hrk : R[k] ∈ R := List.getElem_mem hk
  have hak := arrival_mem_canonicalGrid hrk
  have hdk := departure_mem_canonicalGrid hrk
  have hdur := hR.dur k hk
  rw [aR_eq hk, depR_eq hk] at hdur
  -- choose the right end `U` of a sub-interval `[a_k, U)` of the window on which `k` is alive
  obtain ⟨U, hUg, hUm, hUin⟩ : ∃ U ∈ canonicalGrid R, (R[k]).arrival + m ≤ U ∧
      ∀ t, (R[k]).arrival ≤ t → t < U → (winI R (blkR R k) t && actR R k t) = true := by
    by_cases h2 : blkR R k + 2 < nBF R
    · obtain ⟨f, hf, hdepf⟩ := hI.close (blkR R k + 1) h2
      obtain ⟨hfn, _, _, hsf⟩ := hI.fmem (blkR R k + 1) (by simp only [nBF, stF] at h2; omega) f hf
      have hrf : R[f] ∈ R := List.getElem_mem hfn
      have hdf := hR.dur f hfn
      rw [depR_eq hfn] at hdf hdepf
      have hnx := hnext (by simp only [nBF, stF] at h2; omega)
      have hakf : aR R k = (R[k]).arrival := aR_eq hk
      refine ⟨if (R[k]).departure ≤ (R[f]).departure then (R[k]).departure else (R[f]).departure, ?_, ?_, ?_⟩
      · split
        · exact hdk
        · exact departure_mem_canonicalGrid hrf
      · have := hR.mpos; split <;> grind
      · intro t h1 h3
        simp only [winI, Gs, actR, hk, dite_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not, isActive_iff']
        refine ⟨⟨⟨hβ, ?_⟩, ?_⟩, h1, ?_⟩
        · simp only [BF, stF]; grind
        · rw [Bool.and_eq_false_iff]; right; simp only [decide_eq_false_iff_not]
          intro hc; simp only [BF, stF] at hc; split at h3 <;> grind
        · split at h3 <;> grind
    · refine ⟨(R[k]).departure, hdk, hdur, ?_⟩
      intro t h1 h3
      simp only [winI, Gs, actR, hk, dite_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, isActive_iff']
      have hakf : aR R k = (R[k]).arrival := aR_eq hk
      refine ⟨⟨⟨hβ, ?_⟩, ?_⟩, h1, h3⟩
      · simp only [BF, stF]; grind
      · rw [Bool.and_eq_false_iff]; left; simp only [decide_eq_false_iff_not]; exact h2
  have hmono := stepIntegralOn_mono (canonicalGrid R) (grid_sorted R)
    (fun t => if (R[k]).arrival ≤ t ∧ t < U then 1 else 0)
    (fun t => ind (winI R (blkR R k) t && actR R k t)) (fun t => by
      by_cases hc : (R[k]).arrival ≤ t ∧ t < U
      · simp only [hc, and_self, ↓reduceIte, hUin t hc.1 hc.2, ind]; exact Rat.le_refl
      · simp only [hc, ↓reduceIte]; exact ind_nonneg _)
  have hmpos := hR.mpos
  rw [interval_stepIntegralOn R hak hUg (by grind)] at hmono
  grind

/-- Volume certificate: `m · V_β ≤ ∫ 1[window β] · OPT`. -/
theorem vol_le {m M : Rat} {R : List (Job d)} (hR : RunOK R m M) (mig : Rat → Fin R.length → Nat)
    (hmig : ValidMigratorySchedule R mig) (β : Nat) (j : Fin d) :
    m * blockSum R R.length β j ≤
      stepIntegralOn (canonicalGrid R) (fun t => ind (winI R β t) * (activeBinCount R (mig t) t : Rat)) := by
  have hs := grid_sorted R
  have h1 : m * blockSum R R.length β j ≤ listSum (List.range R.length) (fun k => xsR R k j *
      stepIntegralOn (canonicalGrid R) (fun t => ind (winI R β t && actR R k t))) := by
    unfold blockSum; rw [← listSum_const_mul]; apply listSum_le_listSum; intro k hk
    have hk' := List.mem_range.mp hk
    have hx := hR.x0 k hk' j
    have hint := stepIntegralOn_nonneg _ hs (fun t => ind (winI R β t && actR R k t)) (fun t => ind_nonneg _)
    split
    · rename_i hc; obtain ⟨hl, hb⟩ := hc
      have hw := job_window hR k hk' hl; rw [hb] at hw
      have := Rat.mul_le_mul_of_nonneg_left hw hx; grind
    · have := Rat.mul_nonneg hx hint; grind
  have h2 : listSum (List.range R.length) (fun k => xsR R k j *
      stepIntegralOn (canonicalGrid R) (fun t => ind (winI R β t && actR R k t))) =
      stepIntegralOn (canonicalGrid R) (fun t => ind (winI R β t) *
        listSum (List.range R.length) (fun k => xsR R k j * ind (actR R k t))) := by
    rw [listSum_congr' _ (g := fun k => stepIntegralOn (canonicalGrid R) (fun t => xsR R k j * ind (winI R β t && actR R k t)))
      (fun k _ => by rw [stepIntegralOn_const_mul])]
    rw [← stepIntegralOn_listSum]
    congr 1; funext t
    rw [← listSum_const_mul]; apply listSum_congr'; intro k _; rw [ind_and]; grind
  rw [h2] at h1
  refine Rat.le_trans h1 (stepIntegralOn_mono _ hs _ _ (fun t => ?_))
  exact Rat.mul_le_mul_of_nonneg_left (coord_le_opt hR mig hmig t j) (ind_nonneg _)

/-! ## The cost theorem -/

theorem blockPolicy_cost {m M : Rat} (R : List (Job d)) (hinst : ValidInstanceMM d m M R)
    (mig : Rat → Fin R.length → Nat) (hmig : ValidMigratorySchedule R mig) :
    totalUsageTime R (runDetPolicy (blockPolicy d) R) ≤ (80 * (d : Rat) + 256 * (M / m)) * migratoryUsageTime R mig := by
  have hR := runOK_of_valid hinst
  have hI := inv_run hR R.length (Nat.le_refl _)
  have hs := grid_sorted R
  have hm := hR.mpos
  have hM : 0 ≤ M := by have := hR.mM; grind
  have hMm : 0 ≤ M / m := div_nonneg' hM hm
  let OPTf : Rat → Rat := fun t => (activeBinCount R (mig t) t : Rat)
  have hOPT : migratoryUsageTime R mig = stepIntegralOn (canonicalGrid R) OPTf := rfl
  have hOPT0 : ∀ t, 0 ≤ OPTf t := fun t => natCast_nonneg' _
  rw [run_labels hinst.2.2.2.1, hOPT]
  unfold totalUsageTime
  let A : Rat → Rat := fun t => listSum (List.range R.length) (fun k => ind (!lightR R k && actR R k t))
  let P : Rat → Rat := fun t => listSum (List.range (nBF R)) (fun β => ind (preI R β t))
  let Q : Rat → Rat := fun t => listSum (List.range (nBF R)) (fun β => 32 * ((BF R β).K : Rat) * ind (postI R β t))
  have h1 : stepIntegralOn (canonicalGrid R) (fun t => (activeBinCount R (fun k => labR R k.val) t : Rat)) ≤
      stepIntegralOn (canonicalGrid R) (fun t => A t + 16 * (d : Rat) * P t + Q t) :=
    stepIntegralOn_mono _ hs _ _ (fun t => count_le hR t)
  have h2 : stepIntegralOn (canonicalGrid R) (fun t => A t + 16 * (d : Rat) * P t + Q t) =
      stepIntegralOn (canonicalGrid R) A + 16 * (d : Rat) * stepIntegralOn (canonicalGrid R) P +
        stepIntegralOn (canonicalGrid R) Q := by
    rw [stepIntegralOn_add, stepIntegralOn_add, stepIntegralOn_const_mul]
  -- heavy part
  have hA : stepIntegralOn (canonicalGrid R) A ≤ 64 * (d : Rat) * stepIntegralOn (canonicalGrid R) OPTf := by
    simp only [A]; rw [stepIntegralOn_listSum]
    let gL : Nat → Rat := fun k => if h : k < R.length then 64 * ((R[k]).l1Norm * (R[k]).duration) else 0
    have hle : listSum (List.range R.length) (fun k => stepIntegralOn (canonicalGrid R)
        (fun t => ind (!lightR R k && actR R k t))) ≤ listSum (List.range R.length) gL := by
      apply listSum_le_listSum; intro k hk
      have hk' := List.mem_range.mp hk
      simp only [gL, hk', dite_true]; exact heavy_integral_le hR k hk'
    have heq : listSum (List.range R.length) gL = 64 * totalL1Work R := by
      rw [← listSum_finRange, totalL1Work, ← listSum_const_mul]
      apply listSum_congr'; intro k _; simp only [gL, k.isLt, dite_true]; rfl
    have hw := l1Work_le_dim_mul_migratoryUsageTime R mig hinst hmig
    rw [hOPT] at hw
    have := Rat.mul_le_mul_of_nonneg_left hw (show (0 : Rat) ≤ 64 by decide)
    grind
  -- pre-overflow base pools
  have hP : stepIntegralOn (canonicalGrid R) P ≤ stepIntegralOn (canonicalGrid R) OPTf :=
    stepIntegralOn_mono _ hs _ _ (fun t => Rat.le_trans (pre_sum_le hR t) (live_le_opt mig t))
  -- post-overflow blocks
  let W : Nat → Rat := fun β => stepIntegralOn (canonicalGrid R) (fun t => ind (winI R β t) * OPTf t)
  have hQβ : ∀ β ∈ List.range (nBF R), stepIntegralOn (canonicalGrid R) (fun t => 32 * ((BF R β).K : Rat) * ind (postI R β t)) ≤
      128 * (M / m) * W β := by
    intro β hβ
    have hβ' := List.mem_range.mp hβ
    have hW0 : 0 ≤ W β := stepIntegralOn_nonneg _ hs _ (fun t => Rat.mul_nonneg (ind_nonneg _) (hOPT0 t))
    have hK0 : (0 : Rat) ≤ ((BF R β).K : Rat) := natCast_nonneg' _
    rw [stepIntegralOn_const_mul]
    have hpost := post_integral_le hR β hβ'
    rcases hcf : (BF R β).f with _ | f
    · rw [hcf] at hpost; simp only at hpost
      have := Rat.mul_le_mul_of_nonneg_left hpost (show (0 : Rat) ≤ 32 * ((BF R β).K : Rat) by grind)
      have := Rat.mul_nonneg (Rat.mul_nonneg (show (0 : Rat) ≤ 128 by decide) hMm) hW0
      grind
    · rw [hcf] at hpost; simp only at hpost
      obtain ⟨_, _, hK⟩ := hI.Kblk β hβ'
      obtain ⟨j, hKj⟩ := hK f hcf
      have hvol := vol_le hR mig hmig β j
      generalize hV : blockSum R R.length β j = V at hKj hvol
      have hVW : V ≤ W β / m := (le_div_iff' hm).mpr (by simp only [W]; grind)
      have hVM := Rat.mul_le_mul_of_nonneg_right hVW hM
      have hKM := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hKj) hM
      have hpm := Rat.mul_le_mul_of_nonneg_left hpost (show (0 : Rat) ≤ 32 * ((BF R β).K : Rat) by grind)
      have e : W β / m * M = M / m * W β := by grind
      simp only [BF, stF] at hKM hpm ⊢
      grind
  have hQ : stepIntegralOn (canonicalGrid R) Q ≤ 256 * (M / m) * stepIntegralOn (canonicalGrid R) OPTf := by
    simp only [Q]; rw [stepIntegralOn_listSum]
    refine Rat.le_trans (listSum_le_listSum hQβ) ?_
    rw [listSum_const_mul]
    have hsum : listSum (List.range (nBF R)) W ≤ 2 * stepIntegralOn (canonicalGrid R) OPTf := by
      simp only [W]; rw [← stepIntegralOn_listSum, ← stepIntegralOn_const_mul]
      apply stepIntegralOn_mono _ hs; intro t
      rw [listSum_mul_const']
      exact Rat.mul_le_mul_of_nonneg_right (win_sum_le hR t) (hOPT0 t)
    have := Rat.mul_le_mul_of_nonneg_left hsum (Rat.mul_nonneg (show (0 : Rat) ≤ 128 by decide) hMm)
    grind
  have hd0 : (0 : Rat) ≤ (d : Rat) := natCast_nonneg' d
  have := Rat.mul_le_mul_of_nonneg_left hP (show (0 : Rat) ≤ 16 * (d : Rat) by grind)
  grind

end DVBP
