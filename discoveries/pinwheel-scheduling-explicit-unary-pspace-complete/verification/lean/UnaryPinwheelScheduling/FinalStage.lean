import UnaryPinwheelScheduling.Deadline
open UnaryPinwheel PolyBridge
namespace Loop
open DailyAccess
theorem budget_small {α : Type} {s : α → ℕ} (i : α → OrdinaryDaily)
    (w : Small s fun a => (i a).w) (b : Small s fun a => peak (i a)) :
    Small s fun a => budget (i a) := by
  let p := fun a => computableStretchParams (i a)
  have m : Small s (fun a => (i a).m) := (w.mul b).mono (fun a => job_bound _)
  have d : Small s (fun a => (p a).D) := w.mono (fun a => (p a).hD_lt_w.le)
  have B : Small s (fun a => (p a).B) := by
    apply ((Small.const 1).add (m.mul b)).mono
    intro a
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _ : Fin (i a).m, peak (i a) := Finset.sum_le_sum fun j _ =>
        (Nat.sub_le _ _).trans (Finset.le_sup (f:=(i a).b) (Finset.mem_univ j))
      _ = _ := by simp
  have H : Small s (fun a => (p a).H) := by
    apply (((Small.const 2).mul w).mul w).mono
    intro a
    exact (computableStretchParams_bounds (i a)).1.trans
      (Nat.mul_le_mul_left _ (max_le (i a).hw (p a).hD_lt_w.le))
  have T : Small s (fun a => (p a).T) :=
    (((Small.const 2).mul H).mul ((Small.const 1).add ((B.mul w).mul d))).mono
      (fun a => (computableStretchParams_bounds (i a)).2)
  apply (B.add T).mono
  intro a
  rw [budget,computableB_eq_dailyB]
  exact le_rfl

theorem daily_time {f : Word → OrdinaryDaily} (p : Nonempty (DailyAccess f))
    (w : Small List.length fun v => (f v).w) (b : Small List.length fun v => peak (f v)) :
    PolyTime (fun v => dailyToPinwheelWord (f v)) := by
  obtain ⟨p⟩ := p
  obtain ⟨k,h⟩ := budget_small f w b
  exact encode_time (L := fun v => deadlines (f v)) ⟨access k h p⟩ (small_word f w b)

open Machine
section
variable {Q A G : Type} [Fintype Q] [Fintype A] [Fintype G]
  [DecidableEq Q] [DecidableEq A] [DecidableEq G] [Canon.Indexer Q] [Canon.Indexer A] [Canon.Indexer G]
  [Nonempty Q] (M : Program Q A G) (c d : ℕ)
noncomputable def board (v : Word) := calendarOfCNF (source M c d v)
lemma board_small : Small List.length (fun v => size (board M c d v)) :=
  ((Small.const 600).mul ((source_bound M c d).add (Small.const 1))).mono (fun _ => calendar_linear _)
lemma compile_daily (p : Nonempty (DailyAccess (fun v => Free.ordinary (board M c d v)))) :
    PolyTime (compiler M c d) :=
  daily_time p ((board_small M c d).chain (domains.names.compose (board M c d)))
    ((board_small M c d).chain (domains.spanBound.compose (board M c d)))
end

def JobTime := ∀ {Q A G : Type} [Fintype Q] [Fintype A] [Fintype G]
    [DecidableEq Q] [DecidableEq A] [DecidableEq G] [Canon.Indexer Q] [Canon.Indexer A] [Canon.Indexer G]
    [Nonempty Q] (M : Program Q A G) (c d : ℕ),
      Nonempty (DailyAccess (fun v => Free.ordinary (board M c d v)))

theorem sufficient_jobs (h : JobTime) : Complete PW := by
  apply sufficient
  intro Q A G _ _ _ _ _ _ _ _ _ _ M c d
  exact compile_daily M c d (h M c d)
end Loop
#print axioms Loop.daily_time
#print axioms Loop.sufficient_jobs
