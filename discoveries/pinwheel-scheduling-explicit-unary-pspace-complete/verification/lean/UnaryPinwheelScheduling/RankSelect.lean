import UnaryPinwheelScheduling.RankScan
open UnaryPinwheel Canon Canon.Indexer PolyBridge
namespace Loop
variable {β : Type} [Fintype β] [Indexer β] {v : Word} {t : Term Unit} {n : Term Empty}
def seek (n : Term Empty) (t : Term Unit) : Term Unit :=
  .loop (closed n) (closed n) (.lit 0)
    (.cond (app t idx) (.cond (different old (before t idx)) acc idx) acc)

lemma ScanKeys.seek_ok (p : ScanKeys β v t (eval v Empty.elim n)) (j : Fin (Fintype.card β)) :
    eval v (fun _ => j.val) (seek n t) = indexKey ((rank β).symm j) := by
  let d := indexKey ((rank β).symm j)
  have hd : d < eval v Empty.elim n := p.bound _
  let x := fun _ : Unit => j.val
  suffices d < eval v x (closed n) → eval v x (seek n t) = d by
    exact this (by rwa [closed_ok])
  unfold seek
  apply invariant _ _ _ _ _ _ (fun i z => d < i → z = d)
  · omega
  intro i hi z hz hl
  rw [closed_ok] at hi
  have ho : eval v (frame x i z) old = j.val := rfl
  simp only [closed_ok,ev_cond,app_ok,ev_idx,ev_acc,different,ev_op,op_add,op_sub,
    before_ok,ho,chooseNat]
  by_cases he : i = d
  · subst i
    have ha := (p.test d hd).mpr ⟨_, rfl⟩
    rw [ite_eq_right ha]
    have hc : (keys v t d).card = j.val := p.below j
    rw [hc,ite_eq_left (by omega)]
    omega
  have hx := hz (by omega)
  by_cases h : eval v (fun _ => i) t = 0
  · rw [ite_eq_left h];omega
  obtain ⟨a,ha⟩ := (p.test i hi).mp h
  have hc : (keys v t i).card = (rank β a).val := by simpa [ha] using p.below (rank β a)
  have neq : (rank β a).val ≠ j.val := by
    intro q
    have hh : a = (rank β).symm j := by rw [← Fin.ext q,Equiv.symm_apply_apply]
    exact he (ha.symm.trans (congrArg indexKey hh))
  rw [ite_eq_right h,hc,ite_eq_right (by omega)]
  omega

open Free
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000
local instance jobIndex (c : PrescribedCalendar) : Indexer (All c) := by
  unfold All; infer_instance
structure JobCodes (C : Word → PrescribedCalendar) where
  capTerm : Term Empty
  valid : Term Unit
  width : Term Empty
  period : Term Unit
  shift : Term Unit
  scan : ∀ v, ScanKeys (All (C v)) v valid (eval v Empty.elim capTerm)
  width_ok : ∀ v, eval v Empty.elim width = Win.W (C v)
  period_ok : ∀ v (a : All (C v)), eval v (fun _ => indexKey a) period = span a
  shift_ok : ∀ v (a : All (C v)), eval v (fun _ => indexKey a) shift = delta a

def JobCodes.daily {C : Word → PrescribedCalendar} (r : JobCodes C) :
    DailyAccess (fun v => ordinary (C v)) where
  m := before r.valid r.capTerm
  w := r.width
  b := app r.period (seek r.capTerm r.valid)
  d := app r.shift (seek r.capTerm r.valid)
  hm v := (before_ok ..).trans (r.scan v).all
  hw := r.width_ok
  hb v i := by
    change Fin (Fintype.card (All (C v))) at i
    rw [app_ok,(r.scan v).seek_ok i]
    exact r.period_ok _ _
  hd v i := by
    change Fin (Fintype.card (All (C v))) at i
    rw [app_ok,(r.scan v).seek_ok i]
    exact r.shift_ok _ _

open Machine
def CodeTime := ∀ {Q A G : Type} [Fintype Q] [Fintype A] [Fintype G]
    [DecidableEq Q] [DecidableEq A] [DecidableEq G] [Canon.Indexer Q] [Canon.Indexer A] [Canon.Indexer G]
    [Nonempty Q] (M : Program Q A G) (c d : ℕ), Nonempty (JobCodes (board M c d))

theorem sufficient_codes (h : CodeTime) : Complete PW := by
  apply sufficient_jobs
  intro Q A G _ _ _ _ _ _ _ _ _ _ M c d
  obtain ⟨r⟩ := h M c d
  exact ⟨r.daily⟩
end Loop
#print axioms Loop.ScanKeys.seek_ok
#print axioms Loop.sufficient_codes
