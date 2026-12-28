import ScalarMpc.Series
namespace ScalarMpc.Register
noncomputable section
open Clock ClockBridge GuardedSystem Effective

variable {N : ℕ} (T : Plan N) (vp : T.envelope.ValidClockParams) (A : Type) [Fintype A]
def Plan.atN (n : ℕ) := T.system vp (Stack.param A n) (Stack.param_unit A n)
def Plan.sp (n : ℕ) := T.spec (Stack.param A n)

lemma Plan.effectiveF : Series AffOK (fun n => (T.atN vp A n).F) := by
  exact Series.fixedFlat (List.finRange (N+1)) (fun n => (T.sp A n).Fpieces vp.tau)
    (fun i => effective_local N i.val vp.tau (T.phase i).β (T.phase i).Q (parameter A))

lemma Plan.effectiveJ : Series AffOK (fun n => (T.atN vp A n).J) := by
  have e : Series AffOK (fun n =>
      (List.finRange (N+1)).flatMap ((T.sp A n).JextraPieces vp.tau)) :=
    Series.fixedFlat _ _ (fun i =>
      effective_local N i.val vp.tau (T.phase i).β (T.phase i).J (parameter A))
  have b : Series AffOK (fun n => (T.sp A n).allBoxComps vp.tau vp.R vp.eps) := by
    unfold PhaseSpec.allBoxComps
    apply Series.fixedFlat
    intro i
    exact effective_boxes (effective_local N i.val vp.tau (T.phase i).β (T.phase i).Q
      (parameter A)) (cval N i.val) vp.R vp.eps
  exact ((T.effectiveF vp A).append e).append b

lemma Plan.effectiveRows (m : ℕ) (s lam : ℚ) :
    Series RowOK (fun n => dataRows (T.atN vp A n) m s lam) := by
  let H := (T.envelope.toGuardedSystem vp).H.map (Aff2.translate m)
  have ha := (effective_translate (T.effectiveF vp A) m).flat
    (Q := RowOK) (fun _ f => H.map (rowA s f))
    (fun _ hf => Series.fixedMap H _ (fun g => effective_A hf s g))
  have hb := (effective_translate (T.effectiveJ vp A) m).flat
    (Q := RowOK) (fun _ f => H.map (rowB s f))
    (fun _ hf => Series.fixedMap H _ (fun g => effective_B hf s g))
  have hc : Series RowOK (fun _ => H.map (rowC s)) :=
    Series.fixed _ (fun r i => const (r i))
  exact Series.cons (a := fun _ => rowLam lam) (fun i => const _) ((ha.append hb).append hc)

end
end ScalarMpc.Register
