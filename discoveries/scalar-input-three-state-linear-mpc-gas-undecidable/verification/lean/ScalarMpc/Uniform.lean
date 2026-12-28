import ScalarMpc.FamilyGates
import ScalarMpc.Compact
namespace ScalarMpc.Register
open Clock ClockBridge Filter Stack
noncomputable section

structure Plan (N : ℕ) where
  large : 10 ≤ N
  even : Even N
  phase : Fin (N+1) → APhase
  legal : ∀ v i, ((phase i).get v).Admissible N i.val

variable {N : ℕ}
def Plan.spec (T : Plan N) (v : ℚ) : PhaseSpec N :=
  ⟨T.large,T.even,fun i => (T.phase i).get v,T.legal v⟩

theorem uniformAssemble {a : ℚ → Act} (h : Synth a) :
    ∃ (N : ℕ) (T : Plan N) (w : Template),
      ∀ v, Linked (T.spec v) (inst v w) ∧ run N 0 (inst v w) = a v := by
  obtain ⟨C,hC⟩ := h.comp repair_ok.const
  obtain ⟨p,hp,hN,hp'⟩ := (hC.and (size_large.and (eventually_ge_atTop (C+12)))).exists
  have hspace : 0 + C*p + 10 ≤ size p - 2 := by
    unfold size
    have : C*p + 12 ≤ 2*p^2 := by nlinarith
    omega
  obtain ⟨u,hl,hu⟩ := hp 0 (by omega)
  obtain ⟨ha,hb,hc⟩ := pad_info hN (show 10 ≤ size p-2-u.length by omega)
  let z := u ++ (pad (size p-2-u.length)).map freeze
  have hz : z.length = size p-2 := by
    unfold z; rw [List.length_append,List.length_map,hb]; omega
  let w := z ++ trailer.map freeze
  have hw : w.length = size p+1 := by
    unfold w
    rw [List.length_append,List.length_map,hz,show trailer.length = 3 by rfl]; omega
  have hadm (v : ℚ) : ∀ i (hi : i < (inst v w).length),
      (inst v w)[i].Admissible (size p) i := by
    unfold w
    rw [inst_append,inst_freeze]
    apply trailing_adm hN
    · unfold z
      rw [inst_append,inst_freeze]
      exact ordinary_append (hu v).1 ha
    · rw [inst_length,hz]
  let T : Plan (size p) := ⟨hN,size_even p,fun i => w[i.val]'(by omega),by
    intro v i
    have h' := hadm v i.val (by rw [inst_length,hw]; exact i.isLt)
    simpa only [inst,List.getElem_map] using h'⟩
  refine ⟨size p,T,w,fun v => ⟨⟨by rw [inst_length,hw],?_⟩,?_⟩⟩
  · intro i hi hi'
    simp only [inst,List.getElem_map]; rfl
  · unfold w z
    rw [inst_append,inst_append,inst_freeze,inst_freeze,run_append,run_append,
      (hu v).2,hc,comp_skip,assoc,cancel,comp_skip]

def Fits (T : Plan N) (R : ℝ) :=
  ∀ v : ℚ, v ∈ Set.Icc (0:ℚ) 1 → ∀ x : ℕ → Pt, Moves (T.spec v) x →
    (∀ t, (atTime (T.spec v) t).ok (x t)) →
    ∀ t, |(x t).2 + (x t).1| ≤ R ∧ |(x t).2| ≤ R

theorem Machine.uniform {S A I J : Type} [Fintype A] [Fintype S]
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (M : Machine S A I J) :
    ∃ (N : ℕ) (T : Plan N) (R : ℝ), 0 ≤ R ∧ Fits T R ∧
      ∀ n, (T.spec (param A n)).HasCyclicRun ↔ Orbit (M.Step n) := by
  obtain ⟨a,ha,⟨K,hK,hb⟩,he⟩ := M.synth
  obtain ⟨N,T,w,hw⟩ := uniformAssemble ha
  obtain ⟨R,hR,hb'⟩ := sharedBound (fun v => (hw v).1) hK
    (fun v => by rw [(hw v).2]; exact hb v)
  refine ⟨N,T,R,hR,hb',fun n => ?_⟩
  rw [runs_iff _ (hw _).1,(hw _).2,he]

end
end ScalarMpc.Register
