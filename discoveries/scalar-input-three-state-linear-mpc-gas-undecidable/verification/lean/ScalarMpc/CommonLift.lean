import ScalarMpc.Transfer
import ScalarMpc.CommonClock
namespace ScalarMpc.Register
open GuardedSystem Clock ClockBridge
noncomputable section
variable {G E : GuardedSystem} {v : ℚ} {N : ℕ}

def Hull.params (h : Hull G E v) (q : E.ValidParams) : G.ValidParams where
  η := q.η
  lam := q.lam
  L₀ := q.L₀
  s := q.s
  g1 := q.g1
  g2 := q.g2
  g3 := q.g3
  hg1_mem := (h.A0 _).mpr q.hg1_mem
  hg2_mem := by rw [h.C]; exact q.hg2_mem
  hg3_mem := (h.B0 _).mpr q.hg3_mem
  hη_pos := q.hη_pos
  hη_lt := q.hη_lt
  hlam_pos := q.hlam_pos
  h6lam_lt := q.h6lam_lt
  hL₀_ge := q.hL₀_ge
  hlamL₀ := q.hlamL₀
  hA0_trail := fun r hr => q.hA0_trail r ((h.A0 r).mp hr)
  hA0_L1 := fun r hr => q.hA0_L1 r ((h.A0 r).mp hr)
  hB0_pos := fun r hr => q.hB0_pos r ((h.B0 r).mp hr)
  hB0_L1 := fun r hr => q.hB0_L1 r ((h.B0 r).mp hr)
  hC0_pos := by rw [h.C]; exact q.hC0_pos
  hC0_L1 := by rw [h.C]; exact q.hC0_L1
  hden := h.den q.hden
  hA_dev := by
    rw [h.H]
    intro f hf g hg
    obtain ⟨x,hx,y,hy,e⟩ := h.F.fwd f hf
    apply ((e.A h.w q.s g).sub (rowA 0 f g)).dev
    · rw [← e.1.A g]; exact q.hA_dev _ hx _ hg
    · rw [← e.2.1.A g]; exact q.hA_dev _ hy _ hg
  hB_dev := by
    rw [h.H]
    intro f hf g hg
    obtain ⟨x,hx,y,hy,e⟩ := h.J.fwd f hf
    have d := e.B h.w (q.hden.2.2 x hx g hg) (q.hden.2.2 y hy g hg)
    apply (d.sub (rowB 0 f g)).dev
    · rw [← e.1.B g]; exact q.hB_dev _ hx _ hg
    · rw [← e.2.1.B g]; exact q.hB_dev _ hy _ hg
  hC_dev := by rw [h.H]; exact q.hC_dev
  hfwd_e1 := by
    intro l hl f hf g hg
    refine h.forward q.hden.1 0
      (((h.spreadB q.hden).append (h.spreadC _)).cons (rowLam q.lam))
      (h.spreadA _) ?_ l hl _ (List.mem_flatMap.mpr ⟨f,hf,List.mem_map.mpr ⟨g,hg,rfl⟩⟩)
    intro k hk r hr
    obtain ⟨a,ha,hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr'
    exact q.hfwd_e1 _ hk _ ha _ hb
  hfwd_e3 := by
    intro l hl f hf g hg
    refine h.forward q.hden.1 2
      (((h.spreadA _).append (h.spreadC _)).cons (rowLam q.lam))
      (h.spreadB q.hden) ?_ l hl _ (List.mem_flatMap.mpr ⟨f,hf,List.mem_map.mpr ⟨g,hg,rfl⟩⟩)
    intro k hk r hr
    obtain ⟨a,ha,hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr'
    exact q.hfwd_e3 _ hk _ ha _ hb
  hfwd_e2 := by
    intro l hl g hg
    refine h.forward q.hden.1 1
      (((h.spreadA _).append (h.spreadB q.hden)).cons (rowLam q.lam))
      (h.spreadC _) ?_ l hl _ (List.mem_map.mpr ⟨g,hg,rfl⟩)
    intro k hk r hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    exact q.hfwd_e2 _ hk _ hb

lemma Plan.hull (T : Plan N) (vp : T.envelope.ValidClockParams) (hv : Weight v) :
    Hull (T.system vp v hv) (T.envelope.toGuardedSystem vp) v := by
  have f := cover_flat (List.finRange (N+1)) (T.coverF v vp.tau)
  have e := cover_flat (List.finRange (N+1)) (T.coverE v vp.tau)
  have b := cover_flat (List.finRange (N+1)) (fun i =>
    (T.coverF v vp.tau i).boxes (cval N i.val) vp.R vp.eps)
  exact ⟨hv,f,(f.append e).append b,rfl,rfl⟩

def dataRows (G : GuardedSystem) (m : ℕ) (s lam : ℚ) := (G.translate m).allRows s lam

theorem Machine.uniformMPC {S A I J : Type} [Fintype A] [Fintype S]
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (M : Machine S A I J) :
    ∃ (N : ℕ) (T : Plan N) (vp : T.envelope.ValidClockParams) (m : ℕ) (s lam : ℚ),
      ∀ n, let G := T.system vp (Stack.param A n) (Stack.param_unit A n)
           let rows := dataRows G m s lam
           ∃ h : rows ≠ [], (mkMPC rows h).Realizes (step (maxRow rows h)) ∧
             (IsGAS (step (maxRow rows h)) ↔ ¬ Orbit (M.Step n)) := by
  obtain ⟨N,T,vp,he⟩ := M.commonClock
  let E := T.envelope.toGuardedSystem vp
  obtain ⟨m,_,hn⟩ := E.exists_negIntercepts_translate
  obtain ⟨q,_,_⟩ := (E.translate m).exists_validParams hn
  refine ⟨N,T,vp,m,q.s,q.lam,fun n => ?_⟩
  let G := T.system vp (Stack.param A n) (Stack.param_unit A n)
  have hh := (T.hull vp (Stack.param_unit A n)).translate m
  refine ⟨(G.translate m).allRows_ne _ _,mkMPC_realizes _ _,?_⟩
  exact ((G.translate m).isGAS_iff_no_survivor (hh.neg hn) (hh.params q)).trans
    (not_congr ((G.translate_hasSurvivor_iff m).trans (he n)))

end
end ScalarMpc.Register
