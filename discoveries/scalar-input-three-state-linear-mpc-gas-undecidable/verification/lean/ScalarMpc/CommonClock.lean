import ScalarMpc.Envelope
namespace ScalarMpc.Register
open Clock ClockBridge
noncomputable section
variable {N : ℕ} {v : ℚ}

def mix (v : ℚ) (a b : ℝ) : ℝ := (1-(v:ℝ))*a + (v:ℝ)*b

lemma mix_lt (hv : v ∈ Set.Icc (0:ℚ) 1) {a b c d : ℝ} (h : a < c) (k : b < d) :
    mix v a b < mix v c d := by
  have hv₀ : 0 ≤ (v:ℝ) := by exact_mod_cast hv.1
  have hv₁ : (v:ℝ) ≤ 1 := by exact_mod_cast hv.2
  unfold mix
  rcases hv₀.eq_or_lt with he|he
  · rw [← he]; simpa
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (by linarith))
    (mul_lt_mul_of_pos_left k he)

lemma mix_const (v : ℚ) (a : ℝ) : mix v a a = a := by unfold mix; ring

lemma Blend.eval {x y z : Aff2} (h : Blend v x y z) (p : Pt) :
    z.eval p = mix v (x.eval p) (y.eval p) := by
  simp only [Aff2.eval,h.1.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2,mix]
  push_cast; ring

lemma eval_mix (g : Aff2) (v : ℚ) (a b c : ℝ) :
    g.eval (a,mix v b c) = mix v (g.eval (a,b)) (g.eval (a,c)) := by
  unfold Aff2.eval mix; dsimp; ring

lemma Cover.compare {L K L' K' : List Aff2} (hv : v ∈ Set.Icc (0:ℚ) 1)
    (h : Cover v L K) (h' : Cover v L' K') {p : Pt}
    (hs : ∀ f ∈ K, ∀ g ∈ K', g.eval p < f.eval p) :
    ∀ f ∈ L, ∀ g ∈ L', g.eval p < f.eval p := by
  intro f hf g hg
  obtain ⟨x,hx,y,hy,he⟩ := h.fwd f hf
  obtain ⟨u,hu,w,hw,he'⟩ := h'.fwd g hg
  rw [he.eval,he'.eval]
  exact mix_lt hv (hs x hx u hu) (hs y hy w hw)

def Plan.params (T : Plan N) (vp : T.envelope.ValidClockParams)
    (v : ℚ) (hv : v ∈ Set.Icc (0:ℚ) 1) : (T.spec v).ValidClockParams where
  R := vp.R
  eps := vp.eps
  tau := vp.tau
  hR_pos := vp.hR_pos
  hR_sep := vp.hR_sep
  heps_pos := vp.heps_pos
  htau_pos := vp.htau_pos
  hbox_slopes := by
    intro i f hf b hb
    have h := (T.coverF v vp.tau i).boxes (cval N i.val) vp.R vp.eps
    obtain ⟨x,hx,_,_,he⟩ := h.fwd b (List.mem_flatMap.mpr ⟨f,hf,hb⟩)
    obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp hx
    rw [← he.1.1,← he.1.2]
    exact vp.hbox_slopes i r hr x hx
  hsep_F := by
    intro j f hf i hi g hg p hp
    have h := ((T.coverF v vp.tau i).append (T.coverE v vp.tau i)).append
      ((T.coverF v vp.tau i).boxes (cval N i.val) vp.R vp.eps)
    exact Cover.compare hv (T.coverF v vp.tau j) h
      (fun x hx y hy => vp.hsep_F j x hx i hi y hy p hp) f hf g hg
  hsep_H := by
    intro j f hf i hi p hp
    obtain ⟨x,hx,y,hy,he⟩ := (T.coverF v vp.tau j).fwd f hf
    rw [he.eval,eval_mix,eval_mix]
    exact mix_lt hv (vp.hsep_H j x hx i hi p hp) (vp.hsep_H j y hy i hi p hp)
  hnext_box := by
    intro j f hf p hp
    obtain ⟨x,hx,y,hy,he⟩ := (T.coverF v vp.tau j).fwd f hf
    have h := abs_lt.mp (vp.hnext_box j x hx p hp)
    have k := abs_lt.mp (vp.hnext_box j y hy p hp)
    rw [he.eval,abs_lt]
    let a := (cval N (j.val+1):ℝ)
    let d := (PhaseSpec.minSep N:ℝ)/3
    have l : mix v (a-d) (a-d) < mix v (x.eval p) (y.eval p) :=
      mix_lt hv (by unfold a d; linarith [h.1]) (by unfold a d; linarith [k.1])
    have r : mix v (x.eval p) (y.eval p) < mix v (a+d) (a+d) :=
      mix_lt hv (by unfold a d; linarith [h.2]) (by unfold a d; linarith [k.2])
    rw [mix_const] at l r
    unfold a d at l r
    constructor <;> linarith

def survives (G : GuardedSystem) := ∃ a : Pt, ∀ t : ℕ, G.D (G.U^[t] a)

def Plan.system (T : Plan N) (vp : T.envelope.ValidClockParams)
    (v : ℚ) (hv : v ∈ Set.Icc (0:ℚ) 1) :=
  (T.spec v).toGuardedSystem (T.params vp v hv)

theorem Machine.commonClock {S A I J : Type} [Fintype A] [Fintype S]
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (M : Machine S A I J) :
    ∃ (N : ℕ) (T : Plan N) (vp : T.envelope.ValidClockParams),
      ∀ n, survives (T.system vp (Stack.param A n) (Stack.param_unit A n)) ↔ Orbit (M.Step n) := by
  obtain ⟨N,T,R,hR,hb,he⟩ := M.uniform
  obtain ⟨vp,hvp⟩ := T.envelope.exists_validClockParams_with_bound R hR
  refine ⟨N,T,vp,fun n => ?_⟩
  let v := Stack.param A n
  have hv := Stack.param_unit A n
  exact ((T.spec v).hasSurvivor_iff_hasBoundedCyclicRun (T.params vp v hv)).trans
    (((T.spec v).hasBoundedCyclicRun_iff_hasCyclicRun (T.params vp v hv) R hvp
      (fun x hx => hb v hv x (fun t => (hx t).2) (fun t => (hx t).1))).trans (he n))

end
end ScalarMpc.Register
