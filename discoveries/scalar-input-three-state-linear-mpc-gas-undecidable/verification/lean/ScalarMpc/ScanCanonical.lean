import ScalarMpc.ScanPresentation

namespace ScalarMpc.Register
noncomputable section

/-- Sign and magnitude limbs with the canonical positive denominator. -/
def canonical (q : ℚ) : Numeral := (q.num.toNat,(-q.num).toNat,q.den)

def inputCode (D : MPCInstance) := Encodable.encode (D.m,(entries D).map canonical)

lemma canonical_value (x : Numeral) (hp : proper x)
    (hr : (x.1+x.2.1).Coprime x.2.2) : canonical (value x) = x := by
  obtain ⟨a,b,d⟩ := x
  change (a = 0 ∨ b = 0) ∧ 0 < d at hp
  change (a+b).Coprime d at hr
  have hd : 0 < (d : ℤ) := by omega
  have hc : ((a:ℤ)-b).natAbs.Coprime (d : ℤ).natAbs := by
    rw [show ((a:ℤ)-b).natAbs = a+b by omega,Int.natAbs_natCast]
    exact hr
  have hv : value (a,b,d) = (↑((a:ℤ)-b) / ↑(d:ℤ) : ℚ) := by simp [value]
  have hnum := Rat.num_div_eq_of_coprime hd hc
  have hden := Rat.den_div_eq_of_coprime hd hc
  rw [hv]
  simp only [canonical,hnum,Prod.mk.injEq]
  omega

lemma code_eq {D : MPCInstance} {k : ℕ} (hp : Presents k D) (hr : Reduced k) :
    inputCode D = k := by
  obtain ⟨q,rfl,hq,he⟩ := hp
  obtain ⟨m,w,e,hw⟩ := hr
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Encodable.encode_injective e)
  unfold inputCode
  have eq : q.map (canonical ∘ value) = q.map id :=
    List.map_congr_left fun x h => canonical_value x (hq x h) (hw x h)
  rw [← he,List.map_map,eq,List.map_id]

theorem inputCode_spec (D : MPCInstance) : Presents (inputCode D) D ∧ Reduced (inputCode D) := by
  obtain ⟨_,hk⟩ := has_presentation D
  obtain ⟨hp,hr⟩ := Lowest.recode_spec hk
  rw [code_eq hp hr]
  exact ⟨hp,hr⟩

theorem input_injective : Function.Injective (fun D => binary (inputCode D)) := by
  intro D E h
  have hp := (inputCode_spec D).1
  rw [binary_injective h] at hp
  exact hp.unique (inputCode_spec E).1

namespace Optimizer
variable (D : MPCInstance) (x : Vec3)

lemma closed : IsClosed (D.U x) := by
  unfold MPCInstance.U
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_le
  · fun_prop
  · fun_prop

lemma midpoint {u v : ℝ} (hu : u ∈ D.U x) (hv : v ∈ D.U x) :
    (u+v)/2 ∈ D.U x := by
  intro i
  linarith [hu i,hv i]

lemma strict {u v : ℝ} (hne : u ≠ v) :
    2 * D.cost x ((u+v)/2) < D.cost x u + D.cost x v := by
  have hs (a b : ℝ) : 2 * (a+b*((u+v)/2))^2 ≤ (a+b*u)^2 + (a+b*v)^2 := by
    linarith [sq_nonneg (b*(u-v))]
  let a (i : Fin 3) := ∑ j : Fin 3, (D.A i j : ℝ) * x j
  have h (i : Fin 3) : 2 * (D.plant x ((u+v)/2) i)^2 ≤
      (D.plant x u i)^2 + (D.plant x v i)^2 := hs (a i) (D.b i)
  unfold MPCInstance.cost euclNormSq
  linarith [h 0,h 1,h 2,sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

/-- On any promised input a feasible point bounds the search for a
minimum. A feasible midpoint then rules out tied minima. -/
theorem exists_min : ∃ u, D.IsUniqueMinimizer x u := by
  obtain ⟨w,hw⟩ := D.feasible x
  let r := Real.sqrt (D.cost x w)
  have bound (u : ℝ) (h : D.cost x u ≤ D.cost x w) : u ∈ Set.Icc (-r) r := by
    have hsq : u^2 ≤ D.cost x w := by
      apply le_trans _ h
      unfold MPCInstance.cost
      linarith [euclNormSq_nonneg x,euclNormSq_nonneg (D.plant x u)]
    exact abs_le.mp (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
  have hc : Continuous (D.cost x) := by
    unfold MPCInstance.cost euclNormSq MPCInstance.plant
    fun_prop
  have compact := (isCompact_Icc (a := -r) (b := r)).inter_right (closed D x)
  obtain ⟨u,hu,hmin⟩ := compact.exists_isMinOn ⟨w,bound w le_rfl,hw⟩ hc.continuousOn
  have least (v : ℝ) (hv : v ∈ D.U x) : D.cost x u ≤ D.cost x v := by
    rcases le_total (D.cost x v) (D.cost x w) with h|h
    · exact hmin ⟨bound v h,hv⟩
    · exact le_trans (hmin ⟨bound w le_rfl,hw⟩) h
  refine ⟨u,hu.2,fun v hv hn => ?_⟩
  linarith [least _ (midpoint D x hv hu.2), strict D x hn]

end Optimizer

def feedback (D : MPCInstance) (x : Vec3) := Classical.choose (Optimizer.exists_min D x)
def closedLoop (D : MPCInstance) (x : Vec3) := D.plant x (feedback D x)

theorem closedLoop_spec (D : MPCInstance) : D.Realizes (closedLoop D) :=
  ⟨feedback D,fun x => Classical.choose_spec (Optimizer.exists_min D x),fun _ => rfl⟩

lemma loop_eq {D : MPCInstance} {T : Vec3 → Vec3} (h : D.Realizes T) : closedLoop D = T :=
  (unique_closed_loop rfl (inputCode_spec D).1 (inputCode_spec D).1 (closedLoop_spec D) h).2

theorem canonical_reduction :
    ∃ (g : ℕ → ℕ) (m : ℕ), Primrec g ∧ ∀ e, ∃ D : MPCInstance,
      inputCode D = g e ∧ D.m = m ∧ (∀ i, D.h i = 0) ∧ (∀ i, D.d i = -1) ∧
      D.b = ![0,0,1] ∧ (IsGAS (closedLoop D) ↔ Source.Reports e) := by
  obtain ⟨g,m,hg,h⟩ := scalar_mpc_reduced
  refine ⟨g,m,hg,fun e => ?_⟩
  obtain ⟨D,T,hp,hr,hm,ht,hh,hd,hb,he⟩ := h e
  exact ⟨D,code_eq hp hr,hm,hh,hd,hb,by rw [loop_eq ht]; exact he⟩

/-- Only the promised rational data are quantified as a counterexample.
The input bits and the actual closed-loop map are functions of those data. -/
theorem scalar_mpc :
    ∃ m : ℕ, 0 < m ∧ ∀ (Q A : Type) [Fintype Q] [Fintype A] (M : BinaryTM Q A),
      ∃ D : MPCInstance, D.m = m ∧ (∀ i, D.h i = 0) ∧ (∀ i, D.d i = -1) ∧
        D.b = ![0,0,1] ∧ ¬ ∃ b, M.Returns (inputCode D) b ∧ (b = true ↔ IsGAS (closedLoop D)) := by
  obtain ⟨m,hm,h⟩ := scalar_mpc_turing
  refine ⟨m,hm,fun Q A _ _ M => ?_⟩
  obtain ⟨k,D,T,hp,hr,hi,ht,hh,hd,hb,he⟩ := h Q A M
  exact ⟨D,hi,hh,hd,hb,by rw [code_eq hp hr,loop_eq ht]; exact he⟩

/-- A many-one reduction on literal source programs, returning exactly the
input bits placed under the head of the decision machine. -/
theorem halting_to_bits :
    ∃ (f : Nat.Partrec.Code → List Bool) (m : ℕ), Primrec f ∧ ∀ c, ∃ D : MPCInstance,
      binary (inputCode D) = f c ∧ D.m = m ∧ (∀ i, D.h i = 0) ∧ (∀ i, D.d i = -1) ∧
      D.b = ![0,0,1] ∧ (IsGAS (closedLoop D) ↔ (c.eval 0).Dom) := by
  obtain ⟨g,m,hg,h⟩ := canonical_reduction
  refine ⟨fun c => binary (g (Encodable.encode c)),m,prim_binary.comp (hg.comp Primrec.encode),fun c => ?_⟩
  obtain ⟨D,hk,hm,hh,hd,hb,he⟩ := h (Encodable.encode c)
  exact ⟨D,congrArg binary hk,hm,hh,hd,hb,he.trans (Source.exact_code c)⟩

end
end ScalarMpc.Register
#print axioms ScalarMpc.Register.inputCode_spec
#print axioms ScalarMpc.Register.input_injective
#print axioms ScalarMpc.Register.Optimizer.exists_min
#print axioms ScalarMpc.Register.closedLoop_spec
#print axioms ScalarMpc.Register.canonical_reduction
#print axioms ScalarMpc.Register.scalar_mpc
#print axioms ScalarMpc.Register.halting_to_bits
