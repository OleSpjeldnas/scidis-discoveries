import UnaryPinwheelScheduling.UContext
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}

def Each (Γ : Ctx) (n : Γ.X → ℕ) (F : Γ.X → ℕ → ℕ) :=
  ∀ {Δ} (m : Map Δ Γ) (i : Δ.X → ℕ), R Δ i → (∀ x, i x < n (m x)) →
    R Δ (fun x => F (m x) (i x))
variable {n : Γ.X → ℕ} {F : Γ.X → ℕ → ℕ}

lemma Each.body (h : Each Γ n F) (hn : R Γ n) :
    ∃ t : Term (Inner Γ.V), (∀ x i, i < n x → ∀ z, eval (Γ.w x) (frame (Γ.env x) i z) t = F x i) ∧
      ∃ b, R Γ b ∧ ∀ x i, i < n x → F x i ≤ b x := by
  let Y := Σ x : Γ.X, Fin (n x)
  let m : Y → Γ.X := Sigma.fst
  let v : Y → ℕ := fun y => y.2.val
  obtain ⟨t,ht⟩ := h (back (Γ:=Γ) m v) v (fresh m v) (fun x => x.2.isLt)
  change Term (Option Γ.V) at t
  let e (x : Γ.X) (i : ℕ) := fun a : Option Γ.V => a.elim i (Γ.env x)
  have hw (x : Γ.X) (i : ℕ) (hi : i < n x) : eval (Γ.w x) (e x i) t = F x i :=
    ht ⟨x,i,hi⟩
  refine ⟨rename some t,fun x i hi z => ?_,?_⟩
  · exact (rename_ok _ (e x i) _ t some (by rintro (_|a) <;> rfl)).trans (hw x i hi)
  obtain ⟨s,hs⟩ := Γ.bound
  obtain ⟨B,⟨d,hd⟩,hb⟩ := poly t
  let g := fun x => eval (Γ.w x) (Γ.env x) s
  have hg : R Γ g := ⟨s,fun _ => rfl⟩
  refine ⟨_,((((length Γ).add hg).add hn).add (k 2)).pow d,fun x i hi => ?_⟩
  rw [← hw x i hi]
  apply (cost ..).trans
  refine (hb ((Γ.w x).length + g x + n x) _ _ (by omega) ?_).trans (hd _)
  rintro (_|a)
  · change i ≤ _;omega
  · exact (hs x a).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

lemma R.sumRange (hn : R Γ n) (h : Each Γ n F) :
    R Γ (fun x => ∑ i ∈ Finset.range (n x), F x i) := by
  obtain ⟨t,ht,b,hb,le⟩ := h.body hn
  obtain ⟨c,hc⟩ := hn.mul hb
  obtain ⟨a,ha⟩ := hn
  refine ⟨.loop a c (.lit 0) (.op .add acc t),fun x => ?_⟩
  dsimp only
  rw [← ha x]
  apply invariant _ _ _ _ _ _ (fun i z => z = ∑ j ∈ Finset.range i, F x j)
  · simp
  intro i hi z hz
  rw [ha] at hi
  rw [ev_op,op_add,ev_acc,ht x i hi,hz,hc]
  rw [← Finset.sum_range_succ]
  apply min_eq_right
  apply (Finset.sum_le_card_nsmul _ _ (b x) ?_).trans
  · simp only [Finset.card_range,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hi
  · intro j hj
    exact le x j (lt_of_lt_of_le (Finset.mem_range.mp hj) hi)

lemma R.supRange (hn : R Γ n) (h : Each Γ n F) :
    R Γ (fun x => (Finset.range (n x)).sup (F x)) := by
  obtain ⟨t,ht,b,⟨c,hc⟩,le⟩ := h.body hn
  obtain ⟨a,ha⟩ := hn
  refine ⟨.loop a c (.lit 0) (.cond (.op .sub t acc) t acc),fun x => ?_⟩
  dsimp only
  rw [← ha x]
  apply invariant _ _ _ _ _ _ (fun i z => z = (Finset.range i).sup (F x))
  · simp
  intro i hi z hz
  rw [ha] at hi
  rw [ev_cond,ev_op,op_sub,ev_acc,ht x i hi,hc,Finset.range_add_one,Finset.sup_insert]
  have ha' : z ≤ b x := hz.le.trans (Finset.sup_le fun j hj =>
    le x j ((Finset.mem_range.mp hj).trans hi))
  have := le x i hi
  rw [← hz, chooseNat]
  split <;> omega

end Loop.U
#print axioms Loop.U.R.sumRange
#print axioms Loop.U.R.supRange
