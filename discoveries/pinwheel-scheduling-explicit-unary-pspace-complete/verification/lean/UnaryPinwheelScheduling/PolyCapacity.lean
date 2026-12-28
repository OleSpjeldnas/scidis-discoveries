import UnaryPinwheelScheduling.PolyTally
noncomputable section
namespace PolyBridge.Free.Recovery
open UnaryPinwheel Win Solid
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {c : PrescribedCalendar} (R : Recovery c)

def vacant (x : Name c) (r : Hue c) (k : ℤ) := mark (R.clear x (sample r k))
def supply (x : Name c) (r : Hue c) (N : ℕ) (s : ℤ) :=
  ∑ i ∈ Finset.range N, R.vacant x r (s+i)
def gap (N : ℕ) (x : Name c) := N - fixedSum N x

def activeCopies (x : Name c) (k : ℤ) := {a : Copy x // k ≡ R.S.θ (rigidJob a) [ZMOD (oldP a:ℤ)]}
instance (x : Name c) (k : ℤ) : Fintype (R.activeCopies x k) := by
  unfold activeCopies; infer_instance
def privateMap (x : Name c) (k : ℤ) (a : R.activeCopies x k) := R.priv x (rigidJob a.val)
lemma privateMap_inj {x : Name c} {r : Hue c} (h : R.admissible x r) (k : ℤ) :
    Function.Injective (R.privateMap x k) := by
  intro a b he
  exact Subtype.ext (R.private_inj (t:=sample r k) (by rwa [sample_hue])
    ((R.hit_sample r k a.val).mpr a.2) ((R.hit_sample r k b.val).mpr b.2) he)

lemma quantity_card (x : Name c) (k : ℤ) :
    R.quantity x k = Fintype.card (R.activeCopies x k) := sum_mark _
lemma local_bound {x : Name c} {r : Hue c} (h : R.admissible x r) (k : ℤ) :
    R.quantity x k + P c x * R.vacant x r k ≤ P c x := by
  unfold vacant
  by_cases g : R.clear x (sample r k)
  · have e : R.quantity x k = 0 :=
      Finset.sum_eq_zero fun a _ => unmarked fun ha => R.no_clear g ((R.hit_sample r k a).mpr ha)
    rw [e,marked g,mul_one,zero_add]
  · rw [unmarked g,mul_zero,add_zero,quantity_card]
    exact (Fintype.card_le_of_injective _ (R.privateMap_inj h k)).trans (Fintype.card_fin _).le

lemma integrated {x : Name c} {r : Hue c} {N : ℕ} (hN : Total c N) (s : ℤ) :
    (∑ i ∈ Finset.range N, (R.quantity x (s+i) + P c x * R.vacant x r (s+i))) =
      P c x * (fixedSum N x + R.supply x r N s) := by
  rw [Finset.sum_add_distrib,← Finset.mul_sum,R.quantity_sum hN,mul_add];rfl

theorem budget {N : ℕ} (hN : Total c N) (x : Name c) (r : Hue c) (s : ℤ) :
    R.supply x r N s ≤ gap N x := by
  by_cases h : R.admissible x r
  · have ht := Finset.sum_le_sum (s:=Finset.range N) fun i _ => R.local_bound h (s+i)
    rw [R.integrated hN,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_comm N] at ht
    have := Nat.le_of_mul_le_mul_left ht (pp c x).pos
    unfold gap;omega
  · have he : R.supply x r N s = 0 :=
      Finset.sum_eq_zero fun i _ => unmarked fun g => h ⟨_,g,sample_hue ..⟩
    rw [he];exact Nat.zero_le _

lemma exact_at {N : ℕ} (hN : Total c N) (hp : 0 < N)
    {x : Name c} {r : Hue c} (h : R.admissible x r) (s : ℤ)
    (e : R.supply x r N s = gap N x) :
    R.quantity x s + P c x * R.vacant x r s = P c x := by
  have he : (∑ i ∈ Finset.range N, (R.quantity x (s+i) + P c x * R.vacant x r (s+i))) =
      ∑ _i ∈ Finset.range N, P c x := by
    rw [R.integrated hN,e,gap,Nat.add_sub_of_le (guide_bound hN x),Finset.sum_const,
      Finset.card_range,smul_eq_mul,mul_comm]
  simpa using (Finset.sum_eq_sum_iff_of_le (s:=Finset.range N) (fun i _ => R.local_bound h (s+i))).mp he 0
    (Finset.mem_range.mpr hp)

def coloring (f : Name c → Hue c) := ∀ x t, R.clear x t → tint c t = f x
lemma pointwise (r : Hue c) (k : ℤ) : R.demand r k ≤ ∑ x, R.vacant x r k := by
  unfold demand vacant clear
  rw [sum_mark,sum_mark]
  exact R.capacity _
lemma volume_bound {N : ℕ} (hN : Total c N) (r : Hue c) (s : ℤ) :
    R.volume N r ≤ ∑ x, R.supply x r N s := by
  rw [← R.demand_sum hN r s]
  unfold supply
  rw [Finset.sum_comm (s:=Finset.univ)]
  exact Finset.sum_le_sum fun i _ => R.pointwise r (s+i)
lemma colored_bound {N : ℕ} (hN : Total c N) {f : Name c → Hue c} (hf : R.coloring f)
    (r : Hue c) (s : ℤ) (x : Name c) :
    R.supply x r N s ≤ if f x = r then gap N x else 0 := by
  split
  · exact R.budget hN x r s
  · rename_i hn
    exact le_of_eq (Finset.sum_eq_zero fun i _ => unmarked fun h =>
      hn ((hf x _ h).symm.trans (sample_hue ..)))
end PolyBridge.Free.Recovery

#print axioms PolyBridge.Free.Recovery.budget
#print axioms PolyBridge.Free.Recovery.exact_at
