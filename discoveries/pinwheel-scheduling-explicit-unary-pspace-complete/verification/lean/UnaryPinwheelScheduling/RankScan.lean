import UnaryPinwheelScheduling.FinalStage
open UnaryPinwheel Canon Canon.Indexer
namespace Loop

variable {α β : Type} [Fintype β] [Indexer β] (v : Word)
lemma increasing (β : Type) [Fintype β] [Indexer β] :
    StrictMono (fun i => indexKey ((rank β).symm i)) := by
  let _ : LinearOrder β := LinearOrder.lift' indexKey inj
  intro i j hij
  exact (Finset.univ.orderIsoOfFin (Finset.card_univ (α:=β))).strictMono hij

def before (t : Term Unit) (n : Term α) : Term α :=
  .loop n n (.lit 0) (.cond (app t idx) (plusOne acc) acc)

def keys (t : Term Unit) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i => eval v (fun _ => i) t ≠ 0)

lemma before_ok (x : α → ℕ) (t : Term Unit) (n : Term α) :
    eval v x (before t n) = (keys v t (eval v x n)).card := by
  unfold before
  apply invariant _ _ _ _ _ _ (fun i z => z = (keys v t i).card)
  · simp [keys]
  intro i hi z hz
  have hb : z ≤ i := hz.le.trans ((Finset.card_filter_le _ _).trans (Finset.card_range i).le)
  have fresh : i ∉ keys v t i := fun h => (lt_irrefl i) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  simp only [ev_cond,app_ok,ev_idx,ev_acc,plusOne_ok,chooseNat]
  unfold keys at *
  rw [Finset.range_add_one,Finset.filter_insert]
  by_cases h : eval v (fun _ => i) t = 0
  · rw [ite_eq_left h,ite_eq_right (not_not.mpr h)];omega
  · rw [ite_eq_right h,ite_eq_left h,Finset.card_insert_of_notMem fresh];omega

structure ScanKeys (β : Type) [Fintype β] [Indexer β] (v : Word) (t : Term Unit) (N : ℕ) : Prop where
  bound : ∀ a : β, indexKey a < N
  test : ∀ i < N, eval v (fun _ => i) t ≠ 0 ↔ ∃ a : β, indexKey a = i

namespace ScanKeys
variable {v : Word} {t : Term Unit} {N : ℕ} (p : ScanKeys β v t N)
include p
lemma all : (keys v t N).card = Fintype.card β := by
  rw [← Finset.card_univ]
  symm
  apply Finset.card_bij (fun a _ => indexKey a)
  · exact fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (p.bound a),
      (p.test _ (p.bound a)).mpr ⟨a,rfl⟩⟩
  · exact fun _ _ _ _ e => inj e
  · intro i hi
    obtain ⟨a,ha⟩ := (p.test i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).mp (Finset.mem_filter.mp hi).2
    exact ⟨a,Finset.mem_univ _,ha⟩

lemma below (j : Fin (Fintype.card β)) :
    (keys v t (indexKey ((rank β).symm j))).card = j.val := by
  rw [← Fin.card_Iio]
  symm
  apply Finset.card_bij (fun i _ => indexKey ((rank β).symm i))
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (increasing β (Finset.mem_Iio.mp hi)),
      (p.test _ (p.bound _)).mpr ⟨_,rfl⟩⟩
  · exact fun _ _ _ _ e => (increasing β).injective e
  · intro i hi
    obtain ⟨hr,hg⟩ := Finset.mem_filter.mp hi
    have hl := Finset.mem_range.mp hr
    obtain ⟨a,rfl⟩ := (p.test _ (hl.trans (p.bound _))).mp hg
    refine ⟨rank β a, Finset.mem_Iio.mpr ((increasing β).lt_iff_lt.mp ?_),by simp⟩
    simpa using hl
end ScanKeys
end Loop
#print axioms Loop.ScanKeys.below
