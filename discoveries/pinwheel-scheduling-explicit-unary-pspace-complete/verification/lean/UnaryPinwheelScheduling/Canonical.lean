import UnaryPinwheelScheduling.PinwheelReplay
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Option
namespace Canon
class Indexer (α : Type) where
  indexKey : α → ℕ
  inj : Function.Injective indexKey

open Indexer
variable {α β : Type}
instance {n} : Indexer (Fin n) := ⟨Fin.val,Fin.val_injective⟩
instance : Indexer Unit := ⟨fun _ => 0,fun x y _ => Subsingleton.elim x y⟩
instance [Indexer α] : Indexer (Option α) where
  indexKey a := Option.elim a 0 (fun x => indexKey x + 1)
  inj := by rintro (_|x) (_|y) h <;> simp [Option.elim] at h ⊢; exact inj h
instance [Indexer α] [Indexer β] : Indexer (α × β) where
  indexKey x := Nat.pair (indexKey x.1) (indexKey x.2)
  inj := by
    intro x y e
    obtain ⟨h,k⟩ := Nat.pair_eq_pair.mp e
    exact Prod.ext (inj h) (inj k)
instance [Indexer α] [Indexer β] : Indexer (α ⊕ β) where
  indexKey := Sum.elim (fun x => Nat.pair 0 (indexKey x)) (fun y => Nat.pair 1 (indexKey y))
  inj := by
    rintro (x|x) (y|y) h <;> simp [Nat.pair_eq_pair] at h ⊢ <;> exact inj h
instance [Indexer α] {P : α → Prop} : Indexer (Subtype P) :=
  ⟨fun x => indexKey x.val,fun _ _ e => Subtype.ext (inj e)⟩
instance [Indexer α] {B : α → Type} [∀ a, Indexer (B a)] : Indexer (Sigma B) where
  indexKey x := Nat.pair (indexKey x.1) (indexKey x.2)
  inj := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    obtain ⟨h,k⟩ := Nat.pair_eq_pair.mp h
    have e : x = y := inj h
    subst y
    exact congrArg (Sigma.mk x) (inj k)

def univ (α : Type) [Fintype α] : ↥(Finset.univ : Finset α) ≃ α where
  toFun := Subtype.val
  invFun x := ⟨x, Finset.mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

def rank (α : Type) [Fintype α] [Indexer α] : α ≃ Fin (Fintype.card α) :=
  letI : LinearOrder α := LinearOrder.lift' indexKey inj
  ((Finset.univ.orderIsoOfFin (Finset.card_univ (α:=α))).toEquiv.trans (univ α)).symm

def values (α : Type) [Fintype α] [Indexer α] : List α :=
  List.ofFn (rank α).symm

theorem complete [Fintype α] [Indexer α] (x : α) : x ∈ values α :=
  List.mem_ofFn.mpr ⟨rank α x,(rank α).symm_apply_apply x⟩

def select (n : ℕ) (p : Fin n → Prop) [DecidablePred p] (h : ∃ i, p i) : Fin n :=
  (Finset.univ.filter p).min' (by obtain ⟨i,hi⟩ := h;exact ⟨i,by simp [hi]⟩)
lemma select_ok (n : ℕ) (p : Fin n → Prop) [DecidablePred p] (h : ∃ i, p i) :
    p (select n p h) := (Finset.mem_filter.mp (Finset.min'_mem ..)).2

open UnaryPinwheel
def vacancy (l : LinkSpec) (v : Fin l.q) : Fin l.k :=
  select l.k (fun e => v ∈ freeSetOf l e) (freeSetOf_cover l v).exists
lemma vacancy_eq (l : LinkSpec) (v : Fin l.q) :
    vacancy l v = (freeSetOf_cover l v).choose :=
  (freeSetOf_cover l v).choose_spec.2 _ (select_ok l.k (fun e => v ∈ freeSetOf l e) _)

lemma vacancy_ok (l : LinkSpec) (v : Fin l.q) : v ∈ freeSetOf l (vacancy l v) := by
  rw [vacancy_eq]
  exact (freeSetOf_cover l v).choose_spec.1

def invert {n} (f : Fin n → Fin n) (hf : Function.Bijective f) : Fin n ≃ Fin n where
  toFun := f
  invFun y := select n (fun i => f i = y) (hf.2 y)
  left_inv x := hf.1 (select_ok n (fun i => f i = f x) _)
  right_inv y := select_ok n (fun i => f i = y) _
end Canon
