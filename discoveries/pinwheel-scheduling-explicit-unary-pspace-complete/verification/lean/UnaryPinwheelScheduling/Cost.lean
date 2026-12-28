import UnaryPinwheelScheduling.Accept
import UnaryPinwheelScheduling.Reduction
open UnaryPinwheel Guard
noncomputable section
namespace Machine
set_option linter.unusedSectionVars false
open scoped Classical
variable {Q A G : Type} [Fintype Q] [Fintype A] [Fintype G] {p : ℕ}
  [DecidableEq Q] [DecidableEq A] [DecidableEq G] [Canon.Indexer Q] [Canon.Indexer A] [Canon.Indexer G]
variable (M : Program Q A G) (v : Word) (hp : 0 < p)
open PolyBridge.Small
lemma rules_le (j : Choice p Q A G) : (rules M v hp j).length ≤
    8 + num (Vertex p Q A G) + num (Key p Q A G) + ticks p Q A G := by
  unfold rules body
  cases M.out j.1.1 with
  | none => simp only [tests,List.length_append,List.length_map,len_ls,bump,List.length_cons,
      List.length_nil,Fintype.card_fin,num];omega
  | some b => cases b <;> simp only [tests,List.length_append,List.length_map,len_ls,
      List.length_cons,List.length_nil,num] <;> omega

lemma small_pow {α : Type} {s f : α → ℕ} (h : PolyBridge.Small s f) (d : ℕ) :
    PolyBridge.Small s (fun x => f x ^ d) := by
  induction d with
  | zero => simp only [pow_zero];exact const 1
  | succ d ih => simp only [pow_succ];exact ih.mul h

def width (c d : ℕ) (v : Word) := c * (v.length+1)^d+1
lemma pos (c d : ℕ) (v : Word) : 0 < width c d v := Nat.succ_pos _
lemma sw (c d : ℕ) : PolyBridge.Small List.length (width c d) :=
  ((const c).mul (small_pow ((self _).add (const 1)) d)).add (const 1)

def source [Nonempty Q] (c d : ℕ) (v : Word) := compile (rules M v (pos c d v))

lemma keys (Q A G : Type) [Fintype Q] [Fintype A] [Fintype G] (c d : ℕ) :
    PolyBridge.Small List.length (fun v : Word => num (Key (width c d v) Q A G)) := by
  simp only [num,Key,Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  exact (const _).add (((sw c d).mul (const _)).add (((sw c d).mul (const _)).add
    (((sw c d).mul (const _)).add ((sw c d).mul (const _)))))

theorem source_bound [Nonempty Q] (c d : ℕ) :
    PolyBridge.Small List.length (fun v => PolyBridge.weight (source M c d v)) := by
  have k := keys Q A G c d
  have t := k.add (const 1)
  have a : PolyBridge.Small List.length (fun v => num (Vertex (width c d v) Q A G)) := by
    apply (k.add t).mono
    intro v
    simp only [ticks,num,Vertex,Fintype.card_sum,Fintype.card_fin,le_refl]
  have b : PolyBridge.Small List.length (fun v => num (Choice (width c d v) Q A G)) := by
    simp only [num,Choice,Fintype.card_prod,Fintype.card_fin]
    exact (const _).mul t
  have r := (((const 8).add a).add k).add t
  apply ((a.add b).add ((b.add (const 4)).add (b.mul (r.mul (const 12))))).mono
  intro w
  exact Nat.add_le_add (le_refl _) (compile_le _ _ (rules_le M w (pos c d w)))
end Machine
#print axioms Machine.source_bound
