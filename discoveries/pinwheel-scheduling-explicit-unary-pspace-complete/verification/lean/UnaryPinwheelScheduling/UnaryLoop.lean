import UnaryPinwheelScheduling.Rewire
import UnaryPinwheelScheduling.Transducer
open UnaryPinwheel PolyBridge
namespace Loop
variable {α : Type}
structure Access (L : Word → List ℕ) where
  n : Term Empty
  item : Term Unit
  n_ok : ∀ v, eval v Empty.elim n = (L v).length
  item_ok : ∀ v i (h : i < (L v).length), eval v (fun _ => i) item = (L v)[i]

def prefixLen (item : Term Unit) (k : ℕ) (n : Term α) : Term α :=
  .loop n (ceiling k) (.lit 0) (.op .add acc (plusOne (app item idx)))

def extent (l : List ℕ) := (encodeUnary l).length
lemma extent_le (l : List ℕ) (i : ℕ) : extent (l.take i) ≤ extent l := by
  have h : encodeUnary (l.take i) ++ encodeUnary (l.drop i) = encodeUnary l := by
    rw [encodeUnary,encodeUnary,← List.flatMap_append,List.take_append_drop]; rfl
  have := congrArg List.length h
  rw [List.length_append] at this
  unfold extent;omega
lemma extent_step {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    extent (l.take (i+1)) = extent (l.take i) + (l[i]+1) := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [extent,encodeUnary,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil, List.length_append,encodeOne,List.length_replicate,List.length_cons,List.length_nil]

variable {L : Word → List ℕ} (p : Access L) (v : Word) {k : ℕ} (hk : extent (L v) ≤ (v.length+2)^k)
include hk in
lemma prefix_ok (x : α → ℕ) (n : Term α) (hn : eval v x n ≤ (L v).length) :
    eval v x (prefixLen p.item k n) = extent ((L v).take (eval v x n)) := by
  apply invariant v x n (ceiling k) (.lit 0) (.op .add acc (plusOne (app p.item idx)))
    (fun i z => z = extent ((L v).take i))
  · simp [extent,encodeUnary]
  intro i hi z hz
  have hl := hi.trans_le hn
  simp only [ev_op,op_add,ev_acc,plusOne_ok,app_ok,ev_idx,p.item_ok v i hl,ceiling_ok,hz]
  rw [← extent_step hl]
  exact min_eq_right ((extent_le _ _).trans hk)

def different (a b : Term α) : Term α := .op .add (.op .sub a b) (.op .sub b a)
def old : Term (Inner Unit) := .var (some (some ()))
def bitBody (item : Term Unit) (k : ℕ) : Term (Inner Unit) :=
  .cond (different old (.op .add (prefixLen item k idx) (app item idx))) acc (.lit 0)
def blockBit (l : List ℕ) (j : ℕ) := ((encodeUnary l)[j]?.getD true).toNat
lemma bit_step {l : List ℕ} {i : ℕ} (hi : i < l.length) (j : ℕ) :
    blockBit (l.take (i+1)) j =
      if j = extent (l.take i) + l[i] then 0 else blockBit (l.take i) j := by
  have e : encodeUnary (l.take (i+1)) =
      encodeUnary (l.take i) ++ (List.replicate l[i] true ++ [false]) := by
    rw [List.take_succ_eq_append_getElem hi]
    simp only [encodeUnary,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,encodeOne]
  unfold blockBit extent
  rw [e]
  generalize encodeUnary (l.take i) = w
  by_cases h : j < w.length
  · rw [List.getElem?_append_left h,ite_eq_right (by omega)]
  have hl : w.length ≤ j := by omega
  rw [List.getElem?_append_right hl,List.getElem?_eq_none hl]
  by_cases g : j - w.length < l[i]
  · rw [List.getElem?_append_left (by simpa),List.getElem?_eq_getElem (by simpa),
      List.getElem_replicate,ite_eq_right (by omega)]
    rfl
  rw [List.getElem?_append_right (by simp;omega),List.length_replicate]
  by_cases eq : j = w.length + l[i]
  · rw [ite_eq_left eq,show j - w.length - l[i] = 0 by omega];rfl
  · rw [ite_eq_right eq,List.getElem?_eq_none (by simp;omega)]

def emit (p : Access L) (k : ℕ) : Transducer where
  length := prefixLen p.item k p.n
  bit := .loop (closed p.n) (.lit 1) (.lit 1) (bitBody p.item k)

include hk in
lemma bit_ok (j : ℕ) : eval v (fun _ => j) (emit p k).bit = blockBit (L v) j := by
  have g : eval v (fun _ : Unit => j) (closed p.n) = (L v).length := by simp [p.n_ok]
  suffices eval v (fun _ => j) (emit p k).bit =
      blockBit ((L v).take (eval v (fun _ : Unit => j) (closed p.n))) j by
    simpa only [g,List.take_length] using this
  apply invariant v (fun _ : Unit => j) (closed p.n) (.lit 1) (.lit 1) (bitBody p.item k)
    (fun i z => z = blockBit ((L v).take i) j)
  · rfl
  intro i hi z hz
  rw [g] at hi
  have h := prefix_ok p v hk (frame (fun _ : Unit => j) i z) idx hi.le
  have ho : eval v (frame (fun _ : Unit => j) i z) old = j := rfl
  rw [bit_step hi]
  simp only [bitBody,different,ev_cond,ev_op,ev_lit,ev_acc,ho,h,app_ok,ev_idx,p.item_ok v i hi,op_add,op_sub]
  unfold chooseNat
  have he : blockBit ((L v).take i) j ≤ 1 := by
    unfold blockBit;cases ((encodeUnary ((L v).take i))[j]?.getD true) <;> decide
  split_ifs <;> omega

include hk in
lemma emit_ok : (emit p k).output v = encodeUnary (L v) := by
  have h : (emit p k).count v = (encodeUnary (L v)).length := by
    have e := prefix_ok p v hk Empty.elim p.n (p.n_ok v).le
    rw [p.n_ok,List.take_length] at e
    exact e
  apply List.ext_getElem
  · simp [Transducer.output,h]
  intro i hi hj
  simp only [Transducer.output,List.getElem_map,List.getElem_range,bit_ok p v hk,blockBit,
    List.getElem?_eq_getElem hj,Option.getD_some]
  cases (encodeUnary (L v))[i] <;> decide

theorem encode_time (a : Nonempty (Access L)) (h : Small List.length (fun v => extent (L v))) :
    PolyTime (fun v => encodeUnary (L v)) := by
  obtain ⟨p⟩ := a
  obtain ⟨k,hk⟩ := h
  exact ⟨emit p k,fun v => emit_ok p v (hk v)⟩
end Loop
#print axioms Loop.encode_time
