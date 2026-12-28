import UnaryPinwheelScheduling.Pivot
noncomputable section
open scoped Classical
namespace Machine
open Stack UnaryPinwheel
variable {Q A G : Type} {p : ℕ}

abbrev Slot (p : ℕ) (A : Type) := Fin p × Option A
abbrev Key (p : ℕ) (Q A G : Type) := Q ⊕ Slot p A ⊕ Slot p A ⊕ Slot p G ⊕ Slot p Unit
abbrev Obs (Q A G : Type) := Q × Option A × Option A × Option G × Option Unit
def depth (d : ℕ) := List.replicate d ()
def observe (c : Config Q A G) : Obs Q A G :=
  (c.pc,c.w.head?,c.r.head?,c.k.head?,(depth c.d).head?)
def signal (M : Program Q A G) (o : Obs Q A G) :=
  M.table o.1 o.2.1 o.2.2.1 o.2.2.2.1 (decide (o.2.2.2.2 = none))
lemma signal_obs (M : Program Q A G) (c : Config Q A G) :
    signal M (observe c) = instruction M c := by simp [signal,observe,instruction,depth]

variable [DecidableEq Q] [DecidableEq A] [DecidableEq G]
def bit (l : List A) (j : Slot p A) : Bool := decide (l[j.1.val]? = j.2)
def repr (p : ℕ) (c : Config Q A G) : Key p Q A G → Bool
  | .inl q => decide (c.pc = q)
  | .inr (.inl j) => bit c.w j
  | .inr (.inr (.inl j)) => bit c.r j
  | .inr (.inr (.inr (.inl j))) => bit c.k j
  | .inr (.inr (.inr (.inr j))) => bit (depth c.d) j

lemma bit_inj {l r : List A} (hl : l.length ≤ p) (hr : r.length ≤ p)
    (h : ∀ j : Slot p A, bit l j = bit r j) : l = r := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < p
  · have e := h (⟨i,hi⟩,r[i]?)
    simpa [bit] using e
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

lemma depth_len (d : ℕ) : (depth d).length = d := List.length_replicate
lemma repr_inj {c e : Config Q A G} (hc : used c ≤ p) (he : used e ≤ p)
    (h : repr p c = repr p e) : c = e := by
  unfold used at hc he
  have a := congrFun h (.inl e.pc)
  have b : c.pc = e.pc := by simpa [repr] using a
  have w : c.w = e.w := bit_inj (p:=p) (by omega) (by omega) fun j => congrFun h (.inr (.inl j))
  have r : c.r = e.r := bit_inj (p:=p) (by omega) (by omega) fun j => congrFun h (.inr (.inr (.inl j)))
  have k : c.k = e.k := bit_inj (p:=p) (by omega) (by omega) fun j => congrFun h (.inr (.inr (.inr (.inl j))))
  have u : depth c.d = depth e.d := bit_inj (p:=p) (by rw [depth_len];omega)
    (by rw [depth_len];omega) fun j => congrFun h (.inr (.inr (.inr (.inr j))))
  have d : c.d = e.d := by simpa [depth_len] using congrArg List.length u
  cases c;cases e;congr

abbrev Source (I : Type) := Bool ⊕ I
def readBit {I : Type} (v : I → Bool) : Source I → Bool := Sum.elim id v
def shift {I : Type} (f : Slot p A → I) (op : Op A) (j : Slot p A) : Source I :=
  match op with
  | .same => .inr (f j)
  | .push a => if j.1.val = 0 then .inl (decide (some a = j.2)) else
      .inr (f (⟨j.1.val-1,by omega⟩,j.2))
  | .pop => if h : j.1.val+1 < p then .inr (f (⟨_,h⟩,j.2)) else .inl (decide (none = j.2))

lemma shift_spec {I : Type} (f : Slot p A → I) (op : Op A) (j : Slot p A) (v : I → Bool)
    (l : List A) (hl : l.length ≤ p) (hv : ∀ t, v (f t) = bit l t) :
    readBit v (shift f op j) = bit (op.onList l) j := by
  cases op with
  | same => exact hv j
  | push a =>
    rcases j with ⟨⟨i,hi⟩,o⟩
    cases i with
    | zero => simp [shift,readBit,bit,Op.onList]
    | succ i => simp [shift,readBit,hv,bit,Op.onList];rfl
  | pop =>
    have h : l.tail[j.1.val]? = l[j.1.val+1]? := by cases l <;> simp
    rw [shift]
    split
    · simp [readBit,hv,bit,Op.onList,h]
    · simp [readBit,bit,Op.onList,h,List.getElem?_eq_none (by omega : l.length ≤ j.1.val+1)]

def update (p : ℕ) (a : Q × Op A × Op A × Op G × Op Unit) :
    Key p Q A G → Source (Key p Q A G)
  | .inl q => .inl (decide (a.1 = q))
  | .inr (.inl j) => shift (fun t => .inr (.inl t)) a.2.1 j
  | .inr (.inr (.inl j)) => shift (fun t => .inr (.inr (.inl t))) a.2.2.1 j
  | .inr (.inr (.inr (.inl j))) => shift (fun t => .inr (.inr (.inr (.inl t)))) a.2.2.2.1 j
  | .inr (.inr (.inr (.inr j))) => shift (fun t => .inr (.inr (.inr (.inr t)))) a.2.2.2.2 j

lemma unary_depth (d : ℕ) (a : Op Unit) : depth (unary a d) = a.onList (depth d) := by
  cases a with
  | same => rfl
  | pop => cases d <;> simp [unary,depth,Op.onList,List.replicate_succ]
  | push x => cases x;exact List.replicate_succ

lemma update_spec (a : Q × Op A × Op A × Op G × Op Unit) (c : Config Q A G)
    (hc : used c ≤ p) (i : Key p Q A G) :
    readBit (repr p c) (update p a i) = repr p (move a c) i := by
  unfold used at hc
  rcases i with i|i|i|i|i
  · rfl
  · simp only [update,repr,move]
    apply shift_spec <;> first | omega | intro; rfl
  · simp only [update,repr,move]
    apply shift_spec <;> first | omega | intro; rfl
  · simp only [update,repr,move]
    apply shift_spec <;> first | omega | intro; rfl
  · simp only [update,repr,move,unary_depth]
    apply shift_spec
    · rw [depth_len];omega
    · intro;rfl
end Machine
