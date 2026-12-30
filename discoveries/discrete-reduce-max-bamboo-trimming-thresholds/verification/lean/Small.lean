import Std

/-! Reflective Farkas proof for small gardens. No real-number implementation
is needed. All inequalities hold in any linearly ordered field. -/
namespace Small
open Std Lean.Grind OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Ring.intCast Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n : Nat}

abbrev Vec (n : Nat) (A : Type) := Fin n → A

def sum {A : Type} [Add A] [Zero A] (x : Vec n A) :=
  ((List.finRange n).map x).sum

def exchange (a b i : Fin n) : Fin n := if i = a then b else if i = b then a else i

theorem twice (a b i : Fin n) : exchange a b (exchange a b i) = i := by
  unfold exchange
  split <;> split <;> grind

theorem exch_inj (a b i k : Fin n) : exchange a b i = exchange a b k ↔ i = k := by
  constructor
  · intro e
    have := congrArg (exchange a b) e
    simpa only [twice] using this
  · intro e
    rw [e]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sum_swap (x : Vec n R) (a b : Fin n) :
    sum (x ∘ exchange a b) = sum x := by
  have nd := List.nodup_finRange n
  have ha := List.mem_finRange a
  have hb := List.mem_finRange b
  unfold sum
  generalize List.finRange n = l at *
  suffices (l.map (x ∘ exchange a b)).sum = (l.map x).sum +
    (if a ∈ l then x b - x a else 0) + (if b ∈ l then x a - x b else 0) by
    rw [this, ite_eq_left ha, ite_eq_left hb]
    grind
  clear ha hb
  induction l with
  | nil => simp [Semiring.add_zero]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons, ih ht, Function.comp_apply, List.mem_cons, exchange]
    grind

def next (h p : Vec n R) (i j : Fin n) : R :=
  if j = i then 0 else p j + h j

def Day (h p : Vec n R) (i : Fin n) (terminal : Bool) : Prop :=
  (∀ j, 0 ≤ p j) ∧ (∀ j, p j + h j ≤ p i + h i) ∧
  (if terminal then sum h + sum h ≤ p i + h i else p i + h i ≤ sum h + sum h)

inductive Reached (h : Vec n R) : Vec n R → Prop where
  | zero : Reached h (fun _ => 0)
  | step {p i} : Reached h p → Day h p i false → Reached h (next h p i)

def Suffix (h : Vec n R) (p : Vec n R) : List (Fin n) → Prop
  | [] => True
  | i::w => Day h p i w.isEmpty ∧ Suffix h (next h p i) w

theorem exchange_step (h p : Vec n R) (i a b : Fin n) :
    next (h ∘ exchange a b) (p ∘ exchange a b) (exchange a b i) = next h p i ∘ exchange a b := by
  funext j
  have e : j = exchange a b i ↔ exchange a b j = i := by
    rw [←exch_inj a b j, twice]
  simp only [next, Function.comp_apply, e]

theorem Day.swap {h p : Vec n R} {i : Fin n} {t : Bool} (d : Day h p i t) (a b : Fin n) :
    Day (h ∘ exchange a b) (p ∘ exchange a b) (exchange a b i) t := by
  simp only [Day, Function.comp_apply, twice, sum_swap]
  exact ⟨fun j => d.1 _, fun j => d.2.1 _, d.2.2⟩

theorem Reached.swap {h p : Vec n R} (r : Reached h p) (a b : Fin n) :
    Reached (h ∘ exchange a b) (p ∘ exchange a b) := by
  induction r with
  | zero => exact .zero
  | step _ d ih => rw [←exchange_step]; exact .step ih (d.swap a b)

theorem Suffix.swap {h p : Vec n R} {w : List (Fin n)} (s : Suffix h p w) (a b : Fin n) :
    Suffix (h ∘ exchange a b) (p ∘ exchange a b) (w.map (exchange a b)) := by
  induction w generalizing p with
  | nil => trivial
  | cons i w ih =>
    simp only [List.map_cons, Suffix, List.isEmpty_map, exchange_step]
    rw [Suffix] at s
    exact ⟨s.1.swap a b, ih s.2⟩

abbrev Form (n : Nat) := Bool → Fin n → Int
def var (b : Bool) (i : Fin n) : Form n :=
  fun c j => if b = c ∧ i = j then 1 else 0
def plus (x y : Form n) : Form n := fun b i => x b i + y b i
def minus (x y : Form n) : Form n := fun b i => x b i - y b i
def scale (s : Nat) (x : Form n) : Form n := fun b i => s * x b i
def zForm : Form n := fun _ _ => 0

def part (v : Vec n R) (f : Fin n → Int) : R :=
  sum fun i => (f i : R) * v i

def val (h p : Vec n R) (x : Form n) : R := part h (x true) + part p (x false)

section
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem part_zero (v : Vec n R) : part v (fun _ => 0) = 0 := by
  unfold part sum
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

theorem val_zero (h p : Vec n R) : val h p zForm = 0 := by
  unfold val zForm
  rw [part_zero,part_zero,Semiring.add_zero]

theorem part_one (v : Vec n R) (j : Fin n) :
    part v (fun i => if j = i then 1 else 0) = v j := by
  unfold part sum
  have nd := List.nodup_finRange n
  have hm := List.mem_finRange j
  generalize List.finRange n = l at *
  suffices (l.map fun i => ((if j = i then 1 else 0 : Int) : R) * v i).sum =
    (if j ∈ l then v j else 0) by rw [this, ite_eq_left hm]
  clear hm
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons, ih ht, List.mem_cons]
    by_cases e : j = i <;> simp [e] <;> grind

theorem val_var (h p : Vec n R) (b : Bool) (j : Fin n) :
    val h p (var b j) = if b then h j else p j := by
  unfold val var
  cases b <;> simp [part_zero, part_one, Semiring.add_zero] <;> grind

theorem val_plus (h p : Vec n R) (x y : Form n) :
    val h p (plus x y) = val h p x + val h p y := by
  unfold val part sum plus
  generalize List.finRange n = l
  induction l with
  | nil => simp [Semiring.add_zero]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

theorem val_minus (h p : Vec n R) (x y : Form n) :
    val h p (minus x y) = val h p x - val h p y := by
  unfold val part sum minus
  generalize List.finRange n = l
  induction l with
  | nil => simp <;> grind
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

theorem val_scale (h p : Vec n R) (s : Nat) (x : Form n) :
    val h p (scale s x) = (s : R) * val h p x := by
  unfold val part sum scale
  generalize List.finRange n = l
  induction l with
  | nil => simp <;> grind
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

end

def vsum (x : Vec n (Form n)) : Form n :=
  ((List.finRange n).map x).foldr plus zForm

theorem val_vsum (h p : Vec n R) (x : Vec n (Form n)) :
    val h p (vsum x) = sum (fun i => val h p (x i)) := by
  unfold vsum sum
  generalize List.finRange n = l
  induction l with
  | nil => exact val_zero ..
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, val_plus, ih]

def growth (i : Fin n) : Form n := var true i
def initial (i : Fin n) : Form n := var false i
def twoSum : Form n := plus (vsum growth) (vsum growth)
def negInitial : Form n := minus zForm (vsum initial)

theorem val_twoSum (h p : Vec n R) : val h p twoSum = sum h + sum h := by
  simp only [twoSum, val_plus, val_vsum, growth, val_var, ↓reduceIte]

theorem val_negInitial (h : Vec n R) : val h (fun _ => 0) negInitial = 0 := by
  simp only [negInitial, val_minus, val_zero, val_vsum, initial, val_var, Bool.false_eq_true, ↓reduceIte]
  unfold sum
  generalize List.finRange n = l
  induction l with
  | nil => simp <;> grind
  | cons i l ih => simp only [List.map_cons, List.sum_cons]; grind

def grown (x : Vec n (Form n)) (i : Fin n) := plus (x i) (growth i)
def reset (x : Vec n (Form n)) (i j : Fin n) : Form n :=
  if j = i then zForm else grown x j

/-- Simulate the suffix forward, with indeterminates for its starting heights.
The returned rows are in reverse day order. Zero rows preserve the numbering
of the stronger certificate system, which uses two additional constraints. -/
def makeRows (x : Vec n (Form n)) : List (Fin n) → List (Form n)
  | [] => []
  | i::w =>
    makeRows (reset x i) w ++
    (List.finRange n).map x ++
    ((List.finRange n).filter (· != i)).map (fun j => minus (grown x i) (grown x j)) ++
    [zForm] ++
    (if w.isEmpty then [minus (grown x i) twoSum, zForm] else [minus twoSum (grown x i)])

def Nonneg (h p : Vec n R) (l : List (Form n)) := ∀ x ∈ l, 0 ≤ val h p x

theorem makeRows_ok {h p q : Vec n R} {x : Vec n (Form n)} {w : List (Fin n)}
    (s : Suffix h q w) (e : ∀ i, val h p (x i) = q i) :
    Nonneg h p (makeRows x w) := by
  induction w generalizing q x with
  | nil => simp [makeRows, Nonneg]
  | cons i w ih =>
    rw [Suffix] at s
    obtain ⟨⟨hn, hg, hb⟩, hw⟩ := s
    have g (j) : val h p (grown x j) = q j + h j := by
      simp only [grown, val_plus, e, growth, val_var, ↓reduceIte]
    have r (j) : val h p (reset x i j) = next h q i j := by
      unfold reset next
      split <;> simp only [val_zero, g]
    have tail := ih hw r
    intro f hf
    rw [makeRows] at hf
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf
    rcases hf with (((ht|⟨j,_,rfl⟩)|⟨j,_,rfl⟩)|rfl)|last
    · exact tail _ ht
    · rw [e]; exact hn j
    · rw [val_minus,g,g]; have := hg j; grind
    · rw [val_zero]
      exact le_refl _
    · split at last
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
        rcases last with rfl | rfl
        · rw [val_minus,g,val_twoSum]; grind
        · rw [val_zero]; exact le_refl _
      · simp only [List.mem_singleton] at last
        subst f
        rw [val_minus,g,val_twoSum]; grind

def rows (w : List (Fin n)) (first : Bool) : List (Form n) :=
  (List.finRange n).map growth ++ makeRows initial w ++ if first then [negInitial] else []

theorem rows_ok {h p : Vec n R} {w : List (Fin n)} (hh : ∀ j, 0 < h j)
    (s : Suffix h p w) (first : Bool) (hf : first = true → p = fun _ => 0) :
    Nonneg h p (rows w first) := by
  have ht : Nonneg h p (makeRows initial w) :=
    makeRows_ok s (by simp [initial, val_var])
  intro f hm
  simp only [rows,List.mem_append,List.mem_map] at hm
  rcases hm with (⟨j,_,rfl⟩|ht')|last
  · simp only [growth,val_var,↓reduceIte]
    exact le_of_lt (hh j)
  · exact ht _ ht'
  · split at last
    · rename_i e
      simp only [List.mem_singleton] at last
      rw [last, hf e, val_negInitial]; exact le_refl _
    · simp at last


def weighted (l : List (Form n)) : List Nat → Form n
  | i::a::t => plus (scale a (l[i]?.getD zForm)) (weighted l t)
  | _ => zForm

theorem weight_ok {h p : Vec n R} {l : List (Form n)} (hl : Nonneg h p l)
    (data : List Nat) : 0 ≤ val h p (weighted l data) := by
  induction data using weighted.induct with
  | case1 i a t ih =>
    rw [weighted,val_plus,val_scale]
    have hr : 0 ≤ val h p (l[i]?.getD zForm) := by
      cases e : l[i]? with
      | none => simp only [Option.getD_none,val_zero]; exact le_refl _
      | some x => exact hl _ (List.mem_of_getElem? e)
    have hn : (0:R) ≤ (a : R) := by
      clear ih hr
      induction a with
      | zero => simp [Semiring.natCast_zero,le_refl]
      | succ a ih => rw [Semiring.natCast_succ]; grind
    have := mul_nonneg hn hr
    grind
  | case2 t ht =>
    rw [weighted.eq_2 _ _ ht, val_zero]; exact le_refl _

def zeroTest (f : Form n) : Bool :=
  (List.finRange n).all fun i => f true i == 0 && f false i == 0

theorem zeroTest_ok (x : Form n) (hx : zeroTest x = true) : x = zForm := by
  funext b i
  have e := List.all_eq_true.mp hx i (List.mem_finRange i)
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  cases b
  · exact e.2
  · exact e.1

/-- The first token is a distinguished positive rate with weight one.
Every other term uses a nonnegative natural multiplier. -/
def refutes (w : List (Fin n)) (first : Bool) : List Nat → Bool
  | [] => false
  | j::data => if hj : j < n then
      zeroTest (plus (growth ⟨j,hj⟩) (weighted (rows w first) data)) else false

theorem contradiction {h p : Vec n R} {w : List (Fin n)} {first : Bool} {data : List Nat}
    (hh : ∀ j, 0 < h j) (s : Suffix h p w) (hf : first = true → p = fun _ => 0)
    (cert : refutes w first data = true) : False := by
  cases data with
  | nil => contradiction
  | cons j t =>
    rw [refutes] at cert
    split at cert
    · rename_i hj
      have e := congrArg (val h p) (zeroTest_ok _ cert)
      rw [val_plus, growth, val_var, val_zero, ite_eq_left rfl] at e
      have pos := hh ⟨j,hj⟩
      have nn := weight_ok (rows_ok hh s first hf) t
      grind
    · contradiction

abbrev Stream := List (List Nat)

def labels (n k : Nat) : List (Fin n) :=
  (List.finRange n).filter fun j => j.val ≤ k

def branch (f : Fin n → Stream → Option Stream) : List (Fin n) → Stream → Option Stream
  | [], data => some data
  | i::l, data => (f i data).bind (branch f l)

theorem branch_ok {f : Fin n → Stream → Option Stream} {l : List (Fin n)} {data rest : Stream}
    (ok : branch f l data = some rest) (i : Fin n) (hi : i ∈ l) :
    ∃ input output, f i input = some output := by
  induction l generalizing data with
  | nil => simp at hi
  | cons j l ih =>
    rw [branch] at ok
    cases e : f j data with
    | none => simp [e] at ok
    | some d =>
      rw [e,Option.bind_some] at ok
      rcases List.mem_cons.mp hi with rfl | hl
      · exact ⟨_,_,e⟩
      · exact ih ok hl

def explore (fuel k : Nat) (w : List (Fin n)) (data : Stream) : Option Stream :=
  match fuel, data with
  | 0, _ | _, [] => none
  | _+1, []::[] => none
  | d+1, []::l::ls =>
    if refutes w true l then
      branch (fun j => explore d (max k (j.val+1)) (j::w)) (labels n k) ls
    else none
  | _+1, (a::l)::ls =>
    if refutes w false (a::l) then some ls else none

theorem new_label {k : Nat} {w : List (Fin n)} (hw : ∀ j ∈ w, j.val < k) (i : Fin n) :
    ∃ j ∈ labels n k, (i::w).map (exchange i j) = j::w := by
  let j : Fin n := ⟨min i.val k, by omega⟩
  have hji : j.val = min i.val k := rfl
  refine ⟨j, ?_, ?_⟩
  · simp only [labels,List.mem_filter,List.mem_finRange,decide_eq_true_eq,true_and]
    omega
  · rw [List.map_cons]
    have hi : exchange i j i = j := by simp [exchange]
    rw [hi]
    congr 1
    suffices e : ∀ a ∈ w, exchange i j a = a by
      simpa only [List.map_id] using List.map_congr_left (g:=id) e
    intro a ha
    have := hw a ha
    unfold exchange
    split
    · omega
    · split <;> omega

theorem explore_ok {fuel k : Nat} {w : List (Fin n)} {data rest : Stream}
    (ok : explore fuel k w data = some rest) (hw : ∀ j ∈ w, j.val < k) (hne : w ≠ [])
    {h p : Vec n R} (hh : ∀ i, 0 < h i) (reach : Reached h p) (s : Suffix h p w) : False := by
  induction fuel generalizing k w data rest h p with
  | zero => simp [explore] at ok
  | succ d ih =>
    cases data with
    | nil => simp [explore] at ok
    | cons l ls =>
      cases l with
      | cons a l =>
        rw [explore] at ok
        split at ok
        · rename_i cert
          exact contradiction hh s (by simp) cert
        · contradiction
      | nil =>
        cases ls with
        | nil => simp [explore] at ok
        | cons l ls =>
          rw [explore] at ok
          split at ok
          · rename_i cert
            cases reach with
            | zero => exact contradiction hh s (fun _ => rfl) cert
            | @step q i rq day =>
              obtain ⟨j,hj,e⟩ := new_label hw i
              obtain ⟨u,v,hv⟩ := branch_ok ok j hj
              have sw : Suffix h q (i::w) := by
                rw [Suffix,show w.isEmpty = false from List.isEmpty_eq_false_iff.mpr hne]
                exact ⟨day,s⟩
              have sw' := sw.swap i j
              rw [e] at sw'
              refine ih hv ?_ (by simp) (fun a => hh (exchange i j a)) (rq.swap i j) sw'
              intro a ha
              rcases List.mem_cons.mp ha with rfl | ha
              · omega
              · have := hw a ha
                omega
          · contradiction

def parse (s : String) : Stream :=
  ((s.splitOn "\n").filter (· != "")).map fun line =>
    (line.splitOn " ").filterMap String.toNat?

def accepted (n : Nat) (s : String) : Bool :=
  if hn : 0 < n then
    (explore 34 1 [⟨0,hn⟩] (parse s)) == some []
  else true

theorem reached_nn {h p : Vec n R} (hh : ∀ i, 0 < h i)
    (reach : Reached h p) (j : Fin n) : 0 ≤ p j := by
  cases reach with
  | zero => exact le_refl _
  | step _ d =>
    unfold next
    have := d.1 j
    have := hh j
    split <;> grind

theorem no_peak {s : String} (ok : accepted n s = true)
    {h p : Vec n R} (hh : ∀ i, 0 < h i) (reach : Reached h p)
    (i : Fin n) (g : ∀ j, p j + h j ≤ p i + h i) :
    p i + h i < sum h + sum h := by
  have hn : 0 < n := by have := i.isLt; omega
  simp only [accepted, dite_eq_left hn, beq_iff_eq] at ok
  suffices ¬ sum h + sum h ≤ p i + h i by grind
  intro he
  have ss : Suffix h p [i] := ⟨⟨reached_nn hh reach, g, he⟩, trivial⟩
  let a : Fin n := ⟨0,hn⟩
  have sw := ss.swap i a
  have e : [i].map (exchange i a) = [a] := by simp [exchange]
  rw [e] at sw
  exact explore_ok ok (by simp) (by simp) (fun j => hh (exchange i a j)) (reach.swap i a) sw

/-- Post-cut state. Day t+1 first adds the rates, then removes winner cut t. -/
def after (h : Vec n R) (cut : Nat → Fin n) : Nat → Vec n R
  | 0 => fun _ => 0
  | t+1 => next h (after h cut t) (cut t)

def Greedy (h : Vec n R) (cut : Nat → Fin n) : Prop :=
  ∀ t i, after h cut t i + h i ≤ after h cut t (cut t) + h (cut t)

theorem safe {s : String} (ok : accepted n s = true)
    (h : Vec n R) (hh : ∀ i, 0 < h i) (cut : Nat → Fin n) (g : Greedy h cut)
    (t : Nat) (i : Fin n) : after h cut t i + h i < sum h + sum h := by
  have reach : Reached h (after h cut t) := by
    induction t with
    | zero => exact .zero
    | succ t ih =>
      have ht := no_peak ok hh ih (cut t) (g t)
      exact .step ih ⟨reached_nn hh ih, g t, le_of_lt ht⟩
  exact lt_of_le_of_lt (g t i) (no_peak ok hh reach (cut t) (g t))

#print axioms safe

def data1 := include_str "tree-1.txt"
def data2 := include_str "tree-2.txt"
def data3 := include_str "tree-3.txt"
def data4 := include_str "tree-4.txt"
def data5 := include_str "tree-5.txt"
def data6 := include_str "tree-6.txt"
def data7 := include_str "tree-7.txt"

theorem ok1 : accepted 1 data1 = true := by native_decide
theorem ok2 : accepted 2 data2 = true := by native_decide
theorem ok3 : accepted 3 data3 = true := by native_decide
theorem ok4 : accepted 4 data4 = true := by native_decide
theorem ok5 : accepted 5 data5 = true := by native_decide
theorem ok6 : accepted 6 data6 = true := by native_decide
theorem ok7 : accepted 7 data7 = true := by native_decide

/-- Strict safety for all positive growth rates and arbitrary greedy ties.
No restriction on the number of elapsed days. -/
theorem at_most_seven (hn : n ≤ 7) (h : Vec n R) (hh : ∀ i, 0 < h i)
    (cut : Nat → Fin n) (g : Greedy h cut) (t : Nat) (i : Fin n) :
    after h cut t i + h i < sum h + sum h := by
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fin.elim0 i
  · exact safe ok1 h hh cut g t i
  · exact safe ok2 h hh cut g t i
  · exact safe ok3 h hh cut g t i
  · exact safe ok4 h hh cut g t i
  · exact safe ok5 h hh cut g t i
  · exact safe ok6 h hh cut g t i
  · exact safe ok7 h hh cut g t i

#print axioms at_most_seven
end Small
