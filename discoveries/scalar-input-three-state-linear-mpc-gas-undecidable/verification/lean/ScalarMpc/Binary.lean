import ScalarMpc.EffectivePlan
/-! A concrete binary presentation, using the natural-number pairing and
list encoding from Mathlib. Each reduced or unreduced rational has one signed
numerator (positive and negative parts) and a positive denominator. -/
namespace ScalarMpc.Register
open Effective
noncomputable section

abbrev Numeral := ℕ × ℕ × ℕ
def proper (x : Numeral) := (x.1 = 0 ∨ x.2.1 = 0) ∧ 0 < x.2.2
def value (x : Numeral) : ℚ := ((x.1:ℚ)-x.2.1)/x.2.2

lemma Effective.numeral {f : ℕ → ℚ} (h : Effective f) :
    ∃ q : ℕ → Numeral, Primrec q ∧ ∀ n, proper (q n) ∧ value (q n) = f n := by
  obtain ⟨a,b,d,ha,hb,hd,h⟩ := h
  refine ⟨_,(Primrec.nat_sub.comp ha hb).pair ((Primrec.nat_sub.comp hb ha).pair hd),
    fun n => ⟨⟨by dsimp; omega,(h n).1⟩,?_⟩⟩
  rw [(h n).2]
  simp only [value]
  rcases le_total (b n) (a n) with he|he
  · simp [Nat.sub_eq_zero_of_le he,Nat.cast_sub he]
  · simp [Nat.sub_eq_zero_of_le he,Nat.cast_sub he]

lemma Series.numerals {l : ℕ → List ℚ} (h : Series Effective l) :
    ∃ q : ℕ → List Numeral, Primrec q ∧ ∀ n,
      (∀ r ∈ q n, proper r) ∧ (q n).map value = l n := by
  induction h with
  | nil => exact ⟨_,Primrec.const [],by simp⟩
  | cons ha _ ih =>
    obtain ⟨x,hx,hx'⟩ := ha.numeral
    obtain ⟨y,hy,hy'⟩ := ih
    refine ⟨_,Primrec.list_cons.comp hx hy,fun n => ?_⟩
    simp only [List.forall_mem_cons,List.map_cons,(hx' n).2,(hy' n).2]
    exact ⟨⟨(hx' n).1,(hy' n).1⟩,trivial⟩

def rowList (r : Row3) := [r 0,r 1,r 2]
def entries (I : MPCInstance) : List ℚ :=
  rowList (I.A 0) ++ rowList (I.A 1) ++ rowList (I.A 2) ++ rowList I.b ++
    (List.ofFn (fun i => rowList (I.C i) ++ [I.d i,I.h i])).flatten

def Presents (k : ℕ) (I : MPCInstance) : Prop :=
  ∃ q : List Numeral, k = Encodable.encode (I.m,q) ∧
    (∀ r ∈ q, proper r) ∧ q.map value = entries I

def headBlock (g : Row3) : List ℚ :=
  [0,1,0,0,0,1,2*g 0,2*g 1,2*g 2,0,0,1]
def constraint (g r : Row3) : List ℚ :=
  [r 0-2*g 0,r 1-2*g 1,r 2-2*g 2,-1,0]

lemma entries_mk (l : List Row3) (h : l ≠ []) :
    entries (mkMPC l h) = headBlock (l.head h) ++ l.flatMap (constraint (l.head h)) := by
  have he (g : Row3) :
      (List.ofFn (fun i => constraint g (l.get i))).flatten = l.flatMap (constraint g) := by
    have hmap : (List.ofFn (fun i => constraint g (l.get i))) = l.map (constraint g) :=
      (List.map_ofFn (f := l.get) (g := constraint g)).symm.trans
        (congrArg (List.map (constraint g)) (List.ofFn_get l))
    rw [hmap]
    clear h hmap
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons,List.flatten_cons,List.flatMap_cons,ih]
  rw [← he]
  rfl

lemma head_ok {g : ℕ → Row3} (h : RowOK g) :
    Series Effective (fun n => headBlock (g n)) := by
  have e (i) := (const 2).mul (h i)
  exact .cons (const 0) (.cons (const 1) (.cons (const 0) (.cons (const 0)
    (.cons (const 0) (.cons (const 1) (.cons (e 0) (.cons (e 1) (.cons (e 2)
    (.cons (const 0) (.cons (const 0) (.cons (const 1) .nil)))))))))))

lemma constraint_ok {g r : ℕ → Row3} (h : RowOK g) (k : RowOK r) :
    Series Effective (fun n => constraint (g n) (r n)) := by
  have e (i) := (k i).sub ((const 2).mul (h i))
  exact .cons (e 0) (.cons (e 1) (.cons (e 2) (.cons (const (-1)) (.cons (const 0) .nil))))

lemma Series.length_const {l : ℕ → List Row3} (h : Series RowOK l) :
    ∀ n, (l n).length = (l 0).length := by
  induction h with
  | nil => exact fun _ => rfl
  | cons _ _ ih => intro n; simp [ih n]

lemma Series.head_ok {l : ℕ → List Row3} (h : Series RowOK l) (hne : ∀ n, l n ≠ []) :
    RowOK (fun n => (l n).head (hne n)) := by
  cases h with
  | nil => exact False.elim (hne 0 rfl)
  | cons ha _ => exact ha

theorem Series.binary {l : ℕ → List Row3} (h : Series RowOK l) (hne : ∀ n, l n ≠ []) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ n, Presents (g n) (mkMPC (l n) (hne n)) := by
  have hh := h.head_ok hne
  have hq := (Register.head_ok hh).append
    (h.flat (fun n => constraint ((l n).head (hne n))) (fun _ hr => constraint_ok hh hr))
  obtain ⟨q,hc,he⟩ := hq.numerals
  refine ⟨_,Primrec.encode.comp ((Primrec.const (l 0).length).pair hc),fun n =>
    ⟨q n,?_,(he n).1,?_⟩⟩
  · change Encodable.encode ((l 0).length,q n) = Encodable.encode ((l n).length,q n)
    rw [h.length_const n]
  · rw [entries_mk]; exact (he n).2

end
end ScalarMpc.Register
