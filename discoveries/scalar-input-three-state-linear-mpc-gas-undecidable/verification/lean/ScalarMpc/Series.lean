import ScalarMpc.RationalCode
namespace ScalarMpc.Register
noncomputable section
open Clock ClockBridge GuardedSystem Effective

inductive Series {α : Type} (P : (ℕ → α) → Prop) : (ℕ → List α) → Prop
  | nil : Series P (fun _ => [])
  | cons {a : ℕ → α} {l : ℕ → List α} (ha : P a) (hl : Series P l) :
      Series P (fun n => a n :: l n)

namespace Series
variable {α β : Type} {P : (ℕ → α) → Prop} {Q : (ℕ → β) → Prop}
    {l k : ℕ → List α}

lemma append (hl : Series P l) (hk : Series P k) : Series P (fun n => l n ++ k n) := by
  induction hl with
  | nil => exact hk
  | cons ha _ ih => exact cons ha ih

lemma map (hl : Series P l) (g : ℕ → α → β) (h : ∀ a, P a → Q (fun n => g n (a n))) :
    Series Q (fun n => (l n).map (g n)) := by
  induction hl with
  | nil => exact nil
  | cons ha _ ih => exact cons (h _ ha) ih

lemma flat (hl : Series P l) (g : ℕ → α → List β)
    (h : ∀ a, P a → Series Q (fun n => g n (a n))) :
    Series Q (fun n => (l n).flatMap (g n)) := by
  induction hl with
  | nil => exact nil
  | cons ha _ ih => exact (h _ ha).append ih

lemma fixedMap (l : List α) (g : ℕ → α → β) (h : ∀ a, Q (fun n => g n a)) :
    Series Q (fun n => l.map (g n)) := by
  induction l with
  | nil => exact nil
  | cons a l ih => exact cons (h a) ih

lemma fixedFlat (l : List α) (g : ℕ → α → List β)
    (h : ∀ a, Series Q (fun n => g n a)) :
    Series Q (fun n => l.flatMap (g n)) := by
  induction l with
  | nil => exact nil
  | cons a l ih => exact (h a).append ih

lemma fixed (l : List α) (h : ∀ a, P (fun _ => a)) : Series P (fun _ => l) := by
  induction l with
  | nil => exact nil
  | cons a l ih => exact cons (h a) ih

end Series
def AffOK (f : ℕ → Aff2) := Effective (fun n => (f n).a) ∧
  Effective (fun n => (f n).b) ∧ Effective (fun n => (f n).c)
def RowOK (r : ℕ → Row3) := ∀ i, Effective (fun n => r n i)

lemma effective_local (N i : ℕ) (tau β : ℚ) (l : List APiece) {v : ℕ → ℚ}
    (hv : Effective v) :
    Series AffOK (fun n => (l.map (·.get (v n))).map (localFPiece N tau i β)) := by
  simp only [List.map_map]
  apply Series.fixedMap
  intro a
  dsimp only [AffOK,Function.comp_apply,APiece.get,localFPiece]
  exact ⟨const _,const _,((const _).add ((const _).mul
    ((const a.c).add ((const a.d).mul hv)))).sub (const _)⟩

lemma effective_box {f : ℕ → Aff2} (h : AffOK f) (c R ε : ℚ) (s t : Bool) :
    AffOK (fun n => boxComp (f n) c R ε s t) := by
  cases s
  · exact ⟨h.1,h.2.1.add (const _),h.2.2.sub (const _)⟩
  · exact ⟨h.1.add (const _),h.2.1,h.2.2.sub (const _)⟩

lemma effective_boxes {l : ℕ → List Aff2} (h : Series AffOK l) (c R ε : ℚ) :
    Series AffOK (fun n => (l n).flatMap (fun f => boxComps4 f c R ε)) := by
  apply h.flat
  intro f hf
  exact .cons (effective_box hf _ _ _ true true) (.cons (effective_box hf _ _ _ true false)
    (.cons (effective_box hf _ _ _ false true) (.cons (effective_box hf _ _ _ false false) .nil)))

lemma effective_translate {l : ℕ → List Aff2} (h : Series AffOK l) (m : ℕ) :
    Series AffOK (fun n => (l n).map (Aff2.translate m)) := by
  apply h.map
  intro f hf
  exact ⟨hf.1,hf.2.1,hf.2.2.sub ((const (m:ℚ)).mul (((const 1).sub hf.1).sub hf.2.1))⟩

lemma effective_A {f : ℕ → Aff2} (h : AffOK f) (s : ℚ) (g : Aff2) :
    RowOK (fun n => rowA s (f n) g) := by
  have hq := (const (1+s*g.c)).add ((const ((1+g.b)*s)).mul h.2.2)
  intro i
  fin_cases i
  · exact hq
  · exact hq.neg.add ((const (1+g.b)).mul h.1)
  · exact (hq.neg.add ((const (1+g.b)).mul h.2.1)).add (const g.a)

lemma effective_B {f : ℕ → Aff2} (h : AffOK f) (s : ℚ) (g : Aff2) :
    RowOK (fun n => rowB s (f n) g) := by
  have hr := const (1+s*g.c)
  have hc := (const s).mul h.2.2
  have hd := hr.add (hc.mul (const (1+g.b)))
  intro i
  fin_cases i
  · exact (hr.mul h.1).div hd
  · exact ((hr.mul h.2.1).sub (hc.mul (const g.a))).div hd
  · exact hc.div hd

end
end ScalarMpc.Register
