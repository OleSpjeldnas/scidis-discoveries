import ScalarMpc.Window

namespace ScalarMpc.Register
open Stack
noncomputable section

def gate (P : Pt → Prop) : Act := ⟨P,id⟩

namespace Machine
variable {S A I J : Type} [Fintype A] [Fintype S] (M : Machine S A I J)

def Gates (n : ℕ) (P : Pt → Prop) :=
  ∀ (s : S) (x y : ℝ), unit x → unit y →
    (P (pair (some s) x y) ↔
      (s=M.observeL → ¬ hit M.blank n x) ∧ (s=M.observeR → ¬ hit M.blank n y))

lemma buildPermit (b : A) (n : ℕ) (t : S) : Builds (testR (permit b n t)) :=
  buildGap _ _

lemma gates (n : ℕ) : ∃ P, Builds (gate P) ∧ M.Gates n P := by
  obtain ⟨f,hf,hg⟩ := interpolate (boxS (S:=S)) box_sep (fun i => ⟨0,off i⟩)
  let P := fun p : Pt => permit M.blank n M.observeL p.1 ∧
    permit M.blank n M.observeR (p.2 + f p.1)
  have h := (buildTestQ (buildPermit M.blank n M.observeL)).comp
    ((buildV hf).comp ((buildPermit M.blank n M.observeR).comp
    (buildV (buildCoeff hf (-1)))))
  refine ⟨P,?_,?_⟩
  · convert h using 1
    apply equal <;> simp [P,gate,comp,testQ,testR,V,total]
  · intro s x y hx hy
    simp only [P,pair,hg _ _ (in_box (some s) hx),Line.atR,Rat.cast_zero,
      zero_mul,zero_add,permit_iff _ _ _ _ hx,permit_iff _ _ _ _ hy]

def RealStep (n : ℕ) (p q : Pt) :=
  ∃ s i j x y, unit x ∧ unit y ∧
    p = pair (some s) (pack (M.l.word i) x) (pack (M.r.word j) y) ∧
    (s=M.observeL → ¬ hit M.blank n (pack (M.l.word i) x)) ∧
    (s=M.observeR → ¬ hit M.blank n (pack (M.r.word j) y)) ∧
    q = pair (M.rewrite s i j).1 (pack (M.rewrite s i j).2.1 x)
      (pack (M.rewrite s i j).2.2 y)

variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem compile (n : ℕ) :
    ∃ a, Builds a ∧ bounded a ∧ ∀ p q, (a.ok p ∧ q = a.go p) ↔ M.RealStep n p q := by
  letI : Nonempty S := ⟨M.observeL⟩
  obtain ⟨P,hP,hg⟩ := M.gates n
  have ht : Builds (testR (fun _ => True)) := buildSkip
  obtain ⟨a,ha,⟨K,hK,hb⟩,he⟩ := grid_compiler M.lb M.rb M.lb_sep M.rb_sep M.table ht ht
  refine ⟨_,hP.comp ha,⟨K,hK,fun p hp => hb p hp.2⟩,?_⟩
  intro p q
  change ((P p ∧ a.ok p) ∧ q = a.go p) ↔ _
  rw [and_assoc,he]
  constructor
  · rintro ⟨hp,_,_,⟨⟨s,i⟩,j⟩,hd,hq⟩
    obtain ⟨x,y,hx,hy,rfl⟩ := (M.input).mp hd
    obtain ⟨hl,hr⟩ := (hg s _ _ (pack_unit _ hx) (pack_unit _ hy)).mp hp
    exact ⟨s,i,j,x,y,hx,hy,rfl,hl,hr,hq.trans (M.table_eq s i j x y)⟩
  · rintro ⟨s,i,j,x,y,hx,hy,rfl,hl,hr,hq⟩
    exact ⟨(hg s _ _ (pack_unit _ hx) (pack_unit _ hy)).mpr ⟨hl,hr⟩,
      trivial,trivial,((s,i),j),M.input.mpr ⟨x,y,hx,hy,rfl⟩,
      hq.trans (M.table_eq s i j x y).symm⟩

end Machine
end
end ScalarMpc.Register
