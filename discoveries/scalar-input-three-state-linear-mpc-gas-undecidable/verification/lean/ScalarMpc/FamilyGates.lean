import ScalarMpc.Family
namespace ScalarMpc.Register
open Stack
noncomputable section

lemma synthTest (a b c : ALine) :
    Synth (fun v => testR (fun r =>
      (c.get v).atR r ≤ max ((a.get v).atR r) ((b.get v).atR r))) := by
  have t := (synthRow a b c).comp
    (buildNeg.const.comp ((synthRow a b a).comp buildNeg.const))
  convert t using 1
  funext v
  apply equal
  · simp [comp,shearRow,testR,mulQ,total]
  · intro x; simp [comp,shearRow,testR,mulQ,total]

lemma synthGap (l d u e : ℚ) :
    Synth (fun v => testR (fun r =>
      r ≤ ((l+d*v:ℚ):ℝ) ∨ ((u+e*v:ℚ):ℝ) ≤ r)) := by
  have h := synthTest ⟨-1,l,d⟩ ⟨1,-u,-e⟩ ⟨0,0,0⟩
  convert h using 1
  funext v
  congr 1
  funext r
  apply propext
  simp only [Line.atR, ALine.get, le_max_iff]
  push_cast
  constructor <;> rintro (h'|h')
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

namespace Stack
variable {A : Type} [Fintype A]
def fixedPt (b : A) : ℚ := dig b / (base A - 1)
def param (A : Type) [Fintype A] (n : ℕ) : ℚ := (base A)⁻¹ ^ n
lemma param_unit (A : Type) [Fintype A] (n : ℕ) : param A n ∈ Set.Icc (0:ℚ) 1 := by
  have h := bpos A
  unfold param
  exact ⟨by positivity,pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by unfold base; linarith [Nat.cast_nonneg (α:=ℚ) (Fintype.card A)]))⟩
lemma endpoint (b : A) (e : ℕ → ℚ) (he : ∀ n, e (n+1) = pushQ b (e n)) (n : ℕ) :
    e n = fixedPt b + (e 0 - fixedPt b) * param A n := by
  induction n with
  | zero => simp [param]
  | succ n ih =>
    have hb := (bpos A).ne'
    have hc : base A - 1 ≠ 0 := by linarith [(limits b).1,(limits b).2]
    rw [he,ih]
    simp only [param,pow_succ,pushQ,fixedPt]
    field_simp
    ring
end Stack

namespace Machine
variable {S A I J : Type} [Fintype A] [Fintype S] (M : Machine S A I J)

def allowed (b : A) (t : S) (v : ℚ) (x : ℝ) :=
  x ≤ ((fixedPt b + off (some t) + (low b 0-fixedPt b)*v:ℚ):ℝ) ∨
    ((fixedPt b + off (some t) + (high b 0-fixedPt b)*v:ℚ):ℝ) ≤ x

lemma allowed_eq (b : A) (t : S) (n : ℕ) :
    allowed b t (param A n) = permit b n t := by
  funext x
  unfold permit
  rw [endpoint b (low b) (fun _ => rfl) n,endpoint b (high b) (fun _ => rfl) n]
  simp only [allowed,add_right_comm (fixedPt b) _ (off (some t))]

lemma synthGates : ∃ P : ℚ → Pt → Prop, Synth (fun v => gate (P v)) ∧ ∀ n, M.Gates n (P (param A n)) := by
  obtain ⟨f,hf,hg⟩ := interpolate (boxS (S:=S)) box_sep (fun i => ⟨0,off i⟩)
  let P := fun v (p : Pt) => allowed M.blank M.observeL v p.1 ∧
    allowed M.blank M.observeR v (p.2 + f p.1)
  have ht (t : S) : Synth (fun v => testR (allowed M.blank t v)) := synthGap _ _ _ _
  have h := buildSwap.const.comp ((ht M.observeL).comp (buildSwap.const.comp
    ((buildV hf).const.comp ((ht M.observeR).comp (buildV (buildCoeff hf (-1))).const))))
  refine ⟨P,?_,?_⟩
  · convert h using 1
    funext v
    apply equal <;> simp [P,gate,comp,swap,testR,V,total]
  · intro n s x y hx hy
    simp only [P,allowed_eq,pair,hg _ _ (in_box (some s) hx),Line.atR,Rat.cast_zero,
      zero_mul,zero_add,permit_iff _ _ _ _ hx,permit_iff _ _ _ _ hy]

variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem synth : ∃ a : ℚ → Act, Synth a ∧
    (∃ K : Set Pt, IsCompact K ∧ ∀ v x, (a v).ok x → x ∈ K) ∧
    ∀ n, infinite (a (param A n)) ↔ Orbit (M.Step n) := by
  let _ : Nonempty S := ⟨M.observeL⟩
  obtain ⟨P,hP,hg⟩ := M.synthGates
  have ht : Builds (testR (fun _ => True)) := buildSkip
  obtain ⟨a,ha,⟨K,hK,hb⟩,he⟩ := grid_compiler M.lb M.rb M.lb_sep M.rb_sep M.table ht ht
  refine ⟨_,hP.comp ha.const,⟨K,hK,fun _ p hp => hb p hp.2⟩,?_⟩
  intro n
  rw [← M.orbits n]
  have eq (p q : Pt) : ((P (param A n) p ∧ a.ok p) ∧ q = a.go p) ↔ M.RealStep n p q := by
    rw [and_assoc,he]
    constructor
    · rintro ⟨hp,_,_,⟨⟨s,i⟩,j⟩,hd,hq⟩
      obtain ⟨x,y,hx,hy,rfl⟩ := (M.input).mp hd
      obtain ⟨hl,hr⟩ := (hg n s _ _ (pack_unit _ hx) (pack_unit _ hy)).mp hp
      exact ⟨s,i,j,x,y,hx,hy,rfl,hl,hr,hq.trans (M.table_eq s i j x y)⟩
    · rintro ⟨s,i,j,x,y,hx,hy,rfl,hl,hr,hq⟩
      exact ⟨(hg n s _ _ (pack_unit _ hx) (pack_unit _ hy)).mpr ⟨hl,hr⟩,
        trivial,trivial,((s,i),j),M.input.mpr ⟨x,y,hx,hy,rfl⟩,
        hq.trans (M.table_eq s i j x y).symm⟩
  exact exists_congr (fun p => forall_congr' (fun t => eq (p t) (p (t+1))))

end Machine
end
end ScalarMpc.Register
