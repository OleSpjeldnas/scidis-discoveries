import UnaryPinwheelScheduling.Calls
namespace Stack
open UnaryPinwheel Scan

lemma projections (l t : Row) (hv : input l = input t) (ha : left l = left t) (hb : right l = right t) :
    l = t := by
  induction l generalizing t with
  | nil => cases t <;> simp_all [input]
  | cons x l ih =>
    cases t with
    | nil => simp [input] at hv
    | cons y t =>
      obtain ⟨v,v'⟩ := List.cons.inj hv
      obtain ⟨a,a'⟩ := List.cons.inj ha
      obtain ⟨b,b'⟩ := List.cons.inj hb
      exact congrArg₂ List.cons (Prod.ext v (Prod.ext a b)) (ih t v' a' b')

lemma leaf (w : Tape) : read (.start false) (w.map Cell.sym) ↔ Leaf (V w) (A w) (F w) := by
  have hv : input (w.map Cell.sym) = V w := by simp [input,V,Cell.sym,Function.comp_def]
  have ha : left (w.map Cell.sym) = A w := by simp [left,A,Cell.sym,Function.comp_def]
  have hb : right (w.map Cell.sym) = F w := by simp [right,F,Cell.sym,Function.comp_def]
  refine ⟨fun h => ⟨_,hv,ha,hb,h⟩,?_⟩
  rintro ⟨l,x,y,z,h⟩
  rw [projections _ l (hv.trans x.symm) (ha.trans y.symm) (hb.trans z.symm)]
  exact h

lemma reach (n h : ℕ) (hh : h ≤ n) :
    Computes n h h .reach (fun v a b => Path v h a b) := by
  induction h with
  | zero =>
    intro B w k hw _ hb _
    refine ⟨_,.more (parent_room _ hw hh hb) rfl
      (check (.start false) w k (by unfold budget at hb;omega)),?_⟩
    exact decide_eq_true_iff.trans (leaf w)
  | succ h ih =>
    have g := enumerate hh (middle_trial (ih (by omega)) hh)
    intro B w k hw hk hb r
    obtain ⟨b,tr,e⟩ := g B w k hw hk hb r
    refine ⟨b,tr,e.trans ?_⟩
    dsimp only
    rw [Path,show (V w).length = n by simp [V,hw]]
    rfl

lemma run (n : ℕ) :
    Computes n (n+2) n .first (fun v _ _ =>
      ∃ a : Word, a.length = n ∧ ∃ b : Word, b.length = n ∧ Path v n a b) :=
  enumerate le_rfl (fst_trial (enumerate le_rfl (snd_trial (reach n n le_rfl) le_rfl)) le_rfl)

def initial (v : Word) : Cfg := ⟨.load,init v,[],[],0⟩
def final (v : Word) (b : Bool) : Cfg := ⟨.done b,[],[],[],v.length⟩
def bound (n : ℕ) := 3*(n+1)^2

theorem decides (v : Word) :
    ∃ b, Trace (bound v.length) (initial v) (final v b) ∧ (b = true ↔ PW v) := by
  have h : (init v).length = v.length := by simp [init]
  have a : budget v.length (v.length+2) ≤ bound v.length := by unfold budget bound;nlinarith
  have b : 2*v.length ≤ bound v.length := by unfold bound;nlinarith
  have r : rank (C (init v)) = 0 := by
    clear a b h
    induction v with
    | nil => rfl
    | cons x v ih =>
      change false.toNat + 2 * rank (C (init v)) = 0
      rw [ih];rfl
  obtain ⟨ans,tr,e⟩ := run v.length (bound v.length) (init v) [] h trivial (by simpa) r
  have l : Trace (bound v.length) (initial v) (entry .first (init v) [] v.length) := by
    simpa [initial,h] using load (B:=bound v.length) (init v) [] 0 (by simp [h,b])
  have f : Trace (bound v.length) (ret ans [] v.length) (final v ans) := by
    exact single (by simp [space,ret];omega) rfl (by simp [space,final];omega)
  refine ⟨ans,(l.trans tr).trans f,e.trans ?_⟩
  rw [show V (init v) = v by simp [V,init,Function.comp_def]]
  exact search_iff v
end Stack
#print axioms Stack.decides
