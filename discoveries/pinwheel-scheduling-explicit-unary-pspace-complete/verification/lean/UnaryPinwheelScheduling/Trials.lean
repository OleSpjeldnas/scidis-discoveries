import UnaryPinwheelScheduling.Counter
open UnaryPinwheel Scan
namespace Stack

def budget (n q : ℕ) := q * (n+1) + 2*n + 1
abbrev Test := Word → Word → Word → Prop
abbrev Predicate := Word → Word → Word → Word → Prop
def result (m : Mode) (b : Bool) (w : Tape) (k : Store) (d : ℕ) : Cfg :=
  if b then ret true k d else next m w k d

def Computes (n q d : ℕ) (m : Mode) (P : Test) :=
  ∀ (B : ℕ) (w : Tape) (k : Store), w.length = n → border k → k.length + budget n q ≤ B →
    rank (C w) = 0 →
    ∃ b, Trace B (entry m w k d) (ret b k d) ∧ (b = true ↔ P (V w) (A w) (F w))

def Trial (n q d : ℕ) (m : Mode) (P : Predicate) :=
  ∀ (B : ℕ) (w : Tape) (k : Store), w.length = n → border k → k.length + budget n q ≤ B →
    ∃ b, Trace B (entry m w k d) (result m b w k d) ∧
      (b = true ↔ P (V w) (A w) (F w) (C w))

def ExistsWord (n : ℕ) (P : Predicate) : Test := fun v a b =>
  ∃ x : Word, x.length = n ∧ P v a b x

def Remaining (n : ℕ) (P : Predicate) (w : Tape) :=
  ∃ x : Word, x.length = n ∧ rank (C w) ≤ rank x ∧ P (V w) (A w) (F w) x

lemma sweep {n q d : ℕ} {m : Mode} {P : Predicate} (hd : d ≤ n) (trial : Trial n q d m P)
    (B : ℕ) (k : Store) (hk : border k) (hb : k.length + budget n q ≤ B) (w : Tape)
    (hw : w.length = n) :
    ∃ b, Trace B (entry m w k d) (ret b k d) ∧ (b = true ↔ Remaining n P w) := by
  induction g : 2^n - rank (C w) using Nat.strong_induction_on generalizing w with
  | ind u ih =>
    obtain ⟨b,tr,h⟩ := trial B w k hw hk hb
    have room' : w.length + k.length + d ≤ B := by unfold budget at hb;omega
    cases b
    case true =>
      exact ⟨true,tr,iff_of_true rfl ⟨C w,by simpa [C] using hw,le_rfl,h.mp rfl⟩⟩
    case false =>
      have no : ¬ P (V w) (A w) (F w) (C w) := fun x => Bool.false_ne_true (h.mpr x)
      have gt (x : Word) (hx : x.length = n) (e : rank (C w) ≤ rank x)
          (hP : P (V w) (A w) (F w) x) : rank (C w) < rank x := by
        exact e.lt_of_ne (fun eq => no ((rank_inj _ _ (by simp [C,hw,hx]) eq).symm ▸ hP))
      have run := tr.trans (bump m w k d room')
      obtain ⟨hl,hv,ha,hf,hr⟩ := advance_spec true w
      rw [hw] at hl hr
      cases he : (advance true w).1
      case true =>
        rw [he] at run hr
        refine ⟨false,run,iff_of_false Bool.false_ne_true ?_⟩
        rintro ⟨x,hx,e,hp⟩
        have a := gt x hx e hp
        have b := rank_lt x
        rw [hx] at b
        simp at hr
        omega
      case false =>
        rw [he] at run hr
        simp at hr
        have less : 2^n - rank (C (advance true w).2) < u := by
          have a := rank_lt (C w)
          rw [show (C w).length = n by simp [C,hw]] at a
          omega
        obtain ⟨b,r,t⟩ := ih _ less _ hl rfl
        refine ⟨b,run.trans r,t.trans ?_⟩
        unfold Remaining
        rw [hv,ha,hf,hr]
        constructor
        · rintro ⟨x,l,e,hp⟩;exact ⟨x,l,by omega,hp⟩
        · rintro ⟨x,l,e,hp⟩;exact ⟨x,l,gt x l e hp,hp⟩

lemma enumerate {n q d : ℕ} {m : Mode} {P : Predicate} (hd : d ≤ n)
    (trial : Trial n q d m P) : Computes n q d m (ExistsWord n P) := by
  intro B w k hw hk hb he
  obtain ⟨b,tr,h⟩ := sweep hd trial B k hk hb w hw
  exact ⟨b,tr,by simpa [Remaining,ExistsWord,he] using h⟩
end Stack
#print axioms Stack.enumerate
