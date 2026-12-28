import UnaryPinwheelScheduling.Trials
open UnaryPinwheel Scan
namespace Stack
variable {B n q d : ℕ} {w : Tape} {k : Store} {P : Test}
def startCall (t : Tag) (w : Tape) (k : Store) (d : ℕ) : Cfg := ⟨.save t,w,[],k,d⟩
def resume (t : Tag) (b : Bool) (w : Tape) (k : Store) (d : ℕ) : Cfg :=
  if t = .lhs ∧ b = true then startCall .rhs w k d else result t.parent b w k (d+t.cost)

lemma dispatcher (t : Tag) (b : Bool) (hk : border k)
    (hb : w.length + k.length + d + 1 ≤ B) :
    Trace B (restored t b w k (d+t.cost)) (resume t b w k d) := by
  have ht : t.cost ≤ 1 := by cases t <;> decide
  have hx : space (restored t b w k (d+t.cost)) ≤ B := by simp [space,restored];omega
  cases b
  · refine single hx ?_ ?_
    · simp only [resume,Bool.false_eq_true,and_false,↓reduceIte]
      rcases k with _|⟨x|g,k⟩
      · rfl
      · cases hk
      · rfl
    · simp [space,resume,result,next];omega
  · by_cases e : t = .lhs
    · subst t
      refine single hx ?_ ?_
      · rcases k with _|⟨x|g,k⟩
        · rfl
        · cases hk
        · rfl
      · simp [space,resume,startCall];omega
    · rw [resume,ite_eq_right_iff.mpr (fun h => (e h.1).elim)]
      refine .more (y:=⟨.clearW,w,[],k,d+t.cost⟩) hx ?_ (clearW _ _ _ (by omega))
      rcases k with _|⟨x|g,k⟩
      · cases t <;> first | rfl | contradiction
      · cases hk
      · cases t <;> first | rfl | contradiction

lemma leg (t : Tag) (child : Computes n q d t.child P) (hd : d ≤ n)
    (hw : w.length = n) (hb : k.length + budget n (q+1) ≤ B) (hk : border k) :
    ∃ b, Trace B (startCall t w k d) (resume t b w k d) ∧
      (b = true ↔ P (V (w.map t.send)) (A (w.map t.send)) (F (w.map t.send))) := by
  have cost : (push t w k).length + budget n q ≤ B := by
    rw [push_len];unfold budget at *;rw [Nat.add_mul,one_mul] at hb;omega
  obtain ⟨b,tr,h⟩ := child B (w.map t.send) (push t w k) (by simp [hw]) trivial cost (fresh ..)
  have a : 2*w.length + k.length + d + 1 ≤ B := by
    unfold budget at hb
    rw [Nat.add_mul,one_mul] at hb
    omega
  exact ⟨b,(((call t w k d a).trans tr).trans (recover t b w k d (by omega))).trans
    (dispatcher t b hk (by omega)),h⟩

lemma parent_room {q : ℕ} (m : Mode) (hw : w.length = n) (hd : d ≤ n)
    (hb : k.length + budget n q ≤ B) : space (entry m w k d) ≤ B := by
  unfold budget at hb;simp [entry,space];omega

lemma fst_trial (child : Computes n q d .second P) (hd : d ≤ n) :
    Trial n (q+1) d .first (fun v _ _ x => P v x (List.replicate v.length false)) := by
  intro B w k hw hk hb
  obtain ⟨b,tr,h⟩ := leg .fst child hd hw hb hk
  refine ⟨b,.more (parent_room _ hw hd hb) rfl tr,?_⟩
  simpa [V,A,F,C,Tag.send,Function.comp_def] using h

lemma snd_trial (child : Computes n q d .reach P) (hd : d ≤ n) :
    Trial n (q+1) d .second (fun v a _ x => P v a x) := by
  intro B w k hw hk hb
  obtain ⟨b,tr,h⟩ := leg .snd child hd hw hb hk
  refine ⟨b,.more (parent_room _ hw hd hb) rfl tr,?_⟩
  simpa [V,A,F,C,Tag.send,Function.comp_def] using h

lemma middle_trial (child : Computes n q d .reach P) (hd : d+1 ≤ n) :
    Trial n (q+1) (d+1) .reach (fun v a b x => P v a x ∧ P v x b) := by
  intro B w k hw hk hb
  obtain ⟨b,tr,h⟩ := leg .lhs child (by omega) hw hb hk
  have l : b = true ↔ P (V w) (A w) (C w) := by
    simpa [V,A,F,C,Tag.send,Function.comp_def] using h
  cases b
  · exact ⟨false,.more (parent_room _ hw hd hb) rfl tr,iff_of_false Bool.false_ne_true
      (fun he => Bool.false_ne_true (l.mpr he.1))⟩
  · obtain ⟨c,r,g⟩ := leg .rhs child (by omega) hw hb hk
    have rb : c = true ↔ P (V w) (C w) (F w) := by
      simpa [V,A,F,C,Tag.send,Function.comp_def] using g
    exact ⟨c,.more (parent_room _ hw hd hb) rfl (tr.trans r),
      rb.trans ⟨fun e => ⟨l.mp rfl,e⟩,And.right⟩⟩
end Stack
