import UnaryPinwheelScheduling.AgeCode
open UnaryPinwheel
namespace Scan

lemma encode_cons (d : ℕ) (ds : List ℕ) : encodeUnary (d::ds) = encodeOne d ++ encodeUnary ds := rfl

lemma sound {s : Bool} {l : Row} (h : Parsed s l) :
    ∃ ds : List ℕ, (s = false → ds ≠ []) ∧ (∀ d ∈ ds, 0 < d) ∧ input l = encodeUnary ds ∧
      ∃ x y : Vec ds, left l = code ds x ∧ right l = code ds y ∧ Step s x y := by
  induction h with
  | nil =>
    let x : Vec [] := fun i => Fin.elim0 i
    exact ⟨[],by simp,by simp,rfl,x,x,rfl,rfl,(step_nil ..).mpr rfl⟩
  | reset r u h ih =>
    obtain ⟨ds,_,hp,hv,x,y,hx,hy,g⟩ := ih
    obtain ⟨v,a,b⟩ := rst_proj r u
    refine ⟨(r+(u+1))::ds,by simp,by simp;exact hp,by rw [input_app,v,hv,encode_cons],
      join ⟨r,by omega⟩ x,join ⟨0,by omega⟩ y,?_,?_,?_⟩
    · rw [left_app,a,hx,code,head_join,tail_join]
    · rw [right_app,b,hy,code,head_join,tail_join]
    · rw [step_cons,head_join,tail_join,tail_join]
      exact .inl ⟨rfl,rfl,g⟩
  | next s r u h ih =>
    obtain ⟨ds,_,hp,hv,x,y,hx,hy,g⟩ := ih
    obtain ⟨v,a,b⟩ := inc_proj r u
    refine ⟨(r+(u+2))::ds,by simp,by simp;exact hp,by rw [input_app,v,hv,encode_cons],
      join ⟨r,by omega⟩ x,join ⟨r+1,by omega⟩ y,?_,?_,?_⟩
    · rw [left_app,a,hx,code,head_join,tail_join]
    · rw [right_app,b,hy,code,head_join,tail_join]
    · rw [step_cons,head_join,head_join,tail_join,tail_join]
      exact .inr ⟨rfl,g⟩

lemma complete {s : Bool} {ds : List ℕ} (x y : Vec ds) (h : Step s x y) :
    ∃ l, Parsed s l ∧ input l = encodeUnary ds ∧ left l = code ds x ∧ right l = code ds y := by
  induction ds generalizing s with
  | nil =>
    obtain rfl := (step_nil ..).mp h
    exact ⟨[],.nil,rfl,rfl,rfl⟩
  | cons d ds ih =>
    let r := (head x).val
    rcases (step_cons ..).mp h with ⟨rfl,e,g⟩|⟨e,g⟩
    · obtain ⟨t,ht,hv,hx,hy⟩ := ih _ _ g
      let u := d-r-1
      have hu : r+(u+1) = d := by unfold u r;omega
      obtain ⟨v,a,b⟩ := rst_proj r u
      rw [hu] at v a b
      exact ⟨_,.reset r u ht,by rw [input_app,v,hv,encode_cons],
        by rw [left_app,a,hx,code],by rw [right_app,b,hy,code,e]⟩
    · obtain ⟨t,ht,hv,hx,hy⟩ := ih _ _ g
      let u := d-r-2
      have hu : r+(u+2) = d := by unfold u r;omega
      obtain ⟨v,a,b⟩ := inc_proj r u
      rw [hu] at v a b
      exact ⟨_,.next s r u ht,by rw [input_app,v,hv,encode_cons],
        by rw [left_app,a,hx,code],by rw [right_app,b,hy,code,e]⟩

def Leaf (v a b : Word) := ∃ l, input l = v ∧ left l = a ∧ right l = b ∧ read (.start false) l
lemma leaf_iff (v a b : Word) : Leaf v a b ↔
    ∃ ds, decodeUnary v = some ds ∧ ∃ x y : Vec ds,
      code ds x = a ∧ code ds y = b ∧ ageEdge ds.get x y := by
  constructor
  · rintro ⟨l,rfl,rfl,rfl,h⟩
    obtain ⟨ds,hne,hp,hv,x,y,hx,hy,g⟩ := sound ((parsed ..).mp h)
    exact ⟨ds,hv.symm ▸ decodeUnary_encodeUnary ds (hne rfl) hp,x,y,hx.symm,hy.symm,g⟩
  · rintro ⟨ds,hd,x,y,rfl,rfl,h⟩
    obtain ⟨l,g,v',a',b'⟩ := complete (s:=false) x y h
    exact ⟨l,v'.trans (decodeUnary_sound v ds hd).2.2,a',b',(parsed ..).mpr g⟩
end Scan
#print axioms Scan.leaf_iff
