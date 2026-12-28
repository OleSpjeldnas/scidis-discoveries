import ScalarMpc.ScanTable
namespace ScalarMpc.Register.Scan
open Classical Function
noncomputable section
variable {Q A : Type} {N : ℕ}

namespace Tape
variable (T : Tape Q A N) (P : Program Q N) (n : ℕ)

def OK (k : ℕ) (x : Box Q A N) := ∀ j < k, T.safe P n ((T.tick P)^[j] x)
def Live (x : Box Q A N) := ∀ k, T.OK P n k x

lemma ok_succ {k : ℕ} {x : Box Q A N} :
    T.OK P n (k+1) x ↔ T.safe P n x ∧ T.OK P n k (T.tick P x) := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),fun j hj => ?_⟩
    rw [← iterate_succ_apply]
    exact h _ (by omega)
  · rintro ⟨hx,h⟩ (_|i) hi
    · exact hx
    · rw [iterate_succ_apply]
      exact h _ (by omega)

lemma live_step {x : Box Q A N} (h : T.Live P n x) :
    T.safe P n x ∧ T.Live P n (T.tick P x) :=
  ⟨((T.ok_succ P n).mp (h 1)).1, fun k => ((T.ok_succ P n).mp (h (k+1))).2⟩

lemma live_iff : Orbit (T.step P n) ↔ ∃ x, T.Live P n x := by
  constructor
  · rintro ⟨f,h⟩
    have eq (j : ℕ) : (T.tick P)^[j] (f 0) = f j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply',ih,(h j).2]
    exact ⟨f 0,fun _ i _ => by rw [eq]; exact (h i).1⟩
  · rintro ⟨x,h⟩
    exact ⟨fun j => (T.tick P)^[j] x,fun j => ⟨h (j+1) j (Nat.lt_succ_self _),(iterate_succ_apply' ..).symm⟩⟩

/-- Combining two directions in one finite-gap induction. In the reporting
case transport live states forward. Otherwise pull finite safety back. -/
structure Link (miss : Prop) (x y : Box Q A N) : Prop where
  live : T.Live P n x → T.Live P n y
  ok : miss → ∀ k, T.OK P n k y → T.OK P n k x

variable {T P n} {x y z : Box Q A N} {miss : Prop}
lemma Link.trans (h : T.Link P n miss x y) (g : T.Link P n miss y z) :
    T.Link P n miss x z := ⟨fun a => g.live (h.live a),fun m k a => h.ok m k (g.ok m k a)⟩

lemma Link.one (e : T.tick P x = y) (hs : miss → T.safe P n x) :
    T.Link P n miss x y := by
  subst y
  refine ⟨fun h => (T.live_step P n h).2,fun hm k hk => ?_⟩
  exact fun i hi => ((T.ok_succ P n).mpr ⟨hs hm,hk⟩) i (by omega)

lemma Link.no (h : ¬T.Live P n x) (g : ¬miss) : T.Link P n miss x y :=
  ⟨fun a => (h a).elim,fun a => (g a).elim⟩

lemma Link.land {d : Bool} {p : Site Q N} {l r : Stream' A}
    (e : T.arrive P d p l r = y) :
    T.Link P n miss (face d (.land p) l r) y :=
  .one ((T.tick_face P ..).trans e) (fun _ => (T.safe_face P ..).mpr (by simp))

lemma Link.call {d : Bool} {p : Site Q N} {l r : Stream' A}
    (e : T.tick P (face d (.call p) l r) = y) :
    T.Link P n miss (face d (.call p) l r) y :=
  .one e (fun _ => (T.safe_face P ..).mpr (by simp))


end Tape
end
end ScalarMpc.Register.Scan
