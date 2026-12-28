import ScalarMpc.Guards

/-! Infinite real orbits and infinite symbolic orbits coincide. This is over
arbitrary starts, with no initialization or well-formed-tail assumption. -/
namespace ScalarMpc.Register.Machine
open Stack
noncomputable section
variable {S A I J : Type} [Fintype A] [Fintype S] (M : Machine S A I J)

def encodeConf (c : Conf S A) := pair (some c.state) (enc c.left) (enc c.right)

lemma encode_step {n : ℕ} {c d : Conf S A} (h : M.Step n c d) :
    M.RealStep n (encodeConf c) (encodeConf d) := by
  obtain ⟨hl,hr,i,j,w,u,v,ht,he,hf,rfl⟩ := h
  refine ⟨c.state,i,j,enc u,enc v,enc_unit _,enc_unit _,?_,?_,?_,?_⟩
  · simp [encodeConf,he,hf,enc_cat]
  · rw [← enc_cat,← he,report_exact M.hblank]
    exact hl
  · rw [← enc_cat,← hf,report_exact M.hblank]
    exact hr
  · simp [encodeConf,rewrite,ht,enc_cat]

theorem orbits (n : ℕ) : Orbit (M.RealStep n) ↔ Orbit (M.Step n) := by
  constructor
  · rintro ⟨p,h⟩
    unfold RealStep at h
    choose s i j x y hx hy hp hl hr hq using h
    let u := fun t => pack (M.l.word (i t)) (x t)
    let v := fun t => pack (M.r.word (j t)) (y t)
    let c := fun t => Conf.mk (s t) (dec M.blank (u t)) (dec M.blank (v t))
    refine ⟨c,fun t => ?_⟩
    have e := pair_eq (pack_unit _ (hx t)) (pack_unit _ (hx (t+1)))
      ((hq t).symm.trans (hp (t+1)))
    refine ⟨fun hs hrep => hl t hs (report_sound M.hblank n _ hrep),
      fun hs hrep => hr t hs (report_sound M.hblank n _ hrep),?_⟩
    cases ht : M.transition (s t) (i t) (j t) with
    | none => simp [rewrite,ht] at e
    | some w =>
      simp only [rewrite,ht,Option.some.injEq] at e
      refine ⟨i t,j t,w,dec M.blank (x t),dec M.blank (y t),ht,
        dec_pack _ _ (hx t),dec_pack _ _ (hy t),?_⟩
      simp only [c,u,v,← e.1,← e.2.1,← e.2.2,dec_pack _ _ (hx t),dec_pack _ _ (hy t)]
  · rintro ⟨c,h⟩
    exact ⟨fun t => encodeConf (c t),fun t => M.encode_step (h t)⟩

variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem mpc (n : ℕ) :
    ∃ (D : MPCInstance) (T : Vec3 → Vec3), D.Realizes T ∧
      (∀ i, D.h i = 0) ∧ (∀ i, D.d i = -1) ∧ D.b = ![0,0,1] ∧
      (IsGAS T ↔ ¬ Orbit (M.Step n)) := by
  obtain ⟨a,ha,hb,he⟩ := M.compile n
  obtain ⟨D,T,hD,hh,hd,hb',hi⟩ := toMPC ha hb
  refine ⟨D,T,hD,hh,hd,hb',?_⟩
  rw [← M.orbits n]
  simpa only [infinite,he,Orbit] using hi

end
end ScalarMpc.Register.Machine
