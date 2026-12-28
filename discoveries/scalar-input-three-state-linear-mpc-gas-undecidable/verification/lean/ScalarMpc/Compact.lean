import ScalarMpc.Family
namespace ScalarMpc.Register
open Clock ClockBridge Filter
noncomputable section

def APiece.real (p : APiece) (z : ℝ × Pt) :=
  (p.l:ℝ)*z.2.1 + (p.k:ℝ)*z.2.2 + ((p.c:ℝ)+(p.d:ℝ)*z.1)

lemma real_eval (p : APiece) (v : ℚ) (x : Pt) :
    p.real (v,x) = eval x (p.get v) := by simp [APiece.real,eval,APiece.get]

lemma ext_max : ∀ (l : List APiece) (h : l ≠ []),
    ∃ F : ℝ × Pt → ℝ, Continuous F ∧ ∀ (v : ℚ) (x : Pt),
      F (v,x) = listMax (eval x) (l.map (·.get v)) (by simp [h])
  | [p],_ => ⟨p.real,by unfold APiece.real; fun_prop,fun v x => by
    simp only [List.map,listMax,real_eval]⟩
  | p::r::l,_ => by
    obtain ⟨F,hF,he⟩ := ext_max (r::l) (by simp)
    exact ⟨fun z => max (p.real z) (F z),
      (show Continuous p.real by unfold APiece.real; fun_prop).max hF,
      fun v x => by simp only [List.map,listMax,he,real_eval]⟩

lemma ext_min : ∀ (l : List APiece) (h : l ≠ []),
    ∃ F : ℝ × Pt → ℝ, Continuous F ∧ ∀ (v : ℚ) (x : Pt),
      F (v,x) = listMin (eval x) (l.map (·.get v)) (by simp [h])
  | [p],_ => ⟨p.real,by unfold APiece.real; fun_prop,fun v x => by
    simp only [List.map,listMin,real_eval]⟩
  | p::r::l,_ => by
    obtain ⟨F,hF,he⟩ := ext_min (r::l) (by simp)
    exact ⟨fun z => min (p.real z) (F z),
      (show Continuous p.real by unfold APiece.real; fun_prop).min hF,
      fun v x => by simp only [List.map,listMin,he,real_eval]⟩

lemma ext_run (N j : ℕ) (T : Template) :
    ∃ F : ℝ × Pt → Pt, Continuous F ∧ ∀ (v : ℚ) (x : Pt),
      F (v,x) = (run N j (inst v T)).go x := by
  induction T generalizing j with
  | nil => exact ⟨Prod.snd,continuous_snd,fun _ _ => rfl⟩
  | cons p T ih =>
    obtain ⟨F,hF,he⟩ := ih (j+1)
    have aux : ∃ G : ℝ × Pt → ℝ, Continuous G ∧ ∀ (v : ℚ) (x : Pt),
        G (v,x) = extremum N j (p.get v).Qlist (p.get v).hQ_ne x := by
      unfold extremum
      split
      · exact ext_max p.Q p.ne
      · exact ext_min p.Q p.ne
    obtain ⟨G,hG,hg⟩ := aux
    refine ⟨fun z => F (z.1,G z,z.2.2-(p.β:ℝ)*G z),?_,?_⟩
    · fun_prop
    · intro v x
      dsimp only
      rw [he,hg]
      rfl

theorem sharedBound {N : ℕ} {S : ℚ → PhaseSpec N} {T : Template}
    (hT : ∀ v, Linked (S v) (inst v T)) {K : Set Pt} (hK : IsCompact K)
    (hb : ∀ v x, (run N 0 (inst v T)).ok x → x ∈ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℚ, v ∈ Set.Icc (0:ℚ) 1 →
      ∀ x : ℕ → Pt, Moves (S v) x → (∀ t, (atTime (S v) t).ok (x t)) →
      ∀ t, |(x t).2 + (x t).1| ≤ M ∧ |(x t).2| ≤ M := by
  choose F hF he using fun i : Fin (N+1) => ext_run N 0 (T.take i.val)
  have hc : IsCompact (⋃ i : Fin (N+1), F i '' (Set.Icc (0:ℝ) 1 ×ˢ K)) :=
    isCompact_iUnion fun i => (isCompact_Icc.prod hK).image (hF i)
  obtain ⟨M,hM⟩ := hc.bddAbove_image
    (f := fun x : Pt => max |x.2+x.1| |x.2|) (by fun_prop)
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro v hv x hm ho t
  let k := t/(N+1)
  let i : Fin (N+1) := ⟨t%(N+1), Nat.mod_lt _ (by omega)⟩
  have hstart : x ((N+1)*k) ∈ K :=
    hb v _ ((round_link (S v) (hT v) hm k).2.mpr (fun _ _ => ho _))
  have ht : ((inst v T).take i.val).length = i.val := by
    rw [List.length_take,(hT v).1,min_eq_left i.isLt.le]
  have hpart := (track (S v) hm k 0 ((inst v T).take i.val) (by
    intro j hj
    rw [zero_add,List.getElem_take]
    exact step_link (S v) (hT v) k _ _)).1
  rw [zero_add,zero_add,ht,show i.val + (N+1)*k = t by exact Nat.mod_add_div _ _] at hpart
  have hv' : (v:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by exact_mod_cast hv.1,by exact_mod_cast hv.2⟩
  have hmem : x t ∈ ⋃ i : Fin (N+1), F i '' (Set.Icc (0:ℝ) 1 ×ˢ K) := by
    refine Set.mem_iUnion.mpr ⟨i,((v:ℝ),x ((N+1)*k)),⟨hv',hstart⟩,?_⟩
    rw [he]
    simpa only [inst,List.map_take] using hpart
  exact max_le_iff.mp ((hM ⟨x t,hmem,rfl⟩).trans (le_max_right 0 M))

end
end ScalarMpc.Register
