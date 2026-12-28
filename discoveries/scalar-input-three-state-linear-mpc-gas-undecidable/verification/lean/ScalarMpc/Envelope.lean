import ScalarMpc.Uniform
/-! A single auxiliary specification holds both endpoints of every variable
row. We will inherit all strict comparisons from this one finite system. -/
namespace ScalarMpc.Register
open Clock ClockBridge
noncomputable section
variable {N : ℕ}

def joinRows (x y : List QPiece) := if x = y then x else x ++ y
lemma mem_join {x y : List QPiece} {z : QPiece} : z ∈ joinRows x y ↔ z ∈ x ∨ z ∈ y := by
  unfold joinRows; split
  · subst y; simp
  · simp

def APhase.envelope (p : APhase) : LocalPhase :=
  ⟨p.β,joinRows (p.get 0).Qlist (p.get 1).Qlist,
    joinRows (p.get 0).Jextra (p.get 1).Jextra,by
      unfold joinRows; split
      · exact (p.get 0).hQ_ne
      · simp [(p.get 0).hQ_ne]⟩

def Plan.envelope (T : Plan N) : PhaseSpec N where
  hN_ge := T.large
  hN_even := T.even
  phases := fun i => (T.phase i).envelope
  hadm := by
    intro i
    obtain ⟨hl,hu,h⟩ := T.legal 0 i
    have h' := (T.legal 1 i).2.2
    refine ⟨hl,hu,?_⟩
    split_ifs at h h' ⊢ with h₁ h₂
    · exact ⟨h.1,by simp only [APhase.envelope,h.2.1,h'.2.1,joinRows,↓reduceIte],
        by simp only [APhase.envelope,h.2.2,h'.2.2,joinRows,↓reduceIte]⟩
    · exact ⟨h.1,by simp only [APhase.envelope,h.2.1,h'.2.1,joinRows,↓reduceIte],
        by simp only [APhase.envelope,h.2.2,h'.2.2,joinRows,↓reduceIte]⟩
    · intro p hp
      simp only [APhase.envelope,List.mem_append,mem_join] at hp
      rcases hp with (h0|h1)|(h0|h1)
      · exact h p (List.mem_append_left _ h0)
      · exact h' p (List.mem_append_left _ h1)
      · exact h p (List.mem_append_right _ h0)
      · exact h' p (List.mem_append_right _ h1)

def Same (f g : Aff2) := f.a = g.a ∧ f.b = g.b
def Blend (v : ℚ) (x y z : Aff2) :=
  Same x z ∧ Same y z ∧ z.c = (1-v)*x.c + v*y.c

structure Cover (v : ℚ) (L K : List Aff2) : Prop where
  fwd : ∀ z ∈ L, ∃ x ∈ K, ∃ y ∈ K, Blend v x y z
  rev : ∀ x ∈ K, ∃ z ∈ L, Same x z

variable {v : ℚ} {L K L' K' : List Aff2}

lemma Cover.append (h : Cover v L K) (h' : Cover v L' K') :
    Cover v (L++L') (K++K') := by
  constructor
  · intro z hz
    rcases List.mem_append.mp hz with hl|hr
    · obtain ⟨x,hx,y,hy,e⟩ := h.fwd z hl
      exact ⟨x,List.mem_append_left _ hx,y,List.mem_append_left _ hy,e⟩
    · obtain ⟨x,hx,y,hy,e⟩ := h'.fwd z hr
      exact ⟨x,List.mem_append_right _ hx,y,List.mem_append_right _ hy,e⟩
  · intro x hx
    rcases List.mem_append.mp hx with hl|hr
    · obtain ⟨z,hz,e⟩ := h.rev x hl
      exact ⟨z,List.mem_append_left _ hz,e⟩
    · obtain ⟨z,hz,e⟩ := h'.rev x hr
      exact ⟨z,List.mem_append_right _ hz,e⟩

lemma cover_flat {ι : Type} (l : List ι) {a b : ι → List Aff2}
    (h : ∀ i, Cover v (a i) (b i)) : Cover v (l.flatMap a) (l.flatMap b) := by
  induction l with
  | nil => constructor <;> simp
  | cons i l ih => exact (h i).append ih

lemma cover_local (N i : ℕ) (tau β v : ℚ) (l : List APiece) :
    Cover v ((l.map (·.get v)).map (localFPiece N tau i β))
      ((joinRows (l.map (·.get 0)) (l.map (·.get 1))).map (localFPiece N tau i β)) := by
  let f := localFPiece N tau i β
  constructor
  · intro z hz
    simp only [List.mem_map] at hz
    obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hz
    refine ⟨f (p.get 0),List.mem_map.mpr ⟨_,mem_join.mpr
      (Or.inl (List.mem_map.mpr ⟨p,hp,rfl⟩)),rfl⟩,
      f (p.get 1),List.mem_map.mpr ⟨_,mem_join.mpr
      (Or.inr (List.mem_map.mpr ⟨p,hp,rfl⟩)),rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_⟩
    simp only [f,localFPiece,APiece.get]
    ring
  · intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    rcases mem_join.mp hq with h|h <;>
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h <;>
      exact ⟨f (p.get v), List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,rfl⟩,rfl,rfl⟩

lemma Plan.coverF (T : Plan N) (v tau : ℚ) (i : Fin (N+1)) :
    Cover v ((T.spec v).Fpieces tau i) (T.envelope.Fpieces tau i) :=
  cover_local N i.val tau (T.phase i).β v (T.phase i).Q

lemma Plan.coverE (T : Plan N) (v tau : ℚ) (i : Fin (N+1)) :
    Cover v ((T.spec v).JextraPieces tau i) (T.envelope.JextraPieces tau i) :=
  cover_local N i.val tau (T.phase i).β v (T.phase i).J

lemma mem_box {b f : Aff2} {c R ε : ℚ} :
    b ∈ boxComps4 f c R ε ↔ ∃ s t, b = boxComp f c R ε s t := by
  simp only [boxComps4,List.mem_cons,List.not_mem_nil,or_false,Bool.exists_bool]
  tauto

lemma Cover.boxes (h : Cover v L K) (c R ε : ℚ) :
    Cover v (L.flatMap (fun f => boxComps4 f c R ε))
      (K.flatMap (fun f => boxComps4 f c R ε)) := by
  constructor
  · intro z hz
    obtain ⟨f,hf,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨s,t,rfl⟩ := mem_box.mp hz
    obtain ⟨x,hx,y,hy,hs,ht,he⟩ := h.fwd f hf
    refine ⟨boxComp x c R ε s t,List.mem_flatMap.mpr ⟨x,hx,mem_box.mpr ⟨s,t,rfl⟩⟩,
      boxComp y c R ε s t,List.mem_flatMap.mpr ⟨y,hy,mem_box.mpr ⟨s,t,rfl⟩⟩,?_⟩
    cases s <;> simp [Blend,Same,boxComp,hs.1,hs.2,ht.1,ht.2,he] <;> ring
  · intro x hx
    obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨s,t,rfl⟩ := mem_box.mp hx
    obtain ⟨z,hz,hs⟩ := h.rev f hf
    exact ⟨boxComp z c R ε s t,List.mem_flatMap.mpr ⟨z,hz,mem_box.mpr ⟨s,t,rfl⟩⟩,
      by cases s <;> simp [Same,boxComp,hs.1,hs.2]⟩

end
end ScalarMpc.Register
