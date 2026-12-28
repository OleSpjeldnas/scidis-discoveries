import ScalarMpc.ConvexRows
namespace ScalarMpc.Register
open GuardedSystem
noncomputable section
variable {G E : GuardedSystem} {v s : ℚ} {L K L' K' : List Row3}

def Spread (L K : List Row3) := ∀ z ∈ L, ∃ x ∈ K, ∃ y ∈ K, Segment x y z

lemma Spread.append (h : Spread L K) (h' : Spread L' K') : Spread (L++L') (K++K') := by
  intro z hz
  rcases List.mem_append.mp hz with hl|hr
  · obtain ⟨x,hx,y,hy,e⟩ := h z hl
    exact ⟨x,List.mem_append_left _ hx,y,List.mem_append_left _ hy,e⟩
  · obtain ⟨x,hx,y,hy,e⟩ := h' z hr
    exact ⟨x,List.mem_append_right _ hx,y,List.mem_append_right _ hy,e⟩
lemma Spread.refl (L : List Row3) : Spread L L :=
  fun z hz => ⟨z,hz,z,hz,0,⟨le_rfl,zero_le_one⟩,fun i => (avg_same _ _).symm⟩
lemma Spread.cons (h : Spread L K) (r : Row3) : Spread (r::L) (r::K) :=
  (Spread.refl [r]).append h

lemma Hull.A0 (h : Hull G E v) (r : Row3) : r ∈ G.rowsA 0 ↔ r ∈ E.rowsA 0 := by
  simp only [rowsA,h.H,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨f,hf,g,hg,rfl⟩
    obtain ⟨x,hx,_,_,e⟩ := h.F.fwd f hf
    exact ⟨x,hx,g,hg,e.1.A g⟩
  · rintro ⟨x,hx,g,hg,rfl⟩
    obtain ⟨z,hz,e⟩ := h.F.rev x hx
    exact ⟨z,hz,g,hg,(e.A g).symm⟩

lemma Hull.B0 (h : Hull G E v) (r : Row3) : r ∈ G.rowsB 0 ↔ r ∈ E.rowsB 0 := by
  simp only [rowsB,h.H,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨f,hf,g,hg,rfl⟩
    obtain ⟨x,hx,_,_,e⟩ := h.J.fwd f hf
    exact ⟨x,hx,g,hg,e.1.B g⟩
  · rintro ⟨x,hx,g,hg,rfl⟩
    obtain ⟨z,hz,e⟩ := h.J.rev x hx
    exact ⟨z,hz,g,hg,(e.B g).symm⟩

lemma Hull.C (h : Hull G E v) (s : ℚ) : G.rowsC s = E.rowsC s := by simp [rowsC,h.H]

lemma Hull.den (h : Hull G E v) (hd : E.DenomsPos s) : G.DenomsPos s := by
  unfold DenomsPos
  rw [h.H]
  refine ⟨hd.1,hd.2.1,fun j hj g hg => ?_⟩
  obtain ⟨x,hx,y,hy,e⟩ := h.J.fwd j hj
  exact e.pos h.w (hd.2.2 _ hx _ hg) (hd.2.2 _ hy _ hg)

lemma Hull.spreadA (h : Hull G E v) (s : ℚ) : Spread (G.rowsA s) (E.rowsA s) := by
  simp only [Spread,rowsA,h.H,List.mem_flatMap,List.mem_map]
  rintro _ ⟨f,hf,g,hg,rfl⟩
  obtain ⟨x,hx,y,hy,e⟩ := h.F.fwd f hf
  exact ⟨_,⟨x,hx,g,hg,rfl⟩,_,⟨y,hy,g,hg,rfl⟩,e.A h.w s g⟩

lemma Hull.spreadB (h : Hull G E v) (hd : E.DenomsPos s) :
    Spread (G.rowsB s) (E.rowsB s) := by
  simp only [Spread,rowsB,h.H,List.mem_flatMap,List.mem_map]
  rintro _ ⟨f,hf,g,hg,rfl⟩
  obtain ⟨x,hx,y,hy,e⟩ := h.J.fwd f hf
  exact ⟨_,⟨x,hx,g,hg,rfl⟩,_,⟨y,hy,g,hg,rfl⟩,
    e.B h.w (hd.2.2 _ hx _ hg) (hd.2.2 _ hy _ hg)⟩

lemma Hull.spreadC (h : Hull G E v) (s : ℚ) : Spread (G.rowsC s) (E.rowsC s) := by
  rw [h.C]; exact Spread.refl _

lemma Hull.forward (h : Hull G E v) (hs : 0 < s) (i : Fin 3)
    (hf : Spread L K) (ht : Spread L' K')
    (he : ∀ l ∈ K, ∀ r ∈ K', (r-l) i > 2*s*E.boundP' * rowL1 (r-l)) :
    ∀ l ∈ L, ∀ r ∈ L', (r-l) i > 2*s*G.boundP' * rowL1 (r-l) := by
  intro l hl r hr
  obtain ⟨x,hx,y,hy,e⟩ := hf l hl
  obtain ⟨a,ha,b,hb,d⟩ := ht r hr
  have hp : 0 ≤ E.boundP' := zero_le_one.trans (E.hP_ge.trans E.boundP'_ge_P)
  have hq : 0 ≤ 2*s*E.boundP' := by positivity
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.bound_le (by positivity : 0 ≤ 2*s)) (rowL1_nonneg (r-l)))
  exact (d.sub l).margin hq ((e.left a).margin hq (he x hx a ha) (he y hy a ha))
    ((e.left b).margin hq (he x hx b hb) (he y hy b hb))

end
end ScalarMpc.Register
