import ScalarMpc.Route

/-! From a complete finite diagonal branch table, optionally with extra guard
instructions, to the original scalar-input, globally feasible MPC problem. -/
namespace ScalarMpc.Register
noncomputable section

structure Branch where
  a : ℚ
  u : ℚ
  v : ℚ
  nz : a ≠ 0

def Branch.apply (t : Branch) (x : Pt) : Pt :=
  (t.a*x.1 + t.u, (t.a:ℝ)⁻¹*x.2 + t.v)

variable {ι : Type} [Fintype ι]

lemma routeDiagonal {D : ι → Set Pt} (hc : ∀ i, IsCompact (D i))
    (c d : ι → ℚ) (h : Located D (place (fun _ p => p.2) d)) (t : ι → Branch) :
    Route D (place (fun _ p => p.1) c) (place (fun _ p => p.2) d)
      (fun i p => ((t i).apply p).1) (fun i p => ((t i).apply p).2) := by
  let X : Coord ι := fun _ p => p.1
  let Y : Coord ι := fun _ p => p.2
  let Y₁ : Coord ι := fun i p => p.2 - (t i).a*p.1
  let X₂ : Coord ι := fun i p => p.1 + (((t i).a:ℝ)⁻¹-1)*Y₁ i p
  let Y₃ : Coord ι := fun i p => ((t i).a:ℝ)⁻¹*p.2
  let U' : Coord ι := fun i p => ((t i).apply p).1
  let V' : Coord ι := fun i p => ((t i).apply p).2
  obtain ⟨a,ha⟩ := relocatable (x := X) hc (by intro i; exact continuous_fst)
  obtain ⟨b,hb⟩ := relocatable (x := Y₁) hc (by intro i; unfold Y₁; fun_prop)
  obtain ⟨e,he⟩ := relocatable (x := X₂) hc (by intro i; unfold X₂ Y₁; fun_prop)
  obtain ⟨f,hf⟩ := relocatable (x := Y₃) hc (by intro i; unfold Y₃; fun_prop)
  obtain ⟨r,hr,hr'⟩ := radius (x := U') hc (by intro i; unfold U' Branch.apply; fun_prop)
  obtain ⟨s,_,hs'⟩ := radius (x := V') hc (by intro i; unfold V' Branch.apply; fun_prop)
  have step0 := moveQ (x := X) h c a
  have step1 := (shiftQ (x := Y) (u := Y₁) a d b (fun i => -(t i).a) ha
    (by intros; simp [X,Y,Y₁,sub_eq_add_neg])).flip
  have step2 := shiftQ (x := X) (u := X₂) b a e (fun i => (t i).a⁻¹-1) hb
    (by intros; simp [X,X₂])
  have step3 := (shiftQ (x := Y₁) (u := Y₃) e b f (fun _ => 1) he (by
    intro i p
    have hn : ((t i).a:ℝ) ≠ 0 := by exact_mod_cast (t i).nz
    simp [Y₃,X₂,Y₁]; field_simp; ring)).flip
  have step4 : Route D (place X₂ e) (place Y₃ f) (place U' (offset r)) (place Y₃ f) := by
    apply updateQ hf (fun i => ⟨(t i).a-1, (t i).u+offset r i-e i-((t i).a-1)*f i⟩)
    intro i p
    have hn : ((t i).a:ℝ) ≠ 0 := by exact_mod_cast (t i).nz
    simp only [place,X₂,Y₁,Y₃,Line.atR,U',Branch.apply]
    push_cast; field_simp; ring
  have step5 : Route D (place Y₃ f) (place U' (offset r))
      (place V' (offset s)) (place U' (offset r)) := by
    apply updateQ (locate hr hr') (fun i => ⟨0,(t i).v+offset s i-f i⟩)
    intro i p
    simp [place,Y₃,Line.atR,V',Branch.apply]; ring
  exact ((((((step0.trans step1).trans step2).trans step3).trans step4).trans step5.flip).trans
    (forget hr')).trans (forget hs').flip

variable {κ : Type} [Fintype κ]

def dom (q : ι → Band) (r : κ → Band) (z : ι × κ) : Set Pt :=
  {x | (q z.1).has x.1 ∧ (r z.2).has x.2}

omit [Fintype ι] [Fintype κ] in
lemma dom_compact (q : ι → Band) (r : κ → Band) (z : ι × κ) :
    IsCompact (dom q r z) := (q z.1).compact.prod (r z.2).compact

lemma routeGrid (q : ι → Band) (r : κ → Band) (hq : Separated q) (hr : Separated r)
    (t : ι × κ → Branch) :
    Route (dom q r) (fun _ p => p.1) (fun _ p => p.2)
      (fun i p => ((t i).apply p).1) (fun i p => ((t i).apply p).2) := by
  obtain ⟨R,hR,hb⟩ := bandBound r
  let d := fun z : ι × κ => offset R z.1
  obtain ⟨f,hf,hg⟩ := interpolate q hq (fun i => ⟨0,offset R i⟩)
  have hh : Located (dom q r) (place (fun _ p => p.2) d) :=
    ⟨_, separateBlocks r hr hR hb,fun _ _ hp => Band.shift_has hp.2 _⟩
  have hh' : Route (dom q r) (fun _ p => p.1) (fun _ p => p.2)
      (place (fun _ p => p.1) (fun _ => 0)) (place (fun _ p => p.2) d) := by
    refine ⟨_,buildV hf,fun i p hp => ⟨trivial,?_⟩⟩
    simp [V,total,place,hg _ _ hp.1,Line.atR,d]
  exact hh'.trans (routeDiagonal (dom_compact _ _) _ _ hh t)

def Orbit {α : Type} (R : α → α → Prop) :=
  ∃ x : ℕ → α, ∀ n, R (x n) (x (n+1))

def GridStep (q : ι → Band) (r : κ → Band) (t : ι × κ → Branch)
    (P Q : ℝ → Prop) (x y : Pt) : Prop :=
  P x.1 ∧ Q x.2 ∧ ∃ z, x ∈ dom q r z ∧ y = (t z).apply x

variable [Nonempty ι] [Nonempty κ]

theorem grid_compiler (q : ι → Band) (r : κ → Band) (hq : Separated q) (hr : Separated r)
    (t : ι × κ → Branch) {P Q : ℝ → Prop}
    (hP : Builds (testR P)) (hQ : Builds (testR Q)) :
    ∃ a, Builds a ∧ bounded a ∧
      ∀ x y, (a.ok x ∧ y = a.go x) ↔ GridStep q r t P Q x y := by
  obtain ⟨a,ha,he⟩ := routeGrid q r hq hr t
  have hb := (buildTestQ hP).comp (hQ.comp ((buildTestQ (testUnion q)).comp
    ((testUnion r).comp ha)))
  refine ⟨_,hb,?_,?_⟩
  · refine ⟨⋃ z, dom q r z, isCompact_iUnion (dom_compact q r), ?_⟩
    rintro x ⟨_,_,⟨i,hi⟩,⟨j,hj⟩,_⟩
    exact Set.mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  · intro x y
    constructor
    · rintro ⟨⟨h1,h2,⟨i,hi⟩,⟨j,hj⟩,_⟩,hy⟩
      exact ⟨h1,h2,(i,j),⟨hi,hj⟩,hy.trans (he (i,j) x ⟨hi,hj⟩).2⟩
    · rintro ⟨h1,h2,z,hz,hy⟩
      obtain ⟨ho,hg⟩ := he z x hz
      exact ⟨⟨h1,h2,⟨z.1,hz.1⟩,⟨z.2,hz.2⟩,ho⟩,hy.trans hg.symm⟩

theorem grid_MPC (q : ι → Band) (r : κ → Band) (hq : Separated q) (hr : Separated r)
    (t : ι × κ → Branch) {P Q : ℝ → Prop}
    (hP : Builds (testR P)) (hQ : Builds (testR Q)) :
    ∃ (I : MPCInstance) (T : Vec3 → Vec3), I.Realizes T ∧
      (∀ i, I.h i = 0) ∧ (∀ i, I.d i = -1) ∧ I.b = ![0,0,1] ∧
      (IsGAS T ↔ ¬ Orbit (GridStep q r t P Q)) := by
  obtain ⟨a,ha,hb,he⟩ := grid_compiler q r hq hr t hP hQ
  obtain ⟨I,T,hR,hh,hd,hb',hi⟩ := toMPC ha hb
  refine ⟨I,T,hR,hh,hd,hb',?_⟩
  simpa only [infinite, he, Orbit] using hi

end
end ScalarMpc.Register
