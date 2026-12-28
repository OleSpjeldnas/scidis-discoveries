import ScalarMpc.Simulation

/-! Uniform compiler. A template fixes the length, all slopes, and both list
shapes. Each intercept is c+d*v. The one scalar v will be B^(-n). -/
namespace ScalarMpc.Register
open Clock ClockBridge Filter
noncomputable section

structure APiece where
  l : ℚ
  k : ℚ
  c : ℚ
  d : ℚ

def APiece.get (p : APiece) (v : ℚ) : QPiece := ⟨p.l,p.k,p.c+p.d*v⟩

structure APhase where
  β : ℚ
  Q : List APiece
  J : List APiece
  ne : Q ≠ []

def APhase.get (p : APhase) (v : ℚ) : LocalPhase :=
  ⟨p.β,p.Q.map (·.get v),p.J.map (·.get v),by simp [p.ne]⟩

def freeze (p : LocalPhase) : APhase :=
  let f := fun r : QPiece => APiece.mk r.l r.k r.h 0
  ⟨p.β,p.Qlist.map f,p.Jextra.map f,by simp [p.hQ_ne]⟩

@[simp] lemma freeze_get (p : LocalPhase) (v : ℚ) : (freeze p).get v = p := by
  simp [freeze,APhase.get,List.map_map,Function.comp_def,APiece.get]

abbrev Template := List APhase
def inst (v : ℚ) (T : Template) : Code := T.map (·.get v)
@[simp] lemma inst_length (v : ℚ) (T : Template) : (inst v T).length = T.length := by
  simp [inst]
@[simp] lemma inst_append (v : ℚ) (T U : Template) :
    inst v (T++U) = inst v T ++ inst v U := by simp [inst]
@[simp] lemma inst_freeze (v : ℚ) (w : Code) :
    inst v (w.map freeze) = w := by simp [inst,Function.comp_def]

def Synth (a : ℚ → Act) : Prop :=
  ∃ C : ℕ, ∀ᶠ p : ℕ in atTop, ∀ j : ℕ, j + C*p ≤ size p - 2 →
    ∃ T : Template, T.length ≤ C*p ∧ ∀ v, Ordinary (size p) (inst v T) ∧
      run (size p) j (inst v T) = a v

lemma Builds.const {a : Act} (ha : Builds a) : Synth (fun _ => a) := by
  obtain ⟨C,hC⟩ := ha
  refine ⟨C,?_⟩
  filter_upwards [hC] with p hp j hj
  obtain ⟨u,hu,hl,hr⟩ := hp j hj
  exact ⟨u.map freeze,by simpa,fun v => by simpa using And.intro hu hr⟩

lemma Synth.comp {a b : ℚ → Act} (ha : Synth a) (hb : Synth b) :
    Synth (fun v => a v ⋙ᵣ b v) := by
  obtain ⟨C,hC⟩ := ha
  obtain ⟨D,hD⟩ := hb
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with p h k j hj
  rw [add_mul] at hj
  obtain ⟨u,hl,hu⟩ := h j (by omega)
  obtain ⟨w,hm,hw⟩ := k (j+u.length) (by omega)
  refine ⟨u++w,by rw [List.length_append,add_mul]; omega,fun v => ?_⟩
  rw [inst_append,run_append,inst_length,(hu v).2,(hw v).2]
  exact ⟨ordinary_append (hu v).1 (hw v).1,rfl⟩

structure ALine where
  m : ℚ
  c : ℚ
  d : ℚ

def ALine.get (a : ALine) (v : ℚ) : Line := ⟨a.m,a.c+a.d*v⟩
def ALine.mkPiece (a : ALine) (p : ℕ) : APiece :=
  ⟨1,attenuate p*a.m,attenuate p*a.c,attenuate p*a.d⟩
def arow (p : ℕ) (a b c : ALine) : APhase :=
  ⟨2/5,[a.mkPiece p,b.mkPiece p],[c.mkPiece p],by simp⟩

lemma arow_get (p : ℕ) (a b c : ALine) (v : ℚ) :
    (arow p a b c).get v =
      row (piece p (a.get v)) (piece p (b.get v)) (piece p (c.get v)) := by
  simp [arow,ALine.mkPiece,APhase.get,APiece.get,row,piece,ALine.get,mul_add,mul_assoc]

lemma synthRow (a b c : ALine) :
    Synth (fun v => shearRow (a.get v) (b.get v) (c.get v)) := by
  refine ⟨62,?_⟩
  filter_upwards [size_large, small (a.get 0), small (b.get 0), small (c.get 0),
    eventually_ge_atTop 1] with p hp ha hb hc hp' j hj
  have hx : 0 < attenuate p := by unfold attenuate; positivity
  have hy : attenuate p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  obtain ⟨u,hu,hl,hr,h⟩ := align hp (size_even p) (by omega : j+17+12 ≤ size p-2)
  obtain ⟨ht,htl,htr⟩ := boost_info p hp
  refine ⟨(M (attenuate p)).map freeze ++
    (u.map freeze ++ ((arow p a b c :: (L (2/5)).map freeze) ++ (boost p).map freeze)),?_,?_⟩
  · simp only [List.length_append,List.length_map,List.length_cons,
      show (M (attenuate p)).length = 17 by rfl, show (L (2/5)).length = 16 by rfl,htl]
    omega
  · intro v
    have he : inst v (arow p a b c :: (L (2/5)).map freeze) =
        row (piece p (a.get v)) (piece p (b.get v)) (piece p (c.get v)) :: L (2/5) := by
      rw [← arow_get]
      exact congrArg (List.cons ((arow p a b c).get v)) (inst_freeze v (L (2/5)))
    simp only [inst_append,inst_freeze,he]
    constructor
    · refine ordinary_append (M_adm hp (by linarith) (by linarith))
        (ordinary_append hu (ordinary_append ?_ ht))
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact row_adm hp ha hb hc
      · exact L_adm hp (by norm_num : |(2/5:ℚ)| ≤ 1) z hz
    · rw [run_append,M_run,show (M (attenuate p)).length = 17 by rfl,
        run_append,hr,skip_comp,run_append,row_run h,htr,row_eq]

end
end ScalarMpc.Register
