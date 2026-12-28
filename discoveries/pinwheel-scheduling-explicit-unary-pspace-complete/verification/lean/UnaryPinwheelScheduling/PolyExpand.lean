import UnaryPinwheelScheduling.PolyOrder
noncomputable section
open UnaryPinwheel
namespace PolyBridge.Win
open Cal
open scoped Classical
set_option maxHeartbeats 800000

variable {c : PrescribedCalendar}

def zph (l : Links c) (x : WB c l) : ℤ :=
  (crt3 (up c) (tp c) (qs c l).2.pos (cop_ut c) (qu c l).symm (qt c l).symm
    (which c l.1).val l.2.val
    ((complementaryPlacement (link c l) ⟨0,(link c l).hm⟩).privPhase x).val).choose
def privateAt (l : Links c) :=
  (complementaryPlacement (link c l) ⟨0,(link c l).hm⟩).privPhase
lemma zph_iff (l : Links c) (x : WB c l) (t : ℤ) :
    t ≡ zph l x [ZMOD ((U c*T c*qW c l:ℕ):ℤ)] ↔
    (lay c t = which c l.1 ∧ sub c t = l.2) ∧ priv l t = privateAt l x := by
  obtain ⟨hu,ht,hq⟩ := (crt3 (up c) (tp c) (qs c l).2.pos (cop_ut c) (qu c l).symm (qt c l).symm
    (which c l.1).val l.2.val (privateAt l x).val).choose_spec
  have a : res (up c) (zph l x) = which c l.1 := ((res_eq _).2 hu).trans (res_fin ..)
  have b : res (tp c) (zph l x) = l.2 := ((res_eq _).2 ht).trans (res_fin ..)
  have d : res (qs c l).2.pos (zph l x) = privateAt l x := ((res_eq _).2 hq).trans (res_fin ..)
  rw [mod_prod ((qu c l).mul_right (qt c l)).symm,mod_prod (cop_ut c),
    ← res_eq (up c),← res_eq (tp c),← res_eq (qs c l).2.pos,a,b,d];rfl

def freeIdx (i : Index c) (t : ℤ) : Index c :=
  Canon.vacancy (link c (i,sub c t)) (priv (i,sub c t) t)

lemma noBlock (i : Index c) (t : ℤ) (b : WB c (i,sub c t))
    (h : priv (i,sub c t) t = privateAt (i,sub c t) b) :
    freeIdx i t ≠ b.1 := by
  intro he
  let l := (i,sub c t)
  have hf : priv l t ∈ freeSetOf (link c l) b.1 := by
    rw [←he];exact Canon.vacancy_ok (link c l) (priv l t)
  exact (complementaryPlacement_free_iff _ ⟨0,(link c l).hm⟩ _ _).2 hf b.2 h.symm

section
variable {v : C c → ℕ} (A : (oldF c).Run v)
def phase : Job c → ℤ
  | .inl (.inl j) => U c * A.ph j
  | .inl (.inr i) => (which c i).val
  | .inr (.inl a) => a.val.2.val
  | .inr (.inr ⟨l,b⟩) => zph l b

def assign : Job c → ℤ → Name c
  | .inl (.inl j), t => old c (A.atC j (t / U c))
  | .inl (.inr i), t => win c i (freeIdx i t)
  | .inr (.inl a), _ => a.val.1
  | .inr (.inr ⟨l,b⟩), _ => win c l.1 b.1

lemma down {j : O c} {t : ℤ}
    (h : t ≡ phase A (orig c j) [ZMOD ((daily c).b (orig c j) : ℤ)]) :
    lay c t = zero c ∧ A.Due (t / U c) j := by
  change t ≡ (U c:ℤ)*A.ph j [ZMOD ((U c*(oldF c).b j:ℕ):ℤ)] at h
  have he : t ≡ 0 [ZMOD (U c:ℤ)] :=
    (restrict_lay h).trans (by rw [Int.modEq_iff_dvd];exact ⟨-A.ph j,by ring⟩)
  have he' : (U c:ℤ) ∣ t := by simpa using Int.modEq_iff_dvd.mp he.symm
  refine ⟨((res_eq (up c)).2 he).trans (res_fin _ (zero c)),?_⟩
  rw [Nat.cast_mul,← Int.mul_ediv_cancel' he'] at h
  exact Int.ModEq.mul_left_cancel' (by exact_mod_cast (up c).ne') h

lemma layer_of {t : ℤ} {a : Layer c} (h : t ≡ a.val [ZMOD (U c:ℤ)]) : lay c t = a :=
  ((res_eq (up c)).2 h).trans (res_fin ..)

abbrev Key (c : PrescribedCalendar) := Used c ⊕ Gap c
def address : Key c → Name c × Layer c := Sum.elim (useAt c) Subtype.val
lemma address_inj : Function.Injective (address (c:=c)) := by
  rintro (x|a) (y|d) he
  · exact congrArg Sum.inl (use_inj c he)
  · exact (d.2 x he.symm).elim
  · exact (a.2 y he).elim
  · exact congrArg Sum.inr (Subtype.ext he)
def key : Job c → ℤ → Key c
  | .inl (.inl j), t => .inl (.inl (A.atC j (t/U c)))
  | .inl (.inr i), t => .inl (.inr (i,freeIdx i t))
  | .inr (.inl a), _ => .inr a
  | .inr (.inr ⟨l,b⟩), _ => .inl (.inr (l.1,b.1))
lemma align (j : Job c) (t : ℤ) (h : t ≡ phase A j [ZMOD ((daily c).b j:ℤ)]) :
    address (key A j t) = (assign A j t,lay c t) := by
  rcases j with ((j|i)|(a|⟨l,b⟩))
  · exact Prod.ext rfl (down A (j:=j) h).1.symm
  · exact Prod.ext rfl (layer_of (a:=which c i) h).symm
  · exact Prod.ext rfl (layer_of (a:=a.val.2) h).symm
  · exact Prod.ext rfl (((zph_iff l b t).1 h).1.1).symm

lemma marked {i : Index c} {l : Links c} {b : WB c l} {t : ℤ}
    (h : t ≡ zph l b [ZMOD ((U c*T c*qW c l:ℕ):ℤ)]) :
    (i,freeIdx i t) ≠ (l.1,b.1) := by
  intro e
  obtain ⟨⟨_,hv⟩,hg⟩ := (zph_iff l b t).1 h
  obtain ⟨g,hx⟩ := Prod.mk.inj e
  have eq : l = (i,sub c t) := Prod.ext g.symm hv.symm
  subst l;exact noBlock i t b hg hx

lemma expand_inj (t : ℤ) (j k : Job c)
    (h : t ≡ phase A j [ZMOD ((daily c).b j:ℤ)])
    (g : t ≡ phase A k [ZMOD ((daily c).b k:ℤ)]) (he : assign A j t = assign A k t) :
    j = k := by
  have hx := address_inj ((align A _ t h).trans ((congrArg (fun z => (z,lay c t)) he).trans
    (align A _ t g).symm))
  rcases j with ((j|i)|(a|⟨l,b⟩)) <;> rcases k with ((k|r)|(d|⟨m,u⟩)) <;>
    simp only [key,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at hx
  · rw [A.inj _ _ _ (down A (j:=j) h).2 (down A (j:=k) g).2 hx]
  · rw [(Prod.mk.inj hx).1]
  · exact (marked (l:=m) (b:=u) g hx).elim
  · rw [hx]
  · exact (marked (l:=l) (b:=b) h hx.symm).elim
  · obtain ⟨⟨_,hr⟩,hb⟩ := (zph_iff l b t).1 h
    obtain ⟨⟨_,hs⟩,hu⟩ := (zph_iff m u t).1 g
    have eq : l = m := Prod.ext (Prod.mk.inj hx).1 (hr.symm.trans hs)
    subst m
    obtain ⟨e,f⟩ := b; obtain ⟨v,w⟩ := u
    have eq' : e = v := (Prod.mk.inj hx).2
    subst v
    rw [(complementaryPlacement (link c l) ⟨0,(link c l).hm⟩).hdisj e f w rfl
      (hb.symm.trans hu)]

end
variable (A : (oldF c).Run (loc c))
def expand : (daily c).Run Fin.val where
  ph := phase A
  atC := assign A
  fixed := by
    rintro ((j|i)|(a|⟨l,b⟩)) x h t
    · change Option.map _ ((oldF c).fixed j) = some x at h
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
      exact congrArg (old c) (A.fixed j _ hy _)
    · cases h
    · exact Option.some.inj h
    · exact Option.some.inj h
  inj := expand_inj A
  asc := by
    rintro ((j|i)|(a|⟨l,b⟩)) t h
    · have hg := A.asc _ _ (down A (j:=j) h).2
      have hu : (U c:ℤ) ≠ 0 := by exact_mod_cast (up c).ne'
      change loc c (A.atC j ((t + ((U c*(oldF c).b j:ℕ):ℤ)) / U c)) + 1 ≤
        loc c (A.atC j (t / U c)) + 1 + (oldF c).d j
      rw [Nat.cast_mul,Int.add_mul_ediv_left _ _ hu];omega
    · change i.val + (freeIdx i (t+U c)).val ≤ i.val + (freeIdx i t).val + n c
      have he := (freeIdx i (t+U c)).isLt;unfold K at he;omega
    · exact le_rfl
    · exact le_rfl

def Feasible (c : PrescribedCalendar) : Prop := ∃ p, Ordered p ∧ Nonempty ((daily c).Run p)

theorem named_iff (c : PrescribedCalendar) : Nonempty (Sol c) ↔ Feasible c := by
  constructor
  · rintro ⟨s⟩
    exact ⟨Fin.val,⟨Fin.val_injective,fun x => x.isLt⟩,⟨expand (Board.toFlat s)⟩⟩
  · rintro ⟨p,h,⟨s⟩⟩;exact sound h s

theorem boolCycle_iff_freeOrder {r s : ℕ} (R : CNFRelation r s) :
    HasBoolCycle R ↔ Feasible (calendarOfCNF R) :=
  (boolCycle_iff_named R).trans (named_iff _)
end PolyBridge.Win
#print axioms PolyBridge.Win.expand
#print axioms PolyBridge.Win.sat
#print axioms PolyBridge.Win.boolCycle_iff_freeOrder
