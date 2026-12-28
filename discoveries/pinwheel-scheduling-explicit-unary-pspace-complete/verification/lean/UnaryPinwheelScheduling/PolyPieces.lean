import UnaryPinwheelScheduling.PolyLoose
noncomputable section
open UnaryPinwheel
namespace PolyBridge.Free
open Cal Win
open scoped Classical
set_option maxHeartbeats 800000
variable (c : PrescribedCalendar)
abbrev App := {j : Job c // (daily c).fixed j = none}
abbrev Block := {j : Job c // ((daily c).fixed j).isSome}
abbrev Code := Option (L c ⊕ Links c)
variable {c}
def name (j : Block c) := ((daily c).fixed j.val).get j.2
lemma fixed (j : Block c) : (daily c).fixed j.val = some (name j) :=
  (Option.some_get j.2).symm
def code : Job c → ℤ → Code c
  | .inl (.inl (.inl (.inl (.inr g)))), t => some (.inl (tag c (t / U c),g))
  | .inl (.inr i), t => some (.inr (i,sub c t))
  | _,_ => none
def stride : Code c → ℕ
  | none => U c * (2*c.M)
  | some (.inl l) => U c * (2*c.M*q c l)
  | some (.inr l) => U c*T c*qW c l
lemma stride_pos (k : Code c) : 0 < stride k := by
  rcases k with _|(l|l)
  · exact Nat.mul_pos (up c) (board c).hm
  · exact Nat.mul_pos (up c) (Nat.mul_pos (board c).hm (qspec c l).2.pos)
  · exact Nat.mul_pos (link c l).hm (qs c l).2.pos

lemma div_lift {a b : ℕ} {s t : ℤ} (ha : 0 < a)
    (h : s ≡ t [ZMOD ((a*b:ℕ):ℤ)]) : s / a ≡ t / a [ZMOD (b:ℤ)] := by
  obtain ⟨d,rfl⟩ := lift_day h
  have hn : (a:ℤ) ≠ 0 := by omega
  rw [Nat.cast_mul,mul_assoc,Int.add_mul_ediv_left _ _ hn,Int.modEq_iff_dvd]
  exact ⟨d,by ring⟩

lemma carries {j : Job c} (hf : (daily c).fixed j = none) {s t : ℤ}
    (h : s ≡ t [ZMOD (stride (code j t):ℤ)]) :
    s ≡ t [ZMOD ((daily c).b j:ℤ)] ∧ code j s = code j t ∧
    (guide c).atC j s = (guide c).atC j t := by
  rcases j with ((j|i)|(a|⟨l,b⟩))
  · rcases j with (((a|g)|r)|⟨l,b⟩)
    · change s ≡ t [ZMOD ((U c * (2*c.M):ℕ):ℤ)] at h
      have ht : tag c (s/U c) = tag c (t/U c) := congrArg (drift c 0).symm
        (idx_eq.mpr (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left ..))
          (div_lift (up c) h)))
      have hh : s ≡ t [ZMOD ((U c*2:ℕ):ℤ)] := by
        rw [← Nat.mul_assoc] at h;exact restrict_lay h
      exact ⟨hh,rfl,congrArg (fun i => old c (row c i a)) ht⟩
    · let l : L c := (tag c (t/U c),g)
      change s ≡ t [ZMOD ((U c * (2*c.M*q c l):ℕ):ℤ)] at h
      have hd := div_lift (up c) h
      have ht : tag c (s/U c) = tag c (t/U c) := congrArg (drift c 0).symm
        (idx_eq.mpr (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left ..))
          (restrict_lay hd)))
      have hh : s ≡ t [ZMOD ((U c*2:ℕ):ℤ)] := by
        rw [← Nat.mul_assoc,← Nat.mul_assoc] at h;exact restrict_lay (restrict_lay h)
      have hv : (board c).V l (s/U c) = (board c).V l (t/U c) :=
        (res_eq (qspec c l).2.pos).mpr (Int.ModEq.of_dvd
          (Int.natCast_dvd_natCast.mpr (dvd_mul_left ..)) hd)
      refine ⟨hh,congrArg (fun i => some (Sum.inl (i,g))) ht,?_⟩
      change old c (free g (s/U c)) = old c (free g (t/U c))
      unfold free; rw [ht]
      exact congrArg (fun v => old c (endpoint c l (Canon.vacancy (spec c l) v))) hv
    · rcases r with x|y <;> cases hf
    · cases hf
  · let l : Links c := (i,sub c t)
    change s ≡ t [ZMOD ((U c*T c*qW c l:ℕ):ℤ)] at h
    have hs := restrict_lay h
    have he : sub c s = sub c t := (res_eq (tp c)).2
      (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left ..)) hs)
    have hp : priv l s = priv l t := (res_eq (qs c l).2.pos).2
      (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left ..)) h)
    refine ⟨restrict_lay hs,congrArg (fun v => some (Sum.inr (i,v))) he,?_⟩
    change win c i (freeIdx i s) = win c i (freeIdx i t)
    let f (z : Subr c) (d : ℤ) : Index c := Canon.vacancy (link c (i,z)) (priv (i,z) d)
    change win c i (f (sub c s) s) = win c i (f (sub c t) t)
    rw [he]
    exact congrArg (fun v => win c i (Canon.vacancy (link c l) v)) hp
  · cases hf
  · cases hf

-- Only the phases and columns of applications enter the emitted list.
-- Read them directly to avoid evaluating any blocker CRT or schedule witness.
def appPhase : Job c → ℤ
  | .inl (.inl (.inl j)) => U c * Cal.phase j
  | .inl (.inr i) => (which c i).val
  | _ => 0
def appCol : Job c → ℤ → Name c
  | .inl (.inl (.inl j)), t => old c (put0 j (t / U c))
  | .inl (.inr i), t => win c i (freeIdx i t)
  | _, _ => mid c
lemma act_eq (j : App c) : (guide c).ph j.val = appPhase j.val ∧
    (guide c).atC j.val = appCol j.val := by
  obtain ⟨((j|i)|(x|y)),h⟩ := j
  · rcases j with ((a|b)|u)
    · exact ⟨rfl,rfl⟩
    · cases b <;> cases h
    · cases h
  · exact ⟨rfl,rfl⟩
  · cases h
  · cases h
instance pieceDec (j : App c) (k : Code c) (v : Fin (stride k)) :
    Decidable (code j.val v.val = k ∧ (guide c).Due v.val j.val) := by
  unfold Flat.Run.Due
  rw [(act_eq j).1]
  unfold Int.ModEq
  infer_instance

abbrev Piece (c : PrescribedCalendar) := Σ j : App c, Σ k : Code c,
  {v : Fin (stride k) // code j.val v.val = k ∧ (guide c).Due v.val j.val}

def period (u : Piece c) := stride u.2.1
def residue (u : Piece c) : ℤ := u.2.2.val.val
def col (u : Piece c) := (guide c).atC u.1.val (residue u)
instance colDec (u : Piece c) (x : Name c) : Decidable (col u = x) := by
  unfold col
  rw [(act_eq u.1).2]
  infer_instance
def active (u : Piece c) (t : ℤ) := t ≡ residue u [ZMOD (period u:ℤ)]
lemma hit {u : Piece c} {t : ℤ} (h : active u t) :
    (guide c).Due t u.1.val ∧ code u.1.val t = u.2.1 ∧ (guide c).atC u.1.val t = col u := by
  have he : code u.1.val (residue u) = u.2.1 := u.2.2.2.1
  have hh := carries u.1.2 (s:=t) (t:=residue u) (by rw [he];exact h)
  exact ⟨hh.1.trans u.2.2.2.2,hh.2.1.trans he,hh.2.2⟩

lemma piece_inj {u v : Piece c} {t : ℤ} (h : active u t) (g : active v t)
    (he : col u = col v) : u = v := by
  obtain ⟨a,b,d⟩ := hit h;obtain ⟨x,y,z⟩ := hit g
  have hj : u.1 = v.1 := Subtype.ext ((guide c).inj _ _ _ a x (d.trans (he.trans z.symm)))
  obtain ⟨i,k,s⟩ := u;obtain ⟨j,l,r⟩ := v
  change i = j at hj;subst j
  have hk : k = l := b.symm.trans y
  subst l
  have hh : s.val = r.val := (res_fin (stride_pos k) s.val).symm.trans
    (((res_eq (stride_pos k)).2
       (Int.ModEq.trans (Int.ModEq.symm h) g)).trans (res_fin ..))
  rw [show s = r from Subtype.ext hh]

lemma get_piece (j : App c) (t : ℤ) (hd : (guide c).Due t j.val) :
    ∃ u, active u t ∧ col u = (guide c).atC j.val t := by
  let k := code j.val t
  let v := res (stride_pos k) t
  have h : (v.val:ℤ) ≡ t [ZMOD (stride k:ℤ)] := (res_eq _).1 (res_fin ..)
  obtain ⟨a,b,d⟩ := carries j.2 h
  exact ⟨⟨j,k,v,b,a.trans hd⟩,h.symm,d⟩

lemma no_mix (u : Piece c) (j : Block c) {t : ℤ} (h : active u t)
    (g : (guide c).Due t j.val) (e : col u = name j) : False := by
  have he := (guide c).inj t _ _ (hit h).1 g ((hit h).2.2.trans
    (e.trans ((guide c).fixed _ _ (fixed j) t).symm))
  cases (u.1.2.symm.trans ((congrArg (daily c).fixed he).trans (fixed j)))

lemma partition (x : Name c) (t : ℤ) :
    (∃ j : Block c, (guide c).Due t j.val ∧ name j = x) ∨
    (∃ u : Piece c, active u t ∧ col u = x) := by
  obtain ⟨j,h,g⟩ := (guide c).filled (sat c) t x
  cases he : (daily c).fixed j with
  | none =>
    obtain ⟨u,hu,he'⟩ := get_piece ⟨j,he⟩ t h
    exact .inr ⟨u,hu,he'.trans g⟩
  | some y =>
    let b : Block c := ⟨j,by simp [he]⟩
    exact .inl ⟨b,h,((guide c).fixed _ _ (fixed b) t).symm.trans g⟩
end PolyBridge.Free
#print axioms PolyBridge.Free.partition
#print axioms PolyBridge.Free.piece_inj
#print axioms PolyBridge.Win.same_ph
