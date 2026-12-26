import S1Equivalence.Simulation

/-!
# Fault locations of the paper's circuit and of the base simulator

`Loc.own` and `slot` name each S1 and each base location by one time and one qubit acted on. Under these names
a nontrivial Pauli of `toBase F` sits exactly at a faulty S1 location, and every base fault assignment has the
same detectors as `baseX (ofBase x)` for an S1 pattern `ofBase x`.
-/

namespace PaperS1

open HUFTransversalCNOT Classical

variable {D r m d : Nat} {layers : Fin D → TransversalMatching m}

/-! ## Every qubit is in exactly one location at each time step -/

theorem Loc.acts_unique (hodd : d % 2 = 1) {τ : Time D r} {v : Site m d} {ℓ ℓ' : Loc r d layers}
    (h : ℓ.Acts τ v) (h' : ℓ'.Acts τ v) : ℓ = ℓ' := by
  cases ℓ with
  | one τ1 u hu =>
    obtain ⟨rfl, rfl⟩ := h
    cases ℓ' with
    | one τ2 u' hu' => obtain ⟨rfl, rfl⟩ := h'; rfl
    | two τ2 a b hg =>
      obtain ⟨rfl, rfl | rfl⟩ := h'
      · exact absurd hg (hu b).1
      · exact absurd hg (hu a).2
  | two τ1 a b hg =>
    obtain ⟨rfl, hv⟩ := h
    cases ℓ' with
    | one τ2 u' hu' =>
      obtain ⟨rfl, rfl⟩ := h'
      rcases hv with rfl | rfl
      · exact absurd hg (hu' b).1
      · exact absurd hg (hu' a).2
    | two τ2 a' b' hg' =>
      obtain ⟨rfl, hv'⟩ := h'
      obtain ⟨rfl, rfl⟩ := gate_unique hodd hg hg' (by
        rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp)
      rfl

/-- The qubit that names a two-qubit location: the control of a transversal CNOT and the measurement qubit of a
    syndrome-extraction CNOT. -/
def owner (u v : Site m d) : Site m d :=
  match u.2, v.2 with
  | _, .ancZ _ => v
  | _, _ => u

/-- The name of an S1 location. -/
def Loc.own : Loc r d layers → Time D r × Site m d
  | .one τ u _ => (τ, u)
  | .two τ u v _ => (τ, owner u v)

/-- The name of a base location. -/
noncomputable def slot : S1TCNotLoc D r m d → Time D r × Site m d
  | .dataInit b q => (.init, (b, .data q.1 q.2))
  | .transCNOT k b q => (.trans k, (b, .data q.1 q.2))
  | .zAncReset t b i => (.reset t, (b, .ancZ (zf i)))
  | .xAncReset t b i => (.reset t, (b, .ancX (xf i)))
  | .zCNOT t s b i => (.cnot t s, (b, .ancZ (zf i)))
  | .xCNOT t s b i => (.cnot t s, (b, .ancX (xf i)))
  | .dataIdle t s b q => (.cnot t s, (b, .data q.1 q.2))
  | .zAncMeas t b i => (.meas t, (b, .ancZ (zf i)))
  | .dataReadout b q => (.readout, (b, .data q.1 q.2))
  | .dataIdleReset t b q => (.reset t, (b, .data q.1 q.2))
  | .dataIdleMeas t b q => (.meas t, (b, .data q.1 q.2))

theorem owner_mem (u v : Site m d) : owner u v = u ∨ owner u v = v := by
  unfold owner; split
  · exact .inr rfl
  · exact .inl rfl

theorem Loc.own_acts (ℓ : Loc r d layers) : ℓ.Acts ℓ.own.1 ℓ.own.2 := by
  cases ℓ with
  | one => exact ⟨rfl, rfl⟩
  | two τ u v h => exact ⟨rfl, owner_mem u v⟩

theorem Loc.own_inj (hodd : d % 2 = 1) {ℓ ℓ' : Loc r d layers} (h : ℓ.own = ℓ'.own) : ℓ = ℓ' :=
  Loc.acts_unique hodd ℓ.own_acts (h ▸ ℓ'.own_acts)

theorem slot_inj {a b : S1TCNotLoc D r m d} (h : slot a = slot b) : a = b := by
  cases a <;> cases b <;>
    simp only [slot, Prod.mk.injEq, Qubit.data.injEq, Qubit.ancZ.injEq, Qubit.ancX.injEq, reduceCtorEq, false_and,
      and_false, Time.trans.injEq, Time.reset.injEq, Time.cnot.injEq, Time.meas.injEq, true_and] at h
  case zAncReset | zAncMeas | zCNOT =>
    simp only [h.1, h.2.1, zf_inj h.2.2]
  all_goals
    first
    | (obtain ⟨h1, h2, h3⟩ := h
       simp only [h1, h2, Prod.ext h3.1 h3.2])
    | (obtain ⟨h2, h3⟩ := h
       simp only [h2, Prod.ext h3.1 h3.2])
    | (simp only [h.1, h.2.1, xf_inj h.2.2])

/-! ## Nontrivial Paulis of `toBase F` -/

theorem fault_oneAt {F : Faults r d layers} {τ : Time D r} {u : Site m d} (h : F.oneAt τ u ≠ .I) :
    ∃ ℓ : Loc r d layers, ℓ.own = (τ, u) ∧ F.At ℓ := by
  unfold Faults.oneAt at h
  split at h
  · rename_i ha; exact ⟨.one τ u ha, rfl, h⟩
  · exact absurd rfl h

theorem fault_twoAt {F : Faults r d layers} {τ : Time D r} {u v : Site m d} (h : F.twoAt τ u v ≠ (.I, .I)) :
    ∃ ℓ : Loc r d layers, ℓ.own = (τ, owner u v) ∧ F.At ℓ := by
  unfold Faults.twoAt at h
  split at h
  · rename_i ha; exact ⟨.two τ u v ha, rfl, h⟩
  · exact absurd rfl h

/-- A nontrivial Pauli of `toBase F` at a base location comes from the S1 location with the same name. -/
theorem fault_toBase {F : Faults r d layers} {a : S1TCNotLoc D r m d} (h : toBase F a ≠ (.I, .I)) :
    ∃ ℓ : Loc r d layers, ℓ.own = slot a ∧ F.At ℓ := by
  have h1 : ∀ {p : Pauli1}, (p, Pauli1.I) ≠ (.I, .I) → p ≠ .I := fun h h' => h (by rw [h'])
  have h2 : ∀ {p : Pauli1}, (Pauli1.I, p) ≠ (.I, .I) → p ≠ .I := fun h h' => h (by rw [h'])
  cases a with
  | transCNOT k b q =>
    simp only [toBase] at h
    split at h
    · exact fault_twoAt h
    · exact fault_oneAt (h1 h)
  | zCNOT t s b i =>
    simp only [toBase] at h
    split at h
    · exact fault_twoAt h
    · exact fault_oneAt (h2 h)
  | xCNOT t s b i =>
    simp only [toBase] at h
    split at h
    · exact fault_twoAt h
    · exact fault_oneAt (h1 h)
  | _ => exact fault_oneAt (h1 h)

theorem isFault_iff (p : Pauli2) : p.isFault = true ↔ p ≠ (.I, .I) := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> simp [Pauli2.isFault, Pauli1.isFault]

theorem xBits_ne {p : Pauli2} (h : p.xBits ≠ (false, false)) : p ≠ (.I, .I) := by
  rintro rfl; exact h rfl

/-! ## Base fault assignments with the same effect -/

/-- `x` and `y` agree on the components of a base fault assignment that the base simulator reads. -/
structure Equiv (layers : Fin D → TransversalMatching m) (x y : S1TCNotLoc D r m d → XBit2) : Prop where
  dataInit : ∀ b q, (x (.dataInit b q)).1 = (y (.dataInit b q)).1
  transTgt : ∀ k b c q, (layers k).ctrlOf b = some c → (x (.transCNOT k c q)).2 = (y (.transCNOT k c q)).2
  transCtrl : ∀ k b q, (layers k).ctrlOf b = none → (x (.transCNOT k b q)).1 = (y (.transCNOT k b q)).1
  zReset : ∀ t b i, (x (.zAncReset t b i)).1 = (y (.zAncReset t b i)).1
  xReset : ∀ t b i, (x (.xAncReset t b i)).1 = (y (.xAncReset t b i)).1
  zTgt : ∀ t s b i, (x (.zCNOT t s b i)).2 = (y (.zCNOT t s b i)).2
  zCtrl : ∀ t s b i q, s1ZDataNb d (allZFaces d)[i.val] s = some q → (x (.zCNOT t s b i)).1 = (y (.zCNOT t s b i)).1
  xCtrl : ∀ t s b i, (x (.xCNOT t s b i)).1 = (y (.xCNOT t s b i)).1
  xTgt : ∀ t s b i q, s1XDataNb d (allXFaces d)[i.val] s = some q → (x (.xCNOT t s b i)).2 = (y (.xCNOT t s b i)).2
  idle : ∀ t s b q, isDataIdleStep d s q = true → (x (.dataIdle t s b q)).1 = (y (.dataIdle t s b q)).1
  zMeas : ∀ t b i, (x (.zAncMeas t b i)).1 = (y (.zAncMeas t b i)).1
  readout : ∀ b q, (x (.dataReadout b q)).1 = (y (.dataReadout b q)).1
  idleReset : ∀ t b q, (x (.dataIdleReset t b q)).1 = (y (.dataIdleReset t b q)).1
  idleMeas : ∀ t b q, (x (.dataIdleMeas t b q)).1 = (y (.dataIdleMeas t b q)).1

variable {x y : S1TCNotLoc D r m d → XBit2}

theorem Equiv.cnotLayer (h : Equiv layers x y) (t : Fin (D * r)) (b : Fin m) (s : Fin 4) (st) :
    s1CNOTLayer x t b s st = s1CNOTLayer y t b s st := by
  obtain ⟨dt, za, xa⟩ := st
  simp only [s1CNOTLayer, Prod.mk.injEq]
  refine ⟨funext fun q => ?_, funext fun i => by rw [h.zTgt], funext fun i => by rw [h.xCtrl]⟩
  congr 1
  · congr 1
    · congr 1
      congr 1; funext i
      by_cases hq : s1XDataNb d (allXFaces d)[i.val] s = some q
      · rw [h.xTgt t s b i q hq]
      · simp [hq]
    · congr 1; funext i
      by_cases hq : s1ZDataNb d (allZFaces d)[i.val] s = some q
      · rw [h.zCtrl t s b i q hq]
      · simp [hq]
  · by_cases hi : isDataIdleStep d s q = true
    · rw [h.idle t s b q hi]
    · simp [hi]

theorem Equiv.roundStep (h : Equiv layers x y) (t : Fin (D * r)) (b : Fin m) (dt) :
    s1RoundStep x t b dt = s1RoundStep y t b dt := by
  simp only [s1RoundStep, h.cnotLayer, h.idleReset, h.zReset, h.xReset, h.idleMeas, h.zMeas]

theorem Equiv.transStep (h : Equiv layers x y) (k : Fin D) (data) :
    transLayerStep layers x k data = transLayerStep layers y k data := by
  funext b q
  simp only [transLayerStep]
  congr 1
  cases hc : (layers k).ctrlOf b with
  | some c => exact h.transTgt k b c q hc
  | none => exact h.transCtrl k b q hc

theorem Equiv.circuitState (h : Equiv layers x y) : ∀ n, s1CircuitState layers x n = s1CircuitState layers y n
  | 0 => by simp only [s1CircuitState, h.dataInit]
  | n + 1 => by simp only [s1CircuitState, h.circuitState n, h.transStep, h.roundStep]

theorem Equiv.det (h : Equiv layers x y) (t b i) : s1SimDet layers x t b i = s1SimDet layers y t b i := by
  have h1 : s1SimMeasZ layers x = s1SimMeasZ layers y := by unfold s1SimMeasZ; simp only [h.circuitState]
  have h2 : s1SimReadout layers x = s1SimReadout layers y := by
    unfold s1SimReadout; simp only [h.circuitState, h.readout]
  unfold s1SimDet; rw [h1, h2]

theorem Equiv.logZ (h : Equiv layers x y) (j x0) : s1SimLogZ layers x j x0 = s1SimLogZ layers y j x0 := by
  have h2 : s1SimReadout layers x = s1SimReadout layers y := by
    unfold s1SimReadout; simp only [h.circuitState, h.readout]
  unfold s1SimLogZ; rw [h2]

/-! ## An S1 pattern for every base assignment -/

/-- `X` or the identity. -/
def xPauli : Bool → Pauli1
  | true => .X
  | false => .I

@[simp] theorem xPauli_xBit (b : Bool) : (xPauli b).xBit = b := by cases b <;> rfl

/-- The Pauli that `x` puts on a single-qubit location. -/
noncomputable def ofBaseOne (x : S1TCNotLoc D r m d → XBit2) : Time D r → Site m d → Bool
  | .init, (b, .data p q) => (x (.dataInit b (p, q))).1
  | .trans k, (b, .data p q) => (x (.transCNOT k b (p, q))).1
  | .reset t, (b, .data p q) => (x (.dataIdleReset t b (p, q))).1
  | .reset t, (b, .ancZ f) => (x (.zAncReset t b (zi f))).1
  | .reset t, (b, .ancX f) => (x (.xAncReset t b (xi f))).1
  | .cnot t s, (b, .data p q) => (x (.dataIdle t s b (p, q))).1
  | .cnot t s, (b, .ancZ f) => (x (.zCNOT t s b (zi f))).2
  | .cnot t s, (b, .ancX f) => (x (.xCNOT t s b (xi f))).1
  | .meas t, (b, .data p q) => (x (.dataIdleMeas t b (p, q))).1
  | .meas t, (b, .ancZ f) => (x (.zAncMeas t b (zi f))).1
  | .readout, (b, .data p q) => (x (.dataReadout b (p, q))).1
  | _, _ => false

/-- The Pauli pair that `x` puts on a gate, read at its owner. -/
noncomputable def ofBaseTwo (x : S1TCNotLoc D r m d → XBit2) : Time D r → Site m d → XBit2
  | .trans k, (b, .data p q) => x (.transCNOT k b (p, q))
  | .cnot t s, (b, .ancZ f) => x (.zCNOT t s b (zi f))
  | .cnot t s, (b, .ancX f) => x (.xCNOT t s b (xi f))
  | _, _ => (false, false)

/-- An S1 fault pattern with the effect of `x`. -/
noncomputable def ofBase (layers : Fin D → TransversalMatching m) (x : S1TCNotLoc D r m d → XBit2) : Faults r d layers where
  one τ u _ := xPauli (ofBaseOne x τ u)
  two τ u v _ := (xPauli (ofBaseTwo x τ (owner u v)).1, xPauli (ofBaseTwo x τ (owner u v)).2)

theorem oneAt_ofBase {τ : Time D r} {u : Site m d} (h : Alone layers τ u) :
    ((ofBase layers x).oneAt τ u).xBit = ofBaseOne x τ u := by
  unfold Faults.oneAt; rw [dite_eq_left h]; exact xPauli_xBit _

theorem twoAt_ofBase {τ : Time D r} {u v : Site m d} (h : Gate layers τ u v) :
    ((ofBase layers x).twoAt τ u v).xBits = ofBaseTwo x τ (owner u v) := by
  unfold Faults.twoAt; rw [dite_eq_left h]
  simp [ofBase, Pauli2.xBits]

theorem ofBaseOne_true {τ : Time D r} {u : Site m d} (h : ofBaseOne x τ u = true) :
    ∃ a, slot a = (τ, u) ∧ x a ≠ (false, false) := by
  have h1 : ∀ {a}, (x a).1 = true → x a ≠ (false, false) := fun h h' => by rw [h'] at h; cases h
  have h2 : ∀ {a}, (x a).2 = true → x a ≠ (false, false) := fun h h' => by rw [h'] at h; cases h
  obtain ⟨b, q⟩ := u
  cases τ <;> cases q <;> simp only [ofBaseOne, Bool.false_eq_true] at h <;>
    first
    | exact ⟨_, by simp [slot], h1 h⟩
    | exact ⟨_, by simp [slot], h2 h⟩

theorem ofBaseTwo_ne {τ : Time D r} {u : Site m d} (h : ofBaseTwo x τ u ≠ (false, false)) :
    ∃ a, slot a = (τ, u) ∧ x a ≠ (false, false) := by
  obtain ⟨b, q⟩ := u
  cases τ <;> cases q <;> simp only [ofBaseTwo, ne_eq, not_true_eq_false] at h <;>
    exact ⟨_, by simp [slot], h⟩

theorem fault_ofBase {ℓ : Loc r d layers} (h : (ofBase layers x).At ℓ) :
    ∃ a, slot a = ℓ.own ∧ x a ≠ (false, false) := by
  cases ℓ with
  | one τ u ha =>
    refine ofBaseOne_true ?_
    cases hb : ofBaseOne x τ u with
    | true => rfl
    | false => exact absurd (show xPauli (ofBaseOne x τ u) = .I by rw [hb]; rfl) h
  | two τ u v hg =>
    refine ofBaseTwo_ne fun h' => h ?_
    show (xPauli (ofBaseTwo x τ (owner u v)).1, xPauli (ofBaseTwo x τ (owner u v)).2) = _
    rw [h']; rfl

theorem equiv_ofBase (x : S1TCNotLoc D r m d → XBit2) : Equiv layers (baseX (ofBase layers x)) x where
  dataInit b q := oneAt_ofBase (fun _ => ⟨id, id⟩)
  transTgt k b c q h := by
    have hg : Gate layers (.trans k : Time D r) (c, .data q.1 q.2) (b, .data q.1 q.2) := ⟨h, _, _, rfl, rfl⟩
    simp only [baseX, toBase, ((layers k).ctrl_tgt_iff c b).mp h]
    rw [twoAt_ofBase hg]; rfl
  transCtrl k b q h := by
    simp only [baseX, toBase]
    cases ht : (layers k).tgtOf b with
    | some c =>
      have hg : Gate layers (.trans k : Time D r) (b, .data q.1 q.2) (c, .data q.1 q.2) :=
        ⟨((layers k).ctrl_tgt_iff b c).mpr ht, _, _, rfl, rfl⟩
      simp only
      rw [twoAt_ofBase hg]; rfl
    | none => exact oneAt_ofBase (alone_trans h ht)
  zReset t b i := (oneAt_ofBase (fun _ => ⟨id, id⟩)).trans (by simp only [ofBaseOne, zi_zf])
  xReset t b i := (oneAt_ofBase (fun _ => ⟨id, id⟩)).trans (by simp only [ofBaseOne, xi_xf])
  zTgt t s b i := by
    simp only [baseX, toBase]
    cases hn : s1ZDataNb d (zf i).coord s with
    | some q => simp only; rw [twoAt_ofBase (gate_z hn)]; simp [ofBaseTwo, owner]
    | none => exact (oneAt_ofBase (alone_z hn)).trans (by simp only [ofBaseOne, zi_zf])
  zCtrl t s b i q h := by
    rw [← zf_coord] at h
    simp only [baseX, toBase, h]
    rw [twoAt_ofBase (gate_z h)]; simp [ofBaseTwo, owner]
  xCtrl t s b i := by
    simp only [baseX, toBase]
    cases hn : s1XDataNb d (xf i).coord s with
    | some q => simp only; rw [twoAt_ofBase (gate_x hn)]; simp [ofBaseTwo, owner]
    | none => exact (oneAt_ofBase (alone_x hn)).trans (by simp only [ofBaseOne, xi_xf])
  xTgt t s b i q h := by
    rw [← xf_coord] at h
    simp only [baseX, toBase, h]
    rw [twoAt_ofBase (gate_x h)]; simp [ofBaseTwo, owner]
  idle t s b q h := oneAt_ofBase (fun v =>
    ⟨fun hg => ((isDataIdleStep_iff s q.1 q.2).mp h v.2).1 hg.2, fun hg => ((isDataIdleStep_iff s q.1 q.2).mp h v.2).2 hg.2⟩)
  zMeas t b i := (oneAt_ofBase (fun _ => ⟨id, id⟩)).trans (by simp only [ofBaseOne, zi_zf])
  readout b q := oneAt_ofBase (fun _ => ⟨id, id⟩)
  idleReset t b q := oneAt_ofBase (fun _ => ⟨id, id⟩)
  idleMeas t b q := oneAt_ofBase (fun _ => ⟨id, id⟩)

/-! ## Single faults -/

theorem exists_baseX_ne (hodd : d % 2 = 1) (hDr : 0 < D * r) {F : Faults r d layers} (h : F.Detectable) :
    ∃ a, baseX F a ≠ (false, false) := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨⟨t, b, f⟩, hδ⟩ := h
  have h0 : baseX F = zeroXF := funext fun a => Classical.byContradiction fun ha => hno ⟨a, ha⟩
  rw [← zf_zi f, ← detector_agree hodd hDr, h0, s1SimDet_zero] at hδ
  cases hδ

/-- A detectable single S1 fault is a single base fault. -/
theorem single_toBase (hodd : d % 2 = 1) (hDr : 0 < D * r) {F : Faults r d layers} (hs : F.Single) (h : F.Detectable) :
    ∃ a, baseX F = singleXF a (baseX F a) ∧ baseX F a ≠ (false, false) := by
  obtain ⟨a, ha⟩ := exists_baseX_ne hodd hDr h
  obtain ⟨ℓ₀, hs⟩ := hs
  refine ⟨a, funext fun b => ?_, ha⟩
  by_cases hb : b = a
  · subst hb; simp [singleXF]
  · simp only [singleXF, beq_false_of_ne hb]
    apply Classical.byContradiction
    intro hne
    obtain ⟨ℓ, h1, h2⟩ := fault_toBase (xBits_ne ha)
    obtain ⟨ℓ', h1', h2'⟩ := fault_toBase (xBits_ne (p := toBase F b) fun h => hne h)
    rw [hs _ h2] at h1; rw [hs _ h2'] at h1'
    exact hb (slot_inj (h1'.symm.trans h1))

theorem detector_ofBase (hodd : d % 2 = 1) (hDr : 0 < D * r) (x : S1TCNotLoc D r m d → XBit2) (t b i) :
    detector (ofBase layers x) (t, b, zf i) = s1SimDet layers x t b i := by
  rw [← detector_agree hodd hDr, (equiv_ofBase x).det]

/-- A detectable single base fault has the detectors of a single S1 fault. -/
theorem single_ofBase (hodd : d % 2 = 1) (hDr : 0 < D * r) (a : S1TCNotLoc D r m d) (pat : XBit2)
    (h : (ofBase layers (singleXF a pat)).Detectable) : (ofBase layers (singleXF a pat)).Single := by
  have key : ∀ {ℓ : Loc r d layers}, (ofBase layers (singleXF a pat)).At ℓ → ℓ.own = slot a := by
    intro ℓ hℓ
    obtain ⟨b, hb, hne⟩ := fault_ofBase hℓ
    by_cases hba : b = a
    · rw [← hb, hba]
    · exact absurd (by simp [singleXF, beq_false_of_ne hba]) hne
  obtain ⟨b, hb⟩ := exists_baseX_ne hodd hDr h
  obtain ⟨ℓ, _, hℓ⟩ := fault_toBase (xBits_ne hb)
  exact ⟨ℓ, fun ℓ' hℓ' => Loc.own_inj hodd ((key hℓ').trans (key hℓ).symm)⟩

/-! ## Noise -/

section Noise

variable {R : Type} [F : LinearOrderedField R] {Ω : Type}

theorem prob_eq_zero (μ : FinProb Ω R) (P : Ω → Prop) [DecidablePred P] (h : ∀ ω, ¬ P ω) : prob μ P = F.zero := by
  unfold prob
  simp only [h, ite_false]
  rw [sumList_const, mul_zero]

/-- The S1 locations with the names of the base locations in `S`, if all of them exist. -/
theorem exists_locs : ∀ S : List (S1TCNotLoc D r m d), S.Nodup → (∀ a ∈ S, ∃ ℓ : Loc r d layers, ℓ.own = slot a) →
    ∃ L : List (Loc r d layers), L.Nodup ∧ L.length = S.length ∧ ∀ ℓ ∈ L, ∃ a ∈ S, ℓ.own = slot a
  | [], _, _ => ⟨[], List.nodup_nil, rfl, fun _ h => by cases h⟩
  | a :: S, hS, h => by
    rw [List.nodup_cons] at hS
    obtain ⟨L, h1, h2, h3⟩ := exists_locs S hS.2 fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨ℓ, hℓ⟩ := h a List.mem_cons_self
    refine ⟨ℓ :: L, List.nodup_cons.mpr ⟨fun hm => ?_, h1⟩, by simp [h2], fun ℓ' hm => ?_⟩
    · obtain ⟨b, hb, hb'⟩ := h3 ℓ hm
      exact hS.1 (slot_inj (hℓ.symm.trans hb') ▸ hb)
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨a, List.mem_cons_self, hℓ⟩
      · obtain ⟨b, hb, hb'⟩ := h3 ℓ' hm; exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

/-- Local stochastic noise on the S1 locations is local stochastic noise with the same parameter on the base
    locations. -/
theorem noise_transfer (hodd : d % 2 = 1) (μ : FinProb Ω R) (noise : Ω → Faults r d layers) (p : R) (hp : F.le F.zero p)
    (h : LocalStochastic μ noise p) (S : List (S1TCNotLoc D r m d)) (hS : S.Nodup)
    [DecidablePred fun ω => ∀ a ∈ S, (toBase (noise ω) a).isFault = true] :
    F.le (prob μ fun ω => ∀ a ∈ S, (toBase (noise ω) a).isFault = true) (fPow p S.length) := by
  by_cases hex : ∀ a ∈ S, ∃ ℓ : Loc r d layers, ℓ.own = slot a
  · obtain ⟨L, h1, h2, h3⟩ := exists_locs S hS hex
    refine F.le_trans _ _ _ (prob_mono μ _ (fun ω => ∀ ℓ ∈ L, (noise ω).At ℓ) fun ω _ hω ℓ hℓ => ?_) (h2 ▸ h L h1)
    obtain ⟨a, ha, hown⟩ := h3 ℓ hℓ
    obtain ⟨ℓ', h4, h5⟩ := fault_toBase ((isFault_iff _).mp (hω a ha))
    rwa [Loc.own_inj hodd (hown.trans h4.symm)]
  · rw [prob_eq_zero]
    · exact fPow_nonneg hp _
    · intro ω hω
      exact hex fun a ha => (fault_toBase ((isFault_iff _).mp (hω a ha))).imp fun _ h => h.1

end Noise

end PaperS1
