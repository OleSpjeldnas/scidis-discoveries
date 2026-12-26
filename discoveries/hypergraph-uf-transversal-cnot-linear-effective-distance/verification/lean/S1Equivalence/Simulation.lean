import S1Equivalence.Schedule

/-!
# The Pauli frame, detectors and logical readout of the paper's circuit equal those of the base simulator

`toBase F` moves a fault pattern of the S1 circuit to the fault locations of `HUFTransversalCNOT.S1TCNotLoc`.
Base locations without a counterpart in the S1 circuit (an idle step of an occupied data qubit, or a transversal
location at a target block) always receive the identity.
-/

namespace PaperS1

open HUFTransversalCNOT Classical

variable {D r m d : Nat} {layers : Fin D → TransversalMatching m}

/-! ## Face indices -/

theorem exists_zf (i : Fin (allZFaces d).length) : ∃ f : ZFace d, f.coord = (allZFaces d)[i.val] :=
  (mem_allZFaces _).mp (List.getElem_mem i.isLt)

theorem exists_xf (i : Fin (allXFaces d).length) : ∃ f : XFace d, f.coord = (allXFaces d)[i.val] :=
  (mem_allXFaces _).mp (List.getElem_mem i.isLt)

/-- The Z-face with a given base index. -/
noncomputable def zf (i : Fin (allZFaces d).length) : ZFace d := choose (exists_zf i)
/-- The X-face with a given base index. -/
noncomputable def xf (i : Fin (allXFaces d).length) : XFace d := choose (exists_xf i)

theorem zf_coord (i : Fin (allZFaces d).length) : (zf i).coord = (allZFaces d)[i.val] := choose_spec (exists_zf i)
theorem xf_coord (i : Fin (allXFaces d).length) : (xf i).coord = (allXFaces d)[i.val] := choose_spec (exists_xf i)

theorem exists_zi (f : ZFace d) : ∃ i : Fin (allZFaces d).length, zf i = f := by
  obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp ((mem_allZFaces f.coord).mpr ⟨f, rfl⟩)
  exact ⟨⟨i, hi⟩, ZFace.coord_inj ((zf_coord _).trans h)⟩

theorem exists_xi (f : XFace d) : ∃ i : Fin (allXFaces d).length, xf i = f := by
  obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp ((mem_allXFaces f.coord).mpr ⟨f, rfl⟩)
  exact ⟨⟨i, hi⟩, XFace.coord_inj ((xf_coord _).trans h)⟩

/-- The base index of a Z-face. -/
noncomputable def zi (f : ZFace d) : Fin (allZFaces d).length := choose (exists_zi f)
/-- The base index of an X-face. -/
noncomputable def xi (f : XFace d) : Fin (allXFaces d).length := choose (exists_xi f)

@[simp] theorem zf_zi (f : ZFace d) : zf (zi f) = f := choose_spec (exists_zi f)
@[simp] theorem xf_xi (f : XFace d) : xf (xi f) = f := choose_spec (exists_xi f)

theorem zf_inj {i j : Fin (allZFaces d).length} (h : zf i = zf j) : i = j :=
  nodup_getElem_inj _ (nodup_allZFaces d) i j (by rw [← zf_coord, ← zf_coord, h])

theorem xf_inj {i j : Fin (allXFaces d).length} (h : xf i = xf j) : i = j :=
  nodup_getElem_inj _ (nodup_allXFaces d) i j (by rw [← xf_coord, ← xf_coord, h])

@[simp] theorem zi_zf (i : Fin (allZFaces d).length) : zi (zf i) = i := zf_inj (zf_zi _)
@[simp] theorem xi_xf (i : Fin (allXFaces d).length) : xi (xf i) = i := xf_inj (xf_xi _)

/-! ## Every time step is a matching -/

theorem gate_unique (hodd : d % 2 = 1) {τ : Time D r} {u v u' v' : Site m d}
    (h : Gate layers τ u v) (h' : Gate layers τ u' v')
    (hm : u = u' ∨ u = v' ∨ v = u' ∨ v = v') : u = u' ∧ v = v' := by
  obtain ⟨b, p⟩ := u; obtain ⟨c, q⟩ := v; obtain ⟨b', p'⟩ := u'; obtain ⟨c', q'⟩ := v'
  cases τ with
  | trans k =>
    obtain ⟨h1, x, y, rfl, rfl⟩ := h
    obtain ⟨h1', x', y', rfl, rfl⟩ := h'
    simp only at h1 h1'
    have t1 := ((layers k).ctrl_tgt_iff b c).mp h1
    have t1' := ((layers k).ctrl_tgt_iff b' c').mp h1'
    simp only [Prod.mk.injEq, Qubit.data.injEq] at hm ⊢
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [t1] at t1'; simpa using t1'
    · rcases (layers k).disjoint b with h0 | h0
      · rw [h0] at h1'; cases h1'
      · rw [h0] at t1; cases t1
    · rcases (layers k).disjoint c with h0 | h0
      · rw [h0] at h1; cases h1
      · rw [h0] at t1'; cases t1'
    · rw [h1] at h1'; simpa using h1'
  | cnot t s =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h1', h2'⟩ := h'
    simp only at h1 h1' h2 h2'
    subst h1; subst h1'
    simp only [Prod.mk.injEq] at hm ⊢
    have := cnotGate_unique hodd h2 h2' (by rcases hm with h | h | h | h <;> simp [h.2])
    rcases hm with h | h | h | h <;> exact ⟨⟨h.1, this.1⟩, ⟨h.1, this.2⟩⟩
  | _ => exact False.elim h

/-! ## Frame updates -/

/-- The Pauli at `(τ, u)` if it is a single-qubit location, otherwise the identity. -/
noncomputable def Faults.oneAt (F : Faults r d layers) (τ : Time D r) (u : Site m d) : Pauli1 :=
  if h : Alone layers τ u then F.one τ u h else .I

/-- The Pauli pair at the gate `(τ, u, v)` if it exists, otherwise the identity. -/
noncomputable def Faults.twoAt (F : Faults r d layers) (τ : Time D r) (u v : Site m d) : Pauli2 :=
  if h : Gate layers τ u v then F.two τ u v h else (.I, .I)

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := Bool.eq_iff_iff.mpr h

theorem gate_irrefl {τ : Time D r} {v : Site m d} (hg : Gate layers τ v v) : False := by
  cases τ with
  | trans k => exact (layers k).no_self _ hg.1
  | cnot t s =>
    rcases (cnotGate_iff_nb _ _ _).mp hg.2 with ⟨_, _, _, h1, h2, _⟩ | ⟨_, _, _, h1, h2, _⟩ <;>
      rw [h1] at h2 <;> cases h2
  | _ => exact hg

theorem flips_alone (F : Faults r d layers) {τ : Time D r} {v : Site m d} (h : Alone layers τ v) :
    decide (F.flips τ v) = (F.oneAt τ v).xBit := by
  apply bool_eq_of_iff
  rw [decide_eq_true_eq]
  unfold Faults.flips Faults.oneAt
  rw [dite_eq_left h]
  constructor
  · rintro (⟨_, h'⟩ | ⟨w, h', _⟩ | ⟨u, h', _⟩)
    · exact h'
    · exact absurd h' (h w).1
    · exact absurd h' (h u).2
  · exact fun h' => .inl ⟨h, h'⟩

theorem flips_ctrl (hodd : d % 2 = 1) (F : Faults r d layers) {τ : Time D r} {v w : Site m d} (h : Gate layers τ v w) :
    decide (F.flips τ v) = (F.twoAt τ v w).1.xBit := by
  apply bool_eq_of_iff
  rw [decide_eq_true_eq]
  unfold Faults.flips Faults.twoAt
  rw [dite_eq_left h]
  constructor
  · rintro (⟨h', _⟩ | ⟨w', h', h2⟩ | ⟨u, h', h2⟩)
    · exact absurd h (h' w).1
    · obtain ⟨_, rfl⟩ := gate_unique hodd h h' (.inl rfl); exact h2
    · obtain ⟨h5, h6⟩ := gate_unique hodd h h' (.inr (.inl rfl))
      subst h5; exact (gate_irrefl h').elim
  · exact fun h' => .inr (.inl ⟨w, h, h'⟩)

theorem flips_tgt (hodd : d % 2 = 1) (F : Faults r d layers) {τ : Time D r} {u v : Site m d} (h : Gate layers τ u v) :
    decide (F.flips τ v) = (F.twoAt τ u v).2.xBit := by
  apply bool_eq_of_iff
  rw [decide_eq_true_eq]
  unfold Faults.flips Faults.twoAt
  rw [dite_eq_left h]
  constructor
  · rintro (⟨h', _⟩ | ⟨w', h', h2⟩ | ⟨u', h', h2⟩)
    · exact absurd h (h' u).2
    · obtain ⟨h5, h6⟩ := gate_unique hodd h h' (.inr (.inr (.inl rfl)))
      subst h5; subst h6; exact (gate_irrefl h').elim
    · obtain ⟨rfl, _⟩ := gate_unique hodd h h' (.inr (.inr (.inr rfl))); exact h2
  · exact fun h' => .inr (.inr ⟨u, h, h'⟩)

theorem not_prepared_of_gate {τ : Time D r} {u v : Site m d} (h : Gate layers τ u v) (w : Site m d) :
    ¬ Prepared τ w := by
  obtain ⟨b, q⟩ := w
  cases τ <;> first | exact False.elim h | (cases q <;> exact id)

theorem step_tgt (hodd : d % 2 = 1) (F : Faults r d layers) (X : Site m d → Bool) {τ : Time D r} {u v : Site m d}
    (h : Gate layers τ u v) : step F X τ v = xor (xor (X v) (X u)) (F.twoAt τ u v).2.xBit := by
  unfold step
  rw [flips_tgt hodd F h, ite_eq_right (not_prepared_of_gate h v)]
  congr 2
  apply bool_eq_of_iff
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨u', h', hx⟩
    obtain ⟨rfl, _⟩ := gate_unique hodd h h' (.inr (.inr (.inr rfl))); exact hx
  · exact fun hx => ⟨u, h, hx⟩

theorem step_ctrl (hodd : d % 2 = 1) (F : Faults r d layers) (X : Site m d → Bool) {τ : Time D r} {v w : Site m d}
    (h : Gate layers τ v w) : step F X τ v = xor (X v) (F.twoAt τ v w).1.xBit := by
  unfold step
  rw [flips_ctrl hodd F h, ite_eq_right (not_prepared_of_gate h v), decide_eq_false, Bool.xor_false]
  rintro ⟨u, h', _⟩
  obtain ⟨h5, h6⟩ := gate_unique hodd h h' (.inr (.inl rfl))
  subst h5; exact gate_irrefl h'

theorem step_alone (F : Faults r d layers) (X : Site m d → Bool) {τ : Time D r} {v : Site m d}
    (h : Alone layers τ v) (hp : ¬ Prepared τ v) : step F X τ v = xor (X v) (F.oneAt τ v).xBit := by
  unfold step
  rw [flips_alone F h, ite_eq_right hp, decide_eq_false, Bool.xor_false]
  rintro ⟨u, h', _⟩; exact (h u).2 h'

theorem step_prepared (F : Faults r d layers) (X : Site m d → Bool) {τ : Time D r} {v : Site m d}
    (h : Alone layers τ v) (hp : Prepared τ v) : step F X τ v = (F.oneAt τ v).xBit := by
  unfold step
  rw [flips_alone F h, ite_eq_left hp, Bool.false_xor]

theorem oneAt_of_gate (F : Faults r d layers) {τ : Time D r} {u v w : Site m d} (h : Gate layers τ u v)
    (hw : w = u ∨ w = v) : F.oneAt τ w = .I := by
  unfold Faults.oneAt
  rw [dite_eq_right]
  intro ha
  rcases hw with rfl | rfl
  · exact (ha v).1 h
  · exact (ha u).2 h

/-! ## Translation of fault patterns -/

/-- The base fault pattern of an S1 fault pattern. -/
noncomputable def toBase (F : Faults r d layers) : S1TCNotLoc D r m d → Pauli2
  | .dataInit b q => (F.oneAt .init (b, .data q.1 q.2), .I)
  | .transCNOT k b q =>
    match (layers k).tgtOf b with
    | some c => F.twoAt (.trans k) (b, .data q.1 q.2) (c, .data q.1 q.2)
    | none => (F.oneAt (.trans k) (b, .data q.1 q.2), .I)
  | .zAncReset t b i => (F.oneAt (.reset t) (b, .ancZ (zf i)), .I)
  | .xAncReset t b i => (F.oneAt (.reset t) (b, .ancX (xf i)), .I)
  | .zCNOT t s b i =>
    match s1ZDataNb d (zf i).coord s with
    | some q => F.twoAt (.cnot t s) (b, .data q.1 q.2) (b, .ancZ (zf i))
    | none => (.I, F.oneAt (.cnot t s) (b, .ancZ (zf i)))
  | .xCNOT t s b i =>
    match s1XDataNb d (xf i).coord s with
    | some q => F.twoAt (.cnot t s) (b, .ancX (xf i)) (b, .data q.1 q.2)
    | none => (F.oneAt (.cnot t s) (b, .ancX (xf i)), .I)
  | .dataIdle t s b q => (F.oneAt (.cnot t s) (b, .data q.1 q.2), .I)
  | .zAncMeas t b i => (F.oneAt (.meas t) (b, .ancZ (zf i)), .I)
  | .dataReadout b q => (F.oneAt .readout (b, .data q.1 q.2), .I)
  | .dataIdleReset t b q => (F.oneAt (.reset t) (b, .data q.1 q.2), .I)
  | .dataIdleMeas t b q => (F.oneAt (.meas t) (b, .data q.1 q.2), .I)

/-- The X-components of `toBase F`. -/
noncomputable def baseX (F : Faults r d layers) (ℓ : S1TCNotLoc D r m d) : XBit2 := (toBase F ℓ).xBits

theorem xorFin_unique {n : Nat} (f : Fin n → Bool) (i : Fin n) (h : ∀ j, j ≠ i → f j = false) : xorFin f = f i := by
  have : f = fun j => if j == i then f i else false := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, h j hj]
  rw [this, xorFin_single]; simp

theorem xorFin_zero {n : Nat} (f : Fin n → Bool) (h : ∀ j, f j = false) : xorFin f = false := by
  rw [show f = fun _ => false from funext h]; exact xorFin_false

theorem gate_cnot_iff {t : Fin (D * r)} {s : Fin 4} {b c : Fin m} {p q : Qubit d} :
    Gate layers (.cnot t s) (b, p) (c, q) ↔ b = c ∧ CnotGate s p q := Iff.rfl

theorem gate_z {t : Fin (D * r)} {s : Fin 4} {b : Fin m} {f : ZFace d} {q : Fin d × Fin d}
    (h : s1ZDataNb d f.coord s = some q) : Gate layers (.cnot t s) (b, .data q.1 q.2) (b, .ancZ f) :=
  ⟨rfl, (cnotGate_iff_nb _ _ _).mpr (.inr ⟨f, q.1, q.2, rfl, rfl, h⟩)⟩

theorem gate_x {t : Fin (D * r)} {s : Fin 4} {b : Fin m} {f : XFace d} {q : Fin d × Fin d}
    (h : s1XDataNb d f.coord s = some q) : Gate layers (.cnot t s) (b, .ancX f) (b, .data q.1 q.2) :=
  ⟨rfl, (cnotGate_iff_nb _ _ _).mpr (.inl ⟨f, q.1, q.2, rfl, rfl, h⟩)⟩

theorem alone_z {t : Fin (D * r)} {s : Fin 4} {b : Fin m} {f : ZFace d}
    (h : s1ZDataNb d f.coord s = none) : Alone layers (.cnot t s) (b, .ancZ f) := by
  rintro ⟨c, q⟩
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · rcases (cnotGate_iff_nb _ _ _).mp hg.2 with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ <;> cases h1
  · rcases (cnotGate_iff_nb _ _ _).mp hg.2 with ⟨_, _, _, _, h1, _⟩ | ⟨g, _, _, _, h1, h2⟩
    · cases h1
    · cases h1; rw [h] at h2; cases h2

theorem alone_x {t : Fin (D * r)} {s : Fin 4} {b : Fin m} {f : XFace d}
    (h : s1XDataNb d f.coord s = none) : Alone layers (.cnot t s) (b, .ancX f) := by
  rintro ⟨c, q⟩
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · rcases (cnotGate_iff_nb _ _ _).mp hg.2 with ⟨g, _, _, h1, _, h2⟩ | ⟨_, _, _, h1, _⟩
    · cases h1; rw [h] at h2; cases h2
    · cases h1
  · rcases (cnotGate_iff_nb _ _ _).mp hg.2 with ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ <;> cases h1

theorem alone_data {t : Fin (D * r)} {s : Fin 4} {b : Fin m} {x y : Fin d}
    (hz : ∀ f : ZFace d, s1ZDataNb d f.coord s ≠ some (x, y)) (hx : ∀ f : XFace d, s1XDataNb d f.coord s ≠ some (x, y)) :
    Alone layers (.cnot t s) (b, .data x y) := by
  rintro ⟨c, q⟩
  have := (isDataIdleStep_iff s x y).mp (by
    simp only [isDataIdleStep, Bool.not_eq_true', Bool.or_eq_false_iff, List.any_eq_false, beq_iff_eq,
      mem_allZFaces, mem_allXFaces, forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨hz, hx⟩) q
  exact ⟨fun hg => this.1 hg.2, fun hg => this.2 hg.2⟩

/-- The base state of one block agrees with the S1 frame. -/
def Agree (b : Fin m)
    (st : (Fin d × Fin d → Bool) × (Fin (allZFaces d).length → Bool) × (Fin (allXFaces d).length → Bool))
    (X : Site m d → Bool) : Prop :=
  (∀ x y, st.1 (x, y) = X (b, .data x y)) ∧ (∀ i, st.2.1 i = X (b, .ancZ (zf i))) ∧
    (∀ i, st.2.2 i = X (b, .ancX (xf i)))

theorem agree_cnot (hodd : d % 2 = 1) (F : Faults r d layers) (t : Fin (D * r)) (s : Fin 4) (b : Fin m) {st X}
    (h : Agree b st X) : Agree b (s1CNOTLayer (baseX F) t b s st) (step F X (.cnot t s)) := by
  obtain ⟨hd, hz, hx⟩ := h
  refine ⟨fun x y => ?_, fun i => ?_, fun i => ?_⟩
  · -- data qubit `(x, y)`
    simp only [s1CNOTLayer, ← zf_coord, ← xf_coord]
    by_cases hX : ∃ f : XFace d, s1XDataNb d f.coord s = some (x, y)
    · obtain ⟨f, hf⟩ := hX
      have hg : Gate layers (.cnot t s) (b, .ancX f) (b, .data x y) := gate_x hf
      have hnz : ∀ g : ZFace d, s1ZDataNb d g.coord s ≠ some (x, y) := fun g hg' => by
        have := gate_unique hodd hg (gate_z (b := b) hg') (.inr (.inr (.inl rfl)))
        simp at this
      have hidle : isDataIdleStep d s (x, y) = false := by
        rw [Bool.eq_false_iff]; intro hi
        exact ((isDataIdleStep_iff s x y).mp hi _).2 hg.2
      rw [xorFin_unique _ (xi f), xorFin_zero (fun i => _), hidle, step_tgt hodd F X hg, hd]
      · simp [hf, hx, baseX, toBase, Pauli2.xBits]
      · intro i; simp [hnz]
      · intro j hj
        rw [ite_eq_right]
        simp only [beq_iff_eq]
        intro hj'
        have := (gate_unique hodd hg (gate_x (b := b) hj') (.inr (.inr (.inr rfl)))).1
        simp only [Prod.mk.injEq, Qubit.ancX.injEq, true_and] at this
        exact hj (by rw [this, xi_xf])
    · have hX' : ∀ f : XFace d, s1XDataNb d f.coord s ≠ some (x, y) := fun f hf => hX ⟨f, hf⟩
      rw [xorFin_zero (fun i => _) (fun i => by simp [hX'])]
      by_cases hZ : ∃ f : ZFace d, s1ZDataNb d f.coord s = some (x, y)
      · obtain ⟨f, hf⟩ := hZ
        have hg : Gate layers (.cnot t s) (b, .data x y) (b, .ancZ f) := gate_z hf
        have hidle : isDataIdleStep d s (x, y) = false := by
          rw [Bool.eq_false_iff]; intro hi
          exact ((isDataIdleStep_iff s x y).mp hi _).1 hg.2
        rw [xorFin_unique _ (zi f), hidle, step_ctrl hodd F X hg, hd]
        · simp [hf, baseX, toBase, Pauli2.xBits]
        · intro j hj
          rw [ite_eq_right]
          simp only [beq_iff_eq]
          intro hj'
          have := (gate_unique hodd hg (gate_z (b := b) hj') (.inl rfl)).2
          simp only [Prod.mk.injEq, Qubit.ancZ.injEq, true_and] at this
          exact hj (by rw [this, zi_zf])
      · have hZ' : ∀ f : ZFace d, s1ZDataNb d f.coord s ≠ some (x, y) := fun f hf => hZ ⟨f, hf⟩
        have ha : Alone layers (.cnot t s) (b, .data x y) := alone_data hZ' hX'
        have hidle : isDataIdleStep d s (x, y) = true :=
          (isDataIdleStep_iff s x y).mpr fun q =>
            ⟨fun hg => (ha (b, q)).1 ⟨rfl, hg⟩, fun hg => (ha (b, q)).2 ⟨rfl, hg⟩⟩
        rw [xorFin_zero (fun i => _) (fun i => by simp [hZ']), hidle, step_alone F X ha id, hd]
        simp [baseX, toBase, Pauli2.xBits]
  · -- Z-type measurement qubit
    simp only [s1CNOTLayer, ← zf_coord, baseX, toBase]
    cases hn : s1ZDataNb d (zf i).coord s with
    | none => rw [step_alone F X (alone_z hn) id, hz]; simp [Pauli2.xBits]
    | some q => rw [step_tgt hodd F X (gate_z hn), hz, ← hd]; rfl
  · -- X-type measurement qubit
    simp only [s1CNOTLayer, baseX, toBase]
    cases hn : s1XDataNb d (xf i).coord s with
    | none => rw [step_alone F X (alone_x hn) id, hx]; simp [Pauli2.xBits]
    | some q => rw [step_ctrl hodd F X (gate_x hn), hx]; rfl

theorem agree_reset (F : Faults r d layers) (t : Fin (D * r)) (b : Fin m) {dt : Fin d × Fin d → Bool} {X}
    (h : ∀ x y, dt (x, y) = X (b, .data x y)) :
    Agree b (fun q => xor (dt q) (baseX F (.dataIdleReset t b q)).1, fun i => (baseX F (.zAncReset t b i)).1,
      fun i => (baseX F (.xAncReset t b i)).1) (step F X (.reset t)) := by
  refine ⟨fun x y => ?_, fun i => ?_, fun i => ?_⟩
  · rw [step_alone F X (fun _ => ⟨id, id⟩) id, ← h]; rfl
  · exact (step_prepared (τ := .reset t) (v := (b, .ancZ (zf i))) F X (fun _ => ⟨id, id⟩) trivial).symm
  · exact (step_prepared (τ := .reset t) (v := (b, .ancX (xf i))) F X (fun _ => ⟨id, id⟩) trivial).symm

/-- The operations of one syndrome-extraction round. -/
def extraction (t : Fin (D * r)) : List (Time D r) := [.reset t, .cnot t 0, .cnot t 1, .cnot t 2, .cnot t 3, .meas t]

theorem agree_round (hodd : d % 2 = 1) (F : Faults r d layers) (t : Fin (D * r)) (b : Fin m)
    {dt : Fin d × Fin d → Bool} {X} (h : ∀ x y, dt (x, y) = X (b, .data x y)) :
    (∀ x y, (s1RoundStep (baseX F) t b dt).1 (x, y) = (extraction t).foldl (step F) X (b, .data x y)) ∧
      ∀ i, (s1RoundStep (baseX F) t b dt).2 i = (extraction t).foldl (step F) X (b, .ancZ (zf i)) := by
  have h4 := agree_cnot hodd F t 3 b (agree_cnot hodd F t 2 b (agree_cnot hodd F t 1 b (agree_cnot hodd F t 0 b
    (agree_reset F t b h))))
  simp only [extraction, List.foldl_cons, List.foldl_nil]
  refine ⟨fun x y => ?_, fun i => ?_⟩
  · rw [step_alone F _ (fun _ => ⟨id, id⟩) id, ← h4.1]; rfl
  · rw [step_alone F _ (fun _ => ⟨id, id⟩) id, ← h4.2.1]; rfl

theorem alone_trans {k : Fin D} {b : Fin m} {x y : Fin d} (hc : (layers k).ctrlOf b = none)
    (ht : (layers k).tgtOf b = none) : Alone layers (.trans k : Time D r) (b, .data x y) := fun v =>
  ⟨fun hg => (by have h1 := ((layers k).ctrl_tgt_iff b v.1).mp hg.1; rw [ht] at h1; cases h1),
   fun hg => (by have h1 : (layers k).ctrlOf b = some v.1 := hg.1
                 rw [hc] at h1; cases h1)⟩

theorem agree_trans (hodd : d % 2 = 1) (F : Faults r d layers) (k : Fin D) {data : Fin m → Fin d × Fin d → Bool} {X}
    (h : ∀ b x y, data b (x, y) = X (b, .data x y)) (b : Fin m) (x y : Fin d) :
    transLayerStep layers (baseX F) k data b (x, y) = step F X (.trans k) (b, .data x y) := by
  simp only [transLayerStep]
  cases hc : (layers k).ctrlOf b with
  | some c =>
    have hg : Gate layers (.trans k : Time D r) (c, .data x y) (b, .data x y) := ⟨hc, x, y, rfl, rfl⟩
    rw [step_tgt hodd F X hg]
    simp [h, baseX, toBase, ((layers k).ctrl_tgt_iff c b).mp hc, Pauli2.xBits]
  | none =>
    cases ht : (layers k).tgtOf b with
    | some c =>
      have hg : Gate layers (.trans k : Time D r) (b, .data x y) (c, .data x y) :=
        ⟨((layers k).ctrl_tgt_iff b c).mpr ht, x, y, rfl, rfl⟩
      rw [step_ctrl hodd F X hg]
      simp [h, baseX, toBase, ht, Pauli2.xBits]
    | none =>
      rw [step_alone F X (alone_trans hc ht) id]
      simp [h, baseX, toBase, ht, Pauli2.xBits]

/-! ## The whole circuit -/

theorem frame_agree (hodd : d % 2 = 1) (F : Faults r d layers) : ∀ n, n ≤ D * r →
    (∀ b x y, (s1CircuitState layers (baseX F) n).1 b (x, y) = frame F n (b, .data x y)) ∧
      ∀ t < n, ∀ b i, (s1CircuitState layers (baseX F) n).2 t b i = frame F (t + 1) (b, .ancZ (zf i))
  | 0, _ => ⟨fun b x y => by
      exact (step_prepared (τ := .init) (v := (b, .data x y)) F (fun _ => false) (fun _ => ⟨id, id⟩) trivial).symm,
      fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | n + 1, hn => by
    obtain ⟨hdata, hmeas⟩ := frame_agree hodd F n (by omega)
    have hlt : n < D * r := hn
    -- the data entering the round
    have key : ∃ (dt : Fin m → Fin d × Fin d → Bool) (X : Site m d → Bool), (∀ b x y, dt b (x, y) = X (b, .data x y)) ∧
        frame F (n + 1) = (extraction ⟨n, hlt⟩).foldl (step F) X ∧
        s1CircuitState layers (baseX F) (n + 1) = (fun b => (s1RoundStep (baseX F) ⟨n, hlt⟩ b (dt b)).1,
          fun t' b fi => if t' = n then (s1RoundStep (baseX F) ⟨n, hlt⟩ b (dt b)).2 fi
            else (s1CircuitState layers (baseX F) n).2 t' b fi) := by
      by_cases hr : n % r = 0
      · have hk : n / r < D := (layerOf (⟨n, hlt⟩ : Fin (D * r))).isLt
        refine ⟨transLayerStep layers (baseX F) ⟨n / r, hk⟩ (s1CircuitState layers (baseX F) n).1,
          step F (frame F n) (.trans ⟨n / r, hk⟩), agree_trans hodd F _ hdata, ?_, ?_⟩
        · simp [frame, hlt, roundSteps, hr, extraction, layerOf]
        · simp only [s1CircuitState, hlt, hr, hk, dite_true]
      · refine ⟨(s1CircuitState layers (baseX F) n).1, frame F n, hdata, ?_, ?_⟩
        · simp [frame, hlt, roundSteps, hr, extraction]
        · simp only [s1CircuitState, hlt, hr, dite_true, dite_false]
    obtain ⟨dt, X, hX, hf, hs⟩ := key
    refine ⟨fun b x y => ?_, fun t ht b i => ?_⟩
    · rw [hs, hf]; exact (agree_round hodd F _ b (hX b)).1 x y
    · rw [hs]
      by_cases htn : t = n
      · subst htn; simp only [ite_true]; rw [hf]; exact (agree_round hodd F _ b (hX b)).2 i
      · simp only [htn, ite_false]; exact hmeas t (by omega) b i

theorem meas_agree (hodd : d % 2 = 1) (F : Faults r d layers) (t : Fin (D * r)) (b : Fin m)
    (i : Fin (allZFaces d).length) : s1SimMeasZ layers (baseX F) t b i = outcome F t.val b (zf i) :=
  (frame_agree hodd F _ (Nat.le_refl _)).2 t.val t.isLt b i

theorem readout_agree (hodd : d % 2 = 1) (F : Faults r d layers) (b : Fin m) (x y : Fin d) :
    s1SimReadout layers (baseX F) b (x, y) = readout F b x y := by
  unfold s1SimReadout readout
  rw [step_alone F _ (fun _ => ⟨id, id⟩) id, (frame_agree hodd F _ (Nat.le_refl _)).1]; rfl

theorem logicalZ_agree (hodd : d % 2 = 1) (hd : 3 ≤ d) (F : Faults r d layers) (j : Fin m) :
    s1SimLogZ layers (baseX F) j ⟨0, by omega⟩ = logicalZ F hd j := by
  unfold s1SimLogZ s1ColLogZ logicalZ
  congr 1; funext y; exact readout_agree hodd F j _ y

theorem zVec_inj {s s' : Fin 4} {p : Pt} (h : p + zVec s = p + zVec s') : s = s' := by
  revert h
  cases s using fin4_cases <;> cases s' using fin4_cases <;>
    simp [zVec, eLT, eRT, eLB, eRB, Pt.add_def] <;> omega

/-- The readout parity over the four neighbours of a face is the parity over its support. -/
theorem supp_parity (f : ZFace d) (g : Fin d × Fin d → Bool) :
    xorFin (fun l : Fin 4 => match s1ZDataNb d f.coord l with | some q => g q | none => false) =
      xorFin fun x : Fin d => xorFin fun y : Fin d => decide ((x.val, y.val) ∈ f.supp) && g (x, y) := by
  have h1 : ∀ l : Fin 4, (match s1ZDataNb d f.coord l with | some q => g q | none => false) =
      xorFin fun x : Fin d => xorFin fun y : Fin d => decide (s1ZDataNb d f.coord l = some (x, y)) && g (x, y) := by
    intro l
    cases s1ZDataNb d f.coord l with
    | none => exact (xorFin_zero _ fun x => xorFin_zero _ fun y => by simp).symm
    | some q =>
      obtain ⟨a, b⟩ := q
      rw [xorFin_unique _ a (fun x hx => xorFin_zero _ fun y => by simp [Ne.symm hx]),
        xorFin_unique _ b (fun y hy => by simp [Ne.symm hy])]
      simp
  rw [funext h1, xorFin_comm]
  congr 1; funext x
  rw [xorFin_comm]
  congr 1; funext y
  by_cases h : ∃ s, s1ZDataNb d f.coord s = some (x, y)
  · obtain ⟨s, hs⟩ := h
    rw [xorFin_unique _ s (fun s' hs' => by
      rw [decide_eq_false, Bool.false_and]
      exact fun h' => hs' (zVec_inj (((zNb_iff f s' x y).mp h').symm.trans ((zNb_iff f s x y).mp hs))))]
    rw [decide_eq_true hs, decide_eq_true ((mem_zsupp_iff f x y).mpr ⟨s, (zNb_iff f s x y).mp hs⟩)]
  · rw [xorFin_zero _ (fun s => by rw [decide_eq_false (fun h' => h ⟨s, h'⟩), Bool.false_and])]
    rw [decide_eq_false (fun h' => h (by
      obtain ⟨s, hs⟩ := (mem_zsupp_iff f x y).mp h'; exact ⟨s, (zNb_iff f s x y).mpr hs⟩)), Bool.false_and]

/-- Every detector of the S1 circuit equals the base detector with the same label. -/
theorem detector_agree (hodd : d % 2 = 1) (hDr : 0 < D * r) (F : Faults r d layers) (t : Fin (D * r + 1)) (b : Fin m)
    (i : Fin (allZFaces d).length) : s1SimDet layers (baseX F) t b i = detector F (t, b, zf i) := by
  obtain ⟨t, ht⟩ := t
  simp only [s1SimDet, s1Detector, detector, stabilizer, meas_agree hodd]
  by_cases h1 : t < D * r
  · by_cases h0 : t = 0
    · subst h0; simp [hDr]
    · have h2 : t - 1 < D * r := by omega
      have h3 : t / r < D := (layerOf (⟨t, h1⟩ : Fin (D * r))).isLt
      by_cases hr : t % r = 0
      · simp only [h1, h0, h2, h3, hr, dite_true, dite_false, ite_true, ite_false, layerOf, and_self]
        cases (layers ⟨t / r, h3⟩).ctrlOf b <;> rfl
      · simp [h1, h0, h2, hr]
  · have h0 : t ≠ 0 := by omega
    have h2 : t - 1 < D * r := by omega
    have h4 : t - 1 = D * r - 1 := by omega
    have := supp_parity (zf i) (fun q => readout F b q.1 q.2)
    simp only [h1, h0, h2, hDr, dite_true, dite_false, ite_true, ite_false, false_and, Bool.xor_false, ← h4,
      ← this, zf_coord]
    congr 2; funext l
    cases s1ZDataNb d (allZFaces d)[i.val] l with
    | none => rfl
    | some q => exact readout_agree hodd F b q.1 q.2

end PaperS1
