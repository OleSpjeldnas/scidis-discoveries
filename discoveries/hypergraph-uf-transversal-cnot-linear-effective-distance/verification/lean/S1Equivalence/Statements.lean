import S1Equivalence.Witness

/-!
# Headline statements

The definitions are in `PaperCircuitDefs`. The proofs here only assemble results of the other modules.
-/

namespace PaperS1

open HUFTransversalCNOT Classical

-- Keeps the elaborator from evaluating these long lists.
attribute [local irreducible] allElemMechs allS1Locs allIntDets

variable {D r m d : Nat} {layers : Fin D → TransversalMatching m}

/-- **Main theorem for the S1 circuit.** For every `D, r ≥ 1` there are `p0 > 0` and `C ≥ 1` such that for every
    `m ≥ 2`, every odd `d ≥ 3`, every sequence of `D` transversal CNOT layers on `m` blocks with `r` rounds of the
    circuit (S2)-(S12) after each layer, every Z-detector hypergraph of this circuit, every circuit-level local
    stochastic Pauli noise with parameter `p < p0`, every logical observable `Z_{L,j}` and every choice of HUF outputs,
    `P[logical failure on Z_{L,j}] ≤ (p / p0)^⌈d / C⌉`. -/
theorem s1_main_theorem {R : Type} [F : LinearOrderedField R] (D r : Nat) (hD : 1 ≤ D) (hr : 1 ≤ r) :
    ∃ p0 : R, F.lt F.zero p0 ∧ ∃ C : Nat, 0 < C ∧
      ∀ (m d : Nat), 2 ≤ m → ∀ (hd : 3 ≤ d), d % 2 = 1 → ∀ (layers : Fin D → TransversalMatching m)
        {n E : Nat} (H : FinHypergraph n E) (vtx : Fin n → Vtx D r m d) (mech : Fin E → Faults r d layers),
        IsDetectorHypergraph layers H vtx mech →
      ∀ {Ω : Type} (μ : FinProb Ω R) (noise : Ω → Faults r d layers) (p : R),
        F.le F.zero p → F.lt p p0 → LocalStochastic μ noise p →
      ∀ (j : Fin m) (T : Ω → Nat) (M : Ω → Fin E → Bool),
        (∀ ω ∈ μ.support, IsHUFOutput H vtx (noise ω) (T ω) (M ω)) →
        F.le (prob μ fun ω => LogicalFailure hd mech (noise ω) (M ω) j) (fPow (fDiv p p0) ((d + C - 1) / C)) := by
  obtain ⟨p0, hp0, C, hC, main⟩ := main_theorem (R := R) D r hD hr
  refine ⟨p0, hp0, C, hC, ?_⟩
  intro m d hm hd hodd layers n E H vtx mech hH Ω μ noise p hp hlt hnoise j T M hM
  refine F.le_trans _ _ _ (prob_mono μ _ _ fun ω _ => (failure_agree hD hr hd hodd hH (noise ω) (M ω) j).mp) ?_
  exact main m d hm hd hodd layers μ (fun ω => toBase (noise ω)) p hp hlt
    (fun S hS => noise_transfer hodd μ noise p hp hnoise S hS) j _ fun ω hω => output_valid hD hr hd hodd hH (hM ω hω)

/-- **Schedule equivalence.** For every odd `d ≥ 3` the circuit of Eqs. (S2)-(S10) and the schedule encoded in
    `HUFTransversalCNOT` agree:
    1. `coord` is a bijection from the faces of Eq. (S2) to the encoded faces, and it stores the position `2 r_f`;
    2. in each CNOT step, the gates of Eqs. (S6)-(S9) are exactly the encoded gates;
    3. every face listed in a display has its gate, so no display refers to a missing data qubit;
    4. each qubit takes part in at most one gate of a step, and the encoded idle data qubits are those without a gate;
    5. over the four steps, a face is coupled exactly to the data qubits of its stabilizer. -/
theorem schedule_equivalence (d : Nat) (_hd : 3 ≤ d) (hodd : d % 2 = 1) :
    ((∀ c, c ∈ allZFaces d ↔ ∃ f : ZFace d, f.coord = c) ∧ (∀ f g : ZFace d, f.coord = g.coord → f = g) ∧
      (∀ f : ZFace d, f.r = ((f.coord.rx2 : Int), (f.coord.ry2s : Int) - 1)) ∧
      (∀ c, c ∈ allXFaces d ↔ ∃ f : XFace d, f.coord = c) ∧ (∀ f g : XFace d, f.coord = g.coord → f = g) ∧
      (∀ f : XFace d, f.r = ((f.coord.rx2s : Int) - 1, (f.coord.ry2s : Int) - 1))) ∧
    (∀ (s : Fin 4) (c t : Qubit d), CnotGate s c t ↔
      (∃ (f : XFace d) (x y : Fin d), c = .ancX f ∧ t = .data x y ∧ s1XDataNb d f.coord s = some (x, y)) ∨
      (∃ (f : ZFace d) (x y : Fin d), c = .data x y ∧ t = .ancZ f ∧ s1ZDataNb d f.coord s = some (x, y))) ∧
    ((∀ (s : Fin 4) (f : XFace d), f.Active s ↔ ∃ q, CnotGate s (.ancX f) q) ∧
      (∀ (s : Fin 4) (f : ZFace d), f.Active s ↔ ∃ q, CnotGate s q (.ancZ f))) ∧
    ((∀ (s : Fin 4) (c t c' t' : Qubit d), CnotGate s c t → CnotGate s c' t' →
        (c = c' ∨ c = t' ∨ t = c' ∨ t = t') → c = c' ∧ t = t') ∧
      (∀ (s : Fin 4) (x y : Fin d), isDataIdleStep d s (x, y) = true ↔
        ∀ q, ¬ CnotGate s (.data x y) q ∧ ¬ CnotGate s q (.data x y))) ∧
    ((∀ (f : XFace d) (x y : Fin d), (x.val, y.val) ∈ f.supp ↔ ∃ s, CnotGate s (.ancX f) (.data x y)) ∧
      (∀ (f : ZFace d) (x y : Fin d), (x.val, y.val) ∈ f.supp ↔ ∃ s, CnotGate s (.data x y) (.ancZ f))) := by
  have hX : ∀ (s : Fin 4) (f : XFace d) x y,
      CnotGate s (.ancX f) (.data x y) ↔ (Qubit.data x y).r = f.r + xVec s := by
    intro s f x y
    rw [cnotGate_iff_nb, ← xNb_iff]
    constructor
    · rintro (⟨g, _, _, h, h', h''⟩ | ⟨_, _, _, h, _⟩)
      · cases h; cases h'; exact h''
      · cases h
    · exact fun h => .inl ⟨f, x, y, rfl, rfl, h⟩
  have hZ : ∀ (s : Fin 4) (f : ZFace d) x y,
      CnotGate s (.data x y) (.ancZ f) ↔ (Qubit.data x y).r = f.r + zVec s := by
    intro s f x y
    rw [cnotGate_iff_nb, ← zNb_iff]
    constructor
    · rintro (⟨_, _, _, h, _⟩ | ⟨g, _, _, h, h', h''⟩)
      · cases h
      · cases h; cases h'; exact h''
    · exact fun h => .inr ⟨f, x, y, rfl, rfl, h⟩
  refine ⟨⟨mem_allZFaces, fun _ _ => ZFace.coord_inj, ZFace.r_eq_coord, mem_allXFaces, fun _ _ => XFace.coord_inj,
    XFace.r_eq_coord⟩, cnotGate_iff_nb, ⟨fun s f => ⟨fun ha => ?_, ?_⟩, fun s f => ⟨fun ha => ?_, ?_⟩⟩,
    ⟨fun s c t c' t' h h' => cnotGate_unique hodd h h', isDataIdleStep_iff⟩,
    ⟨fun f x y => ?_, fun f x y => ?_⟩⟩
  · obtain ⟨x, y, h⟩ := xNb_of_active ha
    exact ⟨_, (hX s f x y).mpr h⟩
  · rintro ⟨q, h⟩
    rcases (cnotGate_iff_nb s _ q).mp h with ⟨g, x, y, h1, rfl, _⟩ | ⟨_, _, _, h1, _⟩
    · exact xActive_of_nb ((hX s f x y).mp h)
    · cases h1
  · obtain ⟨x, y, h⟩ := zNb_of_active ha
    exact ⟨_, (hZ s f x y).mpr h⟩
  · rintro ⟨q, h⟩
    rcases (cnotGate_iff_nb s q _).mp h with ⟨_, _, _, _, h1, _⟩ | ⟨g, x, y, rfl, _, _⟩
    · cases h1
    · exact zActive_of_nb ((hZ s f x y).mp h)
  · rw [mem_xsupp_iff]; exact exists_congr fun s => (hX s f x y).symm
  · rw [mem_zsupp_iff]; exact exists_congr fun s => (hZ s f x y).symm

/-- **The printed target of the Z-type gates cannot be meant.** Displays (S6)-(S9) print the target of the gate of `f_Z`
    as `r_{f_X}`. Take it as the measurement qubit of any X-face `φ f_Z`. Then every CNOT step has two different gates
    on one qubit, so it is not one step of a circuit. With the target `r_{f_Z}` this never happens, by
    part 4 of `schedule_equivalence`. -/
theorem printed_target_invalid (d : Nat) (hd : 3 ≤ d) (φ : ZFace d → XFace d) (s : Fin 4) :
    ∃ c t c' t' : Qubit d, CnotGateWith (fun f => (φ f).r) s c t ∧ CnotGateWith (fun f => (φ f).r) s c' t' ∧
      (c = c' ∨ c = t' ∨ t = c' ∨ t = t') ∧ ¬ (c = c' ∧ t = t') := by
  have hZ : ∀ f : ZFace d, f.Active s → ∃ x y, (Qubit.data x y).r = f.r + zVec s ∧
      CnotGateWith (fun f => (φ f).r) s (.data x y) (.ancX (φ f)) := fun f ha => by
    obtain ⟨x, y, h⟩ := zNb_of_active ha
    exact ⟨x, y, h, (cnotGateWith_iff _ s _ _).mpr (.inr ⟨f, ha, h, rfl⟩)⟩
  by_cases h : ∃ f : ZFace d, f.Active s ∧ (φ f).Active s
  · obtain ⟨f, ha, hb⟩ := h
    obtain ⟨x, y, _, h1⟩ := hZ f ha
    obtain ⟨x', y', h2⟩ := xNb_of_active hb
    exact ⟨_, _, _, _, h1, (cnotGateWith_iff _ s (.ancX (φ f)) _).mpr (.inl ⟨φ f, hb, rfl, h2⟩), .inr (.inr (.inl rfl)),
      fun he => by cases he.1⟩
  · have hn : ∀ k, ¬ (φ (someActive hd s k)).Active s := fun k hk => h ⟨_, someActive_active hd s k, hk⟩
    obtain ⟨i, j, hij, he⟩ := exists_ne_map_eq _ fun k => (φ (someActive hd s k)).side hd
    have he := XFace.side_inj hd (hn i) (hn j) he
    obtain ⟨x, y, h1, h2⟩ := hZ _ (someActive_active hd s i)
    obtain ⟨x', y', h3, h4⟩ := hZ _ (someActive_active hd s j)
    refine ⟨_, _, _, _, h2, h4, .inr (.inr (.inr (by rw [he]))), fun hc => hij (someActive_inj hd s (ZFace.r_inj ?_))⟩
    have h5 := h1.symm.trans ((congrArg Qubit.r hc.1).trans h3)
    simp only [Pt.add_def, Prod.mk.injEq] at h5
    exact Prod.ext (by omega) (by omega)

/-- At every time step each qubit belongs to exactly one fault location. -/
theorem existsUnique_loc (hodd : d % 2 = 1) (τ : Time D r) (v : Site m d) :
    ∃ ℓ : Loc r d layers, ℓ.Acts τ v ∧ ∀ ℓ' : Loc r d layers, ℓ'.Acts τ v → ℓ' = ℓ := by
  suffices h : ∃ ℓ : Loc r d layers, ℓ.Acts τ v from h.imp fun ℓ h => ⟨h, fun ℓ' h' => Loc.acts_unique hodd h' h⟩
  by_cases ha : Alone layers τ v
  · exact ⟨.one τ v ha, rfl, rfl⟩
  · obtain ⟨w, hw⟩ := Classical.not_forall.mp ha
    by_cases h1 : Gate layers τ v w
    · exact ⟨.two τ v w h1, rfl, .inl rfl⟩
    · by_cases h2 : Gate layers τ w v
      · exact ⟨.two τ w v h2, rfl, .inr rfl⟩
      · exact absurd ⟨h1, h2⟩ hw

/-- **Random ancilla bits flip nothing.** If `F` only flips X-type measurement qubits at resets, then `F` flips no
    detector and no logical readout. -/
theorem ancilla_gauge (hD : 1 ≤ D) (hr : 1 ≤ r) (hd : 3 ≤ d) (hodd : d % 2 = 1) (F : Faults r d layers)
    (hF : ∀ ℓ, F.At ℓ → ∃ t b f, ℓ.own = (.reset t, (b, .ancX f))) :
    (∀ δ, detector F δ = false) ∧ ∀ j, logicalZ F hd j = false := by
  have hDr : 0 < D * r := Nat.mul_pos hD hr
  have hsrc : ∀ a, (∃ t b i, a = .xAncReset t b i) ∨ baseX F a = (false, false) := by
    intro a
    by_cases ha : baseX F a = (false, false)
    · exact .inr ha
    · obtain ⟨ℓ, h1, h2⟩ := fault_toBase (xBits_ne ha)
      obtain ⟨t, b, f, h3⟩ := hF ℓ h2
      exact .inl ⟨t, b, xi f, slot_inj (h1.symm.trans (by rw [h3]; simp [slot]))⟩
  have hdet : ∀ a t b i, s1SimDet layers (singleXF a (baseX F a)) t b i = false := by
    intro a t b i
    rcases hsrc a with ⟨t', b', i', rfl⟩ | h
    · exact gauge_det hodd t' b' i' _ t b i
    · rw [h, show singleXF a (false, false) = zeroXF from funext fun l => by simp [singleXF, zeroXF], s1SimDet_zero]
  constructor
  · rintro ⟨t, b, f⟩
    rw [← zf_zi f, ← detector_agree hodd hDr, (s1Sim_linear_decomp layers (baseX F)).1]
    exact xorFin_zero _ fun li => hdet _ t b _
  · intro j
    rw [← logicalZ_agree hodd hd, (s1Sim_linear_decomp layers (baseX F)).2]
    exact xorFin_zero _ fun li => single_zero_det_implies_zero_logZ hD hr hd hodd layers _ _ (hdet _) j _

/-- **Nonvacuity.** For all parameters and all transversal layers the S1 circuit has a detector hypergraph. Every
    logical observable is flipped by the fault of some hyperedge, and for every fault pattern HUF halts with an output. -/
theorem nonvacuity (D r m d : Nat) (hD : 1 ≤ D) (hr : 1 ≤ r) (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (layers : Fin D → TransversalMatching m) :
    ∃ (n E : Nat) (H : FinHypergraph n E) (vtx : Fin n → Vtx D r m d) (mech : Fin E → Faults r d layers),
      IsDetectorHypergraph layers H vtx mech ∧ (∀ j, ∃ e, logicalZ (mech e) hd j = true) ∧
        ∀ F : Faults r d layers, ∃ M, IsHUFOutput H vtx F (2 * E) M := by
  have hH := isDetectorHypergraph_base (layers := layers) hD hr hd hodd
  refine ⟨_, _, _, _, _, hH, fun j => ?_, fun F => exists_output (s1_huf_halts hD hr hd hodd hH F)⟩
  obtain ⟨F, hs, h, hlog⟩ := readout_fault (layers := layers) hD hr hd hodd j
  obtain ⟨e, _, h1⟩ := edge_of_fault hD hr hd hodd F hs h
  refine ⟨e, ?_⟩
  rw [← hlog, ← h1 j, ← logicalZ_agree hodd hd]
  exact (equiv_ofBase _).logZ j _

/-- **Concrete witness.** All hypotheses of `s1_main_theorem` hold together in one instance over the rational
    numbers, for every `p ∈ [0, 1]` and so also for `0 < p < p0`: two blocks of distance 3, one CNOT between them, one
    round, a detector hypergraph, a probability measure of mass 1 under which a fault that flips `Z_{L,1}` occurs with
    probability `p`, and HUF outputs for all outcomes. -/
theorem nonvacuity_witness :
    ∃ (layers : Fin 1 → TransversalMatching 2) (n E : Nat) (H : FinHypergraph n E) (vtx : Fin n → Vtx 1 1 2 3)
      (mech : Fin E → Faults 1 3 layers) (F : Faults 1 3 layers),
      (layers 0).ctrlOf 1 = some 0 ∧ IsDetectorHypergraph layers H vtx mech ∧
      F.Detectable ∧ logicalZ F (Nat.le_refl 3) 1 = true ∧
      ∀ p : Rat, 0 ≤ p → p ≤ 1 → ∃ (μ : FinProb Bool Rat) (noise : Bool → Faults 1 3 layers) (M : Bool → Fin E → Bool),
        noise true = F ∧ prob μ (fun _ => True) = 1 ∧ prob μ (fun b => b = true) = p ∧ LocalStochastic μ noise p ∧
        ∀ ω ∈ μ.support, IsHUFOutput H vtx (noise ω) (2 * E) (M ω) := by
  obtain ⟨n, E, H, vtx, mech, hH, _, hout⟩ :=
    nonvacuity 1 1 2 3 (by decide) (by decide) (by decide) (by decide) fun _ => oneCnot
  obtain ⟨F, hs, hdet, hlog⟩ := readout_fault (r := 1) (d := 3) (layers := fun _ : Fin 1 => oneCnot)
    (by decide) (by decide) (by decide) (by decide) 1
  refine ⟨_, n, E, H, vtx, mech, F, rfl, hH, hdet, hlog, fun p h0 h1 => ?_⟩
  obtain ⟨μ, h2, h3, h4⟩ := exists_coin hs (p := p) h0 h1
  exact ⟨μ, coin F, fun ω => choose (hout (coin F ω)), rfl, h3, h4, h2, fun ω _ => choose_spec (hout (coin F ω))⟩

end PaperS1
