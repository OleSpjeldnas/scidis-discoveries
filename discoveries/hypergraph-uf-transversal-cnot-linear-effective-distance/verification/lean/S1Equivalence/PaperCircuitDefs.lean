import HUFTransversalCNOT

/-!
# The S1 circuit of arXiv:2602.20238, Eqs. (S2)-(S12)

Every definition here is transcribed from the displayed equations of Supplement S1, which are quoted from the arXiv
LaTeX source in front of the definitions. None of them mentions the schedule encoding of
`HUFTransversalCNOT.S1TransversalCNOT`. Only generic objects are reused from the base library:
`TransversalMatching`, `Pauli1`, `xorFin`, `FinHypergraph`, `syndrome`, `IsValidCluster`, `hufC` and `FinProb`.

Conventions.
* `[n] = {0, ..., n - 1}`: Eq. (S2) needs it, since the faces with `x = 0` and `x = d - 1` must both exist.
* Positions are doubled, so that `r_f` and the vectors `e` of Eqs. (S5) and (S10) are integral.
* The Z-type gates of (S6)-(S9) are quantified over `f_Z`, but their target is printed as `r_{f_X}`, and no `f_X` is in
  scope. The target is read as `r_{f_Z}`, the qubit that S1 resets in `|0⟩` and measures in the Z basis for `f_Z`. By
  `printed_target_invalid` no choice of X-faces makes the printed gates a valid step.
* The step order is that of the equations. The drawing in Fig. S1 swaps the Z-type gates of steps 1 and 4. With that
  order the detectors of Eq. (S12) are not deterministic, so the drawing cannot be the intended circuit.
-/

namespace PaperS1

open HUFTransversalCNOT Classical

/-! ## Faces and positions, Eqs. (S2)-(S5)

    (S2)  F_X = F_X^bulk ⊔ F_X^{x=0} ⊔ F_X^{x=d-1},      F_Z = F_Z^bulk ⊔ F_Z^{y=0} ⊔ F_Z^{y=d-1},
          F_X^bulk = {S(x,y) | (x,y) ∈ [d-1]², x+y = 1 mod 2},   F_Z^bulk = {S(x,y) | (x,y) ∈ [d-1]², x+y = 0 mod 2},
          F_X^{x=0}   = {D_y(0, 2i)     | i ∈ [(d-1)/2]},        F_Z^{y=0}   = {D_x(2i+1, 0) | i ∈ [(d-1)/2]},
          F_X^{x=d-1} = {D_y(d-1, 2i+1) | i ∈ [(d-1)/2]},        F_Z^{y=d-1} = {D_x(2i, d-1) | i ∈ [(d-1)/2]}
    (S3)  S(x,y) = {(x,y), (x+1,y), (x,y+1), (x+1,y+1)}
    (S4)  D_x(x,y) = {(x,y), (x+1,y)},   D_y(x,y) = {(x,y), (x,y+1)}
    (S5)  r_f = (x+1/2, y+1/2)  for f ∈ F_X^bulk ⊔ F_Z^bulk,
                (-1/2, 2i+1/2)  for f ∈ F_X^{x=0},    (d-1/2, 2i+3/2)  for f ∈ F_X^{x=d-1},
                (2i+3/2, -1/2)  for f ∈ F_Z^{y=0},    (2i+1/2, d-1/2)  for f ∈ F_Z^{y=d-1}
-/

/-- A point of the plane with both coordinates doubled. -/
abbrev Pt := Int × Int

instance : Add Pt := ⟨fun a b => (a.1 + b.1, a.2 + b.2)⟩

/-- `F_X` of Eq. (S2) for odd `d`. -/
inductive XFace (d : Nat) where
  /-- `S(x, y)` with `(x, y) ∈ [d-1]²` and `x + y = 1 mod 2`. -/
  | bulk (x y : Fin (d - 1)) (h : (x.val + y.val) % 2 = 1)
  /-- `F_X^{x=0}`: the digon `D_y(0, 2i)` with `i ∈ [(d-1)/2]`. -/
  | left (i : Fin ((d - 1) / 2))
  /-- `F_X^{x=d-1}`: the digon `D_y(d-1, 2i+1)` with `i ∈ [(d-1)/2]`. -/
  | right (i : Fin ((d - 1) / 2))

/-- `F_Z` of Eq. (S2) for odd `d`. -/
inductive ZFace (d : Nat) where
  /-- `S(x, y)` with `(x, y) ∈ [d-1]²` and `x + y = 0 mod 2`. -/
  | bulk (x y : Fin (d - 1)) (h : (x.val + y.val) % 2 = 0)
  /-- `F_Z^{y=0}`: the digon `D_x(2i+1, 0)` with `i ∈ [(d-1)/2]`. -/
  | bottom (i : Fin ((d - 1) / 2))
  /-- `F_Z^{y=d-1}`: the digon `D_x(2i, d-1)` with `i ∈ [(d-1)/2]`. -/
  | top (i : Fin ((d - 1) / 2))

/-- Eq. (S3). -/
def S (x y : Nat) : List (Nat × Nat) := [(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)]

/-- Eq. (S4), `D_x`. -/
def Dx (x y : Nat) : List (Nat × Nat) := [(x, y), (x + 1, y)]

/-- Eq. (S4), `D_y`. -/
def Dy (x y : Nat) : List (Nat × Nat) := [(x, y), (x, y + 1)]

/-- The data qubits of an X-face. -/
def XFace.supp {d : Nat} : XFace d → List (Nat × Nat)
  | .bulk x y _ => S x.val y.val
  | .left i => Dy 0 (2 * i.val)
  | .right i => Dy (d - 1) (2 * i.val + 1)

/-- The data qubits of a Z-face. -/
def ZFace.supp {d : Nat} : ZFace d → List (Nat × Nat)
  | .bulk x y _ => S x.val y.val
  | .bottom i => Dx (2 * i.val + 1) 0
  | .top i => Dx (2 * i.val) (d - 1)

/-- `2 r_f` for an X-face, Eq. (S5): `(x+1/2, y+1/2)`, `(-1/2, 2i+1/2)`, `(d-1/2, 2i+3/2)`. -/
def XFace.r {d : Nat} : XFace d → Pt
  | .bulk x y _ => (2 * (x.val : Int) + 1, 2 * (y.val : Int) + 1)
  | .left i => (-1, 4 * (i.val : Int) + 1)
  | .right i => (2 * (d : Int) - 1, 4 * (i.val : Int) + 3)

/-- `2 r_f` for a Z-face, Eq. (S5): `(x+1/2, y+1/2)`, `(2i+3/2, -1/2)`, `(2i+1/2, d-1/2)`. -/
def ZFace.r {d : Nat} : ZFace d → Pt
  | .bulk x y _ => (2 * (x.val : Int) + 1, 2 * (y.val : Int) + 1)
  | .bottom i => (4 * (i.val : Int) + 3, -1)
  | .top i => (4 * (i.val : Int) + 1, 2 * (d : Int) - 1)

/-- The qubits of one code block: data qubits and one measurement qubit for each face. -/
inductive Qubit (d : Nat) where
  | data (x y : Fin d)
  | ancX (f : XFace d)
  | ancZ (f : ZFace d)

/-- Twice the position of a qubit. -/
def Qubit.r {d : Nat} : Qubit d → Pt
  | .data x y => (2 * (x.val : Int), 2 * (y.val : Int))
  | .ancX f => f.r
  | .ancZ f => f.r

/-! ## The four CNOT steps, Eqs. (S6)-(S10)

    (S6)  CNOT_{r_{f_X}, r_{f_X}+e_LT}  ∀ f_X ∈ F_X^bulk ⊔ F_X^{x=d-1},   CNOT_{r_{f_Z}+e_LT, r_{f_X}}  ∀ f_Z ∈ F_Z^bulk ⊔ F_Z^{y=0}
    (S7)  CNOT_{r_{f_X}, r_{f_X}+e_LB}  ∀ f_X ∈ F_X^bulk ⊔ F_X^{x=d-1},   CNOT_{r_{f_Z}+e_RT, r_{f_X}}  ∀ f_Z ∈ F_Z^bulk ⊔ F_Z^{y=0}
    (S8)  CNOT_{r_{f_X}, r_{f_X}+e_RT}  ∀ f_X ∈ F_X^bulk ⊔ F_X^{x=0},     CNOT_{r_{f_Z}+e_LB, r_{f_X}}  ∀ f_Z ∈ F_Z^bulk ⊔ F_Z^{y=d-1}
    (S9)  CNOT_{r_{f_X}, r_{f_X}+e_RB}  ∀ f_X ∈ F_X^bulk ⊔ F_X^{x=0},     CNOT_{r_{f_Z}+e_RB, r_{f_X}}  ∀ f_Z ∈ F_Z^bulk ⊔ F_Z^{y=d-1}
    (S10) e_LT = (-1/2, 1/2),  e_LB = (-1/2, -1/2),  e_RT = (1/2, 1/2),  e_RB = (1/2, -1/2)
-/

/-- `2 e_LT`, Eq. (S10). -/
def eLT : Pt := (-1, 1)
/-- `2 e_LB`, Eq. (S10). -/
def eLB : Pt := (-1, -1)
/-- `2 e_RT`, Eq. (S10). -/
def eRT : Pt := (1, 1)
/-- `2 e_RB`, Eq. (S10). -/
def eRB : Pt := (1, -1)

/-- `F_X^bulk ⊔ F_X^{x=d-1}`. -/
def XFace.bulkOrRight {d : Nat} : XFace d → Prop
  | .bulk .. | .right _ => True
  | .left _ => False

/-- `F_X^bulk ⊔ F_X^{x=0}`. -/
def XFace.bulkOrLeft {d : Nat} : XFace d → Prop
  | .bulk .. | .left _ => True
  | .right _ => False

/-- `F_Z^bulk ⊔ F_Z^{y=0}`. -/
def ZFace.bulkOrBottom {d : Nat} : ZFace d → Prop
  | .bulk .. | .bottom _ => True
  | .top _ => False

/-- `F_Z^bulk ⊔ F_Z^{y=d-1}`. -/
def ZFace.bulkOrTop {d : Nat} : ZFace d → Prop
  | .bulk .. | .top _ => True
  | .bottom _ => False

/-- `CnotGateWith target s c t`: CNOT step `s` contains the gate with control `c` and target `t`, when the Z-type gate of
    the face `f` has its target at `target f`. The four cases are the displays (S6), (S7), (S8), (S9) in this order. -/
def CnotGateWith {d : Nat} (target : ZFace d → Pt) (s : Fin 4) (c t : Qubit d) : Prop :=
  match s with
  | 0 => (∃ f : XFace d, f.bulkOrRight ∧ c.r = f.r ∧ t.r = f.r + eLT) ∨
         (∃ f : ZFace d, f.bulkOrBottom ∧ c.r = f.r + eLT ∧ t.r = target f)
  | 1 => (∃ f : XFace d, f.bulkOrRight ∧ c.r = f.r ∧ t.r = f.r + eLB) ∨
         (∃ f : ZFace d, f.bulkOrBottom ∧ c.r = f.r + eRT ∧ t.r = target f)
  | 2 => (∃ f : XFace d, f.bulkOrLeft ∧ c.r = f.r ∧ t.r = f.r + eRT) ∨
         (∃ f : ZFace d, f.bulkOrTop ∧ c.r = f.r + eLB ∧ t.r = target f)
  | 3 => (∃ f : XFace d, f.bulkOrLeft ∧ c.r = f.r ∧ t.r = f.r + eRB) ∨
         (∃ f : ZFace d, f.bulkOrTop ∧ c.r = f.r + eRB ∧ t.r = target f)

/-- `CnotGate s c t`: CNOT step `s` contains the gate with control `c` and target `t`. The Z-type gate of `f_Z` targets
    its own measurement qubit `r_{f_Z}`. -/
def CnotGate {d : Nat} (s : Fin 4) (c t : Qubit d) : Prop := CnotGateWith ZFace.r s c t

/-! ## The whole circuit: time steps, gates and fault locations

Supplement S1: "Reset the states of the measurement qubits `r_{f_X}` in `|+⟩` and `r_{f_Z}` in `|0⟩`", then the four CNOT
steps, then "Measure the measurement qubits `r_{f_X}` in X basis and `r_{f_Z}` in Z basis". A block starts in `|0⟩_L` by
preparing all its data qubits in `|0⟩`. -/

/-- A qubit of the `m`-block computation. -/
abbrev Site (m d : Nat) := Fin m × Qubit d

/-- The time steps: preparation of the data qubits in `|0⟩`, the `D` transversal CNOT layers, and in each of the
    `D * r` syndrome-extraction rounds a reset step, four CNOT steps and a measurement step; then data readout. -/
inductive Time (D r : Nat) where
  | init
  | trans (k : Fin D)
  | reset (t : Fin (D * r))
  | cnot (t : Fin (D * r)) (s : Fin 4)
  | meas (t : Fin (D * r))
  | readout

/-- `Gate layers τ u v`: at time `τ` the circuit applies `CNOT_{u, v}`. -/
def Gate {D r m d : Nat} (layers : Fin D → TransversalMatching m) : Time D r → Site m d → Site m d → Prop
  | .trans k, u, v => (layers k).ctrlOf v.1 = some u.1 ∧ ∃ x y, u.2 = .data x y ∧ v.2 = .data x y
  | .cnot _ s, u, v => u.1 = v.1 ∧ CnotGate s u.2 v.2
  | _, _, _ => False

/-- `u` takes part in no two-qubit gate at time `τ`: it is prepared, measured or idle. -/
def Alone {D r m d : Nat} (layers : Fin D → TransversalMatching m) (τ : Time D r) (u : Site m d) : Prop :=
  ∀ v, ¬ Gate layers τ u v ∧ ¬ Gate layers τ v u

/-- `u` is prepared in a fixed state at time `τ`. -/
def Prepared {D r m d : Nat} : Time D r → Site m d → Prop
  | .init, (_, .data ..) => True
  | .reset _, (_, .ancX _) => True
  | .reset _, (_, .ancZ _) => True
  | _, _ => False

/-- Fault locations. At every time step each qubit belongs to exactly one location: the two-qubit gate acting on it,
    or a single-qubit location (preparation, measurement or idling). -/
inductive Loc {D m : Nat} (r d : Nat) (layers : Fin D → TransversalMatching m) where
  | one (τ : Time D r) (u : Site m d) (h : Alone layers τ u)
  | two (τ : Time D r) (u v : Site m d) (h : Gate layers τ u v)

/-- A Pauli fault pattern: a Pauli at each single-qubit location and a Pauli pair (control, target) at each gate. -/
structure Faults {D m : Nat} (r d : Nat) (layers : Fin D → TransversalMatching m) where
  one : ∀ (τ : Time D r) (u : Site m d), Alone layers τ u → Pauli1
  two : ∀ (τ : Time D r) (u v : Site m d), Gate layers τ u v → Pauli1 × Pauli1

/-- The location `ℓ` carries a nontrivial Pauli. -/
def Faults.At {D r m d : Nat} {layers : Fin D → TransversalMatching m} (F : Faults r d layers) : Loc r d layers → Prop
  | .one τ u h => F.one τ u h ≠ .I
  | .two τ u v h => F.two τ u v h ≠ (.I, .I)

/-- `ℓ` acts on qubit `v` at time `τ`. -/
def Loc.Acts {D r m d : Nat} {layers : Fin D → TransversalMatching m} : Loc r d layers → Time D r → Site m d → Prop
  | .one τ u _, τ', v => τ' = τ ∧ v = u
  | .two τ u w _, τ', v => τ' = τ ∧ (v = u ∨ v = w)

/-! ## Pauli-X frame

`frame F` holds, for each qubit, whether the faults have flipped it in the Z basis relative to the fault-free run.
Preparation clears the bit, `CNOT_{u,v}` adds the bit of `u` to `v`, and a fault with an `X` or `Y` component on a qubit
flips its bit after the operation. A flipped bit at a Z-measurement flips the outcome. Z components never reach a
Z-measurement. An X-type measurement qubit starts in `|+⟩`, so its Z-value is random; `ancilla_gauge` in `Statements`
proves that these random bits flip no detector and no logical readout, so the frame may start from `0`. -/

/-- The X-component of the fault that `F` puts on qubit `v` at time `τ`. -/
def Faults.flips {D r m d : Nat} {layers : Fin D → TransversalMatching m} (F : Faults r d layers)
    (τ : Time D r) (v : Site m d) : Prop :=
  (∃ h, (F.one τ v h).xBit = true) ∨
  (∃ w h, (F.two τ v w h).1.xBit = true) ∨
  (∃ u h, (F.two τ u v h).2.xBit = true)

/-- One time step of the Pauli-X frame. -/
noncomputable def step {D r m d : Nat} {layers : Fin D → TransversalMatching m} (F : Faults r d layers)
    (x : Site m d → Bool) (τ : Time D r) : Site m d → Bool :=
  fun v =>
    xor (if Prepared τ v then false else xor (x v) (decide (∃ u, Gate layers τ u v ∧ x u = true)))
      (decide (F.flips τ v))

/-- The transversal layer that immediately precedes round `t` when `t` is a multiple of `r`. -/
def layerOf {D r : Nat} (t : Fin (D * r)) : Fin D :=
  ⟨t.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm D r ▸ t.isLt)⟩

/-- The time steps of round `t` in order, with transversal layer `k` directly before round `k * r`. -/
def roundSteps {D r : Nat} (t : Fin (D * r)) : List (Time D r) :=
  (if t.val % r = 0 then [.trans (layerOf t)] else []) ++
    [.reset t, .cnot t 0, .cnot t 1, .cnot t 2, .cnot t 3, .meas t]

/-- The frame after `n` syndrome-extraction rounds. -/
noncomputable def frame {D r m d : Nat} {layers : Fin D → TransversalMatching m} (F : Faults r d layers) :
    Nat → Site m d → Bool
  | 0 => step F (fun _ => false) .init
  | n + 1 => if h : n < D * r then (roundSteps ⟨n, h⟩).foldl (step F) (frame F n) else frame F n

/-- The flip of the outcome `m_{f,t}` of Eq. (S11) on block `b`. -/
noncomputable def outcome {D r m d : Nat} {layers : Fin D → TransversalMatching m} (F : Faults r d layers)
    (t : Nat) (b : Fin m) (f : ZFace d) : Bool :=
  frame F (t + 1) (b, .ancZ f)

/-- The flip of the final Z-basis readout of data qubit `(x, y)` on block `b`. -/
noncomputable def readout {D r m d : Nat} {layers : Fin D → TransversalMatching m} (F : Faults r d layers)
    (b : Fin m) (x y : Fin d) : Bool :=
  step F (frame F (D * r)) .readout (b, .data x y)

/-! ## Detectors, logical observable and detector hypergraph

    (S11) m_{f,i} ∈ {0,1}
    (S12) m̂_{f,i} = m_{f,0} for i = 0,   m̂_{f,i} = m_{f,i-1} + m_{f,i} mod 2 for i > 0
-/

/-- Detector labels `(t, b, f)`; the last value `t = D * r` compares the final readout with the last round. -/
abbrev Det (D r m d : Nat) := Fin (D * r + 1) × Fin m × ZFace d

/-- The value of the stabilizer `f` obtained in round `t`, or from the data readout when `t = D * r`. -/
noncomputable def stabilizer {D r m d : Nat} {layers : Fin D → TransversalMatching m} (F : Faults r d layers)
    (t : Nat) (b : Fin m) (f : ZFace d) : Bool :=
  if t < D * r then outcome F t b f
  else xorFin fun x : Fin d => xorFin fun y : Fin d => decide ((x.val, y.val) ∈ f.supp) && readout F b x y

/-- The detectors of Eq. (S12), `m_{f,0}` and `m_{f,t-1} + m_{f,t}`. When a transversal layer lies between the two
    rounds and `b` is the target of a CNOT from block `a`, the stabilizer of `b` becomes the product of those of `a`
    and `b`, so the earlier outcome on block `a` is added. -/
noncomputable def detector {D r m d : Nat} {layers : Fin D → TransversalMatching m} (F : Faults r d layers)
    (δ : Det D r m d) : Bool :=
  let (t, b, f) := δ
  if t.val = 0 then stabilizer F 0 b f
  else
    xor (xor (stabilizer F t.val b f) (stabilizer F (t.val - 1) b f))
      (if h : t.val < D * r ∧ t.val % r = 0 then
        match (layers (layerOf ⟨t.val, h.1⟩)).ctrlOf b with
        | some a => stabilizer F (t.val - 1) a f
        | none => false
      else false)

/-- The flip of `Z_{L,j}`, read from the data qubits of block `j` in the column `x = 0`. -/
noncomputable def logicalZ {D r m d : Nat} {layers : Fin D → TransversalMatching m} (F : Faults r d layers)
    (hd : 3 ≤ d) (j : Fin m) : Bool :=
  xorFin fun y : Fin d => readout F j ⟨0, by omega⟩ y

/-- `F` is supported on a single location. -/
def Faults.Single {D r m d : Nat} {layers : Fin D → TransversalMatching m} (F : Faults r d layers) : Prop :=
  ∃ ℓ, ∀ ℓ', F.At ℓ' → ℓ' = ℓ

/-- `F` flips at least one detector. -/
def Faults.Detectable {D r m d : Nat} {layers : Fin D → TransversalMatching m} (F : Faults r d layers) : Prop :=
  ∃ δ, detector F δ = true

/-- Vertices of the detector hypergraph: the detectors (`inl`) and one virtual boundary vertex for each (`inr`). -/
abbrev Vtx (D r m d : Nat) := Det D r m d ⊕ Det D r m d

/-- The hyperedge of a fault: the detectors it flips, together with the boundary vertex of `δ` if it flips only `δ`. -/
def Faults.hits {D r m d : Nat} {layers : Fin D → TransversalMatching m} (F : Faults r d layers) :
    Vtx D r m d → Prop
  | .inl δ => detector F δ = true
  | .inr δ => ∀ δ', detector F δ' = true ↔ δ' = δ

/-- `H` is the Z-detector hypergraph of the circuit, with vertex labels `vtx` and with hyperedge `e` produced by the
    fault `mech e`. The vertices are exactly the detectors and boundary vertices, every hyperedge comes from a
    detectable single-location fault, and every such fault has a hyperedge. The indexing and the number of parallel
    hyperedges are arbitrary. -/
structure IsDetectorHypergraph {D r m d n E : Nat} (layers : Fin D → TransversalMatching m) (H : FinHypergraph n E)
    (vtx : Fin n → Vtx D r m d) (mech : Fin E → Faults r d layers) : Prop where
  vtx_inj : ∀ v w, vtx v = vtx w → v = w
  vtx_surj : ∀ a, ∃ v, vtx v = a
  mech_single : ∀ e, (mech e).Single
  mech_detectable : ∀ e, (mech e).Detectable
  mem_verts : ∀ e v, v ∈ H.verts e ↔ (mech e).hits (vtx v)
  complete : ∀ F : Faults r d layers, F.Single → F.Detectable → ∃ e, ∀ δ, detector (mech e) δ = detector F δ

/-! ## Exact-validity HUF and logical failure -/

/-- The boundary indicator. -/
def bdry {D r m d n : Nat} (vtx : Fin n → Vtx D r m d) (v : Fin n) : Bool := (vtx v).isRight

/-- The observed syndrome: the detector values, extended by `false` to the boundary. -/
noncomputable def observed {D r m d n : Nat} {layers : Fin D → TransversalMatching m} (vtx : Fin n → Vtx D r m d)
    (F : Faults r d layers) (v : Fin n) : Bool :=
  match vtx v with
  | .inl δ => detector F δ
  | .inr _ => false

/-- `M` is an output of HUF halted after round `T` on the observed syndrome of `F`. All clusters are valid, `M` is a
    union of hyperedges inside clusters, and its restriction to the hyperedges `E(C)` inside each cluster `C` solves
    the local syndrome equation on `C` away from the boundary. The local solutions are otherwise arbitrary. -/
structure IsHUFOutput {D r m d n E : Nat} {layers : Fin D → TransversalMatching m} (H : FinHypergraph n E)
    (vtx : Fin n → Vtx D r m d) (F : Faults r d layers) (T : Nat) (M : Fin E → Bool) : Prop where
  halted : ∀ v, IsValidCluster H (bdry vtx) (observed vtx F) (hufC H (bdry vtx) (observed vtx F) T v)
  inside : ∀ e, M e = true → ∃ v, H.containedIn (hufC H (bdry vtx) (observed vtx F) T v) e = true
  solves : ∀ v w, hufC H (bdry vtx) (observed vtx F) T v w = true → bdry vtx w = false →
    syndrome H (bdry vtx) (fun e => M e && H.containedIn (hufC H (bdry vtx) (observed vtx F) T v) e) w =
      observed vtx F w

/-- The correction `M` predicts the flip of `Z_{L,j}` as the sum of the flips caused by its hyperedges. The decoder
    fails on `Z_{L,j}` if the prediction differs from the actual flip. -/
def LogicalFailure {D r m d E : Nat} {layers : Fin D → TransversalMatching m} (hd : 3 ≤ d)
    (mech : Fin E → Faults r d layers) (F : Faults r d layers) (M : Fin E → Bool) (j : Fin m) : Prop :=
  xorFin (fun e => M e && logicalZ (mech e) hd j) ≠ logicalZ F hd j

/-- Circuit-level local stochastic noise with parameter `p`: `P[all locations of S are faulty] ≤ p^{|S|}`. -/
def LocalStochastic {R : Type} [LinearOrderedField R] {Ω : Type} {D r m d : Nat}
    {layers : Fin D → TransversalMatching m} (μ : FinProb Ω R) (noise : Ω → Faults r d layers) (p : R) : Prop :=
  ∀ L : List (Loc r d layers), L.Nodup → LinearOrderedField.le (prob μ fun ω => ∀ ℓ ∈ L, (noise ω).At ℓ) (fPow p L.length)

end PaperS1
