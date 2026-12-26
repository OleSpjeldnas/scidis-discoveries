import S1Equivalence.Faults

/-!
# The detectors do not depend on the random bits of the X-type measurement qubits

An X-type measurement qubit is reset to `|+⟩`, so its Z-value is a fair coin. The frame of `PaperCircuitDefs` starts from
`0` instead. `ancilla_gauge` in `Statements` justifies this: flipping any set of X-type measurement qubits at any resets flips no
detector and no logical readout. Hence the detectors of Eq. (S12) are deterministic in the fault-free circuit. This is
where the order of the steps (S6)-(S9) matters.
-/

namespace PaperS1

open HUFTransversalCNOT Classical

variable {D r m d : Nat} {layers : Fin D → TransversalMatching m}

/-! ## Overlaps of an X-face and a Z-face -/

/-- Whether the qubit of `f` in step `s'` is the qubit of `g` in step `s`. -/
noncomputable def meets (f : XFace d) (g : ZFace d) (s' s : Fin 4) : Bool :=
  decide (∃ x y : Fin d, (Qubit.data x y).r = f.r + xVec s' ∧ (Qubit.data x y).r = g.r + zVec s)

theorem meets_iff (f : XFace d) (g : ZFace d) (s' s : Fin 4) : meets f g s' s = true ↔
    f.r + xVec s' = g.r + zVec s ∧ 0 ≤ (f.r + xVec s').1 ∧ (f.r + xVec s').1 < 2 * d ∧
      0 ≤ (f.r + xVec s').2 ∧ (f.r + xVec s').2 < 2 * d := by
  unfold meets
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨x, y, h1, h2⟩
    have hx := x.isLt; have hy := y.isLt
    rw [← h1, ← h2]
    simp only [Qubit.r, true_and]; omega
  · rintro ⟨h0, h1, h2, h3, h4⟩
    rw [← h0]
    suffices h : ∃ x y : Fin d, (Qubit.data x y).r = f.r + xVec s' by
      obtain ⟨x, y, h⟩ := h; exact ⟨x, y, h, h⟩
    refine ⟨⟨((f.r + xVec s').1 / 2).toNat, by omega⟩, ⟨((f.r + xVec s').2 / 2).toNat, by omega⟩, ?_⟩
    clear h0
    cases s' using fin4_cases <;> cases f <;>
      simp only [Qubit.r, XFace.r, xVec, eLT, eRT, eLB, eRB, Pt.add_def, Prod.mk.injEq] at h1 h2 h3 h4 ⊢ <;> omega

/-- Two neighbouring faces share two qubits. In the order (S6)-(S9) the X-face acts first on both or on neither.
    This uses that `d` is odd. -/
theorem meets_table (hodd : d % 2 = 1) (f : XFace d) (g : ZFace d) :
    meets f g 0 1 = meets f g 1 3 ∧ meets f g 0 2 = meets f g 2 3 ∧ meets f g 1 2 = false ∧ meets f g 0 3 = false ∧
      meets f g 1 0 = meets f g 3 1 ∧ meets f g 2 0 = meets f g 3 2 ∧ meets f g 0 0 = false ∧ meets f g 1 1 = false ∧
        meets f g 2 1 = false ∧ meets f g 3 0 = false ∧ meets f g 2 2 = false ∧ meets f g 3 3 = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (apply bool_eq_of_iff
       rw [meets_iff, meets_iff]
       cases f <;> cases g <;>
         simp only [XFace.r, ZFace.r, xVec, zVec, eLT, eRT, eLB, eRB, Pt.add_def, Prod.mk.injEq] <;> omega)
    | (rw [Bool.eq_false_iff, ne_eq, meets_iff]
       intro h
       cases f <;> cases g <;>
         simp only [XFace.r, ZFace.r, xVec, zVec, eLT, eRT, eLB, eRB, Pt.add_def, Prod.mk.injEq] at h <;> omega)

/-! ## One round with a flipped X-type measurement qubit -/

/-- The value of `h` at the qubit of `g` in step `s`, or `0` if there is none. -/
def at' (g : ZFaceCoord d) (s : Fin 4) (h : Fin d × Fin d → Bool) : Bool :=
  match s1ZDataNb d g s with
  | some q => h q
  | none => false

theorem at'_xor (g : ZFaceCoord d) (s : Fin 4) (h h' : Fin d × Fin d → Bool) :
    at' g s (fun q => xor (h q) (h' q)) = xor (at' g s h) (at' g s h') := by
  unfold at'; split <;> rfl

theorem at'_and (g : ZFaceCoord d) (s : Fin 4) (p : Bool) (h : Fin d × Fin d → Bool) :
    at' g s (fun q => p && h q) = (p && at' g s h) := by
  unfold at'; split <;> simp

/-- The data qubit of `f` in step `s`. -/
def hit (f : XFace d) (s : Fin 4) (q : Fin d × Fin d) : Bool := s1XDataNb d f.coord s == some q

theorem at'_hit (f : XFace d) (g : ZFace d) (s' s : Fin 4) : at' g.coord s (hit f s') = meets f g s' s := by
  apply bool_eq_of_iff
  unfold at' meets hit
  rw [decide_eq_true_eq]
  cases hz : s1ZDataNb d g.coord s with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨x, y, _, h⟩; rw [(zNb_iff g s x y).mpr h] at hz; cases hz
  | some q =>
    have h1 := (zNb_iff g s q.1 q.2).mp hz
    simp only [beq_iff_eq]
    constructor
    · intro h; exact ⟨q.1, q.2, (xNb_iff f s' q.1 q.2).mp h, h1⟩
    · rintro ⟨x, y, h2, h3⟩
      have h4 := (zNb_iff g s x y).mpr h3
      rw [hz] at h4; cases h4
      exact (xNb_iff f s' x y).mpr h2

theorem xorFin_four (f : Fin 4 → Bool) : xorFin f = xor (f 0) (xor (f 1) (xor (f 2) (f 3))) := by
  have h4 : List.finRange 4 = [0, 1, 2, 3] := rfl
  have hnil : parityBool [] = false := rfl
  unfold xorFin
  rw [h4]
  simp only [List.map_cons, List.map_nil, parityBool_cons, hnil, Bool.xor_false]

theorem gauge_layer (t : Fin (D * r)) (b : Fin m) (i : Fin (allXFaces d).length) (pat : XBit2) (s : Fin 4)
    (dt : Fin d × Fin d → Bool) (za : Fin (allZFaces d).length → Bool) :
    s1CNOTLayer (singleXF (.xAncReset t b i) pat) t b s (dt, za, fun k => k == i && pat.1) =
      (fun q => xor (dt q) (pat.1 && hit (xf i) s q), fun k => xor (za k) (at' (zf k).coord s dt),
        fun k => k == i && pat.1) := by
  simp only [s1CNOTLayer, singleXF, reduceCtorEq, beq_false_of_ne, ne_eq, not_false_eq_true, Bool.false_eq_true,
    ite_false, Bool.xor_false, ← zf_coord, ← xf_coord, at', ite_self, xorFin_false, Prod.mk.injEq, and_true]
  refine ⟨funext fun q => ?_, rfl⟩
  rw [xorFin_unique _ i fun k hk => by simp [hk]]
  simp only [beq_self_eq_true, Bool.true_and, hit]
  congr 1
  cases s1XDataNb d (xf i).coord s == some q <;> simp

theorem gauge_round (hodd : d % 2 = 1) (t : Fin (D * r)) (b : Fin m) (i : Fin (allXFaces d).length) (pat : XBit2)
    (dt : Fin d × Fin d → Bool) (hdt : ∀ k, zStabOf dt k = false) :
    (∀ k, zStabOf (s1RoundStep (singleXF (.xAncReset t b i) pat) t b dt).1 k = false) ∧
      ∀ k, (s1RoundStep (singleXF (.xAncReset t b i) pat) t b dt).2 k = false := by
  have h0 : ∀ k : Fin (allXFaces d).length,
      (singleXF (.xAncReset t b i) pat (.xAncReset t b k : S1TCNotLoc D r m d)).1 = (k == i && pat.1) := by
    intro k
    by_cases h : k = i
    · subst h; simp [singleXF]
    · simp [singleXF, h]
  have key : s1RoundStep (singleXF (.xAncReset t b i) pat) t b dt =
      ((fun q => xor (xor (xor (xor (dt q) (pat.1 && hit (xf i) 0 q)) (pat.1 && hit (xf i) 1 q)) (pat.1 && hit (xf i) 2 q))
          (pat.1 && hit (xf i) 3 q)),
        fun k => xor (xor (xor (at' (zf k).coord 0 dt)
            (at' (zf k).coord 1 fun q => xor (dt q) (pat.1 && hit (xf i) 0 q)))
            (at' (zf k).coord 2 fun q => xor (xor (dt q) (pat.1 && hit (xf i) 0 q)) (pat.1 && hit (xf i) 1 q)))
          (at' (zf k).coord 3 fun q =>
            xor (xor (xor (dt q) (pat.1 && hit (xf i) 0 q)) (pat.1 && hit (xf i) 1 q)) (pat.1 && hit (xf i) 2 q))) := by
    unfold s1RoundStep
    simp only [h0]
    have h1 : (fun q => xor (dt q) (singleXF (.xAncReset t b i) pat (.dataIdleReset t b q : S1TCNotLoc D r m d)).1) = dt := by
      funext q; simp [singleXF]
    rw [h1]
    rw [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, show (⟨1, by omega⟩ : Fin 4) = 1 from rfl,
      show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, show (⟨3, by omega⟩ : Fin 4) = 3 from rfl]
    simp only [gauge_layer]
    simp [singleXF]
  have hz : ∀ (h : Fin d × Fin d → Bool) k, zStabOf h k =
      xor (at' (zf k).coord 0 h) (xor (at' (zf k).coord 1 h) (xor (at' (zf k).coord 2 h) (at' (zf k).coord 3 h))) := by
    intro h k
    unfold zStabOf
    rw [← zf_coord, xorFin_four]; rfl
  have hdt' := fun k => (hz dt k).symm.trans (hdt k)
  rw [key]
  constructor <;> intro k <;> have h1 := hdt' k <;>
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := meets_table hodd (xf i) (zf k) <;>
    revert h1
  · rw [hz]
    simp only [at'_xor, at'_and, at'_hit, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
    generalize at' (zf k).coord 0 dt = a0; generalize at' (zf k).coord 1 dt = a1
    generalize at' (zf k).coord 2 dt = a2; generalize at' (zf k).coord 3 dt = a3
    generalize meets (xf i) (zf k) 1 3 = c0; generalize meets (xf i) (zf k) 2 3 = c1
    generalize meets (xf i) (zf k) 3 1 = c2; generalize meets (xf i) (zf k) 3 2 = c3
    generalize pat.1 = p
    revert a0 a1 a2 a3 c0 c1 c2 c3 p; decide
  · simp only [at'_xor, at'_and, at'_hit, e1, e2, e3, e4]
    generalize at' (zf k).coord 0 dt = a0; generalize at' (zf k).coord 1 dt = a1
    generalize at' (zf k).coord 2 dt = a2; generalize at' (zf k).coord 3 dt = a3
    generalize meets (xf i) (zf k) 1 3 = c0; generalize meets (xf i) (zf k) 2 3 = c1
    generalize pat.1 = p
    revert a0 a1 a2 a3 c0 c1 p; decide

/-! ## The whole circuit -/

theorem gauge_trans {x : S1TCNotLoc D r m d → XBit2} (k : Fin D) (hx : ∀ b q, x (.transCNOT k b q) = (false, false))
    (data : Fin m → Fin d × Fin d → Bool) (h : ∀ b k, zStabOf (data b) k = false) (b : Fin m)
    (i : Fin (allZFaces d).length) : zStabOf (transLayerStep layers x k data b) i = false := by
  cases hc : (layers k).ctrlOf b with
  | none =>
    rw [show transLayerStep layers x k data b = data b from funext fun q => by simp [transLayerStep, hc, hx]]
    exact h b i
  | some c =>
    rw [show transLayerStep layers x k data b = fun q => xor (data b q) (data c q) from
      funext fun q => by simp [transLayerStep, hc, hx]]
    have h1 : zStabOf (fun q => xor (data b q) (data c q)) i = xor (zStabOf (data b) i) (zStabOf (data c) i) := by
      unfold zStabOf
      rw [← xorFin_xor]
      congr 1; funext l; split <;> rfl
    rw [h1, h b i, h c i]; rfl

theorem gauge_state (hodd : d % 2 = 1) (t₀ : Fin (D * r)) (b₀ : Fin m) (i₀ : Fin (allXFaces d).length) (pat : XBit2) :
    ∀ n, (∀ b i, zStabOf ((s1CircuitState layers (singleXF (.xAncReset t₀ b₀ i₀) pat) n).1 b) i = false) ∧
      ∀ t b i, (s1CircuitState layers (singleXF (.xAncReset t₀ b₀ i₀) pat) n).2 t b i = false
  | 0 => by
    refine ⟨fun b i => ?_, fun _ _ _ => rfl⟩
    simp only [s1CircuitState, singleXF, zStabOf]
    exact xorFin_zero _ fun l => by split <;> simp
  | n + 1 => by
    obtain ⟨h1, h2⟩ := gauge_state hodd t₀ b₀ i₀ pat n
    have hround : ∀ (hn : n < D * r) (dt : Fin d × Fin d → Bool) (b : Fin m), (∀ i, zStabOf dt i = false) →
        (∀ i, zStabOf (s1RoundStep (singleXF (.xAncReset t₀ b₀ i₀) pat) ⟨n, hn⟩ b dt).1 i = false) ∧
          ∀ i, (s1RoundStep (singleXF (.xAncReset t₀ b₀ i₀) pat) ⟨n, hn⟩ b dt).2 i = false := by
      intro hn dt b hdt
      by_cases he : t₀ = ⟨n, hn⟩ ∧ b₀ = b
      · obtain ⟨rfl, rfl⟩ := he; exact gauge_round hodd _ _ i₀ pat dt hdt
      · have hno : noS1FaultsAt (singleXF (.xAncReset t₀ b₀ i₀ : S1TCNotLoc D r m d) pat) ⟨n, hn⟩ b := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [singleXF] <;> rw [ite_eq_right] <;>
            simp only [beq_iff_eq, reduceCtorEq, not_false_eq_true, S1TCNotLoc.xAncReset.injEq]
          exact fun h => he ⟨h.1.symm, h.2.1.symm⟩
        have := s1RoundStep_noiseless _ ⟨n, hn⟩ b dt hno
        rw [this.1, this.2]; exact ⟨hdt, hdt⟩
    by_cases hn : n < D * r
    · have hin : ∀ b i, zStabOf ((if n % r = 0 then
          if hk : n / r < D then transLayerStep layers (singleXF (.xAncReset t₀ b₀ i₀) pat) ⟨n / r, hk⟩
            (s1CircuitState layers (singleXF (.xAncReset t₀ b₀ i₀) pat) n).1
          else (s1CircuitState layers (singleXF (.xAncReset t₀ b₀ i₀) pat) n).1
        else (s1CircuitState layers (singleXF (.xAncReset t₀ b₀ i₀) pat) n).1) b) i = false := by
        intro b i
        split
        · split
          · exact gauge_trans _ (fun b q => by simp [singleXF]) _ h1 b i
          · exact h1 b i
        · exact h1 b i
      constructor
      · intro b i
        simp only [s1CircuitState, hn, dite_true]
        exact (hround hn _ b (hin b)).1 i
      · intro t b i
        simp only [s1CircuitState, hn, dite_true]
        split
        · exact (hround hn _ b (hin b)).2 i
        · exact h2 t b i
    · simp only [s1CircuitState, hn, dite_false]; exact ⟨h1, h2⟩

theorem gauge_det (hodd : d % 2 = 1) (t₀ : Fin (D * r)) (b₀ : Fin m) (i₀ : Fin (allXFaces d).length) (pat : XBit2) (t b i) :
    s1SimDet layers (singleXF (.xAncReset t₀ b₀ i₀) pat) t b i = false := by
  obtain ⟨h1, h2⟩ := gauge_state (layers := layers) hodd t₀ b₀ i₀ pat (D * r)
  have hm : ∀ t b i, s1SimMeasZ layers (singleXF (.xAncReset t₀ b₀ i₀) pat) t b i = false := fun t b i => h2 _ b i
  have hr : s1SimReadout layers (singleXF (.xAncReset t₀ b₀ i₀) pat) =
      (s1CircuitState layers (singleXF (.xAncReset t₀ b₀ i₀) pat) (D * r)).1 := by
    funext b q; simp [s1SimReadout, singleXF]
  unfold s1SimDet s1Detector
  simp only [hm, hr]
  have h3 := h1 b i
  unfold zStabOf at h3
  rw [h3]
  repeat' split
  all_goals first | rfl | simp

end PaperS1
