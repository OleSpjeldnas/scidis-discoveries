import S1Equivalence.Gauge
import S1Equivalence.Relabel

/-!
# Main theorem for the S1 circuit of Eqs. (S2)-(S12)

Every detector hypergraph of the S1 circuit is, up to vertex names and repeated hyperedges, the hypergraph
`s1Hypergraph` of the base theorem. HUF outputs, logical failure and noise transfer along this identification.
-/

namespace PaperS1

open HUFTransversalCNOT Classical

-- Keeps the elaborator from evaluating these long lists.
attribute [local irreducible] allElemMechs allS1Locs allIntDets

variable {D r m d : Nat} {layers : Fin D → TransversalMatching m}

/-! ## Vertex names -/

/-- The detector with a given base index. -/
noncomputable def detOf (i : Fin (s1NumInt D r m d)) : Det D r m d :=
  let δ := (allIntDets D r m d)[i.val]
  (δ.1, δ.2.1, zf δ.2.2)

theorem exists_idx (δ : Det D r m d) :
    ∃ i : Fin (s1NumInt D r m d), (allIntDets D r m d)[i.val] = (δ.1, δ.2.1, zi δ.2.2) := by
  obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp (mem_allIntDets (δ.1, δ.2.1, zi δ.2.2))
  exact ⟨⟨i, hi⟩, h⟩

/-- The base index of a detector. -/
noncomputable def idx (δ : Det D r m d) : Fin (s1NumInt D r m d) := choose (exists_idx δ)

theorem idx_spec (δ : Det D r m d) : (allIntDets D r m d)[(idx δ).val] = (δ.1, δ.2.1, zi δ.2.2) :=
  choose_spec (exists_idx δ)

theorem detOf_idx (δ : Det D r m d) : detOf (idx δ) = δ := by
  simp only [detOf, idx_spec, zf_zi]

theorem detOf_inj {i j : Fin (s1NumInt D r m d)} (h : detOf i = detOf j) : i = j := by
  simp only [detOf, Prod.mk.injEq] at h
  exact nodup_getElem_inj _ (nodup_allIntDets D r m d) i j (Prod.ext h.1 (Prod.ext h.2.1 (zf_inj h.2.2)))

theorem idx_detOf (i : Fin (s1NumInt D r m d)) : idx (detOf i) = i := detOf_inj (detOf_idx _)

/-- The base vertex with a given name. -/
noncomputable def base : Vtx D r m d → Fin (s1NumVerts D r m d)
  | .inl δ => ⟨(idx δ).val, by have := (idx δ).isLt; show _ < 2 * s1NumInt D r m d; omega⟩
  | .inr δ => ⟨(idx δ).val + s1NumInt D r m d, by have := (idx δ).isLt; show _ < 2 * s1NumInt D r m d; omega⟩

/-- The name of a base vertex. -/
noncomputable def name (w : Fin (s1NumVerts D r m d)) : Vtx D r m d :=
  if h : w.val < s1NumInt D r m d then .inl (detOf ⟨w.val, h⟩)
  else .inr (detOf ⟨w.val - s1NumInt D r m d, by have : w.val < 2 * s1NumInt D r m d := w.isLt; omega⟩)

theorem base_name (w : Fin (s1NumVerts D r m d)) : base (name w) = w := by
  unfold name
  split
  · simp only [base, idx_detOf]
  · simp only [base, idx_detOf]; exact Fin.ext (by simp only; omega)

theorem name_base (a : Vtx D r m d) : name (base a) = a := by
  cases a with
  | inl δ => simp [name, base, detOf_idx]
  | inr δ => simp [name, base, detOf_idx]

theorem bdry_base (a : Vtx D r m d) : s1Bdry D r m d (base a) = a.isRight := by
  cases a with
  | inl δ => have := (idx δ).isLt; simp only [s1Bdry, base, Sum.isRight]; exact decide_eq_false (by omega)
  | inr δ => simp only [s1Bdry, base, Sum.isRight]; exact decide_eq_true (by omega)

/-! ## Hyperedges -/

theorem eq_singleton {α : Type} {l : List α} (hl : l.Nodup) {v : α} (h : ∀ w, w ∈ l ↔ w = v) : l = [v] := by
  match l, hl with
  | [], _ => exact absurd ((h v).mpr rfl) (by simp)
  | [a], _ => rw [(h a).mp (by simp)]
  | a :: b :: t, hl =>
    have h1 := (h a).mp (by simp); have h2 := (h b).mp (by simp)
    rw [h1, h2] at hl; simp at hl

theorem mem_mechIntVerts (F : Faults r d layers) (a : S1TCNotLoc D r m d) (pat : XBit2)
    (h : ∀ t b i, s1SimDet layers (singleXF a pat) t b i = detector F (t, b, zf i)) (δ : Det D r m d) :
    base (.inl δ) ∈ mechIntVerts layers a pat ↔ detector F δ = true := by
  have hδ : detector F δ = s1SimDet layers (singleXF a pat) δ.1 δ.2.1 (zi δ.2.2) := by rw [h, zf_zi]
  unfold mechIntVerts
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, h1, h2⟩
    have : i = idx δ := Fin.ext (by have := congrArg Fin.val h2; exact this)
    subst this; rw [idx_spec] at h1; rw [hδ]; exact h1
  · intro h1; refine ⟨idx δ, ?_, rfl⟩
    rw [idx_spec]; rw [hδ] at h1; exact h1

/-- The base hyperedge of a mechanism with the detectors of `F` is the hyperedge of `F`. -/
theorem mem_mechVerts (F : Faults r d layers) (a : S1TCNotLoc D r m d) (pat : XBit2)
    (h : ∀ t b i, s1SimDet layers (singleXF a pat) t b i = detector F (t, b, zf i)) (v : Vtx D r m d) :
    base v ∈ mechVerts layers a pat ↔ F.hits v := by
  have hint := mem_mechIntVerts F a pat h
  have hlt : ∀ w ∈ mechIntVerts layers a pat, w.val < s1NumInt D r m d := by
    intro w hw; unfold mechIntVerts at hw; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact i.isLt
  have hname : ∀ w : Fin (s1NumVerts D r m d), w.val < s1NumInt D r m d → ∃ δ, w = base (.inl δ) := fun w hw =>
    ⟨detOf ⟨w.val, hw⟩, by have := base_name w; simp only [name, hw, dite_true] at this; exact this.symm⟩
  have hnd : (mechIntVerts layers a pat).Nodup := by
    unfold mechIntVerts
    exact nodup_map_inj _ _ ((List.nodup_finRange _).filter _) fun i j hij =>
      Fin.ext (by have := congrArg Fin.val hij; exact this)
  have hinj : ∀ δ δ' : Det D r m d, (base (.inl δ) : Fin (s1NumVerts D r m d)) = base (.inl δ') → δ = δ' :=
    fun δ δ' hh => Sum.inl.inj (by rw [← name_base (.inl δ), hh, name_base])
  cases v with
  | inl δ =>
    show _ ↔ detector F δ = true
    rw [← hint]
    unfold mechVerts
    split
    · rename_i w hw
      have h0 : base (.inl δ) ∈ mechIntVerts layers a pat ↔ base (.inl δ) = w := by rw [hw, List.mem_singleton]
      rw [h0]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨fun h1 => h1.resolve_right fun h2 => ?_, .inl⟩
      have := congrArg Fin.val h2; simp only [base] at this; have := (idx δ).isLt; omega
    · rfl
  | inr δ =>
    show _ ↔ ∀ δ', detector F δ' = true ↔ δ' = δ
    have hbig : ¬ (base (.inr δ) : Fin (s1NumVerts D r m d)).val < s1NumInt D r m d := by simp [base]
    unfold mechVerts
    split
    · rename_i w hw
      have hwlt := hlt w (by rw [hw]; simp)
      obtain ⟨ε, rfl⟩ := hname w hwlt
      have hε : ∀ δ', detector F δ' = true ↔ δ' = ε := fun δ' => by
        rw [← hint, hw, List.mem_singleton]; exact ⟨hinj _ _, fun h => by rw [h]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (h1 | h1)
        · exact absurd (h1 ▸ hwlt) hbig
        · have : idx δ = idx ε := Fin.ext (by have := congrArg Fin.val h1; simp only [base] at this; omega)
          have : δ = ε := by rw [← detOf_idx δ, this, detOf_idx]
          subst this; exact hε
      · intro h1
        have : δ = ε := (hε δ).mp ((h1 δ).mpr rfl)
        subst this; exact .inr rfl
    · rename_i hne
      constructor
      · intro h1; exact absurd (hlt _ h1) hbig
      · intro h1
        refine absurd (eq_singleton hnd (v := base (.inl δ)) fun w => ?_) (hne _)
        constructor
        · intro hw
          obtain ⟨ε, rfl⟩ := hname w (hlt w hw)
          rw [(h1 ε).mp ((hint ε).mp hw)]
        · rintro rfl; exact (hint δ).mpr ((h1 δ).mpr rfl)

/-- The location and the pattern of a base hyperedge. -/
def mechOf (layers : Fin D → TransversalMatching m) (e : Fin (allElemMechs (r := r) (d := d) layers).length) :
    S1TCNotLoc D r m d × XBit2 :=
  ((allS1Locs D r m d).get ((allElemMechs (r := r) (d := d) layers).get e).1, ((allElemMechs (r := r) (d := d) layers).get e).2)

theorem mechOf_detectable (e : Fin (allElemMechs (r := r) (d := d) layers).length) :
    ∃ t b i, s1SimDet layers (singleXF (mechOf layers e).1 (mechOf layers e).2) t b i = true := by
  have hm := List.get_mem (allElemMechs (r := r) (d := d) layers) e
  revert hm
  simp only [mechOf]
  generalize (allElemMechs (r := r) (d := d) layers).get e = mp
  intro hm
  unfold allElemMechs at hm
  obtain ⟨vi, _, h⟩ := List.any_eq_true.mp (List.mem_filter.mp hm).2
  exact ⟨((allIntDets D r m d)[vi.val]).1, ((allIntDets D r m d)[vi.val]).2.1, ((allIntDets D r m d)[vi.val]).2.2, h⟩

theorem exists_mech (a : S1TCNotLoc D r m d) (pat : XBit2) (hp : pat ≠ (false, false))
    (h : ∃ t b i, s1SimDet layers (singleXF a pat) t b i = true) : ∃ e, mechOf layers e = (a, pat) := by
  obtain ⟨li, hli, rfl⟩ := List.mem_iff_getElem.mp (mem_allS1Locs a)
  have hm : ((⟨li, hli⟩ : Fin (allS1Locs D r m d).length), pat) ∈ allElemMechs (r := r) (d := d) layers := by
    unfold allElemMechs
    rw [List.mem_filter]
    constructor
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      refine ⟨_, pat, ?_, rfl⟩
      obtain ⟨p, q⟩ := pat
      cases p <;> cases q <;> simp_all [nonTrivXPatterns]
    · obtain ⟨t, b, i, h⟩ := h
      obtain ⟨vi, hvi, hv⟩ := List.mem_iff_getElem.mp (mem_allIntDets (t, b, i))
      rw [List.any_eq_true]
      refine ⟨⟨vi, hvi⟩, List.mem_finRange _, ?_⟩
      simp only [hv]; exact h
  obtain ⟨e, he, h1⟩ := List.mem_iff_getElem.mp hm
  exact ⟨⟨e, he⟩, by simp only [mechOf, List.get_eq_getElem, h1]⟩

variable (hD : 1 ≤ D) (hr : 1 ≤ r) (hd : 3 ≤ d) (hodd : d % 2 = 1)

include hodd in
/-- Every detectable single fault of the S1 circuit is a base hyperedge with the same logical effect. -/
theorem edge_of_fault (F : Faults r d layers) (hs : F.Single) (h : F.Detectable) :
    ∃ e, (∀ v, base v ∈ (s1Hypergraph hD hr layers).verts e ↔ F.hits v) ∧
      ∀ j, mechLogZ layers e j ⟨0, by omega⟩ = logicalZ F hd j := by
  have hDr : 0 < D * r := Nat.mul_pos hD hr
  obtain ⟨a, ha, hne⟩ := single_toBase hodd hDr hs h
  have hdet : ∀ t b i, s1SimDet layers (singleXF a (baseX F a)) t b i = detector F (t, b, zf i) := fun t b i => by
    rw [← ha]; exact detector_agree hodd hDr F t b i
  obtain ⟨⟨t, b, f⟩, hδ⟩ := h
  obtain ⟨e, he⟩ := exists_mech (layers := layers) a (baseX F a) hne ⟨t, b, zi f, by rw [hdet, zf_zi]; exact hδ⟩
  refine ⟨e, fun v => ?_, fun j => ?_⟩
  · have := mem_mechVerts F a (baseX F a) hdet v
    rw [← this]
    show base v ∈ mechVerts layers (mechOf layers e).1 (mechOf layers e).2 ↔ _
    rw [he]
  · show s1SimLogZ layers (singleXF (mechOf layers e).1 (mechOf layers e).2) j _ = _
    rw [he, ← ha]; exact logicalZ_agree hodd hd F j

/-- The S1 fault of a base hyperedge. -/
noncomputable def faultOf (layers : Fin D → TransversalMatching m)
    (e : Fin (allElemMechs (r := r) (d := d) layers).length) : Faults r d layers :=
  ofBase layers (singleXF (mechOf layers e).1 (mechOf layers e).2)

include hodd in
/-- Every base hyperedge comes from a detectable single fault of the S1 circuit. -/
theorem fault_of_edge (e : Fin (allElemMechs (r := r) (d := d) layers).length) :
    (faultOf layers e).Single ∧ (faultOf layers e).Detectable ∧
      ∀ v, base v ∈ (s1Hypergraph hD hr layers).verts e ↔ (faultOf layers e).hits v := by
  have hDr : 0 < D * r := Nat.mul_pos hD hr
  have hdet := detector_ofBase (layers := layers) hodd hDr (singleXF (mechOf layers e).1 (mechOf layers e).2)
  have h : (faultOf layers e).Detectable := by
    obtain ⟨t, b, i, h⟩ := mechOf_detectable e
    exact ⟨(t, b, zf i), (hdet t b i).trans h⟩
  exact ⟨single_ofBase hodd hDr _ _ h, h, mem_mechVerts _ _ _ fun t b i => (hdet t b i).symm⟩

/-! ## The observed syndrome -/

theorem errEdge_iff (cfg : S1TCNotLoc D r m d → Pauli2) (e) :
    s1ErrEdge layers cfg e = true ↔ (cfg (mechOf layers e).1).xBits = (mechOf layers e).2 := by
  simp only [s1ErrEdge, mechOf, List.get_eq_getElem, beq_iff_eq]

theorem mechOf_pat_ne (e : Fin (allElemMechs (r := r) (d := d) layers).length) : (mechOf layers e).2 ≠ (false, false) := by
  intro h
  obtain ⟨t, b, i, h1⟩ := mechOf_detectable e
  have : singleXF (mechOf layers e).1 (mechOf layers e).2 = zeroXF := by
    funext l; simp only [singleXF, zeroXF, h]; split <;> rfl
  rw [this, s1SimDet_zero] at h1; cases h1

/-- The syndrome of the hyperedges selected by a fault configuration is the vector of its detector values. -/
theorem errEdge_det (cfg : S1TCNotLoc D r m d → Pauli2) (t b i) :
    xorFin (fun e => s1ErrEdge layers cfg e && s1SimDet layers (singleXF (mechOf layers e).1 (mechOf layers e).2) t b i) =
      s1SimDet layers (fun l => (cfg l).xBits) t b i := by
  rw [(s1Sim_linear_decomp layers (fun l => (cfg l).xBits)).1 t b i,
    xorFin_group (fun e : Fin (allElemMechs (r := r) (d := d) layers).length =>
      ((allElemMechs (r := r) (d := d) layers)[e.val]).1)]
  congr 1; funext li
  let a := (allS1Locs D r m d)[li.val]
  have hloc : ∀ e : Fin (allElemMechs (r := r) (d := d) layers).length,
      ((allElemMechs (r := r) (d := d) layers)[e.val]).1 = li ↔ (mechOf layers e).1 = a := fun e =>
    ⟨fun h => by simp only [mechOf, List.get_eq_getElem, h, a], fun h => nodup_getElem_inj _ (nodup_allS1Locs D r m d) _ _ h⟩
  by_cases hex : ∃ e, mechOf layers e = (a, (cfg a).xBits)
  · obtain ⟨e₀, he₀⟩ := hex
    rw [xorFin_unique _ e₀]
    · have h1 : ((allElemMechs (r := r) (d := d) layers)[e₀.val]).1 = li := (hloc e₀).mpr (by rw [he₀])
      have h2 : s1ErrEdge layers cfg e₀ = true := (errEdge_iff cfg e₀).mpr (by rw [he₀])
      simp only [h1, h2, beq_self_eq_true, ite_true, Bool.true_and, he₀]; rfl
    · intro e hne
      by_cases h1 : ((allElemMechs (r := r) (d := d) layers)[e.val]).1 = li
      · have h2 : s1ErrEdge layers cfg e = false := by
          rw [Bool.eq_false_iff]; intro h2
          have h3 := (errEdge_iff cfg e).mp h2
          rw [(hloc e).mp h1] at h3
          refine hne (nodup_getElem_inj _ (nodup_allElemMechs (r := r) (d := d) layers) e e₀ (Prod.ext ?_ ?_))
          · rw [h1]; exact ((hloc e₀).mpr (by rw [he₀])).symm
          · show (mechOf layers e).2 = (mechOf layers e₀).2; rw [he₀, ← h3]
        simp [h2]
      · simp [beq_false_of_ne h1]
  · rw [xorFin_zero]
    · symm
      show s1SimDet layers (singleXF a (cfg a).xBits) t b i = false
      by_cases hp : (cfg a).xBits = (false, false)
      · have : singleXF a (cfg a).xBits = zeroXF := by
          funext l; simp only [singleXF, zeroXF, hp]; split <;> rfl
        rw [this, s1SimDet_zero]
      · rw [Bool.eq_false_iff]; intro h
        exact hex (exists_mech a _ hp ⟨t, b, i, h⟩)
    · intro e
      by_cases h1 : ((allElemMechs (r := r) (d := d) layers)[e.val]).1 = li
      · have h2 : s1ErrEdge layers cfg e = false := by
          rw [Bool.eq_false_iff]; intro h2
          have h3 := (errEdge_iff cfg e).mp h2
          rw [(hloc e).mp h1] at h3
          exact hex ⟨e, Prod.ext ((hloc e).mp h1) h3.symm⟩
        simp [h2]
      · simp [beq_false_of_ne h1]

include hodd in
/-- The base syndrome of `toBase F` is the observed syndrome of `F`. -/
theorem syndrome_agree (F : Faults r d layers) (v : Vtx D r m d) :
    syndrome (s1Hypergraph hD hr layers) (s1Bdry D r m d) (s1ErrEdge layers (toBase F)) (base v) =
      match v with
      | .inl δ => detector F δ
      | .inr _ => false := by
  have hDr : 0 < D * r := Nat.mul_pos hD hr
  unfold syndrome
  rw [bdry_base]
  cases v with
  | inr δ => rfl
  | inl δ =>
    obtain ⟨t, b, f⟩ := δ
    have h1 := (errEdge_det (layers := layers) (toBase F) t b (zi f)).trans (detector_agree hodd hDr F t b (zi f))
    rw [zf_zi] at h1
    simp only [Sum.isRight, Bool.false_eq_true, ite_false]
    rw [← h1]
    show xorFin _ = _
    congr 1; funext e; congr 1
    apply Bool.eq_iff_iff.mpr
    rw [(s1Hypergraph hD hr layers).memE_iff, (fault_of_edge hD hr hodd e).2.2]
    show detector (faultOf layers e) (t, b, f) = true ↔ _
    rw [← detector_ofBase (layers := layers) hodd hDr, zf_zi]; rfl

/-! ## Every detector hypergraph is a relabelling of the base hypergraph -/

section Presentation

variable {n E : Nat} {H : FinHypergraph n E} {vtx : Fin n → Vtx D r m d} {mech : Fin E → Faults r d layers}

theorem hits_congr {F F' : Faults r d layers} (h : ∀ δ, detector F δ = detector F' δ) (v : Vtx D r m d) :
    F.hits v ↔ F'.hits v := by
  cases v <;> simp only [Faults.hits, h]

theorem same_edge (hH : IsDetectorHypergraph layers H vtx mech) {e : Fin E}
    {e' : Fin (allElemMechs (r := r) (d := d) layers).length}
    (h : ∀ v, base v ∈ (s1Hypergraph hD hr layers).verts e' ↔ (mech e).hits v) :
    Same H (s1Hypergraph hD hr layers) (fun v => base (vtx v)) e e' :=
  fun v => (hH.mem_verts e v).trans (h (vtx v)).symm

/-- The vertex of `H` with the name of a base vertex. -/
noncomputable def back (hH : IsDetectorHypergraph layers H vtx mech) (w : Fin (s1NumVerts D r m d)) : Fin n :=
  choose (hH.vtx_surj (name w))

include hd hodd in
theorem relabel (hH : IsDetectorHypergraph layers H vtx mech) :
    Relabel H (s1Hypergraph hD hr layers) (fun v => base (vtx v)) (back hH) where
  left v := hH.vtx_inj _ _ ((choose_spec (hH.vtx_surj (name (base (vtx v))))).trans (name_base _))
  right w := by
    show base (vtx (back hH w)) = w
    rw [show vtx (back hH w) = name w from choose_spec (hH.vtx_surj (name w)), base_name]
  h12 e := by
    obtain ⟨e', h, _⟩ := edge_of_fault hD hr hd hodd (mech e) (hH.mech_single e) (hH.mech_detectable e)
    exact ⟨e', same_edge hD hr hH h⟩
  h21 e' := by
    obtain ⟨h1, h2, h3⟩ := fault_of_edge hD hr hodd e'
    obtain ⟨e, he⟩ := hH.complete _ h1 h2
    exact ⟨e, same_edge hD hr hH fun v => (h3 v).trans (hits_congr he v).symm⟩

theorem bdry_agree (v : Fin n) : bdry vtx v = s1Bdry D r m d (base (vtx v)) := (bdry_base _).symm

include hodd in
theorem observed_agree (F : Faults r d layers) (v : Fin n) : observed vtx F v =
    syndrome (s1Hypergraph hD hr layers) (s1Bdry D r m d) (s1ErrEdge layers (toBase F)) (base (vtx v)) :=
  (syndrome_agree hD hr hodd F (vtx v)).symm

include hD hr hd hodd in
/-- **HUF halts** on every detector hypergraph of the S1 circuit and every fault pattern: after `2 * E` rounds
    all clusters are valid. -/
theorem s1_huf_halts (hH : IsDetectorHypergraph layers H vtx mech) (F : Faults r d layers) (v : Fin n) :
    IsValidCluster H (bdry vtx) (observed vtx F) (hufC H (bdry vtx) (observed vtx F) (2 * E) v) := by
  have R := (relabel hD hr hd hodd hH).symm
  have hf := fun e' => choose_spec (R.h12 e')
  have h : observed vtx F =
      syndrome H (bdry vtx) (push (fun e' => choose (R.h12 e')) (s1ErrEdge layers (toBase F))) := by
    funext v
    have h1 := syndrome_push hf (B := s1Bdry D r m d) (B' := bdry vtx)
      (fun w => by rw [bdry_agree, R.left]) (s1ErrEdge layers (toBase F)) (base (vtx v))
    rw [R.right v] at h1
    rw [h1]; exact observed_agree hD hr hodd F v
  rw [h]; exact huf_halts H (bdry vtx) _ v

/-- Whenever HUF has halted, local solutions exist, so there is an output. -/
theorem exists_output {F : Faults r d layers} {T : Nat}
    (h : ∀ v, IsValidCluster H (bdry vtx) (observed vtx F) (hufC H (bdry vtx) (observed vtx F) T v)) :
    ∃ M, IsHUFOutput H vtx F T M := by
  let C := hufC H (bdry vtx) (observed vtx F) T
  let G := hufF H (bdry vtx) (observed vtx F) T
  let sol := fun v => choose (h v)
  have hin : ∀ v e, sol v e = true → H.containedIn (C v) e = true := fun v => (choose_spec (h v)).1
  have hsol : ∀ v w, C v w = true → bdry vtx w = false → syndrome H (bdry vtx) (sol v) w = observed vtx F w :=
    fun v => (choose_spec (h v)).2
  let M : Fin E → Bool := fun e => decide (∃ v, isClusterRep H G v = true ∧ sol v e = true)
  have hM : ∀ v e, isClusterRep H G v = true → (M e && H.containedIn (C v) e) = sol v e := by
    intro v e hv
    apply Bool.eq_iff_iff.mpr
    simp only [M, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨u, hu, hs⟩, hc⟩
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (H.verts_nonempty e)
      have h1 := (H.containedIn_iff _ e).mp (hin u e hs) w hw
      have h2 := (H.containedIn_iff _ e).mp hc w hw
      have h3 : clusterOf H G u = clusterOf H G v :=
        (clusterOf_eq_of_mem H G h1).trans (clusterOf_eq_of_mem H G h2).symm
      rwa [← clusterRep_unique H G hu hv h3]
    · exact fun hs => ⟨⟨v, hv, hs⟩, hin v e hs⟩
  refine ⟨M, h, fun e he => ?_, fun v w hw hb => ?_⟩
  · obtain ⟨v, _, hs⟩ := decide_eq_true_eq.mp he
    exact ⟨v, hin v e hs⟩
  · obtain ⟨u, hu, hC⟩ := exists_unique_clusterRep H G v
    have hC' : hufC H (bdry vtx) (observed vtx F) T v = C u := hC.symm
    rw [hC'] at hw ⊢
    rw [show (fun e => M e && H.containedIn (C u) e) = sol u from funext fun e => hM u e hu]
    exact hsol u w hw hb

/-- An output of HUF solves the global syndrome equation. -/
theorem output_syndrome {F : Faults r d layers} {T : Nat} {M : Fin E → Bool} (h : IsHUFOutput H vtx F T M) {v : Fin n}
    (hv : bdry vtx v = false) : syndrome H (bdry vtx) M v = observed vtx F v := by
  rw [← h.solves v v (clusterOf_self _ _ _) hv]
  unfold syndrome
  rw [hv]
  simp only [Bool.false_eq_true, ite_false]
  congr 1
  apply List.map_congr_left
  intro e _
  by_cases h1 : M e = true ∧ H.memE v e = true
  · obtain ⟨u, hu⟩ := h.inside e h1.1
    have h2 := (H.containedIn_iff _ e).mp hu v ((H.memE_iff v e).mp h1.2)
    have h3 : hufC H (bdry vtx) (observed vtx F) T u = hufC H (bdry vtx) (observed vtx F) T v := clusterOf_eq_of_mem H _ h2
    rw [← h3, hu, Bool.and_true]
  · cases h4 : M e <;> cases h5 : H.memE v e <;> simp_all

/-- The base hyperedge of a hyperedge of `H`. -/
noncomputable def toEdge (hH : IsDetectorHypergraph layers H vtx mech) (e : Fin E) :
    Fin (allElemMechs (r := r) (d := d) layers).length :=
  choose (edge_of_fault hD hr hd hodd (mech e) (hH.mech_single e) (hH.mech_detectable e))

theorem toEdge_spec (hH : IsDetectorHypergraph layers H vtx mech) (e : Fin E) :
    Same H (s1Hypergraph hD hr layers) (fun v => base (vtx v)) e (toEdge hD hr hd hodd hH e) ∧
      ∀ j, mechLogZ layers (toEdge hD hr hd hodd hH e) j ⟨0, by omega⟩ = logicalZ (mech e) hd j :=
  have h := choose_spec (edge_of_fault hD hr hd hodd (mech e) (hH.mech_single e) (hH.mech_detectable e))
  ⟨same_edge hD hr hH h.1, h.2⟩

/-- An output of HUF on `H` becomes a valid solution of the base problem. -/
theorem output_valid (hH : IsDetectorHypergraph layers H vtx mech) {F : Faults r d layers} {T : Nat} {M : Fin E → Bool}
    (h : IsHUFOutput H vtx F T M) :
    isValidHUFSolution hD hr layers (toBase F) (push (toEdge hD hr hd hodd hH) M) := by
  have R := relabel hD hr hd hodd hH
  have hB := bdry_agree (vtx := vtx)
  have hσ := observed_agree (vtx := vtx) hD hr hodd F
  have hf := fun e => (toEdge_spec hD hr hd hodd hH e).1
  have hC := hufC_same R hB hσ T
  have hhalt : hufC (s1Hypergraph hD hr layers) (s1Bdry D r m d)
      (syndrome (s1Hypergraph hD hr layers) (s1Bdry D r m d) (s1ErrEdge layers (toBase F))) T = _ :=
    hufC_halted (fun w => by
      have h1 := (valid_iff_same R hB hσ (hC (back hH w))).mp (h.halted _)
      rwa [R.right w] at h1) (huf_halts (s1Hypergraph hD hr layers) (s1Bdry D r m d) (s1ErrEdge layers (toBase F)))
  constructor
  · intro e' he'
    obtain ⟨e, rfl, he⟩ := push_true he'
    obtain ⟨v, hv⟩ := h.inside e he
    refine ⟨base (vtx v), ?_⟩
    rw [containedIn_same R (hf e) _ _ (hC v), hhalt] at hv
    exact hv
  · intro w hw
    have h1 := syndrome_push hf hB M (back hH w)
    have h2 := output_syndrome h (v := back hH w) (by rw [hB, R.right w]; exact hw)
    rw [hσ] at h2
    rw [R.right w] at h1 h2
    exact h1.trans h2

/-- Logical failure on `H` is logical failure in the base problem. -/
theorem failure_agree (hH : IsDetectorHypergraph layers H vtx mech) (F : Faults r d layers) (M : Fin E → Bool) (j : Fin m) :
    LogicalFailure hd mech F M j ↔ hufLogicalFailure hd layers (toBase F) (push (toEdge hD hr hd hodd hH) M) j := by
  have h1 : edgeSetLogZ layers (push (toEdge hD hr hd hodd hH) M) j ⟨0, by omega⟩ =
      xorFin fun e => M e && logicalZ (mech e) hd j :=
    (xorFin_push M _).trans (by simp only [(toEdge_spec hD hr hd hodd hH _).2])
  unfold LogicalFailure hufLogicalFailure
  rw [h1, ← logicalZ_agree hodd hd F j]; exact Iff.rfl

end Presentation

/-! ## Nonvacuity -/

/-- The base hypergraph with the S1 faults is a detector hypergraph of the S1 circuit. -/
theorem isDetectorHypergraph_base (hD : 1 ≤ D) (hr : 1 ≤ r) (hd : 3 ≤ d) (hodd : d % 2 = 1) :
    IsDetectorHypergraph layers (s1Hypergraph (r := r) (d := d) hD hr layers) name (faultOf layers) where
  vtx_inj v w h := by rw [← base_name v, h, base_name]
  vtx_surj a := ⟨base a, name_base a⟩
  mech_single e := (fault_of_edge hD hr hodd e).1
  mech_detectable e := (fault_of_edge hD hr hodd e).2.1
  mem_verts e v := by
    have h := (fault_of_edge hD hr hodd e).2.2 (name v)
    rwa [base_name] at h
  complete F hs h := by
    obtain ⟨e, h1, _⟩ := edge_of_fault hD hr hd hodd F hs h
    refine ⟨e, fun δ => bool_eq_of_iff ?_⟩
    exact ((fault_of_edge hD hr hodd e).2.2 (.inl δ)).symm.trans (h1 (.inl δ))

theorem frame_zero {F : Faults r d layers} (h : ∀ τ v, F.flips τ v → τ = .readout) : ∀ n, frame F n = fun _ => false := by
  have hstep : ∀ τ : Time D r, τ ≠ .readout → step F (fun _ => false) τ = fun _ => false := by
    intro τ hτ; funext v
    unfold step
    rw [decide_eq_false (fun h' => hτ (h τ v h')), decide_eq_false (fun ⟨_, _, h'⟩ => Bool.false_ne_true h')]
    simp
  intro n
  induction n with
  | zero => exact hstep .init (by simp)
  | succ n ih =>
    simp only [frame]
    split
    · rw [ih]
      have hall : ∀ l : List (Time D r), (∀ τ ∈ l, τ ≠ .readout) → l.foldl (step F) (fun _ => false) = fun _ => false := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons τ l ih' =>
          intro hl
          rw [List.foldl_cons, hstep τ (hl τ (by simp))]
          exact ih' fun σ hσ => hl σ (by simp [hσ])
      apply hall
      intro τ hτ
      unfold roundSteps at hτ
      rcases List.mem_append.mp hτ with h1 | h1
      · split at h1
        · rw [List.mem_singleton.mp h1]; simp
        · cases h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · exact ih

/-- An `X` before the final readout of a data qubit in the column `x = 0` is detectable and flips `Z_{L,j}`. -/
theorem readout_fault (hD : 1 ≤ D) (hr : 1 ≤ r) (hd : 3 ≤ d) (hodd : d % 2 = 1) (j : Fin m) :
    ∃ F : Faults r d layers, F.Single ∧ F.Detectable ∧ logicalZ F hd j = true := by
  have hDr : 0 < D * r := Nat.mul_pos hD hr
  let a : S1TCNotLoc D r m d := .dataReadout j (⟨0, by omega⟩, ⟨0, by omega⟩)
  let x := singleXF a (true, false)
  have hflip : ∀ τ v, (ofBase layers x).flips τ v → τ = .readout := by
    have key : ∀ ℓ : Loc r d layers, (ofBase layers x).At ℓ → ℓ.own.1 = .readout := by
      intro ℓ hℓ
      obtain ⟨b, h1, h2⟩ := fault_ofBase hℓ
      by_cases hb : b = a
      · rw [← h1, hb]; rfl
      · exact absurd (by simp [x, singleXF, beq_false_of_ne hb]) h2
    rintro τ v (⟨h, h1⟩ | ⟨w, h, h1⟩ | ⟨u, h, h1⟩)
    · exact key (.one τ v h) fun h2 => by rw [h2] at h1; cases h1
    · exact key (.two τ v w h) fun h2 => by rw [h2] at h1; cases h1
    · exact key (.two τ u v h) fun h2 => by rw [h2] at h1; cases h1
  have hlog : logicalZ (ofBase layers x) hd j = true := by
    unfold logicalZ readout
    have h1 : ∀ y : Fin d, step (ofBase layers x) (frame (ofBase layers x) (D * r)) .readout (j, .data ⟨0, by omega⟩ y) =
        (x (.dataReadout j (⟨0, by omega⟩, y))).1 := by
      intro y
      rw [step_alone _ _ (fun _ => ⟨id, id⟩) id, frame_zero hflip, Bool.false_xor]
      exact oneAt_ofBase (fun _ => ⟨id, id⟩)
    simp only [h1]
    rw [xorFin_unique _ ⟨0, by omega⟩]
    · simp [x, a, singleXF]
    · intro y hy; simp [x, a, singleXF, hy]
  have hdet : (ofBase layers x).Detectable := by
    apply Classical.byContradiction
    intro hno
    have h1 : ∀ t b i, s1SimDet layers x t b i = false := fun t b i => by
      rw [← detector_ofBase (layers := layers) hodd hDr]
      exact Bool.eq_false_iff.mpr fun h => hno ⟨_, h⟩
    have h2 := single_zero_det_implies_zero_logZ hD hr hd hodd layers a _ h1 j ⟨0, by omega⟩
    rw [← logicalZ_agree hodd hd, (equiv_ofBase x).logZ] at hlog
    exact Bool.false_ne_true (h2.symm.trans hlog)
  exact ⟨_, single_ofBase hodd hDr a _ hdet, hdet, hlog⟩

end PaperS1
