import HUFTransversalCNOT.FieldProb
import HUFTransversalCNOT.Hypergraph
import HUFTransversalCNOT.HUFCharging
import HUFTransversalCNOT.TannerPeierls
import HUFTransversalCNOT.S1TransversalCNOT

namespace HUFTransversalCNOT

set_option maxHeartbeats 800000
attribute [local irreducible] allElemMechs allS1Locs allIntDets isDataIdleStep s1CircuitState s1RoundStep s1CNOTLayer mechVerts

/-! ## Section 4b: S1 CSS Z-Detector Hypergraph, Universal Degree/Weight Bounds, and Circuit Fault Map -/

/-- General counting lemma: if `key` injects `{a ∈ l | p a = true}` into `cand`, then
    `(l.filter p).length ≤ cand.length`. -/
theorem length_filter_le_of_inj {α β : Type} [DecidableEq β] (l : List α) (p : α → Bool)
    (cand : List β) (key : α → β) (hl : l.Nodup)
    (hmem : ∀ a ∈ l, p a = true → key a ∈ cand)
    (hinj : ∀ a1 ∈ l, ∀ a2 ∈ l, p a1 = true → p a2 = true → key a1 = key a2 → a1 = a2) :
    (l.filter p).length ≤ cand.length := by
  have hnd : ((l.filter p).map key).Nodup := by
    have hfp : (l.filter p).Nodup := hl.filter p
    have hgen : ∀ (xs : List α), xs.Nodup → (∀ x ∈ xs, x ∈ l ∧ p x = true) → (xs.map key).Nodup := by
      intro xs hxs hsub
      induction xs with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hxs
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hxs.2 (fun x hx => hsub x (by simp [hx]))⟩
        intro hm; rcases List.mem_map.mp hm with ⟨a2, ha2, heq⟩
        have h1 := hsub a (by simp)
        have h2 := hsub a2 (by simp [ha2])
        exact hxs.1 ((hinj a2 h2.1 a h1.1 h2.2 h1.2 heq) ▸ ha2)
    exact hgen (l.filter p) hfp (fun x hx => List.mem_filter.mp hx)
  have hsub : ∀ b ∈ (l.filter p).map key, b ∈ cand := by
    intro b hb; rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    have h1 := List.mem_filter.mp ha
    exact hmem a h1.1 h1.2
  have hle := length_subset_le ((l.filter p).map key) cand hnd hsub
  simpa [List.length_map] using hle

/-- Helper: `allZFaces d` is `Nodup`. -/
theorem nodup_allZFaces (d : Nat) : (allZFaces d).Nodup := by
  unfold allZFaces
  have hnd_bulk : ((List.range (d - 1)).flatMap (fun x =>
      (List.range (d - 1)).filterMap (fun y =>
        if (x + y) % 2 == 0 then some (ZFaceCoord.mk (d := d) (2 * x + 1) (2 * y + 2)) else none))).Nodup := by
    have hgen : ∀ (xs : List Nat), xs.Nodup →
        (xs.flatMap (fun x => (List.range (d - 1)).filterMap (fun y =>
          if (x + y) % 2 == 0 then some (ZFaceCoord.mk (d := d) (2 * x + 1) (2 * y + 2)) else none))).Nodup := by
      intro xs hxs; induction xs with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hxs
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hxs.2, ?_⟩
        · have hinj : ∀ (ys : List Nat), ys.Nodup →
              (ys.filterMap (fun y => if (a + y) % 2 == 0 then some (ZFaceCoord.mk (d := d) (2 * a + 1) (2 * y + 2)) else none)).Nodup := by
            intro ys hys; induction ys with
            | nil => simp
            | cons y yt ihy =>
              rw [List.nodup_cons] at hys; simp only [List.filterMap_cons]
              split
              · exact ihy hys.2
              · rename_i f heqf; rw [List.nodup_cons]; refine ⟨?_, ihy hys.2⟩
                intro hmem; rw [List.mem_filterMap] at hmem; obtain ⟨y', hy', hif⟩ := hmem
                split at heqf
                · simp only [Option.some.injEq] at heqf; subst heqf
                  split at hif
                  · simp only [Option.some.injEq, ZFaceCoord.mk.injEq] at hif
                    exact hys.1 ((by omega : y' = y) ▸ hy')
                  · cases hif
                · cases heqf
          exact hinj _ List.nodup_range
        · intro f hf1 f2 hf2 heq; subst heq
          rw [List.mem_filterMap] at hf1; rw [List.mem_flatMap] at hf2
          obtain ⟨y1, _, h1⟩ := hf1; obtain ⟨x2, hx2, hf2'⟩ := hf2
          rw [List.mem_filterMap] at hf2'; obtain ⟨y2, _, h2⟩ := hf2'
          split at h1
          · simp at h1; split at h2
            · simp at h2; subst h1; simp only [ZFaceCoord.mk.injEq] at h2
              exact hxs.1 ((by omega : x2 = a) ▸ hx2)
            · cases h2
          · cases h1
    exact hgen _ List.nodup_range
  have hnd_bot : ((List.range ((d - 1) / 2)).map (fun i => ZFaceCoord.mk (d := d) (4 * i + 3) 0)).Nodup :=
    nodup_map_inj _ _ List.nodup_range (fun _ _ h => by simp only [ZFaceCoord.mk.injEq] at h; omega)
  have hnd_top : ((List.range ((d - 1) / 2)).map (fun i => ZFaceCoord.mk (d := d) (4 * i + 1) (2 * d))).Nodup :=
    nodup_map_inj _ _ List.nodup_range (fun _ _ h => by simp only [ZFaceCoord.mk.injEq] at h; omega)
  rw [List.nodup_append]; refine ⟨?_, hnd_top, ?_⟩
  · rw [List.nodup_append]; refine ⟨hnd_bulk, hnd_bot, ?_⟩
    intro f hf1 f2 hf2 heq; subst heq
    rw [List.mem_flatMap] at hf1; obtain ⟨x, _, hf1'⟩ := hf1
    rw [List.mem_filterMap] at hf1'; obtain ⟨y, _, h1⟩ := hf1'
    rw [List.mem_map] at hf2; obtain ⟨i, _, h2⟩ := hf2
    split at h1
    · simp at h1; subst h1; simp only [ZFaceCoord.mk.injEq] at h2; omega
    · cases h1
  · intro f hf1 f2 hf2 heq; subst heq
    rw [List.mem_map] at hf2; obtain ⟨i, _, h2⟩ := hf2
    rw [List.mem_append] at hf1
    rcases hf1 with hf1a | hf1b
    · rw [List.mem_flatMap] at hf1a; obtain ⟨x, _, hf1'⟩ := hf1a
      rw [List.mem_filterMap] at hf1'; obtain ⟨y, hy, h1⟩ := hf1'
      rw [List.mem_range] at hy
      split at h1
      · simp at h1; subst h1; simp only [ZFaceCoord.mk.injEq] at h2; omega
      · cases h1
    · rw [List.mem_map] at hf1b; obtain ⟨j, _, h1⟩ := hf1b
      subst h1; simp only [ZFaceCoord.mk.injEq] at h2; omega

/-- Helper: `allXFaces d` is `Nodup`. -/
theorem nodup_allXFaces (d : Nat) : (allXFaces d).Nodup := by
  unfold allXFaces
  have hnd_bulk : ((List.range (d - 1)).flatMap (fun x =>
      (List.range (d - 1)).filterMap (fun y =>
        if (x + y) % 2 == 1 then some (XFaceCoord.mk (d := d) (2 * x + 2) (2 * y + 2)) else none))).Nodup := by
    have hgen : ∀ (xs : List Nat), xs.Nodup →
        (xs.flatMap (fun x => (List.range (d - 1)).filterMap (fun y =>
          if (x + y) % 2 == 1 then some (XFaceCoord.mk (d := d) (2 * x + 2) (2 * y + 2)) else none))).Nodup := by
      intro xs hxs; induction xs with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hxs
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hxs.2, ?_⟩
        · have hinj : ∀ (ys : List Nat), ys.Nodup →
              (ys.filterMap (fun y => if (a + y) % 2 == 1 then some (XFaceCoord.mk (d := d) (2 * a + 2) (2 * y + 2)) else none)).Nodup := by
            intro ys hys; induction ys with
            | nil => simp
            | cons y yt ihy =>
              rw [List.nodup_cons] at hys; simp only [List.filterMap_cons]
              split
              · exact ihy hys.2
              · rename_i f heqf; rw [List.nodup_cons]; refine ⟨?_, ihy hys.2⟩
                intro hmem; rw [List.mem_filterMap] at hmem; obtain ⟨y', hy', hif⟩ := hmem
                split at heqf
                · simp only [Option.some.injEq] at heqf; subst heqf
                  split at hif
                  · simp only [Option.some.injEq, XFaceCoord.mk.injEq] at hif
                    exact hys.1 ((by omega : y' = y) ▸ hy')
                  · cases hif
                · cases heqf
          exact hinj _ List.nodup_range
        · intro f hf1 f2 hf2 heq; subst heq
          rw [List.mem_filterMap] at hf1; rw [List.mem_flatMap] at hf2
          obtain ⟨y1, _, h1⟩ := hf1; obtain ⟨x2, hx2, hf2'⟩ := hf2
          rw [List.mem_filterMap] at hf2'; obtain ⟨y2, _, h2⟩ := hf2'
          split at h1
          · simp at h1; split at h2
            · simp at h2; subst h1; simp only [XFaceCoord.mk.injEq] at h2
              exact hxs.1 ((by omega : x2 = a) ▸ hx2)
            · cases h2
          · cases h1
    exact hgen _ List.nodup_range
  have hnd_left : ((List.range ((d - 1) / 2)).map (fun i => XFaceCoord.mk (d := d) 0 (4 * i + 2))).Nodup :=
    nodup_map_inj _ _ List.nodup_range (fun _ _ h => by simp only [XFaceCoord.mk.injEq] at h; omega)
  have hnd_right : ((List.range ((d - 1) / 2)).map (fun i => XFaceCoord.mk (d := d) (2 * d) (4 * i + 4))).Nodup :=
    nodup_map_inj _ _ List.nodup_range (fun _ _ h => by simp only [XFaceCoord.mk.injEq] at h; omega)
  rw [List.nodup_append]; refine ⟨?_, hnd_right, ?_⟩
  · rw [List.nodup_append]; refine ⟨hnd_bulk, hnd_left, ?_⟩
    intro f hf1 f2 hf2 heq; subst heq
    rw [List.mem_flatMap] at hf1; obtain ⟨x, _, hf1'⟩ := hf1
    rw [List.mem_filterMap] at hf1'; obtain ⟨y, _, h1⟩ := hf1'
    rw [List.mem_map] at hf2; obtain ⟨i, _, h2⟩ := hf2
    split at h1
    · simp at h1; subst h1; simp only [XFaceCoord.mk.injEq] at h2; omega
    · cases h1
  · intro f hf1 f2 hf2 heq; subst heq
    rw [List.mem_map] at hf2; obtain ⟨i, _, h2⟩ := hf2
    rw [List.mem_append] at hf1
    rcases hf1 with hf1a | hf1b
    · rw [List.mem_flatMap] at hf1a; obtain ⟨x, hx, hf1'⟩ := hf1a
      rw [List.mem_range] at hx
      rw [List.mem_filterMap] at hf1'; obtain ⟨y, _, h1⟩ := hf1'
      split at h1
      · simp at h1; subst h1; simp only [XFaceCoord.mk.injEq] at h2; omega
      · cases h1
    · rw [List.mem_map] at hf1b; obtain ⟨j, _, h1⟩ := hf1b
      subst h1; simp only [XFaceCoord.mk.injEq] at h2; omega

/-- Helper: indexing into a `Nodup` list is injective. -/
theorem nodup_getElem_inj {α : Type} (l : List α) (hnd : l.Nodup) (i j : Fin l.length)
    (h : l[i.val] = l[j.val]) : i = j := by
  have hgen : ∀ (xs : List α), xs.Nodup → ∀ (a b : Nat) (ha : a < xs.length) (hb : b < xs.length),
      xs[a] = xs[b] → a = b := by
    intro xs hxs
    induction xs with
    | nil => intro a _ ha; simp at ha
    | cons x tl ih =>
      rw [List.nodup_cons] at hxs
      intro a b ha hb heq
      cases a with
      | zero =>
        cases b with
        | zero => rfl
        | succ b' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact False.elim (hxs.1 (heq ▸ List.getElem_mem (by simp at hb; omega)))
      | succ a' =>
        cases b with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact False.elim (hxs.1 (heq.symm ▸ List.getElem_mem (by simp at ha; omega)))
        | succ b' =>
          simp only [List.getElem_cons_succ] at heq
          exact congrArg Nat.succ (ih hxs.2 a' b' (by simp at ha; omega) (by simp at hb; omega) heq)
  exact Fin.ext (hgen l hnd i.val j.val i.isLt j.isLt h)

/-- Helper: `(mechIntVerts layers loc pat).length ≤ 36` (universal hyperedge weight bound `w = 36`). -/
theorem mechIntVerts_length_le {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (layers : Fin D → TransversalMatching m) (loc : S1TCNotLoc D r m d) (pat : XBit2) :
    (mechIntVerts layers loc pat).length ≤ 36 := by
  unfold mechIntVerts
  rw [List.length_map]
  let cand : List (Nat × Bool × Nat × Nat) :=
    (List.range 2).flatMap (fun dt =>
      [false, true].flatMap (fun isEq =>
        (List.range 3).flatMap (fun dx =>
          (List.range 3).map (fun dy => (dt, isEq, dx, dy)))))
  have hcand_len : cand.length = 36 := by decide
  rw [← hcand_len]
  let key (vi : Fin (s1NumInt D r m d)) : Nat × Bool × Nat × Nat :=
    let (t, b, fi) := (allIntDets D r m d)[vi.val]
    let f := (allZFaces d)[fi.val]
    (t.val - locRound loc, b == locBlock loc, (f.rx2 + 1 - 2 * locXMin loc) / 2, (f.ry2s - 2 * locYMin loc) / 2)
  apply length_filter_le_of_inj (List.finRange (s1NumInt D r m d)) _ cand key (List.nodup_finRange _)
  · intro vi _ hdet
    rcases hdet_eq : (allIntDets D r m d)[vi.val] with ⟨t, b, fi⟩
    simp only [hdet_eq] at hdet
    have htime := single_det_time hD hr layers loc pat t b fi hdet
    have hbox := (single_det_box layers loc pat).2 t b fi hdet
    unfold inZFaceBox at hbox
    dsimp only [key]; rw [hdet_eq]
    simp only [cand, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨t.val - locRound loc, by omega, b == locBlock loc, by cases (b == locBlock loc) <;> simp,
      (((allZFaces d)[fi.val]).rx2 + 1 - 2 * locXMin loc) / 2, by omega,
      (((allZFaces d)[fi.val]).ry2s - 2 * locYMin loc) / 2, by omega, rfl⟩
  · intro v1 _ v2 _ hd1 hd2 hkey
    rcases heq1 : (allIntDets D r m d)[v1.val] with ⟨t1, b1, fi1⟩
    rcases heq2 : (allIntDets D r m d)[v2.val] with ⟨t2, b2, fi2⟩
    simp only [heq1] at hd1; simp only [heq2] at hd2
    dsimp only [key] at hkey; rw [heq1, heq2] at hkey
    have h1 := Prod.mk.inj hkey
    have h2 := Prod.mk.inj h1.2
    have h3 := Prod.mk.inj h2.2
    have ht1 := single_det_time hD hr layers loc pat t1 b1 fi1 hd1
    have ht2 := single_det_time hD hr layers loc pat t2 b2 fi2 hd2
    have hdt_eq : t1.val - locRound loc = t2.val - locRound loc := h1.1
    have hteq : t1 = t2 := Fin.ext (by omega)
    subst hteq
    have hb1 := single_det_block hD hr layers loc pat t1 b1 fi1 hd1
    have hb2 := single_det_block hD hr layers loc pat t1 b2 fi2 hd2
    have hbeq : b1 = b2 := by
      by_cases he : b1 = locBlock loc
      · have he1 : (b1 == locBlock loc) = true := beq_iff_eq.mpr he
        rw [he1] at h2
        have he2 : b2 = locBlock loc := beq_iff_eq.mp h2.1.symm
        rw [he, he2]
      · have he1 : (b1 == locBlock loc) = false := beq_false_of_ne he
        rw [he1] at h2
        have he2 : b2 ≠ locBlock loc := by intro h; rw [beq_iff_eq.mpr h] at h2; cases h2.1
        rcases hb1 with h | ⟨hk1, _, _, hc1⟩
        · exact False.elim (he h)
        · rcases hb2 with h | ⟨hk2, _, _, hc2⟩
          · exact False.elim (he2 h)
          · have htg1 := ((layers ⟨t1.val / r, hk1⟩).ctrl_tgt_iff (locBlock loc) b1).mp hc1
            have htg2 := ((layers ⟨t1.val / r, hk1⟩).ctrl_tgt_iff (locBlock loc) b2).mp hc2
            rw [htg1] at htg2; exact Option.some.inj htg2
    subst hbeq
    have hx1 := (single_det_box layers loc pat).2 t1 b1 fi1 hd1
    have hx2 := (single_det_box layers loc pat).2 t1 b1 fi2 hd2
    have hp1 := allZFaces_parity fi1
    have hp2 := allZFaces_parity fi2
    unfold inZFaceBox at hx1 hx2
    have hfeq : (allZFaces d)[fi1.val] = (allZFaces d)[fi2.val] := by
      cases hf1 : (allZFaces d)[fi1.val] with | mk rx1 ry1 =>
      cases hf2 : (allZFaces d)[fi2.val] with | mk rx2 ry2 =>
      rw [hf1] at hx1 hp1 h3; rw [hf2] at hx2 hp2 h3
      dsimp only at hx1 hx2 hp1 hp2 h3
      congr 1 <;> omega
    have hfieq : fi1 = fi2 := nodup_getElem_inj (allZFaces d) (nodup_allZFaces d) fi1 fi2 hfeq
    subst hfieq
    apply nodup_getElem_inj (allIntDets D r m d) (nodup_allIntDets D r m d) v1 v2
    rw [heq1, heq2]

/-- Universal hyperedge weight bound `w = 36` for `mechVerts`. -/
theorem mechVerts_length_le {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (layers : Fin D → TransversalMatching m) (loc : S1TCNotLoc D r m d) (pat : XBit2) :
    (mechVerts layers loc pat).length ≤ 36 := by
  have hle := mechIntVerts_length_le hD hr layers loc pat
  unfold mechVerts
  split
  · simp
  · exact hle

theorem mechVerts_nodup {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (loc : S1TCNotLoc D r m d) (pat : XBit2) : (mechVerts layers loc pat).Nodup := by
  have hnd_int : (mechIntVerts layers loc pat).Nodup := by
    unfold mechIntVerts
    apply nodup_map_inj _ _ ((List.nodup_finRange _).filter _)
    intro a b h; exact Fin.ext (by have hv := congrArg Fin.val h; simpa using hv)
  unfold mechVerts
  split
  · rename_i v heq
    have hv : v.val < s1NumInt D r m d := by
      have hm : v ∈ mechIntVerts layers loc pat := by rw [heq]; simp
      unfold mechIntVerts at hm; simp only [List.mem_map] at hm
      obtain ⟨vi, _, hveq⟩ := hm; rw [← hveq]; exact vi.isLt
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, by simp, by simp⟩
    simp only [List.mem_singleton]
    intro h; have := congrArg Fin.val h; simp only at this; omega
  · exact hnd_int

theorem beq_symm {α : Type} [DecidableEq α] (a b : α) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

theorem mechVerts_length_ge_two_of_nonempty {D r m d : Nat}
    (layers : Fin D → TransversalMatching m) (loc : S1TCNotLoc D r m d) (pat : XBit2)
    (hne : mechIntVerts layers loc pat ≠ []) :
    2 ≤ (mechVerts layers loc pat).length := by
  unfold mechVerts
  split
  · simp
  · rename_i hnot
    cases hvs : mechIntVerts layers loc pat with
    | nil => exact False.elim (hne hvs)
    | cons a tl =>
      cases tl with
      | nil => exact False.elim (hnot a hvs)
      | cons b rest => simp

theorem mem_mechVerts_int_iff {D r m d : Nat}
    (layers : Fin D → TransversalMatching m) (loc : S1TCNotLoc D r m d) (pat : XBit2)
    (vi : Fin (s1NumInt D r m d)) :
    (⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩ : Fin (s1NumVerts D r m d)) ∈
      mechVerts layers loc pat ↔
      let (t, b, fi) := (allIntDets D r m d)[vi.val]
      s1SimDet layers (singleXF loc pat) t b fi = true := by
  have hm_int_iff :
      (⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩ : Fin (s1NumVerts D r m d)) ∈
        mechIntVerts layers loc pat ↔
      let (t, b, fi) := (allIntDets D r m d)[vi.val]
      s1SimDet layers (singleXF loc pat) t b fi = true := by
    unfold mechIntVerts
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    constructor
    · rintro ⟨vi', hdet', hveq⟩
      have hvieq : vi' = vi := Fin.ext (by have := congrArg Fin.val hveq; simpa using this)
      subst hvieq; exact hdet'
    · intro hdet; exact ⟨vi, hdet, rfl⟩
  rw [← hm_int_iff]
  unfold mechVerts
  split
  · rename_i v0 hv0
    simp only [hv0, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hmem; rcases hmem with h1 | h2
      · exact h1
      · exfalso; have hv := congrArg Fin.val h2; simp only at hv; have := vi.isLt; omega
    · intro h1; exact Or.inl h1
  · rfl

theorem mem_mechVerts_bdry_imp {D r m d : Nat}
    (layers : Fin D → TransversalMatching m) (loc : S1TCNotLoc D r m d) (pat : XBit2)
    (v : Fin (s1NumVerts D r m d)) (hv : ¬ v.val < s1NumInt D r m d)
    (hm : v ∈ mechVerts layers loc pat) :
    (⟨v.val - s1NumInt D r m d, by show v.val - s1NumInt D r m d < 2 * s1NumInt D r m d; have := v.isLt; unfold s1NumVerts at this; omega⟩ : Fin (s1NumVerts D r m d)) ∈
      mechVerts layers loc pat := by
  unfold mechVerts at hm ⊢
  split at hm
  · rename_i v0 hv0
    simp only [hv0, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | h2
    · exfalso
      have hmem0 : v ∈ mechIntVerts layers loc pat := by rw [hv0]; simp
      unfold mechIntVerts at hmem0; simp only [List.mem_map] at hmem0
      obtain ⟨vi', _, hveq⟩ := hmem0; rw [← hveq] at hv; exact hv vi'.isLt
    · left; exact Fin.ext (by have := congrArg Fin.val h2; simp only at this ⊢; omega)
  · exfalso
    have hmem0 : v ∈ mechIntVerts layers loc pat := hm
    unfold mechIntVerts at hmem0; simp only [List.mem_map] at hmem0
    obtain ⟨vi', _, hveq⟩ := hmem0; rw [← hveq] at hv; exact hv vi'.isLt

theorem mechVerts_card_ge_two {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (ei : Fin (allElemMechs (r := r) (d := d) layers).length) :
    let mp := (allElemMechs (r := r) (d := d) layers)[ei.val]'ei.isLt
    2 ≤ (mechVerts layers ((allS1Locs D r m d)[mp.1.val]'mp.1.isLt) mp.2).length := by
  intro mp
  have hmem : mp ∈ allElemMechs (r := r) (d := d) layers := List.getElem_mem ei.isLt
  unfold allElemMechs at hmem
  have hany := (List.mem_filter.mp hmem).2
  obtain ⟨vi, _, hdet⟩ := List.any_eq_true.mp hany
  apply mechVerts_length_ge_two_of_nonempty
  intro hemp
  have hm : (⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩ : Fin (s1NumVerts D r m d)) ∈
      mechIntVerts layers ((allS1Locs D r m d)[mp.1.val]'mp.1.isLt) mp.2 := by
    unfold mechIntVerts; simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    exact ⟨vi, hdet, rfl⟩
  rw [hemp] at hm; cases hm

/-- The CSS Z-detector hypergraph `s1Hypergraph` of the depth-`D`, `r`-round encoded S1
    transversal-CNOT circuit on `m` rotated `[[d², 1, d]]` surface code blocks. -/
def s1Hypergraph {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (layers : Fin D → TransversalMatching m) :
    FinHypergraph (s1NumVerts D r m d) (allElemMechs (r := r) (d := d) layers).length where
  verts := fun ei =>
    let mp := (allElemMechs (r := r) (d := d) layers)[ei.val]'ei.isLt
    mechVerts layers ((allS1Locs D r m d)[mp.1.val]'mp.1.isLt) mp.2
  w := 36
  w_pos := by omega
  verts_nodup := fun ei => mechVerts_nodup layers _ _
  verts_nonempty := fun ei => by
    have hge := mechVerts_card_ge_two (r := r) (d := d) layers ei
    intro hemp; dsimp only at hge hemp; rw [hemp] at hge; simp at hge
  verts_card_le := fun ei => mechVerts_length_le hD hr layers _ _

/-- Universal maximum vertex degree bound `Δ_S1 = 5184` (independent of `D, r, m, d`, and pairing topology). -/
def s1MaxDeg : Nat := 5184

theorem nodup_allElemMechs {D r m d : Nat} (layers : Fin D → TransversalMatching m) :
    (allElemMechs (r := r) (d := d) layers).Nodup := by
  unfold allElemMechs
  have h1 : ((List.finRange (allS1Locs D r m d).length).flatMap (fun li =>
      nonTrivXPatterns.map (fun pat => (li, pat)))).Nodup := by
    apply nodup_flatMap_disj _ _ (List.nodup_finRange _)
    · intro li _
      have hnd_pat : nonTrivXPatterns.Nodup := by decide
      exact nodup_map_inj _ _ hnd_pat (fun _ _ h => (Prod.mk.inj h).2)
    · intro l1 _ l2 _ hne _ h1 h2
      simp only [List.mem_map] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2
      exact hne (Prod.mk.inj h2).1.symm
  exact h1.filter _

/-- Auxiliary sub-index for `S1TCNotLoc` to inject locations sharing `(tag, round, block, xMin, yMin)`
    into a finite set of size `≤ 48`. -/
def locStepVal {D r m d : Nat} : S1TCNotLoc D r m d → Nat
  | .zCNOT _ s _ _ | .xCNOT _ s _ _ | .dataIdle _ s _ _ => s.val
  | _ => 0

def locFaceSub {D r m d : Nat} : S1TCNotLoc D r m d → Bool × Bool
  | .zAncReset _ _ fi | .zCNOT _ _ _ fi | .zAncMeas _ _ fi =>
    (false, ((allZFaces d)[fi.val]).ry2s == 0)
  | .xAncReset _ _ fxi | .xCNOT _ _ _ fxi =>
    (((allXFaces d)[fxi.val]).rx2s == 0, ((allXFaces d)[fxi.val]).ry2s == 0)
  | _ => (false, false)

theorem s1Hypergraph_deg_le {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (layers : Fin D → TransversalMatching m) (v : Fin (s1NumVerts D r m d)) :
    (s1Hypergraph hD hr layers).degree v ≤ s1MaxDeg := by
  -- Reduce boundary vertex `v = bdry(vi)` to interior vertex `vi`!
  have hint_bound : ∀ vi : Fin (s1NumInt D r m d),
      (s1Hypergraph hD hr layers).degree ⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩ ≤ s1MaxDeg := by
    intro vi
    rcases hdet_v : (allIntDets D r m d)[vi.val] with ⟨t, b, fi⟩
    let f := (allZFaces d)[fi.val]
    have hpar_f := allZFaces_parity fi
    unfold FinHypergraph.degree
    -- Candidate key space: `(tag ∈ [0..8], t.val - locRound ∈ [0..1], locBlock == b, xOff ∈ [0..2], yOff ∈ [0..2], step ∈ [0..3], sub ∈ Bool×Bool, pat ∈ nonTrivXPatterns)`
    --Wait: `9 * 2 * 2 * 3 * 3 * 4 * 4 * 3` is too big if we don't tighten, or wait: `9 * 2 * 2 * 3 * 3 * 4 * 4 * 3 = 15552`!
    -- Even better: `locTag` + `step` + `sub` only has `(tag, step, sub)` in a 48-element list!
    let locSubCand : List (Nat × Nat × Bool × Bool) :=
      [(0, 0, false, false), (1, 0, false, false),
       (2, 0, false, false), (2, 0, false, true),
       (3, 0, false, false), (3, 0, false, true), (3, 0, true, false), (3, 0, true, true),
       (7, 0, false, false), (7, 0, false, true), (8, 0, false, false),
       (9, 0, false, false), (10, 0, false, false)] ++
      (List.range 4).flatMap (fun s =>
        [(4, s, false, false), (4, s, false, true),
         (5, s, false, false), (5, s, false, true), (5, s, true, false), (5, s, true, true),
         (6, s, false, false)])
    -- `locSubCand.length = 13 + 4 * 7 = 41 ≤ 48`!
    let cand : List (Nat × Bool × Nat × Nat × (Nat × Nat × Bool × Bool) × (Bool × Bool)) :=
      (List.range 2).flatMap (fun dt =>
        [false, true].flatMap (fun isEq =>
          (List.range 3).flatMap (fun dx =>
            (List.range 3).flatMap (fun dy =>
              locSubCand.flatMap (fun ls =>
                nonTrivXPatterns.map (fun pat => (dt, isEq, dx, dy, ls, pat)))))))
    have hcand_le : cand.length ≤ s1MaxDeg := by
      have hflat : ∀ {α β : Type} (l : List α) (f : α → List β) (c : Nat),
          (∀ x ∈ l, (f x).length = c) → (l.flatMap f).length = l.length * c := by
        intro α β l f c hc
        induction l with
        | nil => simp
        | cons a tl ih =>
          rw [List.flatMap_cons, List.length_append, hc a (by simp), ih (fun x hx => hc x (by simp [hx])), List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
      have hloc_len : locSubCand.length = 41 := by decide
      have hpat_len : nonTrivXPatterns.length = 3 := by decide
      have hlen : cand.length = 2 * (2 * (3 * (3 * (41 * 3)))) := by
        dsimp only [cand]
        rw [hflat _ _ (2 * (3 * (3 * (41 * 3)))) (fun _ _ => by
          rw [hflat _ _ (3 * (3 * (41 * 3))) (fun _ _ => by
            rw [hflat _ _ (3 * (41 * 3)) (fun _ _ => by
              rw [hflat _ _ (41 * 3) (fun _ _ => by
                rw [hflat _ _ 3 (fun _ _ => by rw [List.length_map, hpat_len]), hloc_len]), List.length_range]),
              List.length_range]), List.length_cons, List.length_cons, List.length_nil]), List.length_range]
      unfold s1MaxDeg; omega
    refine Nat.le_trans ?_ hcand_le
    let key (ei : Fin (allElemMechs (r := r) (d := d) layers).length) : Nat × Bool × Nat × Nat × (Nat × Nat × Bool × Bool) × (Bool × Bool) :=
      let mp := (allElemMechs (r := r) (d := d) layers)[ei.val]
      let loc := (allS1Locs D r m d)[mp.1.val]
      (t.val - locRound loc, locBlock loc == b,
       (f.rx2 + 1 - 2 * locXMin loc) / 2, (f.ry2s - 2 * locYMin loc) / 2,
       (locTag loc, locStepVal loc, locFaceSub loc), mp.2)
    have hinc_det : ∀ ei : Fin (allElemMechs (r := r) (d := d) layers).length,
        ((s1Hypergraph hD hr layers).verts ei).contains ⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩ = true →
        let mp := (allElemMechs (r := r) (d := d) layers)[ei.val]
        s1SimDet layers (singleXF ((allS1Locs D r m d)[mp.1.val]) mp.2) t b fi = true := by
      intro ei hcont
      have hmem := (mem_mechVerts_int_iff layers _ _ vi).mp (List.contains_iff_mem.mp hcont)
      rw [hdet_v] at hmem; exact hmem
    letI : DecidableEq (Nat × Bool × Nat × Nat × (Nat × Nat × Bool × Bool) × (Bool × Bool)) :=
      fun a b => Classical.propDecidable (a = b)
    apply length_filter_le_of_inj (List.finRange _) _ cand key (List.nodup_finRange _)
    · intro ei _ hcont
      have hdet := hinc_det ei hcont
      let mp := (allElemMechs (r := r) (d := d) layers)[ei.val]
      let loc := (allS1Locs D r m d)[mp.1.val]
      have htime := single_det_time hD hr layers loc mp.2 t b fi hdet
      have hbox := (single_det_box layers loc mp.2).2 t b fi hdet
      unfold inZFaceBox at hbox
      have hpat_mem : mp.2 ∈ nonTrivXPatterns := by
        have hm : mp ∈ allElemMechs (r := r) (d := d) layers := List.getElem_mem ei.isLt
        unfold allElemMechs at hm
        have hm1 := (List.mem_filter.mp hm).1
        simp only [List.mem_flatMap, List.mem_map] at hm1
        obtain ⟨li', _, p', hp', hpeq⟩ := hm1
        have hpe : p' = mp.2 := (Prod.mk.inj hpeq).2
        rw [hpe] at hp'; exact hp'
      have hls_mem : (locTag loc, locStepVal loc, locFaceSub loc) ∈ locSubCand := by
        cases loc with
        | dataInit _ _ | transCNOT _ _ _ | dataReadout _ _ | dataIdleReset _ _ _ | dataIdleMeas _ _ _ =>
          simp [locSubCand, locTag, locStepVal, locFaceSub]
        | zAncReset _ _ fi' | zAncMeas _ _ fi' =>
          simp only [locSubCand, locTag, locStepVal, locFaceSub, List.mem_append, List.mem_cons]
          cases (((allZFaces d)[fi'.val]).ry2s == 0) <;> simp
        | xAncReset _ _ fxi' =>
          simp only [locSubCand, locTag, locStepVal, locFaceSub, List.mem_append, List.mem_cons]
          cases (((allXFaces d)[fxi'.val]).rx2s == 0) <;> cases (((allXFaces d)[fxi'.val]).ry2s == 0) <;> simp
        | zCNOT _ s _ fi' =>
          simp only [locSubCand, locTag, locStepVal, locFaceSub, List.mem_append, List.mem_flatMap, List.mem_range]
          right; refine ⟨s.val, s.isLt, ?_⟩
          cases (((allZFaces d)[fi'.val]).ry2s == 0) <;> simp
        | xCNOT _ s _ fxi' =>
          simp only [locSubCand, locTag, locStepVal, locFaceSub, List.mem_append, List.mem_flatMap, List.mem_range]
          right; refine ⟨s.val, s.isLt, ?_⟩
          cases (((allXFaces d)[fxi'.val]).rx2s == 0) <;> cases (((allXFaces d)[fxi'.val]).ry2s == 0) <;> simp
        | dataIdle _ s _ _ =>
          simp only [locSubCand, locTag, locStepVal, locFaceSub, List.mem_append, List.mem_flatMap, List.mem_range]
          right; exact ⟨s.val, s.isLt, by simp⟩
      dsimp only [key, cand]
      simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨t.val - locRound loc, by omega, locBlock loc == b, by cases (locBlock loc == b) <;> simp,
        (f.rx2 + 1 - 2 * locXMin loc) / 2, by dsimp only [f]; omega,
        (f.ry2s - 2 * locYMin loc) / 2, by dsimp only [f]; omega,
        (locTag loc, locStepVal loc, locFaceSub loc), hls_mem, mp.2, hpat_mem, rfl⟩
    · intro e1 _ e2 _ hc1 hc2 hkey
      have hd1 := hinc_det e1 hc1
      have hd2 := hinc_det e2 hc2
      dsimp only [key] at hkey
      have h1 := Prod.mk.inj hkey
      have h2 := Prod.mk.inj h1.2
      have h3 := Prod.mk.inj h2.2
      have h4 := Prod.mk.inj h3.2
      have h5 := Prod.mk.inj h4.2
      let mp1 := (allElemMechs (r := r) (d := d) layers)[e1.val]
      let mp2 := (allElemMechs (r := r) (d := d) layers)[e2.val]
      let loc1 := (allS1Locs D r m d)[mp1.1.val]
      let loc2 := (allS1Locs D r m d)[mp2.1.val]
      have hpat_eq : mp1.2 = mp2.2 := h5.2
      have htag_eq : locTag loc1 = locTag loc2 := (Prod.mk.inj h5.1).1
      have hstep_eq : locStepVal loc1 = locStepVal loc2 := (Prod.mk.inj (Prod.mk.inj h5.1).2).1
      have hsub_eq : locFaceSub loc1 = locFaceSub loc2 := (Prod.mk.inj (Prod.mk.inj h5.1).2).2
      have ht1 := single_det_time hD hr layers loc1 mp1.2 t b fi hd1
      have ht2 := single_det_time hD hr layers loc2 mp2.2 t b fi hd2
      have hdt_eq : t.val - locRound loc1 = t.val - locRound loc2 := h1.1
      have hr_eq : locRound loc1 = locRound loc2 := by omega
      have hb1 := single_det_block hD hr layers loc1 mp1.2 t b fi hd1
      have hb2 := single_det_block hD hr layers loc2 mp2.2 t b fi hd2
      have hb_eq : locBlock loc1 = locBlock loc2 := by
        by_cases he : locBlock loc1 = b
        · have he1 : (locBlock loc1 == b) = true := beq_iff_eq.mpr he
          rw [he1] at h2
          exact he.trans (beq_iff_eq.mp h2.1.symm).symm
        · have he1 : (locBlock loc1 == b) = false := beq_false_of_ne he
          rw [he1] at h2
          have he2 : locBlock loc2 ≠ b := by intro h; rw [beq_iff_eq.mpr h] at h2; cases h2.1
          rcases hb1 with h | ⟨hk1, _, _, hc1'⟩
          · exact False.elim (he h.symm)
          · rcases hb2 with h | ⟨hk2, _, _, hc2'⟩
            · exact False.elim (he2 h.symm)
            · rw [hc1'] at hc2'; exact Option.some.inj hc2'
      have hx1 := (single_det_box layers loc1 mp1.2).2 t b fi hd1
      have hx2 := (single_det_box layers loc2 mp2.2).2 t b fi hd2
      unfold inZFaceBox at hx1 hx2
      have hdx_eq : (f.rx2 + 1 - 2 * locXMin loc1) / 2 = (f.rx2 + 1 - 2 * locXMin loc2) / 2 := h3.1
      have hdy_eq : (f.ry2s - 2 * locYMin loc1) / 2 = (f.ry2s - 2 * locYMin loc2) / 2 := h4.1
      have hxmin_eq : locXMin loc1 = locXMin loc2 := by dsimp only [f] at hdx_eq; omega
      have hymin_eq : locYMin loc1 = locYMin loc2 := by dsimp only [f] at hdy_eq; omega
      have hloc_eq : loc1 = loc2 := by
        cases hloc1 : loc1 <;> cases hloc2 : loc2
        all_goals
          rw [hloc1, hloc2] at htag_eq
          simp only [locTag] at htag_eq
          try omega
        all_goals
          rw [hloc1, hloc2] at hr_eq hb_eq hxmin_eq hymin_eq hstep_eq hsub_eq
          simp only [locRound, locBlock, locXMin, locYMin, locStepVal, locFaceSub] at hr_eq hb_eq hxmin_eq hymin_eq hstep_eq hsub_eq
        · -- dataInit
          congr 1; exact Prod.ext (Fin.ext hxmin_eq) (Fin.ext hymin_eq)
        · -- transCNOT
          have hkeq : _ = _ := Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) hr_eq)
          congr 1; exact Prod.ext (Fin.ext hxmin_eq) (Fin.ext hymin_eq)
        · -- zAncReset
          rename_i t1 b1 fi1 t2 b2 fi2
          have hte : t1 = t2 := Fin.ext hr_eq
          have hp1 := allZFaces_parity fi1; have hp2 := allZFaces_parity fi2
          have hfeq : (allZFaces d)[fi1.val] = (allZFaces d)[fi2.val] := by
            cases hf1 : (allZFaces d)[fi1.val] with | mk rx1 ry1 =>
            cases hf2 : (allZFaces d)[fi2.val] with | mk rx2 ry2 =>
            rw [hf1] at hxmin_eq hymin_eq hsub_eq hp1; rw [hf2] at hxmin_eq hymin_eq hsub_eq hp2
            dsimp only at hxmin_eq hymin_eq hsub_eq hp1 hp2
            have hs2 := (Prod.mk.inj hsub_eq).2
            by_cases hz1 : ry1 = 0
            · have : (ry1 == 0) = true := beq_iff_eq.mpr hz1
              rw [this] at hs2; have hz2 : ry2 = 0 := beq_iff_eq.mp hs2.symm
              congr 1 <;> omega
            · have : (ry1 == 0) = false := beq_false_of_ne hz1
              rw [this] at hs2
              have hz2 : ry2 ≠ 0 := by intro h; rw [beq_iff_eq.mpr h] at hs2; cases hs2
              have hge1 : 2 ≤ ry1 := by omega
              have hge2 : 2 ≤ ry2 := by omega
              simp only [hge1, hge2, ↓reduceIte] at hymin_eq
              congr 1 <;> omega
          have hfie : fi1 = fi2 := nodup_getElem_inj (allZFaces d) (nodup_allZFaces d) fi1 fi2 hfeq
          subst hte hb_eq hfie; rfl
        · -- xAncReset
          rename_i t1 b1 fxi1 t2 b2 fxi2
          have hte : t1 = t2 := Fin.ext hr_eq
          have hp1 := allXFaces_parity fxi1; have hp2 := allXFaces_parity fxi2
          have hfeq : (allXFaces d)[fxi1.val] = (allXFaces d)[fxi2.val] := by
            cases hf1 : (allXFaces d)[fxi1.val] with | mk rx1 ry1 =>
            cases hf2 : (allXFaces d)[fxi2.val] with | mk rx2 ry2 =>
            rw [hf1] at hxmin_eq hymin_eq hsub_eq hp1; rw [hf2] at hxmin_eq hymin_eq hsub_eq hp2
            dsimp only at hxmin_eq hymin_eq hsub_eq hp1 hp2
            have hs1 := (Prod.mk.inj hsub_eq).1
            have hs2 := (Prod.mk.inj hsub_eq).2
            have hrx : rx1 = rx2 := by
              by_cases hz1 : rx1 = 0
              · rw [beq_iff_eq.mpr hz1] at hs1; have hz2 := beq_iff_eq.mp hs1.symm; omega
              · rw [beq_false_of_ne hz1] at hs1
                have hz2 : rx2 ≠ 0 := by intro h; rw [beq_iff_eq.mpr h] at hs1; cases hs1
                have hge1 : 2 ≤ rx1 := by omega
                have hge2 : 2 ≤ rx2 := by omega
                simp only [hge1, hge2, ↓reduceIte] at hxmin_eq; omega
            have hry : ry1 = ry2 := by
              by_cases hz1 : ry1 = 0
              · rw [beq_iff_eq.mpr hz1] at hs2; have hz2 := beq_iff_eq.mp hs2.symm; omega
              · rw [beq_false_of_ne hz1] at hs2
                have hz2 : ry2 ≠ 0 := by intro h; rw [beq_iff_eq.mpr h] at hs2; cases hs2
                have hge1 : 2 ≤ ry1 := by omega
                have hge2 : 2 ≤ ry2 := by omega
                simp only [hge1, hge2, ↓reduceIte] at hymin_eq; omega
            congr 1
          have hfxie : fxi1 = fxi2 := nodup_getElem_inj (allXFaces d) (nodup_allXFaces d) fxi1 fxi2 hfeq
          subst hte hb_eq hfxie; rfl
        · -- zCNOT
          rename_i t1 s1 b1 fi1 t2 s2 b2 fi2
          have hte : t1 = t2 := Fin.ext hr_eq
          have hse : s1 = s2 := Fin.ext hstep_eq
          have hp1 := allZFaces_parity fi1; have hp2 := allZFaces_parity fi2
          have hfeq : (allZFaces d)[fi1.val] = (allZFaces d)[fi2.val] := by
            cases hf1 : (allZFaces d)[fi1.val] with | mk rx1 ry1 =>
            cases hf2 : (allZFaces d)[fi2.val] with | mk rx2 ry2 =>
            rw [hf1] at hxmin_eq hymin_eq hsub_eq hp1; rw [hf2] at hxmin_eq hymin_eq hsub_eq hp2
            dsimp only at hxmin_eq hymin_eq hsub_eq hp1 hp2
            have hs2 := (Prod.mk.inj hsub_eq).2
            by_cases hz1 : ry1 = 0
            · rw [beq_iff_eq.mpr hz1] at hs2; have hz2 := beq_iff_eq.mp hs2.symm; congr 1 <;> omega
            · rw [beq_false_of_ne hz1] at hs2
              have hz2 : ry2 ≠ 0 := by intro h; rw [beq_iff_eq.mpr h] at hs2; cases hs2
              have hge1 : 2 ≤ ry1 := by omega
              have hge2 : 2 ≤ ry2 := by omega
              simp only [hge1, hge2, ↓reduceIte] at hymin_eq; congr 1 <;> omega
          have hfie : fi1 = fi2 := nodup_getElem_inj (allZFaces d) (nodup_allZFaces d) fi1 fi2 hfeq
          subst hte hse hb_eq hfie; rfl
        · -- xCNOT
          rename_i t1 s1 b1 fxi1 t2 s2 b2 fxi2
          have hte : t1 = t2 := Fin.ext hr_eq
          have hse : s1 = s2 := Fin.ext hstep_eq
          have hp1 := allXFaces_parity fxi1; have hp2 := allXFaces_parity fxi2
          have hfeq : (allXFaces d)[fxi1.val] = (allXFaces d)[fxi2.val] := by
            cases hf1 : (allXFaces d)[fxi1.val] with | mk rx1 ry1 =>
            cases hf2 : (allXFaces d)[fxi2.val] with | mk rx2 ry2 =>
            rw [hf1] at hxmin_eq hymin_eq hsub_eq hp1; rw [hf2] at hxmin_eq hymin_eq hsub_eq hp2
            dsimp only at hxmin_eq hymin_eq hsub_eq hp1 hp2
            have hs1 := (Prod.mk.inj hsub_eq).1; have hs2 := (Prod.mk.inj hsub_eq).2
            have hrx : rx1 = rx2 := by
              by_cases hz1 : rx1 = 0
              · rw [beq_iff_eq.mpr hz1] at hs1; have hz2 := beq_iff_eq.mp hs1.symm; omega
              · rw [beq_false_of_ne hz1] at hs1
                have hz2 : rx2 ≠ 0 := by intro h; rw [beq_iff_eq.mpr h] at hs1; cases hs1
                have hge1 : 2 ≤ rx1 := by omega
                have hge2 : 2 ≤ rx2 := by omega
                simp only [hge1, hge2, ↓reduceIte] at hxmin_eq; omega
            have hry : ry1 = ry2 := by
              by_cases hz1 : ry1 = 0
              · rw [beq_iff_eq.mpr hz1] at hs2; have hz2 := beq_iff_eq.mp hs2.symm; omega
              · rw [beq_false_of_ne hz1] at hs2
                have hz2 : ry2 ≠ 0 := by intro h; rw [beq_iff_eq.mpr h] at hs2; cases hs2
                have hge1 : 2 ≤ ry1 := by omega
                have hge2 : 2 ≤ ry2 := by omega
                simp only [hge1, hge2, ↓reduceIte] at hymin_eq; omega
            congr 1
          have hfxie : fxi1 = fxi2 := nodup_getElem_inj (allXFaces d) (nodup_allXFaces d) fxi1 fxi2 hfeq
          subst hte hse hb_eq hfxie; rfl
        · -- dataIdle
          rename_i t1 s1 b1 q1 t2 s2 b2 q2
          have hte : t1 = t2 := Fin.ext hr_eq
          have hse : s1 = s2 := Fin.ext hstep_eq
          have hqe : q1 = q2 := Prod.ext (Fin.ext hxmin_eq) (Fin.ext hymin_eq)
          subst hte hse hb_eq hqe; rfl
        · -- zAncMeas
          rename_i t1 b1 fi1 t2 b2 fi2
          have hte : t1 = t2 := Fin.ext hr_eq
          have hp1 := allZFaces_parity fi1; have hp2 := allZFaces_parity fi2
          have hfeq : (allZFaces d)[fi1.val] = (allZFaces d)[fi2.val] := by
            cases hf1 : (allZFaces d)[fi1.val] with | mk rx1 ry1 =>
            cases hf2 : (allZFaces d)[fi2.val] with | mk rx2 ry2 =>
            rw [hf1] at hxmin_eq hymin_eq hsub_eq hp1; rw [hf2] at hxmin_eq hymin_eq hsub_eq hp2
            dsimp only at hxmin_eq hymin_eq hsub_eq hp1 hp2
            have hs2 := (Prod.mk.inj hsub_eq).2
            by_cases hz1 : ry1 = 0
            · rw [beq_iff_eq.mpr hz1] at hs2; have hz2 := beq_iff_eq.mp hs2.symm; congr 1 <;> omega
            · rw [beq_false_of_ne hz1] at hs2
              have hz2 : ry2 ≠ 0 := by intro h; rw [beq_iff_eq.mpr h] at hs2; cases hs2
              have hge1 : 2 ≤ ry1 := by omega
              have hge2 : 2 ≤ ry2 := by omega
              simp only [hge1, hge2, ↓reduceIte] at hymin_eq; congr 1 <;> omega
          have hfie : fi1 = fi2 := nodup_getElem_inj (allZFaces d) (nodup_allZFaces d) fi1 fi2 hfeq
          subst hte hb_eq hfie; rfl
        · -- dataReadout
          congr 1; exact Prod.ext (Fin.ext hxmin_eq) (Fin.ext hymin_eq)
        · -- dataIdleReset
          rename_i t1 b1 q1 t2 b2 q2
          have hte : t1 = t2 := Fin.ext hr_eq
          have hqe : q1 = q2 := Prod.ext (Fin.ext hxmin_eq) (Fin.ext hymin_eq)
          subst hte hb_eq hqe; rfl
        · -- dataIdleMeas
          rename_i t1 b1 q1 t2 b2 q2
          have hte : t1 = t2 := Fin.ext hr_eq
          have hqe : q1 = q2 := Prod.ext (Fin.ext hxmin_eq) (Fin.ext hymin_eq)
          subst hte hb_eq hqe; rfl
      have hli_eq : mp1.1 = mp2.1 := nodup_getElem_inj (allS1Locs D r m d) (nodup_allS1Locs D r m d) mp1.1 mp2.1 hloc_eq
      have hmp_eq : mp1 = mp2 := Prod.ext hli_eq hpat_eq
      exact nodup_getElem_inj (allElemMechs (r := r) (d := d) layers) (nodup_allElemMechs (r := r) (d := d) layers) e1 e2 hmp_eq
  -- Now handle both interior and boundary vertices `v`:
  by_cases hv : v.val < s1NumInt D r m d
  · exact hint_bound ⟨v.val, hv⟩
  · have hv_sub : v.val - s1NumInt D r m d < s1NumInt D r m d := by
      have := v.isLt; unfold s1NumVerts at this; omega
    let v_int : Fin (s1NumVerts D r m d) := ⟨v.val - s1NumInt D r m d, by
      show v.val - s1NumInt D r m d < 2 * s1NumInt D r m d; omega⟩
    have hsub : ∀ ei ∈ (List.finRange _).filter (fun ei => ((s1Hypergraph hD hr layers).verts ei).contains v),
        ei ∈ (List.finRange _).filter (fun ei => ((s1Hypergraph hD hr layers).verts ei).contains v_int) := by
      intro ei hei
      simp only [List.mem_filter, List.mem_finRange, true_and] at hei ⊢
      exact List.contains_iff_mem.mpr (mem_mechVerts_bdry_imp layers _ _ v hv (List.contains_iff_mem.mp hei))
    have hle := length_subset_le _ _ ((List.nodup_finRange _).filter _) hsub
    exact Nat.le_trans hle (hint_bound ⟨v.val - s1NumInt D r m d, hv_sub⟩)

/-- Circuit fault map `CircuitFaultMap L_loc E` with `K = 3`, `M = 1`! -/
def s1CircuitFaultMap {D r m d : Nat} (layers : Fin D → TransversalMatching m) :
    CircuitFaultMap (allS1Locs D r m d).length (allElemMechs (r := r) (d := d) layers).length where
  K := 3
  M := 1
  K_pos := by omega
  M_pos := by omega
  phi := fun li => (List.finRange (allElemMechs (r := r) (d := d) layers).length).filter (fun ei => ((allElemMechs (r := r) (d := d) layers)[ei.val]).1 == li)
  phi_card_le := fun li => by
    have hpat_len : nonTrivXPatterns.length = 3 := rfl
    rw [← hpat_len]
    apply length_filter_le_of_inj (List.finRange _) _ nonTrivXPatterns (fun ei => ((allElemMechs (r := r) (d := d) layers)[ei.val]).2) (List.nodup_finRange _)
    · intro ei _ _
      let mp := (allElemMechs (r := r) (d := d) layers)[ei.val]
      have hm : mp ∈ allElemMechs (r := r) (d := d) layers := List.getElem_mem ei.isLt
      unfold allElemMechs at hm
      have hm1 := (List.mem_filter.mp hm).1
      simp only [List.mem_flatMap, List.mem_map] at hm1
      obtain ⟨_, _, p', hp', hpeq⟩ := hm1
      have hpe : mp.2 = p' := (Prod.mk.inj hpeq).2.symm
      rw [hpe]; exact hp'
    · intro e1 _ e2 _ h1 h2 hpeq
      have hl1 : ((allElemMechs (r := r) (d := d) layers)[e1.val]).1 = li := beq_iff_eq.mp h1
      have hl2 : ((allElemMechs (r := r) (d := d) layers)[e2.val]).1 = li := beq_iff_eq.mp h2
      exact nodup_getElem_inj (allElemMechs (r := r) (d := d) layers) (nodup_allElemMechs (r := r) (d := d) layers) e1 e2 (Prod.ext (hl1.trans hl2.symm) hpeq)
  preimage_card_le := fun ei => by
    have hsub : ∀ li ∈ (List.finRange (allS1Locs D r m d).length).filter (fun li =>
        ((List.finRange (allElemMechs (r := r) (d := d) layers).length).filter (fun ei' => ((allElemMechs (r := r) (d := d) layers)[ei'.val]).1 == li)).contains ei),
        li ∈ [((allElemMechs (r := r) (d := d) layers)[ei.val]).1] := by
      intro li hli
      simp only [List.mem_filter, List.mem_finRange, true_and] at hli
      have hm := List.mem_filter.mp (List.contains_iff_mem.mp hli)
      simp [beq_iff_eq.mp hm.2]
    have hle := length_subset_le _ [((allElemMechs (r := r) (d := d) layers)[ei.val]).1] ((List.nodup_finRange _).filter _) hsub
    simpa using hle

/-- Hyperedge error set induced by a physical Pauli fault configuration `cfg`. -/
def s1ErrEdge {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (cfg : S1TCNotLoc D r m d → Pauli2) : Fin (allElemMechs (r := r) (d := d) layers).length → Bool :=
  fun ei =>
    let mp := (allElemMechs (r := r) (d := d) layers)[ei.val]'ei.isLt
    (cfg ((allS1Locs D r m d)[mp.1.val]'mp.1.isLt)).xBits == mp.2

/-- Logical Z parity of an individual hyperedge `ei` on column `x0` of block `j`. -/
def mechLogZ {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (ei : Fin (allElemMechs (r := r) (d := d) layers).length) (j : Fin m) (x0 : Fin d) : Bool :=
  let mp := (allElemMechs (r := r) (d := d) layers)[ei.val]'ei.isLt
  s1SimLogZ layers (singleXF ((allS1Locs D r m d)[mp.1.val]'mp.1.isLt) mp.2) j x0

/-- Logical Z parity of a hyperedge subset `S : Fin E → Bool` on column `x0` of block `j`. -/
def edgeSetLogZ {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (S : Fin (allElemMechs (r := r) (d := d) layers).length → Bool) (j : Fin m) (x0 : Fin d) : Bool :=
  xorFin (fun ei => S ei && mechLogZ layers ei j x0)

/-- Valid HUF local F₂ solution `M_sol` for circuit fault configuration `cfg`:
    (1) Every hyperedge in `M_sol` is contained in some final HUF cluster `hufC ... (2 * E) r`.
    (2) `M_sol` has the exact same interior detector syndrome as `s1ErrEdge layers cfg`. -/
def isValidHUFSolution {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (layers : Fin D → TransversalMatching m)
    (cfg : S1TCNotLoc D r m d → Pauli2)
    (M_sol : Fin (allElemMechs (r := r) (d := d) layers).length → Bool) : Prop :=
  let H := s1Hypergraph (d := d) hD hr layers
  let B := s1Bdry D r m d
  let N := s1ErrEdge layers cfg
  let σ := syndrome H B N
  (∀ e, M_sol e = true → ∃ root : Fin (s1NumVerts D r m d),
    H.containedIn (hufC H B σ (2 * (allElemMechs (r := r) (d := d) layers).length) root) e = true) ∧
  (∀ v : Fin (s1NumVerts D r m d), B v = false → syndrome H B M_sol v = σ v)

/-- Logical failure event on logical observable `Z_{L, j}` (column 0 of block `j`):
    the residual `M_sol ⊕ N` has non-trivial logical Z parity on `Z_{L, j}`
    (equivalently, `edgeSetLogZ M_sol j 0 ≠ s1SimLogZ cfg j 0`). -/
def hufLogicalFailure {D r m d : Nat} (hd : 3 ≤ d)
    (layers : Fin D → TransversalMatching m)
    (cfg : S1TCNotLoc D r m d → Pauli2)
    (M_sol : Fin (allElemMechs (r := r) (d := d) layers).length → Bool) (j : Fin m) : Prop :=
  edgeSetLogZ layers M_sol j ⟨0, by omega⟩ ≠
    s1SimLogZ layers (fun l => (cfg l).xBits) j ⟨0, by omega⟩

/-- Helper: XOR of `singleXF` over a list of locations equals `xf` on that list. -/
theorem s1Sim_linear_decomp {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (xf : S1TCNotLoc D r m d → XBit2) :
    (∀ t b fi, s1SimDet layers xf t b fi =
      xorFin (fun li : Fin (allS1Locs D r m d).length =>
        s1SimDet layers (singleXF ((allS1Locs D r m d)[li.val]) (xf ((allS1Locs D r m d)[li.val]))) t b fi)) ∧
    (∀ j x0, s1SimLogZ layers xf j x0 =
      xorFin (fun li : Fin (allS1Locs D r m d).length =>
        s1SimLogZ layers (singleXF ((allS1Locs D r m d)[li.val]) (xf ((allS1Locs D r m d)[li.val]))) j x0)) := by
  -- Induct on prefix `xs` of `allS1Locs`
  let restrictXF (xs : List (S1TCNotLoc D r m d)) : S1TCNotLoc D r m d → XBit2 :=
    fun loc => if xs.contains loc then xf loc else (false, false)
  have hgen : ∀ (xs : List (S1TCNotLoc D r m d)), xs.Nodup →
      (∀ t b fi, s1SimDet layers (restrictXF xs) t b fi =
        parityBool (xs.map (fun loc => s1SimDet layers (singleXF loc (xf loc)) t b fi))) ∧
      (∀ j x0, s1SimLogZ layers (restrictXF xs) j x0 =
        parityBool (xs.map (fun loc => s1SimLogZ layers (singleXF loc (xf loc)) j x0))) := by
    intro xs hnd
    induction xs with
    | nil =>
      have hz : restrictXF [] = zeroXF := by funext loc; rfl
      rw [hz]; exact ⟨fun t b fi => s1SimDet_zero layers t b fi, fun j x0 => s1SimLogZ_zero layers j x0⟩
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      have hsplit : restrictXF (a :: tl) = xorXF (singleXF a (xf a)) (restrictXF tl) := by
        funext loc
        dsimp only [restrictXF, xorXF, singleXF, xBit2Xor]
        by_cases hEq : loc = a
        · subst hEq
          simp [hnd.1]
        · have hbeq : (loc == a) = false := beq_false_of_ne hEq
          have hcont : (a :: tl).contains loc = tl.contains loc := by
            simp only [List.contains_cons, hbeq, Bool.false_or]
          rw [hbeq, hcont]; simp
      rw [hsplit]
      rcases ih hnd.2 with ⟨ihd, ihl⟩
      constructor
      · intro t b fi; rw [s1SimDet_xor, ihd, List.map_cons, parityBool_cons]
      · intro j x0; rw [s1SimLogZ_xor, ihl, List.map_cons, parityBool_cons]
  have hall_eq : restrictXF (allS1Locs D r m d) = xf := by
    funext loc; dsimp only [restrictXF]
    rw [List.contains_iff_mem.mpr (mem_allS1Locs loc)]; rfl
  have hfull := hgen (allS1Locs D r m d) (nodup_allS1Locs D r m d)
  rw [hall_eq] at hfull
  have hfin_list : ∀ {α : Type} (l : List α) (g : α → Bool),
      parityBool (l.map g) = xorFin (fun i : Fin l.length => g l[i.val]) := by
    intro α l g; unfold xorFin; congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  exact ⟨fun t b fi => (hfull.1 t b fi).trans (hfin_list _ _),
         fun j x0 => (hfull.2 j x0).trans (hfin_list _ _)⟩

/-- Any single-location fault with ZERO fired detectors flips ZERO column logicals `logZ(j, x0)`! -/
theorem single_zero_det_implies_zero_logZ {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (layers : Fin D → TransversalMatching m)
    (loc : S1TCNotLoc D r m d) (pat : XBit2)
    (hz : ∀ t b fi, s1SimDet layers (singleXF loc pat) t b fi = false)
    (j : Fin m) (x0 : Fin d) :
    s1SimLogZ layers (singleXF loc pat) j x0 = false := by
  -- By `s1_column_telescoping`, all columns `x0` have the SAME `s1SimLogZ`!
  have hstep : ∀ x : Nat, (hx : x + 1 < d) →
      s1SimLogZ layers (singleXF loc pat) j ⟨x, by omega⟩ =
      s1SimLogZ layers (singleXF loc pat) j ⟨x + 1, hx⟩ := by
    intro x hx
    have htele := s1_column_telescoping hD hr hd hodd layers
      (s1SimMeasZ layers (singleXF loc pat)) (s1SimReadout layers (singleXF loc pat)) j x hx
    have hzero_rhs : xorFin (fun t : Fin (D * r + 1) => xorFin (fun b : Fin m => xorFin (fun fi : Fin (allZFaces d).length =>
        decide (((allZFaces d)[fi.val]).rx2 = 2 * x + 1) && coneParity layers j (detLayerIdx D r t.val) b &&
        s1SimDet layers (singleXF loc pat) t b fi))) = false := by
      have : ∀ t b fi, (decide (((allZFaces d)[fi.val]).rx2 = 2 * x + 1) && coneParity layers j (detLayerIdx D r t.val) b &&
          s1SimDet layers (singleXF loc pat) t b fi) = false := by
        intro t b fi; rw [hz t b fi]; simp
      simp only [this, xorFin_false]
    change xor (s1SimLogZ layers (singleXF loc pat) j ⟨x, by omega⟩) (s1SimLogZ layers (singleXF loc pat) j ⟨x + 1, hx⟩) =
      xorFin (fun t : Fin (D * r + 1) => xorFin (fun b : Fin m => xorFin (fun fi : Fin (allZFaces d).length =>
        decide (((allZFaces d)[fi.val]).rx2 = 2 * x + 1) && coneParity layers j (detLayerIdx D r t.val) b &&
        s1SimDet layers (singleXF loc pat) t b fi))) at htele
    rw [hzero_rhs] at htele
    cases h1 : s1SimLogZ layers (singleXF loc pat) j ⟨x, by omega⟩ <;>
      cases h2 : s1SimLogZ layers (singleXF loc pat) j ⟨x + 1, hx⟩ <;> simp_all
  have hall_eq : ∀ x : Nat, (hx : x < d) →
      s1SimLogZ layers (singleXF loc pat) j ⟨x, hx⟩ = s1SimLogZ layers (singleXF loc pat) j ⟨0, by omega⟩ := by
    intro x; induction x with
    | zero => intro _; rfl
    | succ x' ih => intro hx; rw [← hstep x' hx, ih (by omega)]
  -- By `single_det_box`, `readout` only touches `[locXMin loc, locXMin loc + 1]`, so it cannot flip BOTH `0` and `d - 1` (`d ≥ 3`)!
  have hcol_box : ∀ x : Fin d, s1SimLogZ layers (singleXF loc pat) j x = true →
      locXMin loc ≤ x.val ∧ x.val ≤ locXMin loc + 1 := by
    intro x hx
    obtain ⟨y, hy⟩ := xorFin_eq_true_exists _ hx
    have hb := (single_det_box layers loc pat).1 j (x, y) hy
    exact ⟨hb.1, hb.2.1⟩
  cases h0 : s1SimLogZ layers (singleXF loc pat) j ⟨0, by omega⟩
  · rw [hall_eq x0.val x0.isLt, h0]
  · exfalso
    have hd1 : s1SimLogZ layers (singleXF loc pat) j ⟨d - 1, by omega⟩ = true := by
      rw [hall_eq (d - 1) (by omega), h0]
    have b0 := hcol_box ⟨0, by omega⟩ h0
    have bd1 := hcol_box ⟨d - 1, by omega⟩ hd1
    simp only at b0 bd1; omega

/-- Grouping identity for `xorFin`: partition `Fin E` by any key `key : Fin E → Fin L`. -/
theorem xorFin_group {E L : Nat} (key : Fin E → Fin L) (f : Fin E → Bool) :
    xorFin f = xorFin (fun li : Fin L => xorFin (fun ei : Fin E => if key ei == li then f ei else false)) := by
  rw [xorFin_comm]
  congr 1; funext ei
  have hswap : (fun li : Fin L => if key ei == li then f ei else false) =
      (fun li : Fin L => if li == key ei then f ei else false) := by
    funext li; rw [beq_symm]
  rw [hswap, xorFin_single]

/-- Exact correspondence between physical `cfg` and hyperedge vector `s1ErrEdge layers cfg`:
    `edgeSetLogZ (s1ErrEdge layers cfg) j x0 = s1SimLogZ (fun l => (cfg l).xBits) j x0`! -/
theorem errEdge_logZ_eq {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r) (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (layers : Fin D → TransversalMatching m) (cfg : S1TCNotLoc D r m d → Pauli2)
    (j : Fin m) (x0 : Fin d) :
    edgeSetLogZ layers (s1ErrEdge layers cfg) j x0 =
    s1SimLogZ layers (fun l => (cfg l).xBits) j x0 := by
  rw [(s1Sim_linear_decomp layers (fun l => (cfg l).xBits)).2 j x0]
  unfold edgeSetLogZ
  rw [xorFin_group (fun ei : Fin (allElemMechs (r := r) (d := d) layers).length => ((allElemMechs (r := r) (d := d) layers)[ei.val]).1)]
  congr 1; funext li
  let loc := (allS1Locs D r m d)[li.val]
  let pat := (cfg loc).xBits
  have hne_zero : ∀ ei : Fin (allElemMechs (r := r) (d := d) layers).length, ((allElemMechs (r := r) (d := d) layers)[ei.val]).2 ≠ (false, false) := by
    intro ei
    let mp := (allElemMechs (r := r) (d := d) layers)[ei.val]
    have hm : mp ∈ allElemMechs (r := r) (d := d) layers := List.getElem_mem ei.isLt
    unfold allElemMechs at hm
    have hm1 := (List.mem_filter.mp hm).1
    simp only [List.mem_flatMap, List.mem_map] at hm1
    obtain ⟨_, _, p', hp', hpeq⟩ := hm1
    have hpe : mp.2 = p' := (Prod.mk.inj hpeq).2.symm
    change mp.2 ≠ (false, false)
    rw [hpe]; unfold nonTrivXPatterns at hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl <;> decide
  by_cases hpat0 : pat = (false, false)
  · have hlhs : (fun ei : Fin (allElemMechs (r := r) (d := d) layers).length =>
        if ((allElemMechs (r := r) (d := d) layers)[ei.val]).1 == li then s1ErrEdge layers cfg ei && mechLogZ layers ei j x0 else false) =
        (fun _ => false) := by
      funext ei
      by_cases hli : ((allElemMechs (r := r) (d := d) layers)[ei.val]).1 = li
      · simp only [s1ErrEdge, hli, beq_self_eq_true, ↓reduceIte]
        have h1 : (cfg ((allS1Locs D r m d)[li.val])).xBits = (false, false) := hpat0
        rw [h1]
        have hneq : ((false, false) == ((allElemMechs (r := r) (d := d) layers)[ei.val]).2) = false :=
          beq_false_of_ne (Ne.symm (hne_zero ei))
        rw [hneq]; simp
      · simp [beq_false_of_ne hli]
    rw [hlhs, xorFin_false]
    have hsf0 : singleXF loc pat = zeroXF := by
      funext l; dsimp only [singleXF, zeroXF]; rw [hpat0]; split <;> rfl
    change false = s1SimLogZ layers (singleXF loc pat) j x0
    rw [hsf0, s1SimLogZ_zero]
  · have hpat_mem : pat ∈ nonTrivXPatterns := by
      rcases pat with ⟨b1, b2⟩
      cases b1 <;> cases b2
      · exact False.elim (hpat0 rfl)
      · simp [nonTrivXPatterns]
      · simp [nonTrivXPatterns]
      · simp [nonTrivXPatterns]
    by_cases hmem_m : (li, pat) ∈ allElemMechs (r := r) (d := d) layers
    · -- Unique index `ei0` with `(allElemMechs (r := r) (d := d) layers)[ei0.val] = (li, pat)`!
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_m
      let ei0 : Fin (allElemMechs (r := r) (d := d) layers).length := ⟨idx, hidx_lt⟩
      have huniq : (fun ei : Fin (allElemMechs (r := r) (d := d) layers).length =>
          if ((allElemMechs (r := r) (d := d) layers)[ei.val]).1 == li then s1ErrEdge layers cfg ei && mechLogZ layers ei j x0 else false) =
          (fun ei : Fin (allElemMechs (r := r) (d := d) layers).length =>
            if ei == ei0 then s1SimLogZ layers (singleXF loc pat) j x0 else false) := by
        funext ei
        by_cases hei : ei = ei0
        · subst hei
          simp only [beq_self_eq_true, ↓reduceIte, s1ErrEdge, mechLogZ]
          have hval : ∀ (mp : Fin (allS1Locs D r m d).length × XBit2), mp = (li, pat) →
              (if mp.1 == li then ((cfg (allS1Locs D r m d)[mp.1.val]).xBits == mp.2) &&
                s1SimLogZ layers (singleXF (allS1Locs D r m d)[mp.1.val] mp.2) j x0 else false) =
              s1SimLogZ layers (singleXF loc pat) j x0 := by
            rintro ⟨l', p'⟩ h; cases h; simp [loc, pat]
          exact hval _ hidx_eq
        · have hbeq0 : (ei == ei0) = false := beq_false_of_ne hei
          rw [hbeq0]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hli : ((allElemMechs (r := r) (d := d) layers)[ei.val]).1 = li
          · simp only [s1ErrEdge, hli, beq_self_eq_true, ↓reduceIte]
            have hne_pat : pat ≠ ((allElemMechs (r := r) (d := d) layers)[ei.val]).2 := by
              intro hpeq
              have hmp_eq : (allElemMechs (r := r) (d := d) layers)[ei.val] = (allElemMechs (r := r) (d := d) layers)[ei0.val] := by
                rw [hidx_eq]; exact Prod.ext hli hpeq.symm
              exact hei (nodup_getElem_inj (allElemMechs (r := r) (d := d) layers) (nodup_allElemMechs (r := r) (d := d) layers) ei ei0 hmp_eq)
            change ((pat == ((allElemMechs (r := r) (d := d) layers)[ei.val]).2) && _) = false
            rw [beq_false_of_ne hne_pat]; rfl
          · simp [beq_false_of_ne hli]
      rw [huniq, xorFin_single]
    · -- `(li, pat) ∉ allElemMechs (r := r) (d := d) layers` => zero fired detectors => zero `s1SimLogZ`!
      have hlhs : (fun ei : Fin (allElemMechs (r := r) (d := d) layers).length =>
          if ((allElemMechs (r := r) (d := d) layers)[ei.val]).1 == li then s1ErrEdge layers cfg ei && mechLogZ layers ei j x0 else false) =
          (fun _ => false) := by
        funext ei
        by_cases hli : ((allElemMechs (r := r) (d := d) layers)[ei.val]).1 = li
        · simp only [s1ErrEdge, hli, beq_self_eq_true, ↓reduceIte]
          have hne_pat : pat ≠ ((allElemMechs (r := r) (d := d) layers)[ei.val]).2 := by
            intro hpeq
            have : (li, pat) = (allElemMechs (r := r) (d := d) layers)[ei.val] := Prod.ext hli.symm hpeq
            exact hmem_m (this ▸ List.getElem_mem ei.isLt)
          change ((pat == ((allElemMechs (r := r) (d := d) layers)[ei.val]).2) && _) = false
          rw [beq_false_of_ne hne_pat]; rfl
        · simp [beq_false_of_ne hli]
      rw [hlhs, xorFin_false]
      have hz_det : ∀ t b fi, s1SimDet layers (singleXF loc pat) t b fi = false := by
        intro t b fi
        cases hd_b : s1SimDet layers (singleXF loc pat) t b fi
        · rfl
        · exfalso
          apply hmem_m
          unfold allElemMechs
          rw [List.mem_filter]
          refine ⟨?_, ?_⟩
          · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
            exact ⟨li, pat, hpat_mem, rfl⟩
          · obtain ⟨vi_idx, hvi_lt, hvi_eq⟩ := List.mem_iff_getElem.mp (mem_allIntDets (t, b, fi))
            rw [List.any_eq_true]
            refine ⟨⟨vi_idx, hvi_lt⟩, List.mem_finRange _, ?_⟩
            simp only [hvi_eq]; exact hd_b
      symm; exact single_zero_det_implies_zero_logZ hD hr hd hodd layers loc pat hz_det j x0

/-- Exact `xf` built by XORing `singleXF` over all edges `ei` in a subset `S : Fin E → Bool`. -/
def edgeSetXF {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (S : Fin (allElemMechs (r := r) (d := d) layers).length → Bool) : S1TCNotLoc D r m d → XBit2 :=
  (List.finRange (allElemMechs (r := r) (d := d) layers).length).foldl (fun acc ei =>
    if S ei then
      let mp := (allElemMechs (r := r) (d := d) layers)[ei.val]'ei.isLt
      xorXF acc (singleXF ((allS1Locs D r m d)[mp.1.val]'mp.1.isLt) mp.2)
    else acc) zeroXF

theorem edgeSetXF_linear {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (S : Fin (allElemMechs (r := r) (d := d) layers).length → Bool)
    (F : (S1TCNotLoc D r m d → XBit2) → Bool)
    (hF0 : F zeroXF = false)
    (hFxor : ∀ a b, F (xorXF a b) = xor (F a) (F b)) :
    F (edgeSetXF layers S) =
      xorFin (fun ei : Fin (allElemMechs (r := r) (d := d) layers).length =>
        let mp := (allElemMechs (r := r) (d := d) layers)[ei.val]
        S ei && F (singleXF ((allS1Locs D r m d)[mp.1.val]) mp.2)) := by
  have hgen : ∀ (xs : List (Fin (allElemMechs (r := r) (d := d) layers).length)) (acc : S1TCNotLoc D r m d → XBit2),
      F (xs.foldl (fun a ei =>
        if S ei then let mp := (allElemMechs (r := r) (d := d) layers)[ei.val]; xorXF a (singleXF ((allS1Locs D r m d)[mp.1.val]) mp.2)
        else a) acc) =
      xor (F acc)
          (parityBool (xs.map (fun ei => let mp := (allElemMechs (r := r) (d := d) layers)[ei.val]; S ei && F (singleXF ((allS1Locs D r m d)[mp.1.val]) mp.2)))) := by
    intro xs
    induction xs with
    | nil => intro acc; simp [parityBool]
    | cons a tl ih =>
      intro acc
      dsimp only [List.foldl_cons]
      rw [ih, List.map_cons, parityBool_cons]
      cases hSa : S a
      · simp
      · simp only [↓reduceIte, Bool.true_and, hFxor]
        cases F acc <;> cases F (singleXF _ _) <;> cases parityBool _ <;> rfl
  have h1 := hgen (List.finRange _) zeroXF
  rw [hF0, Bool.false_xor] at h1
  exact h1

theorem edgeSetXF_sim {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (S : Fin (allElemMechs (r := r) (d := d) layers).length → Bool) :
    (∀ t b fi, s1SimDet layers (edgeSetXF layers S) t b fi =
      xorFin (fun ei : Fin (allElemMechs (r := r) (d := d) layers).length =>
        let mp := (allElemMechs (r := r) (d := d) layers)[ei.val]
        S ei && s1SimDet layers (singleXF ((allS1Locs D r m d)[mp.1.val]) mp.2) t b fi)) ∧
    (∀ j x0, s1SimLogZ layers (edgeSetXF layers S) j x0 = edgeSetLogZ layers S j x0) := by
  constructor
  · intro t b fi
    exact edgeSetXF_linear layers S (fun xf => s1SimDet layers xf t b fi)
      (s1SimDet_zero layers t b fi) (fun a b' => s1SimDet_xor layers a b' t b fi)
  · intro j x0
    exact edgeSetXF_linear layers S (fun xf => s1SimLogZ layers xf j x0)
      (s1SimLogZ_zero layers j x0) (fun a b' => s1SimLogZ_xor layers a b' j x0)

/-- Exact match between `syndrome (s1Hypergraph ...) (s1Bdry ...) S v` on interior vertex `v = vi`
    and `s1SimDet layers (edgeSetXF layers S) t b fi`! -/
theorem edgeSet_syndrome_eq_det {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (layers : Fin D → TransversalMatching m)
    (S : Fin (allElemMechs (r := r) (d := d) layers).length → Bool)
    (vi : Fin (s1NumInt D r m d)) :
    let (t, b, fi) := (allIntDets D r m d)[vi.val]
    syndrome (s1Hypergraph hD hr layers) (s1Bdry D r m d) S
      ⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩ =
    s1SimDet layers (edgeSetXF layers S) t b fi := by
  rcases hdet_v : (allIntDets D r m d)[vi.val] with ⟨t, b, fi⟩
  dsimp only
  rw [(edgeSetXF_sim layers S).1 t b fi]
  unfold syndrome s1Bdry
  have hnotB : ¬ s1NumInt D r m d ≤ vi.val := by have := vi.isLt; omega
  simp only [decide_eq_false hnotB, Bool.false_eq_true, ↓reduceIte]
  unfold xorFin
  have hfilt_eq : ∀ ei : Fin (allElemMechs (r := r) (d := d) layers).length,
      (S ei && (s1Hypergraph hD hr layers).memE ⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩ ei) =
      (S ei && s1SimDet layers (singleXF (allS1Locs D r m d)[((allElemMechs (r := r) (d := d) layers)[ei.val]).1.val] ((allElemMechs (r := r) (d := d) layers)[ei.val]).2) t b fi) := by
    intro ei
    congr 1
    apply Bool.eq_iff_iff.mpr
    unfold FinHypergraph.memE
    rw [List.contains_iff_mem]
    have hiff := mem_mechVerts_int_iff layers ((allS1Locs D r m d)[((allElemMechs (r := r) (d := d) layers)[ei.val]).1.val]) ((allElemMechs (r := r) (d := d) layers)[ei.val]).2 vi
    rw [hdet_v] at hiff; exact hiff
  congr 1; apply List.map_congr_left; intro ei _; exact hfilt_eq ei

/-- Horizontal `rx2` coordinate of any vertex `v` in `s1Hypergraph` (for boundary vertex `bdry(vi)`, same `rx2` as `vi`). -/
def vertRx2 {D r m d : Nat} (v : Fin (s1NumVerts D r m d)) : Nat :=
  if hv : v.val < s1NumInt D r m d then
    ((allZFaces d)[((allIntDets D r m d)[v.val]).2.2.val]).rx2
  else
    ((allZFaces d)[((allIntDets D r m d)[v.val - s1NumInt D r m d]'(by have := v.isLt; unfold s1NumVerts s1NumInt at *; omega)).2.2.val]).rx2

/-- Every hyperedge in `s1Hypergraph` has horizontal span `|vertRx2 v1 - vertRx2 v2| ≤ 4`! -/
theorem s1Hypergraph_rx2_span {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (layers : Fin D → TransversalMatching m)
    (ei : Fin (allElemMechs (r := r) (d := d) layers).length) (v1 v2 : Fin (s1NumVerts D r m d))
    (h1 : v1 ∈ (s1Hypergraph hD hr layers).verts ei) (h2 : v2 ∈ (s1Hypergraph hD hr layers).verts ei) :
    vertRx2 v1 ≤ vertRx2 v2 + 4 ∧ vertRx2 v2 ≤ vertRx2 v1 + 4 := by
  let mp := (allElemMechs (r := r) (d := d) layers)[ei.val]
  let loc := (allS1Locs D r m d)[mp.1.val]
  have hbox_v : ∀ v, v ∈ (s1Hypergraph hD hr layers).verts ei →
      2 * locXMin loc ≤ vertRx2 v + 1 ∧ vertRx2 v ≤ 2 * locXMin loc + 3 := by
    intro v hv
    by_cases hvlt : v.val < s1NumInt D r m d
    · let vi : Fin (s1NumInt D r m d) := ⟨v.val, hvlt⟩
      have hdet := (mem_mechVerts_int_iff layers loc mp.2 vi).mp hv
      unfold vertRx2; rw [dite_eq_left hvlt]
      let det := (allIntDets D r m d)[v.val]
      have hdet' : s1SimDet layers (singleXF loc mp.2) det.1 det.2.1 det.2.2 = true := hdet
      have hb := (single_det_box layers loc mp.2).2 det.1 det.2.1 det.2.2 hdet'
      exact ⟨hb.1, hb.2.1⟩
    · have hv_int := mem_mechVerts_bdry_imp layers loc mp.2 v hvlt hv
      have hvsub : v.val - s1NumInt D r m d < s1NumInt D r m d := by
        have := v.isLt; unfold s1NumVerts at this; omega
      let vi : Fin (s1NumInt D r m d) := ⟨v.val - s1NumInt D r m d, hvsub⟩
      have hdet := (mem_mechVerts_int_iff layers loc mp.2 vi).mp hv_int
      unfold vertRx2; rw [dite_eq_right hvlt]
      let det := (allIntDets D r m d)[v.val - s1NumInt D r m d]
      have hdet' : s1SimDet layers (singleXF loc mp.2) det.1 det.2.1 det.2.2 = true := hdet
      have hb := (single_det_box layers loc mp.2).2 det.1 det.2.1 det.2.2 hdet'
      exact ⟨hb.1, hb.2.1⟩
  have b1 := hbox_v v1 h1
  have b2 := hbox_v v2 h2
  omega

/-- If `HReach H E_star u v`, then `vertRx2 v ≤ vertRx2 u + 4 * |E_star|`! -/
theorem hreach_rx2_dist {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (layers : Fin D → TransversalMatching m)
    (E_star : Fin (allElemMechs (r := r) (d := d) layers).length → Bool)
    (u v : Fin (s1NumVerts D r m d))
    (hreach : HReach (s1Hypergraph hD hr layers) E_star u v) :
    vertRx2 v ≤ vertRx2 u + 4 * ((List.finRange _).filter E_star).length := by
  -- Strong induction on the number of edges in `E_star` (or simple path without repeated edges!)
  -- Even cleaner: induct on `HReach` tracking the set of used edges, or bound `vertRx2 v - vertRx2 u` by shortest path length `≤ |E_star|`!
  let H := s1Hypergraph (d := d) hD hr layers
  have hgen : ∀ (k : Nat) (F : Fin (allElemMechs (r := r) (d := d) layers).length → Bool),
      ((List.finRange _).filter F).length ≤ k →
      ∀ x y, HReach H F x y → vertRx2 y ≤ vertRx2 x + 4 * ((List.finRange _).filter F).length := by
    intro k
    induction k with
    | zero =>
      intro F hF x y hrch
      have hnone : ∀ e, F e = false := by
        intro e; cases hFe : F e
        · rfl
        · exfalso
          have hm : e ∈ (List.finRange _).filter F := List.mem_filter.mpr ⟨List.mem_finRange e, hFe⟩
          have := List.length_pos_of_mem hm; omega
      -- With `F = false`, `HReach H F x y` implies `x = y`!
      have hxy : x = y := by
        induction hrch with
        | refl => rfl
        | @step _ _ e _ hFe _ _ _ => rw [hnone e] at hFe; cases hFe
      subst hxy; omega
    | succ k' ih =>
      intro F hF x y hrch
      by_cases hxy : x = y
      · subst hxy; omega
      · -- Peel off the LAST edge `e` on a path from `x` to `y`!
        have hfirst_hit : ∀ (a b : Fin (s1NumVerts D r m d)) (e_t : Fin (allElemMechs (r := r) (d := d) layers).length),
            HReach H F a b →
            HReach H (fun e' => F e' && (e' != e_t)) a b ∨
            ∃ z ∈ H.verts e_t, HReach H (fun e' => F e' && (e' != e_t)) a z := by
          intro a b e_t h_ab
          induction h_ab with
          | refl => exact Or.inl (HReach.refl a)
          | @step w c e h_aw hFe hw hc ih_aw =>
            rcases ih_aw with h_not | ⟨z, hz, h_az⟩
            · by_cases hee : e = e_t
              · subst hee; exact Or.inr ⟨w, hw, h_not⟩
              · exact Or.inl (HReach.step h_not (by simp [hFe, hee]) hw hc)
            · exact Or.inr ⟨z, hz, h_az⟩
        -- Now extract the last edge `e` of `hrch : HReach H F x y` (since `x ≠ y`):
        have hlast : ∃ e w, F e = true ∧ w ∈ H.verts e ∧ y ∈ H.verts e ∧ HReach H F x w := by
          cases hrch with
          | refl => exact False.elim (hxy rfl)
          | @step w _ e h_xw hFe hw hy => exact ⟨e, w, hFe, hw, hy, h_xw⟩
        obtain ⟨e, w, hFe, hw, hy, h_xw⟩ := hlast
        obtain ⟨z, hz, hreach_xz⟩ : ∃ z ∈ H.verts e, HReach H (fun e' => F e' && (e' != e)) x z := by
          rcases hfirst_hit x w e h_xw with h_not | ⟨z, hz, h_xz⟩
          · exact ⟨w, hw, h_not⟩
          · exact ⟨z, hz, h_xz⟩
        let F' : Fin (allElemMechs (r := r) (d := d) layers).length → Bool := fun e' => F e' && (e' != e)
        have hF'_lt : ((List.finRange _).filter F').length + 1 = ((List.finRange _).filter F).length := by
          have hnot_mem : e ∉ (List.finRange _).filter F' := by
            simp [F']
          have hsub : ∀ e' ∈ e :: (List.finRange _).filter F', e' ∈ (List.finRange _).filter F := by
            intro e' he'
            simp only [List.mem_cons, List.mem_filter, List.mem_finRange, true_and, F', Bool.and_eq_true, bne_iff_ne] at he' ⊢
            rcases he' with rfl | ⟨h1, _⟩
            · exact hFe
            · exact h1
          have hsup : ∀ e' ∈ (List.finRange _).filter F, e' ∈ e :: (List.finRange _).filter F' := by
            intro e' he'
            simp only [List.mem_filter, List.mem_finRange, true_and] at he'
            simp only [List.mem_cons, List.mem_filter, List.mem_finRange, true_and, F', Bool.and_eq_true, bne_iff_ne]
            by_cases h : e' = e
            · exact Or.inl h
            · exact Or.inr ⟨he', h⟩
          have hnd_cons : (e :: (List.finRange _).filter F').Nodup :=
            List.nodup_cons.mpr ⟨hnot_mem, (List.nodup_finRange _).filter F'⟩
          have h1 := length_subset_le _ _ hnd_cons hsub
          have h2 := length_subset_le _ _ ((List.nodup_finRange _).filter F) hsup
          simp only [List.length_cons] at h1 h2
          omega
        have hih := ih F' (by omega) x z hreach_xz
        have hspan := s1Hypergraph_rx2_span hD hr layers e z y hz hy
        omega
  exact hgen ((List.finRange _).filter E_star).length E_star (Nat.le_refl _) u v hreach

/-- Anchor vertex list for logical observable `Z_{L, j}`:
    all interior detectors `(t, b, fi)` with `b ∈ backwardConeUnion layers j 0` and `f.rx2 ≤ 3`. -/
def s1Anchor {D r m d : Nat} (layers : Fin D → TransversalMatching m) (j : Fin m) :
    List (Fin (s1NumVerts D r m d)) :=
  ((List.finRange (s1NumInt D r m d)).filter (fun vi =>
    let (_, b, fi) := (allIntDets D r m d)[vi.val]
    backwardConeUnion layers j 0 b && decide (((allZFaces d)[fi.val]).rx2 ≤ 3))).map
    (fun vi => ⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩)

/-- Upper bound on anchor list size: `|s1Anchor layers j| ≤ (D * r + 1) * 2^D * (2 * d)`. -/
theorem s1Anchor_length_le {D r m d : Nat} (hd : 3 ≤ d)
    (layers : Fin D → TransversalMatching m) (j : Fin m) :
    (s1Anchor (r := r) (d := d) layers j).length ≤ (D * r + 1) * 2 ^ D * (2 * d) := by
  unfold s1Anchor
  rw [List.length_map]
  let bs := (List.finRange m).filter (backwardConeUnion layers j 0)
  let fs := (List.finRange (allZFaces d).length).filter (fun fi => decide (((allZFaces d)[fi.val]).rx2 ≤ 3))
  let cand : List (IntDet D r m d) :=
    (List.finRange (D * r + 1)).flatMap (fun t => bs.flatMap (fun b => fs.map (fun fi => (t, b, fi))))
  have hle1 : ((List.finRange (s1NumInt D r m d)).filter (fun vi =>
      let (_, b, fi) := (allIntDets D r m d)[vi.val]
      backwardConeUnion layers j 0 b && decide (((allZFaces d)[fi.val]).rx2 ≤ 3))).length ≤ cand.length := by
    apply length_filter_le_of_inj (List.finRange _) _ cand (fun vi => (allIntDets D r m d)[vi.val]) (List.nodup_finRange _)
    · intro vi _ hfilt
      rcases hEq : (allIntDets D r m d)[vi.val] with ⟨t, b, fi⟩
      simp only [hEq, Bool.and_eq_true] at hfilt
      dsimp only [cand]
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, bs, fs, List.mem_filter]
      exact ⟨t, b, hfilt.1, fi, hfilt.2, rfl⟩
    · intro v1 _ v2 _ _ _ heq
      exact nodup_getElem_inj (allIntDets D r m d) (nodup_allIntDets D r m d) v1 v2 heq
  have hfs_le : fs.length ≤ 2 * d := by
    -- Every `f` with `f.rx2 ≤ 3` has `f.rx2 ∈ {1, 3}` (2 values) and `f.ry2s / 2 ∈ [0..d]` (`d + 1 ≤ 2 * d` values,Wait: `2 * (d + 1)`? Wait: `f.ry2s` has `(x+y)%2=0`, so at `rx2 = 1` (`x = 0`), `y` is even, at most `(d + 1) / 2` bulk + 1 top ≤ `d`, and at `rx2 = 3` (`x = 1`), `y` is odd, at most `(d - 1) / 2` bulk + 1 bot ≤ `d` -> total `≤ 2 * d`!)
    -- Even simpler: inject `fi ∈ fs` into `(f.rx2 / 2, f.ry2s / 2)` where `rx2 / 2 ∈ [0..1]` and `ry2s / 2 ∈ [0..d]` -> size `2 * (d + 1) ≤ 3 * d` (Wait: let's check `f.ry2s / 2 ≤ d`!).
    -- For `f ∈ allZFaces d`: `f.ry2s ∈ {0, 2*y + 2 (y < d - 1), 2 * d}`, so `f.ry2s ≤ 2 * d`, and `f.ry2s % 2 = 0`!
    -- Wait: can `f.rx2 = 1` have `f.ry2s = 0`? NO! Bot faces have `rx2 = 4*i + 3 ≥ 3`!
    -- Can `f.rx2 = 3` have `f.ry2s = 2*d`? NO! Top faces have `rx2 = 4*i + 1` (`% 4 = 1`, while `3 % 4 = 3`)!
    -- So for `rx2 = 1`, `ry2s / 2 ∈ [1..d]` (`d` values); for `rx2 = 3`, `ry2s / 2 ∈ [0..d-1]` (`d` values)!
    -- That gives `fs.length ≤ 2 * d` EXACTLY!
    let fc := [0, 1].flatMap (fun rx => (List.range d).map (fun ry => (rx, ry)))
    have hfc_len : fc.length = 2 * d := by simp [fc, List.length_flatMap, List.length_map, List.length_range]; omega
    rw [← hfc_len]
    let fkey (fi : Fin (allZFaces d).length) : Nat × Nat :=
      let f := (allZFaces d)[fi.val]
      if f.rx2 = 1 then (0, f.ry2s / 2 - 1) else (1, f.ry2s / 2)
    apply length_filter_le_of_inj (List.finRange _) _ fc fkey (List.nodup_finRange _)
    · intro fi _ hrx
      have hrx' : ((allZFaces d)[fi.val]).rx2 ≤ 3 := decide_eq_true_eq.mp hrx
      have hpar := allZFaces_parity fi
      have hmem : (allZFaces d)[fi.val] ∈ allZFaces d := List.getElem_mem fi.isLt
      generalize hf_eq : (allZFaces d)[fi.val] = f at hrx' hpar hmem ⊢
      unfold allZFaces at hmem
      simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap, List.mem_map, List.mem_range] at hmem
      dsimp only [fkey, fc]; rw [hf_eq]
      simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, List.mem_range]
      rcases hmem with (⟨x, hx, y, hy, hif⟩ | ⟨i, hi, hbot⟩) | ⟨i, hi, htop⟩
      · split at hif
        · have heq := Option.some.inj hif; rw [← heq] at hrx' ⊢; dsimp only at hrx' ⊢
          by_cases hx0 : x = 0
          · subst hx0; simp only [↓reduceIte]; exact ⟨0, Or.inl rfl, y, by omega, by congr 1; omega⟩
          · have : 2 * x + 1 ≠ 1 := by omega
            simp only [this, ↓reduceIte]; exact ⟨1, Or.inr rfl, y + 1, by omega, by congr 1; omega⟩
        · cases hif
      · rw [← hbot] at hrx' ⊢; dsimp only at hrx' ⊢
        have : 4 * i + 3 ≠ 1 := by omega
        simp only [this, ↓reduceIte]; exact ⟨1, Or.inr rfl, 0, by omega, rfl⟩
      · rw [← htop] at hrx' ⊢; dsimp only at hrx' ⊢
        have hi0 : i = 0 := by omega
        subst hi0; simp only [↓reduceIte]; exact ⟨0, Or.inl rfl, d - 1, by omega, by congr 1; omega⟩
    · intro f1 _ f2 _ hr1 hr2 hkeq
      have hrx1 : ((allZFaces d)[f1.val]).rx2 ≤ 3 := decide_eq_true_eq.mp hr1
      have hrx2 : ((allZFaces d)[f2.val]).rx2 ≤ 3 := decide_eq_true_eq.mp hr2
      have hp1 := allZFaces_parity f1; have hp2 := allZFaces_parity f2
      have hmem1 : (allZFaces d)[f1.val] ∈ allZFaces d := List.getElem_mem f1.isLt
      have hmem2 : (allZFaces d)[f2.val] ∈ allZFaces d := List.getElem_mem f2.isLt
      have hry_pos : ∀ f ∈ allZFaces d, f.rx2 = 1 → 2 ≤ f.ry2s := by
        intro f hm h1; unfold allZFaces at hm
        simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap, List.mem_map, List.mem_range] at hm
        rcases hm with (⟨x, _, y, _, hif⟩ | ⟨i, _, hbot⟩) | ⟨i, _, htop⟩
        · split at hif
          · have heq := Option.some.inj hif; rw [← heq] at h1 ⊢; dsimp only at h1 ⊢; omega
          · cases hif
        · rw [← hbot] at h1; dsimp only at h1; omega
        · rw [← htop] at h1 ⊢; dsimp only at h1 ⊢; omega
      have hfeq : (allZFaces d)[f1.val] = (allZFaces d)[f2.val] := by
        dsimp only [fkey] at hkeq
        cases hf1 : (allZFaces d)[f1.val] with | mk x1 y1 =>
        cases hf2 : (allZFaces d)[f2.val] with | mk x2 y2 =>
        rw [hf1] at hrx1 hp1 hmem1 hkeq; rw [hf2] at hrx2 hp2 hmem2 hkeq
        dsimp only at hrx1 hrx2 hp1 hp2 hkeq
        by_cases hx1 : x1 = 1 <;> by_cases hx2 : x2 = 1
        · simp only [hx1, hx2, ↓reduceIte, Prod.mk.injEq] at hkeq
          have hy1 := hry_pos _ hmem1 hx1; have hy2 := hry_pos _ hmem2 hx2
          dsimp only at hy1 hy2
          congr 1 <;> omega
        · simp only [hx1, hx2, ↓reduceIte, Prod.mk.injEq] at hkeq; omega
        · simp only [hx1, hx2, ↓reduceIte, Prod.mk.injEq] at hkeq; omega
        · simp only [hx1, hx2, ↓reduceIte, Prod.mk.injEq] at hkeq
          congr 1 <;> omega
      exact nodup_getElem_inj (allZFaces d) (nodup_allZFaces d) f1 f2 hfeq
  have hbs_le : bs.length ≤ 2 ^ D := by
    have := backwardConeUnion_card_le layers j 0 (Nat.zero_le D)
    simpa [bs] using this
  have hcand_len : cand.length = (D * r + 1) * (bs.length * fs.length) := by
    have hflat_const : ∀ {α β : Type} (l : List α) (f : α → List β) (c : Nat),
        (∀ a ∈ l, (f a).length = c) → (l.flatMap f).length = l.length * c := by
      intro α β l f c hc
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
            hc a (by simp), ih (fun x hx => hc x (by simp [hx])), Nat.add_comm]
    dsimp only [cand]
    rw [hflat_const _ _ (bs.length * fs.length)]
    · simp [List.length_finRange]
    · intro t _
      rw [hflat_const _ _ fs.length]
      intro b _; simp [List.length_map]
  refine Nat.le_trans hle1 ?_
  rw [hcand_len, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left (D * r + 1) hbs_le) hfs_le

/-- **Interior-Connected Component Reduction (`logical_failure_implies_hyperpath`)**:
    If `M_sol` is a valid HUF local F₂ solution for `cfg` and logical failure occurs on `Z_{L, j}`,
    then there exist `v0 ∈ s1Anchor layers j` and `b` such that:
    (1) `HReach H (M_sol || errEdge) v0 b`, and
    (2) every `E_star` with `HReach H E_star v0 b` has `|E_star| ≥ d_min` where `d_min = if d = 3 then 1 else (d - 3) / 2`. -/
theorem logical_failure_implies_hyperpath {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (layers : Fin D → TransversalMatching m)
    (cfg : S1TCNotLoc D r m d → Pauli2)
    (M_sol : Fin (allElemMechs (r := r) (d := d) layers).length → Bool) (j : Fin m)
    (hvalid : isValidHUFSolution hD hr layers cfg M_sol)
    (hfail : hufLogicalFailure hd layers cfg M_sol j) :
    ∃ v0 ∈ s1Anchor layers j, ∃ b : Fin (s1NumVerts D r m d),
      HReach (s1Hypergraph hD hr layers) (fun e => M_sol e || s1ErrEdge layers cfg e) v0 b ∧
      ∀ E_star : Fin (allElemMechs (r := r) (d := d) layers).length → Bool,
        HReach (s1Hypergraph hD hr layers) E_star v0 b →
        (if d = 3 then 1 else (d - 3) / 2) ≤ ((List.finRange _).filter E_star).length := by
  let H := s1Hypergraph (d := d) hD hr layers
  let B := s1Bdry D r m d
  let N := s1ErrEdge layers cfg
  let R : Fin (allElemMechs (r := r) (d := d) layers).length → Bool := fun e => xor (M_sol e) (N e)
  -- Step 1: `R` has zero interior syndrome and `edgeSetLogZ R j 0 = true`!
  have hR_sub : ∀ e, R e = true → (M_sol e || N e) = true := by
    intro e he; cases h1 : M_sol e <;> cases h2 : N e <;> simp_all [R]
  have hR_syn : ∀ vi : Fin (s1NumInt D r m d),
      syndrome H B R ⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩ = false := by
    intro vi
    have hnotB : B ⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩ = false := by
      unfold B s1Bdry; exact decide_eq_false (by show ¬ s1NumInt D r m d ≤ vi.val; have := vi.isLt; omega)
    have hMs := hvalid.2 ⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩ hnotB
    have hR_xor : ∀ v, syndrome H B R v = xor (syndrome H B M_sol v) (syndrome H B N v) := by
      intro v
      by_cases hBv : B v = true
      · simp [syndrome, hBv]
      · have hBf : B v = false := by cases h : B v <;> simp_all
        have h1 : ∀ (S : Fin (allElemMechs (r := r) (d := d) layers).length → Bool),
            syndrome H B S v = xorFin (fun e => S e && H.memE v e) := by
          intro S; unfold syndrome; simp only [hBf, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [h1 R, h1 M_sol, h1 N, ← xorFin_xor]
        congr 1; funext e; simp only [R]
        cases M_sol e <;> cases N e <;> cases H.memE v e <;> rfl
    rw [hR_xor, hMs]; cases syndrome H B N _ <;> rfl
  have hR_log0 : edgeSetLogZ layers R j ⟨0, by omega⟩ = true := by
    have hlog_N := errEdge_logZ_eq hD hr hd hodd layers cfg j ⟨0, by omega⟩
    have hR_log_xor : edgeSetLogZ layers R j ⟨0, by omega⟩ =
        xor (edgeSetLogZ layers M_sol j ⟨0, by omega⟩) (edgeSetLogZ layers N j ⟨0, by omega⟩) := by
      unfold edgeSetLogZ; rw [← xorFin_xor]; congr 1; funext e; simp only [R]
      cases M_sol e <;> cases N e <;> cases mechLogZ layers e j ⟨0, by omega⟩ <;> rfl
    rw [hR_log_xor, hlog_N]
    unfold hufLogicalFailure at hfail
    cases h1 : edgeSetLogZ layers M_sol j ⟨0, by omega⟩ <;>
      cases h2 : s1SimLogZ layers (fun l => (cfg l).xBits) j ⟨0, by omega⟩ <;> simp_all
  -- Step 2: Peel off connected components of `R` to find a single connected component `R* ⊆ R`
  -- with `edgeSetLogZ R* j 0 = true` and `syndrome H B R* vi = false` for all interior `vi`!
  have hcomp_exists : ∀ (k : Nat) (Q : Fin (allElemMechs (r := r) (d := d) layers).length → Bool),
      ((List.finRange _).filter Q).length ≤ k →
      (∀ e, Q e = true → R e = true) →
      (∀ vi : Fin (s1NumInt D r m d), syndrome H B Q ⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩ = false) →
      edgeSetLogZ layers Q j ⟨0, by omega⟩ = true →
      ∃ Rstar : Fin (allElemMechs (r := r) (d := d) layers).length → Bool,
        (∀ e, Rstar e = true → R e = true) ∧
        (∀ vi : Fin (s1NumInt D r m d), syndrome H B Rstar ⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩ = false) ∧
        edgeSetLogZ layers Rstar j ⟨0, by omega⟩ = true ∧
        (∀ e1 e2, Rstar e1 = true → Rstar e2 = true → ∀ v1 ∈ H.verts e1, ∀ v2 ∈ H.verts e2, HReach H Rstar v1 v2) := by
    intro k
    induction k with
    | zero =>
      intro Q hQ _ _ hlogQ
      exfalso
      obtain ⟨e, he⟩ := xorFin_eq_true_exists _ hlogQ
      simp only [Bool.and_eq_true] at he
      have hm : e ∈ (List.finRange _).filter Q := List.mem_filter.mpr ⟨List.mem_finRange e, he.1⟩
      have := List.length_pos_of_mem hm; omega
    | succ k' ih =>
      intro Q hQ hQsub hQsyn hQlog
      obtain ⟨e_seed, he_seed⟩ := xorFin_eq_true_exists _ hQlog
      simp only [Bool.and_eq_true] at he_seed
      have hne_seed := H.verts_nonempty e_seed
      obtain ⟨u_seed, hu_seed⟩ : ∃ u, u ∈ H.verts e_seed := by
        cases hvs : H.verts e_seed with
        | nil => exact False.elim (hne_seed hvs)
        | cons u _ => exact ⟨u, by simp⟩
      -- Connected component `C` of `Q` containing `u_seed`:
      letI : DecidablePred (fun v => HReach H Q u_seed v) := fun _ => Classical.propDecidable _
      let C : Fin (allElemMechs (r := r) (d := d) layers).length → Bool := fun e => Q e && decide (∃ v ∈ H.verts e, HReach H Q u_seed v)
      let Q' : Fin (allElemMechs (r := r) (d := d) layers).length → Bool := fun e => Q e && !(C e)
      have hQ_split : ∀ e, Q e = xor (C e) (Q' e) := by
        intro e; dsimp only [C, Q']
        cases Q e <;> cases decide (∃ v ∈ H.verts e, HReach H Q u_seed v) <;> rfl
      have hC_reach : ∀ e, C e = true → ∀ v ∈ H.verts e, HReach H C u_seed v := by
        have hQC : ∀ x, HReach H Q u_seed x → HReach H C u_seed x := by
          intro x hrch
          induction hrch with
          | refl => exact HReach.refl u_seed
          | @step w c e h_uw hQe hw hc ih_w =>
            have hCe : C e = true := by
              simp only [C, hQe, Bool.true_and, decide_eq_true_eq]
              exact ⟨w, hw, h_uw⟩
            exact HReach.step ih_w hCe hw hc
        intro e hCe v hv
        simp only [C, Bool.and_eq_true, decide_eq_true_eq] at hCe
        obtain ⟨w, hw, huw⟩ := hCe.2
        exact hQC v (HReach.step huw hCe.1 hw hv)
      have hC_syn : ∀ vi : Fin (s1NumInt D r m d),
          syndrome H B C ⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩ = false := by
        intro vi
        let v : Fin (s1NumVerts D r m d) := ⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩
        by_cases hrv : HReach H Q u_seed v
        · -- Every `Q`-edge incident to `v` is in `C`, so `syndrome C v = syndrome Q v = false`!
          have hsyn := hQsyn vi
          unfold syndrome at hsyn ⊢
          by_cases hBv : B v = true
          · dsimp only [v] at hBv; simp [hBv]
          · dsimp only [v] at hBv; simp only [hBv, Bool.false_eq_true, ↓reduceIte] at hsyn ⊢
            rw [← hsyn]; congr 1; apply List.map_congr_left; intro e _
            cases hQe : Q e
            · simp [C, hQe]
            · cases hcv : H.memE v e
              · simp
              · simp only [C, hQe, Bool.true_and, Bool.and_true, decide_eq_true_eq]
                exact ⟨v, List.contains_iff_mem.mp hcv, hrv⟩
        · -- NO `Q`-edge incident to `v` is in `C`, so `syndrome C v = false`!
          have hall_false : ∀ e : Fin (allElemMechs (r := r) (d := d) layers).length,
              (C e && H.memE v e) = false := by
            intro e
            cases hCe : C e
            · rfl
            · cases hcv : H.memE v e
              · rfl
              · exfalso
                have hv_mem := List.contains_iff_mem.mp hcv
                have hCv := hC_reach e hCe v hv_mem
                have hQv : HReach H Q u_seed v := HReach.mono (fun e' h => (Bool.and_eq_true _ _ |>.mp h).1) hCv
                exact hrv hQv
          unfold syndrome; split
          · rfl
          · have hmap : List.map (fun e => C e && H.memE v e) (List.finRange _) = List.map (fun _ => false) (List.finRange _) :=
              List.map_congr_left (fun e _ => hall_false e)
            rw [hmap]; exact xorFin_false
      by_cases hC_log : edgeSetLogZ layers C j ⟨0, by omega⟩ = true
      · refine ⟨C, fun e hCe => hQsub e (Bool.and_eq_true _ _ |>.mp hCe).1, hC_syn, hC_log, ?_⟩
        intro e1 e2 h1 h2 v1 hv1 v2 hv2
        have h1' := hC_reach e1 h1 v1 hv1
        have h2' := hC_reach e2 h2 v2 hv2
        exact HReach.trans (HReach.symm h1') h2'
      · -- `C` has `logZ = false`, so `Q' = Q \ C` has `logZ = true`, strictly fewer edges, and zero interior syndrome!
        have hC_logf : edgeSetLogZ layers C j ⟨0, by omega⟩ = false := by
          cases h : edgeSetLogZ layers C j ⟨0, by omega⟩ <;> simp_all
        have hQ'_log : edgeSetLogZ layers Q' j ⟨0, by omega⟩ = true := by
          have hxor : edgeSetLogZ layers Q j ⟨0, by omega⟩ =
              xor (edgeSetLogZ layers C j ⟨0, by omega⟩) (edgeSetLogZ layers Q' j ⟨0, by omega⟩) := by
            unfold edgeSetLogZ; rw [← xorFin_xor]; congr 1; funext e; rw [hQ_split e]
            cases C e <;> cases Q' e <;> cases mechLogZ layers e j ⟨0, by omega⟩ <;> rfl
          rw [hxor, hC_logf, Bool.false_xor] at hQlog; exact hQlog
        have hQ'_syn : ∀ vi : Fin (s1NumInt D r m d),
            syndrome H B Q' ⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩ = false := by
          intro vi
          let v : Fin (s1NumVerts D r m d) := ⟨vi.val, by show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩
          have hnotB : B v = false := by unfold B s1Bdry; exact decide_eq_false (by show ¬ s1NumInt D r m d ≤ vi.val; have := vi.isLt; omega)
          have hsyn_xor : syndrome H B Q v = xor (syndrome H B C v) (syndrome H B Q' v) := by
            have h1 : ∀ (S : Fin (allElemMechs (r := r) (d := d) layers).length → Bool),
                syndrome H B S v = xorFin (fun e => S e && H.memE v e) := by
              intro S; unfold syndrome; simp only [hnotB, Bool.false_eq_true, ↓reduceIte]; rfl
            rw [h1 Q, h1 C, h1 Q', ← xorFin_xor]; congr 1; funext e; rw [hQ_split e]
            cases C e <;> cases Q' e <;> cases H.memE v e <;> rfl
          have hq := hQsyn vi; have hc := hC_syn vi
          rw [hsyn_xor, hc, Bool.false_xor] at hq; exact hq
        have hC_seed : C e_seed = true := by
          simp only [C, he_seed.1, Bool.true_and, decide_eq_true_eq]
          exact ⟨u_seed, hu_seed, HReach.refl u_seed⟩
        have hQ'_len : ((List.finRange _).filter Q').length ≤ k' := by
          have hsub : ∀ e ∈ (List.finRange _).filter Q', e ∈ ((List.finRange _).filter Q).erase e_seed := by
            intro e he
            simp only [List.mem_filter, List.mem_finRange, true_and, Q', Bool.and_eq_true, Bool.not_eq_true'] at he
            have hne : e ≠ e_seed := fun h => by rw [h, hC_seed] at he; cases he.2
            exact (List.mem_erase_of_ne hne).mpr (List.mem_filter.mpr ⟨List.mem_finRange e, he.1⟩)
          have hle := length_subset_le _ _ ((List.nodup_finRange _).filter Q') hsub
          have hmem_s : e_seed ∈ (List.finRange _).filter Q := List.mem_filter.mpr ⟨List.mem_finRange e_seed, he_seed.1⟩
          have hpos : 0 < ((List.finRange _).filter Q).length := List.length_pos_of_mem hmem_s
          have her := List.length_erase_of_mem hmem_s
          omega
        exact ih Q' hQ'_len (fun e h => hQsub e (Bool.and_eq_true _ _ |>.mp h).1) hQ'_syn hQ'_log
  obtain ⟨Rstar, hRs_sub, hRs_syn, hRs_log0, hRs_conn⟩ :=
    hcomp_exists ((List.finRange _).filter R).length R (Nat.le_refl _) (fun _ h => h) hR_syn hR_log0
  -- Step 3: Apply `s1_column_telescoping` to `edgeSetXF layers Rstar`!
  have hRs_det0 : ∀ t b fi, s1SimDet layers (edgeSetXF layers Rstar) t b fi = false := by
    intro t b fi
    obtain ⟨vi_idx, hvi_lt, hvi_eq⟩ := List.mem_iff_getElem.mp (mem_allIntDets (t, b, fi))
    have hs := edgeSet_syndrome_eq_det hD hr layers Rstar ⟨vi_idx, hvi_lt⟩
    simp only [hvi_eq] at hs
    rw [← hs]; exact hRs_syn ⟨vi_idx, hvi_lt⟩
  have hRs_col_eq : ∀ x : Nat, (hx : x < d) → edgeSetLogZ layers Rstar j ⟨x, hx⟩ = true := by
    intro x; induction x with
    | zero => intro _; exact hRs_log0
    | succ x' ih =>
      intro hx
      have htele := s1_column_telescoping hD hr hd hodd layers
        (s1SimMeasZ layers (edgeSetXF layers Rstar)) (s1SimReadout layers (edgeSetXF layers Rstar)) j x' hx
      have hz_rhs : xorFin (fun t : Fin (D * r + 1) => xorFin (fun b : Fin m => xorFin (fun fi : Fin (allZFaces d).length =>
          decide (((allZFaces d)[fi.val]).rx2 = 2 * x' + 1) && coneParity layers j (detLayerIdx D r t.val) b &&
          s1SimDet layers (edgeSetXF layers Rstar) t b fi))) = false := by
        have : ∀ t b fi, (decide (((allZFaces d)[fi.val]).rx2 = 2 * x' + 1) && coneParity layers j (detLayerIdx D r t.val) b &&
            s1SimDet layers (edgeSetXF layers Rstar) t b fi) = false := by
          intro t b fi; rw [hRs_det0 t b fi]; simp
        simp only [this, xorFin_false]
      change xor (s1SimLogZ layers (edgeSetXF layers Rstar) j ⟨x', by omega⟩)
                 (s1SimLogZ layers (edgeSetXF layers Rstar) j ⟨x' + 1, hx⟩) =
        xorFin (fun t : Fin (D * r + 1) => xorFin (fun b : Fin m => xorFin (fun fi : Fin (allZFaces d).length =>
          decide (((allZFaces d)[fi.val]).rx2 = 2 * x' + 1) && coneParity layers j (detLayerIdx D r t.val) b &&
          s1SimDet layers (edgeSetXF layers Rstar) t b fi))) at htele
      rw [(edgeSetXF_sim layers Rstar).2, (edgeSetXF_sim layers Rstar).2, hz_rhs, ih (by omega)] at htele
      cases h : edgeSetLogZ layers Rstar j ⟨x' + 1, hx⟩ <;> simp_all
  -- Pick `e0 ∈ Rstar` with `mechLogZ e0 j 0 = true` and `e1 ∈ Rstar` with `mechLogZ e1 j (d - 1) = true`!
  obtain ⟨e0, he0⟩ := xorFin_eq_true_exists _ hRs_log0
  simp only [Bool.and_eq_true] at he0
  obtain ⟨e1, he1⟩ := xorFin_eq_true_exists _ (hRs_col_eq (d - 1) (by omega))
  simp only [Bool.and_eq_true] at he1
  -- Step 4: Find `v0 ∈ H.verts e0` with `v0 ∈ s1Anchor layers j` using `s1_column_telescoping` at `x0 = 0` or `x0 = 1`!
  let mp0 := (allElemMechs (r := r) (d := d) layers)[e0.val]
  let loc0 := (allS1Locs D r m d)[mp0.1.val]
  have hv0_exists : ∃ v0 ∈ H.verts e0, v0 ∈ s1Anchor layers j ∧ vertRx2 v0 ≤ 3 := by
    have hlog0 : s1SimLogZ layers (singleXF loc0 mp0.2) j ⟨0, by omega⟩ = true := he0.2
    -- By `single_det_box`, `locXMin loc0 = 0`, so `s1SimLogZ` at column `2` is `false`!
    have hxmin0 : locXMin loc0 = 0 := by
      obtain ⟨y, hy⟩ := xorFin_eq_true_exists _ hlog0
      have hb := (single_det_box layers loc0 mp0.2).1 j (⟨0, by omega⟩, y) hy
      unfold inDataBox at hb; simp only at hb; omega
    have hlog2 : s1SimLogZ layers (singleXF loc0 mp0.2) j ⟨2, by omega⟩ = false := by
      cases h2 : s1SimLogZ layers (singleXF loc0 mp0.2) j ⟨2, by omega⟩
      · rfl
      · exfalso; obtain ⟨y, hy⟩ := xorFin_eq_true_exists _ h2
        have hb := (single_det_box layers loc0 mp0.2).1 j (⟨2, by omega⟩, y) hy
        unfold inDataBox at hb; simp only at hb; omega
    -- Either `log(0) ^^ log(1) = true` (at `x0 = 0`, `rx2 = 1`) OR `log(1) ^^ log(2) = true` (at `x0 = 1`, `rx2 = 3`)!
    have hex_det : ∃ (x0 : Nat) (hx0_lt : x0 + 1 < d), x0 ≤ 1 ∧
        xor (s1SimLogZ layers (singleXF loc0 mp0.2) j ⟨x0, by omega⟩)
            (s1SimLogZ layers (singleXF loc0 mp0.2) j ⟨x0 + 1, hx0_lt⟩) = true := by
      cases h1 : s1SimLogZ layers (singleXF loc0 mp0.2) j ⟨1, by omega⟩
      · exact ⟨0, by omega, by omega, by rw [hlog0, h1]; rfl⟩
      · exact ⟨1, by omega, by omega, by rw [h1, hlog2]; rfl⟩
    obtain ⟨x0, hx0_lt, hx0_le, hxor_t⟩ := hex_det
    have htele := s1_column_telescoping hD hr hd hodd layers
      (s1SimMeasZ layers (singleXF loc0 mp0.2)) (s1SimReadout layers (singleXF loc0 mp0.2)) j x0 hx0_lt
    change xor (s1SimLogZ layers (singleXF loc0 mp0.2) j ⟨x0, by omega⟩)
               (s1SimLogZ layers (singleXF loc0 mp0.2) j ⟨x0 + 1, hx0_lt⟩) = _ at htele
    rw [hxor_t] at htele
    obtain ⟨t, ht⟩ := xorFin_eq_true_exists _ htele.symm
    obtain ⟨b, hb⟩ := xorFin_eq_true_exists _ ht
    obtain ⟨fi, hfi⟩ := xorFin_eq_true_exists _ hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfi
    obtain ⟨vi_idx, hvi_lt, hvi_eq⟩ := List.mem_iff_getElem.mp (mem_allIntDets (t, b, fi))
    let v0 : Fin (s1NumVerts D r m d) := ⟨vi_idx, by show vi_idx < 2 * s1NumInt D r m d; unfold s1NumInt; omega⟩
    have hv0_mem_e0 : v0 ∈ H.verts e0 := by
      have h1 := (mem_mechVerts_int_iff layers loc0 mp0.2 ⟨vi_idx, hvi_lt⟩).mpr (by simp only [hvi_eq]; exact hfi.2)
      exact h1
    have hbc0 : backwardConeUnion layers j 0 b = true := by
      have hk_le : detLayerIdx D r t.val ≤ D := by
        unfold detLayerIdx; split
        · rename_i hlt; have := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr hlt; omega
        · exact Nat.le_refl D
      exact coneParity_le_zero layers j (detLayerIdx D r t.val) hk_le b hfi.1.2
    have hv0_anc : v0 ∈ s1Anchor layers j := by
      unfold s1Anchor; simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨vi_idx, hvi_lt⟩, by simp only [hvi_eq]; exact ⟨hbc0, by omega⟩, rfl⟩
    have hv0_rx2 : vertRx2 v0 ≤ 3 := by
      unfold vertRx2; simp only [v0, hvi_lt, ↓reduceDIte, hvi_eq]; omega
    exact ⟨v0, hv0_mem_e0, hv0_anc, hv0_rx2⟩
  obtain ⟨v0, hv0_e0, hv0_anc, hv0_rx2⟩ := hv0_exists
  -- Step 5: Split on `d = 3` vs `d ≥ 5`!
  by_cases hd3 : d = 3
  · simp only [hd3, ↓reduceIte]
    -- Since `|H.verts e0| ≥ 2` and `Nodup`, pick `b ∈ H.verts e0` with `b ≠ v0`!
    have hge2 := mechVerts_card_ge_two layers e0
    have hnd0 := H.verts_nodup e0
    obtain ⟨b, hb_e0, hb_ne⟩ : ∃ b ∈ H.verts e0, b ≠ v0 := by
      cases hvs : H.verts e0 with
      | nil => dsimp only [H, s1Hypergraph] at hvs; dsimp only at hge2; rw [hvs] at hge2; simp at hge2
      | cons a tl =>
        cases tl with
        | nil => dsimp only [H, s1Hypergraph] at hvs; dsimp only at hge2; rw [hvs] at hge2; simp at hge2
        | cons c rest =>
          rw [hvs, List.nodup_cons] at hnd0
          by_cases hav : a = v0
          · exact ⟨c, by simp, fun h => hnd0.1 (by simp [hav, h])⟩
          · exact ⟨a, by simp, hav⟩
    refine ⟨v0, hv0_anc, b, HReach.step (HReach.refl v0) (hR_sub e0 (hRs_sub e0 he0.1)) hv0_e0 hb_e0, ?_⟩
    intro E_star hreach
    cases hreach with
    | refl => exact False.elim (hb_ne rfl)
    | @step _ _ e _ hEe _ _ =>
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange e, hEe⟩)
  · simp only [hd3, ↓reduceIte]
    have hd5 : 5 ≤ d := by omega
    -- Find `v1 ∈ H.verts e1` with `vertRx2 v1 ≥ 2 * d - 5` using `s1_column_telescoping` at `x0 = d - 2` or `d - 3`!
    let mp1 := (allElemMechs (r := r) (d := d) layers)[e1.val]
    let loc1 := (allS1Locs D r m d)[mp1.1.val]
    have hv1_exists : ∃ v1 ∈ H.verts e1, 2 * d - 5 ≤ vertRx2 v1 := by
      have hlog_last : s1SimLogZ layers (singleXF loc1 mp1.2) j ⟨d - 1, by omega⟩ = true := he1.2
      have hxmin1 : d - 2 ≤ locXMin loc1 := by
        obtain ⟨y, hy⟩ := xorFin_eq_true_exists _ hlog_last
        have hb := (single_det_box layers loc1 mp1.2).1 j (⟨d - 1, by omega⟩, y) hy
        unfold inDataBox at hb; simp only at hb; omega
      have hlog_m3 : s1SimLogZ layers (singleXF loc1 mp1.2) j ⟨d - 3, by omega⟩ = false := by
        cases h3 : s1SimLogZ layers (singleXF loc1 mp1.2) j ⟨d - 3, by omega⟩
        · rfl
        · exfalso; obtain ⟨y, hy⟩ := xorFin_eq_true_exists _ h3
          have hb := (single_det_box layers loc1 mp1.2).1 j (⟨d - 3, by omega⟩, y) hy
          unfold inDataBox at hb; simp only at hb; omega
      have hex_det : ∃ (x0 : Nat) (hx0_lt : x0 + 1 < d), d - 3 ≤ x0 ∧
          xor (s1SimLogZ layers (singleXF loc1 mp1.2) j ⟨x0, by omega⟩)
              (s1SimLogZ layers (singleXF loc1 mp1.2) j ⟨x0 + 1, hx0_lt⟩) = true := by
        cases hm2 : s1SimLogZ layers (singleXF loc1 mp1.2) j ⟨d - 2, by omega⟩
        · refine ⟨d - 2, by omega, by omega, ?_⟩
          have hfin : (⟨d - 2 + 1, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := Fin.ext (by simp only; omega)
          rw [hfin, hm2, hlog_last]; rfl
        · refine ⟨d - 3, by omega, by omega, ?_⟩
          have hfin : (⟨d - 3 + 1, by omega⟩ : Fin d) = ⟨d - 2, by omega⟩ := Fin.ext (by simp only; omega)
          rw [hfin, hlog_m3, hm2]; rfl
      obtain ⟨x0, hx0_lt, hx0_ge, hxor_t⟩ := hex_det
      have htele := s1_column_telescoping hD hr hd hodd layers
        (s1SimMeasZ layers (singleXF loc1 mp1.2)) (s1SimReadout layers (singleXF loc1 mp1.2)) j x0 hx0_lt
      change xor (s1SimLogZ layers (singleXF loc1 mp1.2) j ⟨x0, by omega⟩)
                 (s1SimLogZ layers (singleXF loc1 mp1.2) j ⟨x0 + 1, hx0_lt⟩) = _ at htele
      rw [hxor_t] at htele
      obtain ⟨t, ht⟩ := xorFin_eq_true_exists _ htele.symm
      obtain ⟨b, hb⟩ := xorFin_eq_true_exists _ ht
      obtain ⟨fi, hfi⟩ := xorFin_eq_true_exists _ hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfi
      obtain ⟨vi_idx, hvi_lt, hvi_eq⟩ := List.mem_iff_getElem.mp (mem_allIntDets (t, b, fi))
      let v1 : Fin (s1NumVerts D r m d) := ⟨vi_idx, by show vi_idx < 2 * s1NumInt D r m d; unfold s1NumInt; omega⟩
      have hv1_mem_e1 : v1 ∈ H.verts e1 := by
        have h1 := (mem_mechVerts_int_iff layers loc1 mp1.2 ⟨vi_idx, hvi_lt⟩).mpr (by simp only [hvi_eq]; exact hfi.2)
        exact h1
      have hv1_rx2 : 2 * d - 5 ≤ vertRx2 v1 := by
        unfold vertRx2; simp only [v1, hvi_lt, ↓reduceDIte, hvi_eq]; omega
      exact ⟨v1, hv1_mem_e1, hv1_rx2⟩
    obtain ⟨v1, hv1_e1, hv1_rx2⟩ := hv1_exists
    have hreach_Rs : HReach H Rstar v0 v1 := hRs_conn e0 e1 he0.1 he1.1 v0 hv0_e0 v1 hv1_e1
    have hreach_MN : HReach H (fun e => M_sol e || N e) v0 v1 :=
      HReach.mono (fun e h => hR_sub e (hRs_sub e h)) hreach_Rs
    refine ⟨v0, hv0_anc, v1, hreach_MN, ?_⟩
    intro E_star hreach
    have hdist := hreach_rx2_dist hD hr layers E_star v0 v1 hreach
    omega

/-! ## Section 5: Main Theorem (`HUFTransversalCNOT.main_theorem`) -/

/-- **Main Theorem (Linear Effective Distance of Exact-Validity HUF on Non-Local Transversal-CNOT Circuits)**:
    Fix any integers `D ≥ 1` and `r ≥ 1`. There exist constants `p0(D, r) > 0` and `C_exp > 0`
    (so `c = 1 / C_exp > 0`, independent of `d, m`, transversal-CNOT pairing topology, local F₂
    tie-breaking, and noise distribution) such that for every `m ≥ 2`, odd `d ≥ 3`, arbitrary depth-`D`
    non-local transversal-CNOT circuit `layers` followed by `r` rounds per layer of the encoded
    McEwen–Bacon–Gidney S1 syndrome-extraction circuit, every circuit-level local stochastic Pauli
    noise model `(μ, cfg)` with parameter `0 ≤ p < p0`, every logical observable `Z_{L, j}`, and
    every exact-validity HUF decoder producing an arbitrary valid local F₂ solution `M_sol`:
      `ℙ[logical failure on Z_{L, j}] ≤ (p / p0)^⌈d / C_exp⌉`. -/
theorem main_theorem_impl {R : Type} [F : LinearOrderedField R]
    (D r : Nat) (hD : 1 ≤ D) (hr : 1 ≤ r) :
    ∃ (p0 : R), F.lt F.zero p0 ∧ ∃ (C_exp : Nat), 0 < C_exp ∧
      ∀ (m d : Nat), 2 ≤ m → (hd : 3 ≤ d) → d % 2 = 1 →
      ∀ (layers : Fin D → TransversalMatching m),
      ∀ {Ω : Type} (μ : FinProb Ω R) (cfg : Ω → S1TCNotLoc D r m d → Pauli2) (p : R),
        F.le F.zero p → F.lt p p0 →
        (∀ S : List (S1TCNotLoc D r m d), S.Nodup →
          F.le (prob μ (fun ω => ∀ loc ∈ S, (cfg ω loc).isFault = true)) (fPow p S.length)) →
      ∀ (j : Fin m),
      ∀ (M_sol : Ω → Fin (allElemMechs (r := r) (d := d) layers).length → Bool),
        (∀ ω ∈ μ.support, isValidHUFSolution hD hr layers (cfg ω) (M_sol ω)) →
      ∀ [DecidablePred (fun ω => hufLogicalFailure (r := r) (d := d) hd layers (cfg ω) (M_sol ω) j)],
        F.le (prob μ (fun ω => hufLogicalFailure (r := r) (d := d) hd layers (cfg ω) (M_sol ω) j))
             (fPow (fDiv p p0) ((d + C_exp - 1) / C_exp)) := by
  let A_coeff : Nat := 10 * 2 ^ D * (D * r + 1)
  have hA_pos : 0 < A_coeff := by
    have h1 : 0 < 2 ^ D := Nat.pow_pos (by omega)
    have h2 : 0 < D * r + 1 := by omega
    exact Nat.mul_pos (Nat.mul_pos (by omega) h1) h2
  let p0 : R := hufP0 R s1MaxDeg 36 3 1 A_coeff
  let C_exp : Nat := 5 * (4 * 36 + 1) * 3
  refine ⟨p0, hufP0_pos (by decide : 0 < s1MaxDeg) (by omega) (by omega) (by omega) hA_pos, C_exp, by omega, ?_⟩
  intro m d _hm hd hodd layers Ω μ cfg p hp0 hp_lt hloc j M_sol hvalid _
  let H := s1Hypergraph (r := r) (d := d) hD hr layers
  let B := s1Bdry D r m d
  let cm := s1CircuitFaultMap (r := r) (d := d) layers
  let locFault : Ω → Fin (allS1Locs D r m d).length → Bool :=
    fun ω li => (cfg ω ((allS1Locs D r m d)[li.val])).isFault
  let errEdge : Ω → Fin (allElemMechs (r := r) (d := d) layers).length → Bool :=
    fun ω => s1ErrEdge layers (cfg ω)
  -- Verify `errEdge ω e = true → inducedEdge cm (locFault ω) e = true`
  have hsub : ∀ ω ∈ μ.support, ∀ e, errEdge ω e = true → inducedEdge cm (locFault ω) e = true := by
    intro ω _ e he
    unfold inducedEdge
    rw [List.any_eq_true]
    let mp := (allElemMechs (r := r) (d := d) layers)[e.val]
    refine ⟨mp.1, List.mem_finRange mp.1, ?_⟩
    simp only [Bool.and_eq_true]
    constructor
    · -- `locFault ω mp.1 = true` because `(cfg ω loc).xBits = mp.2 ≠ (false, false)`!
      dsimp only [errEdge, s1ErrEdge] at he
      have hxb : (cfg ω ((allS1Locs D r m d)[mp.1.val])).xBits = mp.2 := beq_iff_eq.mp he
      have hne0 : mp.2 ≠ (false, false) := by
        have hm : mp ∈ allElemMechs (r := r) (d := d) layers := List.getElem_mem e.isLt
        unfold allElemMechs at hm
        have hm1 := (List.mem_filter.mp hm).1
        simp only [List.mem_flatMap, List.mem_map] at hm1
        obtain ⟨_, _, p', hp', hpeq⟩ := hm1
        have hpe : mp.2 = p' := (Prod.mk.inj hpeq).2.symm
        rw [hpe]; unfold nonTrivXPatterns at hp'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl <;> decide
      dsimp only [locFault]
      cases hp : cfg ω ((allS1Locs D r m d)[mp.1.val]) with | mk p1 p2 =>
      rw [hp] at hxb
      cases p1 <;> cases p2 <;> simp only [Pauli2.xBits, Pauli1.xBit, Pauli2.isFault, Pauli1.isFault] at hxb ⊢
      all_goals first | rfl | exact False.elim (hne0 hxb.symm)
    · apply List.contains_iff_mem.mpr
      dsimp only [cm, s1CircuitFaultMap]
      simp [List.mem_filter, List.mem_finRange, mp]
  -- Verify local stochasticity on `Fin (allS1Locs D r m d).length`
  have hloc_fin : ∀ S : List (Fin (allS1Locs D r m d).length), S.Nodup →
      F.le (prob μ (fun ω => ∀ li ∈ S, locFault ω li = true)) (fPow p S.length) := by
    intro S hS_nd
    let S' : List (S1TCNotLoc D r m d) := S.map (fun li => (allS1Locs D r m d)[li.val])
    have hS'_nd : S'.Nodup :=
      nodup_map_inj S _ hS_nd (fun a b h => nodup_getElem_inj (allS1Locs D r m d) (nodup_allS1Locs D r m d) a b h)
    have hle := hloc S' hS'_nd
    rw [List.length_map] at hle
    refine F.le_trans _ _ _ (prob_mono μ _ _ (fun ω _ hω loc hloc_mem => ?_)) hle
    rcases List.mem_map.mp hloc_mem with ⟨li, hli, rfl⟩
    exact hω li hli
  -- Anchor cardinality bound for `d_min = if d = 3 then 1 else (d - 3) / 2`
  let d_min : Nat := if d = 3 then 1 else (d - 3) / 2
  have hd_min_pos : 1 ≤ d_min := by
    dsimp only [d_min]; split <;> omega
  have hd_le_5dmin : d ≤ 5 * d_min := by
    dsimp only [d_min]; split <;> omega
  have hanchor_card : (s1Anchor (r := r) (d := d) layers j).length ≤ A_coeff * 2 ^ (2 * d_min) := by
    have h1 := s1Anchor_length_le (r := r) hd layers j
    have h2 : d_min ≤ 2 ^ (2 * d_min) := by
      have hpow : ∀ n : Nat, n ≤ 2 ^ n := by
        intro n; induction n with
        | zero => omega
        | succ k ih => rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := k) (by omega); omega
      exact Nat.le_trans (by omega : d_min ≤ 2 * d_min) (hpow (2 * d_min))
    have h3 : 2 * d ≤ 10 * 2 ^ (2 * d_min) := by omega
    have h4 : (D * r + 1) * 2 ^ D * (2 * d) ≤ (D * r + 1) * 2 ^ D * (10 * 2 ^ (2 * d_min)) :=
      Nat.mul_le_mul_left _ h3
    have h5 : (D * r + 1) * 2 ^ D * (10 * 2 ^ (2 * d_min)) = A_coeff * 2 ^ (2 * d_min) := by
      dsimp only [A_coeff]; rw [Nat.mul_comm (D * r + 1) (2 ^ D)]
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ D * (D * r + 1)) 10, Nat.mul_assoc 10 (2 ^ D) (D * r + 1)]
    omega
  -- Invoke `huf_linear_effective_distance`!
  have hmain := huf_linear_effective_distance H B s1MaxDeg (by decide) (s1Hypergraph_deg_le hD hr layers)
    cm μ locFault errEdge hsub p hp0 A_coeff hA_pos hp_lt hloc_fin
    (s1Anchor (r := r) (d := d) layers j) d_min hd_min_pos hanchor_card
    (fun ω => hufLogicalFailure hd layers (cfg ω) (M_sol ω) j)
    (fun ω hω hfail => by
      obtain ⟨v0, hv0, b, hreach, hdist⟩ := logical_failure_implies_hyperpath hD hr hd hodd layers (cfg ω) (M_sol ω) j (hvalid ω hω) hfail
      exact ⟨v0, hv0, b, M_sol ω, (hvalid ω hω).1, hreach, hdist⟩)
  -- Relax exponent from `⌈d_min / ((4 * 36 + 1) * 3)⌉` to `⌈d / (5 * (4 * 36 + 1) * 3)⌉`!
  have hp0_pos : F.lt F.zero p0 := hufP0_pos (by decide) (by omega) (by omega) (by omega) hA_pos
  have hratio0 : F.le F.zero (fDiv p p0) := F.mul_nonneg p (F.inv p0) hp0 (le_of_lt (inv_pos hp0_pos))
  have hratio1 : F.le (fDiv p p0) F.one := by
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hp_lt) (le_of_lt (inv_pos hp0_pos))
    rw [F.mul_inv_cancel p0 (ne_of_lt hp0_pos).symm] at hmul
    exact hmul
  have hexp_le : (d + C_exp - 1) / C_exp ≤ (d_min + (4 * H.w + 1) * cm.K - 1) / ((4 * H.w + 1) * cm.K) := by
    change (d + 5 * ((4 * 36 + 1) * 3) - 1) / (5 * ((4 * 36 + 1) * 3)) ≤
      (d_min + (4 * 36 + 1) * 3 - 1) / ((4 * 36 + 1) * 3)
    omega
  exact F.le_trans _ _ _ hmain (fPow_le_fPow_of_le_one hratio0 hratio1 hexp_le)

/-- **Termination & Validity**: Exact-validity HUF on `s1Hypergraph` with zero-initialized
    capped counter `g(e) ∈ {0, 1, 2}` terminates in at most `2 * E` synchronous rounds with
    every final cluster `hufC H B σ (2 * E) v` valid (`IsValidCluster`). -/
theorem s1_huf_halts_impl {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (layers : Fin D → TransversalMatching m) (cfg : S1TCNotLoc D r m d → Pauli2) :
    let H := s1Hypergraph (r := r) (d := d) hD hr layers
    let B := s1Bdry D r m d
    let σ := syndrome H B (s1ErrEdge layers cfg)
    ∀ v : Fin (s1NumVerts D r m d),
      IsValidCluster H B σ (hufC H B σ (2 * (allElemMechs (r := r) (d := d) layers).length) v) :=
  huf_halts (s1Hypergraph (r := r) (d := d) hD hr layers) (s1Bdry D r m d) (s1ErrEdge layers cfg)

/-- **Local F₂ Solution Completeness**: Every global correction `M_sol = ∑_C M|_C` assembled from
    arbitrary per-cluster local F₂ solutions `M_local root ∈ F₂^{E(C)}` satisfying
    `π_{C\B}(∂ M_local root) = σ|_{C\B}` on each final valid HUF cluster `C` satisfies
    the exact `isValidHUFSolution` premise of `HUFTransversalCNOT.main_theorem`. -/
theorem local_f2_solution_impl {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (layers : Fin D → TransversalMatching m) (cfg : S1TCNotLoc D r m d → Pauli2)
    (M_local : Fin (s1NumVerts D r m d) → Fin (allElemMechs (r := r) (d := d) layers).length → Bool)
    (hsupp : ∀ root : Fin (s1NumVerts D r m d),
      let H := s1Hypergraph (r := r) (d := d) hD hr layers
      let B := s1Bdry D r m d
      let σ := syndrome H B (s1ErrEdge layers cfg)
      let F_fin := hufF H B σ (2 * (allElemMechs (r := r) (d := d) layers).length)
      isClusterRep H F_fin root = true →
      ∀ e, M_local root e = true → H.containedIn (hufC H B σ (2 * (allElemMechs (r := r) (d := d) layers).length) root) e = true)
    (hsol : ∀ root : Fin (s1NumVerts D r m d),
      let H := s1Hypergraph (r := r) (d := d) hD hr layers
      let B := s1Bdry D r m d
      let σ := syndrome H B (s1ErrEdge layers cfg)
      let F_fin := hufF H B σ (2 * (allElemMechs (r := r) (d := d) layers).length)
      isClusterRep H F_fin root = true →
      ∀ v, hufC H B σ (2 * (allElemMechs (r := r) (d := d) layers).length) root v = true →
        B v = false → syndrome H B (M_local root) v = σ v) :
    let H := s1Hypergraph (r := r) (d := d) hD hr layers
    let B := s1Bdry D r m d
    let σ := syndrome H B (s1ErrEdge layers cfg)
    let F_fin := hufF H B σ (2 * (allElemMechs (r := r) (d := d) layers).length)
    let M_sol : Fin (allElemMechs (r := r) (d := d) layers).length → Bool :=
      fun e => xorFin (fun root => if isClusterRep H F_fin root then M_local root e else false)
    isValidHUFSolution hD hr layers cfg M_sol := by
  intro H B σ F_fin M_sol
  constructor
  · intro e he
    obtain ⟨root, hroot⟩ := xorFin_eq_true_exists _ he
    by_cases hrep : isClusterRep H F_fin root = true
    · simp only [hrep, ↓reduceIte] at hroot
      exact ⟨root, hsupp root hrep e hroot⟩
    · simp only [hrep, Bool.false_eq_true, ↓reduceIte] at hroot
  · intro v hBv
    obtain ⟨r0, hr0_rep, hr0_eq⟩ := exists_unique_clusterRep H F_fin v
    have hr0_v : hufC H B σ (2 * (allElemMechs (r := r) (d := d) layers).length) r0 v = true := by
      unfold hufC; rw [hr0_eq]; exact clusterOf_self H F_fin v
    have hsyn_M : syndrome H B M_sol v =
        xorFin (fun root => if isClusterRep H F_fin root then syndrome H B (M_local root) v else false) := by
      unfold syndrome
      have hBv' : B v = false := hBv
      simp only [hBv', Bool.false_eq_true, ↓reduceIte]
      change xorFin (fun e => M_sol e && H.memE v e) =
        xorFin (fun root => if isClusterRep H F_fin root then xorFin (fun e => M_local root e && H.memE v e) else false)
      have hdist : (fun e => M_sol e && H.memE v e) =
          (fun e => xorFin (fun root => (if isClusterRep H F_fin root then M_local root e else false) && H.memE v e)) := by
        funext e
        dsimp only [M_sol]
        cases H.memE v e
        · simp [xorFin_false]
        · simp
      rw [hdist, xorFin_comm]
      congr 1; funext root
      by_cases hrep : isClusterRep H F_fin root = true
      · simp only [hrep, ↓reduceIte]
      · simp only [hrep, Bool.false_eq_true, ↓reduceIte, Bool.false_and, xorFin_false]
    rw [hsyn_M]
    have hsingle : (fun root => if isClusterRep H F_fin root then syndrome H B (M_local root) v else false) =
        (fun root => if root == r0 then σ v else false) := by
      funext root
      by_cases hrr : root = r0
      · subst hrr
        simp only [hr0_rep, ↓reduceIte, beq_self_eq_true]
        exact hsol root hr0_rep v hr0_v hBv
      · rw [beq_false_of_ne hrr]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hrep : isClusterRep H F_fin root = true
        · simp only [hrep, Bool.false_eq_true, ↓reduceIte]
          have hnot_in : hufC H B σ (2 * (allElemMechs (r := r) (d := d) layers).length) root v = false := by
            cases hc : hufC H B σ (2 * (allElemMechs (r := r) (d := d) layers).length) root v
            · rfl
            · exfalso
              have heq1 : clusterOf H F_fin root = clusterOf H F_fin v := clusterOf_eq_of_mem H F_fin hc
              exact hrr (clusterRep_unique H F_fin hrep hr0_rep (heq1.trans hr0_eq.symm))
          unfold syndrome
          have hBv' : B v = false := hBv
          simp only [hBv', Bool.false_eq_true, ↓reduceIte]
          change xorFin (fun e => M_local root e && H.memE v e) = false
          have hall0 : (fun e => M_local root e && H.memE v e) = (fun _ => false) := by
            funext e
            cases hme : M_local root e
            · rfl
            · cases hve : H.memE v e
              · rfl
              · exfalso
                have hcont := hsupp root hrep e hme
                unfold FinHypergraph.containedIn at hcont
                have hv_mem : v ∈ H.verts e := List.contains_iff_mem.mp hve
                have hv_in := List.all_eq_true.mp hcont v hv_mem
                rw [hnot_in] at hv_in; cases hv_in
          rw [hall0]; exact xorFin_false
        · simp only [hrep, Bool.false_eq_true, ↓reduceIte]
    rw [hsingle, xorFin_single]

end HUFTransversalCNOT