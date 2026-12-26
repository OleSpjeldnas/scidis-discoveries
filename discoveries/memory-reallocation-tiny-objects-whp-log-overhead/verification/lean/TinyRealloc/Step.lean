import TinyRealloc.Layout

/-!
# One update

An insertion goes from a live set `F` to `F'` with one more object, a deletion goes back.  Both
directions share the cost estimate `Par.Near.cost`.
-/

namespace TinyRealloc

open Finset

theorem moved_comm (J : Finset ℕ) (w f g : ℕ → ℕ) : moved J w f g = moved J w g f := by
  unfold moved
  simp only [ne_comm]

theorem moved_congr {J : Finset ℕ} {w f g g' : ℕ → ℕ} (h : ∀ j ∈ J, g j = g' j) :
    moved J w f g = moved J w f g' := by
  unfold moved
  congr 1
  exact filter_congr fun j hj => by rw [h j hj]

namespace Par

variable {P : Par} {θ : ℕ} {F F' : Live} {i₀ x : ℕ}

/-- Addresses inside the region of scale `i`. -/
def raddr (P : Par) (θ : ℕ) (F : Live) (pos : ℕ → ℕ) (i : ℕ) (r : Reg) : ℕ → ℕ :=
  r.map (P.S i) (P.Lft θ F i) (P.Rgt θ F i) (P.slabOf F pos) (P.offOf F pos) (P.widthOf F)

/-! ## Slabs of adjacent live sets -/

theorem slabs_mono (he : 0 < P.e) (h : Adj F F' i₀ x) (i : ℕ) : P.slabs F i ⊆ P.slabs F' i := by
  rintro ⟨k, s⟩ hs
  rw [mem_slabs he] at hs ⊢
  rw [h.cnt]
  exact ⟨hs.1, by omega⟩

theorem slabs_eq (he : 0 < P.e) (h : Adj F F' i₀ x) {i : ℕ} (hi : scale x ≠ i) :
    P.slabs F' i = P.slabs F i := by
  ext ⟨k, s⟩
  rw [mem_slabs he, mem_slabs he, h.cnt,
    ite_eq_right fun hc : cls P.t x = (i, k) => hi (congrArg Prod.fst hc), Nat.add_zero]

theorem slabs_insert (he : 0 < P.e) (h : Adj F F' i₀ x) (i : ℕ) :
    P.slabs F' i ⊆ insert ((cls P.t x).2, cnt P.t F (cls P.t x) / P.slots (cls P.t x))
      (P.slabs F i) := by
  rintro ⟨k, s⟩ hs
  rw [mem_slabs he, h.cnt] at hs
  rw [mem_insert, mem_slabs he]
  by_cases h1 : s * P.slots (i, k) < cnt P.t F (i, k)
  · exact Or.inr ⟨hs.1, h1⟩
  · left
    split_ifs at hs with hc
    · rw [hc]
      have h2 : cnt P.t F (i, k) = s * P.slots (i, k) := by omega
      rw [h2, Nat.mul_div_cancel _ (slots_pos he _)]
    · exact absurd hs.2 h1

/-! ## One region -/

/-- The estimate for the region of scale `i`. -/
def RNear (P : Par) (θ : ℕ) (F F' : Live) (x : ℕ) (pos pos' : ℕ → ℕ) (i : ℕ) (r r' : Reg) :
    Prop :=
  moved (objs F i) (P.widthOf F) (P.raddr θ F pos i r) (P.raddr θ F' pos' i r') ≤
      2 * ((P.Lft θ F i - P.Lft θ F' i) + (P.Lft θ F' i - P.Lft θ F i) +
        (P.Rgt θ F i - P.Rgt θ F' i) + (P.Rgt θ F' i - P.Rgt θ F i)) + 9 * 2 ^ (i + 1) ∧
    (scale x ≠ i → P.Lft θ F i = P.Lft θ F' i → P.Rgt θ F i = P.Rgt θ F' i →
      moved (objs F i) (P.widthOf F) (P.raddr θ F pos i r) (P.raddr θ F' pos' i r') = 0)

theorem slabOf_congr {pos pos' : ℕ → ℕ} {j : ℕ} (h1 : F' j = F j) (h2 : pos' j = pos j) :
    P.slabOf F' pos' j = P.slabOf F pos j := by unfold slabOf; rw [h1, h2]

theorem offOf_congr {pos pos' : ℕ → ℕ} {j : ℕ} (h1 : F' j = F j) (h2 : pos' j = pos j) :
    P.offOf F' pos' j = P.offOf F pos j := by unfold offOf; rw [h1, h2]

theorem widthOf_congr {j : ℕ} (h1 : F' j = F j) : P.widthOf F' j = P.widthOf F j := by
  unfold widthOf; rw [h1]

theorem region_insert (he : 0 < P.e) (h : Adj F F' i₀ x) {pos pos' : ℕ → ℕ}
    (hp : PosInv P.t F pos) (hpp : ∀ j ∈ F.support, pos' j = pos j) (i : ℕ) {r : Reg}
    (hr : RegInv (P.S i) (P.slabs F i) (P.Lft θ F i) (P.Rgt θ F i) r) :
    ∃ r', RegInv (P.S i) (P.slabs F' i) (P.Lft θ F' i) (P.Rgt θ F' i) r' ∧
      RNear P θ F F' x pos pos' i r r' := by
  have hcon : ∀ r', ∀ j ∈ objs F i, P.raddr θ F' pos' i r' j =
      r'.addr (P.S i) (P.Lft θ F' i) (P.Rgt θ F' i) (P.slabOf F pos j) (P.offOf F pos j)
        (P.widthOf F j) := by
    intro r' j hj
    have hj' := (mem_filter.mp hj).1
    have h1 := h.same j (h.ne hj')
    have h2 := hpp j hj'
    unfold raddr Reg.map
    rw [slabOf_congr h1 h2, offOf_congr h1 h2, widthOf_congr h1]
  by_cases hc : scale x ≠ i ∧ P.Lft θ F i = P.Lft θ F' i ∧ P.Rgt θ F i = P.Rgt θ F' i
  · obtain ⟨h1, h2, h3⟩ := hc
    have h0 : moved (objs F i) (P.widthOf F) (P.raddr θ F pos i r) (P.raddr θ F' pos' i r) = 0 := by
      refine moved_eq_zero fun j hj => ?_
      rw [hcon r j hj, ← h2, ← h3]
      rfl
    refine ⟨r, ?_, ?_, fun _ _ _ => h0⟩
    · rw [slabs_eq he h h1, ← h2, ← h3]
      exact hr
    · rw [h0]; exact Nat.zero_le _
  · have hroom := room he θ F' i
    have hcard := card_le_card (slabs_mono he h i)
    have hroom1 : P.Lft θ F' i + ((P.slabs F i).card + 15) * P.S i ≤ P.Rgt θ F' i :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _).trans hroom
    have hroom2 : P.Lft θ F' i + ((P.slabs F i).card + 14) * P.S i ≤ P.Rgt θ F' i :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _).trans hroom1
    obtain ⟨r1, hr1, hm⟩ := moveLR (items he hp i) (S_pos he i) (pow_le_S he i) hr hroom2
    obtain ⟨r2, hr2, hsame⟩ := addSlab hr1 hroom1 (S_pos he i)
      ((cls P.t x).2, cnt P.t F (cls P.t x) / P.slots (cls P.t x))
    refine ⟨r2, hr2.mono (slabs_insert he h i), ?_, fun a b c => absurd ⟨a, b, c⟩ hc⟩
    have h1 : moved (objs F i) (P.widthOf F) (P.raddr θ F pos i r) (P.raddr θ F' pos' i r2) =
        moved (objs F i) (P.widthOf F) (P.raddr θ F pos i r)
          (r1.map (P.S i) (P.Lft θ F' i) (P.Rgt θ F' i) (P.slabOf F pos) (P.offOf F pos)
            (P.widthOf F)) :=
      moved_congr fun j hj => by
        rw [hcon r2 j hj, ← hsame _ (slabOf_mem he hp hj)]
        rfl
    rw [h1]
    refine hm.trans ?_
    omega

theorem region_delete (he : 0 < P.e) (h : Adj F F' i₀ x) {pos pos' : ℕ → ℕ}
    (hp : PosInv P.t F pos) {l : ℕ}
    (hpp : ∀ j ∈ F.support, pos' j ≠ pos j → j = l ∧ cls P.t (F j) = cls P.t x) (i : ℕ) {r' : Reg}
    (hr : RegInv (P.S i) (P.slabs F' i) (P.Lft θ F' i) (P.Rgt θ F' i) r') :
    ∃ r, RegInv (P.S i) (P.slabs F i) (P.Lft θ F i) (P.Rgt θ F i) r ∧
      RNear P θ F F' x pos pos' i r r' := by
  set mid : ℕ → ℕ := r'.map (P.S i) (P.Lft θ F' i) (P.Rgt θ F' i) (P.slabOf F pos) (P.offOf F pos)
    (P.widthOf F) with hmid
  have hcon : ∀ j ∈ objs F i, pos' j = pos j → mid j = P.raddr θ F' pos' i r' j := by
    intro j hj h2
    have hj' := (mem_filter.mp hj).1
    have h1 := h.same j (h.ne hj')
    rw [hmid]
    unfold raddr Reg.map
    rw [slabOf_congr h1 h2, offOf_congr h1 h2, widthOf_congr h1]
  have hmid0 : scale x ≠ i → ∀ j ∈ objs F i, mid j = P.raddr θ F' pos' i r' j := by
    intro hs j hj
    refine hcon j hj ?_
    by_contra hne
    obtain ⟨hj', hj''⟩ := mem_filter.mp hj
    exact hs ((congrArg Prod.fst (hpp j hj' hne).2).symm.trans hj'')
  have hmid1 : moved (objs F i) (P.widthOf F) mid (P.raddr θ F' pos' i r') ≤ 2 ^ (i + 1) := by
    unfold moved
    have hsub : (objs F i).filter (fun j => mid j ≠ P.raddr θ F' pos' i r' j) ⊆
        (objs F i).filter (fun j => j = l) := by
      intro j hj
      obtain ⟨hj, hne⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj, (hpp j (mem_filter.mp hj).1 fun h2 => hne (hcon j hj h2)).1⟩
    refine (sum_le_sum_of_subset hsub).trans ?_
    rw [sum_filter, sum_ite_eq']
    split_ifs with hl
    · exact (items he hp i).wle l hl
    · exact Nat.zero_le _
  by_cases hc : scale x ≠ i ∧ P.Lft θ F i = P.Lft θ F' i ∧ P.Rgt θ F i = P.Rgt θ F' i
  · obtain ⟨h1, h2, h3⟩ := hc
    have h0 : moved (objs F i) (P.widthOf F) (P.raddr θ F pos i r')
        (P.raddr θ F' pos' i r') = 0 := by
      refine moved_eq_zero fun j hj => ?_
      rw [← hmid0 h1 j hj, hmid, ← h2, ← h3]
      rfl
    refine ⟨r', ?_, ?_, fun _ _ _ => h0⟩
    · rw [← slabs_eq he h h1, h2, h3]
      exact hr
    · rw [h0]; exact Nat.zero_le _
  · have hroom2 : P.Lft θ F i + ((P.slabs F i).card + 14) * P.S i ≤ P.Rgt θ F i :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _).trans (room he θ F i)
    obtain ⟨r, hr1, hm⟩ := moveLR (items he hp i) (S_pos he i) (pow_le_S he i)
      (hr.mono (slabs_mono he h i)) hroom2
    refine ⟨r, hr1, ?_, fun a b c => absurd ⟨a, b, c⟩ hc⟩
    refine (moved_trans _ _ _ mid _).trans ?_
    rw [moved_comm] at hm
    have hm' : moved (objs F i) (P.widthOf F) (P.raddr θ F pos i r) mid ≤ _ := hm
    omega

/-! ## All regions and the arenas -/

/-- The states for `F` and `F'` are close to each other. -/
structure Near (P : Par) (θ : ℕ) (F F' : Live) (x : ℕ) (pos pos' : ℕ → ℕ) (reg reg' : ℕ → Reg) :
    Prop where
  one : ∃ l, ∀ j ∈ F.support, pos' j ≠ pos j → j = l ∧ cls P.t (F j) = cls P.t x
  region : ∀ i, RNear P θ F F' x pos pos' i (reg i) (reg' i)

theorem insert_step (he : 0 < P.e) (h : Adj F F' i₀ x) {pos : ℕ → ℕ} {reg : ℕ → Reg}
    (hI : Inv P θ F pos reg) :
    ∃ pos' reg', Inv P θ F' pos' reg' ∧ Near P θ F F' x pos pos' reg reg' := by
  obtain ⟨pos', hp', hpp⟩ := hI.pos.insert h
  choose reg' h1 h2 using fun i => region_insert (θ := θ) he h hI.pos hpp i (hI.reg i)
  exact ⟨pos', reg', ⟨hp', h1⟩, ⟨0, fun j hj hne => absurd (hpp j hj) hne⟩, h2⟩

theorem delete_step (he : 0 < P.e) (h : Adj F F' i₀ x) {pos' : ℕ → ℕ} {reg' : ℕ → Reg}
    (hI : Inv P θ F' pos' reg') :
    ∃ pos reg, Inv P θ F pos reg ∧ Near P θ F F' x pos pos' reg reg' := by
  obtain ⟨pos, hp, l, hpp⟩ := hI.pos.delete h
  have hpp' : ∀ j ∈ F.support, pos' j ≠ pos j → j = l ∧ cls P.t (F j) = cls P.t x :=
    fun j hj hne => hpp j hj hne.symm
  choose reg h1 h2 using fun i => region_delete (θ := θ) he h hp hpp' i (hI.reg i)
  exact ⟨pos, reg, ⟨hp, h1⟩, ⟨l, hpp'⟩, h2⟩

/-! ## Cost -/

theorem T_le (he : 0 < P.e) (h : Adj F F' i₀ x) (i : ℕ) :
    P.T F i ≤ P.T F' i ∧ P.T F' i ≤ P.T F i + (if scale x = i then 2 * x else 0) := by
  unfold T
  rw [h.scaleVol]
  split_ifs with hs
  · have h1 : scaleVol F i / P.e ≤ (scaleVol F i + x) / P.e := Nat.div_le_div_right (by omega)
    have h2 : (scaleVol F i + x) / P.e ≤ scaleVol F i / P.e + x := by
      rw [← Nat.add_mul_div_left _ _ he]
      exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ he) _)
    omega
  · simp

theorem off_eq (h : Adj F F' i₀ x)
    (hcap : scale x < P.lo → P.cap θ (cnt P.t F (cls P.t x)) = P.cap θ (cnt P.t F' (cls P.t x)))
    {c : ℕ} (hc : c ≤ P.lo * (2 * P.t)) : P.off θ F c = P.off θ F' c := by
  unfold off
  refine sum_congr rfl fun c' hc' => ?_
  have hc1 : c' < P.lo * (2 * P.t) := (mem_range.mp hc').trans_le hc
  unfold len
  by_cases hd : cls P.t x = P.decode c'
  · have hs : scale x < P.lo := by
      have h1 : scale x = c' / (2 * P.t) := congrArg Prod.fst hd
      rw [h1]
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    rw [← hd, hcap hs]
  · rw [h.cnt, ite_eq_right hd, Nat.add_zero]

theorem ends (he : 0 < P.e) (h : Adj F F' i₀ x) (hY : P.Y θ F = P.Y θ F') (i : ℕ) :
    P.Lft θ F i ≤ P.Lft θ F' i ∧ P.Rgt θ F i ≤ P.Rgt θ F' i ∧
      P.Lft θ F' i ≤ P.Lft θ F i + (if i ≤ scale x then 2 * x else 0) ∧
      P.Rgt θ F' i ≤ P.Rgt θ F i + (if i ≤ scale x then 2 * x else 0) := by
  have h1 : ∑ i' ∈ Ico (i + 1) P.hi, P.T F i' ≤ ∑ i' ∈ Ico (i + 1) P.hi, P.T F' i' :=
    sum_le_sum fun i' _ => (T_le he h i').1
  have h2 : ∑ i' ∈ Ico (i + 1) P.hi, P.T F' i' ≤ ∑ i' ∈ Ico (i + 1) P.hi, P.T F i' +
      (if i + 1 ≤ scale x then 2 * x else 0) := by
    refine (sum_le_sum fun i' _ => (T_le he h i').2).trans ?_
    rw [sum_add_distrib, sum_ite_eq]
    refine Nat.add_le_add_left ?_ _
    split_ifs with h3 h4
    · exact le_rfl
    · exact absurd (mem_Ico.mp h3).1 h4
    · exact Nat.zero_le _
    · exact le_rfl
  have h3 := T_le he h i
  unfold Rgt Lft
  rw [hY]
  split_ifs at h2 h3 ⊢ <;> omega

/-- The moved volume of one update, unless an arena changes its size. -/
theorem Near.cost (he : 0 < P.e) (h : Adj F F' i₀ x) {pos pos' : ℕ → ℕ} {reg reg' : ℕ → Reg}
    (hN : Near P θ F F' x pos pos' reg reg')
    (hhi : ∀ j ∈ F.support, scale (F j) < P.hi)
    (hcap : scale x < P.lo →
      P.cap θ (cnt P.t F (cls P.t x)) = P.cap θ (cnt P.t F' (cls P.t x))) :
    moved F.support F (P.addr θ F pos reg) (P.addr θ F' pos' reg') ≤
      (26 * (scale x + 1 - P.lo) + 2) * x := by
  have hY : P.Y θ F = P.Y θ F' := off_eq h hcap le_rfl
  obtain ⟨l, hl⟩ := hN.one
  -- one region
  have hreg : ∀ i, moved (objs F i) (P.widthOf F) (P.raddr θ F pos i (reg i))
      (P.raddr θ F' pos' i (reg' i)) ≤ if i ≤ scale x then 26 * x else 0 := by
    intro i
    obtain ⟨h1, h2⟩ := hN.region i
    obtain ⟨e1, e2, e3, e4⟩ := ends he h hY i
    split_ifs at e3 e4 ⊢ with hi
    · have h3 : 2 ^ (i + 1) ≤ 2 * x :=
        (Nat.pow_le_pow_right (by omega) (by omega)).trans (pow_scale_succ_le h.pos)
      omega
    · exact (h2 (by omega) (by omega) (by omega)).le
  -- one object
  have hobj : ∀ j ∈ F.support,
      (if P.addr θ F pos reg j ≠ P.addr θ F' pos' reg' j then F j else 0) ≤
        (if j = l then 2 * x else 0) + ∑ i ∈ Ico P.lo P.hi, if scale (F j) = i then
          (if P.raddr θ F pos i (reg i) j ≠ P.raddr θ F' pos' i (reg' i) j then P.widthOf F j
            else 0) else 0 := by
    intro j hj
    have hsame := h.same j (h.ne hj)
    by_cases hs : scale (F j) < P.lo
    · refine le_trans ?_ (Nat.le_add_right _ _)
      by_cases hpj : pos' j = pos j
      · rw [ite_eq_right]
        · exact Nat.zero_le _
        · rw [not_not, addr_tiny hs, addr_tiny (by rwa [hsame]), hsame, hpj, widthOf_congr hsame,
            off_eq h hcap (code_lt he hs).le]
      · obtain ⟨rfl, hcl⟩ := hl j hj hpj
        rw [ite_eq_left rfl]
        have h1 : scale (F j) = scale x := congrArg Prod.fst hcl
        have h2 := lt_pow_scale (F j)
        rw [h1] at h2
        have h3 := pow_scale_succ_le h.pos
        split_ifs <;> omega
    · refine le_trans ?_ (Nat.le_add_left _ _)
      rw [sum_ite_eq, ite_eq_left (mem_Ico.mpr ⟨not_lt.mp hs, hhi j hj⟩), addr_region hs,
        addr_region (by rwa [hsame]), hsame]
      have hw : F j ≤ P.widthOf F j := le_width _ _
      unfold raddr Reg.map
      split_ifs
      · exact hw
      · exact Nat.zero_le _
  have hsum1 : ∑ j ∈ F.support, (if j = l then 2 * x else 0) ≤ 2 * x := by
    rw [sum_ite_eq']
    split_ifs <;> omega
  have hsum2 : ∑ j ∈ F.support, ∑ i ∈ Ico P.lo P.hi, (if scale (F j) = i then
      (if P.raddr θ F pos i (reg i) j ≠ P.raddr θ F' pos' i (reg' i) j then P.widthOf F j
        else 0) else 0) ≤ (scale x + 1 - P.lo) * (26 * x) := by
    rw [sum_comm]
    calc _ = ∑ i ∈ Ico P.lo P.hi, moved (objs F i) (P.widthOf F) (P.raddr θ F pos i (reg i))
          (P.raddr θ F' pos' i (reg' i)) := by
          refine sum_congr rfl fun i _ => ?_
          rw [moved, sum_filter, objs, sum_filter]
      _ ≤ ∑ i ∈ Ico P.lo P.hi, if i ≤ scale x then 26 * x else 0 :=
          sum_le_sum fun i _ => hreg i
      _ = ((Ico P.lo P.hi).filter fun i => i ≤ scale x).card * (26 * x) := by
          rw [← sum_filter, sum_const, smul_eq_mul]
      _ ≤ _ := by
          refine Nat.mul_le_mul_right _ ?_
          rw [← Nat.card_Ico]
          refine card_le_card fun i hi => ?_
          rw [mem_filter, mem_Ico] at hi
          rw [mem_Ico]
          omega
  unfold moved
  rw [sum_filter]
  refine (sum_le_sum hobj).trans ?_
  rw [sum_add_distrib]
  refine (Nat.add_le_add hsum1 hsum2).trans (le_of_eq ?_)
  ring

/-! ## The random offset -/

/-- Adding one object to a class with `N` objects changes the arena for at most one offset. -/
theorem card_bad_le_one (P : Par) (N : ℕ) :
    ((range P.n).filter fun θ => P.cap θ N ≠ P.cap θ (N + 1)).card ≤ 1 := by
  rw [card_le_one]
  have key : ∀ θ ∈ (range P.n).filter fun θ => P.cap θ N ≠ P.cap θ (N + 1),
      θ < P.n ∧ P.n ∣ N + θ + 1 := by
    intro θ hθ
    obtain ⟨h1, h2⟩ := mem_filter.mp hθ
    refine ⟨mem_range.mp h1, ?_⟩
    by_contra hd
    refine h2 ?_
    unfold cap
    rw [show N + 1 + θ = N + θ + 1 by ring, Nat.succ_div_of_not_dvd hd]
  intro a ha b hb
  obtain ⟨ha, ha'⟩ := key a ha
  obtain ⟨hb, hb'⟩ := key b hb
  have h1 : a ≡ b [MOD P.n] := by
    have h2 : N + a + 1 ≡ N + b + 1 [MOD P.n] :=
      ((Nat.modEq_zero_iff_dvd.mpr ha').trans (Nat.modEq_zero_iff_dvd.mpr hb').symm)
    exact Nat.ModEq.add_left_cancel' N (Nat.ModEq.add_right_cancel' 1 h2)
  exact h1.eq_of_lt_of_lt ha hb

end Par

end TinyRealloc
