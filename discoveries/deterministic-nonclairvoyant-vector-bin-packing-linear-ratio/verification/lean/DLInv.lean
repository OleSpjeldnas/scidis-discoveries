import DLDefs
import DLRat
import DLList
import DLPool
import DLAlg

/-! # Run Invariants of `blockPolicy`

For a valid instance we maintain one inductive invariant `Inv R n (stR R n)` over the prefix of the
first `n` jobs. It yields slot feasibility (`labSum ≤ 1`), the label layout of every light job inside
its block, the block-closure chain (`dep_f ≤ s_{β+1}`), and the volume certificate `K_β < 2 V_β`.
-/

namespace DVBP

variable {d : Nat}

/-! ## Run-level notation -/

def xsR (R : List (Job d)) (k : Nat) : Fin d → Rat := (obsR R k).2
def aR (R : List (Job d)) (k : Nat) : Rat := (obsR R k).1
def depR (R : List (Job d)) (f : Nat) : Rat := if h : f < R.length then (R[f]).departure else 0
def lightR (R : List (Job d)) (k : Nat) : Bool := isLight d (xsR R k)
/-- Block index of job `k` (meaningful for light jobs). -/
def blkR (R : List (Job d)) (k : Nat) : Nat := (stR R (k + 1)).done.length
/-- Number of blocks opened so far. -/
def nbOf (st : St d) : Nat := st.done.length + (if st.opn then 1 else 0)
/-- Record of block `β` (closed blocks first, then the current one). -/
def bk (st : St d) (β : Nat) : BRec := if h : β < st.done.length then st.done[β] else st.cur
/-- Block volume in coordinate `j` over the first `n` jobs. -/
def blockSum (R : List (Job d)) (n β : Nat) (j : Fin d) : Rat :=
  listSum (List.range n) (fun k => if lightR R k = true ∧ blkR R k = β then xsR R k j else 0)
/-- Total size in coordinate `j` of the first `n` jobs carrying label `L`. -/
def labSum (R : List (Job d)) (n L : Nat) (j : Fin d) : Rat :=
  listSum (List.range n) (fun k => if labR R k = L then xsR R k j else 0)

/-- Validity facts used by the invariant. -/
structure RunOK (R : List (Job d)) (m M : Rat) : Prop where
  d1 : 1 ≤ d
  x0 : ∀ k < R.length, ∀ j, 0 ≤ xsR R k j
  x1 : ∀ k < R.length, ∀ j, xsR R k j ≤ 1
  ord : ∀ i k, i ≤ k → k < R.length → aR R i ≤ aR R k
  mpos : 0 < m
  mM : m ≤ M
  dur : ∀ k < R.length, aR R k + m ≤ depR R k
  durM : ∀ k < R.length, depR R k ≤ aR R k + M

theorem runOK_of_valid {R : List (Job d)} {m M : Rat} (h : ValidInstanceMM d m M R) : RunOK R m M := by
  obtain ⟨hd, hm, hmM, hord, hjobs⟩ := h
  have hv : ∀ k (hk : k < R.length), ValidJobMM d m M (R[k]) := fun k hk => hjobs _ (List.getElem_mem hk)
  refine ⟨hd, ?_, ?_, ?_, hm, hmM, ?_, ?_⟩
  · intro k hk j; simp only [xsR, obsR, hk, dite_true]; exact ((hv k hk).2.2 j).1
  · intro k hk j; simp only [xsR, obsR, hk, dite_true]; exact ((hv k hk).2.2 j).2
  · intro i k hik hk; simp only [aR, obsR, hk, show i < R.length by omega, dite_true]
    exact arrivalOrdered_le R hord i k (by omega) hk hik
  · intro k hk; simp only [aR, depR, obsR, hk, dite_true]; have := (hv k hk).1; simp only [Job.duration] at this; grind
  · intro k hk; simp only [aR, depR, obsR, hk, dite_true]; have := (hv k hk).2.1; simp only [Job.duration] at this; grind

theorem goneR_eq {R : List (Job d)} {f : Nat} (hf : f < R.length) (t : Rat) :
    goneR R f t = decide (depR R f ≤ t) := by simp [goneR, depR, hf]

theorem stR_succ (R : List (Job d)) (n : Nat) :
    stR R (n + 1) = (stepSt d (goneR R) n (aR R n) (xsR R n) (stR R n)).1 := rfl
theorem labR_eq (R : List (Job d)) (n : Nat) :
    labR R n = (stepSt d (goneR R) n (aR R n) (xsR R n) (stR R n)).2 := rfl

theorem labSum_succ (R : List (Job d)) (n L : Nat) (j : Fin d) :
    labSum R (n + 1) L j = labSum R n L j + (if labR R n = L then xsR R n j else 0) := by
  unfold labSum; rw [List.range_succ, listSum_append]; simp [listSum_cons, listSum_nil, Rat.add_zero]
theorem blockSum_succ (R : List (Job d)) (n β : Nat) (j : Fin d) :
    blockSum R (n + 1) β j = blockSum R n β j + (if lightR R n = true ∧ blkR R n = β then xsR R n j else 0) := by
  unfold blockSum; rw [List.range_succ, listSum_append]; simp [listSum_cons, listSum_nil, Rat.add_zero]

/-! ## The invariant -/

/-- Per-job facts for a light job `k` in block `β = blkR R k`. -/
def JobOK (R : List (Job d)) (st : St d) (k : Nat) : Prop :=
  (∃ L, labR R k = 2 * L ∧ (bk st (blkR R k)).boff ≤ L ∧
      L + 16 * d < (bk st (blkR R k)).boff + 32 * (bk st (blkR R k)).K ∧
      ((∀ f, (bk st (blkR R k)).f = some f → k < f) → L < (bk st (blkR R k)).boff + 16 * d)) ∧
  (bk st (blkR R k)).s ≤ aR R k ∧
  (∀ f, (bk st (blkR R k)).f = some f → f ≤ k → aR R k < depR R f) ∧
  (blkR R k + 1 < nbOf st → aR R k < (bk st (blkR R k + 1)).s)

structure Inv (R : List (Job d)) (n : Nat) (st : St d) : Prop where
  K_ge : d ≤ st.cur.K
  pool : st.opn = true → PoolInv d st.cur.K st.hs ∧ ∀ p ∈ st.hs, LightVec d p.1
  labSum_le : ∀ L j, labSum R n L j ≤ 1
  lab_light : ∀ k < n, lightR R k = true → ∃ L, labR R k = 2 * L ∧ L < st.next
  lab_heavy : ∀ k < n, lightR R k = false → labR R k = 2 * k + 1
  slot_eq : ∀ s j, labSum R n (2 * (st.off + s)) j = slotLoad st.hs s j
  off_next : st.opn = true → st.off + 16 * st.cur.K = st.next
  boff_next : st.opn = true → st.next + 16 * d = st.cur.boff + 32 * st.cur.K
  cum_le : st.opn = true → ∀ j, cumLoad st.hs j ≤ blockSum R n st.done.length j
  fresh : st.opn = true → st.cur.f = none → st.cur.K = d ∧ st.off = st.cur.boff
  closed : st.opn = false → (∀ k < n, lightR R k = false) ∧ st.done = []
  cur_s : st.opn = true → ∀ k, n ≤ k → k < R.length → st.cur.s ≤ aR R k
  close : ∀ β, β + 1 < nbOf st → ∃ f, (bk st β).f = some f ∧ depR R f ≤ (bk st (β + 1)).s
  fmem : ∀ β < nbOf st, ∀ f, (bk st β).f = some f →
    f < n ∧ lightR R f = true ∧ blkR R f = β ∧ (bk st β).s ≤ aR R f
  Kblk : ∀ β < nbOf st, d ≤ (bk st β).K ∧ ((bk st β).f = none → (bk st β).K = d) ∧
    (∀ f, (bk st β).f = some f → ∃ j, ((bk st β).K : Rat) < 2 * blockSum R n β j)
  job : ∀ k < n, lightR R k = true → blkR R k < nbOf st ∧ JobOK R st k

/-! ## Small helpers -/

theorem labSum_zero (R : List (Job d)) (L : Nat) (j : Fin d) : labSum R 0 L j = 0 := rfl
theorem blockSum_nonneg {R : List (Job d)} {m M : Rat} (hR : RunOK R m M) (n β : Nat) (hn : n ≤ R.length) (j : Fin d) :
    0 ≤ blockSum R n β j := by
  unfold blockSum; apply listSum_nonneg; intro k hk
  have := List.mem_range.mp hk; split
  · exact hR.x0 k (by omega) j
  · exact Rat.le_refl
theorem blockSum_mono {R : List (Job d)} {m M : Rat} (hR : RunOK R m M) (n β : Nat) (hn : n < R.length) (j : Fin d) :
    blockSum R n β j ≤ blockSum R (n + 1) β j := by
  rw [blockSum_succ]; have := hR.x0 n hn j; split <;> grind

theorem labSum_eq_zero_of {R : List (Job d)} {n L : Nat} (h : ∀ k < n, labR R k ≠ L) (j : Fin d) :
    labSum R n L j = 0 := by
  unfold labSum
  rw [listSum_congr' _ (g := fun _ => 0) (fun k hk => by simp [h k (List.mem_range.mp hk)]), listSum_zero']

theorem slotLoad_append {d : Nat} (hs : List ((Fin d → Rat) × Nat)) (x : Fin d → Rat) (c s : Nat) (j : Fin d) :
    slotLoad (hs ++ [(x, c)]) s j = slotLoad hs s j + (if c = s then x j else 0) := by
  unfold slotLoad; rw [listSum_append]; simp [listSum_cons, listSum_nil, Rat.add_zero]
theorem slotLoad_nil {d : Nat} (s : Nat) (j : Fin d) : slotLoad ([] : List ((Fin d → Rat) × Nat)) s j = 0 := rfl
theorem cumLoad_append {d : Nat} (hs : List ((Fin d → Rat) × Nat)) (x : Fin d → Rat) (c : Nat) (j : Fin d) :
    cumLoad (hs ++ [(x, c)]) j = cumLoad hs j + x j := by
  unfold cumLoad; rw [listSum_append]; simp [listSum_cons, listSum_nil, Rat.add_zero]

theorem lightVec_of {R : List (Job d)} {m M : Rat} (hR : RunOK R m M) {n : Nat} (hn : n < R.length)
    (hl : lightR R n = true) : LightVec d (xsR R n) := by
  refine ⟨hR.x0 n hn, ?_⟩
  simp only [lightR, isLight, decide_eq_true_eq] at hl; exact hl

theorem bk_lt {st : St d} {β : Nat} (h : β < st.done.length) : bk st β = st.done[β] := by simp [bk, h]
theorem bk_cur {st : St d} : bk st st.done.length = st.cur := by simp [bk]

/-! ## Initial state and heavy steps -/

theorem inv_init (R : List (Job d)) : Inv R 0 (St.init d) where
  K_ge := Nat.le_refl d
  pool := fun h => by simp [St.init] at h
  labSum_le := fun L j => by rw [labSum_zero]; decide
  lab_light := fun k hk => absurd hk (Nat.not_lt_zero k)
  lab_heavy := fun k hk => absurd hk (Nat.not_lt_zero k)
  slot_eq := fun s j => by rw [labSum_zero]; rfl
  off_next := fun h => by simp [St.init] at h
  boff_next := fun h => by simp [St.init] at h
  cum_le := fun h => by simp [St.init] at h
  fresh := fun h => by simp [St.init] at h
  closed := fun _ => ⟨fun k hk => absurd hk (Nat.not_lt_zero k), rfl⟩
  cur_s := fun h => by simp [St.init] at h
  close := fun β hβ => by simp [nbOf, St.init] at hβ
  fmem := fun β hβ => by simp [nbOf, St.init] at hβ
  Kblk := fun β hβ => by simp [nbOf, St.init] at hβ
  job := fun k hk => absurd hk (Nat.not_lt_zero k)

theorem lab_ne_odd {R : List (Job d)} {n : Nat} {st : St d} (hI : Inv R n st) : ∀ k < n, labR R k ≠ 2 * n + 1 := by
  intro k hk
  cases hl : lightR R k
  · rw [hI.lab_heavy k hk hl]; omega
  · obtain ⟨L, hL, _⟩ := hI.lab_light k hk hl; rw [hL]; omega

theorem blockSum_succ_heavy (R : List (Job d)) (n β : Nat) (hl : lightR R n = false) (j : Fin d) :
    blockSum R (n + 1) β j = blockSum R n β j := by
  rw [blockSum_succ]; simp [hl]; grind

theorem inv_heavy {R : List (Job d)} {m M : Rat} (hR : RunOK R m M) {n : Nat} {st : St d} (hI : Inv R n st)
    (hn : n < R.length) (hl : lightR R n = false) (hlab : labR R n = 2 * n + 1) : Inv R (n + 1) st where
  K_ge := hI.K_ge
  pool := hI.pool
  labSum_le := by
    intro L j; rw [labSum_succ]
    by_cases hL : L = 2 * n + 1
    · subst hL; rw [labSum_eq_zero_of (lab_ne_odd hI) j, hlab]; simp; have := hR.x1 n hn j; grind
    · have : labR R n ≠ L := by rw [hlab]; omega
      simp only [this, ↓reduceIte]; have := hI.labSum_le L j; grind
  lab_light := by
    intro k hk hlk
    rcases Nat.lt_or_ge k n with h | h
    · exact hI.lab_light k h hlk
    · have : k = n := by omega
      subst this; rw [hl] at hlk; cases hlk
  lab_heavy := by
    intro k hk hlk
    rcases Nat.lt_or_ge k n with h | h
    · exact hI.lab_heavy k h hlk
    · have : k = n := by omega
      subst this; exact hlab
  slot_eq := by
    intro s j; rw [labSum_succ, hI.slot_eq s j]
    have : labR R n ≠ 2 * (st.off + s) := by rw [hlab]; omega
    simp only [this, ↓reduceIte]; grind
  off_next := hI.off_next
  boff_next := hI.boff_next
  cum_le := by intro h j; rw [blockSum_succ_heavy R n _ hl]; exact hI.cum_le h j
  fresh := hI.fresh
  closed := by
    intro h; refine ⟨?_, (hI.closed h).2⟩
    intro k hk
    rcases Nat.lt_or_ge k n with h' | h'
    · exact (hI.closed h).1 k h'
    · have : k = n := by omega
      subst this; exact hl
  cur_s := fun h k hk hkl => hI.cur_s h k (by omega) hkl
  close := hI.close
  fmem := by
    intro β hβ f hf; obtain ⟨h1, h2, h3, h4⟩ := hI.fmem β hβ f hf; exact ⟨by omega, h2, h3, h4⟩
  Kblk := by
    intro β hβ; obtain ⟨h1, h2, h3⟩ := hI.Kblk β hβ
    refine ⟨h1, h2, fun f hf => ?_⟩
    obtain ⟨j, hj⟩ := h3 f hf; exact ⟨j, by rw [blockSum_succ_heavy R n _ hl]; exact hj⟩
  job := by
    intro k hk hlk
    rcases Nat.lt_or_ge k n with h | h
    · exact hI.job k h hlk
    · have : k = n := by omega
      subst this; rw [hl] at hlk; cases hlk

/-! ## Opening a block -/

theorem nbOf_open (a : Rat) (st : St d) : nbOf (openBlock d a st) = nbOf st + 1 := by
  cases h : st.opn <;> simp [nbOf, openBlock, h]

theorem bk_open_old (a : Rat) (st : St d) (β : Nat) (hβ : β < nbOf st) : bk (openBlock d a st) β = bk st β := by
  cases h : st.opn
  · simp [nbOf, h] at hβ
    simp [bk, openBlock, h, hβ]
  · simp [nbOf, h] at hβ
    rcases Nat.lt_or_ge β st.done.length with h1 | h1
    · simp [bk, openBlock, h, h1, List.getElem_append_left]; intro h2; omega
    · have : β = st.done.length := by omega
      subst this; simp [bk, openBlock, h]

theorem bk_open_new (a : Rat) (st : St d) :
    bk (openBlock d a st) (nbOf st) = { s := a, boff := st.next, K := d, f := none } := by
  cases h : st.opn <;> simp [bk, nbOf, openBlock, h]

theorem done_open_length (a : Rat) (st : St d) : (openBlock d a st).done.length = nbOf st := by
  cases h : st.opn <;> simp [nbOf, openBlock, h]

theorem inv_open {R : List (Job d)} {m M : Rat} (hR : RunOK R m M) {n : Nat} {st : St d} (hI : Inv R n st)
    (hn : n < R.length) (hneed : needNew (goneR R) (aR R n) st = true) : Inv R n (openBlock d (aR R n) st) := by
  -- closure of the old current block when it was open
  have hcl : st.opn = true → ∃ f, st.cur.f = some f ∧ depR R f ≤ aR R n := by
    intro ho
    simp only [needNew, ho, Bool.not_true, Bool.false_or] at hneed
    rcases hcf : st.cur.f with _ | f
    · rw [hcf] at hneed; simp at hneed
    · rw [hcf] at hneed; simp only at hneed
      have hcur : bk st st.done.length = st.cur := bk_cur
      have hlt : st.done.length < nbOf st := by simp [nbOf, ho]
      have hfm := hI.fmem _ hlt f (by rw [hcur]; exact hcf)
      rw [goneR_eq (by omega)] at hneed
      exact ⟨f, rfl, by simpa using hneed⟩
  -- labels of earlier jobs avoid the new base range
  have hlabs : ∀ s, ∀ k < n, labR R k ≠ 2 * (st.next + s) := by
    intro s k hk
    cases hl : lightR R k
    · rw [hI.lab_heavy k hk hl]; omega
    · obtain ⟨L, hL, hLn⟩ := hI.lab_light k hk hl; rw [hL]; omega
  have hnb := nbOf_open (aR R n) st
  have hold := bk_open_old (aR R n) st
  have hnew := bk_open_new (aR R n) st
  refine
    { K_ge := Nat.le_refl d
      pool := fun _ => ⟨poolInv_nil d d, fun p hp => by simp [openBlock] at hp⟩
      labSum_le := hI.labSum_le
      lab_light := fun k hk hl => by
        obtain ⟨L, hL, hLn⟩ := hI.lab_light k hk hl; exact ⟨L, hL, by simp [openBlock]; omega⟩
      lab_heavy := hI.lab_heavy
      slot_eq := fun s j => by
        simp only [openBlock, slotLoad_nil]; exact labSum_eq_zero_of (hlabs s) j
      off_next := fun _ => by simp [openBlock]
      boff_next := fun _ => by simp [openBlock]; omega
      cum_le := fun _ j => by
        simp only [openBlock, cumLoad, listSum_nil]; exact blockSum_nonneg hR n _ (by omega) j
      fresh := fun _ _ => by simp [openBlock]
      closed := fun h => by simp [openBlock] at h
      cur_s := fun _ k hk hkl => by simp only [openBlock]; exact hR.ord n k hk hkl
      close := ?_
      fmem := ?_
      Kblk := ?_
      job := ?_ }
  · intro β hβ
    rw [hnb] at hβ
    rcases Nat.lt_or_ge (β + 1) (nbOf st) with h | h
    · rw [hold β (by omega), hold (β + 1) h]; exact hI.close β h
    · have hβe : β + 1 = nbOf st := by omega
      have ho : st.opn = true := by
        cases ho : st.opn
        · have := (hI.closed ho).2; simp [nbOf, ho, this] at hβe
        · rfl
      obtain ⟨f, hf, hdep⟩ := hcl ho
      have hβd : β = st.done.length := by simp [nbOf, ho] at hβe; omega
      refine ⟨f, ?_, ?_⟩
      · rw [hold β (by omega), hβd, bk_cur]; exact hf
      · rw [hβe, hnew]; exact hdep
  · intro β hβ f hf
    rw [hnb] at hβ
    rcases Nat.lt_or_ge β (nbOf st) with h | h
    · rw [hold β h] at hf ⊢; exact hI.fmem β h f hf
    · have : β = nbOf st := by omega
      subst this; rw [hnew] at hf; cases hf
  · intro β hβ
    rw [hnb] at hβ
    rcases Nat.lt_or_ge β (nbOf st) with h | h
    · rw [hold β h]; exact hI.Kblk β h
    · have : β = nbOf st := by omega
      subst this; rw [hnew]; exact ⟨Nat.le_refl d, fun _ => rfl, fun f hf => by cases hf⟩
  · intro k hk hlk
    obtain ⟨hβ, ⟨L, hL, hb1, hb2, hb3⟩, hs, hdep, hnext⟩ := hI.job k hk hlk
    refine ⟨by rw [hnb]; omega, ?_⟩
    rw [JobOK, hold _ hβ]
    refine ⟨⟨L, hL, hb1, hb2, hb3⟩, hs, hdep, ?_⟩
    intro h1
    rw [hnb] at h1
    rcases Nat.lt_or_ge (blkR R k + 1) (nbOf st) with h | h
    · rw [hold _ h]; exact hnext h
    · have hβe : blkR R k + 1 = nbOf st := by omega
      rw [hβe, hnew]; simp only
      have ho : st.opn = true := by
        cases ho : st.opn
        · have := (hI.closed ho).1 k hk; rw [this] at hlk; cases hlk
        · rfl
      obtain ⟨f, hf, hdepf⟩ := hcl ho
      have hβd : blkR R k = st.done.length := by simp [nbOf, ho] at hβe; omega
      have hbf : (bk st (blkR R k)).f = some f := by rw [hβd, bk_cur]; exact hf
      have hfm := hI.fmem _ hβ f hbf
      rcases Nat.lt_or_ge k f with hkf | hkf
      · have h1 := hR.ord k f (by omega) (by omega)
        have h2 := hR.dur f (by omega)
        have := hR.mpos
        grind
      · have := hdep f hbf hkf; grind

/-! ## Placing a light job: the fitting case -/

theorem labSum_succ_light {R : List (Job d)} {n : Nat} (L L' : Nat) (hlab : labR R n = L') (j : Fin d) :
    labSum R (n + 1) L j = labSum R n L j + (if L' = L then xsR R n j else 0) := by
  rw [labSum_succ, hlab]

theorem blockSum_succ_light (R : List (Job d)) (n β : Nat) (hl : lightR R n = true) (hb : blkR R n = β) (j : Fin d) :
    blockSum R (n + 1) β j = blockSum R n β j + xsR R n j := by
  rw [blockSum_succ]; simp [hl, hb]

theorem blockSum_succ_other (R : List (Job d)) (n β : Nat) (hb : blkR R n ≠ β) (j : Fin d) :
    blockSum R (n + 1) β j = blockSum R n β j := by
  rw [blockSum_succ]; simp [hb]; grind

theorem inv_place_fit {R : List (Job d)} {m M : Rat} (hR : RunOK R m M) {n : Nat} {st : St d} (hI : Inv R n st)
    (hn : n < R.length) (hl : lightR R n = true) (ho : st.opn = true)
    (hfdep : ∀ f, st.cur.f = some f → aR R n < depR R f) (hblk : blkR R n = st.done.length)
    (hfit : ∀ j, cumLoad st.hs j + xsR R n j ≤ (st.cur.K : Rat))
    (hlab : labR R n = 2 * (st.off + choosePool d st.cur.K st.hs (xsR R n))) :
    Inv R (n + 1) { st with hs := st.hs ++ [(xsR R n, choosePool d st.cur.K st.hs (xsR R n))] } := by
  have hd := hR.d1
  have hK := hI.K_ge
  obtain ⟨hpool, hlv⟩ := hI.pool ho
  have hx := lightVec_of hR hn hl
  have hspec := choosePool_spec d st.cur.K hd hK st.hs hpool.2.2.2 hpool.1 (xsR R n) hx
  generalize hc : choosePool d st.cur.K st.hs (xsR R n) = c at hspec hlab ⊢
  obtain ⟨hc16, _, _⟩ := hspec
  have hpool' : PoolInv d st.cur.K (st.hs ++ [(xsR R n, c)]) := by
    have := poolInv_step d st.cur.K hd hK st.hs hpool (xsR R n) hx hfit; rw [hc] at this; exact this
  have hlv' : ∀ p ∈ st.hs ++ [(xsR R n, c)], LightVec d p.1 := by
    intro p hp; rcases List.mem_append.mp hp with h | h
    · exact hlv p h
    · simp at h; rw [h]; exact hx
  have hon := hI.off_next ho
  have hbn := hI.boff_next ho
  have hcurlt : st.done.length < nbOf st := by simp [nbOf, ho]
  -- the block structure is unchanged
  have hnb : nbOf { st with hs := st.hs ++ [(xsR R n, c)] } = nbOf st := rfl
  have hbk : ∀ β, bk { st with hs := st.hs ++ [(xsR R n, c)] } β = bk st β := fun β => rfl
  refine
    { K_ge := hK
      pool := fun _ => ⟨hpool', hlv'⟩
      labSum_le := ?_
      lab_light := ?_
      lab_heavy := ?_
      slot_eq := ?_
      off_next := hI.off_next
      boff_next := hI.boff_next
      cum_le := ?_
      fresh := hI.fresh
      closed := fun h => by simp [ho] at h
      cur_s := fun h k hk hkl => hI.cur_s ho k (by omega) hkl
      close := hI.close
      fmem := ?_
      Kblk := ?_
      job := ?_ }
  · intro L j
    rw [labSum_succ_light L _ hlab]
    by_cases hL : 2 * (st.off + c) = L
    · subst hL
      rw [hI.slot_eq c j]
      have h1 := slotLoad_le_one d st.cur.K hd hK _ hpool' hlv' c j
      rw [slotLoad_append] at h1; simpa using h1
    · simp only [hL, ↓reduceIte]; have := hI.labSum_le L j; grind
  · intro k hk hlk
    rcases Nat.lt_or_ge k n with h | h
    · exact hI.lab_light k h hlk
    · have : k = n := by omega
      subst this; exact ⟨st.off + c, hlab, by simp; omega⟩
  · intro k hk hlk
    rcases Nat.lt_or_ge k n with h | h
    · exact hI.lab_heavy k h hlk
    · have : k = n := by omega
      subst this; rw [hl] at hlk; cases hlk
  · intro s j
    simp only
    rw [labSum_succ_light _ _ hlab, hI.slot_eq s j, slotLoad_append]
    by_cases hcs : c = s
    · subst hcs; simp
    · have : 2 * (st.off + c) ≠ 2 * (st.off + s) := by omega
      simp [this, hcs]
  · intro _ j
    simp only
    rw [cumLoad_append, blockSum_succ_light R n _ hl hblk]
    have := hI.cum_le ho j; grind
  · intro β hβ f hf
    obtain ⟨h1, h2, h3, h4⟩ := hI.fmem β hβ f hf; exact ⟨by omega, h2, h3, h4⟩
  · intro β hβ
    obtain ⟨h1, h2, h3⟩ := hI.Kblk β hβ
    refine ⟨h1, h2, fun f hf => ?_⟩
    obtain ⟨j, hj⟩ := h3 f hf
    exact ⟨j, by have := blockSum_mono hR n β hn j; grind⟩
  · intro k hk hlk
    rcases Nat.lt_or_ge k n with h | h
    · exact hI.job k h hlk
    · have : k = n := by omega
      subst this
      refine ⟨by rw [hblk]; exact hcurlt, ?_⟩
      simp only [JobOK, hbk, hblk, bk_cur]
      refine ⟨⟨st.off + c, hlab, by omega, by omega, ?_⟩, hI.cur_s ho k (Nat.le_refl _) hn, fun f hf _ => hfdep f hf, ?_⟩
      · intro hpre
        rcases hcf : st.cur.f with _ | f
        · have := hI.fresh ho hcf; omega
        · have hfm := hI.fmem _ hcurlt f (by rw [bk_cur]; exact hcf)
          have := hpre f hcf; omega
      · intro h'; simp [nbOf, ho] at h'

/-! ## Placing a light job: the overflow case -/

/-- State after an overflow placement. -/
def overSt (st : St d) (n : Nat) (x : Fin d → Rat) : St d :=
  { next := st.next + 16 * (2 * st.cur.K), opn := st.opn, off := st.next,
    hs := [(x, choosePool d (2 * st.cur.K) [] x)],
    cur := { s := st.cur.s, boff := st.cur.boff, K := 2 * st.cur.K, f := st.cur.f.or (some n) },
    done := st.done }

theorem or_some_cases (o : Option Nat) (n f : Nat) (h : o.or (some n) = some f) : o = some f ∨ (o = none ∧ f = n) := by
  cases o with
  | none => simp at h; exact Or.inr ⟨rfl, h.symm⟩
  | some g => simp at h; exact Or.inl (by rw [h])

theorem inv_place_over {R : List (Job d)} {m M : Rat} (hR : RunOK R m M) {n : Nat} {st : St d} (hI : Inv R n st)
    (hn : n < R.length) (hl : lightR R n = true) (ho : st.opn = true)
    (hfdep : ∀ f, st.cur.f = some f → aR R n < depR R f) (hblk : blkR R n = st.done.length)
    (hov : ∃ j, (st.cur.K : Rat) < cumLoad st.hs j + xsR R n j)
    (hlab : labR R n = 2 * (st.next + choosePool d (2 * st.cur.K) [] (xsR R n))) :
    Inv R (n + 1) (overSt st n (xsR R n)) := by
  have hd := hR.d1
  have hK := hI.K_ge
  have hx := lightVec_of hR hn hl
  have hon := hI.off_next ho
  have hbn := hI.boff_next ho
  have hcurlt : st.done.length < nbOf st := by simp [nbOf, ho]
  have hK2 : d ≤ 2 * st.cur.K := by omega
  have hspec := choosePool_spec d (2 * st.cur.K) hd hK2 [] (fun p hp => by cases hp) (by rw [Phi_nil]; exact Rat.le_refl) (xsR R n) hx
  have hpool' := poolInv_step d (2 * st.cur.K) hd hK2 [] (poolInv_nil d _) (xsR R n) hx (fun j => by
    simp only [cumLoad, listSum_nil]
    have h1 := hR.x1 n hn j
    have h2 : ((1 : Nat) : Rat) ≤ ((2 * st.cur.K : Nat) : Rat) := natCast_le' (by omega)
    have h3 : ((1 : Nat) : Rat) = 1 := rfl
    grind)
  simp only [List.nil_append] at hpool'
  generalize hc : choosePool d (2 * st.cur.K) [] (xsR R n) = c at hspec hlab hpool'
  obtain ⟨hc16, _, _⟩ := hspec
  generalize hst' : overSt st n (xsR R n) = st'
  have e_next : st'.next = st.next + 16 * (2 * st.cur.K) := by rw [← hst']; rfl
  have e_opn : st'.opn = st.opn := by rw [← hst']; rfl
  have e_off : st'.off = st.next := by rw [← hst']; rfl
  have e_hs : st'.hs = [(xsR R n, c)] := by rw [← hst', ← hc]; rfl
  have e_cur : st'.cur = { s := st.cur.s, boff := st.cur.boff, K := 2 * st.cur.K, f := st.cur.f.or (some n) } := by
    rw [← hst']; rfl
  have e_done : st'.done = st.done := by rw [← hst']; rfl
  have hnb : nbOf st' = nbOf st := by simp [nbOf, e_done, e_opn]
  have hbk_old : ∀ β < st.done.length, bk st' β = bk st β := by
    intro β hβ; simp [bk, e_done, hβ]
  have hbk_cur : bk st' st.done.length = { s := st.cur.s, boff := st.cur.boff, K := 2 * st.cur.K, f := st.cur.f.or (some n) } := by
    simp [bk, e_done, e_cur]
  have hbk_s : ∀ β, β < nbOf st → (bk st' β).s = (bk st β).s := by
    intro β hβ
    rcases Nat.lt_or_ge β st.done.length with h | h
    · rw [hbk_old β h]
    · have : β = st.done.length := by simp [nbOf, ho] at hβ; omega
      subst this; rw [hbk_cur, bk_cur]
  have hlabs : ∀ k < n, labR R k ≠ 2 * (st.next + c) := by
    intro k hk
    cases hlk : lightR R k
    · rw [hI.lab_heavy k hk hlk]; omega
    · obtain ⟨L, hL, hLn⟩ := hI.lab_light k hk hlk; rw [hL]; omega
  have hlabs' : ∀ s, ∀ k < n, labR R k ≠ 2 * (st.next + s) := by
    intro s k hk
    cases hlk : lightR R k
    · rw [hI.lab_heavy k hk hlk]; omega
    · obtain ⟨L, hL, hLn⟩ := hI.lab_light k hk hlk; rw [hL]; omega
  refine
    { K_ge := by rw [e_cur]; exact hK2
      pool := fun _ => by
        rw [e_cur, e_hs]; refine ⟨hpool', fun p hp => ?_⟩
        simp at hp; rw [hp]; exact hx
      labSum_le := ?_
      lab_light := ?_
      lab_heavy := ?_
      slot_eq := ?_
      off_next := fun _ => by rw [e_off, e_cur, e_next]
      boff_next := fun _ => by rw [e_next, e_cur]; simp only; omega
      cum_le := ?_
      fresh := fun _ h => by rw [e_cur] at h; cases hcf : st.cur.f <;> simp [hcf] at h
      closed := fun h => by rw [e_opn] at h; simp [ho] at h
      cur_s := fun _ k hk hkl => by rw [e_cur]; exact hI.cur_s ho k (by omega) hkl
      close := ?_
      fmem := ?_
      Kblk := ?_
      job := ?_ }
  · intro L j
    rw [labSum_succ_light L _ hlab]
    by_cases hL : 2 * (st.next + c) = L
    · subst hL
      rw [labSum_eq_zero_of hlabs j]; simp only [↓reduceIte]; have := hR.x1 n hn j; grind
    · simp only [hL, ↓reduceIte]; have := hI.labSum_le L j; grind
  · intro k hk hlk
    rw [e_next]
    rcases Nat.lt_or_ge k n with h | h
    · obtain ⟨L, hL, hLn⟩ := hI.lab_light k h hlk; exact ⟨L, hL, by omega⟩
    · have : k = n := by omega
      subst this; exact ⟨st.next + c, hlab, by omega⟩
  · intro k hk hlk
    rcases Nat.lt_or_ge k n with h | h
    · exact hI.lab_heavy k h hlk
    · have : k = n := by omega
      subst this; rw [hl] at hlk; cases hlk
  · intro s j
    rw [e_off, e_hs]
    rw [labSum_succ_light _ _ hlab, labSum_eq_zero_of (hlabs' s) j]
    have e : slotLoad [(xsR R n, c)] s j = slotLoad ([] ++ [(xsR R n, c)]) s j := rfl
    rw [e, slotLoad_append, slotLoad_nil]
    by_cases hcs : c = s
    · subst hcs; simp
    · have : 2 * (st.next + c) ≠ 2 * (st.next + s) := by omega
      simp [this, hcs]
  · intro _ j
    rw [e_hs, e_done]
    rw [blockSum_succ_light R n _ hl hblk]
    have e : cumLoad [(xsR R n, c)] j = cumLoad ([] ++ [(xsR R n, c)]) j := rfl
    rw [e, cumLoad_append]; simp only [cumLoad, listSum_nil]
    have := blockSum_nonneg hR n st.done.length (by omega) j; grind
  · intro β hβ
    rw [hnb] at hβ
    have hβ' : β < st.done.length := by simp [nbOf, ho] at hβ; omega
    obtain ⟨f, hf, hdep⟩ := hI.close β hβ
    refine ⟨f, by rw [hbk_old β hβ']; exact hf, by rw [hbk_s (β + 1) hβ]; exact hdep⟩
  · intro β hβ f hf
    rw [hnb] at hβ
    rcases Nat.lt_or_ge β st.done.length with h | h
    · rw [hbk_old β h] at hf ⊢; obtain ⟨h1, h2, h3, h4⟩ := hI.fmem β hβ f hf; exact ⟨by omega, h2, h3, h4⟩
    · have : β = st.done.length := by simp [nbOf, ho] at hβ; omega
      subst this
      rw [hbk_cur] at hf ⊢; simp only at hf ⊢
      rcases or_some_cases _ _ _ hf with h1 | ⟨_, h2⟩
      · have := hI.fmem _ hcurlt f (by rw [bk_cur]; exact h1)
        rw [bk_cur] at this; obtain ⟨a1, a2, a3, a4⟩ := this; exact ⟨by omega, a2, a3, a4⟩
      · subst h2; exact ⟨by omega, hl, hblk, hI.cur_s ho _ (Nat.le_refl _) hn⟩
  · intro β hβ
    rw [hnb] at hβ
    rcases Nat.lt_or_ge β st.done.length with h | h
    · rw [hbk_old β h]
      obtain ⟨h1, h2, h3⟩ := hI.Kblk β hβ
      refine ⟨h1, h2, fun f hf => ?_⟩
      obtain ⟨j, hj⟩ := h3 f hf
      exact ⟨j, by have := blockSum_mono hR n β hn j; grind⟩
    · have : β = st.done.length := by simp [nbOf, ho] at hβ; omega
      subst this
      rw [hbk_cur]; simp only
      refine ⟨hK2, fun h => by cases hcf : st.cur.f <;> simp [hcf] at h, fun f _ => ?_⟩
      obtain ⟨j, hj⟩ := hov
      refine ⟨j, ?_⟩
      rw [blockSum_succ_light R n _ hl hblk]
      have := hI.cum_le ho j
      have e : ((2 * st.cur.K : Nat) : Rat) = 2 * (st.cur.K : Rat) := by grind
      rw [e]; grind
  · intro k hk hlk
    rw [hnb]
    rcases Nat.lt_or_ge k n with h | h
    · obtain ⟨hβ, ⟨L, hL, hb1, hb2, hb3⟩, hs, hdep, hnext⟩ := hI.job k h hlk
      refine ⟨hβ, ?_⟩
      rcases Nat.lt_or_ge (blkR R k) st.done.length with hb | hb
      · simp only [JobOK, hbk_old _ hb]
        refine ⟨⟨L, hL, hb1, hb2, hb3⟩, hs, hdep, fun h' => ?_⟩
        rw [hnb] at h'; rw [hbk_s _ h']; exact hnext h'
      · have hbe : blkR R k = st.done.length := by simp [nbOf, ho] at hβ; omega
        rw [hbe] at hb1 hb2 hb3 hs hdep
        rw [bk_cur] at hb1 hb2 hb3 hs hdep
        simp only [JobOK, hbe, hbk_cur]
        refine ⟨⟨L, hL, hb1, by omega, ?_⟩, hs, ?_, fun h' => by rw [hnb] at h'; simp [nbOf, ho] at h'⟩
        · intro hpre
          apply hb3; intro f hf; apply hpre f; simp [hf]
        · intro f hf hfk
          rcases or_some_cases _ _ _ hf with h1 | ⟨_, h2⟩
          · exact hdep f h1 hfk
          · omega
    · have hkn : k = n := by omega
      rw [hkn]
      refine ⟨by rw [hblk]; exact hcurlt, ?_⟩
      simp only [JobOK, hblk, hbk_cur]
      refine ⟨⟨st.next + c, hlab, by omega, by omega, ?_⟩, hI.cur_s ho n (Nat.le_refl _) hn, ?_, ?_⟩
      · intro hpre
        exfalso
        rcases hcf : st.cur.f with _ | f
        · have := hpre n (by simp [hcf]); omega
        · have hfm := hI.fmem _ hcurlt f (by rw [bk_cur]; exact hcf)
          have := hpre f (by simp [hcf]); omega
      · intro f hf hfk
        rcases or_some_cases _ _ _ hf with h1 | ⟨_, h2⟩
        · exact hfdep f h1
        · rw [h2]; have := hR.dur n hn; have := hR.mpos; grind
      · intro h'; rw [hnb] at h'; simp [nbOf, ho] at h'

/-! ## One step and the whole run -/

theorem place_done (i : Nat) (x : Fin d → Rat) (st : St d) : (place d i x st).1.done = st.done := by
  unfold place; split <;> rfl

theorem inv_light_pre {R : List (Job d)} {m M : Rat} (hR : RunOK R m M) {n : Nat} {st : St d} (hI : Inv R n st)
    (hn : n < R.length) :
    let st1 := if needNew (goneR R) (aR R n) st then openBlock d (aR R n) st else st
    Inv R n st1 ∧ st1.opn = true ∧ ∀ f, st1.cur.f = some f → aR R n < depR R f := by
  intro st1
  by_cases hneed : needNew (goneR R) (aR R n) st = true
  · have e : st1 = openBlock d (aR R n) st := by simp only [st1, hneed, ↓reduceIte]
    rw [e]
    exact ⟨inv_open hR hI hn hneed, by simp [openBlock], fun f hf => by simp [openBlock] at hf⟩
  · have e : st1 = st := by simp only [st1, hneed]; simp
    rw [e]
    simp only [needNew, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or] at hneed
    obtain ⟨ho, hm⟩ := hneed
    have ho' : st.opn = true := by cases h : st.opn <;> simp_all
    refine ⟨hI, ho', fun f hf => ?_⟩
    rw [hf] at hm; simp only at hm
    have hcurlt : st.done.length < nbOf st := by simp [nbOf, ho']
    have hfm := hI.fmem _ hcurlt f (by rw [bk_cur]; exact hf)
    rw [goneR_eq (by omega)] at hm
    simp only [decide_eq_true_eq] at hm
    grind

theorem inv_step {R : List (Job d)} {m M : Rat} (hR : RunOK R m M) {n : Nat} (hI : Inv R n (stR R n))
    (hn : n < R.length) : Inv R (n + 1) (stR R (n + 1)) := by
  have hlab := labR_eq R n
  rw [stR_succ]
  unfold stepSt at hlab ⊢
  cases hl : isLight d (xsR R n)
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hlab ⊢
    exact inv_heavy hR hI hn (by simp [lightR, hl]) hlab
  · simp only [hl, ↓reduceIte] at hlab ⊢
    have hl' : lightR R n = true := by simp [lightR, hl]
    obtain ⟨hI1, ho1, hf1⟩ := inv_light_pre hR hI hn
    generalize hst1 : (if needNew (goneR R) (aR R n) (stR R n) = true then openBlock d (aR R n) (stR R n) else stR R n) = st1
      at hI1 ho1 hf1 hlab ⊢
    have hblk : blkR R n = st1.done.length := by
      simp only [blkR]; rw [stR_succ]; unfold stepSt; simp only [hl, ↓reduceIte]; rw [hst1, place_done]
    unfold place at hlab ⊢
    by_cases hfit : ((List.finRange d).all fun j => decide (cumLoad st1.hs j + xsR R n j ≤ (st1.cur.K : Rat))) = true
    · simp only [hfit, ↓reduceIte] at hlab ⊢
      refine inv_place_fit hR hI1 hn hl' ho1 hf1 hblk (fun j => ?_) hlab
      rw [List.all_eq_true] at hfit; simpa using hfit j (List.mem_finRange j)
    · simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hlab ⊢
      have hov : ∃ j, (st1.cur.K : Rat) < cumLoad st1.hs j + xsR R n j := by
        rw [List.all_eq_true] at hfit
        rcases Classical.em (∃ j, (st1.cur.K : Rat) < cumLoad st1.hs j + xsR R n j) with h | h
        · exact h
        · exfalso; apply hfit; intro j _
          simp only [decide_eq_true_eq]
          rcases Classical.em (cumLoad st1.hs j + xsR R n j ≤ (st1.cur.K : Rat)) with h2 | h2
          · exact h2
          · exact absurd ⟨j, by grind⟩ h
      exact inv_place_over hR hI1 hn hl' ho1 hf1 hblk hov hlab

theorem inv_run {R : List (Job d)} {m M : Rat} (hR : RunOK R m M) : ∀ n ≤ R.length, Inv R n (stR R n) := by
  intro n
  induction n with
  | zero => intro _; exact inv_init R
  | succ k ih => intro hk; exact inv_step hR (ih (by omega)) (by omega)

end DVBP
