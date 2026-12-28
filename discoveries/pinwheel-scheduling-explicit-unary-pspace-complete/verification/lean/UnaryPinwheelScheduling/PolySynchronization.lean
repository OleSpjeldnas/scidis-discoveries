import UnaryPinwheelScheduling.PolyCalendarBoard
noncomputable section
open UnaryPinwheel
namespace PolyBridge.Cal
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {c : PrescribedCalendar}

def par := res (show 0 < 2 by decide)
def idx (c : PrescribedCalendar) := res (mp c)
def base (c : PrescribedCalendar) := res (board c).hm

lemma par_eq {s t : ℤ} : par s = par t ↔ s ≡ t [ZMOD 2] := res_eq _
lemma idx_eq {s t : ℤ} : idx c s = idx c t ↔ s ≡ t [ZMOD (c.M : ℤ)] := res_eq _
lemma base_eq {s t : ℤ} : base c s = base c t ↔ par s = par t ∧ idx c s = idx c t := by
  rw [par_eq,idx_eq,base,res_eq]
  exact mod_prod (mc c) s t

lemma par_uniq {x y z : Fin 2} (h : x ≠ z) (g : y ≠ z) : x = y := by
  apply Fin.ext; rw [Ne, Fin.ext_iff] at h g; omega

@[simp] lemma par_step (t : ℤ) : par (t+2) = par t := by
  rw [par_eq]; exact Int.add_emod_right t 2

@[simp] lemma idx_fin (i : I c) : idx c i.val = i := res_fin ..
@[simp] lemma par_fin (i : Fin 2) : par i.val = i := res_fin ..
@[simp] lemma base_fin (i : Fin (board c).m) : base c i.val = i := res_fin ..

abbrev Sol (c : PrescribedCalendar) := (board c).Schedule (loc c)
abbrev Bid (l : L c) := (spec c l).BlockerIdx
def block (S : Sol c) (l : L c) (x : Bid l) : ℤ := ((S.P l).basePhase x).val
def here (l : L c) (x : Bid l) := endpoint c l x.1
def hb (x : H c) : J c := .inr (.inl x)
def mb (x : Miss c) : J c := .inr (.inr x)
def app (x : A c ⊕ G c) : J c := .inl x

lemma exists_bid (l : L c) (e : Fin (k c l)) : ∃ b : Bid l, b.1 = e := by
  have hp : 0 < (spec c l).blockerCount e := by
    have := (spec c l).hk; have := (spec c l).hk_lt_q
    unfold LinkSpec.blockerCount; split <;> omega
  exact ⟨⟨e,⟨0,hp⟩⟩,rfl⟩

lemma on_bid {x : C c} {i : I c} {g : G c} (h : On c i g x) :
    ∃ b : Bid (i,g), here (i,g) b = x := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨b,hb'⟩ := exists_bid (i,g) e
  exact ⟨b,congrArg (endpoint c (i,g)) hb'⟩

variable (S : Sol c)

lemma separated {l k : L c} {x : Bid l} {y : Bid k}
    (h : here l x = here k y) (he : base c (block S l x) = base c (block S k y)) : l = k := by
  by_contra hn
  apply S.separate l k hn x y h
  have h₁ : base c (block S l x) = (S.P l).basePhase x := res_fin ..
  have h₂ : base c (block S k y) = (S.P k).basePhase y := res_fin ..
  exact congrArg Fin.val (h₁.symm.trans (he.trans h₂))

lemma fixed_avoid {l : L c} (b : Bid l) {j : J c} (h : (board c).fixed j = some (here l b)) :
    ¬block S l b ≡ S.phase j [ZMOD ((board c).b j : ℤ)] := by
  intro he
  let t := (S.linkPhase l b).choose
  have hm := ((S.linkPhase l b).choose_spec t).mp (Int.ModEq.refl _)
  have hr : base c (block S l b) = base c t := (res_fin ..).trans hm.1
  have hd : block S l b ≡ t [ZMOD ((board c).b j : ℤ)] :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr ((board c).div j)) ((res_eq _).mp hr)
  exact S.avoid t j l b (hd.symm.trans he) hm.1 hm.2 (S.atName j _ h t)

lemma helper_avoid (x : H c) {l : L c} {b : Bid l} (h : here l b = x.val) :
    par (block S l b) ≠ par (S.phase (hb x)) :=
  fun he => fixed_avoid S b (j := hb x) (congrArg some h.symm) (par_eq.mp he)

lemma helper_same (x : H c) {l k : L c} {b : Bid l} {d : Bid k}
    (h : here l b = x.val) (g : here k d = x.val) :
    par (block S l b) = par (block S k d) :=
  par_uniq (helper_avoid S x h) (helper_avoid S x g)

lemma helper_single (x : H c) (l : L c) (b d : Bid l)
    (h : here l b = x.val) (g : here l d = x.val) :
    (S.P l).basePhase b = (S.P l).basePhase d := by
  choose y hy using fun i => helper_on c i x
  choose z hz using fun i => on_bid (hy i)
  let f : I c → I c := fun i => idx c (block S (i,y i) (z i))
  have detect (k : L c) (w : Bid k) (hw : here k w = x.val) (i : I c)
      (he : f i = idx c (block S k w)) : i = k.1 :=
    congrArg Prod.fst (separated S ((hz i).trans hw.symm)
      (base_eq.mpr ⟨helper_same S x (hz i) hw,he⟩))
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j he => detect (j,y j) (z j) (hz j) i he,rfl⟩
  have val (w : Bid l) (hw : here l w = x.val) : f l.1 = idx c (block S l w) := by
    obtain ⟨i,hi⟩ := bij.2 (idx c (block S l w))
    exact (congrArg f (detect l w hw i hi)).symm.trans hi
  have e := base_eq.mpr ⟨helper_same S x h g,(val b h).symm.trans (val d g)⟩
  exact (res_fin ..).symm.trans (e.trans (res_fin ..))

instance columnsInhabited (c : PrescribedCalendar) : Nonempty (C c) := ⟨lo c⟩

lemma sync (l : L c) :
    ∃ r, ∀ b : Bid l, (S.P l).basePhase b = r := by
  have hd := fun r => (S.P l).countAt_dvd_of_const_due r (S.constDue (saturated c) l r)
  rcases l with ⟨i,_|a⟩
  · refine (S.P (i,none)).sync_of_single_residue hd fun e => ?_
    obtain ⟨⟨f,j⟩,h⟩ := exists_bid (i,none) e
    change f = e at h; subst f
    exact ⟨(S.P (i,none)).basePhase ⟨e,j⟩,fun u =>
      helper_single S (masterEq c i e).val _ ⟨e,u⟩ ⟨e,j⟩ rfl rfl⟩
  · exact (S.P (i,some a)).sync_pair rfl hd

def time (l : L c) : ℤ := ((sync S l).choose).val
lemma synced (l : L c) (b : Bid l) : block S l b = time S l :=
  congrArg (fun i => (i.val : ℤ)) ((sync S l).choose_spec b)

lemma link_eq {i j : I c} {g f : G c} {x : C c}
    (h : On c i g x) (d : On c j f x) (e : base c (time S (i,g)) = base c (time S (j,f))) :
    (i,g) = (j,f) := by
  obtain ⟨b,hb'⟩ := on_bid h
  obtain ⟨a,ha⟩ := on_bid d
  exact separated S (hb'.trans ha.symm) (by rw [synced,synced]; exact e)

lemma par_avoid (x : H c) {i : I c} {g : G c} (h : On c i g x.val) :
    par (time S (i,g)) ≠ par (S.phase (hb x)) := by
  obtain ⟨b,he⟩ := on_bid h
  rw [← synced S _ b]
  exact helper_avoid S x he

def test := par (time S (⟨0,mp c⟩,none))
lemma master_par (i : I c) : par (time S (i,none)) = test S :=
  par_uniq (par_avoid S (loM c i).val (lo_on c i))
    (par_avoid S (loM c i).val (lo_on c ⟨0,mp c⟩))

lemma other (j : I c) : ∃ i : I c, i ≠ j := by
  have := c.hM_ge3
  by_cases h : j.val = 0
  · exact ⟨⟨1,by omega⟩,by intro e; have := congrArg Fin.val e; simp only at this; omega⟩
  · exact ⟨⟨0,by omega⟩,by intro e; exact h (congrArg Fin.val e.symm)⟩

lemma helper_phase (x : H c) : par (S.phase (hb x)) ≠ test S := by
  have he : ∃ i, On c i none x.val := by
    by_cases h : ∃ j a, x.val = aux c j a
    · obtain ⟨j,a,r⟩ := h
      obtain ⟨i,hi⟩ := other j
      exact ⟨i,r.symm ▸ other_on c hi a⟩
    · exact ⟨⟨0,mp c⟩,(onM ..).mpr ⟨x.2,fun a e => h ⟨_,a,e⟩⟩⟩
  obtain ⟨i,hi⟩ := he
  rw [← master_par S i]
  exact (par_avoid S x hi).symm

def project (i : I c) := idx c (time S (i,none))

lemma proj_bij : Function.Bijective (project S) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => ?_,rfl⟩
  exact congrArg Prod.fst (link_eq S (lo_on c i) (lo_on c j)
    (base_eq.mpr ⟨(master_par S i).trans (master_par S j).symm,h⟩))

lemma link_phase (i : I c) (g : G c) :
    par (time S (i,g)) = test S ∧ idx c (time S (i,g)) = project S i := by
  rcases g with _|a
  · exact ⟨master_par S i,rfl⟩
  have hh : On c i (some a) (auxH c i a).val := (onP ..).mpr (.inr rfl)
  have hp := par_uniq (par_avoid S (auxH c i a) hh) (helper_phase S (auxH c i a)).symm
  refine ⟨hp,?_⟩
  obtain ⟨j,hj⟩ := (proj_bij S).2 (idx c (time S (i,some a)))
  by_cases h : j = i
  · exact hj.symm.trans (congrArg _ h)
  · have he := link_eq S (other_on c h a) hh (base_eq.mpr ⟨(master_par S j).trans hp.symm,hj⟩)
    exact (h (congrArg Prod.fst he)).elim
