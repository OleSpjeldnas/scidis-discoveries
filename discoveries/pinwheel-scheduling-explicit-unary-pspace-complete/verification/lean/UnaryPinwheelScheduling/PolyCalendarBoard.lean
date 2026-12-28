import UnaryPinwheelScheduling.PolyLinkBoard

open UnaryPinwheel
noncomputable section
namespace PolyBridge
open scoped Classical
set_option linter.unusedSectionVars false

lemma injectCard {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) :
    Fintype.card {b : β // ∀ a, b ≠ f a} + Fintype.card α = Fintype.card β := by
  let g : {b : β // ∀ a, b ≠ f a} ⊕ α → β := Sum.elim Subtype.val f
  have h : Function.Bijective g := by
    constructor
    · rintro (x|x) (y|y) he
      · exact congrArg Sum.inl (Subtype.ext he)
      · exact (x.2 y he).elim
      · exact (y.2 x he.symm).elim
      · exact congrArg Sum.inr (hf he)
    · intro b
      by_cases h : ∀ a, b ≠ f a
      · exact ⟨.inl ⟨b,h⟩,rfl⟩
      · push Not at h
        obtain ⟨a,ha⟩ := h
        exact ⟨.inr a,ha.symm⟩
  simpa using Fintype.card_congr (Equiv.ofBijective g h)

def primesAfter (n : ℕ) : ℕ → ℕ
  | 0 => (Nat.find (Nat.exists_infinite_primes (n+1)))
  | i+1 => (Nat.find (Nat.exists_infinite_primes (primesAfter n i+1)))

lemma primesAfter_spec (n : ℕ) :
    StrictMono (primesAfter n) ∧ ∀ i, n < primesAfter n i ∧ (primesAfter n i).Prime := by
  have h : StrictMono (primesAfter n) :=
    strictMono_nat_of_lt_succ fun i => (Nat.find_spec (Nat.exists_infinite_primes (primesAfter n i+1))).1
  refine ⟨h,fun i => ⟨lt_of_lt_of_le ?_ (h.monotone (Nat.zero_le i)),?_⟩⟩
  · exact (Nat.find_spec (Nat.exists_infinite_primes (n+1))).1
  · cases i with
    | zero => exact (Nat.find_spec (Nat.exists_infinite_primes (n+1))).2
    | succ i => exact (Nat.find_spec (Nat.exists_infinite_primes (primesAfter n i+1))).2

namespace Cal
variable (c : PrescribedCalendar)

abbrev I := Fin c.M
abbrev A := Option (Fin c.rowSize)
abbrev G := Option (A c)
abbrev L := I c × G c
lemma mp : 0 < c.M := by have := c.hM_ge3; omega
lemma mc : Nat.Coprime 2 c.M := Nat.prime_two.coprime_iff_not_dvd.mpr (by
  have := c.hM_odd; omega)

def D := c.width + 1
def timer (i : I c) := 2 * D c + i.val * D c
def low := 2 * D c + c.M * D c
def high := low c + D c + 1
abbrev C := Fin (high c + 1) ⊕ (I c × A c)
def loc : C c → ℕ
  | .inl x => x.val
  | .inr x => high c + 1 + (Canon.rank (I c × A c) x).val

lemma loc_bij : Function.Bijective (fun x : C c =>
    (⟨loc c x, by
      rw [Fintype.card_sum,Fintype.card_fin]
      rcases x with x|x
      · simp only [loc]; omega
      · simp only [loc]; have := (Canon.rank _ x).isLt; omega⟩ : Fin (Fintype.card (C c)))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [Fintype.card_fin]⟩
  rintro (x|x) (y|y) h <;> have he := congrArg Fin.val h <;> simp only [loc] at he
  · exact congrArg Sum.inl (Fin.ext he)
  · omega
  · omega
  · exact congrArg Sum.inr ((Canon.rank _).injective (Fin.ext (Nat.add_left_cancel he)))

lemma loc_lt (x : C c) : loc c x < Fintype.card (C c) := by
  rw [Fintype.card_sum,Fintype.card_fin]
  rcases x with x|x
  · simp only [loc]; omega
  · simp only [loc]; have := (Canon.rank _ x).isLt; omega

lemma timer_lt (i : I c) : timer c i < low c := by
  have := Nat.mul_lt_mul_of_pos_right i.isLt (by unfold D; omega : 0 < D c)
  unfold timer low; omega

def tick (i : I c) : C c :=
  .inl ⟨timer c i, by have := timer_lt c i; unfold high; omega⟩
def lo : C c := .inl ⟨low c, by unfold high; omega⟩
def hi : C c := .inl ⟨high c, by omega⟩
def aux (i : I c) (a : A c) : C c := .inr (i,a)
def cell (i : I c) (h : ℕ) (hh : h ∈ c.rows i) : C c :=
  .inl ⟨h, by have := c.hrow_lt i _ hh; unfold high low D; omega⟩
def number (i : I c) := ((c.rows i).orderIsoOfFin (c.hrow_card i)).toEquiv
def row (i : I c) : A c → C c
  | none => tick c i
  | some j => cell c i _ (number c i j).2

lemma row_low (i : I c) (a : A c) : loc c (row c i a) < low c := by
  cases a with
  | none => exact timer_lt c i
  | some j =>
    change (number c i j).val < low c
    have := c.hrow_lt i _ (number c i j).2
    unfold low D; omega

lemma row_inj (i : I c) : Function.Injective (row c i) := by
  rintro (_|j) (_|k) h
  · rfl
  · have e := congrArg (loc c) h
    change timer c i = (number c i k).val at e
    have := c.hrow_lt i _ (number c i k).2
    unfold timer D at e; omega
  · have e := congrArg (loc c) h
    change (number c i j).val = timer c i at e
    have := c.hrow_lt i _ (number c i j).2
    unfold timer D at e; omega
  · exact congrArg some ((number c i).injective (Subtype.ext (congrArg (loc c) h)))

def Read (x : C c) := ∃ i a, x = row c i a
instance readDec (x : C c) : Decidable (Read c x) := by unfold Read; infer_instance
abbrev H := {x : C c // ¬ Read c x}
abbrev Reading := {x : C c // Read c x}
abbrev Miss := {p : I c × Reading c // ∀ a, p.2.val ≠ row c p.1 a}
abbrev Master (i : I c) := {x : H c // ∀ a, x.val ≠ aux c i a}

lemma help (x : C c) (h : low c ≤ loc c x) : ¬Read c x := by
  rintro ⟨i,a,rfl⟩; exact (row_low c i a).not_ge h

def auxH (i : I c) (a : A c) : H c :=
  ⟨aux c i a,help c _ (by simp only [loc,aux,high]; omega)⟩
def loM (i : I c) : Master c i :=
  ⟨⟨lo c, help c _ le_rfl⟩, fun a h => by cases h⟩
def hiM (i : I c) : Master c i :=
  ⟨⟨hi c, help c _ (by change low c ≤ high c; unfold high; omega)⟩, fun a h => by cases h⟩

lemma masterCard (i : I c) : Fintype.card (Master c i) + Fintype.card (A c) = Fintype.card (H c) := by
  have e := injectCard (auxH c i) (by
    intro a b h; exact congrArg Prod.snd (Sum.inr.inj (congrArg Subtype.val h)))
  have he : (fun x : H c => ∀ a, x ≠ auxH c i a) =
      (fun x : H c => ∀ a, x.val ≠ aux c i a) := by
    funext x; exact propext ⟨fun h a e => h a (Subtype.ext e),
      fun h a e => h a (congrArg Subtype.val e)⟩
  refine Eq.trans (congrArg (· + Fintype.card (A c)) ?_) e
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => Iff.of_eq (congrFun he.symm x)))

lemma missCard : Fintype.card (Miss c) + c.M * Fintype.card (A c) =
    c.M * Fintype.card (Reading c) := by
  let f : I c × A c → I c × Reading c :=
    fun p => (p.1,⟨row c p.1 p.2,p.1,p.2,rfl⟩)
  have e := injectCard f (by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have h : i = j := congrArg Prod.fst he
    subst j
    rw [row_inj c i (show row c i a = row c i b from congrArg (fun p => p.2.val) he)])
  have he : (fun x => ∀ p, x ≠ f p) =
      (fun x : I c × Reading c => ∀ a, x.2.val ≠ row c x.1 a) := by
    funext x; apply propext
    constructor
    · exact fun h a ha => h (x.1,a) (Prod.ext rfl (Subtype.ext ha))
    · rintro h ⟨i,a⟩ e'
      have hi : x.1 = i := congrArg Prod.fst e'
      subst i; exact h a (congrArg (fun p => p.2.val) e')
  simp only [Fintype.card_prod,I,Fintype.card_fin] at e
  refine Eq.trans (congrArg (· + c.M * Fintype.card (A c)) ?_) e
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => Iff.of_eq (congrFun he.symm x)))

def k : L c → ℕ
  | (i,none) => Fintype.card (Master c i)
  | (_,some _) => 2

lemma kge (l : L c) : 2 ≤ k c l := by
  rcases l with ⟨i,_|a⟩
  · have h : loM c i ≠ hiM c i := by
      intro he
      have hh : low c = high c := congrArg (fun x : Master c i => loc c x.val.val) he
      unfold high at hh; omega
    exact (show ({loM c i,hiM c i} : Finset _).card = 2 by simp [h]) ▸
      (Finset.card_le_univ {loM c i,hiM c i})
  · exact le_rfl

def masterEq (i : I c) := (Canon.rank (Master c i)).symm

def endpoint : ∀ l, Fin (k c l) → C c
  | (i,none), e => (masterEq c i e).val.val
  | (i,some a), e => if e.val = 0 then row c i a else aux c i a

lemma row_aux (i : I c) (a : A c) (j : I c) (b : A c) :
    row c i a ≠ aux c j b := by
  intro e; exact (auxH c j b).2 ⟨i,a,e.symm⟩

lemma end_inj (l : L c) : Function.Injective (endpoint c l) := by
  rcases l with ⟨i,_|a⟩
  · exact fun _ _ h => (masterEq c i).injective (Subtype.ext (Subtype.ext h))
  · intro e f h
    have he : e.val < 2 := e.isLt
    have hf : f.val < 2 := f.isLt
    simp only [endpoint] at h
    split_ifs at h
    · exact Fin.ext (by omega)
    · exact (row_aux c i a i a h).elim
    · exact (row_aux c i a i a h.symm).elim
    · exact Fin.ext (by omega)

def bound := Fintype.card (C c) + 2 + 2*c.M
def q (l : L c) := primesAfter (bound c) (Canon.rank _ l).val
lemma qspec (l : L c) : bound c < q c l ∧ (q c l).Prime :=
  (primesAfter_spec _).2 _

def spec (l : L c) : LinkSpec where
  k := k c l
  hk := kge c l
  m := 2*c.M
  hm := Nat.mul_pos (by decide) (mp c)
  q := q c l
  hq_prime := (qspec c l).2
  hk_lt_q := by
    have h := Fintype.card_le_of_injective _ (end_inj c l)
    rw [Fintype.card_fin] at h
    have := (qspec c l).1; unfold bound at this; omega
  hq_cop_m := by
    apply Nat.Coprime.symm
    apply ((qspec c l).2.coprime_iff_not_dvd).mpr
    intro hd
    have := Nat.le_of_dvd (Nat.mul_pos (by decide) (mp c)) hd
    have h := (qspec c l).1; unfold bound at h; omega
  desig := ⟨0,by have := kge c l; omega⟩

abbrev J := (A c ⊕ G c) ⊕ (H c ⊕ Miss c)
def asc : A c → ℕ
  | none => D c
  | some j => min c.width (c.ascents j)
def board : Board (C c) (J c) (L c) where
  m := 2*c.M
  hm := Nat.mul_pos (by decide) (mp c)
  b
    | .inr (.inr _) => c.M
    | _ => 2
  hb := by rintro (_|(_|_)) <;> first | exact mp c | exact Nat.zero_lt_succ 1
  div := by rintro (_|(_|_)) <;> first | exact dvd_mul_right .. | exact dvd_mul_left ..
  d
    | .inl (.inl a) => asc c a
    | .inl (.inr _) => Fintype.card (C c) - 1
    | .inr _ => 0
  fixed
    | .inl _ => none
    | .inr (.inl h) => some h.val
    | .inr (.inr p) => some p.val.2.val
  spec := spec c
  base _ := rfl
  cop := by
    intro l k h
    apply (Nat.coprime_primes (qspec c l).2 (qspec c k).2).mpr
    intro he
    exact h ((Canon.rank _).injective (Fin.ext ((primesAfter_spec _).1.injective he)))
  col := endpoint c
  inj := end_inj c

lemma sumK : (∑ l, (((spec c l).k : ℚ) - 1) / ((2*c.M : ℕ) : ℚ)) =
    (Fintype.card (H c) - 1 : ℚ) / 2 := by
  have hm : (c.M : ℚ) ≠ 0 := by exact_mod_cast (mp c).ne'
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  have h (i : I c) : (∑ a : G c, (((spec c (i,a)).k : ℚ) - 1)) =
      (Fintype.card (H c) : ℚ) - 1 := by
    rw [Fintype.sum_option]
    change (Fintype.card (Master c i) : ℚ) - 1 + (∑ _ : A c, (((2 : ℕ) : ℚ) - 1)) = _
    have he : (Fintype.card (Master c i) : ℚ) + Fintype.card (A c) = Fintype.card (H c) := by
      exact_mod_cast masterCard c i
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_ofNat]
    linarith
  simp only [h, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,I,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem saturated : (board c).Saturated := by
  rw [Board.Saturated, Board.rate]
  change (∑ j, (1 : ℚ) / (board c).b j) +
    (∑ l, (((spec c l).k : ℚ) - 1) / ((2*c.M : ℕ) : ℚ)) = _
  rw [sumK,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change ((∑ _ : A c, (1 : ℚ) / (2 : ℕ)) + (∑ _ : G c, (1 : ℚ) / (2 : ℕ)) +
    ((∑ _ : H c, (1 : ℚ) / (2 : ℕ)) + (∑ _ : Miss c, (1 : ℚ) / c.M))) + _ = _
  have hR : Fintype.card (H c) + Fintype.card (Reading c) = Fintype.card (C c) := by
    rw [show Fintype.card (H c) = _ from Fintype.card_subtype_compl (Read c)]
    exact Nat.sub_add_cancel (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  have hR' : (Fintype.card (H c) : ℚ) + Fintype.card (Reading c) = Fintype.card (C c) := by
    exact_mod_cast hR
  have hM : (Fintype.card (Miss c) : ℚ) + c.M * (Fintype.card (A c) : ℚ) =
      c.M * (Fintype.card (Reading c) : ℚ) := by exact_mod_cast missCard c
  have hm : (c.M : ℚ) ≠ 0 := by exact_mod_cast (mp c).ne'
  have hg : Fintype.card (G c) = Fintype.card (A c) + 1 := Fintype.card_option
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hg,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [← hR']
  field_simp
  linarith

def On (i : I c) (g : G c) (x : C c) := ∃ e, endpoint c (i,g) e = x

lemma onM (i : I c) (x : C c) :
    On c i none x ↔ ¬ Read c x ∧ ∀ a, x ≠ aux c i a := by
  constructor
  · rintro ⟨e,rfl⟩; exact ⟨(masterEq c i e).val.2,(masterEq c i e).2⟩
  · rintro ⟨h,g⟩
    obtain ⟨e,he⟩ := (masterEq c i).surjective ⟨⟨x,h⟩,g⟩
    exact ⟨e,congrArg (fun y : Master c i => y.val.val) he⟩

lemma onP (i : I c) (a : A c) (x : C c) :
    On c i (some a) x ↔ x = row c i a ∨ x = aux c i a := by
  constructor
  · rintro ⟨e,rfl⟩
    simp only [endpoint]; split <;> simp
  · rintro (rfl|rfl)
    · exact ⟨⟨0,by exact Nat.zero_lt_succ 1⟩,rfl⟩
    · exact ⟨⟨1,by exact Nat.lt_succ_self 1⟩,rfl⟩

lemma on_unique (i : I c) (x : C c) {g f : G c} (h : On c i g x) (u : On c i f x) : g = f := by
  rcases g with _|a <;> rcases f with _|b
  · rfl
  · obtain ⟨d,v⟩ := (onM ..).mp h
    rcases (onP ..).mp u with r|r
    · exact (d ⟨i,b,r⟩).elim
    · exact (v b r).elim
  · obtain ⟨d,v⟩ := (onM ..).mp u
    rcases (onP ..).mp h with r|r
    · exact (d ⟨i,a,r⟩).elim
    · exact (v a r).elim
  · rcases (onP ..).mp h with rfl|rfl <;> rcases (onP ..).mp u with r|r
    · exact congrArg some (row_inj c i r)
    · exact (row_aux c i a i b r).elim
    · exact (row_aux c i b i a r.symm).elim
    · exact congrArg some (congrArg Prod.snd (Sum.inr.inj r))

lemma helper_on (i : I c) (x : H c) : ∃ g, On c i g x.val := by
  by_cases h : ∀ a, x.val ≠ aux c i a
  · exact ⟨none,(onM ..).mpr ⟨x.2,h⟩⟩
  · push Not at h
    obtain ⟨a,r⟩ := h
    exact ⟨some a,(onP ..).mpr (.inr r)⟩

lemma read_on (i : I c) (g : G c) {x : C c} (hx : Read c x) (ho : On c i g x) :
    ∃ a, x = row c i a := by
  rcases g with _|a
  · exact (((onM ..).mp ho).1 hx).elim
  · rcases (onP ..).mp ho with r|rfl
    · exact ⟨a,r⟩
    · exact ((auxH c i a).2 hx).elim

lemma lo_on (i : I c) : On c i none (lo c) :=
  (onM ..).mpr ⟨(loM c i).val.2,(loM c i).2⟩
lemma hi_on (i : I c) : On c i none (hi c) :=
  (onM ..).mpr ⟨(hiM c i).val.2,(hiM c i).2⟩

lemma other_on {i j : I c} (h : i ≠ j) (a : A c) : On c i none (aux c j a) :=
  (onM ..).mpr ⟨(auxH c j a).2,fun _ e => h (congrArg Prod.fst (Sum.inr.inj e.symm))⟩

lemma connected {α : Type} (f : C c → α)
    (h : ∀ i g x y, On c i g x → On c i g y → f x = f y) (x : C c) : f x = f (lo c) := by
  have a (j : I c) (b : A c) : f (aux c j b) = f (lo c) := by
    have hm := c.hM_ge3
    let i : I c := if j.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hn : i ≠ j := by
      intro he
      have := congrArg Fin.val he
      unfold i at this; split at this <;> simp only at this <;> omega
    exact h i none _ _ (other_on c hn b) (lo_on c i)
  by_cases hr : Read c x
  · obtain ⟨i,b,rfl⟩ := hr
    exact (h i (some b) _ _ ((onP ..).mpr (.inl rfl)) ((onP ..).mpr (.inr rfl))).trans (a i b)
  · let i : I c := ⟨0,mp c⟩
    obtain ⟨g,hg⟩ := helper_on c i ⟨x,hr⟩
    rcases g with _|b
    · exact h i none _ _ hg (lo_on c i)
    · exact (h i (some b) _ _ hg ((onP ..).mpr (.inr rfl))).trans (a i b)

end Cal
end PolyBridge
#print axioms PolyBridge.Cal.saturated
#print axioms PolyBridge.Cal.connected
