import UnaryPinwheelScheduling.PolyFlatDaily

noncomputable section
open UnaryPinwheel
namespace PolyBridge.Win
open Cal
open scoped Classical
set_option maxHeartbeats 800000

variable (c : PrescribedCalendar)
abbrev O := (board c).Jobs
def oldF := (board c).flat
def n := Fintype.card (C c)
def K := n c + 1
def U := n c + 2
def W := 2*n c + 1
abbrev Name := Fin (W c)
abbrev Layer := Fin (U c)
abbrev Index := Fin (K c)
lemma np : 0 < n c := Fintype.card_pos
lemma kp : 2 ≤ K c := by have := np c; unfold K; omega
lemma up : 0 < U c := by unfold U;omega
instance nameNE : Nonempty (Name c) := ⟨⟨0,by unfold W;omega⟩⟩

def old (x : C c) : Name c := ⟨loc c x + 1,by
  have h : loc c x < n c := loc_lt c x
  unfold W; omega⟩
lemma old_inj : Function.Injective (old c) := by
  intro x y h; have hh := congrArg Fin.val h
  exact (loc_bij c).1 (Fin.ext (Nat.add_right_cancel hh))

def mid : Name c := ⟨n c,by unfold W;omega⟩
lemma mid_old : ∃ x, old c x = mid c := by
  have := np c
  obtain ⟨x,h⟩ := (loc_bij c).2 ⟨n c - 1,by change _ < n c;omega⟩
  have hh : loc c x = n c - 1 := congrArg Fin.val h
  exact ⟨x,Fin.ext (by simp only [old,mid,hh];omega)⟩
def win (i e : Index c) : Name c := ⟨i.val + e.val,by
  have := i.isLt;have := e.isLt;unfold K at *;unfold W;omega⟩
lemma win_inj (i : Index c) : Function.Injective (win c i) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
lemma win_mid (i : Index c) : ∃ e, win c i e = mid c := by
  have hi := i.isLt;unfold K at hi
  exact ⟨⟨n c-i.val,by unfold K;omega⟩,Fin.ext (by simp only [win,mid];omega)⟩

def zero : Layer c := ⟨0,up c⟩
def which (i : Index c) : Layer c := ⟨i.val+1,by have := i.isLt;unfold K at this;unfold U;omega⟩
lemma which_inj : Function.Injective (which c) := by
  intro i j h; exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
lemma which_ne (i : Index c) : which c i ≠ zero c := by
  intro e; have := congrArg Fin.val e; simp [which,zero] at this

abbrev Used := C c ⊕ (Index c × Index c)
def useAt : Used c → Name c × Layer c
  | .inl x => (old c x,zero c)
  | .inr (i,e) => (win c i e,which c i)
abbrev Gap := {p : Name c × Layer c // ∀ u, p ≠ useAt c u}

lemma use_inj : Function.Injective (useAt c) := by
  rintro (x|⟨i,e⟩) (y|⟨j,f⟩) h
  · exact congrArg Sum.inl (old_inj c (congrArg Prod.fst h))
  · exact (which_ne c j (congrArg Prod.snd h.symm)).elim
  · exact (which_ne c i (congrArg Prod.snd h)).elim
  · have he : i = j := which_inj c (congrArg Prod.snd h)
    subst j
    rw [win_inj c i (show win c i e = win c i f from congrArg Prod.fst h)]

lemma gap_card : Fintype.card (Gap c) + (n c + K c * K c) = W c * U c := by
  have h := injectCard (useAt c) (use_inj c)
  unfold n C
  simp only [Used,Fintype.card_sum,Fintype.card_prod,Index,Name,Layer,Fintype.card_fin] at h ⊢
  exact h

def th := U c + Finset.univ.sup (oldF c).b
def T := (Nat.find (Nat.exists_infinite_primes (th c + 1)))
lemma tPrime : (T c).Prime := (Nat.find_spec (Nat.exists_infinite_primes _)).2
lemma tp : 0 < T c := (tPrime c).pos
lemma tu : U c < T c := by
  have h : th c + 1 ≤ T c := (Nat.find_spec (Nat.exists_infinite_primes _)).1
  unfold th at h;omega
lemma tb (j : O c) : (oldF c).b j < T c := by
  have h : th c + 1 ≤ T c := (Nat.find_spec (Nat.exists_infinite_primes _)).1
  have hh := Finset.le_sup (f := (oldF c).b) (Finset.mem_univ j)
  unfold th at h;omega
lemma cop_lt {a p : ℕ} (hp : p.Prime) (ha : 0 < a) (h : a < p) : p.Coprime a :=
  hp.coprime_iff_not_dvd.mpr fun d => h.not_ge (Nat.le_of_dvd ha d)
lemma cop_ut : (U c).Coprime (T c) := (cop_lt (tPrime c) (up c) (tu c)).symm
abbrev Subr := Fin (T c)
abbrev Links := Index c × Subr c
def qW (l : Links c) := primesAfter (T c) (Canon.rank _ l).val
lemma qs (l : Links c) : T c < qW c l ∧ (qW c l).Prime := (primesAfter_spec _).2 _
lemma qq {l k : Links c} (h : l ≠ k) : (qW c l).Coprime (qW c k) :=
  (Nat.coprime_primes (qs c l).2 (qs c k).2).mpr fun he =>
    h ((Canon.rank _).injective (Fin.ext ((primesAfter_spec _).1.injective he)))
lemma qu (l : Links c) : (qW c l).Coprime (U c) :=
  cop_lt (qs c l).2 (up c) ((tu c).trans (qs c l).1)
lemma qt (l : Links c) : (qW c l).Coprime (T c) :=
  cop_lt (qs c l).2 (tp c) (qs c l).1

def link (l : Links c) : LinkSpec where
  k := K c
  hk := kp c
  m := U c * T c
  hm := Nat.mul_pos (up c) (tp c)
  q := qW c l
  hq_prime := (qs c l).2
  hk_lt_q := lt_trans (show K c < U c by unfold K U;omega) ((tu c).trans (qs c l).1)
  hq_cop_m := ((qu c l).mul_right (qt c l)).symm
  desig := ⟨0,by have := kp c;omega⟩
abbrev WB (l : Links c) := (link c l).BlockerIdx
abbrev Job := (O c ⊕ Index c) ⊕ (Gap c ⊕ (Σ l, WB c l))
def orig (j : O c) : Job c := .inl (.inl j)
def new (i : Index c) : Job c := .inl (.inr i)
def pad (x : Gap c) : Job c := .inr (.inl x)
def guard (l : Links c) (x : WB c l) : Job c := .inr (.inr ⟨l,x⟩)

def daily : Flat (Name c) (Job c) where
  b
    | .inl (.inl j) => U c * (oldF c).b j
    | .inr (.inr ⟨l,_⟩) => U c * T c * qW c l
    | _ => U c
  hb := by
    rintro ((j|i)|(x|⟨l,b⟩))
    · exact Nat.mul_pos (up c) ((oldF c).hb j)
    · exact up c
    · exact up c
    · exact Nat.mul_pos (link c l).hm (qs c l).2.pos
  d
    | .inl (.inl j) => (oldF c).d j
    | .inl (.inr _) => n c
    | _ => 0
  fixed
    | .inl (.inl j) => ((oldF c).fixed j).map (old c)
    | .inl (.inr _) => none
    | .inr (.inl x) => some x.val.1
    | .inr (.inr ⟨l,b⟩) => some (win c l.1 b.1)

def bundle (l : Links c) : (daily c).Bundle (link c l) where
  job := guard c l
  inj _ _ h := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2
  name := win c l.1
  on _ := rfl
  period _ := rfl
  fresh := by
    rintro ((j|i)|(x|⟨k,b⟩)) hn
    · exact (qu c l).mul_right (cop_lt (qs c l).2 ((oldF c).hb j) ((tb c j).trans (qs c l).1))
    · exact qu c l
    · exact qu c l
    · have h : l ≠ k := by intro e; subst k; exact hn ⟨b,rfl⟩
      exact ((qu c l).mul_right (qt c l)).mul_right (qq c h)

def scaled (l : L c) : LinkSpec where
  k := (spec c l).k
  hk := (spec c l).hk
  m := U c * (spec c l).m
  hm := Nat.mul_pos (up c) (spec c l).hm
  q := q c l
  hq_prime := (qspec c l).2
  hk_lt_q := (spec c l).hk_lt_q
  hq_cop_m := Nat.Coprime.mul_left (cop_lt (qspec c l).2 (up c)
    (by have := (qspec c l).1; unfold U n bound at *; omega)).symm (spec c l).hq_cop_m
  desig := (spec c l).desig

lemma old_prime_lt (l : L c) : q c l < T c := by
  let e : Fin (k c l) := ⟨0,by have := kge c l;omega⟩
  obtain ⟨b,_⟩ := exists_bid l e
  have h : (spec c l).m * (q c l) < T c := tb c (.inr ⟨l,b⟩)
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (spec c l).hm) h

def oldBundle (l : L c) : (daily c).Bundle (scaled c l) where
  job x := orig c (.inr ⟨l,x⟩)
  inj _ _ h := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h)))).2
  name e := old c (endpoint c l e)
  on _ := rfl
  period _ := (Nat.mul_assoc ..).symm
  fresh := by
    have hu := Nat.Coprime.of_dvd_right (dvd_mul_right (U c) (spec c l).m)
      (scaled c l).hq_cop_m.symm
    rintro ((j|i)|(x|⟨k,b⟩)) hn
    · have h : j ∉ Set.range ((board c).bundle l).job := by
        rintro ⟨a,rfl⟩; exact hn ⟨a,rfl⟩
      exact hu.mul_right (((board c).bundle l).fresh j h)
    · exact hu
    · exact hu
    · have ho := old_prime_lt c l
      exact (hu.mul_right (cop_lt (tPrime c) (qspec c l).2.pos ho).symm).mul_right
        (cop_lt (qs c k).2 (qspec c l).2.pos (ho.trans (qs c k).1)).symm

lemma sat : (daily c).Sat := by
  have hu : (U c : ℚ) ≠ 0 := by exact_mod_cast (up c).ne'
  have ht : (T c : ℚ) ≠ 0 := by exact_mod_cast (tp c).ne'
  have ho : (∑ j : O c, (1 : ℚ) / ((U c * (oldF c).b j : ℕ) : ℚ)) = n c / (U c : ℚ) := by
    have h : (∑ j, (1 : ℚ) / (oldF c).b j) = n c := saturated c
    rw [←h,div_eq_mul_inv (∑ j, (1 : ℚ) / (oldF c).b j),Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [Nat.cast_mul,mul_comm,div_mul_eq_div_div,div_eq_mul_inv (_ / _)]
  have hl (l : Links c) : (∑ _ : WB c l, (1 : ℚ) / ((U c * T c * qW c l : ℕ) : ℚ))
      = n c / ((U c : ℚ)*T c) := by
    have hq : (qW c l : ℚ) ≠ 0 := by exact_mod_cast (qs c l).2.ne_zero
    simp only [Finset.sum_const, Finset.card_univ, WB, LinkSpec.card_blockerIdx, nsmul_eq_mul]
    simp only [link,K,Nat.add_sub_cancel,Nat.cast_mul]
    field_simp
  rw [Flat.Sat,Fintype.sum_sum_type,Fintype.sum_sum_type]
  conv_lhs => rhs; rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  change ((∑ j : O c, (1 : ℚ) / ((U c * (oldF c).b j : ℕ) : ℚ)) +
    ∑ _ : Index c, (1 : ℚ) / U c) + ((∑ _ : Gap c, (1 : ℚ) / U c) +
    ∑ l, ∑ _ : WB c l, (1 : ℚ) / ((U c * T c * qW c l : ℕ) : ℚ)) = _
  rw [ho]
  have hg : (Fintype.card (Gap c) : ℚ) + (n c + (K c : ℚ)*K c) = W c * (U c : ℚ) := by
    exact_mod_cast gap_card c
  simp only [hl]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Links,Index,Name,Subr,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  field_simp
  unfold K at *
  push_cast at *
  linarith

lemma old_exists (x : C c) : ∃ j, (oldF c).fixed j = some x := by
  by_cases h : Read c x
  · obtain ⟨i,a,rfl⟩ := h
    obtain ⟨b,hb⟩ := on_bid ((onP c i a _).2 (.inl rfl))
    exact ⟨.inr ⟨(i,some a),b⟩,congrArg some hb⟩
  · exact ⟨.inl (.inr (.inl ⟨x,h⟩)),rfl⟩

lemma old_d (j : O c) : (oldF c).d j < n c := by
  have h := np c
  have hn : D c < n c := by
    unfold n C; rw [Fintype.card_sum,Fintype.card_fin];unfold high;omega
  rcases j with (((_|_)|_)|_)
  · rename_i a;change asc c a < n c
    cases a <;> simp only [asc] <;> unfold D at * <;> omega
  · change n c - 1 < n c;omega
  · exact h
  · exact h
lemma old_b (j : O c) (h : (oldF c).fixed j = none) : (oldF c).b j = 2 := by
  rcases j with ((_ | (_|_))|⟨_,_⟩) <;> first | rfl | cases h
end PolyBridge.Win
