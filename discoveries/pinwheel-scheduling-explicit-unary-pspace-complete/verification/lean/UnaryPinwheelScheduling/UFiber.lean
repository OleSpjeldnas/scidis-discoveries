import UnaryPinwheelScheduling.UDomain
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}

variable {A : Γ.X → Type} [∀ x, Indexer (A x)]
variable {D : ∀ x, A x → Type} [idD : ∀ x a, Indexer (D x a)]
def fiber (Γ : Ctx) (A : Γ.X → Type) [∀ x, Indexer (A x)] :=
  extendBy Γ (Sigma A) Sigma.fst (fun y => indexKey y.2)
def base (Γ : Ctx) (A : Γ.X → Type) [∀ x, Indexer (A x)] : Map (fiber Γ A) Γ :=
  back Sigma.fst (fun y => indexKey y.2)
lemma arg (Γ : Ctx) (A : Γ.X → Type) [∀ x, Indexer (A x)] :
    KeyR (fiber Γ A) (fun y => y.2) := ⟨.var none, fun _ => rfl⟩

lemma Dom.fiberBound (h : Dom Γ A) {f : Sigma A → ℕ} (hf : R (fiber Γ A) f) :
    ∃ b, R Γ b ∧ ∀ y : Sigma A, f y ≤ b y.1 := by
  obtain ⟨n,hn,hl⟩ := h.bound
  obtain ⟨t,ht⟩ := hf
  obtain ⟨s,hs⟩ := Γ.bound
  obtain ⟨B,⟨d,hd⟩,hb⟩ := poly t
  let g := fun x => eval (Γ.w x) (Γ.env x) s
  have hg : R Γ g := ⟨s,fun _ => rfl⟩
  refine ⟨_,((((length Γ).add hg).add hn).add (k 2)).pow d,fun y => ?_⟩
  rw [← ht y]
  apply (cost ..).trans
  refine (hb ((Γ.w y.1).length + g y.1 + n y.1) _ _ ?_ ?_).trans (hd _)
  · exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  · rintro (_|a)
    · exact (hl _ y.2).le.trans (Nat.le_add_left ..)
    · exact (hs _ a).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

lemma Dom.sigma (h : Dom Γ A)
    (d : ∀ {Δ} (m : Map Δ Γ) (a : ∀ x, A (m x)), KeyR Δ a →
      Dom Δ (fun x => D (m x) (a x))) : Dom Γ (fun x => Σ y, D x y) := by
  obtain ⟨n,hn,hl⟩ := h.bound
  let : ∀ x : (fiber Γ A).X, Indexer (D (base Γ A x) x.2) := fun x => idD _ _
  obtain ⟨f,hf,hv⟩ := (d (base Γ A) _ (arg Γ A)).bound
  obtain ⟨b,hb,le⟩ := h.fiberBound hf
  obtain ⟨s,hs,sp⟩ := pairCap hn hb
  refine ⟨⟨_,hs,fun x y => sp x _ _ (hl x y.1) ((hv ⟨x,y.1⟩ y.2).trans_le (le _))⟩,?_⟩
  intro Δ m i hi
  apply ((h.up m).guard hi.l (P:=fun x a => Hit (D (m x) a) (i x).unpair.2)
    (fun u v e => @Dom.hit _ (fun x => D (m (u x)) (v x)) (fun x => idD _ _) (d (m.comp u) v e) _ (hi.r.up u))).congr
  intro x
  constructor
  · rintro ⟨a,ha,v,hv⟩
    exact ⟨⟨a,v⟩,(congrArg₂ Nat.pair ha hv).trans (Nat.pair_unpair _)⟩
  · rintro ⟨⟨a,v⟩,e⟩
    change Nat.pair (indexKey a) (indexKey v) = i x at e
    exact ⟨a,by simp [← e],v,by simp [← e]⟩

variable {F : ∀ x, A x → ℕ}
def pad (F : ∀ x, A x → ℕ) (x : Γ.X) (i : ℕ) :=
  if h : Hit (A x) i then F x h.choose else 0
lemma pad_key (F : ∀ x, A x → ℕ) (x : Γ.X) (a : A x) :
    pad F x (indexKey a) = F x a := by
  have h : Hit (A x) (indexKey a) := ⟨a,rfl⟩
  rw [pad,dite_eq_left h,inj h.choose_spec]

lemma Dom.each (h : Dom Γ A) (hf : Query Γ A F) (n : Γ.X → ℕ) : Each Γ n (pad F) := by
  intro Δ m i hi _
  apply R.split (h.valid m hi)
  · intro Θ u hu
    apply (hf (m.comp u) (fun x => (hu x).choose) ((hi.up u).congr
      (fun x => (hu x).choose_spec.symm))).congr
    intro x
    rw [pad,dite_eq_left (hu x)]
    rfl
  · intro Θ u hu
    exact (k 0).congr (fun x => by rw [pad,dite_eq_right (hu x)])

variable [∀ x, Fintype (A x)]
lemma Dom.total (h : Dom Γ A) (hf : Query Γ A F) :
    R Γ (fun x => ∑ a : A x, F x a) := by
  obtain ⟨n,hn,hl⟩ := h.bound
  apply (hn.sumRange (h.each hf n)).congr
  intro x
  let s := (Finset.univ : Finset (A x)).image indexKey
  have sub : s ⊆ Finset.range (n x) := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (hl x a)
  rw [← Finset.sum_subset sub]
  · unfold s
    rw [Finset.sum_image inj.injOn]
    exact Finset.sum_congr rfl (fun a _ => pad_key F x a)
  · intro i _ hi
    rw [pad,dite_eq_right]
    exact fun ⟨a,e⟩ => hi (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,e⟩)
lemma Dom.maximum (h : Dom Γ A) (hf : Query Γ A F) :
    R Γ (fun x => Finset.univ.sup (F x)) := by
  obtain ⟨n,hn,hl⟩ := h.bound
  apply (hn.supRange (h.each hf n)).congr
  intro x
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    unfold pad
    split
    · exact Finset.le_sup (f:=F x) (Finset.mem_univ _)
    · exact Nat.zero_le _
  · apply Finset.sup_le
    intro a _
    rw [← pad_key F x a]
    exact Finset.le_sup (f:=pad F x) (Finset.mem_range.mpr (hl _ _))

lemma Dom.card (h : Dom Γ A) : R Γ (fun x => Fintype.card (A x)) := by
  apply (h.total (F:=fun _ _ => 1) (fun _ _ _ => k 1)).congr
  intro x
  simp
lemma Dom.ex (h : Dom Γ A) {P : ∀ x, A x → Prop} (p : Check Γ A P) :
    Tst Γ (fun x => ∃ a, P x a) := by
  apply (h.sub p).card.nz.congr
  intro x
  rw [← Nat.pos_iff_ne_zero,Fintype.card_pos_iff,nonempty_subtype]
lemma Dom.all (h : Dom Γ A) {P : ∀ x, A x → Prop} (p : Check Γ A P) :
    Tst Γ (fun x => ∀ a, P x a) := by
  apply (h.ex (P:=fun x a => ¬P x a) (fun m v e => (p m v e).not)).not.congr
  intro x
  simp
end Loop.U
#print axioms Loop.U.Dom.sigma
#print axioms Loop.U.Dom.total
#print axioms Loop.U.Dom.maximum
