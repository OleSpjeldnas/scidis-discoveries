import UnaryPinwheelScheduling.UBranch
import UnaryPinwheelScheduling.UScan
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}

def Hit (A : Type) [Indexer A] (i : ℕ) := ∃ a : A, indexKey a = i
structure Dom (Γ : Ctx) (A : Γ.X → Type) [∀ x, Indexer (A x)] : Prop where
  bound : ∃ b, R Γ b ∧ ∀ x (a : A x), indexKey a < b x
  valid : ∀ {Δ} (m : Map Δ Γ) {i}, R Δ i → Tst Δ (fun x => Hit (A (m x)) (i x))

variable {A B : Γ.X → Type} [∀ x, Indexer (A x)] [∀ x, Indexer (B x)]
lemma Dom.up (h : Dom Γ A) (m : Map Δ Γ) : Dom Δ (fun x => A (m x)) := by
  obtain ⟨b,hb,hq⟩ := h.bound
  exact ⟨⟨_,hb.up m,fun x => hq _⟩,fun u _ hi => h.valid (m.comp u) hi⟩
lemma Dom.hit (h : Dom Γ A) {i} (hi : R Γ i) : Tst Γ (fun x => Hit (A x) (i x)) :=
  h.valid (.refl _) hi
lemma fin {n} (h : R Γ n) : Dom Γ (fun x => Fin (n x)) := by
  refine ⟨⟨_,h,fun _ a => a.isLt⟩,?_⟩
  intro Δ m i hi
  exact (hi.lt (h.up m)).congr fun x =>
    ⟨fun e => ⟨⟨_,e⟩,rfl⟩,by rintro ⟨a,e⟩; rw [← e]; exact a.isLt⟩

lemma pairCap {a b : Γ.X → ℕ} (ha : R Γ a) (hb : R Γ b) :
    ∃ n, R Γ n ∧ ∀ x i j, i < a x → j < b x → Nat.pair i j < n x := by
  refine ⟨_,((((ha.mul ha).add (hb.mul hb)).add ha).add hb).add (k 1),?_⟩
  intro x i j hi hj
  have := Nat.mul_le_mul hi.le hi.le
  have := Nat.mul_le_mul hj.le hj.le
  unfold Nat.pair
  split <;> omega

lemma Dom.prod (a : Dom Γ A) (b : Dom Γ B) : Dom Γ (fun x => A x × B x) := by
  obtain ⟨s,hs,sa⟩ := a.bound
  obtain ⟨t,ht,tb⟩ := b.bound
  obtain ⟨n,hn,h⟩ := pairCap hs ht
  refine ⟨⟨_,hn,fun x p => h _ _ _ (sa x p.1) (tb x p.2)⟩,?_⟩
  intro Δ m i hi
  apply ((a.valid m hi.l).and (b.valid m hi.r)).congr
  intro x
  constructor
  · rintro ⟨⟨u,hu⟩,v,hv⟩
    exact ⟨(u,v), (congrArg₂ Nat.pair hu hv).trans (Nat.pair_unpair _)⟩
  · rintro ⟨⟨u,v⟩,e⟩
    change Nat.pair (indexKey u) (indexKey v) = i x at e
    exact ⟨⟨u,by simp [← e]⟩,v,by simp [← e]⟩

lemma Dom.sum (a : Dom Γ A) (b : Dom Γ B) : Dom Γ (fun x => A x ⊕ B x) := by
  obtain ⟨s,hs,sa⟩ := a.bound
  obtain ⟨t,ht,tb⟩ := b.bound
  obtain ⟨n,hn,h⟩ := pairCap (Γ:=Γ) (k 2) (hs.add ht)
  refine ⟨⟨_,hn,?_⟩,?_⟩
  · rintro x (u|v)
    · exact h x 0 _ (by decide) ((sa x u).trans_le (Nat.le_add_right ..))
    · exact h x 1 _ (by decide) ((tb x v).trans_le (Nat.le_add_left ..))
  intro Δ m i hi
  apply (((hi.l.eq (k 0)).and (a.valid m hi.r)).or
    ((hi.l.eq (k 1)).and (b.valid m hi.r))).congr
  intro x
  constructor
  · rintro (⟨e,u,hu⟩|⟨e,v,hv⟩)
    · exact ⟨.inl u,(congrArg₂ Nat.pair e.symm hu).trans (Nat.pair_unpair _)⟩
    · exact ⟨.inr v,(congrArg₂ Nat.pair e.symm hv).trans (Nat.pair_unpair _)⟩
  · rintro ⟨u|v,e⟩
    · change Nat.pair 0 (indexKey u) = i x at e
      exact .inl ⟨by simp [← e],u,by simp [← e]⟩
    · change Nat.pair 1 (indexKey v) = i x at e
      exact .inr ⟨by simp [← e],v,by simp [← e]⟩

lemma Dom.opt (a : Dom Γ A) : Dom Γ (fun x => Option (A x)) := by
  obtain ⟨s,hs,sa⟩ := a.bound
  refine ⟨⟨_,hs.add (k 1),?_⟩,?_⟩
  · rintro x (_|v)
    · exact Nat.succ_pos _
    · exact Nat.succ_lt_succ (sa x v)
  intro Δ m i hi
  apply ((hi.eq (k 0)).or (a.valid m (hi.sub (k 1)))).congr
  intro x
  constructor
  · rintro (e|⟨v,hv⟩)
    · exact ⟨none,e.symm⟩
    · by_cases e : i x = 0
      · exact ⟨none,e.symm⟩
      · exact ⟨some v,show indexKey v + 1 = i x by omega⟩
  · rintro ⟨_|v,e⟩
    · exact .inl e.symm
    · change indexKey v + 1 = i x at e
      exact .inr ⟨v,by omega⟩

def Query (Γ : Ctx) (A : Γ.X → Type) [∀ x, Indexer (A x)] (F : ∀ x, A x → ℕ) :=
  ∀ {Δ} (m : Map Δ Γ) (v : ∀ x, A (m x)), KeyR Δ v → R Δ (fun x => F (m x) (v x))
def Check (Γ : Ctx) (A : Γ.X → Type) [∀ x, Indexer (A x)] (P : ∀ x, A x → Prop) :=
  ∀ {Δ} (m : Map Δ Γ) (v : ∀ x, A (m x)), KeyR Δ v → Tst Δ (fun x => P (m x) (v x))

lemma Dom.guard (a : Dom Γ A) {i} (hi : R Γ i) {P : ∀ x, A x → Prop}
    (h : Check Γ A P) :
    Tst Γ (fun x => ∃ v : A x, indexKey v = i x ∧ P x v) := by
  let D := fun x => {v : A x // indexKey v = i x}
  have p : Tst Γ (fun x => Nonempty (D x)) :=
    (a.hit hi).congr (fun _ => ⟨fun ⟨v,e⟩ => ⟨⟨v,e⟩⟩,fun ⟨v⟩ => ⟨_,v.2⟩⟩)
  refine (Tst.guard (B:=fun x (v : D x) => P x v.val) p ?_ ?_).congr ?_
  · intro Δ m v
    exact h m (fun x => (v x).val) ((hi.up m).congr (fun x => (v x).2.symm))
  · intro x
    exact ⟨fun u v => Subtype.ext (inj (u.2.trans v.2.symm))⟩
  · intro x
    exact ⟨fun ⟨v,hv⟩ => ⟨_,v.2,hv⟩,fun ⟨v,e,hv⟩ => ⟨⟨v,e⟩,hv⟩⟩

lemma Dom.sub (a : Dom Γ A) {P : ∀ x, A x → Prop}
    (h : Check Γ A P) : Dom Γ (fun x => Subtype (P x)) := by
  obtain ⟨s,hs,sa⟩ := a.bound
  refine ⟨⟨_,hs,fun x v => sa x v.val⟩,?_⟩
  intro Δ m i hi
  apply ((a.up m).guard hi (P:=fun x => P (m x)) (fun u => h (m.comp u))).congr
  exact fun _ => ⟨fun ⟨v,e,hv⟩ => ⟨⟨v,hv⟩,e⟩,fun ⟨v,e⟩ => ⟨_,e,v.2⟩⟩
end Loop.U
