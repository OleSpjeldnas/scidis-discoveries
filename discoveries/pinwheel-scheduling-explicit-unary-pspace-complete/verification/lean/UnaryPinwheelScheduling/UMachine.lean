import UnaryPinwheelScheduling.USelect
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}
open Machine Guard
variable {Q A G : Type} [Indexer Q] [Indexer A] [Indexer G]
variable {p : Γ.X → ℕ}

scoped instance : Indexer Bool where
  indexKey := Bool.toNat
  inj := by rintro (_|_) (_|_) e <;> first | rfl | cases e
lemma boolR {b : Γ.X → Bool} (h : Tst Γ (fun x => b x = true)) : KeyR Γ b := by
  apply (h.ite (k 1) (k 0)).congr
  intro x
  cases b x <;> rfl
lemma boolT {b : Γ.X → Bool} (h : KeyR Γ b) : Tst Γ (fun x => b x = true) :=
  key_eq h (b:=fun _ => true) (k 1)
lemma decR {P : Γ.X → Prop} [DecidablePred P] (h : Tst Γ P) :
    KeyR Γ (fun x => decide (P x)) :=
  boolR (h.congr fun x => by simp)
lemma constK {D : Type} [Indexer D] (d : D) : KeyR Γ (fun _ => d) := k _
lemma keyCases {v : ∀ x, Machine.Key (p x) Q A G} (hv : KeyR Γ v)
    (F : ∀ x, Machine.Key (p x) Q A G → ℕ)
    (a : ∀ {Δ} (m : Map Δ Γ) (u : Δ.X → Q), KeyR Δ u →
      R Δ (fun x => F (m x) (.inl (u x))))
    (b : ∀ {Δ} (m : Map Δ Γ) (u : ∀ x, Machine.Slot (p (m x)) A), KeyR Δ u →
      R Δ (fun x => F (m x) (.inr (.inl (u x)))))
    (d : ∀ {Δ} (m : Map Δ Γ) (u : ∀ x, Machine.Slot (p (m x)) A), KeyR Δ u →
      R Δ (fun x => F (m x) (.inr (.inr (.inl (u x))))))
    (e : ∀ {Δ} (m : Map Δ Γ) (u : ∀ x, Machine.Slot (p (m x)) G), KeyR Δ u →
      R Δ (fun x => F (m x) (.inr (.inr (.inr (.inl (u x)))))))
    (f : ∀ {Δ} (m : Map Δ Γ) (u : ∀ x, Machine.Slot (p (m x)) Unit), KeyR Δ u →
      R Δ (fun x => F (m x) (.inr (.inr (.inr (.inr (u x))))))) :
    R Γ (fun x => F x (v x)) := by
  apply R.sumCases hv
  · intro Δ m y hy eq; simp only [eq]; exact a m y hy
  · intro Δ m y hy eq
    simp only [eq]
    apply R.sumCases hy
    · intro Θ w z hz t; simp only [t]; exact b (m.comp w) z hz
    · intro Θ w z hz t
      simp only [t]
      apply R.sumCases hz
      · intro Λ r i hi h; simp only [h]; exact d ((m.comp w).comp r) i hi
      · intro Λ r i hi h
        simp only [h]
        apply R.sumCases hi
        · intro Ξ s j hj g; simp only [g]; exact e (((m.comp w).comp r).comp s) j hj
        · intro Ξ s j hj g; simp only [g]; exact f (((m.comp w).comp r).comp s) j hj

variable [Fintype Q] [Fintype A] [Fintype G]
lemma slots (A : Type) [Indexer A] [Fintype A] (hp : R Γ p) :
    Dom Γ (fun x => Machine.Slot (p x) A) := (fin hp).prod (fixedDom Γ (Option A))
lemma R.keys (Q A G : Type) [Indexer Q] [Indexer A] [Indexer G] [Fintype Q] [Fintype A]
    [Fintype G] (hp : R Γ p) : Dom Γ (fun x => Machine.Key (p x) Q A G) :=
  (fixedDom Γ Q).sum ((slots A hp).sum ((slots A hp).sum ((slots G hp).sum (slots Unit hp))))
lemma R.clockSize (Q A G : Type) [Indexer Q] [Indexer A] [Indexer G] [Fintype Q] [Fintype A]
    [Fintype G] (hp : R Γ p) : R Γ (fun x => ticks (p x) Q A G) :=
  (hp.keys Q A G).card.add (k 1)
lemma R.vertices (Q A G : Type) [Indexer Q] [Indexer A] [Indexer G] [Fintype Q] [Fintype A]
    [Fintype G] (hp : R Γ p) : Dom Γ (fun x => Vertex (p x) Q A G) :=
  (hp.keys Q A G).sum (fin (hp.clockSize Q A G))
lemma R.choices (Q A G : Type) [Indexer Q] [Indexer A] [Indexer G] [Fintype Q] [Fintype A]
    [Fintype G] (hp : R Γ p) : Dom Γ (fun x => Choice (p x) Q A G) :=
  (fixedDom Γ (Obs Q A G)).prod (fin (hp.clockSize Q A G))
end Loop.U
#print axioms Loop.U.R.choices
