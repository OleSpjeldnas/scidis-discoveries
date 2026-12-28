import UnaryPinwheelScheduling.UOrdinal
import UnaryPinwheelScheduling.USource
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}

open PolyBridge.Cal PolyBridge.Win
structure Calendar (Γ : Ctx) (c : Γ.X → PrescribedCalendar) : Prop where
  height : R Γ (fun x => (c x).M)
  width : R Γ (fun x => (c x).width)
  size : R Γ (fun x => (c x).rowSize)
  ascents : Query Γ (fun x => Fin (c x).rowSize) (fun x => (c x).ascents)
  mem : ∀ {Δ} (m : Map Δ Γ) (i : ∀ x, I (c (m x))) (j : Δ.X → ℕ),
    KeyR Δ i → R Δ j → Tst Δ (fun x => j x ∈ (c (m x)).rows (i x))

variable {c : Γ.X → PrescribedCalendar}
namespace Calendar
variable (h : Calendar Γ c)
include h
lemma up (m : Map Δ Γ) : Calendar Δ (fun x => c (m x)) :=
  ⟨h.height.up m,h.width.up m,h.size.up m,fun u => h.ascents (m.comp u),
    fun u => h.mem (m.comp u)⟩
lemma step : R Γ (fun x => D (c x)) := h.width.add (k 1)
lemma lowR : R Γ (fun x => low (c x)) := ((k 2).mul h.step).add (h.height.mul h.step)
lemma highR : R Γ (fun x => high (c x)) := (h.lowR.add h.step).add (k 1)
lemma iset : Dom Γ (fun x => I (c x)) := fin h.height
lemma aset : Dom Γ (fun x => A (c x)) := (fin h.size).opt
lemma gset : Dom Γ (fun x => G (c x)) := h.aset.opt
lemma lset : Dom Γ (fun x => L (c x)) := h.iset.prod h.gset
lemma cols : Dom Γ (fun x => C (c x)) :=
  (fin (h.highR.add (k 1))).sum (h.iset.prod h.aset)
lemma count : R Γ (fun x => n (c x)) := h.cols.card
lemma limitR : R Γ (fun x => bound (c x)) := (h.count.add (k 2)).add ((k 2).mul h.height)
lemma qR {l : ∀ x, L (c x)} (hl : KeyR Γ l) : R Γ (fun x => q (c x) (l x)) :=
  h.limitR.prime (h.lset.rank hl)

local instance natKey : Indexer ℕ := ⟨id,Function.injective_id⟩
lemma rowSet {i : ∀ x, I (c x)} (hi : KeyR Γ i) :
    Dom Γ (fun x => ↥((c x).rows (i x))) := by
  refine ⟨⟨_,h.width,fun x a => (c x).hrow_lt _ _ a.2⟩,?_⟩
  intro Δ m j hj
  apply (h.mem m _ j (hi.up m) hj).congr
  intro x
  constructor
  · exact fun e => ⟨⟨_,e⟩,rfl⟩
  · rintro ⟨a,e⟩
    rw [← e]
    exact a.2
lemma numberR {i : ∀ x, I (c x)} {j : ∀ x, Fin (c x).rowSize}
    (hi : KeyR Γ i) (hj : KeyR Γ j) :
    R Γ (fun x => (number (c x) (i x) (j x)).val) := by
  exact (h.rowSet hi).atOrd (fun x => number (c x) (i x))
    (fun x => ((c x).rows (i x) |>.orderIsoOfFin ((c x).hrow_card _)).strictMono) j hj
lemma rowR {i : ∀ x, I (c x)} {a : ∀ x, A (c x)} (hi : KeyR Γ i) (ha : KeyR Γ a) :
    KeyR Γ (fun x => row (c x) (i x) (a x)) := by
  apply R.optCases ha
  · intro Δ m e
    simp only [e]
    exact (k 0).pair ((((k 2).mul h.step).add (hi.mul h.step)).up m)
  · intro Δ m v hv e
    simp only [e]
    exact (k 0).pair ((h.up m).numberR (hi.up m) hv)
lemma locR {a : ∀ x, C (c x)} (ha : KeyR Γ a) : R Γ (fun x => loc (c x) (a x)) := by
  apply R.sumCases ha
  · intro Δ m v hv e
    simp only [e]
    exact hv
  · intro Δ m v hv e
    simp only [e]
    exact ((h.highR.add (k 1)).up m).add (((h.iset.prod h.aset).up m).rank hv)
lemma ascR {a : ∀ x, A (c x)} (ha : KeyR Γ a) : R Γ (fun x => asc (c x) (a x)) := by
  apply R.optCases ha
  · intro Δ m e
    simp only [e]
    exact h.step.up m
  · intro Δ m v hv e
    simp only [e]
    exact (h.width.up m).min (h.ascents m v hv)
lemma readR {a : ∀ x, C (c x)} (ha : KeyR Γ a) : Tst Γ (fun x => Read (c x) (a x)) := by
  apply h.iset.ex
  intro Δ m i hi
  apply (h.aset.up m).ex
  intro Θ u v hv
  exact key_eq (ha.up (m.comp u)) ((h.up (m.comp u)).rowR (hi.up u) hv)
lemma hset : Dom Γ (fun x => H (c x)) :=
  h.cols.sub (P:=fun x a => ¬ Read (c x) a) (fun m _ hv => ((h.up m).readR hv).not)
lemma readings : Dom Γ (fun x => Reading (c x)) :=
  h.cols.sub (P:=fun x => Read (c x)) (fun m _ hv => (h.up m).readR hv)
lemma misses : Dom Γ (fun x => Miss (c x)) := by
  apply (h.iset.prod h.readings).sub
  intro Δ m v hv
  apply (h.aset.up m).all
  intro Θ u a ha
  have t := (h.up (m.comp u)).rowR ((fstK hv).up u) ha
  exact (key_eq (a:=fun x => (v (u x)).2.val) ((sndK hv).up u) t).not
lemma masters {i : ∀ x, I (c x)} (hi : KeyR Γ i) : Dom Γ (fun x => Master (c x) (i x)) := by
  apply h.hset.sub
  intro Δ m v hv
  apply (h.aset.up m).all
  intro Θ u a ha
  exact (key_eq (a:=fun x => (v (u x)).val)
    (b:=fun x => aux (c (m (u x))) (i (m (u x))) (a x)) (hv.up u)
    ((k 1).pair ((hi.up (m.comp u)).pair ha))).not
lemma jobs : Dom Γ (fun x => J (c x)) :=
  (h.aset.sum h.gset).sum (h.hset.sum h.misses)
end Calendar
end Loop.U
#print axioms Loop.U.Calendar.jobs
#print axioms Loop.U.Calendar.numberR
