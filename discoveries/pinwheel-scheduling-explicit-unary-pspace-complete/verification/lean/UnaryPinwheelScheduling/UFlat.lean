import UnaryPinwheelScheduling.URows
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}

section
variable {α : Type} (l : List α) (f : α → Sheet)
def pre (n : ℕ) := ((l.take n).flatMap f).length
lemma pre_sum {n : ℕ} (h : n ≤ l.length) :
    pre l f n = ∑ i ∈ Finset.range n, if t : i < l.length then (f l[i]).length else 0 := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    have b : n < l.length := h
    rw [Finset.sum_range_succ,← ih b.le,dite_eq_left b]
    unfold pre
    rw [List.take_succ_eq_append_getElem b,List.flatMap_append,List.length_append]
    simp
lemma flat_take (i j : ℕ) {n : ℕ} (h : n ≤ l.length) :
    occ ((l.take n).flatMap f) i j ↔
      ∃ a : Fin l.length, a.val < n ∧ ¬ i < pre l f a.val ∧
        occ (f l[a.val]) (i - pre l f a.val) j := by
  induction n with
  | zero => simp [occ]
  | succ n ih =>
    have b : n < l.length := h
    rw [List.take_succ_eq_append_getElem b,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,occ_append,ih b.le]
    constructor
    · rintro (⟨a,u,v,w⟩|⟨v,w⟩)
      · exact ⟨a,by omega,v,w⟩
      · exact ⟨⟨n,b⟩,Nat.lt_succ_self _,v,w⟩
    · rintro ⟨⟨k,hk⟩,u,v,w⟩
      by_cases t : k < n
      · exact .inl ⟨⟨k,hk⟩,t,v,w⟩
      · have : k = n := by simp only at u; omega
        subst k
        exact .inr ⟨v,w⟩
lemma flat_iff (i j : ℕ) :
    occ (l.flatMap f) i j ↔ ∃ a : Fin l.length, ¬ i < pre l f a.val ∧
      occ (f l[a.val]) (i - pre l f a.val) j := by
  simpa using flat_take l f i j (le_refl l.length)
end
variable {A : Γ.X → Type} {l : ∀ x, List (A x)} {f : ∀ x, A x → Sheet}
def Blocks (Γ : Ctx) {A : Γ.X → Type} (l : ∀ x, List (A x)) (f : ∀ x, A x → Sheet) :=
  ∀ {Δ} (m : Map Δ Γ) (i : Δ.X → ℕ), R Δ i → (b : ∀ x, i x < (l (m x)).length) →
    Rows Δ (fun x => f (m x) ((l (m x))[i x]'(b x)))
lemma Blocks.up (p : Blocks Γ l f) (m : Map Δ Γ) :
    Blocks Δ (fun x => l (m x)) (fun x => f (m x)) := fun u => p (m.comp u)
lemma Blocks.prefixR (p : Blocks Γ l f) {n : Γ.X → ℕ} (hn : R Γ n)
    (b : ∀ x, n x ≤ (l x).length) :
    R Γ (fun x => pre (l x) (f x) (n x)) := by
  simp only [pre_sum _ _ (b _)]
  apply hn.sumRange
  intro Δ m i hi e
  have q := fun x => (e x).trans_le (b (m x))
  exact (p m i hi q).len.congr fun x => by simp only [dite_eq_left (q x)]
lemma Rows.flat {l : ∀ x, List (A x)} (hn : R Γ (fun x => (l x).length))
    (p : Blocks Γ l f) : Rows Γ (fun x => (l x).flatMap (f x)) := by
  refine ⟨(p.prefixR hn (fun _ => le_rfl)).congr (by simp [pre]),?_⟩
  intro Δ m i j hi hj
  simp only [flat_iff]
  apply (fin (hn.up m)).ex
  intro Θ u a ha
  have s : R Θ (fun x => (a x).val) := ha
  have t := Blocks.prefixR (l:=fun x => l (m (u x))) (f:=fun x => f (m (u x))) (p.up (m.comp u)) s (fun x => (a x).isLt.le)
  exact ((hi.up u).lt t).not.and
    ((p (m.comp u) _ s (fun x => (a x).isLt)).read (.refl _) ((hi.up u).sub t) (hj.up u))
lemma Rows.finFlat {n : Γ.X → ℕ} {g : ∀ x, Fin (n x) → Sheet}
    (hn : R Γ n) (p : ∀ {Δ} (m : Map Δ Γ) (v : ∀ x, Fin (n (m x))), KeyR Δ v →
      Rows Δ (fun x => g (m x) (v x))) :
    Rows Γ (fun x => (List.finRange (n x)).flatMap (g x)) := by
  apply Rows.flat (hn.congr (by simp))
  intro Δ m i hi e
  apply p m
  apply hi.congr
  intro x
  dsimp only
  rw [List.getElem_finRange]
  rfl
end Loop.U
#print axioms Loop.U.Rows.flat
