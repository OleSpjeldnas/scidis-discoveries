import FkSlab.Grid

/-!
# Planar Good-Square Site Separation (`FkSlab.GoodSquare`)

Self-contained combinatorics for §6.1 (*The square of good centers*) of `proof.tex`:
on the finite grid square `sq J = [-J, J]² ⊆ ℤ²`:
1. `starSteps : Fin 8 → ℤ × ℤ` and the DFS encoding theorem `card_starConn_sets_le`:
   at most `8^(2 * k)` star-connected subsets of `ℤ²` of cardinality `k` contain a fixed root `r`.
2. `cycle_basis_even`: any subset `E₁` of undirected nearest-neighbor edges of `sq J` that
   meets every unit-square 4-cycle evenly meets every closed nearest-neighbor walk evenly.
3. `minimal_sep_starConn`: any minimal site separator `S` between `u, v ∈ sq J \ S` is
   star-connected.
4. `starConn_sep_near_endpoint`: every star-connected separator `S` of size `k` has a site
   within sup-distance `k` of `u` or `v`.
5. `exists_good_path_of_indep_bad`: if every `k`-subset of bad sites has probability
   `≤ δ^(k / 169)` (with `δ` small enough via `Grid.fk_good_square_sum_lt_half`), then
   any two vertices `u, v ∈ sq J` are connected by a nearest-neighbor path of good sites
   with probability `≥ 1/2`.
-/

namespace FkSlab

open scoped Classical

/-! ### 1. Grid square and adjacency relations -/

/-- The finite planar square `[-J, J]² ⊆ ℤ²`. -/
def sqGrid (J : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(J : ℤ)) (J : ℤ) ×ˢ Finset.Icc (-(J : ℤ)) (J : ℤ)

lemma mem_sqGrid_iff {J : ℕ} {x : ℤ × ℤ} :
    x ∈ sqGrid J ↔ -(J : ℤ) ≤ x.1 ∧ x.1 ≤ (J : ℤ) ∧ -(J : ℤ) ≤ x.2 ∧ x.2 ≤ (J : ℤ) := by
  simp [sqGrid, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- Nearest-neighbor (4-neighbor) adjacency on `ℤ²`. -/
def nnAdj (u v : ℤ × ℤ) : Prop :=
  (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1

/-- Star (8-neighbor) adjacency on `ℤ²`. -/
def starAdj (u v : ℤ × ℤ) : Prop :=
  max (u.1 - v.1).natAbs (u.2 - v.2).natAbs = 1

lemma nnAdj_symm {u v : ℤ × ℤ} (h : nnAdj u v) : nnAdj v u := by
  unfold nnAdj at h ⊢
  rw [show v.1 - u.1 = -(u.1 - v.1) by ring, show v.2 - u.2 = -(u.2 - v.2) by ring,
    Int.natAbs_neg, Int.natAbs_neg]
  exact h

lemma starAdj_symm {u v : ℤ × ℤ} (h : starAdj u v) : starAdj v u := by
  unfold starAdj at h ⊢
  rw [show v.1 - u.1 = -(u.1 - v.1) by ring, show v.2 - u.2 = -(u.2 - v.2) by ring,
    Int.natAbs_neg, Int.natAbs_neg]
  exact h

lemma nnAdj_imp_starAdj {u v : ℤ × ℤ} (h : nnAdj u v) : starAdj u v := by
  unfold nnAdj at h; unfold starAdj; omega

lemma nnAdj_ne {u v : ℤ × ℤ} (h : nnAdj u v) : u ≠ v := by
  rintro rfl; unfold nnAdj at h; omega

lemma starAdj_ne {u v : ℤ × ℤ} (h : starAdj u v) : u ≠ v := by
  rintro rfl; unfold starAdj at h; omega

/-- Connectivity via a symmetric relation restricted to a set `S`. -/
def relConnIn (R : ℤ × ℤ → ℤ × ℤ → Prop) (S : Finset (ℤ × ℤ)) (u v : ℤ × ℤ) : Prop :=
  Relation.EqvGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) u v

abbrev nnConnIn (S : Finset (ℤ × ℤ)) (u v : ℤ × ℤ) : Prop := relConnIn nnAdj S u v
abbrev starConnIn (S : Finset (ℤ × ℤ)) (u v : ℤ × ℤ) : Prop := relConnIn starAdj S u v

def IsStarConn (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, starConnIn S u v

def IsNNConn (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, nnConnIn S u v

lemma relConnIn_mono {R : ℤ × ℤ → ℤ × ℤ → Prop} {S T : Finset (ℤ × ℤ)}
    (hsub : S ⊆ T) {u v : ℤ × ℤ} (h : relConnIn R S u v) : relConnIn R T u v := by
  induction h with
  | rel a b hab => exact Relation.EqvGen.rel a b ⟨hsub hab.1, hsub hab.2.1, hab.2.2⟩
  | refl a => exact Relation.EqvGen.refl a
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2

lemma relConnIn_mem {R : ℤ × ℤ → ℤ × ℤ → Prop} {S : Finset (ℤ × ℤ)} {u v : ℤ × ℤ}
    (h : relConnIn R S u v) : u ∈ S ↔ v ∈ S := by
  induction h with
  | rel _ _ hab => exact ⟨fun _ => hab.2.1, fun _ => hab.1⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2

/-! ### 2. DFS encoding: at most `8^(2k)` star-connected `k`-sets per root -/

/-- The 8 unit star steps in `ℤ²`. -/
def starStep : Fin 8 → ℤ × ℤ
  | ⟨0, _⟩ => (-1, -1)
  | ⟨1, _⟩ => (-1, 0)
  | ⟨2, _⟩ => (-1, 1)
  | ⟨3, _⟩ => (0, -1)
  | ⟨4, _⟩ => (0, 1)
  | ⟨5, _⟩ => (1, -1)
  | ⟨6, _⟩ => (1, 0)
  | ⟨7, _⟩ => (1, 1)

/-- Inverse of each star step. -/
def starStepInv : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨7, by omega⟩
  | ⟨1, _⟩ => ⟨6, by omega⟩
  | ⟨2, _⟩ => ⟨5, by omega⟩
  | ⟨3, _⟩ => ⟨4, by omega⟩
  | ⟨4, _⟩ => ⟨3, by omega⟩
  | ⟨5, _⟩ => ⟨2, by omega⟩
  | ⟨6, _⟩ => ⟨1, by omega⟩
  | ⟨7, _⟩ => ⟨0, by omega⟩

lemma starStep_inv_add (d : Fin 8) : starStep d + starStep (starStepInv d) = (0, 0) := by
  fin_cases d <;> decide

lemma exists_starStep {u v : ℤ × ℤ} (h : starAdj u v) : ∃ d : Fin 8, v = u + starStep d := by
  unfold starAdj at h
  have h1 : -1 ≤ v.1 - u.1 ∧ v.1 - u.1 ≤ 1 := by omega
  have h2 : -1 ≤ v.2 - u.2 ∧ v.2 - u.2 ≤ 1 := by omega
  have hne : ¬ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 0) := by rintro ⟨ha, hb⟩; omega
  rcases (show v.1 - u.1 = -1 ∨ v.1 - u.1 = 0 ∨ v.1 - u.1 = 1 by omega) with hx | hx | hx <;>
  rcases (show v.2 - u.2 = -1 ∨ v.2 - u.2 = 0 ∨ v.2 - u.2 = 1 by omega) with hy | hy | hy
  · exact ⟨0, Prod.ext (by simp [starStep]; omega) (by simp [starStep]; omega)⟩
  · exact ⟨1, Prod.ext (by simp [starStep]; omega) (by simp [starStep]; omega)⟩
  · exact ⟨2, Prod.ext (by simp [starStep]; omega) (by simp [starStep]; omega)⟩
  · exact ⟨3, Prod.ext (by simp [starStep]; omega) (by simp [starStep]; omega)⟩
  · exact (hne ⟨hx, hy⟩).elim
  · exact ⟨4, Prod.ext (by simp [starStep]; omega) (by simp [starStep]; omega)⟩
  · exact ⟨5, Prod.ext (by simp [starStep]; omega) (by simp [starStep]; omega)⟩
  · exact ⟨6, Prod.ext (by simp [starStep]; omega) (by simp [starStep]; omega)⟩
  · exact ⟨7, Prod.ext (by simp [starStep]; omega) (by simp [starStep]; omega)⟩

/-- Vertices visited by a walk starting at `r` with steps `w`, returning the final vertex
and the set of all visited vertices. -/
def walkTrace : ℤ × ℤ → List (Fin 8) → (ℤ × ℤ) × Finset (ℤ × ℤ)
  | r, [] => (r, {r})
  | r, d :: ds =>
    let res := walkTrace (r + starStep d) ds
    (res.1, insert r res.2)

lemma walkTrace_append (r : ℤ × ℤ) (w₁ w₂ : List (Fin 8)) :
    walkTrace r (w₁ ++ w₂) =
      let res₁ := walkTrace r w₁
      let res₂ := walkTrace res₁.1 w₂
      (res₂.1, res₁.2 ∪ res₂.2) := by
  induction w₁ generalizing r with
  | nil =>
    simp only [List.nil_append, walkTrace]
    apply Prod.ext
    · rfl
    · ext x; simp only [Finset.mem_union, Finset.mem_singleton]
      exact ⟨fun hx => by
        cases w₂ with
        | nil => exact Or.inl (by simpa [walkTrace] using hx)
        | cons d ds => exact Or.inr hx,
        by rintro (rfl | hx)
           · cases w₂ with
             | nil => simp [walkTrace]
             | cons d ds => simp [walkTrace]
           · exact hx⟩
  | cons d ds ih =>
    simp only [List.cons_append, walkTrace]
    rw [ih (r + starStep d)]
    apply Prod.ext
    · rfl
    · ext x; simp [Finset.mem_insert, Finset.mem_union, or_assoc]

/-- Every star-connected finite set `S` containing `r` is the exact vertex trace of a
closed star-step walk starting and ending at `r` of length `2 * (S.card - 1)`. -/
lemma exists_dfs_walk : ∀ (n : ℕ) (S : Finset (ℤ × ℤ)) (r : ℤ × ℤ),
    S.card = n → r ∈ S → IsStarConn S →
    ∃ w : List (Fin 8), w.length = 2 * (S.card - 1) ∧ walkTrace r w = (r, S) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S r hcard hr hconn
    by_cases h1 : S.card = 1
    · refine ⟨[], by simp [h1], ?_⟩
      simp only [walkTrace]
      have hS_eq : S = {r} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hr, fun x hx => (Finset.card_eq_one.mp h1).elim fun a ha => by
          rw [ha] at hx hr; simp at hx hr; rw [hx, hr]⟩
      rw [hS_eq]
    · have hS_gt1 : 1 < S.card := by
        have := Finset.card_pos.mpr ⟨r, hr⟩; omega
      let R := S.erase r
      -- Pick any vertex in `R`, take its star-connected component `C` in `R`.
      -- Better: prove a helper for a forest `F` with root list of attachments!
      have hforest : ∀ (m : ℕ) (F : Finset (ℤ × ℤ)),
          F.card = m → F ⊆ R →
          (∀ x ∈ F, ∃ y ∈ F, starAdj r y ∧ starConnIn F y x) →
          ∃ w : List (Fin 8), w.length = 2 * F.card ∧ walkTrace r w = (r, insert r F) := by
        intro m; induction m using Nat.strong_induction_on with
        | _ m ihm =>
          intro F hFm hFsub hFatt
          by_cases hFempty : F = ∅
          · subst hFempty; exact ⟨[], by simp, by simp [walkTrace]⟩
          · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
            obtain ⟨y₀, hy₀F, hy₀adj, _⟩ := hFatt x₀ hx₀
            let C : Finset (ℤ × ℤ) := F.filter (fun z => starConnIn F y₀ z)
            have hC_sub : C ⊆ F := Finset.filter_subset _ _
            have hy₀C : y₀ ∈ C := Finset.mem_filter.mpr ⟨hy₀F, Relation.EqvGen.refl y₀⟩
            have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨y₀, hy₀C⟩
            have hC_lt_n : C.card < n := by
              have h1' : C.card ≤ R.card := Finset.card_le_card (hC_sub.trans hFsub)
              have h2' : R.card = S.card - 1 := Finset.card_erase_of_mem hr
              omega
            have hC_conn : IsStarConn C := by
              intro a ha b hb
              have hab : starConnIn F a b := Relation.EqvGen.trans _ _ _
                (Relation.EqvGen.symm _ _ (Finset.mem_filter.mp ha).2) (Finset.mem_filter.mp hb).2
              have hlift : ∀ p q, starConnIn F p q → p ∈ C → starConnIn C p q := by
                intro p q hpq; induction hpq with
                | rel p q hpq =>
                  intro hpC
                  have hqC : q ∈ C := Finset.mem_filter.mpr
                    ⟨hpq.2.1, Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hpC).2
                      (Relation.EqvGen.rel _ _ hpq)⟩
                  exact Relation.EqvGen.rel p q ⟨hpC, hqC, hpq.2.2⟩
                | refl p => intro _; exact Relation.EqvGen.refl p
                | symm p q hpq ihs =>
                  intro hqC
                  have hpC : p ∈ C := Finset.mem_filter.mpr
                    ⟨(relConnIn_mem hpq).mpr (Finset.mem_filter.mp hqC).1,
                     Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hqC).2 (Relation.EqvGen.symm _ _ hpq)⟩
                  exact Relation.EqvGen.symm _ _ (ihs hpC)
                | trans p q t hpq _ i1 i2 =>
                  intro hpC
                  have hqC : q ∈ C := Finset.mem_filter.mpr
                    ⟨(relConnIn_mem hpq).mp (Finset.mem_filter.mp hpC).1,
                     Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hpC).2 hpq⟩
                  exact Relation.EqvGen.trans _ _ _ (i1 hpC) (i2 hqC)
              exact hlift a b hab ha
            obtain ⟨wC, hwC_len, hwC_tr⟩ := ih C.card hC_lt_n C y₀ rfl hy₀C hC_conn
            obtain ⟨d₀, hd₀⟩ := exists_starStep hy₀adj
            let F' := F \ C
            have hF'_lt : F'.card < m := by
              have : F'.card + C.card = F.card := Finset.card_sdiff_add_card_eq_card hC_sub
              omega
            have hF'_att : ∀ x ∈ F', ∃ y ∈ F', starAdj r y ∧ starConnIn F' y x := by
              intro x hx
              have hxF : x ∈ F := (Finset.mem_sdiff.mp hx).1
              have hxC : x ∉ C := (Finset.mem_sdiff.mp hx).2
              obtain ⟨y, hyF, hyadj, hyx⟩ := hFatt x hxF
              have hyC : y ∉ C := fun hm => hxC (Finset.mem_filter.mpr
                ⟨hxF, Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hm).2 hyx⟩)
              refine ⟨y, Finset.mem_sdiff.mpr ⟨hyF, hyC⟩, hyadj, ?_⟩
              have hstay : ∀ p q, starConnIn F p q → p ∉ C → starConnIn F' p q := by
                intro p q hpq; induction hpq with
                | rel p q hpq =>
                  intro hpC
                  have hqC : q ∉ C := fun hm => hpC (Finset.mem_filter.mpr
                    ⟨hpq.1, Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hm).2
                      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hpq))⟩)
                  exact Relation.EqvGen.rel p q ⟨Finset.mem_sdiff.mpr ⟨hpq.1, hpC⟩,
                    Finset.mem_sdiff.mpr ⟨hpq.2.1, hqC⟩, hpq.2.2⟩
                | refl p => intro _; exact Relation.EqvGen.refl p
                | symm p q hpq ihs =>
                  intro hqC
                  have hpC : p ∉ C := fun hm => hqC (Finset.mem_filter.mpr
                    ⟨(relConnIn_mem hpq).mp (Finset.mem_filter.mp hm).1,
                     Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hm).2 hpq⟩)
                  exact Relation.EqvGen.symm _ _ (ihs hpC)
                | trans p q t hpq _ i1 i2 =>
                  intro hpC
                  have hqC : q ∉ C := fun hm => hpC (Finset.mem_filter.mpr
                    ⟨(relConnIn_mem hpq).mpr (Finset.mem_filter.mp hm).1,
                     Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hm).2 (Relation.EqvGen.symm _ _ hpq)⟩)
                  exact Relation.EqvGen.trans _ _ _ (i1 hpC) (i2 hqC)
              exact hstay y x hyx hyC
            obtain ⟨w', hw'_len, hw'_tr⟩ := ihm F'.card hF'_lt F' rfl
              (Finset.sdiff_subset.trans hFsub) hF'_att
            let w := ([d₀] ++ wC ++ [starStepInv d₀]) ++ w'
            refine ⟨w, ?_, ?_⟩
            · have hsum : F'.card + C.card = F.card := Finset.card_sdiff_add_card_eq_card hC_sub
              simp only [w, List.length_append, List.length_singleton, hwC_len, hw'_len]
              omega
            · dsimp only [w]
              rw [walkTrace_append]
              have hpart1 : walkTrace r ([d₀] ++ wC ++ [starStepInv d₀]) = (r, insert r C) := by
                rw [walkTrace_append, walkTrace_append]
                simp only [walkTrace]
                rw [← hd₀, hwC_tr]
                have hback : y₀ + starStep (starStepInv d₀) = r := by
                  rw [hd₀, add_assoc, starStep_inv_add]; exact Prod.ext (add_zero _) (add_zero _)
                rw [hback]
                apply Prod.ext
                · rfl
                · ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                  by_cases hr_z : z = r
                  · subst hr_z; simp
                  · by_cases hy_z : z = y₀
                    · subst hy_z; simp [hy₀C]
                    · simp [hr_z, hy_z]
              dsimp only
              rw [hpart1]
              dsimp only
              rw [hw'_tr]
              apply Prod.ext
              · rfl
              · ext z; simp only [Finset.mem_union, Finset.mem_insert, F', Finset.mem_sdiff]
                by_cases hC : z ∈ C
                · simp [hC, hC_sub hC]
                · simp [hC]
      -- Every vertex in `R = S.erase r` connects in `R` to a star-neighbor of `r`.
      have hR_att : ∀ x ∈ R, ∃ y ∈ R, starAdj r y ∧ starConnIn R y x := by
        intro x hx
        have hrx : starConnIn S r x := hconn r hr x (Finset.mem_of_mem_erase hx)
        let Att (z : ℤ × ℤ) : Prop := ∃ y ∈ R, starAdj r y ∧ starConnIn R y z
        let Q (p q : ℤ × ℤ) : Prop :=
          (p = r → q ∈ R → Att q) ∧
          (q = r → p ∈ R → Att p) ∧
          (p ∈ R → q ∈ R → starConnIn R p q ∨ (Att p ∧ Att q))
        have hQ : ∀ p q, starConnIn S p q → Q p q := by
          intro p q hpq; induction hpq with
          | rel p q hpq =>
            refine ⟨fun hp hq => ⟨q, hq, hp ▸ hpq.2.2, Relation.EqvGen.refl q⟩,
              fun hq hp => ⟨p, hp, hq ▸ starAdj_symm hpq.2.2, Relation.EqvGen.refl p⟩,
              fun hp hq => Or.inl (Relation.EqvGen.rel p q ⟨hp, hq, hpq.2.2⟩)⟩
          | refl p =>
            exact ⟨fun hp hq => by subst hp; exact (Finset.notMem_erase p S hq).elim,
              fun hq hp => by subst hq; exact (Finset.notMem_erase p S hp).elim,
              fun _ _ => Or.inl (Relation.EqvGen.refl p)⟩
          | symm _ _ _ ih =>
            exact ⟨ih.2.1, ih.1, fun hp hq => (ih.2.2 hq hp).imp (fun h => Relation.EqvGen.symm _ _ h) (fun ⟨a, b⟩ => ⟨b, a⟩)⟩
          | trans p q t hpq hqt i1 i2 =>
            refine ⟨?_, ?_, ?_⟩
            · intro hp ht
              by_cases hqr : q = r
              · exact i2.1 hqr ht
              · have hqR : q ∈ R := Finset.mem_erase.mpr ⟨hqr, (relConnIn_mem hpq).mp (hp ▸ hr)⟩
                have haq := i1.1 hp hqR
                rcases i2.2.2 hqR ht with hqt' | ⟨_, hat⟩
                · obtain ⟨y, hy1, hy2, hy3⟩ := haq
                  exact ⟨y, hy1, hy2, Relation.EqvGen.trans _ _ _ hy3 hqt'⟩
                · exact hat
            · intro ht hp
              by_cases hqr : q = r
              · exact i1.2.1 hqr hp
              · have hqR : q ∈ R := Finset.mem_erase.mpr ⟨hqr, (relConnIn_mem hqt).mpr (ht ▸ hr)⟩
                have haq := i2.2.1 ht hqR
                rcases i1.2.2 hp hqR with hpq' | ⟨hap, _⟩
                · obtain ⟨y, hy1, hy2, hy3⟩ := haq
                  exact ⟨y, hy1, hy2, Relation.EqvGen.trans _ _ _ hy3 (Relation.EqvGen.symm _ _ hpq')⟩
                · exact hap
            · intro hp ht
              by_cases hqr : q = r
              · exact Or.inr ⟨i1.2.1 hqr hp, i2.1 hqr ht⟩
              · have hqR : q ∈ R := Finset.mem_erase.mpr ⟨hqr, (relConnIn_mem hpq).mp (Finset.mem_of_mem_erase hp)⟩
                rcases i1.2.2 hp hqR with hpq' | ⟨hap, haq⟩
                · rcases i2.2.2 hqR ht with hqt' | ⟨haq, hat⟩
                  · exact Or.inl (Relation.EqvGen.trans _ _ _ hpq' hqt')
                  · obtain ⟨y, hy1, hy2, hy3⟩ := haq
                    exact Or.inr ⟨⟨y, hy1, hy2, Relation.EqvGen.trans _ _ _ hy3 (Relation.EqvGen.symm _ _ hpq')⟩, hat⟩
                · rcases i2.2.2 hqR ht with hqt' | ⟨_, hat⟩
                  · obtain ⟨y, hy1, hy2, hy3⟩ := haq
                    exact Or.inr ⟨hap, ⟨y, hy1, hy2, Relation.EqvGen.trans _ _ _ hy3 hqt'⟩⟩
                  · exact Or.inr ⟨hap, hat⟩
        exact (hQ r x hrx).1 rfl hx
      obtain ⟨w, hw_len, hw_tr⟩ := hforest R.card R rfl (Finset.Subset.refl R) hR_att
      refine ⟨w, ?_, ?_⟩
      · rw [hw_len, Finset.card_erase_of_mem hr]
      · rw [hw_tr, Finset.insert_erase hr]

/-- **DFS spanning-tree bound**: for any root `r : ℤ × ℤ` and any `k ≥ 1`,
there are at most `8 ^ (2 * k)` star-connected subsets of `ℤ²` of size `k` containing `r`. -/
theorem card_starConn_sets_le (r : ℤ × ℤ) (k : ℕ) (hk : 1 ≤ k) :
    let univStar := (Finset.univ : Finset (Fin (2 * (k - 1)) → Fin 8)).image
      (fun f => (walkTrace r (List.ofFn f)).2)
    ∀ (𝒞 : Finset (Finset (ℤ × ℤ))),
      (∀ S ∈ 𝒞, r ∈ S ∧ S.card = k ∧ IsStarConn S) →
      𝒞.card ≤ 8 ^ (2 * k) := by
  intro univStar 𝒞 h𝒞
  have hsub : 𝒞 ⊆ univStar := by
    intro S hS
    obtain ⟨hr, hcard, hconn⟩ := h𝒞 S hS
    obtain ⟨w, hw_len, hw_tr⟩ := exists_dfs_walk k S r hcard hr hconn
    have hw_len' : w.length = 2 * (k - 1) := by rw [hw_len, hcard]
    let f : Fin (2 * (k - 1)) → Fin 8 := fun i => w.get (i.cast hw_len'.symm)
    have hofFn : List.ofFn f = w := by
      apply List.ext_getElem
      · simp [hw_len']
      · intro i h1 h2; simp [f]
    exact Finset.mem_image.mpr ⟨f, Finset.mem_univ f, by rw [hofFn, hw_tr]⟩
  calc 𝒞.card ≤ univStar.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (2 * (k - 1)) → Fin 8)).card := Finset.card_image_le
    _ = 8 ^ (2 * (k - 1)) := by simp [Fintype.card_pi]
    _ ≤ 8 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### 3. Unit-square cycle basis via canonical L-shaped parity in `ZMod 2` -/

/-- Canonical parity `χ(x, y) ∈ ZMod 2` along the L-shaped path `(-J, -J) → (x, -J) → (x, y)`
in `sqGrid J`. If `eInd` is symmetric and sums to `0` around every unit square in `sqGrid J`,
then `eInd a b = χ b - χ a` for every nearest-neighbor edge `(a, b)` in `sqGrid J`. -/
lemma canonParity_cut {J : ℕ} (eInd : (ℤ × ℤ) → (ℤ × ℤ) → ZMod 2)
    (hsym : ∀ a b, eInd a b = eInd b a)
    (hface : ∀ i j : ℤ, -(J : ℤ) ≤ i → i < (J : ℤ) → -(J : ℤ) ≤ j → j < (J : ℤ) →
      eInd (i, j) (i + 1, j) + eInd (i + 1, j) (i + 1, j + 1) +
      eInd (i, j + 1) (i + 1, j + 1) + eInd (i, j) (i, j + 1) = 0) :
    let χ (p : ℤ × ℤ) : ZMod 2 :=
      (∑ i ∈ Finset.Ico (-(J : ℤ)) p.1, eInd (i, -(J : ℤ)) (i + 1, -(J : ℤ))) +
      (∑ j ∈ Finset.Ico (-(J : ℤ)) p.2, eInd (p.1, j) (p.1, j + 1))
    ∀ a ∈ sqGrid J, ∀ b ∈ sqGrid J, nnAdj a b → χ b - χ a = eInd a b := by
  intro χ
  have hvert : ∀ (x y : ℤ), -(J : ℤ) ≤ y →
      χ (x, y + 1) - χ (x, y) = eInd (x, y) (x, y + 1) := by
    intro x y hy
    dsimp only [χ]
    have hsum : ∑ j ∈ Finset.Ico (-(J : ℤ)) (y + 1), eInd (x, j) (x, j + 1) =
        (∑ j ∈ Finset.Ico (-(J : ℤ)) y, eInd (x, j) (x, j + 1)) + eInd (x, y) (x, y + 1) := by
      rw [show Finset.Ico (-(J : ℤ)) (y + 1) = insert y (Finset.Ico (-(J : ℤ)) y) by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp [Finset.mem_Ico])]; ring
    rw [hsum]; ring
  have hhoriz : ∀ (i y : ℤ), -(J : ℤ) ≤ i → i < (J : ℤ) → -(J : ℤ) ≤ y → y ≤ (J : ℤ) →
      χ (i + 1, y) - χ (i, y) = eInd (i, y) (i + 1, y) := by
    intro i y hi0 hi1 hy0 hy1
    have hdiff_h : (∑ k ∈ Finset.Ico (-(J : ℤ)) (i + 1), eInd (k, -(J : ℤ)) (k + 1, -(J : ℤ))) -
        (∑ k ∈ Finset.Ico (-(J : ℤ)) i, eInd (k, -(J : ℤ)) (k + 1, -(J : ℤ))) =
        eInd (i, -(J : ℤ)) (i + 1, -(J : ℤ)) := by
      rw [show Finset.Ico (-(J : ℤ)) (i + 1) = insert i (Finset.Ico (-(J : ℤ)) i) by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp [Finset.mem_Ico])]; ring
    have hind : ∀ k : ℕ, k ≤ (y - (-(J : ℤ))).toNat →
        χ (i + 1, -(J : ℤ) + k) - χ (i, -(J : ℤ) + k) =
        eInd (i, -(J : ℤ) + k) (i + 1, -(J : ℤ) + k) := by
      intro k; induction k with
      | zero =>
        intro _; simp only [Nat.cast_zero, add_zero]
        dsimp only [χ]; simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
        exact hdiff_h
      | succ k ih =>
        intro hk
        have hstep_ih := ih (by omega)
        have hlt_y : -(J : ℤ) + (k : ℤ) < y := by omega
        have hf := hface i (-(J : ℤ) + k) hi0 hi1 (by omega) (by omega)
        have hv1 := hvert (i + 1) (-(J : ℤ) + k) (by omega)
        have hv0 := hvert i (-(J : ℤ) + k) (by omega)
        rw [show -(J : ℤ) + ((k + 1 : ℕ) : ℤ) = (-(J : ℤ) + k) + 1 by push_cast; ring]
        have hz2 : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> decide
        have hcomb : χ (i + 1, -(J : ℤ) + k + 1) - χ (i, -(J : ℤ) + k + 1) =
            (χ (i + 1, -(J : ℤ) + k) - χ (i, -(J : ℤ) + k)) +
            (χ (i + 1, -(J : ℤ) + k + 1) - χ (i + 1, -(J : ℤ) + k)) -
            (χ (i, -(J : ℤ) + k + 1) - χ (i, -(J : ℤ) + k)) := by ring
        rw [hcomb, hstep_ih, hv1, hv0]
        -- `a + b + c + d = 0` in `ZMod 2` gives `a + b + d = c`.
        have hneg : ∀ x : ZMod 2, -x = x := by decide
        have hz2_eq : ∀ a b c d : ZMod 2, a + b + c + d = 0 → a + b - d = c := by decide
        exact hz2_eq _ _ _ _ hf
    have hfinal := hind (y - (-(J : ℤ))).toNat le_rfl
    have heq_y : -(J : ℤ) + ((y - (-(J : ℤ))).toNat : ℤ) = y := by omega
    rwa [heq_y] at hfinal
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  intro a ha b hb hadj
  rw [mem_sqGrid_iff] at ha hb
  unfold nnAdj at hadj
  rcases (show (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨ (a.1 = b.1 + 1 ∧ b.2 = a.2) ∨
      (b.1 = a.1 ∧ b.2 = a.2 + 1) ∨ (a.1 = b.1 ∧ a.2 = b.2 + 1) by omega) with
    ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have := hhoriz a.1 a.2 ha.1 (by omega) ha.2.2.1 ha.2.2.2
    rw [show b = (a.1 + 1, a.2) from Prod.ext hx hy, show a = (a.1, a.2) from rfl]; exact this
  · have := hhoriz b.1 b.2 hb.1 (by omega) hb.2.2.1 hb.2.2.2
    rw [show a = (b.1 + 1, b.2) from Prod.ext hx hy.symm, show b = (b.1, b.2) from rfl,
      hsym (b.1 + 1, b.2) (b.1, b.2)]
    rw [← this]; rw [show χ (b.1, b.2) - χ (b.1 + 1, b.2) = -(χ (b.1 + 1, b.2) - χ (b.1, b.2)) by ring, hneg]
  · have := hvert a.1 a.2 ha.2.2.1
    rw [show b = (a.1, a.2 + 1) from Prod.ext hx hy, show a = (a.1, a.2) from rfl]; exact this
  · have := hvert b.1 b.2 hb.2.2.1
    rw [show a = (b.1, b.2 + 1) from Prod.ext hx hy, show b = (b.1, b.2) from rfl,
      hsym (b.1, b.2 + 1) (b.1, b.2)]
    rw [← this, show χ (b.1, b.2) - χ (b.1, b.2 + 1) = -(χ (b.1, b.2 + 1) - χ (b.1, b.2)) by ring, hneg]

/-! ### 4. Minimal separator in `sqGrid J` is star-connected -/

/-- The grid square `sqGrid J` is nearest-neighbor connected. -/
lemma sqGrid_isNNConn (J : ℕ) : IsNNConn (sqGrid J) := by
  have hto_origin : ∀ p ∈ sqGrid J, nnConnIn (sqGrid J) (-(J : ℤ), -(J : ℤ)) p := by
    intro ⟨x, y⟩ hp
    rw [mem_sqGrid_iff] at hp
    have hstep_x : ∀ k : ℕ, k ≤ (x + J).toNat →
        nnConnIn (sqGrid J) (-(J : ℤ), -(J : ℤ)) (-(J : ℤ) + k, -(J : ℤ)) := by
      intro k; induction k with
      | zero => intro _; simp only [Nat.cast_zero, add_zero]; exact Relation.EqvGen.refl _
      | succ k ih =>
        intro hk
        refine Relation.EqvGen.trans _ _ _ (ih (by omega)) (Relation.EqvGen.rel _ _ ?_)
        refine ⟨mem_sqGrid_iff.mpr ⟨by omega, by omega, by omega, by omega⟩,
          mem_sqGrid_iff.mpr ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        unfold nnAdj; omega
    have hstep_y : ∀ k : ℕ, k ≤ (y + J).toNat →
        nnConnIn (sqGrid J) (x, -(J : ℤ)) (x, -(J : ℤ) + k) := by
      intro k; induction k with
      | zero => intro _; simp only [Nat.cast_zero, add_zero]; exact Relation.EqvGen.refl _
      | succ k ih =>
        intro hk
        refine Relation.EqvGen.trans _ _ _ (ih (by omega)) (Relation.EqvGen.rel _ _ ?_)
        refine ⟨mem_sqGrid_iff.mpr ⟨by omega, by omega, by omega, by omega⟩,
          mem_sqGrid_iff.mpr ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        unfold nnAdj; omega
    have hx := hstep_x (x + J).toNat le_rfl
    have hy := hstep_y (y + J).toNat le_rfl
    rw [show -(J : ℤ) + ((x + J).toNat : ℤ) = x by omega] at hx
    rw [show -(J : ℤ) + ((y + J).toNat : ℤ) = y by omega] at hy
    exact Relation.EqvGen.trans _ _ _ hx hy
  intro u hu v hv
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hto_origin u hu)) (hto_origin v hv)

/-- **Minimal separator theorem (§6.1)**: if `S ⊆ sqGrid J` is a minimal (by cardinality)
site set separating `u, v ∈ sqGrid J \ S` under nearest-neighbor connectivity, then `S`
is nonempty and star-connected. -/
theorem minimal_sep_starConn {J : ℕ} {u v : ℤ × ℤ} {S : Finset (ℤ × ℤ)}
    (hu : u ∈ sqGrid J) (hv : v ∈ sqGrid J)
    (hS_sub : S ⊆ sqGrid J) (huS : u ∉ S) (hvS : v ∉ S)
    (hsep : ¬ nnConnIn (sqGrid J \ S) u v)
    (hmin : ∀ s ∈ S, nnConnIn (sqGrid J \ S.erase s) u v) :
    S.Nonempty ∧ IsStarConn S := by
  have hS_ne : S.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; subst he
    rw [Finset.sdiff_empty] at hsep
    exact hsep (sqGrid_isNNConn J u hu v hv)
  -- `A` = nn-component of `u` in `sqGrid J \ S`.
  let A : Finset (ℤ × ℤ) := (sqGrid J \ S).filter fun x => nnConnIn (sqGrid J \ S) u x
  -- `C` = nn-component of `v` in `sqGrid J \ A`.
  let C : Finset (ℤ × ℤ) := (sqGrid J \ A).filter fun x => nnConnIn (sqGrid J \ A) v x
  -- `A'` = `sqGrid J \ C`.
  let A' : Finset (ℤ × ℤ) := sqGrid J \ C
  have hA_sub : A ⊆ sqGrid J \ S := Finset.filter_subset _ _
  have hC_sub : C ⊆ sqGrid J \ A := Finset.filter_subset _ _
  have hA_sub_A' : A ⊆ A' := fun x hx =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hA_sub hx)).1,
      fun hc => (Finset.mem_sdiff.mp (hC_sub hc)).2 hx⟩
  have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, huS⟩, Relation.EqvGen.refl u⟩
  have hvA : v ∉ A := fun h => hsep (Finset.mem_filter.mp h).2
  have hvC : v ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, hvA⟩, Relation.EqvGen.refl v⟩
  have hC_conn : IsNNConn C := by
    intro a ha b hb
    have hab : nnConnIn (sqGrid J \ A) a b := Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Finset.mem_filter.mp ha).2) (Finset.mem_filter.mp hb).2
    have hlift : ∀ p q, nnConnIn (sqGrid J \ A) p q → p ∈ C → nnConnIn C p q := by
      intro p q hpq; induction hpq with
      | rel p q hpq =>
        intro hpC
        exact Relation.EqvGen.rel p q ⟨hpC, Finset.mem_filter.mpr
          ⟨hpq.2.1, Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hpC).2 (Relation.EqvGen.rel _ _ hpq)⟩,
          hpq.2.2⟩
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm p q hpq ih =>
        intro hqC
        have hpC : p ∈ C := Finset.mem_filter.mpr
          ⟨(relConnIn_mem hpq).mpr (Finset.mem_filter.mp hqC).1,
           Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hqC).2 (Relation.EqvGen.symm _ _ hpq)⟩
        exact Relation.EqvGen.symm _ _ (ih hpC)
      | trans p q t hpq _ i1 i2 =>
        intro hpC
        have hqC : q ∈ C := Finset.mem_filter.mpr
          ⟨(relConnIn_mem hpq).mp (Finset.mem_filter.mp hpC).1,
           Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hpC).2 hpq⟩
        exact Relation.EqvGen.trans _ _ _ (i1 hpC) (i2 hqC)
    exact hlift a b hab ha
  -- Every `s ∈ S` is adjacent to `A` and belongs to `C`.
  have hs_props : ∀ s ∈ S, s ∈ C ∧ ∃ a ∈ A, nnAdj a s := by
    intro s hs
    have hs_grid : s ∈ sqGrid J := hS_sub hs
    have hs_notA : s ∉ A := fun h => (Finset.mem_sdiff.mp (hA_sub h)).2 hs
    have hpath := hmin s hs
    -- Along `hpath` in `(sqGrid J \ S) ∪ {s}`, `u ∈ A` and `v ∈ sqGrid J \ A`.
    -- Thus `s` must have an `nn`-neighbor in `A` AND connect to `v` in `sqGrid J \ A`.
    let Q (p q : ℤ × ℤ) : Prop :=
      (p ∈ A → q ∉ A → ∃ a ∈ A, nnAdj a s ∧ nnConnIn (sqGrid J \ A) s q) ∧
      (q ∈ A → p ∉ A → ∃ a ∈ A, nnAdj a s ∧ nnConnIn (sqGrid J \ A) s p)
    have hstep : ∀ p q, p ∈ sqGrid J \ S.erase s → q ∈ sqGrid J \ S.erase s →
        nnAdj p q → p ∈ A → q ∉ A → p = s ∨ q = s := by
      intro p q hp hq hadj hpA hqA
      by_contra hne; push Not at hne
      have hq_ns : q ∈ sqGrid J \ S := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hq).1, fun hm => (Finset.mem_sdiff.mp hq).2 (Finset.mem_erase.mpr ⟨hne.2, hm⟩)⟩
      exact hqA (Finset.mem_filter.mpr ⟨hq_ns, Relation.EqvGen.trans _ _ _
        (Finset.mem_filter.mp hpA).2 (Relation.EqvGen.rel p q ⟨hA_sub hpA, hq_ns, hadj⟩)⟩)
    -- Simpler invariant: track `nnConnIn (sqGrid J \ A) s q` AND `∃ a ∈ A, nnAdj a s`!
    let P1 (p q : ℤ × ℤ) : Prop :=
      (p ∈ A → q ∈ A ∨ (∃ a ∈ A, nnAdj a s)) ∧
      (q ∈ A → p ∈ A ∨ (∃ a ∈ A, nnAdj a s))
    have hP1 : ∀ p q, nnConnIn (sqGrid J \ S.erase s) p q → P1 p q := by
      intro p q hpq; induction hpq with
      | rel p q hpq =>
        refine ⟨fun hpA => ?_, fun hqA => ?_⟩
        · by_cases hqA : q ∈ A
          · exact Or.inl hqA
          · rcases hstep p q hpq.1 hpq.2.1 hpq.2.2 hpA hqA with rfl | rfl
            · exact (hs_notA hpA).elim
            · exact Or.inr ⟨p, hpA, hpq.2.2⟩
        · by_cases hpA : p ∈ A
          · exact Or.inl hpA
          · rcases hstep q p hpq.2.1 hpq.1 (nnAdj_symm hpq.2.2) hqA hpA with rfl | rfl
            · exact (hs_notA hqA).elim
            · exact Or.inr ⟨q, hqA, nnAdj_symm hpq.2.2⟩
      | refl _ => exact ⟨Or.inl, Or.inl⟩
      | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
      | trans _ _ _ _ _ i1 i2 =>
        refine ⟨fun hpA => ?_, fun htA => ?_⟩
        · rcases i1.1 hpA with hqA | hex
          · exact i2.1 hqA
          · exact Or.inr hex
        · rcases i2.2 htA with hqA | hex
          · exact i1.2 hqA
          · exact Or.inr hex
    have h_adjA : ∃ a ∈ A, nnAdj a s := ((hP1 u v hpath).1 huA).resolve_left hvA
    let P2 (p q : ℤ × ℤ) : Prop :=
      (p ∉ A → q ∉ A → nnConnIn (sqGrid J \ A) p q ∨ (nnConnIn (sqGrid J \ A) p s ∧ nnConnIn (sqGrid J \ A) s q)) ∧
      (p ∈ A → q ∉ A → nnConnIn (sqGrid J \ A) s q) ∧
      (q ∈ A → p ∉ A → nnConnIn (sqGrid J \ A) s p)
    have hP2 : ∀ p q, nnConnIn (sqGrid J \ S.erase s) p q → P2 p q := by
      intro p q hpq; induction hpq with
      | rel p q hpq =>
        refine ⟨fun hpA hqA => Or.inl (Relation.EqvGen.rel p q
          ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hpq.1).1, hpA⟩,
           Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hpq.2.1).1, hqA⟩, hpq.2.2⟩),
          fun hpA hqA => ?_, fun hqA hpA => ?_⟩
        · rcases hstep p q hpq.1 hpq.2.1 hpq.2.2 hpA hqA with rfl | rfl
          · exact (hs_notA hpA).elim
          · exact Relation.EqvGen.refl q
        · rcases hstep q p hpq.2.1 hpq.1 (nnAdj_symm hpq.2.2) hqA hpA with rfl | rfl
          · exact (hs_notA hqA).elim
          · exact Relation.EqvGen.refl p
      | refl _ => exact ⟨fun _ _ => Or.inl (Relation.EqvGen.refl _), fun h1 h2 => (h2 h1).elim, fun h1 h2 => (h2 h1).elim⟩
      | symm _ _ _ ih =>
        exact ⟨fun hp hq => (ih.1 hq hp).imp (fun h => Relation.EqvGen.symm _ _ h) (fun ⟨a, b⟩ => ⟨Relation.EqvGen.symm _ _ b, Relation.EqvGen.symm _ _ a⟩),
          ih.2.2, ih.2.1⟩
      | trans p q t _ _ i1 i2 =>
        refine ⟨?_, ?_, ?_⟩
        · intro hp ht
          by_cases hq : q ∈ A
          · exact Or.inr ⟨Relation.EqvGen.symm _ _ (i1.2.2 hq hp), i2.2.1 hq ht⟩
          · rcases i1.1 hp hq with hpq | ⟨hps, hsq⟩
            · rcases i2.1 hq ht with hqt | ⟨hqs, hst⟩
              · exact Or.inl (Relation.EqvGen.trans _ _ _ hpq hqt)
              · exact Or.inr ⟨Relation.EqvGen.trans _ _ _ hpq hqs, hst⟩
            · rcases i2.1 hq ht with hqt | ⟨_, hst⟩
              · exact Or.inr ⟨hps, Relation.EqvGen.trans _ _ _ hsq hqt⟩
              · exact Or.inr ⟨hps, hst⟩
        · intro hp ht
          by_cases hq : q ∈ A
          · exact i2.2.1 hq ht
          · rcases i2.1 hq ht with hqt | ⟨_, hst⟩
            · exact Relation.EqvGen.trans _ _ _ (i1.2.1 hp hq) hqt
            · exact hst
        · intro ht hp
          by_cases hq : q ∈ A
          · exact i1.2.2 hq hp
          · rcases i1.1 hp hq with hpq | ⟨hps, _⟩
            · exact Relation.EqvGen.trans _ _ _ (i2.2.2 ht hq) (Relation.EqvGen.symm _ _ hpq)
            · exact Relation.EqvGen.symm _ _ hps
    have hsv : nnConnIn (sqGrid J \ A) s v := (hP2 u v hpath).2.1 huA hvA
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hs_grid, hs_notA⟩, Relation.EqvGen.symm _ _ hsv⟩, h_adjA⟩
  -- Every vertex in `C` adjacent to `A'` lies in `S`.
  have hcut_in_S : ∀ a ∈ A', ∀ c ∈ C, nnAdj a c → c ∈ S := by
    intro a ha c hc hadj
    by_contra hcnS
    have hc_notA : c ∉ A := (Finset.mem_sdiff.mp (hC_sub hc)).2
    have ha_grid : a ∈ sqGrid J := (Finset.mem_sdiff.mp ha).1
    have ha_notC : a ∉ C := (Finset.mem_sdiff.mp ha).2
    by_cases haA : a ∈ A
    · have hc_ns : c ∈ sqGrid J \ S := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hC_sub hc)).1, hcnS⟩
      exact hc_notA (Finset.mem_filter.mpr ⟨hc_ns, Relation.EqvGen.trans _ _ _
        (Finset.mem_filter.mp haA).2 (Relation.EqvGen.rel a c ⟨hA_sub haA, hc_ns, hadj⟩)⟩)
    · exact ha_notC (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha_grid, haA⟩,
        Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hc).2
          (Relation.EqvGen.rel c a ⟨hC_sub hc, Finset.mem_sdiff.mpr ⟨ha_grid, haA⟩, nnAdj_symm hadj⟩)⟩)
  -- `A'` is nearest-neighbor connected.
  have hA'_conn : IsNNConn A' := by
    have hto_A : ∀ x ∈ A', ∃ a ∈ A, nnConnIn A' a x := by
      intro x hx
      by_contra hnone
      let K : Finset (ℤ × ℤ) := A'.filter fun y => nnConnIn A' x y
      have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hx, Relation.EqvGen.refl x⟩
      have hK_disj_A : ∀ y ∈ K, y ∉ A := fun y hy hyA =>
        hnone ⟨y, hyA, Relation.EqvGen.symm _ _ (Finset.mem_filter.mp hy).2⟩
      have hK_bd : ∃ p ∈ K, ∃ q ∈ sqGrid J, q ∉ K ∧ nnAdj p q := by
        have hux := sqGrid_isNNConn J x (Finset.mem_sdiff.mp hx).1 u hu
        have haux : ∀ p q, nnConnIn (sqGrid J) p q →
            (p ∈ K → q ∉ K → ∃ a ∈ K, ∃ b ∈ sqGrid J, b ∉ K ∧ nnAdj a b) ∧
            (q ∈ K → p ∉ K → ∃ a ∈ K, ∃ b ∈ sqGrid J, b ∉ K ∧ nnAdj a b) := by
          intro p q hpq; induction hpq with
          | rel p q hpq =>
            exact ⟨fun hp hq => ⟨p, hp, q, hpq.2.1, hq, hpq.2.2⟩,
              fun hq hp => ⟨q, hq, p, hpq.1, hp, nnAdj_symm hpq.2.2⟩⟩
          | refl _ => exact ⟨fun h1 h2 => (h2 h1).elim, fun h1 h2 => (h2 h1).elim⟩
          | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
          | trans p q t _ _ i1 i2 =>
            refine ⟨fun hp ht => ?_, fun ht hp => ?_⟩
            · by_cases hq : q ∈ K
              · exact i2.1 hq ht
              · exact i1.1 hp hq
            · by_cases hq : q ∈ K
              · exact i1.2 hq hp
              · exact i2.2 ht hq
        exact (haux x u hux).1 hxK (fun hm => hK_disj_A u hm huA)
      obtain ⟨p, hpK, q, hqG, hqnK, hadj⟩ := hK_bd
      have hpA' : p ∈ A' := (Finset.mem_filter.mp hpK).1
      have hqC : q ∈ C := by
        by_contra hqnC
        have hqA' : q ∈ A' := Finset.mem_sdiff.mpr ⟨hqG, hqnC⟩
        exact hqnK (Finset.mem_filter.mpr ⟨hqA',
          Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hpK).2
            (Relation.EqvGen.rel p q ⟨hpA', hqA', hadj⟩)⟩)
      have hp_notA : p ∉ A := hK_disj_A p hpK
      have hpG : p ∈ sqGrid J := (Finset.mem_sdiff.mp hpA').1
      have hpC : p ∈ C := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hpG, hp_notA⟩,
         Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hqC).2
           (Relation.EqvGen.rel q p ⟨hC_sub hqC, Finset.mem_sdiff.mpr ⟨hpG, hp_notA⟩, nnAdj_symm hadj⟩)⟩
      exact (Finset.mem_sdiff.mp hpA').2 hpC
    intro x hx y hy
    obtain ⟨ax, hax, hpx⟩ := hto_A x hx
    obtain ⟨ay, hay, hpy⟩ := hto_A y hy
    have hxy_s : nnConnIn (sqGrid J \ S) ax ay :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Finset.mem_filter.mp hax).2)
        (Finset.mem_filter.mp hay).2
    have hxy : nnConnIn A' ax ay := by
      have hlift : ∀ p q, nnConnIn (sqGrid J \ S) p q → p ∈ A → nnConnIn A p q := by
        intro p q hpq; induction hpq with
        | rel p q hpq =>
          intro hpA
          have hqA : q ∈ A := Finset.mem_filter.mpr
            ⟨hpq.2.1, Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hpA).2 (Relation.EqvGen.rel _ _ hpq)⟩
          exact Relation.EqvGen.rel p q ⟨hpA, hqA, hpq.2.2⟩
        | refl _ => intro _; exact Relation.EqvGen.refl _
        | symm p q hpq ih =>
          intro hqA
          have hpA : p ∈ A := Finset.mem_filter.mpr
            ⟨(relConnIn_mem hpq).mpr (Finset.mem_filter.mp hqA).1,
             Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hqA).2 (Relation.EqvGen.symm _ _ hpq)⟩
          exact Relation.EqvGen.symm _ _ (ih hpA)
        | trans p q t hpq _ i1 i2 =>
          intro hpA
          have hqA : q ∈ A := Finset.mem_filter.mpr
            ⟨(relConnIn_mem hpq).mp (Finset.mem_filter.mp hpA).1,
             Relation.EqvGen.trans _ _ _ (Finset.mem_filter.mp hpA).2 hpq⟩
          exact Relation.EqvGen.trans _ _ _ (i1 hpA) (i2 hqA)
      exact relConnIn_mono hA_sub_A' (hlift ax ay hxy_s hax)
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hpx)
      (Relation.EqvGen.trans _ _ _ hxy hpy)
  -- Now prove `IsStarConn S` by the unit-square cycle-basis argument!
  refine ⟨hS_ne, ?_⟩
  let cutEdge (a b : ℤ × ℤ) : Prop :=
    a ∈ sqGrid J ∧ b ∈ sqGrid J ∧ nnAdj a b ∧ ((a ∈ A' ∧ b ∈ C) ∨ (a ∈ C ∧ b ∈ A'))
  -- Fix `s₀ ∈ S`, define `S₁` = star-component of `s₀` in `S`, and `E₁` = cut edges meeting `S₁`.
  intro s₀ hs₀ s₁ hs₁
  let S₁ : Finset (ℤ × ℤ) := S.filter fun s => starConnIn S s₀ s
  have hs₀_S₁ : s₀ ∈ S₁ := Finset.mem_filter.mpr ⟨hs₀, Relation.EqvGen.refl s₀⟩
  let eInd (a b : ℤ × ℤ) : ZMod 2 :=
    if cutEdge a b ∧ (a ∈ S₁ ∨ b ∈ S₁) then 1 else 0
  have hsym : ∀ a b, eInd a b = eInd b a := fun a b => by
    dsimp only [eInd, cutEdge]
    have hiff : (a ∈ sqGrid J ∧ b ∈ sqGrid J ∧ nnAdj a b ∧ ((a ∈ A' ∧ b ∈ C) ∨ (a ∈ C ∧ b ∈ A'))) ∧ (a ∈ S₁ ∨ b ∈ S₁) ↔
        (b ∈ sqGrid J ∧ a ∈ sqGrid J ∧ nnAdj b a ∧ ((b ∈ A' ∧ a ∈ C) ∨ (b ∈ C ∧ a ∈ A'))) ∧ (b ∈ S₁ ∨ a ∈ S₁) := by
      constructor <;> rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩ <;> exact ⟨⟨h2, h1, nnAdj_symm h3, h4.symm.imp And.symm And.symm⟩, h5.symm⟩
    simp [hiff]
  have hface : ∀ i j : ℤ, -(J : ℤ) ≤ i → i < (J : ℤ) → -(J : ℤ) ≤ j → j < (J : ℤ) →
      eInd (i, j) (i + 1, j) + eInd (i + 1, j) (i + 1, j + 1) +
      eInd (i, j + 1) (i + 1, j + 1) + eInd (i, j) (i, j + 1) = 0 := by
    intro i j hi0 hi1 hj0 hj1
    have hc1 : (i, j) ∈ sqGrid J := mem_sqGrid_iff.mpr ⟨hi0, by omega, hj0, by omega⟩
    have hc2 : (i + 1, j) ∈ sqGrid J := mem_sqGrid_iff.mpr ⟨by omega, by omega, hj0, by omega⟩
    have hc3 : (i + 1, j + 1) ∈ sqGrid J := mem_sqGrid_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
    have hc4 : (i, j + 1) ∈ sqGrid J := mem_sqGrid_iff.mpr ⟨hi0, by omega, by omega, by omega⟩
    -- Either NO vertex of the unit square is in `S₁` (all 4 indicators 0),
    -- OR some vertex `t` of the unit square is in `S₁`, in which case ANY other `C`-vertex
    -- of the unit square that lies in `S` is star-adjacent to `t`, hence also in `S₁`!
    by_cases hany : (i, j) ∈ S₁ ∨ (i + 1, j) ∈ S₁ ∨ (i + 1, j + 1) ∈ S₁ ∨ (i, j + 1) ∈ S₁
    · have hS_mem_all : ∀ p ∈ ({(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)} : Finset (ℤ × ℤ)),
          p ∈ S → p ∈ S₁ := by
        intro p hp hpS
        have hst : ∀ q ∈ ({(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)} : Finset (ℤ × ℤ)),
            q ∈ S₁ → p ∈ S₁ := fun q hq hqS₁ => by
          by_cases heq : p = q
          · exact heq ▸ hqS₁
          · have hadj : starAdj q p := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
              unfold starAdj
              rcases hq with rfl | rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl <;>
                first | (exact (heq rfl).elim) | omega
            exact Finset.mem_filter.mpr ⟨hpS, Relation.EqvGen.trans _ _ _
              (Finset.mem_filter.mp hqS₁).2 (Relation.EqvGen.rel q p ⟨(Finset.mem_filter.mp hqS₁).1, hpS, hadj⟩)⟩
        rcases hany with h | h | h | h
        · exact hst (i, j) (by simp) h
        · exact hst (i + 1, j) (by simp) h
        · exact hst (i + 1, j + 1) (by simp) h
        · exact hst (i, j + 1) (by simp) h
      have hcut_eq : ∀ a b, a ∈ ({(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)} : Finset (ℤ × ℤ)) →
          b ∈ ({(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)} : Finset (ℤ × ℤ)) →
          a ∈ sqGrid J → b ∈ sqGrid J → nnAdj a b →
          eInd a b = (if b ∈ C then (1 : ZMod 2) else 0) - (if a ∈ C then 1 else 0) := by
        intro a b ha hb hga hgb hadj
        dsimp only [eInd, cutEdge]
        have hdisj : ∀ x ∈ sqGrid J, x ∈ A' ↔ x ∉ C := fun x hx => by
          simp [A', hx]
        have hce : (a ∈ sqGrid J ∧ b ∈ sqGrid J ∧ nnAdj a b ∧ ((a ∈ A' ∧ b ∈ C) ∨ (a ∈ C ∧ b ∈ A'))) ∧
            (a ∈ S₁ ∨ b ∈ S₁) ↔ (a ∈ C ∧ b ∉ C) ∨ (a ∉ C ∧ b ∈ C) := by
          constructor
          · rintro ⟨⟨_, _, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩, _⟩
            · exact Or.inr ⟨(hdisj a hga).mp h1, h2⟩
            · exact Or.inl ⟨h1, (hdisj b hgb).mp h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · have haS := hcut_in_S b (Finset.mem_sdiff.mpr ⟨hgb, h2⟩) a h1 (nnAdj_symm hadj)
              exact ⟨⟨hga, hgb, hadj, Or.inr ⟨h1, Finset.mem_sdiff.mpr ⟨hgb, h2⟩⟩⟩, Or.inl (hS_mem_all a ha haS)⟩
            · have hbS := hcut_in_S a (Finset.mem_sdiff.mpr ⟨hga, h1⟩) b h2 hadj
              exact ⟨⟨hga, hgb, hadj, Or.inl ⟨Finset.mem_sdiff.mpr ⟨hga, h1⟩, h2⟩⟩, Or.inr (hS_mem_all b hb hbS)⟩
        simp only [hce]
        by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C <;> simp [haC, hbC] <;> decide
      rw [hcut_eq (i, j) (i + 1, j) (by simp) (by simp) hc1 hc2 (by unfold nnAdj; omega),
        hcut_eq (i + 1, j) (i + 1, j + 1) (by simp) (by simp) hc2 hc3 (by unfold nnAdj; omega),
        hcut_eq (i, j + 1) (i + 1, j + 1) (by simp) (by simp) hc4 hc3 (by unfold nnAdj; omega),
        hcut_eq (i, j) (i, j + 1) (by simp) (by simp) hc1 hc4 (by unfold nnAdj; omega)]
      have hz2 : ∀ x : ZMod 2, x + x = 0 := by decide
      have hsub_add : ∀ a b c d : ZMod 2, (b - a) + (c - b) + (c - d) + (d - a) = 0 := by decide
      exact hsub_add (if (i, j) ∈ C then 1 else 0) (if (i + 1, j) ∈ C then 1 else 0)
        (if (i + 1, j + 1) ∈ C then 1 else 0) (if (i, j + 1) ∈ C then 1 else 0)
    · push Not at hany
      simp only [eInd, hany.1, hany.2.1, hany.2.2.1, hany.2.2.2, or_self, and_false, ↓reduceIte, add_zero]
  have hχ := canonParity_cut eInd hsym hface
  let χ (p : ℤ × ℤ) : ZMod 2 :=
    (∑ i ∈ Finset.Ico (-(J : ℤ)) p.1, eInd (i, -(J : ℤ)) (i + 1, -(J : ℤ))) +
    (∑ j ∈ Finset.Ico (-(J : ℤ)) p.2, eInd (p.1, j) (p.1, j + 1))
  have hχ_const_A' : ∀ x ∈ A', χ x = χ u := fun x hx => by
    have hux := hA'_conn u (hA_sub_A' huA) x hx
    have haux : ∀ p q, nnConnIn A' p q → χ q = χ p := by
      intro p q hpq; induction hpq with
      | rel p q hpq =>
        have hstep := hχ p (Finset.mem_sdiff.mp hpq.1).1 q (Finset.mem_sdiff.mp hpq.2.1).1 hpq.2.2
        have hnot_cut : ¬ cutEdge p q := by
          rintro ⟨_, _, _, ⟨_, hC⟩ | ⟨hC, _⟩⟩
          · exact (Finset.mem_sdiff.mp hpq.2.1).2 hC
          · exact (Finset.mem_sdiff.mp hpq.1).2 hC
        have he0 : eInd p q = 0 := by simp [eInd, hnot_cut]
        rw [he0] at hstep; exact sub_eq_zero.mp hstep
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i1 i2 => exact i2.trans i1
    exact haux u x hux
  have hχ_const_C : ∀ x ∈ C, χ x = χ v := fun x hx => by
    have hvx := hC_conn v hvC x hx
    have haux : ∀ p q, nnConnIn C p q → χ q = χ p := by
      intro p q hpq; induction hpq with
      | rel p q hpq =>
        have hstep := hχ p (Finset.mem_sdiff.mp (hC_sub hpq.1)).1 q (Finset.mem_sdiff.mp (hC_sub hpq.2.1)).1 hpq.2.2
        have hnot_cut : ¬ cutEdge p q := by
          rintro ⟨_, _, _, ⟨hA', _⟩ | ⟨_, hA'⟩⟩
          · exact (Finset.mem_sdiff.mp hA').2 hpq.1
          · exact (Finset.mem_sdiff.mp hA').2 hpq.2.1
        have he0 : eInd p q = 0 := by simp [eInd, hnot_cut]
        rw [he0] at hstep; exact sub_eq_zero.mp hstep
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ i1 i2 => exact i2.trans i1
    exact haux v x hvx
  obtain ⟨hs₀C, a₀, ha₀A, ha₀adj⟩ := hs_props s₀ hs₀
  have hχ_ne : χ v ≠ χ u := by
    have hstep : χ s₀ - χ a₀ = eInd a₀ s₀ := hχ a₀ (Finset.mem_sdiff.mp (hA_sub_A' ha₀A)).1 s₀ (hS_sub hs₀) ha₀adj
    rw [hχ_const_C s₀ hs₀C, hχ_const_A' a₀ (hA_sub_A' ha₀A)] at hstep
    have he1 : eInd a₀ s₀ = 1 := by
      simp [eInd, cutEdge, Finset.mem_sdiff.mp (hA_sub_A' ha₀A) |>.1, hS_sub hs₀, ha₀adj,
        hA_sub_A' ha₀A, hs₀C, hs₀_S₁]
    rw [he1] at hstep; intro heq; rw [heq, sub_self] at hstep; exact zero_ne_one hstep
  obtain ⟨hs₁C, a₁, ha₁A, ha₁adj⟩ := hs_props s₁ hs₁
  have hstep1 : χ s₁ - χ a₁ = eInd a₁ s₁ := hχ a₁ (Finset.mem_sdiff.mp (hA_sub_A' ha₁A)).1 s₁ (hS_sub hs₁) ha₁adj
  rw [hχ_const_C s₁ hs₁C, hχ_const_A' a₁ (hA_sub_A' ha₁A)] at hstep1
  have he1_ne : eInd a₁ s₁ ≠ 0 := by rw [← hstep1]; exact sub_ne_zero.mpr hχ_ne
  have hs₁_or : a₁ ∈ S₁ ∨ s₁ ∈ S₁ := by
    by_contra hnot; simp [eInd, hnot] at he1_ne
  have ha₁_notS₁ : a₁ ∉ S₁ := fun hm =>
    (Finset.mem_sdiff.mp (hA_sub ha₁A)).2 (Finset.mem_filter.mp hm).1
  exact (Finset.mem_filter.mp (hs₁_or.resolve_left ha₁_notS₁)).2

/-! ### 5. Bounding rectangle and good-square existence theorem (§6.1) -/

/-- A star-connected set `S` has coordinate span at most `S.card - 1` on each axis. -/
lemma starConn_coord_span {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) (hconn : IsStarConn S)
    {a b : ℤ × ℤ} (ha : a ∈ S) (hb : b ∈ S) :
    |a.1 - b.1| < (S.card : ℤ) ∧ |a.2 - b.2| < (S.card : ℤ) := by
  have h1d : ∀ (f : ℤ × ℤ → ℤ),
      (∀ p q, starAdj p q → |f p - f q| ≤ 1) → |f a - f b| < (S.card : ℤ) := by
    intro f hf
    let img := S.image f
    let m := img.min' (hS.image f)
    let M := img.max' (hS.image f)
    have hcont : ∀ z : ℤ, m ≤ z → z ≤ M → z ∈ img := by
      intro z hzm hzM
      obtain ⟨p₀, hp₀, hfp₀⟩ := Finset.mem_image.mp (Finset.min'_mem img (hS.image f))
      obtain ⟨p₁, hp₁, hfp₁⟩ := Finset.mem_image.mp (Finset.max'_mem img (hS.image f))
      have hpath := hconn p₀ hp₀ p₁ hp₁
      let P (p q : ℤ × ℤ) : Prop :=
        (p ∈ S → f p ≤ z → z ≤ f q → z ∈ img) ∧ (q ∈ S → f q ≤ z → z ≤ f p → z ∈ img)
      have hP : ∀ p q, starConnIn S p q → P p q := by
        intro p q hpq; induction hpq with
        | rel p q hpq =>
          have hd := hf p q hpq.2.2
          have h1 := abs_le.mp hd
          refine ⟨fun _ hp hq => ?_, fun _ hq hp => ?_⟩
          · by_cases he : f p = z
            · exact Finset.mem_image.mpr ⟨p, hpq.1, he⟩
            · exact Finset.mem_image.mpr ⟨q, hpq.2.1, by omega⟩
          · by_cases he : f q = z
            · exact Finset.mem_image.mpr ⟨q, hpq.2.1, he⟩
            · exact Finset.mem_image.mpr ⟨p, hpq.1, by omega⟩
        | refl p =>
          exact ⟨fun hpS hp hq => Finset.mem_image.mpr ⟨p, hpS, le_antisymm hp hq⟩,
                 fun hpS hq hp => Finset.mem_image.mpr ⟨p, hpS, le_antisymm hq hp⟩⟩
        | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
        | trans p q t hpq hqt i1 i2 =>
          refine ⟨fun hpS hp ht => ?_, fun htS ht hp => ?_⟩
          · by_cases hq : z ≤ f q
            · exact i1.1 hpS hp hq
            · exact i2.1 ((relConnIn_mem hpq).mp hpS) (by omega) ht
          · by_cases hq : f q ≤ z
            · exact i1.2 ((relConnIn_mem hqt).mpr htS) hq hp
            · exact i2.2 htS ht (by omega)
      exact (hP p₀ p₁ hpath).1 hp₀ (by linarith) (by linarith)
    have hIcc : Finset.Icc m M ⊆ img := fun z hz => hcont z (Finset.mem_Icc.mp hz).1 (Finset.mem_Icc.mp hz).2
    have hcard : (M - m + 1).toNat ≤ S.card := by
      have h1 := Finset.card_le_card hIcc
      have h2 : img.card ≤ S.card := Finset.card_image_le
      have h3 : (Finset.Icc m M).card = (M + 1 - m).toNat := Int.card_Icc m M
      omega
    have hfa : m ≤ f a ∧ f a ≤ M := ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem f ha),
      Finset.le_max' _ _ (Finset.mem_image_of_mem f ha)⟩
    have hfb : m ≤ f b ∧ f b ≤ M := ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem f hb),
      Finset.le_max' _ _ (Finset.mem_image_of_mem f hb)⟩
    rw [abs_lt]; constructor <;> omega
  exact ⟨h1d Prod.fst (fun p q h => by unfold starAdj at h; exact abs_le.mpr ⟨by omega, by omega⟩),
         h1d Prod.snd (fun p q h => by unfold starAdj at h; exact abs_le.mpr ⟨by omega, by omega⟩)⟩

/-- **Bounding-rectangle check (§6.1)**: if `S ⊆ sqGrid J` is a nonempty star-connected
separator between `u, v ∈ sqGrid J \ S` of size `k`, then some `s ∈ S` lies within
sup-distance `k` of `u` or `v`. -/
theorem starConn_sep_near_endpoint {J : ℕ} {u v : ℤ × ℤ} {S : Finset (ℤ × ℤ)}
    (hu : u ∈ sqGrid J) (hv : v ∈ sqGrid J)
    (hS_sub : S ⊆ sqGrid J) (hS_ne : S.Nonempty) (hconn : IsStarConn S)
    (hsep : ¬ nnConnIn (sqGrid J \ S) u v) :
    ∃ s ∈ S, (max (s.1 - u.1).natAbs (s.2 - u.2).natAbs ≤ S.card ∨
              max (s.1 - v.1).natAbs (s.2 - v.2).natAbs ≤ S.card) := by
  by_cases hbig : 2 * J + 1 ≤ S.card
  · obtain ⟨s, hs⟩ := hS_ne
    have hsg := mem_sqGrid_iff.mp (hS_sub hs)
    have hug := mem_sqGrid_iff.mp hu
    exact ⟨s, hs, Or.inl (by omega)⟩
  · push Not at hbig
    let xs := S.image Prod.fst
    let ys := S.image Prod.snd
    let xm := xs.min' (hS_ne.image _)
    let xM := xs.max' (hS_ne.image _)
    let ym := ys.min' (hS_ne.image _)
    let yM := ys.max' (hS_ne.image _)
    have hxspan : xM - xm < (S.card : ℤ) := by
      obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp (Finset.max'_mem xs (hS_ne.image _))
      obtain ⟨b, hb, hfb⟩ := Finset.mem_image.mp (Finset.min'_mem xs (hS_ne.image _))
      have := (starConn_coord_span hS_ne hconn ha hb).1
      rw [hfa, hfb] at this; linarith [abs_lt.mp this]
    have hyspan : yM - ym < (S.card : ℤ) := by
      obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp (Finset.max'_mem ys (hS_ne.image _))
      obtain ⟨b, hb, hfb⟩ := Finset.mem_image.mp (Finset.min'_mem ys (hS_ne.image _))
      have := (starConn_coord_span hS_ne hconn ha hb).2
      rw [hfa, hfb] at this; linarith [abs_lt.mp this]
    have hxm_lo : -(J : ℤ) ≤ xm := by
      obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp (Finset.min'_mem xs (hS_ne.image _))
      have : xm = a.1 := hfa.symm; rw [this]; exact (mem_sqGrid_iff.mp (hS_sub ha)).1
    have hxM_hi : xM ≤ (J : ℤ) := by
      obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp (Finset.max'_mem xs (hS_ne.image _))
      have : xM = a.1 := hfa.symm; rw [this]; exact (mem_sqGrid_iff.mp (hS_sub ha)).2.1
    have hym_lo : -(J : ℤ) ≤ ym := by
      obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp (Finset.min'_mem ys (hS_ne.image _))
      have : ym = a.2 := hfa.symm; rw [this]; exact (mem_sqGrid_iff.mp (hS_sub ha)).2.2.1
    have hyM_hi : yM ≤ (J : ℤ) := by
      obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp (Finset.max'_mem ys (hS_ne.image _))
      have : yM = a.2 := hfa.symm; rw [this]; exact (mem_sqGrid_iff.mp (hS_sub ha)).2.2.2
    have hex_x : ∃ x₀ : ℤ, -(J : ℤ) ≤ x₀ ∧ x₀ ≤ (J : ℤ) ∧ (x₀ < xm ∨ xM < x₀) := by
      by_cases h : -(J : ℤ) < xm
      · exact ⟨-(J : ℤ), le_rfl, by omega, Or.inl h⟩
      · exact ⟨(J : ℤ), by omega, le_rfl, Or.inr (by omega)⟩
    have hex_y : ∃ y₀ : ℤ, -(J : ℤ) ≤ y₀ ∧ y₀ ≤ (J : ℤ) ∧ (y₀ < ym ∨ yM < y₀) := by
      by_cases h : -(J : ℤ) < ym
      · exact ⟨-(J : ℤ), le_rfl, by omega, Or.inl h⟩
      · exact ⟨(J : ℤ), by omega, le_rfl, Or.inr (by omega)⟩
    obtain ⟨x₀, hx₀l, hx₀r, hx₀out⟩ := hex_x
    obtain ⟨y₀, hy₀l, hy₀r, hy₀out⟩ := hex_y
    let R : Finset (ℤ × ℤ) := Finset.Icc xm xM ×ˢ Finset.Icc ym yM
    have hS_sub_R : S ⊆ R := fun p hp => Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp),
                           Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)⟩,
       Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp),
                           Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)⟩⟩
    have hseg_x : ∀ (y a b : ℤ), -(J : ℤ) ≤ y → y ≤ (J : ℤ) →
        -(J : ℤ) ≤ a → a ≤ (J : ℤ) → -(J : ℤ) ≤ b → b ≤ (J : ℤ) →
        (∀ x : ℤ, min a b ≤ x → x ≤ max a b → (x, y) ∉ R) →
        nnConnIn (sqGrid J \ S) (a, y) (b, y) := by
      intro y a b hyl hyr hal har hbl hbr hout
      have hwalk : ∀ (lo : ℤ) (n : ℕ), -(J : ℤ) ≤ lo → lo + n ≤ (J : ℤ) →
          (∀ x : ℤ, lo ≤ x → x ≤ lo + n → (x, y) ∉ R) →
          nnConnIn (sqGrid J \ S) (lo, y) (lo + n, y) := by
        intro lo n; induction n with
        | zero => intro _ _ _; simp only [Nat.cast_zero, add_zero]; exact Relation.EqvGen.refl _
        | succ n ih =>
          intro hlo hhi hno
          refine Relation.EqvGen.trans _ _ _ (ih hlo (by omega) fun x h1 h2 => hno x h1 (by omega))
            (Relation.EqvGen.rel _ _ ?_)
          refine ⟨Finset.mem_sdiff.mpr ⟨mem_sqGrid_iff.mpr ⟨by omega, by omega, hyl, hyr⟩,
                    fun hm => hno (lo + n) (by omega) (by omega) (hS_sub_R hm)⟩,
                  Finset.mem_sdiff.mpr ⟨mem_sqGrid_iff.mpr ⟨by omega, by omega, hyl, hyr⟩,
                    fun hm => hno (lo + ((n + 1 : ℕ) : ℤ)) (by omega) (by omega) (hS_sub_R hm)⟩, ?_⟩
          unfold nnAdj; omega
      rcases le_total a b with hab | hba
      · have := hwalk a (b - a).toNat hal (by omega) fun x h1 h2 => hout x (by omega) (by omega)
        rwa [show a + ((b - a).toNat : ℤ) = b by omega] at this
      · have := hwalk b (a - b).toNat hbl (by omega) fun x h1 h2 => hout x (by omega) (by omega)
        rw [show b + ((a - b).toNat : ℤ) = a by omega] at this
        exact Relation.EqvGen.symm _ _ this
    have hseg_y : ∀ (x a b : ℤ), -(J : ℤ) ≤ x → x ≤ (J : ℤ) →
        -(J : ℤ) ≤ a → a ≤ (J : ℤ) → -(J : ℤ) ≤ b → b ≤ (J : ℤ) →
        (∀ y : ℤ, min a b ≤ y → y ≤ max a b → (x, y) ∉ R) →
        nnConnIn (sqGrid J \ S) (x, a) (x, b) := by
      intro x a b hxl hxr hal har hbl hbr hout
      have hwalk : ∀ (lo : ℤ) (n : ℕ), -(J : ℤ) ≤ lo → lo + n ≤ (J : ℤ) →
          (∀ y : ℤ, lo ≤ y → y ≤ lo + n → (x, y) ∉ R) →
          nnConnIn (sqGrid J \ S) (x, lo) (x, lo + n) := by
        intro lo n; induction n with
        | zero => intro _ _ _; simp only [Nat.cast_zero, add_zero]; exact Relation.EqvGen.refl _
        | succ n ih =>
          intro hlo hhi hno
          refine Relation.EqvGen.trans _ _ _ (ih hlo (by omega) fun y h1 h2 => hno y h1 (by omega))
            (Relation.EqvGen.rel _ _ ?_)
          refine ⟨Finset.mem_sdiff.mpr ⟨mem_sqGrid_iff.mpr ⟨hxl, hxr, by omega, by omega⟩,
                    fun hm => hno (lo + n) (by omega) (by omega) (hS_sub_R hm)⟩,
                  Finset.mem_sdiff.mpr ⟨mem_sqGrid_iff.mpr ⟨hxl, hxr, by omega, by omega⟩,
                    fun hm => hno (lo + ((n + 1 : ℕ) : ℤ)) (by omega) (by omega) (hS_sub_R hm)⟩, ?_⟩
          unfold nnAdj; omega
      rcases le_total a b with hab | hba
      · have := hwalk a (b - a).toNat hal (by omega) fun y h1 h2 => hout y (by omega) (by omega)
        rwa [show a + ((b - a).toNat : ℤ) = b by omega] at this
      · have := hwalk b (a - b).toNat hbl (by omega) fun y h1 h2 => hout y (by omega) (by omega)
        rw [show b + ((a - b).toNat : ℤ) = a by omega] at this
        exact Relation.EqvGen.symm _ _ this
    have hcomp_conn : ∀ p ∈ sqGrid J, p ∉ R → nnConnIn (sqGrid J \ S) p (x₀, y₀) := by
      intro ⟨px, py⟩ hp hnotR
      have hg := mem_sqGrid_iff.mp hp
      by_cases hxout : px < xm ∨ xM < px
      · exact Relation.EqvGen.trans _ _ _
          (hseg_y px py y₀ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 hy₀l hy₀r fun y _ _ hm => by
            have := (Finset.mem_Icc.mp (Finset.mem_product.mp hm).1); omega)
          (hseg_x y₀ px x₀ hy₀l hy₀r hg.1 hg.2.1 hx₀l hx₀r fun x _ _ hm => by
            have := (Finset.mem_Icc.mp (Finset.mem_product.mp hm).2); omega)
      · have hyout : py < ym ∨ yM < py := by
          by_contra h; push Not at hxout h
          exact hnotR (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hxout, Finset.mem_Icc.mpr h⟩)
        exact Relation.EqvGen.trans _ _ _
          (hseg_x py px x₀ hg.2.2.1 hg.2.2.2 hg.1 hg.2.1 hx₀l hx₀r fun x _ _ hm => by
            have := (Finset.mem_Icc.mp (Finset.mem_product.mp hm).2); omega)
          (hseg_y x₀ py y₀ hx₀l hx₀r hg.2.2.1 hg.2.2.2 hy₀l hy₀r fun y _ _ hm => by
            have := (Finset.mem_Icc.mp (Finset.mem_product.mp hm).1); omega)
    have h_in_R : u ∈ R ∨ v ∈ R := by
      by_contra h; push Not at h
      exact hsep (Relation.EqvGen.trans _ _ _ (hcomp_conn u hu h.1)
        (Relation.EqvGen.symm _ _ (hcomp_conn v hv h.2)))
    obtain ⟨s, hs⟩ := hS_ne
    have hsg := Finset.mem_product.mp (hS_sub_R hs)
    have hsx := Finset.mem_Icc.mp hsg.1
    have hsy := Finset.mem_Icc.mp hsg.2
    rcases h_in_R with huR | hvR
    · have hux := Finset.mem_Icc.mp (Finset.mem_product.mp huR).1
      have huy := Finset.mem_Icc.mp (Finset.mem_product.mp huR).2
      exact ⟨s, hs, Or.inl (by omega)⟩
    · have hvx := Finset.mem_Icc.mp (Finset.mem_product.mp hvR).1
      have hvy := Finset.mem_Icc.mp (Finset.mem_product.mp hvR).2
      exact ⟨s, hs, Or.inr (by omega)⟩

/-- **Good-square existence theorem (§6.1)**:
if every subset `S ⊆ sqGrid J` of bad sites has probability `≤ δ ^ (S.card / 169)` with `δ`
small enough that `∑_{k ≥ 1} 2 (2k+1)² 8^(2k) δ^(k/169) < 1/2` (from `Grid.fk_good_square_sum_lt_half`),
then any two vertices `u, v ∈ sqGrid J` are connected by a nearest-neighbor path of good sites
with probability `≥ 1/2`. -/
theorem good_square_path_prob_ge_half {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (hμ_nn : ∀ ω, 0 ≤ μ ω) (hμ_sum : ∑ ω, μ ω = 1)
    {J : ℕ} {u v : ℤ × ℤ} (hu : u ∈ sqGrid J) (hv : v ∈ sqGrid J)
    (bad : Ω → ℤ × ℤ → Prop) {δ : ℝ} (hδ0 : 0 < δ)
    (hsum_lt : ∀ K : ℕ,
      ∑ k ∈ Finset.Icc 1 K, 2 * (2 * (k : ℝ) + 1) ^ 2 * (8 : ℝ) ^ (2 * k) * δ ^ ((k : ℝ) / 169) < 1 / 2)
    (hbad_prob : ∀ S : Finset (ℤ × ℤ), S ⊆ sqGrid J →
      ∑ ω, (if ∀ s ∈ S, bad ω s then μ ω else 0) ≤ δ ^ ((S.card : ℝ) / 169)) :
    1 / 2 ≤ ∑ ω, (if nnConnIn ((sqGrid J).filter fun p => ¬ bad ω p) u v then μ ω else 0) := by
  let K := (sqGrid J).card
  -- Family `ℱ` of all nonempty star-connected subsets `S ⊆ sqGrid J` having some vertex within
  -- sup-distance `|S|` of `u` or `v`.
  let ℱ : Finset (Finset (ℤ × ℤ)) :=
    (sqGrid J).powerset.filter fun S =>
      S.Nonempty ∧ IsStarConn S ∧
      ∃ r ∈ S, (max (r.1 - u.1).natAbs (r.2 - u.2).natAbs ≤ S.card ∨
                max (r.1 - v.1).natAbs (r.2 - v.2).natAbs ≤ S.card)
  -- Whenever `u` and `v` lack a good path, some `S ∈ ℱ` consists entirely of bad sites.
  have hcov : ∀ ω : Ω, ¬ nnConnIn ((sqGrid J).filter fun p => ¬ bad ω p) u v →
      ∃ S ∈ ℱ, ∀ s ∈ S, bad ω s := by
    intro ω hno
    let B := (sqGrid J).filter fun p => bad ω p
    have hgood_eq : (sqGrid J).filter (fun p => ¬ bad ω p) = sqGrid J \ B := by
      ext p; simp only [B, Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, h3⟩ => h2 h3⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 ⟨h1, h3⟩⟩⟩
    rw [hgood_eq] at hno
    by_cases huB : u ∈ B
    · refine ⟨{u}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hu),
        Finset.singleton_nonempty u, fun a ha b hb => by
          simp at ha hb; rw [ha, hb]; exact Relation.EqvGen.refl _,
        ⟨u, Finset.mem_singleton_self u, Or.inl (by simp)⟩⟩,
        fun s hs => by simp at hs; rw [hs]; exact (Finset.mem_filter.mp huB).2⟩
    by_cases hvB : v ∈ B
    · refine ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv),
        Finset.singleton_nonempty v, fun a ha b hb => by
          simp at ha hb; rw [ha, hb]; exact Relation.EqvGen.refl _,
        ⟨v, Finset.mem_singleton_self v, Or.inr (by simp)⟩⟩,
        fun s hs => by simp at hs; rw [hs]; exact (Finset.mem_filter.mp hvB).2⟩
    -- Take a minimal-cardinality subset `S ⊆ B` separating `u` from `v`.
    let seps : Finset (Finset (ℤ × ℤ)) :=
      B.powerset.filter fun S => ¬ nnConnIn (sqGrid J \ S) u v
    have hseps_ne : seps.Nonempty := ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl B), hno⟩⟩
    obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image seps Finset.card hseps_ne
    have hS_B : S ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hS_mem).1
    have hS_sep : ¬ nnConnIn (sqGrid J \ S) u v := (Finset.mem_filter.mp hS_mem).2
    have hS_sub : S ⊆ sqGrid J := hS_B.trans (Finset.filter_subset _ _)
    have hmin_er : ∀ s ∈ S, nnConnIn (sqGrid J \ S.erase s) u v := fun s hs => by
      by_contra hns
      have hmem' : S.erase s ∈ seps :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset s S).trans hS_B), hns⟩
      have hle := hS_min (S.erase s) hmem'
      have hlt := Finset.card_erase_lt_of_mem hs
      omega
    obtain ⟨hS_ne, hS_star⟩ := minimal_sep_starConn hu hv hS_sub
      (fun hm => huB (hS_B hm)) (fun hm => hvB (hS_B hm)) hS_sep hmin_er
    obtain ⟨r, hr, hnear⟩ := starConn_sep_near_endpoint hu hv hS_sub hS_ne hS_star hS_sep
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS_sub, hS_ne, hS_star, r, hr, hnear⟩,
      fun s hs => (Finset.mem_filter.mp (hS_B hs)).2⟩
  -- Union bound over `ℱ`, grouped by cardinality `k ∈ [1, K]`.
  have hfail_le : ∑ ω, (if ¬ nnConnIn ((sqGrid J).filter fun p => ¬ bad ω p) u v then μ ω else 0) ≤
      ∑ k ∈ Finset.Icc 1 K, 2 * (2 * (k : ℝ) + 1) ^ 2 * (8 : ℝ) ^ (2 * k) * δ ^ ((k : ℝ) / 169) := by
    have h1 : ∑ ω, (if ¬ nnConnIn ((sqGrid J).filter fun p => ¬ bad ω p) u v then μ ω else 0) ≤
        ∑ S ∈ ℱ, ∑ ω, (if ∀ s ∈ S, bad ω s then μ ω else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ω _ => ?_
      let g_ind : Finset (ℤ × ℤ) → ℝ := fun S' => if ∀ s ∈ S', bad ω s then μ ω else 0
      change (if ¬ nnConnIn ((sqGrid J).filter fun p => ¬ bad ω p) u v then μ ω else 0) ≤
        ∑ S' ∈ ℱ, g_ind S'
      by_cases hno : ¬ nnConnIn ((sqGrid J).filter fun p => ¬ bad ω p) u v
      · rw [ite_eq_left hno]
        obtain ⟨S, hS, hbad⟩ := hcov ω hno
        have hS_eq : μ ω = g_ind S := (ite_eq_left hbad).symm
        rw [hS_eq]
        exact Finset.single_le_sum (f := g_ind) (fun S' _ => by
          dsimp only [g_ind]; by_cases h' : ∀ s ∈ S', bad ω s
          · rw [ite_eq_left h']; exact hμ_nn ω
          · rw [ite_eq_right h']) hS
      · rw [ite_eq_right hno]
        exact Finset.sum_nonneg fun S' _ => by
          dsimp only [g_ind]; by_cases h' : ∀ s ∈ S', bad ω s
          · rw [ite_eq_left h']; exact hμ_nn ω
          · rw [ite_eq_right h']
    have h2 : ∑ S ∈ ℱ, ∑ ω, (if ∀ s ∈ S, bad ω s then μ ω else 0) ≤
        ∑ S ∈ ℱ, δ ^ ((S.card : ℝ) / 169) :=
      Finset.sum_le_sum fun S hS => hbad_prob S (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    have h3 : ∑ S ∈ ℱ, δ ^ ((S.card : ℝ) / 169) =
        ∑ k ∈ Finset.Icc 1 K, ((ℱ.filter fun S => S.card = k).card : ℝ) * δ ^ ((k : ℝ) / 169) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 K)
        (fun S hS => Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.mem_filter.mp hS).2.1,
          Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)⟩)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2],
        Finset.sum_const, nsmul_eq_mul]
    have h4 : ∀ k ∈ Finset.Icc 1 K,
        (ℱ.filter fun S => S.card = k).card ≤ 2 * (2 * k + 1) ^ 2 * 8 ^ (2 * k) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      let box (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
        Finset.Icc (c.1 - k) (c.1 + k) ×ˢ Finset.Icc (c.2 - k) (c.2 + k)
      let roots := box u ∪ box v
      have hcard_roots : roots.card ≤ 2 * (2 * k + 1) ^ 2 := by
        have hbox : ∀ c : ℤ × ℤ, (box c).card = (2 * k + 1) ^ 2 := fun c => by
          simp only [box, Finset.card_product, Int.card_Icc]
          have h1 : (c.1 + k + 1 - (c.1 - k)).toNat = 2 * k + 1 := by omega
          have h2 : (c.2 + k + 1 - (c.2 - k)).toNat = 2 * k + 1 := by omega
          rw [h1, h2]; ring
        calc roots.card ≤ (box u).card + (box v).card := Finset.card_union_le _ _
          _ = 2 * (2 * k + 1) ^ 2 := by rw [hbox u, hbox v]; ring
      have hsub_u : (ℱ.filter fun S => S.card = k) ⊆
          roots.biUnion (fun r => (ℱ.filter fun S => S.card = k).filter fun S => r ∈ S) := by
        intro S hS
        obtain ⟨hSF, hSk⟩ := Finset.mem_filter.mp hS
        obtain ⟨_, _, _, r, hr, hnear⟩ := Finset.mem_filter.mp hSF
        rw [hSk] at hnear
        have hr_root : r ∈ roots := by
          rcases hnear with h | h
          · exact Finset.mem_union_left _ (Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
        exact Finset.mem_biUnion.mpr ⟨r, hr_root, Finset.mem_filter.mpr ⟨hS, hr⟩⟩
      calc (ℱ.filter fun S => S.card = k).card
          ≤ (roots.biUnion (fun r => (ℱ.filter fun S => S.card = k).filter fun S => r ∈ S)).card :=
            Finset.card_le_card hsub_u
        _ ≤ ∑ r ∈ roots, ((ℱ.filter fun S => S.card = k).filter fun S => r ∈ S).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ roots, 8 ^ (2 * k) := Finset.sum_le_sum fun r _ =>
            card_starConn_sets_le r k hk1 _ fun S hS => by
              obtain ⟨hSk', hrS⟩ := Finset.mem_filter.mp hS
              obtain ⟨hSF, hSk⟩ := Finset.mem_filter.mp hSk'
              exact ⟨hrS, hSk, (Finset.mem_filter.mp hSF).2.2.1⟩
        _ = roots.card * 8 ^ (2 * k) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 * (2 * k + 1) ^ 2 * 8 ^ (2 * k) := Nat.mul_le_mul_right _ hcard_roots
    refine h1.trans (h2.trans (h3.trans_le (Finset.sum_le_sum fun k hk => ?_)))
    have hcast : ((ℱ.filter fun S => S.card = k).card : ℝ) ≤ 2 * (2 * (k : ℝ) + 1) ^ 2 * (8 : ℝ) ^ (2 * k) := by
      exact_mod_cast h4 k hk
    exact mul_le_mul_of_nonneg_right hcast (by positivity)
  have hcompl : ∑ ω, (if nnConnIn ((sqGrid J).filter fun p => ¬ bad ω p) u v then μ ω else 0) +
      ∑ ω, (if ¬ nnConnIn ((sqGrid J).filter fun p => ¬ bad ω p) u v then μ ω else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc _ = ∑ ω, μ ω := Finset.sum_congr rfl fun ω _ => by
          by_cases h : nnConnIn ((sqGrid J).filter fun p => ¬ bad ω p) u v <;> simp [h]
      _ = 1 := hμ_sum
  linarith [hsum_lt K]

end FkSlab
