import HUFTransversalCNOT.HUFCharging

namespace HUFTransversalCNOT

open Classical

/-! ### Tanner Doubled-Euler-Tour Lattice-Animal Enumeration -/

/-- All Tanner steps `(e, u)` available from vertex `v` in hypergraph `H`. -/
def tannerStepsFrom {n E : Nat} (H : FinHypergraph n E) (v : Fin n) : List (Fin E × Fin n) :=
  ((List.finRange E).filter (fun e => H.memE v e)).flatMap (fun e => (H.verts e).map (fun u => (e, u)))

theorem mem_tannerStepsFrom {n E : Nat} (H : FinHypergraph n E) (v u : Fin n) (e : Fin E) :
    (e, u) ∈ tannerStepsFrom H v ↔ v ∈ H.verts e ∧ u ∈ H.verts e := by
  simp only [tannerStepsFrom, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨e', he', u', hu', rfl, rfl⟩
    exact ⟨(H.memE_iff v e').mp he', hu'⟩
  · rintro ⟨hv, hu⟩
    exact ⟨e, (H.memE_iff v e).mpr hv, u, hu, rfl, rfl⟩

theorem tannerStepsFrom_length_le {n E : Nat} (H : FinHypergraph n E) (Δ : Nat)
    (hdeg : ∀ v, H.degree v ≤ Δ) (v : Fin n) :
    (tannerStepsFrom H v).length ≤ Δ * H.w := by
  unfold tannerStepsFrom
  have h1 := flatMap_length_le ((List.finRange E).filter (fun e => H.memE v e))
    (fun e => (H.verts e).map (fun u => (e, u))) H.w (fun e _ => by simp [H.verts_card_le e])
  exact Nat.le_trans h1 (Nat.mul_le_mul_right H.w (hdeg v))

/-- All Tanner walks of length `len` starting at vertex `v0`. Each walk is a list of `(e, next_v)` steps. -/
def tannerWalks {n E : Nat} (H : FinHypergraph n E) (v0 : Fin n) : Nat → List (List (Fin E × Fin n))
  | 0 => [[]]
  | len + 1 =>
    (tannerStepsFrom H v0).flatMap (fun step =>
      (tannerWalks H step.2 len).map (fun rest => step :: rest))

theorem tannerWalks_length_le {n E : Nat} (H : FinHypergraph n E) (Δ : Nat)
    (hdeg : ∀ v, H.degree v ≤ Δ) (v0 : Fin n) (len : Nat) :
    (tannerWalks H v0 len).length ≤ (Δ * H.w) ^ len := by
  induction len generalizing v0 with
  | zero => simp [tannerWalks]
  | succ k ih =>
    simp only [tannerWalks, Nat.pow_succ, Nat.mul_comm _ (Δ * H.w)]
    have hflat : ∀ (xs : List (Fin E × Fin n)) (f : (Fin E × Fin n) → List (List (Fin E × Fin n))) (B : Nat),
        (∀ x ∈ xs, (f x).length ≤ B) → (xs.flatMap f).length ≤ xs.length * B := by
      intro xs f B hf
      exact flatMap_length_le xs f B hf
    have h1 := hflat (tannerStepsFrom H v0)
      (fun step => (tannerWalks H step.2 k).map (fun rest => step :: rest)) ((Δ * H.w) ^ k)
      (fun step _ => by simp [ih step.2])
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (tannerStepsFrom_length_le H Δ hdeg v0))

/-- Validity of a Tanner walk from `v0` to `v1`. -/
def IsTannerWalk {n E : Nat} (H : FinHypergraph n E) : Fin n → Fin n → List (Fin E × Fin n) → Prop
  | v0, v1, [] => v0 = v1
  | v0, v1, (e, u) :: rest => v0 ∈ H.verts e ∧ u ∈ H.verts e ∧ IsTannerWalk H u v1 rest

theorem isTannerWalk_mem_tannerWalks {n E : Nat} (H : FinHypergraph n E) {v0 v1 : Fin n}
    {W : List (Fin E × Fin n)} (hW : IsTannerWalk H v0 v1 W) :
    W ∈ tannerWalks H v0 W.length := by
  induction W generalizing v0 with
  | nil => simp [tannerWalks]
  | cons step rest ih =>
    rcases step with ⟨e, u⟩
    obtain ⟨hv0, hu, hrest⟩ := hW
    simp only [List.length_cons, tannerWalks, List.mem_flatMap, List.mem_map]
    exact ⟨(e, u), (mem_tannerStepsFrom H v0 u e).mpr ⟨hv0, hu⟩, rest, ih hrest, rfl⟩

theorem isTannerWalk_append {n E : Nat} (H : FinHypergraph n E) {v0 v1 v2 : Fin n}
    {W1 W2 : List (Fin E × Fin n)} (h1 : IsTannerWalk H v0 v1 W1) (h2 : IsTannerWalk H v1 v2 W2) :
    IsTannerWalk H v0 v2 (W1 ++ W2) := by
  induction W1 generalizing v0 with
  | nil => simp only [IsTannerWalk] at h1; subst h1; exact h2
  | cons step rest ih =>
    rcases step with ⟨e, u⟩
    exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

/-- Splice a new hyperedge `e0` (sharing vertex `u0` with some existing hyperedge `e1` appearing in `W`)
    into a valid Tanner walk `W`, increasing length by exactly `+2` and adding `e0` to the edge image! -/
theorem splice_edge_into_walk {n E : Nat} (H : FinHypergraph n E) {v0 v1 : Fin n}
    {W : List (Fin E × Fin n)} (hW : IsTannerWalk H v0 v1 W)
    (e1 e0 : Fin E) (u0 : Fin n)
    (he1_mem : e1 ∈ W.map Prod.fst) (hu0_e1 : u0 ∈ H.verts e1) (hu0_e0 : u0 ∈ H.verts e0) :
    ∃ W' : List (Fin E × Fin n),
      IsTannerWalk H v0 v1 W' ∧
      W'.length = W.length + 2 ∧
      (∀ e : Fin E, e ∈ W'.map Prod.fst ↔ e = e0 ∨ e ∈ W.map Prod.fst) := by
  induction W generalizing v0 with
  | nil => simp at he1_mem
  | cons step rest ih =>
    rcases step with ⟨e, x⟩
    obtain ⟨hv0, hx, hrest⟩ := hW
    simp only [List.map_cons, List.mem_cons] at he1_mem
    rcases he1_mem with rfl | hmem_rest
    · -- Splice right here: `(e1, x)` -> `(e1, u0) :: (e0, u0) :: (e1, x)`!
      refine ⟨(e1, u0) :: (e0, u0) :: (e1, x) :: rest,
        ⟨hv0, hu0_e1, hu0_e0, hu0_e0, hu0_e1, hx, hrest⟩, by simp, ?_⟩
      intro e'
      simp only [List.map_cons, List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · intro h
        rcases h with rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr h))
    · obtain ⟨rest', hrest', hlen', himg'⟩ := ih hrest hmem_rest
      refine ⟨(e, x) :: rest', ⟨hv0, hx, hrest'⟩, by simp [hlen'], ?_⟩
      intro e'
      simp only [List.map_cons, List.mem_cons, himg']
      constructor
      · intro h; rcases h with rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · intro h; rcases h with rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

/-- **Tanner Doubled-Euler-Tour Existence**: every connected sub-hypergraph `E* : Fin E → Bool`
    anchored at `v0` with `|E*| = L` is the exact edge-image of a closed Tanner walk `W` of length `2 * L`
    starting and ending at `v0`! -/
theorem tanner_euler_tour_exists {n E : Nat} (H : FinHypergraph n E) (v0 : Fin n) :
    ∀ (L : Nat) (E_star : Fin E → Bool),
      ((List.finRange E).filter E_star).length = L →
      (∀ e, E_star e = true → ∃ v ∈ H.verts e, HReach H E_star v0 v) →
      ∃ W : List (Fin E × Fin n),
        IsTannerWalk H v0 v0 W ∧
        W.length = 2 * L ∧
        (∀ e : Fin E, e ∈ W.map Prod.fst ↔ E_star e = true) := by
  intro L
  induction L with
  | zero =>
    intro E_star hlen _
    have hall_f : ∀ e, E_star e = false := by
      intro e
      cases h : E_star e
      · rfl
      · exfalso
        have hpos : 0 < ((List.finRange E).filter E_star).length :=
          List.length_pos_of_mem (a := e) (by simp [List.mem_finRange, h])
        omega
    exact ⟨[], rfl, rfl, fun e => by simp [hall_f e]⟩
  | succ k ih =>
    intro E_star hlen hconn
    -- Define shortest hyperpath distance in E_star from v0 to each edge e ∈ E_star
    let distSet (e : Fin E) (d : Nat) : Prop :=
      ∃ v ∈ H.verts e, ∃ P : List (Fin E), P.length = d ∧ IsHyperpath H E_star v0 v P
    have hex_dist : ∀ e, E_star e = true → ∃ d, distSet e d := by
      intro e he
      obtain ⟨v, hve, hr⟩ := hconn e he
      obtain ⟨P, hP⟩ := isHyperpath_of_hReach hr
      exact ⟨P.length, v, hve, P, rfl, hP⟩
    -- Minimum distance function minDist(e) for e ∈ E_star
    have hmin_dist : ∀ e, E_star e = true → ∃ d, distSet e d ∧ ∀ d', distSet e d' → d ≤ d' := by
      intro e he
      obtain ⟨d0, hd0⟩ := hex_dist e he
      suffices h : ∀ m, distSet e m → ∃ d, distSet e d ∧ ∀ d', distSet e d' → d ≤ d' from h d0 hd0
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro hm
        by_cases hlt : ∃ d' < m, distSet e d'
        · obtain ⟨d', hd'lt, hd'⟩ := hlt
          exact ihm d' hd'lt hd'
        · refine ⟨m, hm, fun d' hd' => ?_⟩
          apply Classical.byContradiction; intro hgt
          exact hlt ⟨d', by omega, hd'⟩
    -- Pick an edge e0 ∈ E_star maximizing its minimum distance d0!
    let es := (List.finRange E).filter E_star
    have hes_ne : es ≠ [] := by intro h; change es.length = k + 1 at hlen; rw [h] at hlen; simp at hlen
    have hmax_e : ∀ (xs : List (Fin E)), xs ≠ [] → (∀ e ∈ xs, E_star e = true) →
        ∃ e0 ∈ xs, ∃ d0, (distSet e0 d0 ∧ ∀ d', distSet e0 d' → d0 ≤ d') ∧
          ∀ e ∈ xs, ∃ d ≤ d0, distSet e d := by
      intro xs hne hxs
      induction xs with
      | nil => exact False.elim (hne rfl)
      | cons a tl ihtl =>
        have ha : E_star a = true := hxs a (by simp)
        obtain ⟨da, hda_sat, hda_min⟩ := hmin_dist a ha
        cases tl with
        | nil =>
          refine ⟨a, by simp, da, ⟨hda_sat, hda_min⟩, fun e he => ?_⟩
          simp at he; subst he; exact ⟨da, Nat.le_refl _, hda_sat⟩
        | cons b tl' =>
          obtain ⟨eb, heb_mem, db, ⟨hdb_sat, hdb_min⟩, hdb_max⟩ := ihtl (by simp) (fun e he => hxs e (by simp [he]))
          by_cases hle : da ≤ db
          · refine ⟨eb, List.mem_cons_of_mem a heb_mem, db, ⟨hdb_sat, hdb_min⟩, fun e he => ?_⟩
            rcases List.mem_cons.mp he with rfl | ht
            · exact ⟨da, hle, hda_sat⟩
            · exact hdb_max e ht
          · refine ⟨a, by simp, da, ⟨hda_sat, hda_min⟩, fun e he => ?_⟩
            rcases List.mem_cons.mp he with rfl | ht
            · exact ⟨da, Nat.le_refl _, hda_sat⟩
            · obtain ⟨de, hde_le, hde_sat⟩ := hdb_max e ht
              exact ⟨de, by omega, hde_sat⟩
    obtain ⟨e0, he0_es, d0, ⟨⟨u0, hu0_e0, P0, hP0_len, hP0_path⟩, hd0_min⟩, hmax_all⟩ :=
      hmax_e es hes_ne (fun e he => (List.mem_filter.mp he).2)
    have he0_E : E_star e0 = true := (List.mem_filter.mp he0_es).2
    -- Remove e0: E*' := E_star \ {e0}
    let E' (e : Fin E) : Bool := E_star e && !(e == e0)
    have hlen' : ((List.finRange E).filter E').length = k := by
      have hsplit : ((List.finRange E).filter E_star).length =
          ((List.finRange E).filter E').length + ((List.finRange E).filter (fun e => e == e0)).length := by
        rw [← finSum_filter_eq, ← finSum_filter_eq, ← finSum_filter_eq, ← finSum_add]
        congr 1; funext e
        by_cases he : e = e0
        · subst he; simp [E', he0_E]
        · simp [E', beq_false_of_ne he]
      have h1 : ((List.finRange E).filter (fun e => e == e0)).length = 1 := by
        have hgen : ∀ (xs : List (Fin E)), xs.Nodup → (xs.filter (fun e => e == e0)).length = if e0 ∈ xs then 1 else 0 := by
          intro xs hnd
          induction xs with
          | nil => simp
          | cons a tl ih =>
            rw [List.nodup_cons] at hnd
            by_cases ha : a = e0
            · subst ha
              have h0 : (tl.filter (fun e => e == a)).length = 0 := by
                rw [ih hnd.2]; simp [hnd.1]
              simp [h0]
            · simp [beq_false_of_ne ha, ih hnd.2, Ne.symm ha]
        simpa [List.mem_finRange] using hgen (List.finRange E) (List.nodup_finRange E)
      omega
    -- Every hyperpath P of length ≤ d0 in E_star starting at v0 cannot use e0!
    -- Wait: if P has length ≤ d0 and uses e0, then the prefix before e0 has length < d0 and reaches a vertex of e0,
    -- contradicting minimality of d0!
    have hno_e0 : ∀ (v : Fin n) (P : List (Fin E)), P.length ≤ d0 → IsHyperpath H E_star v0 v P → e0 ∉ P := by
      intro v P hPlen hP hmem
      obtain ⟨P1, P2, rfl⟩ := List.append_of_mem hmem
      obtain ⟨mid, hP1, hP2⟩ := isHyperpath_split hP
      have hmid_e0 : mid ∈ H.verts e0 := by
        cases P2 with
        | nil => exact hP2.2.1
        | cons _ _ => exact hP2.2.1
      have hlt : P1.length < d0 := by simp at hPlen; omega
      have hge := hd0_min P1.length ⟨mid, hmid_e0, P1, rfl, hP1⟩
      omega
    have hpath_to_E' : ∀ (v : Fin n) (P : List (Fin E)), P.length ≤ d0 → IsHyperpath H E_star v0 v P →
        IsHyperpath H E' v0 v P := by
      intro v P hPlen hP
      have hnot := hno_e0 v P hPlen hP
      have hsub : ∀ (a b : Fin n) (Q : List (Fin E)), IsHyperpath H E_star a b Q → e0 ∉ Q → IsHyperpath H E' a b Q := by
        intro a b Q hQ hne0
        induction Q generalizing a with
        | nil => exact hQ
        | cons e rest ihQ =>
          have hnee : e ≠ e0 := fun h => hne0 (by simp [h])
          have hE'e : E' e = true := by
            have hEe : E_star e = true := isHyperpath_all_F hQ e (by simp)
            simp [E', hEe, beq_false_of_ne hnee]
          cases rest with
          | nil => exact ⟨hE'e, hQ.2.1, hQ.2.2⟩
          | cons e2 rest2 =>
            obtain ⟨_, ha, mid, hmid, hr⟩ := hQ
            exact ⟨hE'e, ha, mid, hmid, ihQ mid hr (fun hm => hne0 (by simp [hm]))⟩
      exact hsub v0 v P hP hnot
    -- Hence E' is STILL connected to v0!
    have hconn' : ∀ e, E' e = true → ∃ v ∈ H.verts e, HReach H E' v0 v := by
      intro e he
      have heS : E_star e = true := (Bool.and_eq_true _ _ |>.mp he).1
      obtain ⟨de, hde_le, v, hve, Pe, hPe_len, hPe_path⟩ := hmax_all e (by simp [es, List.mem_finRange, heS])
      exact ⟨v, hve, isHyperpath_hReach (hpath_to_E' v Pe (by omega) hPe_path)⟩
    -- Apply IH to E'!
    obtain ⟨W', hW'_walk, hW'_len, hW'_img⟩ := ih E' hlen' hconn'
    -- Also P0 reaches u0 ∈ H.verts e0 in E'!
    have hP0_E' : IsHyperpath H E' v0 u0 P0 := hpath_to_E' u0 P0 (by omega) hP0_path
    cases P0 with
    | nil =>
      -- u0 = v0! Just prepend `(e0, v0) :: (e0, v0)` to W'!
      simp only [IsHyperpath] at hP0_E'
      subst hP0_E'
      refine ⟨(e0, v0) :: (e0, v0) :: W', ⟨hu0_e0, hu0_e0, hu0_e0, hu0_e0, hW'_walk⟩, by simp [hW'_len]; omega, ?_⟩
      intro e
      simp only [List.map_cons, List.mem_cons, hW'_img]
      by_cases he : e = e0
      · subst he; simp [he0_E]
      · simp [E', he, beq_false_of_ne he]
    | cons e_hd e_tl =>
      -- Last edge e1 of P0 is in E' (hence in W'.map Prod.fst) and contains u0!
      have hlast : ∀ (x : Fin n) (Q : List (Fin E)), Q ≠ [] → IsHyperpath H E' x u0 Q →
          ∃ e1 ∈ Q, E' e1 = true ∧ u0 ∈ H.verts e1 := by
        intro x Q hneQ hQ
        induction Q generalizing x with
        | nil => exact False.elim (hneQ rfl)
        | cons hd tl ihQ =>
          cases tl with
          | nil => exact ⟨hd, by simp, hQ.1, hQ.2.2⟩
          | cons hd2 tl2 =>
            obtain ⟨_, _, mid, _, hr⟩ := hQ
            obtain ⟨e1, he1, hE'1, hu01⟩ := ihQ mid (by simp) hr
            exact ⟨e1, by simp [he1], hE'1, hu01⟩
      obtain ⟨e1, _, hE'1, hu0_e1⟩ := hlast v0 (e_hd :: e_tl) (by simp) hP0_E'
      have he1_W' : e1 ∈ W'.map Prod.fst := (hW'_img e1).mpr hE'1
      obtain ⟨W, hW_walk, hW_len, hW_img⟩ := splice_edge_into_walk H hW'_walk e1 e0 u0 he1_W' hu0_e1 hu0_e0
      refine ⟨W, hW_walk, by omega, ?_⟩
      intro e
      rw [hW_img, hW'_img]
      by_cases he : e = e0
      · subst he; simp [he0_E]
      · simp [E', he, beq_false_of_ne he]

/-! ### Generic Hypergraph Linear Effective Distance Theorem (Peierls Union Bound) -/

/-- Sublists of `xs` of exact length `k`. -/
def sublistsOfLen {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: t, k + 1 => (sublistsOfLen t k).map (a :: ·) ++ sublistsOfLen t (k + 1)

theorem sublistsOfLen_length_le_pow2 {α : Type} (xs : List α) (k : Nat) :
    (sublistsOfLen xs k).length ≤ 2 ^ xs.length := by
  induction xs generalizing k with
  | nil => cases k <;> simp [sublistsOfLen]
  | cons a t ih =>
    cases k with
    | zero =>
      simp only [sublistsOfLen, List.length_cons]
      exact Nat.one_le_pow _ _ (by omega)
    | succ k' =>
      simp only [sublistsOfLen, List.length_append, List.length_map, List.length_cons, Nat.pow_succ]
      have h1 := ih k'
      have h2 := ih (k' + 1)
      omega

theorem mem_sublistsOfLen_of_subset {α : Type} [DecidableEq α] (xs : List α) (P : α → Bool)
    (k : Nat) (hle : k ≤ (xs.filter P).length) :
    ∃ R ∈ sublistsOfLen xs k, R.length = k ∧ (∀ x ∈ R, P x = true) ∧ (xs.Nodup → R.Nodup) := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => exact ⟨[], by simp [sublistsOfLen], rfl, fun _ h => False.elim (List.not_mem_nil h), fun _ => List.nodup_nil⟩
    | succ k' => simp at hle
  | cons a t ih =>
    cases k with
    | zero => exact ⟨[], by simp [sublistsOfLen], rfl, fun _ h => False.elim (List.not_mem_nil h), fun _ => List.nodup_nil⟩
    | succ k' =>
      cases hPa : P a
      · simp [hPa] at hle
        obtain ⟨R, hRmem, hRlen, hRP, hRnd⟩ := ih (k' + 1) hle
        refine ⟨R, by simp [sublistsOfLen, hRmem], hRlen, hRP, fun hnd => hRnd (List.nodup_cons.mp hnd).2⟩
      · simp [hPa] at hle
        obtain ⟨R, hRmem, hRlen, hRP, hRnd⟩ := ih k' (by omega)
        refine ⟨a :: R, by simp [sublistsOfLen, hRmem], by simp [hRlen], ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | ht
          · exact hPa
          · exact hRP x ht
        · intro hnd
          rw [List.nodup_cons] at hnd ⊢
          refine ⟨fun haR => hnd.1 ?_, hRnd hnd.2⟩
          -- every element of R ∈ sublistsOfLen t k' is in t
          have hsub : ∀ (ys : List α) (m : Nat) (S : List α), S ∈ sublistsOfLen ys m → ∀ z ∈ S, z ∈ ys := by
            intro ys m S hS
            induction ys generalizing m S with
            | nil => cases m <;> simp [sublistsOfLen] at hS; subst hS; intro _ h; cases h
            | cons b bt ihb =>
              cases m with
              | zero => simp [sublistsOfLen] at hS; subst hS; intro _ h; cases h
              | succ m' =>
                simp only [sublistsOfLen, List.mem_append, List.mem_map] at hS
                rcases hS with ⟨S', hS', rfl⟩ | hS'
                · intro z hz
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · simp
                  · exact List.mem_cons_of_mem b (ihb m' S' hS' z hz')
                · intro z hz
                  exact List.mem_cons_of_mem b (ihb (m' + 1) S hS' z hz)
          exact hsub t k' R hRmem a haR

/-- Uniform threshold constant `p0_huf R Δ w K M A_coeff` for hypergraph UF.
    Here `D_den = 4 * w + 1`, `B0 = 2 * (Δ * w)^2 * M`, and
    `p0 = (A_coeff * (2 * D_den * K) * 2^(4 * D_den * K) * B0^(D_den * K))^{-1}`. -/
def hufC0 (Δ w K M A_coeff : Nat) : Nat :=
  let D_den := 4 * w + 1
  let B0 := 2 * (Δ * w) ^ 2 * M
  A_coeff * (2 * D_den * K) * 2 ^ (4 * D_den * K) * B0 ^ (D_den * K)

def hufP0 (R : Type) [F : LinearOrderedField R] (Δ w K M A_coeff : Nat) : R :=
  F.inv (natCast (R := R) (hufC0 Δ w K M A_coeff))

theorem hufC0_pos {Δ w K M A_coeff : Nat} (hΔ : 0 < Δ) (hw : 0 < w) (hK : 0 < K) (hM : 0 < M) (hA : 0 < A_coeff) :
    0 < hufC0 Δ w K M A_coeff := by
  unfold hufC0
  have h1 : 0 < 2 * (4 * w + 1) * K := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hK
  have h2 : 0 < 2 ^ (4 * (4 * w + 1) * K) := Nat.pow_pos (by omega)
  have hB : 0 < 2 * (Δ * w) ^ 2 * M :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.mul_pos hΔ hw))) hM
  have h3 : 0 < (2 * (Δ * w) ^ 2 * M) ^ ((4 * w + 1) * K) := Nat.pow_pos hB
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA h1) h2) h3

theorem hufP0_pos {R : Type} [F : LinearOrderedField R] {Δ w K M A_coeff : Nat}
    (hΔ : 0 < Δ) (hw : 0 < w) (hK : 0 < K) (hM : 0 < M) (hA : 0 < A_coeff) :
    F.lt F.zero (hufP0 R Δ w K M A_coeff) :=
  inv_pos (natCast_pos (hufC0_pos hΔ hw hK hM hA))

/-- **Generic Hypergraph Linear Effective Distance Theorem**:
    For ANY finite hypergraph `H = (V, E)` of max degree `≤ Δ` and max hyperedge size `≤ w`
    (NO R³ locality assumed!), ANY circuit fault map `(K, M)`, ANY local stochastic noise `μ` with
    parameter `p ∈ [0, p0)`, and ANY logical failure event `logFail` implying a hyperpath in `M ∪ N`
    from an anchor `v0 ∈ anchor` to a vertex `b` at distance `≥ d_min` (with `|anchor| ≤ A_coeff * 2^(2 * d_min)`),
    we have `P[logFail] ≤ (p / p0)^⌈d_min / ((4 w + 1) K)⌉`! -/
theorem huf_linear_effective_distance {R Ω : Type} [F : LinearOrderedField R]
    {n E L_loc : Nat} (H : FinHypergraph n E) (B : Fin n → Bool)
    (Δ : Nat) (hΔ_pos : 0 < Δ) (hdeg : ∀ v, H.degree v ≤ Δ)
    (cm : CircuitFaultMap L_loc E)
    (μ : FinProb Ω R) (locFault : Ω → Fin L_loc → Bool) (errEdge : Ω → Fin E → Bool)
    (hsub : ∀ ω ∈ μ.support, ∀ e, errEdge ω e = true → inducedEdge cm (locFault ω) e = true)
    (p : R) (hp0 : F.le F.zero p)
    (A_coeff : Nat) (hA_pos : 0 < A_coeff)
    (hp_lt : F.lt p (hufP0 R Δ H.w cm.K cm.M A_coeff))
    (hloc : ∀ S : List (Fin L_loc), S.Nodup →
      F.le (prob μ (fun ω => ∀ ℓ ∈ S, locFault ω ℓ = true)) (fPow p S.length))
    (anchor : List (Fin n)) (d_min : Nat) (hd_pos : 1 ≤ d_min)
    (hanchor_card : anchor.length ≤ A_coeff * 2 ^ (2 * d_min))
    (logFail : Ω → Prop) [DecidablePred logFail]
    (hlog : ∀ ω ∈ μ.support, logFail ω →
      ∃ v0 ∈ anchor, ∃ b : Fin n, ∃ M_sol : Fin E → Bool,
        (∀ e, M_sol e = true → ∃ r : Fin n, H.containedIn (hufC H B (syndrome H B (errEdge ω)) (2 * E) r) e = true) ∧
        HReach H (fun e => M_sol e || errEdge ω e) v0 b ∧
        ∀ E_star : Fin E → Bool, HReach H E_star v0 b → d_min ≤ ((List.finRange E).filter E_star).length) :
    F.le (prob μ logFail)
         (fPow (fDiv p (hufP0 R Δ H.w cm.K cm.M A_coeff))
               ((d_min + (4 * H.w + 1) * cm.K - 1) / ((4 * H.w + 1) * cm.K))) := by
  let D_den := 4 * H.w + 1
  let DK := D_den * cm.K
  let B0 := 2 * (Δ * H.w) ^ 2 * cm.M
  let C0 := hufC0 Δ H.w cm.K cm.M A_coeff
  let p0 := hufP0 R Δ H.w cm.K cm.M A_coeff
  let q0 := (d_min + DK - 1) / DK
  have hDK_pos : 0 < DK := Nat.mul_pos (by omega) cm.K_pos
  have hq0_pos : 1 ≤ q0 := by
    have : DK ≤ d_min + DK - 1 := by omega
    exact Nat.div_pos this hDK_pos
  have hC0_pos : 0 < C0 := hufC0_pos hΔ_pos H.w_pos cm.K_pos cm.M_pos hA_pos
  have hp0_pos : F.lt F.zero p0 := hufP0_pos hΔ_pos H.w_pos cm.K_pos cm.M_pos hA_pos
  have hp_le_1 : F.le p F.one := by
    have hC0_ge1 : 1 ≤ C0 := hC0_pos
    have h1_le_C0 : F.le F.one (natCast (R := R) C0) := by
      have := natCast_le_natCast (R := R) hC0_ge1
      simpa [natCast, F.zero_add] using this
    have hp0_le1 : F.le p0 F.one := by
      have hmul := mul_le_mul_of_nonneg_left h1_le_C0 (le_of_lt hp0_pos)
      rw [mul_one, F.mul_comm p0] at hmul
      change F.le p0 (F.mul (natCast C0) (F.inv (natCast C0))) at hmul
      rw [F.mul_inv_cancel _ (ne_of_lt (natCast_pos hC0_pos)).symm] at hmul
      exact hmul
    exact F.le_trans _ _ _ (le_of_lt hp_lt) hp0_le1
  -- Every logFail ω is witnessed by (v0 ∈ anchor, L ∈ [d_min..E], W ∈ tannerWalks v0 (2L), R ∈ sublistsOfLen (dedupFin(W.map fst)) ⌈L/D_den⌉)!
  let Ls := (List.range (E + 1)).filter (fun L => decide (d_min ≤ L))
  let reqErr (L : Nat) : Nat := (L + D_den - 1) / D_den
  let edgeList (W : List (Fin E × Fin n)) : List (Fin E) := dedupFin (W.map Prod.fst)
  let eventFor (v0 : Fin n) (L : Nat) (ω : Ω) : Prop :=
    ∃ W ∈ (tannerWalks H v0 (2 * L)).filter (fun W => decide ((edgeList W).length ≤ L)),
      ∃ R ∈ sublistsOfLen (edgeList W) (reqErr L),
        R.Nodup ∧ R.length = reqErr L ∧ ∀ e ∈ R, inducedEdge cm (locFault ω) e = true
  letI : ∀ v0 L, DecidablePred (eventFor v0 L) := fun v0 L _ => Classical.propDecidable _
  have hcover : ∀ ω ∈ μ.support, logFail ω → ∃ v0 ∈ anchor, ∃ L ∈ Ls, eventFor v0 L ω := by
    intro ω hω hfail
    obtain ⟨v0, hv0, b, M_sol, hM_loc, hreach, hdist⟩ := hlog ω hω hfail
    obtain ⟨E_star, hE_reach, hE_conn, hE_dense⟩ :=
      corollary4_multi_cluster H B (errEdge ω) M_sol (2 * E) hM_loc v0 b hreach
    let L := ((List.finRange E).filter E_star).length
    have hL_ge : d_min ≤ L := hdist E_star hE_reach
    have hL_le : L ≤ E := by
      have h1 := List.length_filter_le E_star (List.finRange E)
      rw [List.length_finRange] at h1; exact h1
    obtain ⟨W, hW_walk, hW_len, hW_img⟩ := tanner_euler_tour_exists H v0 L E_star rfl hE_conn
    have hW_mem : W ∈ tannerWalks H v0 (2 * L) := by
      rw [← hW_len]; exact isTannerWalk_mem_tannerWalks H hW_walk
    have hW_edgelen : (edgeList W).length ≤ L := by
      exact length_subset_le (edgeList W) ((List.finRange E).filter E_star) (nodup_dedupFin _) (fun e he => by
        simp only [edgeList, mem_dedupFin, hW_img] at he
        simp [List.mem_finRange, he])
    have hW_fmem : W ∈ (tannerWalks H v0 (2 * L)).filter (fun W => decide ((edgeList W).length ≤ L)) :=
      List.mem_filter.mpr ⟨hW_mem, decide_eq_true hW_edgelen⟩
    have hfilt_eq : ((edgeList W).filter (errEdge ω)).length =
        ((List.finRange E).filter (fun e => E_star e && errEdge ω e)).length := by
      have hsub1 : ∀ e ∈ (edgeList W).filter (errEdge ω), e ∈ (List.finRange E).filter (fun e => E_star e && errEdge ω e) := by
        intro e he
        simp only [List.mem_filter, edgeList, mem_dedupFin, hW_img] at he
        simp [List.mem_finRange, he.1, he.2]
      have hsub2 : ∀ e ∈ (List.finRange E).filter (fun e => E_star e && errEdge ω e), e ∈ (edgeList W).filter (errEdge ω) := by
        intro e he
        simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at he
        simp [edgeList, mem_dedupFin, hW_img, he.1, he.2]
      exact Nat.le_antisymm
        (length_subset_le _ _ ((nodup_dedupFin _).filter _) hsub1)
        (length_subset_le _ _ ((List.nodup_finRange E).filter _) hsub2)
    have hreq_le : reqErr L ≤ ((edgeList W).filter (errEdge ω)).length := by
      rw [hfilt_eq]
      have hDpos : 0 < D_den := by omega
      have hlt : reqErr L < ((List.finRange E).filter (fun e => E_star e && errEdge ω e)).length + 1 := by
        unfold reqErr
        rw [Nat.div_lt_iff_lt_mul hDpos, Nat.succ_mul]
        change L + D_den - 1 < ((List.finRange E).filter (fun e => E_star e && errEdge ω e)).length * D_den + D_den
        have : L ≤ D_den * ((List.finRange E).filter (fun e => E_star e && errEdge ω e)).length := hE_dense
        rw [Nat.mul_comm] at this; omega
      omega
    obtain ⟨R, hR_mem, hR_len, hR_err, hR_nd⟩ := mem_sublistsOfLen_of_subset (edgeList W) (errEdge ω) (reqErr L) hreq_le
    refine ⟨v0, hv0, L, by simp [Ls, List.mem_range, hL_ge]; omega, W, hW_fmem, R, hR_mem, hR_nd (nodup_dedupFin _), hR_len,
      fun e he => hsub ω hω e (hR_err e he)⟩
  -- Bound prob μ (eventFor v0 L) ≤ B0^L * p^(⌈L / DK⌉)
  have hevent_bound : ∀ v0 L,
      F.le (prob μ (eventFor v0 L))
           (F.mul (fPow (natCast B0) L) (fPow p ((L + DK - 1) / DK))) := by
    intro v0 L
    have hunion1 := prob_union_bound μ ((tannerWalks H v0 (2 * L)).filter (fun W => decide ((edgeList W).length ≤ L))) (eventFor v0 L)
      (fun W ω => ∃ R ∈ sublistsOfLen (edgeList W) (reqErr L),
        R.Nodup ∧ R.length = reqErr L ∧ ∀ e ∈ R, inducedEdge cm (locFault ω) e = true)
      (fun ω _ h => h)
    refine F.le_trans _ _ _ hunion1 ?_
    have hperW : ∀ W ∈ (tannerWalks H v0 (2 * L)).filter (fun W => decide ((edgeList W).length ≤ L)),
        F.le (prob μ (fun ω => ∃ R ∈ sublistsOfLen (edgeList W) (reqErr L),
              R.Nodup ∧ R.length = reqErr L ∧ ∀ e ∈ R, inducedEdge cm (locFault ω) e = true))
             (F.mul (fPow (natCast (2 * cm.M)) L) (fPow p ((L + DK - 1) / DK))) := by
      intro W hW_fmem
      have hW_edgelen : (edgeList W).length ≤ L := decide_eq_true_eq.mp (List.mem_filter.mp hW_fmem).2
      have hunion2 := prob_union_bound μ (sublistsOfLen (edgeList W) (reqErr L)) _
        (fun R ω => R.Nodup ∧ R.length = reqErr L ∧ ∀ e ∈ R, inducedEdge cm (locFault ω) e = true)
        (fun ω _ h => h)
      refine F.le_trans _ _ _ hunion2 ?_
      have hperR : ∀ R_set ∈ sublistsOfLen (edgeList W) (reqErr L),
          F.le (prob μ (fun ω => R_set.Nodup ∧ R_set.length = reqErr L ∧ ∀ e ∈ R_set, inducedEdge cm (locFault ω) e = true))
               (F.mul (fPow (natCast cm.M) L) (fPow p ((L + DK - 1) / DK))) := by
        intro R_set _
        by_cases hcond : R_set.Nodup ∧ R_set.length = reqErr L
        · have hmono := prob_mono μ (fun ω => R_set.Nodup ∧ R_set.length = reqErr L ∧ ∀ e ∈ R_set, inducedEdge cm (locFault ω) e = true)
            (fun ω => ∀ e ∈ R_set, inducedEdge cm (locFault ω) e = true) (fun ω _ h => h.2.2)
          have hls := circuit_to_hypergraph_local_stochastic cm μ locFault p hp0 hp_le_1 hloc R_set hcond.1
          refine F.le_trans _ _ _ (F.le_trans _ _ _ hmono hls) ?_
          rw [hcond.2]
          have hreq_le_L : reqErr L ≤ L := by
            unfold reqErr
            have hlt : (L + D_den - 1) / D_den < L + 1 := by
              rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
              have : L ≤ L * D_den := Nat.le_mul_of_pos_right L (by omega)
              omega
            omega
          have hM_ge1 : F.le F.one (natCast (R := R) cm.M) := by
            have := natCast_le_natCast (R := R) cm.M_pos
            simpa [natCast, F.zero_add] using this
          have hM_mono : F.le (fPow (natCast cm.M) (reqErr L)) (fPow (natCast cm.M) L) := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hreq_le_L
            have h1k : F.le F.one (fPow (natCast (R := R) cm.M) k) := by
              have h := fPow_le_fPow_of_le_left (le_of_lt F.zero_lt_one) hM_ge1 k
              have h1 : ∀ j : Nat, fPow (F.one : R) j = F.one := by
                intro j; induction j with | zero => rfl | succ j' ih => rw [fPow, ih, mul_one]
              rwa [h1 k] at h
            have h2 := mul_le_mul_of_nonneg_left h1k (fPow_nonneg (natCast_nonneg cm.M) (reqErr L))
            rw [mul_one, ← fPow_add, ← hk] at h2
            exact h2
          have hceil_ge : (L + DK - 1) / DK ≤ (reqErr L + cm.K - 1) / cm.K := by
            have hDpos : 0 < D_den := by omega
            have hKpos := cm.K_pos
            have h1 : L ≤ reqErr L * D_den := by
              unfold reqErr
              have hlt := Nat.lt_mul_div_succ (L + D_den - 1) hDpos
              rw [Nat.mul_comm, Nat.succ_mul] at hlt; omega
            have h2 : reqErr L ≤ ((reqErr L + cm.K - 1) / cm.K) * cm.K := by
              have hlt := Nat.lt_mul_div_succ (reqErr L + cm.K - 1) hKpos
              rw [Nat.mul_comm, Nat.succ_mul] at hlt; omega
            have h3 : L ≤ ((reqErr L + cm.K - 1) / cm.K) * DK := by
              calc L ≤ reqErr L * D_den := h1
                _ ≤ (((reqErr L + cm.K - 1) / cm.K) * cm.K) * D_den := Nat.mul_le_mul_right D_den h2
                _ = ((reqErr L + cm.K - 1) / cm.K) * DK := by rw [Nat.mul_assoc, Nat.mul_comm cm.K D_den]
            have hlt : (L + DK - 1) / DK < (reqErr L + cm.K - 1) / cm.K + 1 := by
              rw [Nat.div_lt_iff_lt_mul hDK_pos, Nat.succ_mul]
              omega
            omega
          have hp_mono := fPow_le_fPow_of_le_one hp0 hp_le_1 hceil_ge
          exact mul_le_mul hM_mono hp_mono (fPow_nonneg hp0 _) (fPow_nonneg (natCast_nonneg cm.M) L)
        · have hzero : prob μ (fun ω => R_set.Nodup ∧ R_set.length = reqErr L ∧ ∀ e ∈ R_set, inducedEdge cm (locFault ω) e = true) = F.zero := by
            unfold prob
            have hcongr : sumList μ.support (fun ω => if R_set.Nodup ∧ R_set.length = reqErr L ∧ ∀ e ∈ R_set, inducedEdge cm (locFault ω) e = true then μ.weight ω else F.zero) =
                sumList μ.support (fun _ => F.zero) := by
              congr 1; funext ω
              have hf : ¬ (R_set.Nodup ∧ R_set.length = reqErr L ∧ ∀ e ∈ R_set, inducedEdge cm (locFault ω) e = true) :=
                fun h => hcond ⟨h.1, h.2.1⟩
              rw [ite_eq_right hf]
            rw [hcongr, sumList_const, mul_zero]
          rw [hzero]
          exact F.mul_nonneg _ _ (fPow_nonneg (natCast_nonneg cm.M) L) (fPow_nonneg hp0 _)
      have hsumR := sumList_le_const (sublistsOfLen (edgeList W) (reqErr L)) _ _ hperR
      refine F.le_trans _ _ _ hsumR ?_
      have hsub_len : (sublistsOfLen (edgeList W) (reqErr L)).length ≤ 2 ^ L :=
        Nat.le_trans (sublistsOfLen_length_le_pow2 (edgeList W) (reqErr L)) (Nat.pow_le_pow_right (by omega) hW_edgelen)
      have h2L : F.le (natCast (R := R) (sublistsOfLen (edgeList W) (reqErr L)).length) (fPow (natCast 2) L) := by
        rw [← natCast_pow]; exact natCast_le_natCast hsub_len
      have hmul1 := mul_le_mul_of_nonneg_right h2L (F.mul_nonneg _ _ (fPow_nonneg (natCast_nonneg cm.M) L) (fPow_nonneg hp0 ((L + DK - 1) / DK)))
      have heq1 : F.mul (fPow (natCast (R := R) 2) L) (F.mul (fPow (natCast cm.M) L) (fPow p ((L + DK - 1) / DK))) =
          F.mul (fPow (natCast (2 * cm.M)) L) (fPow p ((L + DK - 1) / DK)) := by
        rw [← F.mul_assoc, ← fPow_mul_base, ← natCast_mul]
      rwa [heq1] at hmul1
    have hsumW := sumList_le_const ((tannerWalks H v0 (2 * L)).filter (fun W => decide ((edgeList W).length ≤ L))) _ _ hperW
    refine F.le_trans _ _ _ hsumW ?_
    have hW_len_le : ((tannerWalks H v0 (2 * L)).filter (fun W => decide ((edgeList W).length ≤ L))).length ≤ ((Δ * H.w) ^ 2) ^ L := by
      have h1 := List.length_filter_le (fun W => decide ((edgeList W).length ≤ L)) (tannerWalks H v0 (2 * L))
      have h2 := tannerWalks_length_le H Δ hdeg v0 (2 * L)
      rw [Nat.pow_mul] at h2
      exact Nat.le_trans h1 h2
    have hDW : F.le (natCast (R := R) ((tannerWalks H v0 (2 * L)).filter (fun W => decide ((edgeList W).length ≤ L))).length)
        (fPow (natCast ((Δ * H.w) ^ 2)) L) := by
      rw [← natCast_pow]; exact natCast_le_natCast hW_len_le
    have hmul2 := mul_le_mul_of_nonneg_right hDW (F.mul_nonneg _ _ (fPow_nonneg (natCast_nonneg (2 * cm.M)) L) (fPow_nonneg hp0 ((L + DK - 1) / DK)))
    have heq2 : F.mul (fPow (natCast (R := R) ((Δ * H.w) ^ 2)) L) (F.mul (fPow (natCast (2 * cm.M)) L) (fPow p ((L + DK - 1) / DK))) =
        F.mul (fPow (natCast B0) L) (fPow p ((L + DK - 1) / DK)) := by
      rw [← F.mul_assoc, ← fPow_mul_base, ← natCast_mul]
      have hB0eq : (Δ * H.w) ^ 2 * (2 * cm.M) = B0 := by
        simp only [B0]
        rw [Nat.mul_left_comm ((Δ * H.w) ^ 2) 2 cm.M, Nat.mul_assoc]
      rw [hB0eq]
    rwa [heq2] at hmul2
  -- Union bound over anchor, then over Ls (avoids DecidablePred mismatch on flattened pairs!)
  have hunion_anchor := prob_union_bound μ anchor logFail (fun v0 ω => ∃ L ∈ Ls, eventFor v0 L ω) hcover
  refine F.le_trans _ _ _ hunion_anchor ?_
  have hsum_anchor_le : F.le (sumList anchor (fun v0 => prob μ (fun ω => ∃ L ∈ Ls, eventFor v0 L ω)))
      (sumList anchor (fun v0 => sumList Ls (fun L => prob μ (eventFor v0 L)))) := by
    apply sumList_le_sumList
    intro v0 _
    exact F.le_trans _ _ _
      (prob_union_bound μ Ls (fun ω => ∃ L ∈ Ls, eventFor v0 L ω) (fun L => eventFor v0 L) (fun _ _ h => h))
      (sumList_le_sumList Ls _ _ (fun _ _ => prob_mono μ _ _ (fun _ _ h => h)))
  refine F.le_trans _ _ _ hsum_anchor_le ?_
  -- Group L ∈ Ls by q = (L + DK - 1) / DK ∈ [q0 .. q0 + numQ - 1]!
  let qMax := (E + DK - 1) / DK
  let numQ := qMax + 1 - q0
  let r_geom : R := F.mul (fPow (natCast B0) DK) p
  have hr_nonneg : F.le F.zero r_geom := F.mul_nonneg _ _ (fPow_nonneg (natCast_nonneg B0) DK) hp0
  -- Bound sum_{L ∈ Ls} prob(eventFor v0 L) ≤ DK * sum_{j < numQ} r_geom^(q0 + j)
  have hsumL_bound : ∀ v0 : Fin n,
      F.le (sumList Ls (fun L => prob μ (eventFor v0 L)))
           (F.mul (natCast DK) (sumList (List.range numQ) (fun j => fPow r_geom (q0 + j)))) := by
    intro v0
    have h1 : F.le (sumList Ls (fun L => prob μ (eventFor v0 L)))
        (sumList Ls (fun L => fPow r_geom ((L + DK - 1) / DK))) := by
      apply sumList_le_sumList
      intro L _
      refine F.le_trans _ _ _ (hevent_bound v0 L) ?_
      have hL_le_qDK : L ≤ ((L + DK - 1) / DK) * DK := by
        have hlt := Nat.lt_mul_div_succ (L + DK - 1) hDK_pos
        rw [Nat.mul_comm, Nat.succ_mul] at hlt; omega
      have hB0_ge1 : F.le F.one (natCast (R := R) B0) := by
        have hBpos : 1 ≤ B0 := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.mul_pos hΔ_pos H.w_pos))) cm.M_pos
        simpa [natCast, F.zero_add] using natCast_le_natCast (R := R) hBpos
      have hB0_mono : F.le (fPow (natCast B0) L) (fPow (natCast B0) (((L + DK - 1) / DK) * DK)) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hL_le_qDK
        rw [hk, fPow_add]
        have h1k : F.le F.one (fPow (natCast (R := R) B0) k) := by
          have h := fPow_le_fPow_of_le_left (le_of_lt F.zero_lt_one) hB0_ge1 k
          have h1 : ∀ j : Nat, fPow (F.one : R) j = F.one := by
            intro j; induction j with | zero => rfl | succ j' ih => rw [fPow, ih, mul_one]
          rwa [h1 k] at h
        have := mul_le_mul_of_nonneg_left h1k (fPow_nonneg (natCast_nonneg B0) L)
        rwa [mul_one] at this
      have hrew : fPow r_geom ((L + DK - 1) / DK) =
          F.mul (fPow (natCast B0) (((L + DK - 1) / DK) * DK)) (fPow p ((L + DK - 1) / DK)) := by
        simp only [r_geom, fPow_mul_base, fPow_pow, Nat.mul_comm DK]
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hB0_mono (fPow_nonneg hp0 _)
    refine F.le_trans _ _ _ h1 ?_
    -- Partition Ls by j = (L + DK - 1) / DK - q0 < numQ; each fiber has size ≤ DK!
    have hpart : F.le (sumList Ls (fun L => fPow r_geom ((L + DK - 1) / DK)))
        (sumList (List.range numQ) (fun j => sumList (Ls.filter (fun L => decide ((L + DK - 1) / DK = q0 + j)))
          (fun L => fPow r_geom ((L + DK - 1) / DK)))) := by
      have hgen : ∀ (xs : List Nat), (∀ L ∈ xs, q0 ≤ (L + DK - 1) / DK ∧ (L + DK - 1) / DK < q0 + numQ) →
          F.le (sumList xs (fun L => fPow r_geom ((L + DK - 1) / DK)))
               (sumList (List.range numQ) (fun j => sumList (xs.filter (fun L => decide ((L + DK - 1) / DK = q0 + j)))
                 (fun L => fPow r_geom ((L + DK - 1) / DK)))) := by
        intro xs hxs
        induction xs with
        | nil =>
          rw [sumList_nil]
          exact sumList_nonneg _ _ (fun _ _ => by rw [List.filter_nil, sumList_nil]; exact F.le_refl _)
        | cons a tl ih =>
          rw [sumList_cons]
          have ha := hxs a (by simp)
          have htl := ih (fun L hL => hxs L (by simp [hL]))
          let ja := (a + DK - 1) / DK - q0
          have hja_mem : ja ∈ List.range numQ := List.mem_range.mpr (by omega)
          have hja_eq : (a + DK - 1) / DK = q0 + ja := by omega
          have hsplit_rhs : ∀ (js : List Nat), js.Nodup →
              sumList js (fun j => sumList ((a :: tl).filter (fun L => decide ((L + DK - 1) / DK = q0 + j)))
                (fun L => fPow r_geom ((L + DK - 1) / DK))) =
              F.add (if ja ∈ js then fPow r_geom ((a + DK - 1) / DK) else F.zero)
                (sumList js (fun j => sumList (tl.filter (fun L => decide ((L + DK - 1) / DK = q0 + j)))
                  (fun L => fPow r_geom ((L + DK - 1) / DK)))) := by
            intro js hnd
            induction js with
            | nil => simp [sumList_nil, F.zero_add]
            | cons j0 jt ihj =>
              rw [List.nodup_cons] at hnd
              rw [sumList_cons, sumList_cons, ihj hnd.2]
              by_cases hj0 : j0 = ja
              · subst hj0
                simp only [List.filter_cons, hja_eq, decide_true, sumList_cons, List.mem_cons, true_or, ite_true, hnd.1, ite_false, F.zero_add, F.add_assoc]
              · have hne : (a + DK - 1) / DK ≠ q0 + j0 := by omega
                have hdec : decide ((a + DK - 1) / DK = q0 + j0) = false := decide_eq_false hne
                simp only [List.filter_cons, hdec, Bool.false_eq_true, ite_false, List.mem_cons, Ne.symm hj0, false_or]
                rw [← F.add_assoc, F.add_comm (sumList (tl.filter _) _), F.add_assoc]
          rw [hsplit_rhs (List.range numQ) List.nodup_range, ite_eq_left hja_mem]
          exact F.add_le_add_left _ _ _ htl
      apply hgen Ls
      intro L hL
      simp only [Ls, List.mem_filter, List.mem_range, decide_eq_true_eq] at hL
      refine ⟨Nat.div_le_div_right (by omega), ?_⟩
      have hle_max : (L + DK - 1) / DK ≤ qMax := Nat.div_le_div_right (by omega)
      omega
    refine F.le_trans _ _ _ hpart ?_
    rw [← sumList_mul_left]
    apply sumList_le_sumList
    intro j _
    have hfib : (Ls.filter (fun L => decide ((L + DK - 1) / DK = q0 + j))).length ≤ DK := by
      -- Every L in the fiber satisfies (q0 + j - 1) * DK < L ≤ (q0 + j) * DK, so L ∈ [lo .. lo + DK - 1]!
      let lo := (q0 + j - 1) * DK + 1
      have hsub_range : ∀ L ∈ Ls.filter (fun L => decide ((L + DK - 1) / DK = q0 + j)),
          L ∈ (List.range DK).map (fun d => lo + d) := by
        intro L hL
        simp only [List.mem_filter, decide_eq_true_eq] at hL
        have hqeq := hL.2
        have hlo : (q0 + j - 1) * DK < L := by
          apply Classical.byContradiction; intro hle
          have hdiv : (L + DK - 1) / DK ≤ q0 + j - 1 := by
            have hlt : (L + DK - 1) / DK < (q0 + j - 1) + 1 := by
              rw [Nat.div_lt_iff_lt_mul hDK_pos, Nat.succ_mul]; omega
            omega
          have hge1 : 1 ≤ q0 + j := by omega
          omega
        have hhi : L ≤ (q0 + j) * DK := by
          have hlt := Nat.lt_mul_div_succ (L + DK - 1) hDK_pos
          rw [hqeq, Nat.mul_comm, Nat.succ_mul] at hlt; omega
        rw [List.mem_map]
        refine ⟨L - lo, List.mem_range.mpr ?_, by omega⟩
        have hge1 : 1 ≤ q0 + j := by omega
        have hmul : (q0 + j) * DK = (q0 + j - 1) * DK + DK := by
          rw [← Nat.succ_mul]
          congr 1; omega
        omega
      have hnd_fib : (Ls.filter (fun L => decide ((L + DK - 1) / DK = q0 + j))).Nodup :=
        (List.nodup_range.filter _).filter _
      have hlen := length_subset_le _ _ hnd_fib hsub_range
      simpa using hlen
    have hconst := sumList_le_const (Ls.filter (fun L => decide ((L + DK - 1) / DK = q0 + j)))
      (fun L => fPow r_geom ((L + DK - 1) / DK)) (fPow r_geom (q0 + j))
      (fun L hL => by
        have hq := decide_eq_true_eq.mp (List.mem_filter.mp hL).2
        rw [hq]; exact F.le_refl _)
    exact F.le_trans _ _ _ hconst (mul_le_mul_of_nonneg_right (natCast_le_natCast hfib) (fPow_nonneg hr_nonneg _))
  -- Now relate r_geom to (p / p0) via r_geom = (A_coeff * 2 * DK * 2^(4 * DK))^{-1} * (p / p0) ≤ 2^(-4*DK) * (p / p0)!
  let S_fac := A_coeff * (2 * DK) * 2 ^ (4 * DK)
  have hC0_eq : C0 = S_fac * B0 ^ DK := by
    simp only [C0, hufC0, S_fac, DK, D_den, B0, Nat.mul_assoc]
  have hS_pos : 0 < S_fac := by
    have h1 : 0 < 2 * DK := by omega
    have h2 : 0 < 2 ^ (4 * DK) := Nat.pow_pos (by omega)
    exact Nat.mul_pos (Nat.mul_pos hA_pos h1) h2
  have hr_eq : F.mul (natCast S_fac) r_geom = fDiv p p0 := by
    unfold fDiv p0 hufP0 r_geom
    rw [inv_inv_cancel (natCast_pos hC0_pos), hC0_eq, ← F.mul_assoc, F.mul_comm p, ← natCast_pow, ← natCast_mul]
  have hr_half : F.le (F.mul (natCast 2) r_geom) F.one := by
    have h2_le_S : 2 ≤ S_fac := by
      have hA1 : 1 ≤ A_coeff := hA_pos
      have hDK2 : 2 ≤ 2 * DK := by omega
      have hPow1 : 1 ≤ 2 ^ (4 * DK) := Nat.one_le_pow _ _ (by omega)
      have h1 : 2 ≤ A_coeff * (2 * DK) := Nat.le_trans hDK2 (by simpa using Nat.mul_le_mul_right (2 * DK) hA1)
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hPow1)
    have hdiv_lt1 : F.le (fDiv p p0) F.one := by
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt hp_lt) (le_of_lt (inv_pos hp0_pos))
      rw [F.mul_inv_cancel p0 (ne_of_lt hp0_pos).symm] at hmul
      exact hmul
    have h1 := mul_le_mul_of_nonneg_right (natCast_le_natCast (R := R) h2_le_S) hr_nonneg
    rw [hr_eq] at h1
    exact F.le_trans _ _ _ h1 hdiv_lt1
  have hgeom := geom_series_bound hr_nonneg hr_half q0 numQ
  -- Combine anchor sum + DK + factor 2 from geom_series_bound:
  -- Total ≤ |anchor| * (2 * DK) * r_geom^q0 ≤ A_coeff * 2^(2 * d_min) * (2 * DK) * r_geom^q0 ≤ (S_fac * r_geom)^q0 = (p / p0)^q0!
  have hsum_anchor := sumList_le_const anchor (fun v0 => sumList Ls (fun L => prob μ (eventFor v0 L)))
    (F.mul (natCast (2 * DK)) (fPow r_geom q0)) (fun v0 _ => by
      refine F.le_trans _ _ _ (hsumL_bound v0) ?_
      have h2 := mul_le_mul_of_nonneg_left hgeom (natCast_nonneg DK)
      have hrew : F.mul (natCast (R := R) DK) (F.mul (natCast 2) (fPow r_geom q0)) =
          F.mul (natCast (2 * DK)) (fPow r_geom q0) := by
        rw [← F.mul_assoc, ← natCast_mul, Nat.mul_comm DK 2]
      rwa [hrew] at h2)
  refine F.le_trans _ _ _ hsum_anchor ?_
  rw [← F.mul_assoc, ← natCast_mul]
  -- Key Nat inequality: anchor.length * (2 * DK) ≤ S_fac ^ q0!
  have hcoeff_le : anchor.length * (2 * DK) ≤ S_fac ^ q0 := by
    have h2d_le : 2 ^ (2 * d_min) ≤ (2 ^ (4 * DK)) ^ q0 := by
      rw [← Nat.pow_mul]
      apply Nat.pow_le_pow_right (by omega)
      have hd_le : d_min ≤ q0 * DK := by
        change d_min ≤ ((d_min + DK - 1) / DK) * DK
        have hlt := Nat.lt_mul_div_succ (d_min + DK - 1) hDK_pos
        rw [Nat.mul_comm, Nat.succ_mul] at hlt; omega
      have h4 : 4 * DK * q0 = 4 * (q0 * DK) := by rw [Nat.mul_assoc, Nat.mul_comm DK q0]
      omega
    have hA_le : A_coeff * (2 * DK) ≤ (A_coeff * (2 * DK)) ^ q0 := by
      have hge1 : 1 ≤ A_coeff * (2 * DK) := Nat.mul_pos hA_pos (by omega)
      calc A_coeff * (2 * DK) = (A_coeff * (2 * DK)) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (A_coeff * (2 * DK)) ^ q0 := Nat.pow_le_pow_right hge1 hq0_pos
    calc anchor.length * (2 * DK)
        ≤ (A_coeff * 2 ^ (2 * d_min)) * (2 * DK) := Nat.mul_le_mul_right (2 * DK) hanchor_card
      _ = (A_coeff * (2 * DK)) * 2 ^ (2 * d_min) := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * d_min)), ← Nat.mul_assoc]
      _ ≤ (A_coeff * (2 * DK)) ^ q0 * (2 ^ (4 * DK)) ^ q0 := Nat.mul_le_mul hA_le h2d_le
      _ = S_fac ^ q0 := by rw [← Nat.mul_pow]
  have hcast_le : F.le (natCast (R := R) (anchor.length * (2 * DK))) (fPow (natCast S_fac) q0) := by
    rw [← natCast_pow]; exact natCast_le_natCast hcoeff_le
  have hfinal := mul_le_mul_of_nonneg_right hcast_le (fPow_nonneg hr_nonneg q0)
  rw [← fPow_mul_base, hr_eq] at hfinal
  exact hfinal

end HUFTransversalCNOT
