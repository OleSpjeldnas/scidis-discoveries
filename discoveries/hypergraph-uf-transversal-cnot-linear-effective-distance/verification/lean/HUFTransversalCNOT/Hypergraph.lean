import HUFTransversalCNOT.FieldProb

namespace HUFTransversalCNOT

/-- Parity (XOR) of a list of booleans. -/
def parityBool (xs : List Bool) : Bool :=
  xs.foldl xor false

theorem parityBool_nil : parityBool [] = false := rfl

theorem parityBool_foldl_shift (xs : List Bool) (init : Bool) :
    xs.foldl xor init = xor init (parityBool xs) := by
  induction xs generalizing init with
  | nil => simp [parityBool]
  | cons a t ih =>
    simp only [List.foldl, parityBool, Bool.false_xor]
    rw [ih (xor init a), ih a, Bool.xor_assoc]

theorem parityBool_cons (a : Bool) (t : List Bool) :
    parityBool (a :: t) = xor a (parityBool t) := by
  simp only [parityBool, List.foldl, Bool.false_xor]
  exact parityBool_foldl_shift t a

theorem parityBool_append (xs ys : List Bool) :
    parityBool (xs ++ ys) = xor (parityBool xs) (parityBool ys) := by
  induction xs with
  | nil => simp [parityBool]
  | cons a t ih =>
    rw [List.cons_append, parityBool_cons, parityBool_cons, ih, Bool.xor_assoc]

theorem parityBool_all_false (xs : List Bool) (h : ∀ x ∈ xs, x = false) :
    parityBool xs = false := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    rw [parityBool_cons, h a (by simp), Bool.false_xor]
    exact ih (fun x hx => h x (by simp [hx]))

theorem parityBool_map_xor {α : Type} (xs : List α) (f g : α → Bool) :
    parityBool (xs.map (fun x => xor (f x) (g x))) =
      xor (parityBool (xs.map f)) (parityBool (xs.map g)) := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, parityBool_cons, ih]
    cases f a <;> cases g a <;> cases parityBool (t.map f) <;> cases parityBool (t.map g) <;> rfl

theorem parityBool_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Bool) :
    parityBool (xs.map (fun a => parityBool (ys.map (fun b => f a b)))) =
      parityBool (ys.map (fun b => parityBool (xs.map (fun a => f a b)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, parityBool_nil]
    symm
    exact parityBool_all_false _ (fun x hx => by
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩; rfl)
  | cons a t ih =>
    simp only [List.map_cons, parityBool_cons, ih]
    exact (parityBool_map_xor ys (fun b => f a b) (fun b => parityBool (t.map (fun x => f x b)))).symm

theorem parityBool_map_congr {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = g x) :
    parityBool (xs.map f) = parityBool (xs.map g) := by
  congr 1
  exact List.map_congr_left h

theorem parityBool_map_and_single {n : Nat} (f : Fin n → Bool) (v : Fin n) :
    parityBool ((List.finRange n).map (fun u => (u == v) && f u)) = f v := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup →
      parityBool (l.map (fun u => (u == v) && f u)) = if v ∈ l then f v else false := by
    intro l hnd
    induction l with
    | nil => simp [parityBool]
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, parityBool_cons, ih hnd.2]
      by_cases hav : a = v
      · subst hav
        have hnot : a ∉ t := hnd.1
        simp [hnot]
      · have hbeq : (a == v) = false := beq_false_of_ne hav
        have hne : v ≠ a := Ne.symm hav
        simp [hbeq, hne]
  have := hgen (List.finRange n) (List.nodup_finRange n)
  simpa [List.mem_finRange] using this

/-! ### Finite-Dimensional F_2 Orthogonality (Gaussian Elimination) -/

def dotVec : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => xor (a && b) (dotVec as bs)

def xorVec : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => xor a b :: xorVec as bs

def zeroVec : Nat → List Bool
  | 0 => []
  | k + 1 => false :: zeroVec k

theorem zeroVec_length (k : Nat) : (zeroVec k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [zeroVec, ih]

theorem dotVec_zeroVec (xs : List Bool) (k : Nat) : dotVec xs (zeroVec k) = false := by
  induction xs generalizing k with
  | nil => rfl
  | cons a t ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [zeroVec, dotVec, ih]

theorem dotVec_xorVec_right (z u v : List Bool) (hu : u.length = z.length) (hv : v.length = z.length) :
    dotVec z (xorVec u v) = xor (dotVec z u) (dotVec z v) := by
  induction z generalizing u v with
  | nil => cases u <;> cases v <;> simp [dotVec] at hu hv ⊢
  | cons a t ih =>
    cases u with
    | nil => simp at hu
    | cons b ut =>
      cases v with
      | nil => simp at hv
      | cons c vt =>
        simp only [List.length_cons, Nat.succ.injEq] at hu hv
        simp only [xorVec, dotVec, ih ut vt hu hv]
        cases a <;> cases b <;> cases c <;> cases dotVec t ut <;> cases dotVec t vt <;> rfl

theorem xorVec_length (u v : List Bool) (h : u.length = v.length) :
    (xorVec u v).length = u.length := by
  induction u generalizing v with
  | nil => cases v <;> simp [xorVec] at h ⊢
  | cons a t ih =>
    cases v with
    | nil => simp at h
    | cons b vt =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [xorVec, ih vt h]

theorem xorVec_self (u : List Bool) : xorVec u u = zeroVec u.length := by
  induction u with
  | nil => rfl
  | cons a t ih => simp [xorVec, zeroVec, ih]

theorem xorVec_assoc (u v w : List Bool) : xorVec (xorVec u v) w = xorVec u (xorVec v w) := by
  induction u generalizing v w with
  | nil => cases v <;> cases w <;> rfl
  | cons a t ih =>
    cases v with
    | nil => simp [xorVec]
    | cons b vt =>
      cases w with
      | nil => simp [xorVec]
      | cons c wt => simp [xorVec, ih vt wt]

theorem xorVec_comm (u v : List Bool) : xorVec u v = xorVec v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a t ih =>
    cases v with
    | nil => rfl
    | cons b vt => simp [xorVec, Bool.xor_comm, ih vt]

theorem xorVec_zeroVec (u : List Bool) : xorVec u (zeroVec u.length) = u := by
  induction u with
  | nil => rfl
  | cons a t ih => simp [zeroVec, xorVec, ih]

def InSpanF2 (k : Nat) : List (List Bool) → List Bool → Prop
  | [], b => b = zeroVec k
  | v :: vs, b => InSpanF2 k vs b ∨ InSpanF2 k vs (xorVec b v)

theorem inSpanF2_zero (k : Nat) (A : List (List Bool)) : InSpanF2 k A (zeroVec k) := by
  induction A with
  | nil => rfl
  | cons v vs ih => exact Or.inl ih

theorem inSpanF2_xor (k : Nat) (A : List (List Bool)) (b₁ b₂ : List Bool)
    (hA : ∀ v ∈ A, v.length = k) (hb₁ : b₁.length = k) (hb₂ : b₂.length = k)
    (h1 : InSpanF2 k A b₁) (h2 : InSpanF2 k A b₂) :
    InSpanF2 k A (xorVec b₁ b₂) := by
  induction A generalizing b₁ b₂ with
  | nil =>
    simp only [InSpanF2] at h1 h2 ⊢
    rw [h1, h2, xorVec_self, zeroVec_length]
  | cons v vs ih =>
    have hv : v.length = k := hA v (by simp)
    have hvs : ∀ u ∈ vs, u.length = k := fun u hu => hA u (by simp [hu])
    simp only [InSpanF2] at h1 h2 ⊢
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (ih b₁ b₂ hvs hb₁ hb₂ h1 h2)
    · right
      have hlen : (xorVec b₂ v).length = k := by rw [xorVec_length b₂ v (by omega), hb₂]
      have hres := ih b₁ (xorVec b₂ v) hvs hb₁ hlen h1 h2
      rwa [← xorVec_assoc] at hres
    · right
      have hlen : (xorVec b₁ v).length = k := by rw [xorVec_length b₁ v (by omega), hb₁]
      have hres := ih (xorVec b₁ v) b₂ hvs hlen hb₂ h1 h2
      have heq : xorVec (xorVec b₁ v) b₂ = xorVec (xorVec b₁ b₂) v := by
        rw [xorVec_assoc, xorVec_comm v b₂, ← xorVec_assoc]
      rwa [heq] at hres
    · left
      have hlen1 : (xorVec b₁ v).length = k := by rw [xorVec_length b₁ v (by omega), hb₁]
      have hlen2 : (xorVec b₂ v).length = k := by rw [xorVec_length b₂ v (by omega), hb₂]
      have hres := ih (xorVec b₁ v) (xorVec b₂ v) hvs hlen1 hlen2 h1 h2
      have heq : xorVec (xorVec b₁ v) (xorVec b₂ v) = xorVec b₁ b₂ := by
        rw [xorVec_assoc, ← xorVec_assoc v b₂ v, xorVec_comm v b₂, xorVec_assoc b₂ v v,
            xorVec_self, hv, ← hb₂, xorVec_zeroVec]
      rwa [heq] at hres

theorem inSpanF2_mem (k : Nat) (A : List (List Bool)) (v : List Bool)
    (hv : v ∈ A) (hlen : v.length = k) : InSpanF2 k A v := by
  induction A with
  | nil => cases hv
  | cons a t ih =>
    rcases List.mem_cons.mp hv with rfl | ht
    · right
      rw [xorVec_self, hlen]
      exact inSpanF2_zero k t
    · exact Or.inl (ih ht)

theorem inSpanF2_mono (k : Nat) (A B : List (List Bool)) (b : List Bool)
    (hB : ∀ u ∈ B, u.length = k) (hA : ∀ v ∈ A, v.length = k) (hb : b.length = k)
    (hsub : ∀ v ∈ A, InSpanF2 k B v) (h : InSpanF2 k A b) : InSpanF2 k B b := by
  induction A generalizing b with
  | nil =>
    simp only [InSpanF2] at h
    rw [h]
    exact inSpanF2_zero k B
  | cons v vs ih =>
    have hv : v.length = k := hA v (by simp)
    have hvs : ∀ u ∈ vs, u.length = k := fun u hu => hA u (by simp [hu])
    have hsub' : ∀ u ∈ vs, InSpanF2 k B u := fun u hu => hsub u (by simp [hu])
    rcases h with h | h
    · exact ih b hvs hb hsub' h
    · have hlen : (xorVec b v).length = k := by rw [xorVec_length b v (by omega), hb]
      have h1 := ih (xorVec b v) hvs hlen hsub' h
      have h2 := hsub v (by simp)
      have h3 := inSpanF2_xor k B (xorVec b v) v hB hlen hv h1 h2
      have heq : xorVec (xorVec b v) v = b := by
        rw [xorVec_assoc, xorVec_self, hv, ← hb, xorVec_zeroVec]
      rwa [heq] at h3

theorem inSpanF2_cons_false (k : Nat) (A : List (List Bool)) (b : List Bool)
    (h : InSpanF2 k A b) :
    InSpanF2 (k + 1) (A.map (fun v => false :: v)) (false :: b) := by
  induction A generalizing b with
  | nil =>
    simp only [InSpanF2] at h ⊢
    rw [h]; rfl
  | cons v vs ih =>
    simp only [List.map_cons, InSpanF2] at h ⊢
    rcases h with h | h
    · exact Or.inl (ih b h)
    · exact Or.inr (by simpa [xorVec] using ih (xorVec b v) h)

/-- Fundamental F_2 Gaussian elimination duality: either `b ∈ span(A)` or there exists
    a dual vector `z` orthogonal to all of `A` with `⟨z, b⟩ = true`. -/
theorem f2_span_or_dual : ∀ (k : Nat) (A : List (List Bool)) (b : List Bool),
    (∀ v ∈ A, v.length = k) → b.length = k →
    InSpanF2 k A b ∨ ∃ z : List Bool, z.length = k ∧ (∀ v ∈ A, dotVec z v = false) ∧ dotVec z b = true
  | 0, A, b, _, hb => by
    left
    cases b with
    | nil => exact inSpanF2_zero 0 A
    | cons _ _ => simp at hb
  | k + 1, A, b, hA, hb => by
    cases b with
    | nil => simp at hb
    | cons b0 bt =>
      simp only [List.length_cons, Nat.succ.injEq] at hb
      -- Check if any vector in A has head = true
      by_cases hex : ∃ v ∈ A, v.headD false = true
      · obtain ⟨v0, hv0_mem, hv0_hd⟩ := hex
        have hv0_len : v0.length = k + 1 := hA v0 hv0_mem
        cases v0 with
        | nil => simp at hv0_len
        | cons a0 v0t =>
          simp only [List.headD] at hv0_hd
          subst hv0_hd
          simp only [List.length_cons, Nat.succ.injEq] at hv0_len
          -- Eliminate coordinate 0 from all vectors in A and from b
          let elim : List Bool → List Bool := fun v =>
            match v with
            | [] => []
            | c :: ct => if c then xorVec ct v0t else ct
          let A' := A.map elim
          let bt' := if b0 then xorVec bt v0t else bt
          have hA' : ∀ u ∈ A', u.length = k := by
            intro u hu
            rcases List.mem_map.mp hu with ⟨v, hv_mem, rfl⟩
            have hv_len : v.length = k + 1 := hA v hv_mem
            cases v with
            | nil => simp at hv_len
            | cons c ct =>
              simp only [List.length_cons, Nat.succ.injEq] at hv_len
              simp only [elim]
              split
              · rw [xorVec_length ct v0t (by omega)]; exact hv_len
              · exact hv_len
          have hbt' : bt'.length = k := by
            simp only [bt']
            split
            · rw [xorVec_length bt v0t (by omega)]; exact hb
            · exact hb
          rcases f2_span_or_dual k A' bt' hA' hbt' with hspan | ⟨zt, hzt_len, hzt_orth, hzt_b⟩
          · left
            have hlift := inSpanF2_cons_false k A' bt' hspan
            have hA'lift_len : ∀ w ∈ A'.map (fun v => false :: v), w.length = k + 1 := by
              intro w hw
              rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
              simp [hA' u hu]
            have hsub : ∀ w ∈ A'.map (fun v => false :: v), InSpanF2 (k + 1) A w := by
              intro w hw
              rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
              rcases List.mem_map.mp hu with ⟨v, hv_mem, rfl⟩
              have hv_len : v.length = k + 1 := hA v hv_mem
              cases v with
              | nil => simp at hv_len
              | cons c ct =>
                simp only [List.length_cons, Nat.succ.injEq] at hv_len
                cases c
                · simpa [elim] using inSpanF2_mem (k + 1) A (false :: ct) hv_mem (by simp [hv_len])
                · have h1 := inSpanF2_mem (k + 1) A (true :: ct) hv_mem (by simp [hv_len])
                  have h2 := inSpanF2_mem (k + 1) A (true :: v0t) hv0_mem (by simp [hv0_len])
                  have h3 := inSpanF2_xor (k + 1) A (true :: ct) (true :: v0t) hA (by simp [hv_len]) (by simp [hv0_len]) h1 h2
                  simpa [elim, xorVec] using h3
            have hbt'_in := inSpanF2_mono (k + 1) (A'.map (fun v => false :: v)) A (false :: bt') hA hA'lift_len (by simp [hbt']) hsub hlift
            cases b0
            · exact hbt'_in
            · have hv0_in := inSpanF2_mem (k + 1) A (true :: v0t) hv0_mem (by simp [hv0_len])
              have hres := inSpanF2_xor (k + 1) A (false :: xorVec bt v0t) (true :: v0t) hA (by simp only [List.length_cons, Nat.succ.injEq]; rw [xorVec_length bt v0t (by omega), hb]) (by simp [hv0_len]) hbt'_in hv0_in
              have heq : xorVec (false :: xorVec bt v0t) (true :: v0t) = true :: bt := by
                simp only [xorVec, Bool.false_xor]
                congr 1
                rw [xorVec_assoc, xorVec_self, hv0_len, ← hb, xorVec_zeroVec]
              rwa [heq] at hres
          · right
            let z0 := dotVec zt v0t
            refine ⟨z0 :: zt, by simp [hzt_len], ?_, ?_⟩
            · intro v hv_mem
              have hv_len : v.length = k + 1 := hA v hv_mem
              cases v with
              | nil => simp at hv_len
              | cons c ct =>
                simp only [List.length_cons, Nat.succ.injEq] at hv_len
                have horth := hzt_orth (elim (c :: ct)) (List.mem_map.mpr ⟨c :: ct, hv_mem, rfl⟩)
                cases c
                · simp only [dotVec, Bool.and_false, Bool.false_xor]
                  simpa [elim] using horth
                · simp only [elim, ite_true] at horth
                  rw [dotVec_xorVec_right zt ct v0t (by omega) (by omega)] at horth
                  simp only [dotVec, Bool.and_true, z0]
                  cases h1 : dotVec zt v0t <;> cases h2 : dotVec zt ct <;> simp [h1, h2] at horth ⊢
            · simp only [dotVec, z0]
              cases b0
              · simpa [bt'] using hzt_b
              · simp only [bt', ite_true] at hzt_b
                rw [dotVec_xorVec_right zt bt v0t (by omega) (by omega)] at hzt_b
                cases h1 : dotVec zt v0t <;> cases h2 : dotVec zt bt <;> simp [h1, h2] at hzt_b ⊢
      · -- No vector in A has head = true
        have hall_false : ∀ v ∈ A, v.headD false = false := by
          intro v hv
          cases hhd : v.headD false
          · rfl
          · exact False.elim (hex ⟨v, hv, hhd⟩)
        cases b0
        · -- b0 = false: recurse on tails
          let A' := A.map List.tail
          have hA' : ∀ u ∈ A', u.length = k := by
            intro u hu
            rcases List.mem_map.mp hu with ⟨v, hv_mem, rfl⟩
            have hv_len : v.length = k + 1 := hA v hv_mem
            cases v with
            | nil => simp at hv_len
            | cons _ ct => simpa using hv_len
          rcases f2_span_or_dual k A' bt hA' hb with hspan | ⟨zt, hzt_len, hzt_orth, hzt_b⟩
          · left
            have hlift := inSpanF2_cons_false k A' bt hspan
            have hmap_eq : A'.map (fun v => false :: v) = A := by
              simp only [A', List.map_map]
              have : ∀ v ∈ A, ((fun v => false :: v) ∘ List.tail) v = v := by
                intro v hv
                have hv_len := hA v hv
                have hv_hd := hall_false v hv
                cases v with
                | nil => simp at hv_len
                | cons c ct =>
                  simp only [List.headD] at hv_hd
                  subst hv_hd; rfl
              rw [List.map_congr_left (g := id) this, List.map_id]
            rwa [hmap_eq] at hlift
          · right
            refine ⟨false :: zt, by simp [hzt_len], ?_, by simpa [dotVec] using hzt_b⟩
            intro v hv
            have hv_len := hA v hv
            cases v with
            | nil => simp at hv_len
            | cons c ct =>
              have horth := hzt_orth ct (List.mem_map.mpr ⟨c :: ct, hv, rfl⟩)
              simpa [dotVec] using horth
        · -- b0 = true: dual witness is [true, false, ..., false]!
          right
          refine ⟨true :: zeroVec k, by simp [zeroVec_length], ?_, ?_⟩
          · intro v hv
            have hv_len := hA v hv
            have hv_hd := hall_false v hv
            cases v with
            | nil => simp at hv_len
            | cons c ct =>
              simp only [List.headD] at hv_hd
              subst hv_hd
              have : dotVec (zeroVec k) ct = false := by
                clear hv hv_len hall_false hex hA hb
                induction k generalizing ct with
                | zero => rfl
                | succ k' ih =>
                  cases ct with
                  | nil => rfl
                  | cons _ t => simp [zeroVec, dotVec, ih]
              simp [dotVec, this]
          · have : dotVec (zeroVec k) bt = false := by
              clear hall_false hex hA hb
              induction k generalizing bt with
              | zero => rfl
              | succ k' ih =>
                cases bt with
                | nil => rfl
                | cons _ t => simp [zeroVec, dotVec, ih]
            simp [dotVec, this]

/-! ### Finite Hypergraphs and Exact-Validity HUF Primitives -/

structure FinHypergraph (n E : Nat) where
  verts : Fin E → List (Fin n)
  w : Nat
  w_pos : 0 < w
  verts_nodup : ∀ e : Fin E, (verts e).Nodup
  verts_nonempty : ∀ e : Fin E, (verts e) ≠ []
  verts_card_le : ∀ e : Fin E, (verts e).length ≤ w

def FinHypergraph.memE {n E : Nat} (H : FinHypergraph n E) (v : Fin n) (e : Fin E) : Bool :=
  (H.verts e).contains v

theorem FinHypergraph.memE_iff {n E : Nat} (H : FinHypergraph n E) (v : Fin n) (e : Fin E) :
    H.memE v e = true ↔ v ∈ H.verts e :=
  List.contains_iff_mem

def FinHypergraph.degree {n E : Nat} (H : FinHypergraph n E) (v : Fin n) : Nat :=
  ((List.finRange E).filter (fun e => H.memE v e)).length

def FinHypergraph.containedIn {n E : Nat} (H : FinHypergraph n E) (C : Fin n → Bool) (e : Fin E) : Bool :=
  (H.verts e).all C

def FinHypergraph.touches {n E : Nat} (H : FinHypergraph n E) (C : Fin n → Bool) (e : Fin E) : Bool :=
  (H.verts e).any C

def FinHypergraph.crosses {n E : Nat} (H : FinHypergraph n E) (C : Fin n → Bool) (e : Fin E) : Bool :=
  H.touches C e && !(H.containedIn C e)

theorem FinHypergraph.containedIn_iff {n E : Nat} (H : FinHypergraph n E) (C : Fin n → Bool) (e : Fin E) :
    H.containedIn C e = true ↔ ∀ v ∈ H.verts e, C v = true :=
  List.all_eq_true

theorem FinHypergraph.touches_iff {n E : Nat} (H : FinHypergraph n E) (C : Fin n → Bool) (e : Fin E) :
    H.touches C e = true ↔ ∃ v ∈ H.verts e, C v = true :=
  List.any_eq_true

theorem FinHypergraph.crosses_iff {n E : Nat} (H : FinHypergraph n E) (C : Fin n → Bool) (e : Fin E) :
    H.crosses C e = true ↔ (∃ v ∈ H.verts e, C v = true) ∧ (∃ u ∈ H.verts e, C u = false) := by
  simp only [crosses, Bool.and_eq_true, Bool.not_eq_true', touches_iff, containedIn,
    List.all_eq_false]
  constructor
  · rintro ⟨h1, ⟨u, hu, hCu⟩⟩
    exact ⟨h1, ⟨u, hu, Bool.eq_false_iff.mpr (by simpa using hCu)⟩⟩
  · rintro ⟨h1, ⟨u, hu, hCu⟩⟩
    exact ⟨h1, ⟨u, hu, by simp [hCu]⟩⟩

/-- Interior check-incidence map ∂ : F_2^E → F_2^{V \ B}. -/
def syndrome {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool) (M : Fin E → Bool) (v : Fin n) : Bool :=
  if B v then false
  else parityBool ((List.finRange E).map (fun e => M e && H.memE v e))

theorem syndrome_xor {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool)
    (M₁ M₂ : Fin E → Bool) (v : Fin n) :
    syndrome H B (fun e => xor (M₁ e) (M₂ e)) v = xor (syndrome H B M₁ v) (syndrome H B M₂ v) := by
  unfold syndrome
  split
  · rfl
  · rw [← parityBool_map_xor]
    apply parityBool_map_congr
    intro e _
    dsimp only
    cases M₁ e <;> cases M₂ e <;> cases H.memE v e <;> rfl

/-- Exact-validity condition for cluster `C`: `σ|_{C \ B} ∈ im(π_{C \ B} ∘ ∂|_{E(C)})`. -/
def IsValidCluster {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool)
    (σ : Fin n → Bool) (C : Fin n → Bool) : Prop :=
  ∃ M : Fin E → Bool,
    (∀ e : Fin E, M e = true → H.containedIn C e = true) ∧
    (∀ v : Fin n, C v = true → B v = false → syndrome H B M v = σ v)

/-- Dual F_2-orthogonality witness certifying that cluster `C` is invalid. -/
def IsDualWitness {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool)
    (σ : Fin n → Bool) (C : Fin n → Bool) (Z : Fin n → Bool) : Prop :=
  (∀ v : Fin n, Z v = true → C v = true ∧ B v = false) ∧
  (∀ e : Fin E, H.containedIn C e = true → parityBool ((H.verts e).map Z) = false) ∧
  parityBool ((List.finRange n).map (fun v => Z v && σ v)) = true

theorem parityBool_verts_eq_finRange {n E : Nat} (H : FinHypergraph n E) (Z : Fin n → Bool) (e : Fin E) :
    parityBool ((H.verts e).map Z) = parityBool ((List.finRange n).map (fun v => Z v && H.memE v e)) := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup →
      parityBool ((List.finRange n).map (fun v => Z v && l.contains v)) = parityBool (l.map Z) := by
    intro l hnd
    induction l with
    | nil =>
      simp only [List.map_nil, parityBool_nil]
      exact parityBool_all_false _ (fun x hx => by
        rcases List.mem_map.mp hx with ⟨v, _, rfl⟩; simp)
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, parityBool_cons, ← ih hnd.2]
      have hcongr : (List.finRange n).map (fun v => Z v && (a :: t).contains v) =
          (List.finRange n).map (fun v => xor ((v == a) && Z v) (Z v && t.contains v)) := by
        apply List.map_congr_left
        intro v _
        by_cases hva : v = a
        · subst hva
          have hnot : t.contains v = false := by
            cases htc : t.contains v
            · rfl
            · exact False.elim (hnd.1 (List.contains_iff_mem.mp htc))
          simp only [List.contains, List.elem, beq_self_eq_true, Bool.and_true, Bool.true_and, hnot, Bool.and_false, Bool.xor_false]
        · have hbeq1 : (v == a) = false := beq_false_of_ne hva
          simp only [List.contains, List.elem, hbeq1, Bool.false_and, Bool.false_xor]
      rw [hcongr, parityBool_map_xor, parityBool_map_and_single]
  exact (hgen (H.verts e) (H.verts_nodup e)).symm

/-- Soundness of dual witnesses: if `Z` is a dual witness for `(C, σ)`, then `C` is invalid. -/
theorem not_valid_of_dual_witness {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool)
    (σ : Fin n → Bool) (C : Fin n → Bool) (Z : Fin n → Bool)
    (hZ : IsDualWitness H B σ C Z) : ¬ IsValidCluster H B σ C := by
  intro ⟨M, hM_in, hM_syn⟩
  obtain ⟨hZ_sub, hZ_orth, hZ_odd⟩ := hZ
  have h1 : parityBool ((List.finRange n).map (fun v => Z v && σ v)) =
      parityBool ((List.finRange n).map (fun v => Z v && syndrome H B M v)) := by
    apply parityBool_map_congr
    intro v _
    cases hZv : Z v
    · rfl
    · obtain ⟨hCv, hBv⟩ := hZ_sub v hZv
      rw [hM_syn v hCv hBv]
  have h2 : parityBool ((List.finRange n).map (fun v => Z v && syndrome H B M v)) =
      parityBool ((List.finRange E).map (fun e => M e && parityBool ((H.verts e).map Z))) := by
    have hstep : (List.finRange n).map (fun v => Z v && syndrome H B M v) =
        (List.finRange n).map (fun v => parityBool ((List.finRange E).map (fun e => Z v && (M e && H.memE v e)))) := by
      apply List.map_congr_left
      intro v _
      cases hZv : Z v
      · simp only [Bool.false_and]
        symm
        exact parityBool_all_false _ (fun x hx => by
          rcases List.mem_map.mp hx with ⟨e, _, rfl⟩; rfl)
      · obtain ⟨_, hBv⟩ := hZ_sub v hZv
        simp [syndrome, hBv]
    rw [hstep, parityBool_swap]
    apply parityBool_map_congr
    intro e _
    rw [parityBool_verts_eq_finRange]
    cases hMe : M e
    · simp only [Bool.false_and]
      exact parityBool_all_false _ (fun x hx => by
        rcases List.mem_map.mp hx with ⟨v, _, rfl⟩; simp)
    · simp
  have h3 : parityBool ((List.finRange E).map (fun e => M e && parityBool ((H.verts e).map Z))) = false := by
    apply parityBool_all_false
    intro x hx
    rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
    cases hMe : M e
    · rfl
    · simp [hZ_orth e (hM_in e hMe)]
  rw [h1, h2, h3] at hZ_odd
  cases hZ_odd

/-- Completeness of dual witnesses: every invalid cluster admits a dual witness `Z`. -/
theorem exists_dual_witness_of_not_valid {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool)
    (σ : Fin n → Bool) (C : Fin n → Bool) (hinv : ¬ IsValidCluster H B σ C) :
    ∃ Z : Fin n → Bool, IsDualWitness H B σ C Z := by
  let U : List (Fin n) := (List.finRange n).filter (fun v => C v && !(B v))
  let EC : List (Fin E) := (List.finRange E).filter (fun e => H.containedIn C e)
  let colOf (e : Fin E) : List Bool := U.map (fun v => H.memE v e)
  let A : List (List Bool) := EC.map colOf
  let b : List Bool := U.map σ
  have hA : ∀ v ∈ A, v.length = U.length := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨e, _, rfl⟩
    simp [colOf]
  have hb : b.length = U.length := by simp [b]
  rcases f2_span_or_dual U.length A b hA hb with hspan | ⟨z, hz_len, hz_orth, hz_b⟩
  · -- Contradiction: build M : Fin E → Bool from InSpanF2!
    exfalso
    apply hinv
    have hbuild : ∀ (es : List (Fin E)) (tgt : List Bool),
        (∀ e ∈ es, H.containedIn C e = true) → tgt.length = U.length →
        InSpanF2 U.length (es.map colOf) tgt →
        ∃ M : Fin E → Bool,
          (∀ e, M e = true → H.containedIn C e = true) ∧
          U.map (syndrome H B M) = tgt := by
      intro es
      induction es with
      | nil =>
        intro tgt _ _ hsp
        simp only [List.map_nil, InSpanF2] at hsp
        refine ⟨fun _ => false, fun _ h => Bool.noConfusion h, ?_⟩
        rw [hsp]
        have hzero : ∀ (us : List (Fin n)), us.map (syndrome H B (fun _ => false)) = zeroVec us.length := by
          intro us
          induction us with
          | nil => rfl
          | cons u ut ihu =>
            simp only [List.map_cons, List.length_cons, zeroVec, ihu]
            congr 1
            unfold syndrome
            split
            · rfl
            · exact parityBool_all_false _ (fun x hx => by
                rcases List.mem_map.mp hx with ⟨e, _, rfl⟩; rfl)
        exact hzero U
      | cons e0 rest ih =>
        intro tgt hes htgt hsp
        simp only [List.map_cons, InSpanF2] at hsp
        have he0 : H.containedIn C e0 = true := hes e0 (by simp)
        have hrest : ∀ e ∈ rest, H.containedIn C e = true := fun e he => hes e (by simp [he])
        rcases hsp with h1 | h2
        · exact ih tgt hrest htgt h1
        · have hlen2 : (xorVec tgt (colOf e0)).length = U.length := by
            rw [xorVec_length tgt (colOf e0) (by simp [colOf, htgt]), htgt]
          obtain ⟨M0, hM0_in, hM0_map⟩ := ih (xorVec tgt (colOf e0)) hrest hlen2 h2
          let M : Fin E → Bool := fun e => xor (M0 e) (e == e0)
          refine ⟨M, ?_, ?_⟩
          · intro e hMe
            cases hM0e : M0 e
            · simp [M, hM0e] at hMe
              subst hMe; exact he0
            · exact hM0_in e hM0e
          · have hsingle : U.map (syndrome H B (fun e => e == e0)) = colOf e0 := by
              simp only [colOf]
              apply List.map_congr_left
              intro v hv
              have hvU : C v = true ∧ B v = false := by
                have := (List.mem_filter.mp hv).2
                simpa [Bool.and_eq_true] using this
              simp only [syndrome, hvU.2]
              exact parityBool_map_and_single (fun e => H.memE v e) e0
            have hxor_map : ∀ (xs : List (Fin n)) (f g : Fin n → Bool),
                xs.map (fun v => xor (f v) (g v)) = xorVec (xs.map f) (xs.map g) := by
              intro xs f g
              induction xs with
              | nil => rfl
              | cons a t iht => simp [xorVec, iht]
            have hMsyn : U.map (syndrome H B M) = U.map (fun v => xor (syndrome H B M0 v) (syndrome H B (fun e => e == e0) v)) := by
              apply List.map_congr_left
              intro v _
              exact syndrome_xor H B M0 (fun e => e == e0) v
            rw [hMsyn, hxor_map, hM0_map, hsingle, xorVec_assoc, xorVec_self]
            have hcl : (colOf e0).length = tgt.length := by simp [colOf, htgt]
            rw [hcl, xorVec_zeroVec]
    have hEC : ∀ e ∈ EC, H.containedIn C e = true := fun e he => (List.mem_filter.mp he).2
    obtain ⟨M, hM_in, hM_map⟩ := hbuild EC b hEC hb hspan
    refine ⟨M, hM_in, ?_⟩
    intro v hCv hBv
    have hvU : v ∈ U := by
      simp [U, List.mem_finRange, hCv, hBv]
    have hmap_eq : ∀ (xs : List (Fin n)) (f g : Fin n → Bool),
        xs.map f = xs.map g → ∀ x ∈ xs, f x = g x := by
      intro xs f g h x hx
      induction xs with
      | nil => cases hx
      | cons a t ih =>
        simp only [List.map_cons, List.cons.injEq] at h
        rcases List.mem_cons.mp hx with rfl | ht
        · exact h.1
        · exact ih h.2 ht
    exact hmap_eq U (syndrome H B M) σ hM_map v hvU
  · -- Construct Z : Fin n → Bool from dual list z
    have hU_nd : U.Nodup := (List.nodup_finRange n).filter _
    let lookup : List (Fin n) → List Bool → Fin n → Bool := fun us zs v =>
      (us.zip zs).any (fun p => (p.1 == v) && p.2)
    let Z : Fin n → Bool := lookup U z
    have hlookup_dot : ∀ (us : List (Fin n)) (zs : List Bool) (f : Fin n → Bool),
        us.Nodup → zs.length = us.length →
        parityBool ((List.finRange n).map (fun v => lookup us zs v && f v)) = dotVec zs (us.map f) := by
      intro us
      induction us with
      | nil =>
        intro zs f _ hlen
        cases zs with
        | nil =>
          simp only [dotVec]
          exact parityBool_all_false _ (fun x hx => by
            rcases List.mem_map.mp hx with ⟨v, _, rfl⟩; simp [lookup])
        | cons _ _ => simp at hlen
      | cons u0 ut ih =>
        intro zs f hnd hlen
        cases zs with
        | nil => simp at hlen
        | cons z0 zt =>
          rw [List.nodup_cons] at hnd
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          rw [List.map_cons, dotVec, ← ih zt f hnd.2 hlen]
          have hcongr : (List.finRange n).map (fun v => lookup (u0 :: ut) (z0 :: zt) v && f v) =
              (List.finRange n).map (fun v => xor ((v == u0) && (z0 && f v)) (lookup ut zt v && f v)) := by
            apply List.map_congr_left
            intro v _
            by_cases hvu : v = u0
            · subst hvu
              have hnot : lookup ut zt v = false := by
                cases hlu : lookup ut zt v
                · rfl
                · exfalso
                  simp only [lookup, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hlu
                  obtain ⟨p, hp, rfl, _⟩ := hlu
                  exact hnd.1 (List.of_mem_zip hp).1
              simp [lookup, hnot]
            · have hbeq1 : (v == u0) = false := beq_false_of_ne hvu
              have hbeq2 : (u0 == v) = false := beq_false_of_ne (Ne.symm hvu)
              simp [lookup, hbeq1, hbeq2]
          rw [hcongr, parityBool_map_xor, parityBool_map_and_single]
    refine ⟨Z, ?_, ?_, ?_⟩
    · intro v hZv
      simp only [Z, lookup, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hZv
      obtain ⟨p, hp, rfl, _⟩ := hZv
      have hp1 : p.1 ∈ U := (List.of_mem_zip hp).1
      have hcond := (List.mem_filter.mp hp1).2
      simpa [Bool.and_eq_true] using hcond
    · intro e heC
      rw [parityBool_verts_eq_finRange, hlookup_dot U z (fun v => H.memE v e) hU_nd hz_len]
      exact hz_orth (colOf e) (List.mem_map.mpr ⟨e, by simp [EC, List.mem_finRange, heC], rfl⟩)
    · rw [hlookup_dot U z σ hU_nd hz_len]
      exact hz_b

theorem not_valid_iff_exists_dual_witness {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool)
    (σ : Fin n → Bool) (C : Fin n → Bool) :
    ¬ IsValidCluster H B σ C ↔ ∃ Z : Fin n → Bool, IsDualWitness H B σ C Z :=
  ⟨exists_dual_witness_of_not_valid H B σ C, fun ⟨Z, hZ⟩ => not_valid_of_dual_witness H B σ C Z hZ⟩

/-- Hereditary restriction: if `Z ⊥ E(C)` and `S ⊆ C`, then `Z ∩ S ⊥ E(S)`. -/
theorem dual_orth_restrict {n E : Nat} (H : FinHypergraph n E) (C S Z : Fin n → Bool)
    (hSC : ∀ v, S v = true → C v = true)
    (hZ_orth : ∀ e, H.containedIn C e = true → parityBool ((H.verts e).map Z) = false) :
    ∀ e, H.containedIn S e = true → parityBool ((H.verts e).map (fun v => Z v && S v)) = false := by
  intro e heS
  have heC : H.containedIn C e = true := by
    rw [FinHypergraph.containedIn_iff] at heS ⊢
    exact fun v hv => hSC v (heS v hv)
  have hcongr : (H.verts e).map (fun v => Z v && S v) = (H.verts e).map Z := by
    apply List.map_congr_left
    intro v hv
    have hSv : S v = true := (FinHypergraph.containedIn_iff H S e).mp heS v hv
    simp [hSv]
  rw [hcongr]
  exact hZ_orth e heC

/-- Key obstruction persistence: if `σ = syndrome H B N`, `Z ⊆ C \ B` satisfies `Z ⊥ E(C)`,
    and `U ⊆ C` has no error hyperedge `e ∈ N` crossing `U`, then `|(Z ∩ U) ∩ σ| ≡ 0 (mod 2)`. -/
theorem dual_parity_zero_on_error_closed {n E : Nat} (H : FinHypergraph n E) (B : Fin n → Bool)
    (N : Fin E → Bool) (C U Z : Fin n → Bool)
    (hUC : ∀ v, U v = true → C v = true)
    (hZ_sub : ∀ v, Z v = true → C v = true ∧ B v = false)
    (hZ_orth : ∀ e, H.containedIn C e = true → parityBool ((H.verts e).map Z) = false)
    (hclosed : ∀ e, N e = true → H.crosses U e = false) :
    parityBool ((List.finRange n).map (fun v => (Z v && U v) && syndrome H B N v)) = false := by
  have hstep : (List.finRange n).map (fun v => (Z v && U v) && syndrome H B N v) =
      (List.finRange n).map (fun v => parityBool ((List.finRange E).map (fun e => (Z v && U v) && (N e && H.memE v e)))) := by
    apply List.map_congr_left
    intro v _
    cases hZv : Z v
    · simp only [Bool.false_and]
      symm
      exact parityBool_all_false _ (fun x hx => by
        rcases List.mem_map.mp hx with ⟨e, _, rfl⟩; rfl)
    · cases hUv : U v
      · simp only [Bool.and_false, Bool.false_and]
        symm
        exact parityBool_all_false _ (fun x hx => by
          rcases List.mem_map.mp hx with ⟨e, _, rfl⟩; rfl)
      · obtain ⟨_, hBv⟩ := hZ_sub v hZv
        simp [syndrome, hBv]
  rw [hstep, parityBool_swap]
  apply parityBool_all_false
  intro x hx
  rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
  cases hNe : N e
  · exact parityBool_all_false _ (fun y hy => by
      rcases List.mem_map.mp hy with ⟨v, _, rfl⟩; simp)
  · have hcongr : (List.finRange n).map (fun v => (Z v && U v) && (true && H.memE v e)) =
        (List.finRange n).map (fun v => (Z v && U v) && H.memE v e) := by
      apply List.map_congr_left; intro v _; simp
    rw [hcongr, ← parityBool_verts_eq_finRange]
    cases htouch : H.touches U e
    · -- e does not touch U at all
      apply parityBool_all_false
      intro y hy
      rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
      have hUv : U v = false := by
        cases h : U v
        · rfl
        · have ht : H.touches U e = true := (FinHypergraph.touches_iff H U e).mpr ⟨v, hv, h⟩
          rw [ht] at htouch; cases htouch
      simp [hUv]
    · -- e touches U and does not cross U => e ⊆ U ⊆ C!
      have hnc : H.crosses U e = false := hclosed e hNe
      have hcontU : H.containedIn U e = true := by
        simp only [FinHypergraph.crosses, htouch, Bool.true_and, Bool.not_eq_false'] at hnc
        exact hnc
      exact dual_orth_restrict H C U Z hUC hZ_orth e hcontU

end HUFTransversalCNOT
