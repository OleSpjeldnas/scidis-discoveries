import Std

namespace RobustPacSeparation

noncomputable section

local instance (priority := 10) propDec (p : Prop) : Decidable p :=
  Classical.propDecidable p

inductive Trit where
  | zero | one | two
  deriving DecidableEq

def Trit.next : Trit → Trit
  | .zero => .one
  | .one => .two
  | .two => .zero

structure Tag (k : Nat) where
  i : Fin k
  b : Fin k → Bool
  trits : {r : Fin k → Trit // r i = .zero}

def Tag.r (a : Tag k) (j : Fin k) : Trit := a.trits.val j
def Tag.sign (a : Tag k) : Bool := a.b a.i

private def makeTag (i : Fin k) (b : Fin k → Bool) (r : Fin k → Trit) :
    Tag k :=
  ⟨i, b, ⟨fun j => if j = i then .zero else r j, by simp⟩⟩

private theorem makeTag_self (a : Tag k) : makeTag a.i a.b a.r = a := by
  cases a with
  | mk i b r =>
    unfold makeTag
    apply congrArg (Tag.mk i b)
    apply Subtype.ext
    funext j
    change (if j = i then Trit.zero else r.val j) = r.val j
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl, r.property]
    · exact ite_eq_right h

def Later (a c : Tag k) : Prop :=
  a.i ≠ c.i ∧ a.r c.i = (c.r a.i).next

def Fits (a c : Tag k) : Prop :=
  Later c a ∧ c.b a.i = a.sign

private theorem later_asymm {a c : Tag k} (h : Later a c) :
    ¬ Later c a := by
  intro g
  have hn (t : Trit) : t ≠ t.next.next := by
    cases t <;> decide
  exact hn _ (h.2.trans (congrArg Trit.next g.2))

private theorem pair_compare {α : Type} {R : α → α → Prop}
    {xs : List α} {a b : α} (ho : xs.Pairwise R) (ha : a ∈ xs)
    (hb : b ∈ xs) (hne : a ≠ b) : R a b ∨ R b a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    have hp := List.pairwise_cons.mp ho
    rcases List.mem_cons.mp ha with hax | ha
    · subst a
      rcases List.mem_cons.mp hb with hbx | hb
      · exact False.elim (hne hbx.symm)
      · exact Or.inl (hp.1 _ hb)
    · rcases List.mem_cons.mp hb with hbx | hb
      · subst b
        exact Or.inr (hp.1 _ ha)
      · exact ih hp.2 ha hb

private theorem same_coord {xs : List (Tag k)} {a b : Tag k}
    (ho : xs.Pairwise Fits) (ha : a ∈ xs) (hb : b ∈ xs)
    (h : a.i = b.i) : a = b := by
  by_cases hab : a = b
  · exact hab
  · rcases pair_compare ho ha hb hab with hp | hp
    · exact False.elim (hp.1.1 h.symm)
    · exact False.elim (hp.1.1 h)

private theorem ordered_nodup {xs : List (Tag k)} (ho : xs.Pairwise Fits) :
    xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hp := List.pairwise_cons.mp ho
    exact List.nodup_cons.mpr ⟨fun ha => (hp.1 a ha).1.1 rfl, ih hp.2⟩

private theorem pairwise_snoc {α : Type} {R : α → α → Prop}
    {xs : List α} {t : α} (ho : xs.Pairwise R)
    (ht : ∀ a ∈ xs, R a t) : (xs ++ [t]).Pairwise R := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hp := List.pairwise_cons.mp ho
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih hp.2 (fun b hb => ht b (List.mem_cons.mpr (Or.inr hb)))⟩
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hp.1 b hb
    · have h : b = t := by simpa using hb
      subst b
      exact ht a (by simp)

private theorem later_trans_on {xs : List (Tag k)} {a b c : Tag k}
    (ho : xs.Pairwise Fits) (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs)
    (hba : Later b a) (hcb : Later c b) : Later c a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    have hp := List.pairwise_cons.mp ho
    rcases List.mem_cons.mp hb with eqb | hbt
    · subst b
      rcases List.mem_cons.mp ha with eqa | hat
      · exact False.elim (hba.1 (congrArg Tag.i eqa.symm))
      · exact False.elim (later_asymm hba (hp.1 _ hat).1)
    · rcases List.mem_cons.mp hc with eqc | hct
      · subst c
        exact False.elim (later_asymm hcb (hp.1 _ hbt).1)
      · rcases List.mem_cons.mp ha with eqa | hat
        · subst a
          exact (hp.1 _ hct).1
        · exact ih hp.2 hat hbt hct

structure Facet (k : Nat) where
  tags : List (Tag k)
  len : tags.length = k
  ordered : tags.Pairwise Fits
  covers : ∀ i, ∃ a ∈ tags, a.i = i

theorem Facet.order (F : Facet k) :
    (∀ a : Tag k, ¬ Later a a) ∧
    (∀ a ∈ F.tags, ∀ b ∈ F.tags, a ≠ b → Later a b ∨ Later b a) ∧
    (∀ a ∈ F.tags, ∀ b ∈ F.tags, ∀ c ∈ F.tags,
      Later b a → Later c b → Later c a) := by
  refine ⟨fun a h => h.1 rfl, ?_, ?_⟩
  · intro a ha b hb hne
    rcases pair_compare F.ordered ha hb hne with h | h
    · exact Or.inr h.1
    · exact Or.inl h.1
  · intro a ha b hb c hc hba hcb
    exact later_trans_on F.ordered ha hb hc hba hcb

private def extendTag (i : Fin k) (s : Bool) (xs : List (Tag k)) : Tag k :=
  makeTag i
    (fun j => if j = i then s else
      if h : ∃ a ∈ xs, a.i = j then (Classical.choose h).sign else false)
    (fun j => if h : ∃ a ∈ xs, a.i = j then
      ((Classical.choose h).r i).next else .zero)

private theorem extend_sign (i : Fin k) (s : Bool) (xs : List (Tag k)) :
    (extendTag i s xs).sign = s := by
  simp [extendTag, makeTag, Tag.sign]

private theorem fits_extend {xs : List (Tag k)} (ho : xs.Pairwise Fits)
    {i : Fin k} (hf : ∀ a ∈ xs, a.i ≠ i) (s : Bool)
    {a : Tag k} (ha : a ∈ xs) : Fits a (extendTag i s xs) := by
  have hj : ∃ c ∈ xs, c.i = a.i := ⟨a, ha, rfl⟩
  have hc := Classical.choose_spec hj
  have he : Classical.choose hj = a := same_coord ho hc.1 ha hc.2
  refine ⟨⟨Ne.symm (hf a ha), ?_⟩, ?_⟩
  · change (if a.i = i then Trit.zero else
        if h : ∃ c ∈ xs, c.i = a.i then ((Classical.choose h).r i).next
        else .zero) = (a.r i).next
    rw [ite_eq_right (hf a ha), dite_eq_left hj, he]
  · change (if a.i = i then s else
        if h : ∃ c ∈ xs, c.i = a.i then (Classical.choose h).sign
        else false) = a.sign
    rw [ite_eq_right (hf a ha), dite_eq_left hj, he]

private theorem nodup_map_inj {α β : Type} (f : α → β)
    (hf : ∀ {a b}, f a = f b → a = b) {xs : List α}
    (hn : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hp := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    refine ⟨?_, ih hp.2⟩
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    have hba := hf he
    subst b
    exact hp.1 hb

private def finEnum : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (finEnum n).map Fin.succ

private theorem mem_finEnum (i : Fin n) : i ∈ finEnum n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finEnum]
    · exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨j, ih j, rfl⟩))

private theorem finEnum_len (n : Nat) : (finEnum n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finEnum, ih]

private theorem finEnum_nodup (n : Nat) : (finEnum n).Nodup := by
  induction n with
  | zero => simp [finEnum]
  | succ n ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hm
      have hv := congrArg Fin.val hj
      change j.val + 1 = 0 at hv
      omega
    · apply nodup_map_inj Fin.succ _ ih
      intro a b h
      apply Fin.ext
      have hv := congrArg Fin.val h
      change a.val + 1 = b.val + 1 at hv
      omega

private theorem build_partial (is : List (Fin k)) (hn : is.Nodup) :
    ∃ xs : List (Tag k), xs.Pairwise Fits ∧ xs.length = is.length ∧
      ∀ j, (∃ a ∈ xs, a.i = j) ↔ j ∈ is := by
  induction is with
  | nil =>
    refine ⟨[], by simp, rfl, ?_⟩
    intro j
    simp
  | cons i is ih =>
    have hp := List.nodup_cons.mp hn
    obtain ⟨xs, ho, hl, hc⟩ := ih hp.2
    have hf : ∀ a ∈ xs, a.i ≠ i := by
      intro a ha he
      exact hp.1 ((hc i).mp ⟨a, ha, he⟩)
    let t := extendTag i false xs
    refine ⟨xs ++ [t], pairwise_snoc ho (fun a ha => fits_extend ho hf false ha),
      by simp [hl], ?_⟩
    intro j
    constructor
    · rintro ⟨a, ha, he⟩
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_cons.mpr (Or.inr ((hc j).mp ⟨a, ha, he⟩))
      · have hat : a = t := by simpa using ha
        subst a
        exact List.mem_cons.mpr (Or.inl he.symm)
    · intro hj
      rcases List.mem_cons.mp hj with hj | hj
      · subst j
        exact ⟨t, List.mem_append.mpr (Or.inr (by simp)), rfl⟩
      · obtain ⟨a, ha, he⟩ := (hc j).mpr hj
        exact ⟨a, List.mem_append.mpr (Or.inl ha), he⟩

private theorem facet_exists (k : Nat) : Nonempty (Facet k) := by
  obtain ⟨xs, ho, hl, hc⟩ := build_partial (finEnum k) (finEnum_nodup k)
  exact ⟨⟨xs, hl.trans (finEnum_len k), ho, fun j => (hc j).mpr (mem_finEnum j)⟩⟩

private def funEnum {α : Type} (s : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => s.flatMap fun a =>
      (funEnum s n).map (fun f i => Fin.cases a f i)

private theorem mem_funEnum {α : Type} {s : List α} (hs : ∀ a, a ∈ s)
    (f : Fin n → α) : f ∈ funEnum s n := by
  induction n with
  | zero =>
    have he : (fun i : Fin 0 => Fin.elim0 i) = f :=
      funext (fun i => Fin.elim0 i)
    simp [funEnum, he]
  | succ n ih =>
    let g : Fin n → α := fun i => f i.succ
    have he : (fun i : Fin (n + 1) => Fin.cases (f 0) g i) = f := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [g]
    change f ∈ s.flatMap (fun a => (funEnum s n).map (fun g i => Fin.cases a g i))
    exact List.mem_flatMap.mpr ⟨f 0, hs _, List.mem_map.mpr ⟨g, ih g, he⟩⟩

private def tagEnum (k : Nat) : List (Tag k) :=
  (finEnum k).flatMap fun i =>
    (funEnum [false, true] k).flatMap fun b =>
      (funEnum [Trit.zero, Trit.one, Trit.two] k).map (makeTag i b)

private theorem mem_tagEnum (a : Tag k) : a ∈ tagEnum k := by
  apply List.mem_flatMap.mpr
  refine ⟨a.i, mem_finEnum a.i, List.mem_flatMap.mpr ?_⟩
  refine ⟨a.b, mem_funEnum (fun x => by cases x <;> simp) a.b, List.mem_map.mpr ?_⟩
  exact ⟨a.r, mem_funEnum (fun x => by cases x <;> simp) a.r, makeTag_self a⟩

private def words {α : Type} (s : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => s.flatMap fun a => (words s n).map (List.cons a)

private theorem mem_words {α : Type} {s xs : List α} (h : ∀ a ∈ xs, a ∈ s) :
    xs ∈ words s xs.length := by
  induction xs with
  | nil => simp [words]
  | cons a xs ih =>
    change a :: xs ∈ s.flatMap (fun b => (words s xs.length).map (List.cons b))
    exact List.mem_flatMap.mpr
      ⟨a, h a (by simp), List.mem_map.mpr
        ⟨xs, ih (fun b hb => h b (List.mem_cons.mpr (Or.inr hb))), rfl⟩⟩

private def picks {α β : Type} (xs : List α) (P : α → β → Prop) : List β :=
  xs.flatMap fun a => if h : ∃ b, P a b then [Classical.choose h] else []

private theorem picks_sound {α β : Type} {xs : List α} {P : α → β → Prop}
    {b : β} (hb : b ∈ picks xs P) : ∃ a ∈ xs, P a b := by
  unfold picks at hb
  obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hb
  by_cases h : ∃ c, P a c
  · rw [dite_eq_left h] at hb
    have he : b = Classical.choose h := by simpa using hb
    exact ⟨a, ha, he.symm ▸ Classical.choose_spec h⟩
  · rw [dite_eq_right h] at hb
    simp at hb

private theorem picks_complete {α β : Type} {xs : List α} {P : α → β → Prop}
    {a : α} (ha : a ∈ xs) (h : ∃ b, P a b) :
    ∃ b ∈ picks xs P, P a b := by
  refine ⟨Classical.choose h, ?_, Classical.choose_spec h⟩
  apply List.mem_flatMap.mpr
  exact ⟨a, ha, by rw [dite_eq_left h]; simp⟩

private def facetEnum (k : Nat) : List (Facet k) :=
  picks (words (tagEnum k) k) (fun xs F => F.tags = xs)

private theorem facet_same {F G : Facet k} (h : F.tags = G.tags) : F = G := by
  cases F with
  | mk xs hl ho hc =>
    cases G with
    | mk ys gl go gc =>
      change xs = ys at h
      subst ys
      rfl

private theorem mem_facetEnum (F : Facet k) : F ∈ facetEnum k := by
  have hm := mem_words (xs := F.tags) (fun a _ => mem_tagEnum a)
  rw [F.len] at hm
  obtain ⟨G, hG, he⟩ := picks_complete (P := fun xs (F : Facet k) => F.tags = xs)
    hm ⟨F, rfl⟩
  exact facet_same he ▸ hG

inductive Point (k : Nat) where
  | tag : Tag k → Point k
  | coord : Fin k → Point k
  | anchor : Bool → Point k

def U : Point k → Point k → Prop
  | .tag a, z => z = .tag a ∨ z = .coord a.i
  | .coord _, _ => True
  | .anchor _, _ => True

theorem reflexive_U (x : Point k) : U x x := by
  cases x with
  | tag a => exact Or.inl rfl
  | coord i => trivial
  | anchor s => trivial

private theorem finite_points (k : Nat) : ∃ xs : List (Point k), ∀ x, x ∈ xs := by
  refine ⟨(tagEnum k).map Point.tag ++ ((finEnum k).map Point.coord ++
    [Point.anchor false, Point.anchor true]), ?_⟩
  intro x
  cases x with
  | tag a =>
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a, mem_tagEnum a, rfl⟩))
  | coord i =>
    exact List.mem_append.mpr (Or.inr (List.mem_append.mpr
      (Or.inl (List.mem_map.mpr ⟨i, mem_finEnum i, rfl⟩))))
  | anchor s =>
    exact List.mem_append.mpr (Or.inr (List.mem_append.mpr
      (Or.inr (by cases s <;> simp))))

def Facet.chosen (F : Facet k) (i : Fin k) : Tag k :=
  Classical.choose (F.covers i)

def eval (F : Facet k) : Point k → Bool
  | .tag a => if a ∈ F.tags then a.sign else !((F.chosen a.i).sign)
  | .coord i => (F.chosen i).sign
  | .anchor s => s

def H (k : Nat) (h : Point k → Bool) : Prop := ∃ F : Facet k, h = eval F

private theorem finite_hypotheses (k : Nat) :
    ∃ hs : List (Point k → Bool), ∀ h, H k h ↔ h ∈ hs := by
  refine ⟨(facetEnum k).map eval, ?_⟩
  intro h
  constructor
  · rintro ⟨F, rfl⟩
    exact List.mem_map.mpr ⟨F, mem_facetEnum F, rfl⟩
  · intro hh
    obtain ⟨F, _, he⟩ := List.mem_map.mp hh
    exact ⟨F, he.symm⟩

abbrev Example (k : Nat) := Point k × Bool

def tagged (a : Tag k) : Example k := (.tag a, a.sign)

private theorem tagged_inj {a b : Tag k} (h : tagged a = tagged b) : a = b :=
  Point.tag.inj (congrArg Prod.fst h)

def Robust (h : Point k → Bool) (e : Example k) : Prop :=
  ∀ z, U e.1 z → h z = e.2

theorem robust_iff (F : Facet k) (e : Example k) :
    Robust (eval F) e ↔ ∃ a ∈ F.tags, e = tagged a := by
  constructor
  · intro h
    rcases e with ⟨p, y⟩
    cases p with
    | tag a =>
      have hcenter : eval F (.tag a) = y := h (.tag a) (Or.inl rfl)
      have hcoord : (F.chosen a.i).sign = y := h (.coord a.i) (Or.inr rfl)
      by_cases ha : a ∈ F.tags
      · have hy : a.sign = y := by simpa [eval, ha] using hcenter
        exact ⟨a, ha, congrArg (fun s => (Point.tag a, s)) hy.symm⟩
      · have hn : Bool.not (F.chosen a.i).sign = y := by simpa only [eval, ite_eq_right ha] using hcenter
        rw [hcoord] at hn
        cases y <;> cases hn
    | coord i =>
      have h0 : false = y := h (.anchor false) trivial
      have h1 : true = y := h (.anchor true) trivial
      cases h0.trans h1.symm
    | anchor s =>
      have h0 : false = y := h (.anchor false) trivial
      have h1 : true = y := h (.anchor true) trivial
      cases h0.trans h1.symm
  · rintro ⟨a, ha, rfl⟩ z hz
    have hc := Classical.choose_spec (F.covers a.i)
    have he : F.chosen a.i = a := same_coord F.ordered hc.1 ha hc.2
    change z = Point.tag a ∨ z = Point.coord a.i at hz
    rcases hz with rfl | rfl
    · simp [tagged, eval, ha]
    · change (F.chosen a.i).sign = a.sign
      rw [he]

abbrev Bag (k : Nat) := Example k → Nat

def add (m : Bag k) (e : Example k) : Bag k :=
  fun x => m x + if x = e then 1 else 0

def counts : List (Example k) → Bag k
  | [] => fun _ => 0
  | e :: xs => add (counts xs) e

private theorem add_pos (m : Bag k) (e : Example k) : 0 < add m e e := by
  simp [add]


private theorem le_add_at (m : Bag k) (e x : Example k) : m x ≤ add m e x := by
  unfold add
  omega

private theorem counts_pos {xs : List (Example k)} {e : Example k} :
    0 < counts xs e ↔ e ∈ xs := by
  induction xs with
  | nil => simp [counts]
  | cons a xs ih =>
    by_cases h : e = a
    · subst e
      exact iff_of_true (add_pos _ _) (by simp)
    · simp [counts, add, h, ih]

private theorem counts_append (xs ys : List (Example k)) (e : Example k) :
    counts (xs ++ ys) e = counts xs e + counts ys e := by
  induction xs with
  | nil => simp [counts]
  | cons a xs ih =>
    change add (counts (xs ++ ys)) a e = add (counts xs) a e + counts ys e
    simp only [add, ih]
    omega

private theorem counts_insert (xs ys : List (Example k)) (e : Example k) :
    counts (xs ++ e :: ys) = add (counts (xs ++ ys)) e := by
  funext x
  simp only [counts_append, counts, add]
  omega

def Size (n : Nat) (m : Bag k) : Prop :=
  ∃ xs : List (Example k), xs.length = n ∧ m = counts xs

def Realized (m : Bag k) : Prop :=
  ∃ h, H k h ∧ ∀ e, 0 < m e → Robust h e

def Supports (F : Facet k) (m : Bag k) : Prop :=
  ∀ e, 0 < m e → ∃ a ∈ F.tags, e = tagged a

theorem realized_iff (m : Bag k) : Realized m ↔ ∃ F : Facet k, Supports F m := by
  constructor
  · rintro ⟨h, hH, hh⟩
    rcases hH with ⟨F, rfl⟩
    exact ⟨F, fun e he => (robust_iff F e).mp (hh e he)⟩
  · rintro ⟨F, hF⟩
    exact ⟨eval F, ⟨F, rfl⟩, fun e he => (robust_iff F e).mpr (hF e he)⟩

private theorem supported_tag {F : Facet k} {m : Bag k} (h : Supports F m)
    {a : Tag k} (ha : 0 < m (tagged a)) : a ∈ F.tags := by
  obtain ⟨b, hb, he⟩ := h _ ha
  exact tagged_inj he ▸ hb |> fun _ => by
    have hab := tagged_inj he
    simpa only [hab] using hb

def facetBag (F : Facet k) : Bag k := counts (F.tags.map tagged)

private theorem facet_realized (F : Facet k) : Realized (facetBag F) := by
  apply (realized_iff _).mpr
  refine ⟨F, ?_⟩
  intro e he
  obtain ⟨a, ha, h⟩ := List.mem_map.mp (counts_pos.mp he)
  exact ⟨a, ha, h.symm⟩

structure Edge (k : Nat) where
  base : Bag k
  neg : Example k
  pos : Example k
  witness : Point k
  finiteBase : ∃ xs, base = counts xs
  negSign : neg.2 = false
  posSign : pos.2 = true
  negOverlap : U neg.1 witness
  posOverlap : U pos.1 witness

def Edge.left (e : Edge k) : Bag k := add e.base e.neg
def Edge.right (e : Edge k) : Bag k := add e.base e.pos

private theorem different_labels {x y : Example k} {s t : Bool}
    (hx : x.2 = s) (hy : y.2 = t) (hn : s ≠ t) : x ≠ y :=
  fun h => hn (hx.symm.trans ((congrArg Prod.snd h).trans hy))

theorem Edge.indexed {e f : Edge k} (hl : e.left = f.left)
    (hr : e.right = f.right) (hz : e.witness = f.witness) : e = f := by
  have hm : e.base = f.base := by
    funext x
    cases hx : x.2 with
    | false =>
      have he := different_labels hx e.posSign (by decide)
      have hf := different_labels hx f.posSign (by decide)
      simpa [Edge.right, add, he, hf] using congrFun hr x
    | true =>
      have he := different_labels hx e.negSign (by decide)
      have hf := different_labels hx f.negSign (by decide)
      simpa [Edge.left, add, he, hf] using congrFun hl x
  have hn : e.neg = f.neg := by
    by_cases h : e.neg = f.neg
    · exact h
    · have hh : e.base e.neg + 1 = f.base e.neg := by
        simpa [Edge.left, add, h] using congrFun hl e.neg
      rw [← hm] at hh
      omega
  have hp : e.pos = f.pos := by
    by_cases h : e.pos = f.pos
    · exact h
    · have hh : e.base e.pos + 1 = f.base e.pos := by
        simpa [Edge.right, add, h] using congrFun hr e.pos
      rw [← hm] at hh
      omega
  cases e with
  | mk em en ep ez ef enl epl eu ev =>
    cases f with
    | mk fm fn fp fz ff fnl fpl fu fv =>
      change em = fm at hm
      change en = fn at hn
      change ep = fp at hp
      change ez = fz at hz
      subst fm
      subst fn
      subst fp
      subst fz
      rfl

structure Graph (k n : Nat) where
  vertices : List (Bag k)
  edges : List (Edge k)
  valid : ∀ v ∈ vertices, Size n v ∧ Realized v
  endpoints : ∀ e ∈ edges, e.left ∈ vertices ∧ e.right ∈ vertices

def Incident (G : Graph k n) (v : Bag k) (x : Example k) : Prop :=
  ∃ e ∈ G.edges, (v = e.left ∧ x = e.neg) ∨ (v = e.right ∧ x = e.pos)

def Orientation (G : Graph k n) := (e : Edge k) → e ∈ G.edges → Bool

def Outgoing (G : Graph k n) (o : Orientation G) (v : Bag k)
    (x : Example k) : Prop :=
  ∃ (e : Edge k) (he : e ∈ G.edges),
    (v = e.left ∧ x = e.neg ∧ o e he = false) ∨
    (v = e.right ∧ x = e.pos ∧ o e he = true)

def Full (k n : Nat) : Prop :=
  ∃ G : Graph k n, (∃ v, v ∈ G.vertices) ∧ ∀ v ∈ G.vertices,
    ∃ xs : List (Example k), xs.Nodup ∧ xs.length = n ∧
      ∀ x ∈ xs, Incident G v x

def Hard (k n : Nat) : Prop :=
  ∃ G : Graph k n, ∀ o : Orientation G, ∃ v ∈ G.vertices,
    ∃ xs : List (Example k), xs.Nodup ∧ n ≤ 3 * xs.length ∧
      ∀ x ∈ xs, Outgoing G o v x

private theorem split_mem {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ pre post, xs = pre ++ x :: post := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with he | h
    · subst a
      exact ⟨[], xs, rfl⟩
    · obtain ⟨pre, post, he⟩ := ih h
      exact ⟨a :: pre, post, congrArg (List.cons a) he⟩

private theorem mem_insert {α : Type} (pre : List α) {post : List α}
    {a x : α} (h : a ∈ pre ++ post) : a ∈ pre ++ x :: post := by
  apply List.mem_append.mpr
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_cons.mpr (Or.inr h))

private theorem pairwise_delete {α : Type} {R : α → α → Prop}
    (pre : List α) {x : α} {post : List α}
    (h : (pre ++ x :: post).Pairwise R) : (pre ++ post).Pairwise R := by
  induction pre with
  | nil => exact (List.pairwise_cons.mp h).2
  | cons a pre ih =>
    have hp := List.pairwise_cons.mp h
    exact List.pairwise_cons.mpr ⟨fun b hb => hp.1 b (mem_insert pre hb), ih hp.2⟩

private theorem not_mem_deleted {α : Type} (pre : List α) {x : α}
    {post : List α} (h : (pre ++ x :: post).Nodup) : x ∉ pre ++ post := by
  induction pre with
  | nil => exact (List.nodup_cons.mp h).1
  | cons a pre ih =>
    have hp := List.nodup_cons.mp h
    intro hx
    rcases List.mem_cons.mp hx with he | hx
    · subst a
      exact hp.1 (List.mem_append.mpr (Or.inr (by simp)))
    · exact ih hp.2 hx

private def SwapSpec (F : Facet k) (a : Tag k) (e : Edge k) : Prop :=
  ∃ G : Facet k,
    (e.left = facetBag F ∧ e.right = facetBag G ∧ e.neg = tagged a) ∨
    (e.right = facetBag F ∧ e.left = facetBag G ∧ e.pos = tagged a)

private theorem swap_exists (F : Facet k) (a : Tag k) (ha : a ∈ F.tags) :
    ∃ e, SwapSpec F a e := by
  obtain ⟨pre, post, hs⟩ := split_mem ha
  let rest := pre ++ post
  have hp : (pre ++ a :: post).Pairwise Fits := by rw [← hs]; exact F.ordered
  have ho : rest.Pairwise Fits := pairwise_delete pre hp
  have ha0 : a ∉ rest := not_mem_deleted pre (ordered_nodup hp)
  have hsub : ∀ c ∈ rest, c ∈ F.tags := by
    intro c hc
    rw [hs]
    exact mem_insert pre hc
  have hf : ∀ c ∈ rest, c.i ≠ a.i := by
    intro c hc he
    have hca := same_coord F.ordered (hsub c hc) ha he
    subst c
    exact ha0 hc
  let b := extendTag a.i (!a.sign) rest
  have hbi : b.i = a.i := rfl
  have hbs : b.sign = !a.sign := extend_sign a.i (!a.sign) rest
  have hlen : (rest ++ [b]).length = k := by
    have hl := F.len
    rw [hs] at hl
    simp only [rest, List.length_append, List.length_cons, List.length_nil] at hl ⊢
    omega
  have hcov : ∀ j, ∃ c ∈ rest ++ [b], c.i = j := by
    intro j
    by_cases hj : j = a.i
    · subst j
      exact ⟨b, List.mem_append.mpr (Or.inr (by simp)), hbi⟩
    · obtain ⟨c, hc, he⟩ := F.covers j
      rw [hs] at hc
      have hcr : c ∈ rest := by
        rcases List.mem_append.mp hc with hc | hc
        · exact List.mem_append.mpr (Or.inl hc)
        · rcases List.mem_cons.mp hc with hca | hc
          · subst c
            exact False.elim (hj he.symm)
          · exact List.mem_append.mpr (Or.inr hc)
      exact ⟨c, List.mem_append.mpr (Or.inl hcr), he⟩
  let G : Facet k := ⟨rest ++ [b], hlen,
    pairwise_snoc ho (fun c hc => fits_extend ho hf (!a.sign) hc), hcov⟩
  let m := counts (rest.map tagged)
  have hag : facetBag F = add m (tagged a) := by
    simpa [facetBag, hs, m, rest, List.map_append] using
      counts_insert (pre.map tagged) (post.map tagged) (tagged a)
  have hbg : facetBag G = add m (tagged b) := by
    change counts ((rest ++ [b]).map tagged) = add (counts (rest.map tagged)) (tagged b)
    simpa [List.map_append] using counts_insert (rest.map tagged) [] (tagged b)
  cases h : a.sign with
  | false =>
    have ht : b.sign = true := by simpa [h] using hbs
    let e : Edge k := ⟨m, tagged a, tagged b, .coord a.i, ⟨_, rfl⟩, h, ht,
      Or.inr rfl, Or.inr (congrArg Point.coord hbi.symm)⟩
    exact ⟨e, G, Or.inl ⟨hag.symm, hbg.symm, rfl⟩⟩
  | true =>
    have ht : b.sign = false := by simpa [h] using hbs
    let e : Edge k := ⟨m, tagged b, tagged a, .coord a.i, ⟨_, rfl⟩, ht, h,
      Or.inr (congrArg Point.coord hbi.symm), Or.inr rfl⟩
    exact ⟨e, G, Or.inr ⟨hag.symm, hbg.symm, rfl⟩⟩

private theorem facet_vertex (F : Facet k) :
    facetBag F ∈ (facetEnum k).map facetBag :=
  List.mem_map.mpr ⟨F, mem_facetEnum F, rfl⟩

private def fullGraph (k : Nat) : Graph k k where
  vertices := (facetEnum k).map facetBag
  edges := (facetEnum k).flatMap (fun F => picks F.tags (SwapSpec F))
  valid := by
    intro v hv
    obtain ⟨F, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨⟨F.tags.map tagged, by simp [F.len], rfl⟩, facet_realized F⟩
  endpoints := by
    intro e he
    obtain ⟨F, _, he⟩ := List.mem_flatMap.mp he
    obtain ⟨a, _, G, hh⟩ := picks_sound he
    rcases hh with ⟨hl, hr, _⟩ | ⟨hr, hl, _⟩
    · exact ⟨hl.symm ▸ facet_vertex F, hr.symm ▸ facet_vertex G⟩
    · exact ⟨hl.symm ▸ facet_vertex G, hr.symm ▸ facet_vertex F⟩

theorem full_lower (k : Nat) : Full k k := by
  obtain ⟨F₀⟩ := facet_exists k
  refine ⟨fullGraph k, ⟨facetBag F₀, facet_vertex F₀⟩, ?_⟩
  intro v hv
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hv
  refine ⟨F.tags.map tagged, nodup_map_inj tagged tagged_inj (ordered_nodup F.ordered),
    by simp [F.len], ?_⟩
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨e, he, G, hs⟩ := picks_complete ha (swap_exists F a ha)
  refine ⟨e, List.mem_flatMap.mpr ⟨F, hF, he⟩, ?_⟩
  rcases hs with ⟨hl, _, hn⟩ | ⟨hr, _, hp⟩
  · exact Or.inl ⟨hl.symm, hn.symm⟩
  · exact Or.inr ⟨hr.symm, hp.symm⟩

private theorem length_le_cover {α : Type} {xs ys : List α} (hn : xs.Nodup)
    (h : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have hp := List.nodup_cons.mp hn
    obtain ⟨pre, post, he⟩ := split_mem (h a (by simp))
    subst ys
    have hs : ∀ b ∈ xs, b ∈ pre ++ post := by
      intro b hb
      have hm := h b (List.mem_cons.mpr (Or.inr hb))
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append.mpr (Or.inl hm)
      · rcases List.mem_cons.mp hm with hba | hm
        · subst b
          exact False.elim (hp.1 hb)
        · exact List.mem_append.mpr (Or.inr hm)
    have hh := ih hp.2 hs
    simp only [List.length_cons, List.length_append] at hh ⊢
    omega

private theorem incident_present {G : Graph k n} {v : Bag k} {x : Example k}
    (h : Incident G v x) : 0 < v x := by
  rcases h with ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact add_pos e.base e.neg
  · exact add_pos e.base e.pos

theorem full_upper {k n : Nat} (h : Full k n) : n ≤ k := by
  obtain ⟨G, ⟨v, hv⟩, hh⟩ := h
  obtain ⟨F, hF⟩ := (realized_iff _).mp (G.valid v hv).2
  obtain ⟨xs, hn, hl, hi⟩ := hh v hv
  have hc : ∀ x ∈ xs, x ∈ F.tags.map tagged := by
    intro x hx
    obtain ⟨a, ha, he⟩ := hF x (incident_present (hi x hx))
    exact List.mem_map.mpr ⟨a, ha, he.symm⟩
  have hle := length_le_cover hn hc
  simpa only [hl, List.length_map, F.len] using hle

private theorem last_where {α : Type} {R : α → α → Prop} {xs : List α}
    (ho : xs.Pairwise R) (P : α → Prop) (h : ∃ a ∈ xs, P a) :
    ∃ t ∈ xs, P t ∧ ∀ a ∈ xs, P a → a ≠ t → R a t := by
  induction xs with
  | nil =>
    obtain ⟨a, ha, _⟩ := h
    simp at ha
  | cons x xs ih =>
    have hp := List.pairwise_cons.mp ho
    by_cases ht : ∃ a ∈ xs, P a
    · obtain ⟨t, ht, hpt, hm⟩ := ih hp.2 ht
      refine ⟨t, List.mem_cons.mpr (Or.inr ht), hpt, ?_⟩
      intro a ha hpa hne
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hp.1 t ht
      · exact hm a ha hpa hne
    · obtain ⟨a, ha, hpa⟩ := h
      have hpx : P x := by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hpa
        · exact False.elim (ht ⟨a, ha, hpa⟩)
      refine ⟨x, by simp, hpx, ?_⟩
      intro b hb hpb hne
      rcases List.mem_cons.mp hb with he | hb
      · exact False.elim (hne he)
      · exact False.elim (ht ⟨b, hb, hpb⟩)

def Mark (m : Bag k) (a : Tag k) : Prop :=
  0 < m (tagged a) ∧
    ∀ b : Tag k, 0 < m (tagged b) → b ≠ a → Later a b

def Marked (m : Bag k) (e : Example k) : Prop :=
  ∃ a, e = tagged a ∧ Mark m a

private theorem latest {m : Bag k} (hm : Realized m) (hn : ∃ e, 0 < m e) :
    ∃ t, Mark m t ∧
      ∀ a : Tag k, 0 < m (tagged a) → a ≠ t → Fits a t := by
  obtain ⟨F, hF⟩ := (realized_iff m).mp hm
  have hex : ∃ a ∈ F.tags, 0 < m (tagged a) := by
    obtain ⟨e, he⟩ := hn
    obtain ⟨a, ha, rfl⟩ := hF e he
    exact ⟨a, ha, he⟩
  obtain ⟨t, _, ht, hh⟩ := last_where F.ordered (fun a => 0 < m (tagged a)) hex
  have hp : ∀ a : Tag k, 0 < m (tagged a) → a ≠ t → Fits a t :=
    fun a ha hne => hh a (supported_tag hF ha) ha hne
  exact ⟨t, ⟨ht, fun a ha hne => (hp a ha hne).1⟩, hp⟩

private theorem marked_unique {m : Bag k} {x y : Example k}
    (hx : Marked m x) (hy : Marked m y) : x = y := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  by_cases h : a = b
  · exact congrArg tagged h
  · exact False.elim (later_asymm (ha.2 b hb.1 (Ne.symm h)) (hb.2 a ha.1 h))

private theorem overlap_coord {a b : Tag k} {z : Point k} (hne : a ≠ b)
    (ha : U (.tag a) z) (hb : U (.tag b) z) : a.i = b.i := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact False.elim (hne (Point.tag.inj (ha.symm.trans hb)))
  · cases ha.symm.trans hb
  · cases ha.symm.trans hb
  · exact Point.coord.inj (ha.symm.trans hb)

private theorem edge_marked (e : Edge k) (hl : Realized e.left)
    (hr : Realized e.right) : Marked e.left e.neg ∨ Marked e.right e.pos := by
  by_cases hma : Marked e.left e.neg
  · exact Or.inl hma
  by_cases hmb : Marked e.right e.pos
  · exact Or.inr hmb
  exfalso
  obtain ⟨F, hF⟩ := (realized_iff _).mp hl
  obtain ⟨G, hG⟩ := (realized_iff _).mp hr
  obtain ⟨a, _, ha⟩ := hF e.neg (add_pos e.base e.neg)
  obtain ⟨b, _, hb⟩ := hG e.pos (add_pos e.base e.pos)
  have hsa : a.sign = false := (congrArg Prod.snd ha).symm.trans e.negSign
  have hsb : b.sign = true := (congrArg Prod.snd hb).symm.trans e.posSign
  have hab : a ≠ b := by
    intro h
    subst b
    cases hsa.symm.trans hsb
  have hua : U (.tag a) e.witness := by simpa only [ha, tagged] using e.negOverlap
  have hub : U (.tag b) e.witness := by simpa only [hb, tagged] using e.posOverlap
  have hi := overlap_coord hab hua hub
  have hap : 0 < e.left (tagged a) := ha ▸ add_pos e.base e.neg
  have hbp : 0 < e.right (tagged b) := hb ▸ add_pos e.base e.pos
  obtain ⟨u, hu, hup⟩ := latest hl ⟨_, hap⟩
  obtain ⟨v, hv, hvp⟩ := latest hr ⟨_, hbp⟩
  have hau : a ≠ u := by
    intro h
    subst u
    exact hma ⟨a, ha, hu⟩
  have hbv : b ≠ v := by
    intro h
    subst v
    exact hmb ⟨b, hb, hv⟩
  have hus : 0 < e.base (tagged u) := by
    have hn : tagged u ≠ e.neg := fun h => hau.symm (tagged_inj (h.trans ha))
    simpa [Edge.left, add, hn] using hu.1
  have hvs : 0 < e.base (tagged v) := by
    have hn : tagged v ≠ e.pos := fun h => hbv.symm (tagged_inj (h.trans hb))
    simpa [Edge.right, add, hn] using hv.1
  have hur : 0 < e.right (tagged u) :=
    Nat.lt_of_lt_of_le hus (le_add_at e.base e.pos _)
  have hvl : 0 < e.left (tagged v) :=
    Nat.lt_of_lt_of_le hvs (le_add_at e.base e.neg _)
  have huv : u = v := by
    by_cases h : u = v
    · exact h
    · exact False.elim (later_asymm (hu.2 v hvl (Ne.symm h)) (hv.2 u hur h))
  have hA := (hup a hap hau).2
  have hB := (hvp b hbp hbv).2
  rw [← huv, ← hi, hsb] at hB
  rw [hsa] at hA
  cases hA.symm.trans hB

private def markOrientation (G : Graph k n) : Orientation G :=
  fun e _ => if Marked e.left e.neg then false else true

private theorem outgoing_marked {G : Graph k n} {v : Bag k} {x : Example k}
    (h : Outgoing G (markOrientation G) v x) : Marked v x := by
  obtain ⟨e, he, hh⟩ := h
  rcases hh with ⟨rfl, rfl, ht⟩ | ⟨rfl, rfl, ht⟩
  · by_cases hm : Marked e.left e.neg
    · exact hm
    · have hc : true = false := by simpa only [markOrientation, ite_eq_right hm] using ht
      cases hc
  · have hv := G.endpoints e he
    rcases edge_marked e (G.valid e.left hv.1).2 (G.valid e.right hv.2).2 with hm | hm
    · have hc : false = true := by simpa only [markOrientation, ite_eq_left hm] using ht
      cases hc
    · exact hm

private theorem length_le_one {α : Type} {xs : List α} (hn : xs.Nodup)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, a = b) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b xs =>
      have hab := h a (by simp) b (by simp)
      exact False.elim ((List.nodup_cons.mp hn).1 (List.mem_cons.mpr (Or.inl hab)))

theorem hard_upper {k n : Nat} (h : Hard k n) : n ≤ 3 := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨v, _, xs, hn, hl, ho⟩ := hG (markOrientation G)
  have hh := length_le_one hn (fun a ha b hb =>
    marked_unique (outgoing_marked (ho a ha)) (outgoing_marked (ho b hb)))
  omega

private theorem singleton_realized {m : Bag k} {x : Example k}
    (hm : Realized m) (hx : 0 < m x) : Realized (counts [x]) := by
  obtain ⟨h, hH, hr⟩ := hm
  refine ⟨h, hH, ?_⟩
  intro y hy
  have he : y = x := by simpa using counts_pos.mp hy
  subst y
  exact hr x hx

theorem hard_one {k : Nat} (hk : 1 ≤ k) : Hard k 1 := by
  obtain ⟨F⟩ := facet_exists k
  obtain ⟨a, ha, _⟩ := F.covers ⟨0, hk⟩
  obtain ⟨e, J, he⟩ := swap_exists F a ha
  have hends : Realized e.left ∧ Realized e.right := by
    rcases he with ⟨hl, hr, _⟩ | ⟨hr, hl, _⟩
    · rw [hl, hr]
      exact ⟨facet_realized F, facet_realized J⟩
    · rw [hl, hr]
      exact ⟨facet_realized J, facet_realized F⟩
  let s : Edge k := { e with base := counts [], finiteBase := ⟨[], rfl⟩ }
  let G : Graph k 1 := {
    vertices := [s.left, s.right]
    edges := [s]
    valid := by
      intro v hv
      have hh : v = s.left ∨ v = s.right := by simpa using hv
      rcases hh with rfl | rfl
      · exact ⟨⟨[e.neg], rfl, rfl⟩, singleton_realized hends.1 (add_pos e.base e.neg)⟩
      · exact ⟨⟨[e.pos], rfl, rfl⟩, singleton_realized hends.2 (add_pos e.base e.pos)⟩
    endpoints := by
      intro f hf
      have hh : f = s := by simpa using hf
      subst f
      simp
  }
  refine ⟨G, ?_⟩
  intro o
  have hs : s ∈ G.edges := by change s ∈ [s]; simp
  cases ht : o s hs with
  | false =>
    refine ⟨s.left, ?_, [s.neg], by simp, by simp, ?_⟩
    · change s.left ∈ [s.left, s.right]
      simp
    · intro x hx
      have hh : x = s.neg := by simpa using hx
      exact ⟨s, hs, Or.inl ⟨rfl, hh, ht⟩⟩
  | true =>
    refine ⟨s.right, ?_, [s.pos], by simp, by simp, ?_⟩
    · change s.right ∈ [s.left, s.right]
      simp
    · intro x hx
      have hh : x = s.pos := by simpa using hx
      exact ⟨s, hs, Or.inr ⟨rfl, hh, ht⟩⟩

def D (k : Nat) : Nat :=
  if Hard k 3 then 3 else if Hard k 2 then 2 else if Hard k 1 then 1 else 0

private theorem D_max {k : Nat} (hk : 1 ≤ k) :
    1 ≤ D k ∧ D k ≤ 3 ∧ Hard k (D k) ∧ (∀ n, Hard k n → n ≤ D k) := by
  have h1 := hard_one hk
  by_cases h3 : Hard k 3
  · rw [D, ite_eq_left h3]
    exact ⟨by decide, by decide, h3, fun _ h => hard_upper h⟩
  by_cases h2 : Hard k 2
  · rw [D, ite_eq_right h3, ite_eq_left h2]
    refine ⟨by decide, by decide, h2, ?_⟩
    intro n hn
    have hu := hard_upper hn
    by_cases he : n = 3
    · subst n
      exact False.elim (h3 hn)
    · omega
  · rw [D, ite_eq_right h3, ite_eq_right h2, ite_eq_left h1]
    refine ⟨by decide, by decide, h1, ?_⟩
    intro n hn
    have hu := hard_upper hn
    by_cases he : n = 3
    · subst n
      exact False.elim (h3 hn)
    by_cases he' : n = 2
    · subst n
      exact False.elim (h2 hn)
    · omega

theorem main_theorem :
    (∀ k : Nat, 1 ≤ k →
      (∃ xs : List (Point k), ∀ x, x ∈ xs) ∧
      (∃ hs : List (Point k → Bool), ∀ h, H k h ↔ h ∈ hs) ∧
      (∀ x : Point k, U x x) ∧
      Full k k ∧ (∀ n, Full k n → n ≤ k) ∧
      1 ≤ D k ∧ D k ≤ 3 ∧ Hard k (D k) ∧ (∀ n, Hard k n → n ≤ D k)) ∧
    (∀ B k : Nat, 3 * B < k → B * D k < k) := by
  constructor
  · intro k hk
    exact ⟨finite_points k, finite_hypotheses k, reflexive_U,
      full_lower k, fun _ h => full_upper h, D_max hk⟩
  · intro B k h
    have hk : 1 ≤ k := by omega
    calc
      B * D k ≤ B * 3 := Nat.mul_le_mul_left B (D_max hk).2.1
      _ = 3 * B := Nat.mul_comm B 3
      _ < k := h

end

end RobustPacSeparation
