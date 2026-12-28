import UnaryPinwheelScheduling.PolyForcing
noncomputable section
open UnaryPinwheel
namespace PolyBridge.Win
open Cal
open scoped Classical
set_option maxHeartbeats 800000

variable {c : PrescribedCalendar} {p : Name c → ℕ}
structure Ordered (p : Name c → ℕ) : Prop where
  inj : Function.Injective p
  lt : ∀ x, p x < W c

lemma membership (h : Ordered p) (i : Index c) (x : Name c) :
    p x ∈ places p i ↔ i.val ≤ x.val ∧ x.val ≤ i.val + n c := by
  rw [mem_places]
  constructor
  · rintro ⟨e,he⟩;rw [← h.inj he]
    have he' := e.isLt;unfold K at he';simp only [win];omega
  · rintro ⟨a,b⟩
    exact ⟨⟨x.val-i.val,by unfold K;omega⟩,congrArg p (Fin.ext (by simp only [win];omega))⟩

def Straight (p : Name c → ℕ) := ∀ x, p x = x.val
def Reflected (p : Name c → ℕ) := ∀ x, p x + x.val = 2*n c

lemma signature {x : Name c} {v : ℕ} (hv : v < W c)
    (h : ∀ i : Index c, (i.val ≤ x.val ∧ x.val ≤ i.val+n c) ↔
      (i.val ≤ v ∧ v ≤ i.val+n c)) : v = x.val := by
  have hx := x.isLt
  unfold W at *
  have hz := h ⟨0,by unfold K;omega⟩
  simp only [Nat.zero_le,true_and,zero_add] at hz
  by_cases hl : x.val ≤ n c
  · have hl' := hz.mp hl
    have h1 := h ⟨x.val,by unfold K;omega⟩
    have h2 := h ⟨v,by unfold K;omega⟩
    simp only at h1 h2; omega
  · have hl' := mt hz.mpr hl
    have h1 := h ⟨x.val-n c,by unfold K;omega⟩
    have h2 := h ⟨v-n c,by unfold K;omega⟩
    simp only at h1 h2; omega

lemma slide (h : Ordered p) (s : Index c → Index c)
    (hs : ∀ i, places p i = Finset.Icc (s i).val ((s i).val+n c)) :
    Straight p ∨ Reflected p := by
  have mem (i : Index c) (x : Name c) :
      (i.val ≤ x.val ∧ x.val ≤ i.val + n c) ↔
      ((s i).val ≤ p x ∧ p x ≤ (s i).val+n c) := by
    rw [← membership h,hs,Finset.mem_Icc]
  have hi : Function.Injective s := by
    intro i j e
    have le (a b : Index c) (he : s a = s b) : b.val ≤ a.val := by
      let x : Name c := ⟨a.val,by have := a.isLt;unfold K at this;unfold W;omega⟩
      have hx := (mem a x).1 ⟨le_rfl,Nat.le_add_right ..⟩
      rw [he] at hx;exact ((mem b x).2 hx).1
    exact Fin.ext (le_antisymm (le j i e.symm) (le i j e))
  have adj (a b : Index c) (hb : b.val = a.val+1) :
      (s b).val = (s a).val+1 ∨ (s a).val = (s b).val+1 := by
    have ne : (s a).val ≠ (s b).val := by
      intro e; have := congrArg Fin.val (hi (Fin.ext e));omega
    have ge (i j : Index c) (hh : i.val+1 = j.val ∨ j.val+1 = i.val) :
        (s j).val ≤ (s i).val+1 := by
      by_contra bad
      have := np c
      have h0 : (s i).val ∈ places p i := by rw [hs,Finset.mem_Icc];omega
      have h1 : (s i).val+1 ∈ places p i := by rw [hs,Finset.mem_Icc];omega
      obtain ⟨e,he⟩ := mem_places.mp h0
      obtain ⟨f,hf⟩ := mem_places.mp h1
      have m0 := mem j (win c i e)
      have m1 := mem j (win c i f)
      have he' := e.isLt; have hf' := f.isLt
      unfold K at he' hf'
      rw [he] at m0;rw [hf] at m1
      simp only [win] at m0 m1
      have eq : e = f := Fin.ext (by omega)
      rw [eq,hf] at he;omega
    have := ge a b (.inl hb.symm)
    have := ge b a (.inr hb.symm)
    omega
  have hk := kp c
  rcases sliding_starts_id_or_rev (show 1 ≤ K c by omega) s hi
    (fun _ _ => adj _ _ rfl) with g|g
  · left;intro x;apply signature (h.lt x) (x:=x)
    intro i;simpa only [g] using mem i x
  · right;intro x
    have hx := h.lt x
    unfold W at hx
    have eq : 2*n c - p x = x.val := by
      apply signature (by unfold W;omega)
      intro i
      have hm := mem i x
      rw [g] at hm
      have hi := i.isLt;unfold K at hi hm;omega
    omega

variable (S : (daily c).Run p)
include S in
theorem order (h : Ordered p) : Straight p ∨ Reflected p := by
  have start (i : Index c) : ∃ a : Index c, places p i = Finset.Icc a.val (a.val+n c) := by
    obtain ⟨a,b,he⟩ := intervals S h.inj i
    have hs := size h.inj i
    rw [he,Nat.card_Icc] at hs
    unfold K at hs
    have ha : b = a+n c := by omega
    have hb : b ∈ places p i := by rw [he,Finset.mem_Icc];omega
    obtain ⟨e,hg⟩ := mem_places.mp hb
    have ht := h.lt (win c i e)
    rw [hg] at ht;unfold W at ht
    exact ⟨⟨a,by unfold K;omega⟩,ha ▸ he⟩
  choose s hs using start
  exact slide h s hs

def start := (main S).val
lemma divided (hi : Function.Injective p) (j : O c) :
    ∃ z : ℤ, S.ph (orig c j) = start S + (U c:ℤ)*z := by
  apply lift_day
  apply (res_eq (up c)).1
  exact (res_fin _ (main S)).trans (old_layer S hi j).symm

def sign (r : Bool) (t : ℤ) := if r then -t else t
def date (r : Bool) (t : ℤ) := start S + (U c:ℤ)*sign r t
def read (r : Bool) (j : O c) (t : ℤ) :=
  Function.invFun (old c) (S.atC (orig c j) (date S r t))
def decodePhase (hi : Function.Injective p) (r : Bool) (j : O c) :=
  sign r (divided S hi j).choose

lemma read_due (hi : Function.Injective p) {r : Bool} {j : O c} {t : ℤ}
    (hd : t ≡ decodePhase S hi r j [ZMOD ((oldF c).b j : ℤ)]) :
    S.Due (date S r t) (orig c j) := by
  change date S r t ≡ S.ph (orig c j) [ZMOD ((U c*(oldF c).b j:ℕ):ℤ)]
  rw [(divided S hi j).choose_spec,date,mul_mod (up c)]
  cases r
  · exact hd
  · simpa [decodePhase,sign] using hd.neg

lemma read_eq (hi : Function.Injective p) {r : Bool} {j : O c} {t : ℤ}
    (hd : t ≡ decodePhase S hi r j [ZMOD ((oldF c).b j : ℤ)]) :
    S.atC (orig c j) (date S r t) = old c (read S r j t) := by
  have h := read_due S hi hd
  obtain ⟨x,hx⟩ := at_old S h ((orig_lay S h).trans (old_layer S hi j))
  unfold read;rw [hx,Function.leftInverse_invFun (old_inj c) x]

def decode (hi : Function.Injective p) (r : Bool)
    (hr : if r then Reflected p else Straight p) : (oldF c).Run (loc c) where
  ph := decodePhase S hi r
  atC := read S r
  fixed := by
    intro j x h t
    unfold read
    rw [S.fixed _ _ (fixed_orig h),Function.leftInverse_invFun (old_inj c) x]
  inj := by
    intro t i j a b he
    have g := S.inj _ _ _ (read_due S hi a) (read_due S hi b)
      ((read_eq S hi a).trans ((congrArg (old c) he).trans (read_eq S hi b).symm))
    exact Sum.inl.inj (Sum.inl.inj g)
  asc := by
    intro j t hd
    let b := (oldF c).b j
    have hd' : t + b ≡ decodePhase S hi r j [ZMOD (b:ℤ)] := by
      apply Int.ModEq.trans _ hd;rw [Int.modEq_iff_dvd];exact ⟨-1,by ring⟩
    cases r
    · have hg := S.asc _ _ (read_due S hi hd)
      have he : date S false t + ((daily c).b (orig c j):ℤ) = date S false (t+b) := by
        change _ + ((U c*b:ℕ):ℤ) = _
        simp only [date,sign,Bool.false_eq_true,↓reduceIte,Nat.cast_mul];ring
      rw [he,read_eq S hi hd',read_eq S hi hd] at hg
      change Straight p at hr
      rw [hr,hr] at hg
      change loc c (read S false j (t+b)) + 1 ≤
        loc c (read S false j t) + 1 + (oldF c).d j at hg
      change loc c (read S false j (t+b)) ≤ _
      omega
    · have hg := S.asc _ _ (read_due S hi hd')
      have he : date S true (t+b) + ((daily c).b (orig c j):ℤ) = date S true t := by
        change _ + ((U c*b:ℕ):ℤ) = _
        simp only [date,sign,↓reduceIte,Nat.cast_mul];ring
      rw [he,read_eq S hi hd,read_eq S hi hd'] at hg
      change Reflected p at hr
      have h1 := hr (old c (read S true j t))
      have h2 := hr (old c (read S true j (t+b)))
      simp only [old] at h1 h2 hg
      change _ ≤ _ + (oldF c).d j at hg
      change loc c (read S true j (t+b)) ≤ _
      omega

theorem sound (h : Ordered p) (S : (daily c).Run p) : Nonempty (Sol c) := by
  rcases order S h with ho|ho
  · exact ⟨Board.fromFlat (decode S h.inj false ho)⟩
  · exact ⟨Board.fromFlat (decode S h.inj true ho)⟩

end PolyBridge.Win
#print axioms PolyBridge.Win.order
#print axioms PolyBridge.Win.sound
