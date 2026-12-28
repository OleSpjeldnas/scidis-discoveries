import ScalarMpc.Diagonal

/-! Two-sided treatment of arbitrary real stack tails. A malformed digit and
everything beyond it decode as blanks. A preceding prefix of valid digits,
including either endpoint of a cylinder, still decodes exactly. -/
namespace ScalarMpc.Register
noncomputable section
open Filter Topology

abbrev Stream' (A : Type) := ℕ → A
def put {A : Type} (a : A) (s : Stream' A) : Stream' A
  | 0 => a
  | n+1 => s n
def cat {A : Type} : List A → Stream' A → Stream' A
  | [], s => s
  | a::l, s => put a (cat l s)
def rest {A : Type} (s : Stream' A) : Stream' A := fun n => s (n+1)
lemma put_rest {A : Type} (s : Stream' A) : put (s 0) (rest s) = s := by
  funext n; cases n <;> rfl

def unit (x : ℝ) := 0 ≤ x ∧ x ≤ 1

namespace Stack
variable {A : Type} [Fintype A]
def base (A : Type) [Fintype A] : ℚ := 2*(Fintype.card A : ℚ)+4
def dig (a : A) : ℚ := 2*(label a:ℚ)+1
def push (a : A) (x : ℝ) := (dig a+x)/(base A:ℝ)
def pushQ (a : A) (x : ℚ) := (dig a+x)/base A

lemma bpos (A : Type) [Fintype A] : 0 < base A := by unfold base; positivity
lemma bpos' (A : Type) [Fintype A] : (0:ℝ) < base A := by exact_mod_cast bpos A
lemma limits (a : A) : 1 ≤ dig a ∧ dig a+1 < base A := by
  have h : (label a:ℚ) < (Fintype.card A:ℚ) := by
    exact_mod_cast (Fintype.equivFin A a).isLt
  unfold dig base
  constructor <;> linarith [(show (0:ℚ) ≤ label a by positivity)]

lemma push_inside (a : A) {x : ℝ} (hx : unit x) : 0 < push a x ∧ push a x < 1 := by
  have hl : (1:ℝ) ≤ dig a := by exact_mod_cast (limits a).1
  have hu : (dig a:ℝ)+1 < base A := by exact_mod_cast (limits a).2
  unfold push
  exact ⟨div_pos (by linarith [hx.1]) (bpos' A),
    (div_lt_one (bpos' A)).mpr (by linarith [hx.2])⟩

lemma push_unit (a : A) {x : ℝ} (hx : unit x) : unit (push a x) :=
  ⟨(push_inside a hx).1.le,(push_inside a hx).2.le⟩

lemma pushQ_cast (a : A) (x : ℚ) : ((pushQ a x:ℚ):ℝ) = push a x := by
  simp [push,pushQ]

lemma push_strict (a : A) : StrictMono (push a) :=
  fun _ _ h => div_lt_div_of_pos_right (by linarith) (bpos' A)

lemma push_gap {a b : A} (h : label a < label b) {x y : ℝ} (hx : unit x) (hy : unit y) :
    push a x < push b y := by
  have h' : (label a:ℝ)+1 ≤ (label b:ℝ) := by exact_mod_cast h
  unfold push dig
  push_cast
  exact div_lt_div_of_pos_right (by linarith [hx.2,hy.1]) (bpos' A)

lemma push_unique {a b : A} {x y : ℝ} (hx : unit x) (hy : unit y)
    (h : push a x = push b y) : a = b ∧ x = y := by
  rcases lt_trichotomy (label a) (label b) with hi|hi|hi
  · exact False.elim ((push_gap hi hx hy).ne h)
  · have hab := label_inj hi; subst b; exact ⟨rfl,(push_strict a).injective h⟩
  · exact False.elim ((push_gap hi hy hx).ne h.symm)

def pack : List A → ℝ → ℝ
  | [] => id
  | a::l => fun x => push a (pack l x)
def packQ : List A → ℚ → ℚ
  | [] => id
  | a::l => fun x => pushQ a (packQ l x)
lemma pack_cast (l : List A) (x : ℚ) : ((packQ l x:ℚ):ℝ) = pack l x := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [packQ,pack,pushQ_cast,ih]

lemma pack_unit (l : List A) {x : ℝ} (hx : unit x) : unit (pack l x) := by
  induction l with
  | nil => exact hx
  | cons a l ih => exact push_unit _ ih

lemma pack_strict (l : List A) : StrictMono (pack l) := by
  induction l with
  | nil => exact strictMono_id
  | cons a l ih => exact (push_strict a).comp ih

def factor (l : List A) : ℚ := (base A)^l.length

lemma factor_pos (l : List A) : 0 < factor l := pow_pos (bpos A) _

lemma pack_linear (l : List A) (x : ℝ) :
    pack l x = (packQ l 0:ℝ)+x/(factor l:ℝ) := by
  rw [pack_cast,Rat.cast_zero]
  induction l with
  | nil => simp [pack,factor]
  | cons a l ih =>
    simp only [pack,push]
    rw [ih]
    simp only [factor,List.length_cons,pow_succ,Rat.cast_mul]
    ring

def cylinder (l : List A) : Band :=
  ⟨packQ l 0,packQ l 1,by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [pack_cast,pack_cast,Rat.cast_one,Rat.cast_zero]
    exact (pack_strict l).monotone zero_le_one⟩

lemma pack_mem (l : List A) {x : ℝ} (hx : unit x) : (cylinder l).has (pack l x) := by
  simp only [Band.has,cylinder,pack_cast,Rat.cast_zero,Rat.cast_one]
  exact ⟨(pack_strict l).monotone hx.1,(pack_strict l).monotone hx.2⟩

lemma unpack {l : List A} {x : ℝ} (h : (cylinder l).has x) :
    ∃ y, unit y ∧ x = pack l y := by
  let y := (x - (packQ l 0:ℝ))*(factor l:ℝ)
  have hf : (factor l:ℝ) ≠ 0 := by exact_mod_cast (factor_pos l).ne'
  have he : pack l y = x := by rw [pack_linear]; unfold y; field_simp; ring
  simp only [Band.has,cylinder,pack_cast,Rat.cast_zero,Rat.cast_one] at h
  exact ⟨y,⟨(pack_strict l).le_iff_le.mp (h.1.trans_eq he.symm),
    (pack_strict l).le_iff_le.mp (he.trans_le h.2)⟩,he.symm⟩

lemma cylinder_sep {l m : List A} (hl : l.length = m.length) (hn : l ≠ m) :
    (cylinder l).hi < (cylinder m).lo ∨ (cylinder m).hi < (cylinder l).lo := by
  suffices pack l 1 < pack m 0 ∨ pack m 1 < pack l 0 by
    simp only [cylinder]
    rw [← Rat.cast_lt (K := ℝ),← Rat.cast_lt (K := ℝ)]
    simpa only [pack_cast,Rat.cast_zero,Rat.cast_one]
  induction l generalizing m with
  | nil => exact (hn (List.length_eq_zero_iff.mp hl.symm).symm).elim
  | cons a l ih =>
    cases m with
    | nil => simp at hl
    | cons b m =>
      have h0 : unit 0 := ⟨le_rfl,zero_le_one⟩
      have h1 : unit 1 := ⟨zero_le_one,le_rfl⟩
      rcases lt_trichotomy (label a) (label b) with h|h|h
      · exact Or.inl (push_gap h (pack_unit l h1) (pack_unit m h0))
      · have e := label_inj h; subst b
        simpa only [pack,(push_strict a).lt_iff_lt] using
          ih (by simpa using hl : l.length = m.length) (by intro e; exact hn (by rw [e]))
      · exact Or.inr (push_gap h (pack_unit m h1) (pack_unit l h0))

def trunc (s : Stream' A) : ℕ → ℝ
  | 0 => 0
  | n+1 => push (s 0) (trunc (rest s) n)

lemma trunc_unit (s : Stream' A) (n : ℕ) : unit (trunc s n) := by
  induction n generalizing s with
  | zero => exact ⟨le_rfl,zero_le_one⟩
  | succ n ih => exact push_unit _ (ih _)

def enc (s : Stream' A) : ℝ := ⨆ n, trunc s n

lemma trunc_lim (s : Stream' A) : Tendsto (trunc s) atTop (𝓝 (enc s)) := by
  have hm : Monotone (trunc s) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n generalizing s with
    | zero => exact (trunc_unit s 1).1
    | succ n ih => exact (push_strict _).monotone (ih _)
  exact tendsto_atTop_ciSup hm ⟨1,by rintro _ ⟨n,rfl⟩; exact (trunc_unit _ _).2⟩

lemma enc_unit (s : Stream' A) : unit (enc s) :=
  isClosed_Icc.mem_of_tendsto (trunc_lim s) (Eventually.of_forall (trunc_unit s))

lemma enc_put (a : A) (s : Stream' A) : enc (put a s) = push a (enc s) := by
  have hp : Continuous (push a) := by unfold push; fun_prop
  exact tendsto_nhds_unique ((trunc_lim (put a s)).comp (tendsto_add_atTop_nat 1))
    ((hp.tendsto _).comp (trunc_lim s))

lemma enc_cat (l : List A) (s : Stream' A) : enc (cat l s) = pack l (enc s) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [cat,enc_put,ih,pack]

open Classical in
def split (blank : A) (x : ℝ) : A × ℝ :=
  if h : ∃ p : A × ℝ, unit p.2 ∧ x = push p.1 p.2 then h.choose else (blank,x)

lemma split_push (blank a : A) {x : ℝ} (hx : unit x) :
    split blank (push a x) = (a,x) := by
  have h : ∃ p : A × ℝ, unit p.2 ∧ push a x = push p.1 p.2 := ⟨(a,x),hx,rfl⟩
  rw [split,dite_eq_left h]
  exact Prod.ext_iff.mpr (push_unique h.choose_spec.1 hx h.choose_spec.2.symm)

def dec (blank : A) (x : ℝ) : Stream' A
  | 0 => (split blank x).1
  | n+1 => dec blank (split blank x).2 n

lemma dec_push (blank a : A) {x : ℝ} (hx : unit x) :
    dec blank (push a x) = put a (dec blank x) := by
  funext n; cases n <;> simp [dec,split_push blank a hx,put]

lemma dec_pack (blank : A) (l : List A) {x : ℝ} (hx : unit x) :
    dec blank (pack l x) = cat l (dec blank x) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [pack,dec_push blank a (pack_unit _ hx),ih,cat]

lemma dec_enc (blank : A) (s : Stream' A) : dec blank (enc s) = s := by
  funext n
  induction n generalizing s with
  | zero =>
    rw [← put_rest s,enc_put,dec_push _ _ (enc_unit _)]
    rfl
  | succ n ih =>
    rw [← put_rest s,enc_put,dec_push _ _ (enc_unit _)]
    exact ih (rest s)

/-- Exactly n blanks before the first nonblank, excluding the all-blank ray. -/
def report (b : A) : ℕ → Stream' A → Prop
  | 0, s => s 0 ≠ b
  | n+1, s => s 0 = b ∧ report b n (rest s)

def low (b : A) : ℕ → ℚ
  | 0 => (5/2)/base A
  | n+1 => pushQ b (low b n)
def high (b : A) : ℕ → ℚ
  | 0 => 1
  | n+1 => pushQ b (high b n)

def hit (b : A) (n : ℕ) (x : ℝ) := (low b n:ℝ) < x ∧ x < (high b n:ℝ)

lemma gap_unit (b : A) (n : ℕ) :
    (0:ℝ) ≤ low b n ∧ (low b n:ℝ) < high b n ∧ (high b n:ℝ) ≤ 1 := by
  induction n with
  | zero =>
    have h : (5:ℝ)/2 < base A := by unfold base; push_cast; linarith [(Nat.cast_nonneg (α := ℝ) (Fintype.card A))]
    simp only [low,high,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
    exact ⟨div_nonneg (by norm_num) (bpos' A).le,(div_lt_one (bpos' A)).mpr h,le_rfl⟩
  | succ n ih =>
    rw [low,high,pushQ_cast,pushQ_cast]
    exact ⟨(push_unit _ ⟨ih.1,ih.2.1.le.trans ih.2.2⟩).1,(push_strict _) ih.2.1,
      (push_unit _ ⟨ih.1.trans ih.2.1.le,ih.2.2⟩).2⟩

lemma hit_unit {b : A} {n : ℕ} {x : ℝ} (h : hit b n x) : unit x :=
  ⟨(gap_unit b n).1.trans h.1.le,h.2.le.trans (gap_unit b n).2.2⟩

def hitAux (b a : A) (x : ℝ) : ℕ → Prop
  | 0 => a ≠ b
  | n+1 => a=b ∧ hit b n x

lemma hit_push {b : A} (hb : label b = 0) (a : A) {x : ℝ} (hx : unit x) (n : ℕ) :
    hit b n (push a x) ↔ hitAux b a x n := by
  have hd : dig b = 1 := by simp [dig,hb]
  have hm (hne : a ≠ b) : (3:ℝ) ≤ dig a := by
    have ht : label a ≠ label b := fun e => hne (label_inj e)
    have hh : (1:ℝ) ≤ label a := by exact_mod_cast (show 1 ≤ label a by omega)
    unfold dig; push_cast; linarith
  cases n with
  | zero =>
    unfold hit; rw [hitAux]
    rw [high,low,Rat.cast_one,Rat.cast_div,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat]
    constructor
    · rintro ⟨h,_⟩ rfl
      unfold push at h
      rw [hd,Rat.cast_one] at h
      linarith [(div_lt_div_iff_of_pos_right (bpos' A)).mp h,hx.2]
    · intro h
      exact ⟨div_lt_div_of_pos_right (by linarith [hm h,hx.1]) (bpos' A), (push_inside a hx).2⟩
  | succ n =>
    unfold hit; rw [hitAux]; unfold hit
    rw [high,low,pushQ_cast,pushQ_cast]
    by_cases e : a = b
    · subst a
      simp only [(push_strict b).lt_iff_lt,true_and]
    · have hu := (gap_unit b n).2.2
      have hl : push b (high b n) < push a x := by
        unfold push
        rw [hd,Rat.cast_one]
        exact div_lt_div_of_pos_right (by linarith [hm e,hx.1]) (bpos' A)
      simp [e,not_lt.mpr hl.le]

lemma report_sound {b : A} (hb : label b = 0) (n : ℕ) (x : ℝ)
    (h : report b n (dec b x)) : hit b n x := by
  induction n generalizing x with
  | zero =>
    by_cases e : ∃ p : A × ℝ, unit p.2 ∧ x = push p.1 p.2
    · obtain ⟨⟨a,y⟩,hy,rfl⟩ := e
      rw [hit_push hb _ hy]
      rw [dec_push _ _ hy] at h
      exact h
    · simp [report,dec,split,e] at h
  | succ n ih =>
    by_cases e : ∃ p : A × ℝ, unit p.2 ∧ x = push p.1 p.2
    · obtain ⟨⟨a,y⟩,hy,rfl⟩ := e
      rw [hit_push hb _ hy]
      rw [dec_push _ _ hy,report] at h
      exact ⟨h.1,ih y h.2⟩
    · have he : rest (dec b x) = dec b x := by funext i; simp [rest,dec,split,e]
      rw [report,he] at h
      have hbad := ih x h.2
      have hnone : dec b x = fun _ => b := by
        funext i; induction i with
        | zero => simp [dec,split,e]
        | succ i ih => simpa [dec,split,e] using ih
      have hfalse : ∀ j, ¬ report b j (fun _ => b) := by
        intro j
        induction j with
        | zero => simp [report]
        | succ j hj => exact fun ht => hj ht.2
      exact (hfalse n (hnone ▸ h.2)).elim

lemma report_exact {b : A} (hb : label b = 0) (n : ℕ) (s : Stream' A) :
    hit b n (enc s) ↔ report b n s := by
  induction n generalizing s with
  | zero =>
    rw [← put_rest s,enc_put,hit_push hb _ (enc_unit _)]
    rfl
  | succ n ih =>
    rw [← put_rest s,enc_put,hit_push hb _ (enc_unit _),hitAux,ih]
    rfl

end Stack
end
end ScalarMpc.Register
