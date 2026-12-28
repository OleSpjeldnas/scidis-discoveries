import ScalarMpc.ScanCounters
namespace ScalarMpc.Register.Scan
open Classical Function Source Source.Cmd
noncomputable section
namespace Layout

inductive Cell where
  | main (i : ℕ)
  | aux (i : ℕ)
  | tmp

def width (B : ℕ) := 2*B + 4

def raw : Cell → ℕ
  | .main i => 2*i+2
  | .aux i => 2*i+3
  | .tmp => 1

lemma raw_inj : Injective raw := by
  intro a b h
  cases a <;> cases b <;> simp only [raw] at h <;> first | rfl | omega | (congr 1; omega)

/-- Swap main register 1 with the first physical gap. All legal
addresses fit below the swap, including both banks and scratch. -/
def code (B : ℕ) (u : Cell) := Equiv.swap 4 (width B) (raw u)

lemma code_inj (B : ℕ) : Injective (code B) :=
  (Equiv.swap 4 (width B)).injective.comp raw_inj

@[simp] lemma ceq {B : ℕ} {i j : Cell} : code B i = code B j ↔ i = j :=
  (code_inj B).eq_iff

lemma code_pos (B : ℕ) (u : Cell) : 0 < code B u := by
  have h : 0 < raw u := by cases u <;> simp [raw]
  unfold code width
  by_cases he : raw u = 4
  · rw [he,Equiv.swap_apply_left]; omega
  by_cases he' : raw u = 2*B+4
  · rw [he',Equiv.swap_apply_right]; omega
  rw [Equiv.swap_apply_of_ne_of_ne he he']
  exact h

lemma code_le (B : ℕ) (u : Cell) (h : raw u < width B) : code B u ≤ width B := by
  by_cases he : raw u = 4
  · rw [code,he,Equiv.swap_apply_left]
  rw [code,Equiv.swap_apply_of_ne_of_ne he h.ne]
  exact h.le

lemma code_first (B : ℕ) : code B (.main 1) = width B :=
  Equiv.swap_apply_left _ _

def val (x : Reg) : Cell → ℕ
  | .main i => x.main i
  | .aux i => x.aux i
  | .tmp => x.tmp

def pack (B : ℕ) (x : Reg) (i : ℕ) : ℕ :=
  if h : ∃ u, code B u = i then val x h.choose else 0

@[simp] lemma pack_at (B : ℕ) (x : Reg) (u : Cell) : pack B x (code B u) = val x u := by
  have h : ∃ v, code B v = code B u := ⟨u,rfl⟩
  rw [pack,dite_eq_left h,code_inj B h.choose_spec]

def dec (B : ℕ) : List Cmd → ℕ
  | .consume i _ :: _ => code B (.main i)
  | .spend i _ :: _ => code B (.aux i)
  | .drain _ :: _ => code B .tmp
  | _ => 0

def inc (B : ℕ) : List Cmd → ℕ
  | .inc i :: _ => code B (.main i)
  | .tick i :: _ => code B (.aux i)
  | .mark :: _ => code B .tmp
  | _ => 0

lemma within (B : ℕ) (l : List Cmd) (h : address l < B) :
    dec B l ≤ width B ∧ inc B l ≤ width B := by
  cases l with
  | nil => simp [dec,inc]
  | cons c l =>
    cases c <;> simp [address,dec,inc] at h ⊢
    all_goals apply code_le; simp only [width,raw]; omega

def next (c : Cmd) (l : List Cmd) (z : Bool) :=
  (Cmd.step c ⟨l,fun _ => bit z,fun _ => bit z,bit z⟩).pc

lemma pc (B : ℕ) (c : Cmd) (x : Reg) :
    next c x.pc (decide (0 < taken (pack B x) (dec B x.pc))) = (Cmd.step c x).pc := by
  obtain ⟨l,s,a,r⟩ := x
  cases l with
  | nil => rfl
  | cons v l =>
    cases v <;> simp only [next,dec,taken,pack_at,val,Cmd.step]
    all_goals split <;> simp_all [bit,code_pos]

lemma delta (B : ℕ) (c : Cmd) (x : Reg) (u : Cell) :
    val (Cmd.step c x) u + unitAt (code B u) (taken (pack B x) (dec B x.pc)) =
      val x u + unitAt (code B u) (inc B x.pc) := by
  have nz : code B u ≠ 0 := (code_pos ..).ne'
  obtain ⟨l,s,a,r⟩ := x
  cases l with
  | nil =>
    have hz (v : Gaps) : taken v 0 = 0 := by unfold taken; split <;> rfl
    simp only [dec,inc,hz,Cmd.step]
    cases u <;> rfl
  | cons v l =>
    cases v <;> cases u <;>
      simp [Cmd.step,dec,inc,taken,unitAt,val,nz,Function.update_apply]
    all_goals split_ifs <;> simp_all
    all_goals omega

lemma change (B : ℕ) (c : Cmd) (x : Reg) (i : ℕ) (hi : 0 < i) :
    pack B (Cmd.step c x) i + unitAt i (taken (pack B x) (dec B x.pc)) =
      pack B x i + unitAt i (inc B x.pc) := by
  by_cases h : ∃ u, code B u = i
  · obtain ⟨u,rfl⟩ := h
    rw [pack_at,pack_at]
    exact delta B c x u
  · have hn (u : Cell) : i ≠ code B u := fun e => h ⟨u,e.symm⟩
    have hd : i ≠ dec B x.pc := by
      cases x.pc with
      | nil => exact hi.ne'
      | cons p => cases p <;> first | exact hi.ne' | exact hn _
    have ha : i ≠ inc B x.pc := by
      cases x.pc with
      | nil => exact hi.ne'
      | cons p => cases p <;> first | exact hi.ne' | exact hn _
    simp only [pack,dite_eq_right h,taken,unitAt]
    split_ifs <;> omega

end Layout
end
end ScalarMpc.Register.Scan
#print axioms ScalarMpc.Register.Scan.Layout.change
