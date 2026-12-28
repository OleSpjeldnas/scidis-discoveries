import ScalarMpc.ClockBridge

/-! Exact semantics for lists of actual phase records. No assumptions on the
incoming real registers. All list positions use the clock's own signed Bval. -/
namespace ScalarMpc.Register
open Clock ClockBridge
noncomputable section

abbrev Pt := ℝ × ℝ
abbrev Code := List LocalPhase

structure Act where
  ok : Pt → Prop
  go : Pt → Pt

def total (f : Pt → Pt) : Act := ⟨fun _ => True, f⟩
def skip := total id
def comp (a b : Act) : Act := ⟨fun x => a.ok x ∧ b.ok (a.go x), fun x => b.go (a.go x)⟩
infixr:65 " ⋙ᵣ " => comp

theorem equal {a b : Act} (ho : ∀ x, a.ok x ↔ b.ok x) (hg : ∀ x, a.go x = b.go x) :
    a = b := by
  cases a; cases b
  congr
  · exact funext fun x => propext (ho x)
  · exact funext hg

@[simp] lemma comp_skip (a : Act) : a ⋙ᵣ skip = a :=
  equal (by simp [comp, skip, total]) (fun _ => rfl)
@[simp] lemma skip_comp (a : Act) : skip ⋙ᵣ a = a :=
  equal (by simp [comp, skip, total]) (fun _ => rfl)
lemma assoc (a b c : Act) : (a ⋙ᵣ b) ⋙ᵣ c = a ⋙ᵣ b ⋙ᵣ c :=
  equal (by simp [comp, and_assoc]) (fun _ => rfl)

def eval (x : Pt) (p : QPiece) : ℝ := p.l * x.1 + p.k * x.2 + p.h

def extremum (N j : ℕ) (L : List QPiece) (hL : L ≠ []) (x : Pt) : ℝ :=
  if 0 < Bval N 1 (j+1) then listMax (eval x) L hL else listMin (eval x) L hL

def single (N j : ℕ) (p : LocalPhase) : Act :=
  let F := extremum N j p.Qlist p.hQ_ne
  let J := extremum N j (p.Qlist ++ p.Jextra) (by simp [p.hQ_ne])
  ⟨fun x => J x = F x, fun x => (F x, x.2 - p.β * F x)⟩

def run (N : ℕ) : ℕ → Code → Act
  | _, [] => skip
  | j, p :: ps => single N j p ⋙ᵣ run N (j+1) ps

lemma run_append (N j : ℕ) (a b : Code) :
    run N j (a ++ b) = run N j a ⋙ᵣ run N (j+a.length) b := by
  induction a generalizing j with
  | nil => simp [run]
  | cons p ps ih =>
    rw [List.cons_append, run, ih, run, assoc, List.length_cons,
      show j+1+ps.length = j+(ps.length+1) by omega]

def Ordinary (N : ℕ) (L : Code) : Prop :=
  ∀ p ∈ L, p.Admissible N 0

lemma ordinary_append {N : ℕ} {a b : Code} (ha : Ordinary N a) (hb : Ordinary N b) :
    Ordinary N (a ++ b) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (ha p) (hb p)

def lin (l b : ℚ) : LocalPhase := ⟨b, [⟨l,0,0⟩], [], by simp⟩
def scale (l : ℚ) := lin l (2/5)
def hold (b : ℚ) := lin 1 b

lemma lin_single (N j : ℕ) (l b : ℚ) :
    single N j (lin l b) = total (fun x => ((l : ℝ)*x.1, x.2 - b * ((l : ℝ)*x.1))) := by
  apply equal
  · simp [single, lin, total]
  · simp [single, lin, total, extremum, listMax, listMin, eval]

lemma scale_adm {N : ℕ} (hN : 10 ≤ N) {l : ℚ} (hl : -1/3 ≤ l) (hu : l ≤ 3/2) :
    (scale l).Admissible N 0 := by
  norm_num [LocalPhase.Admissible, scale, lin, show 0 ≠ N by omega,
    show 0 ≠ N-2 by omega, show 0 ≠ N-1 by omega, hl, hu]
  left; linarith

lemma hold_adm {N : ℕ} (hN : 10 ≤ N) {b : ℚ} (hl : 0 < b) (hu : b < 1/2) :
    (hold b).Admissible N 0 := by
  simp [LocalPhase.Admissible, hold, lin, show 0 ≠ N by omega,
    show 0 ≠ N-2 by omega, show 0 ≠ N-1 by omega, hl]
  simpa using hu

def flip : Code := [scale (-8/27), scale (3/2), scale (3/2), scale (3/2)]
def holds (n : ℕ) (b : ℚ) : Code := List.replicate n (hold b)

lemma flip_adm {N : ℕ} (hN : 10 ≤ N) : Ordinary N flip := by
  intro p hp
  simp only [flip, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> apply scale_adm hN <;> norm_num

lemma holds_adm {N : ℕ} (hN : 10 ≤ N) (n : ℕ) {b : ℚ} (hl : 0 < b) (hu : b < 1/2) :
    Ordinary N (holds n b) := by
  intro p hp
  rw [(List.mem_replicate.mp hp).2]
  exact hold_adm hN hl hu

lemma flip_run (N j : ℕ) :
    run N j flip = total (fun x => (-x.1, x.2 + 26/27*x.1)) := by
  simp only [flip, scale, run, lin_single, comp_skip]
  apply equal
  · simp [comp, total]
  · intro x
    simp only [comp, total, Prod.mk.injEq]
    push_cast
    constructor <;> ring

lemma holds_run (N j n : ℕ) (b : ℚ) :
    run N j (holds n b) = total (fun x => (x.1, x.2 - (n : ℝ)*b*x.1)) := by
  induction n generalizing j with
  | zero =>
    simp [holds, run, skip, total]; rfl
  | succ n ih =>
    rw [show holds (n+1) b = hold b :: holds n b by simp [holds, List.replicate_succ],
      run, ih, hold, lin_single]
    apply equal
    · simp [comp, total]
    · intro x
      simp [comp, total]
      ring

def pairBlock (m n : ℕ) (a b : ℚ) : Code :=
  flip ++ holds m a ++ flip ++ holds n b

lemma pair_run (N j m n : ℕ) (a b : ℚ) : run N j (pairBlock m n a b) =
    total (fun x => (x.1, x.2 + ((m : ℝ)*a - (n : ℝ)*b)*x.1)) := by
  simp only [pairBlock, run_append, flip_run, holds_run]
  apply equal
  · simp [comp, total]
  · intro x
    simp [comp, total]
    ring

def lower (s : ℚ) := total (fun x => (x.1, x.2 + (s : ℝ)*x.1))
def L (s : ℚ) := pairBlock 4 4 (1/4+s/8) (1/4-s/8)

lemma L_run (N j : ℕ) (s : ℚ) : run N j (L s) = lower s := by
  rw [L, pair_run]
  refine equal (fun _ => Iff.rfl) ?_
  intro x
  simp only [lower, total, Prod.mk.injEq, true_and]
  push_cast
  ring

lemma L_adm {N : ℕ} (hN : 10 ≤ N) {s : ℚ} (hs : |s| ≤ 1) : Ordinary N (L s) := by
  rcases abs_le.mp hs with ⟨h1,h2⟩
  exact ordinary_append (ordinary_append (ordinary_append (flip_adm hN)
    (holds_adm hN _ (by linarith) (by linarith))) (flip_adm hN))
    (holds_adm hN _ (by linarith) (by linarith))

def pad (n : ℕ) := pairBlock 1 (n-9) (1/4) (1/(4*((n-9 : ℕ) : ℚ)))

lemma pad_info {N : ℕ} (hN : 10 ≤ N) {n : ℕ} (hn : 10 ≤ n) :
    Ordinary N (pad n) ∧ (pad n).length = n ∧ ∀ j, run N j (pad n) = skip := by
  have h : (1 : ℚ) ≤ ((n-9 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ n-9 by omega)
  refine ⟨ordinary_append (ordinary_append (ordinary_append (flip_adm hN)
    (holds_adm hN _ (by norm_num) (by norm_num))) (flip_adm hN))
    (holds_adm hN _ (by positivity) (by rw [div_lt_iff₀ (by positivity)]; linarith)), ?_, ?_⟩
  · simp [pad, pairBlock, holds, flip]; omega
  · intro j
    rw [pad, pair_run]
    refine equal (fun _ => Iff.rfl) ?_
    intro x
    have h' : (0 : ℝ) < ((n-9 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-9 by omega)
    simp [total, skip]
    field_simp
    ring

def mulQ (l : ℚ) := total (fun x => ((l : ℝ)*x.1, x.2))
def M (l : ℚ) := scale l :: L (2/5)

lemma M_run (N j : ℕ) (l : ℚ) : run N j (M l) = mulQ l := by
  rw [M, run, L_run, scale, lin_single]
  apply equal
  · simp [comp, total, lower, mulQ]
  · intro x
    simp [comp, total, lower, mulQ]

lemma M_adm {N : ℕ} (hN : 10 ≤ N) {l : ℚ} (hl : -1/3 ≤ l) (hu : l ≤ 3/2) :
    Ordinary N (M l) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | h
  · exact scale_adm hN hl hu
  · exact L_adm hN (by norm_num : |(2/5 : ℚ)| ≤ 1) p h

end
end ScalarMpc.Register
