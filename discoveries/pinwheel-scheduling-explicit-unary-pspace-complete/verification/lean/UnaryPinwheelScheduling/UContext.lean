import UnaryPinwheelScheduling.Coordinates
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U

structure Ctx where
  X : Type
  V : Type
  w : X → Word
  env : X → V → ℕ
  bound : ∃ t : Term V, ∀ x i, env x i ≤ eval (w x) (env x) t

def input : Ctx := ⟨Word,Empty,id,fun _ => Empty.elim, .intro (.lit 0) (fun _ i => i.elim)⟩
variable {Γ Δ Θ : Ctx}
def R (Γ : Ctx) (f : Γ.X → ℕ) := ∃ t : Term Γ.V, ∀ x, eval (Γ.w x) (Γ.env x) t = f x
def Tst (Γ : Ctx) (P : Γ.X → Prop) := ∃ t : Term Γ.V, ∀ x, eval (Γ.w x) (Γ.env x) t ≠ 0 ↔ P x
abbrev KeyR (Γ : Ctx) {A : Γ.X → Type} [∀ x, Indexer (A x)] (a : ∀ x, A x) :=
  R Γ (fun x => indexKey (a x))
structure Map (Δ Γ : Ctx) where
  fn : Δ.X → Γ.X
  word : ∀ x, Δ.w x = Γ.w (fn x)
  pull : ∀ {f}, R Γ f → R Δ (fun y => f (fn y))
instance : CoeFun (Map Δ Γ) (fun _ => Δ.X → Γ.X) := ⟨Map.fn⟩
def Map.refl (Γ : Ctx) : Map Γ Γ := ⟨id,fun _ => rfl,fun h => h⟩
def Map.comp (u : Map Δ Γ) (v : Map Θ Δ) : Map Θ Γ :=
  ⟨fun x => u (v x), fun x => (v.word x).trans (u.word _), fun h => v.pull (u.pull h)⟩
variable {f g : Γ.X → ℕ} {P Q : Γ.X → Prop}
lemma R.up (h : R Γ f) (m : Map Δ Γ) : R Δ (fun x => f (m x)) := m.pull h
lemma R.congr (h : R Γ f) (e : ∀ x, f x = g x) : R Γ g := funext e ▸ h
lemma Tst.congr (h : Tst Γ P) (e : ∀ x, P x ↔ Q x) : Tst Γ Q := by
  rwa [← show P = Q from funext fun x => propext (e x)]
lemma k (n : ℕ) : R Γ (fun _ => n) := ⟨.lit n, fun _ => rfl⟩
lemma length (Γ : Ctx) : R Γ (fun x => (Γ.w x).length) := ⟨.len, fun _ => rfl⟩
lemma R.op (h : R Γ f) (j : R Γ g) (o : Op) : R Γ (fun x => operate o (f x) (g x)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  exact ⟨.op o a b, fun x => by rw [ev_op,ha,hb]⟩
lemma R.add (h : R Γ f) (j : R Γ g) : R Γ (fun x => f x + g x) := h.op j .add
lemma R.sub (h : R Γ f) (j : R Γ g) : R Γ (fun x => f x - g x) := h.op j .sub
lemma R.mul (h : R Γ f) (j : R Γ g) : R Γ (fun x => f x * g x) := h.op j .mul
lemma R.div (h : R Γ f) (j : R Γ g) : R Γ (fun x => f x / g x) := h.op j .quot
lemma R.mod (h : R Γ f) (j : R Γ g) : R Γ (fun x => f x % g x) := h.op j .rem
lemma R.pow (h : R Γ f) (n : ℕ) : R Γ (fun x => f x ^ n) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨power a n,fun x => by rw [power_ok,ha]⟩
lemma R.prime (h : R Γ f) (j : R Γ g) : R Γ (fun x => primesAfter (f x) (g x)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  exact ⟨nth a b,fun x => by rw [nth_ok,ha,hb]⟩
lemma R.pair (h : R Γ f) (j : R Γ g) : R Γ (fun x => Nat.pair (f x) (g x)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  exact ⟨Loop.pair a b,fun x => by rw [pair_ok,ha,hb]⟩
lemma R.l (h : R Γ f) : R Γ (fun x => (f x).unpair.1) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨left a,fun x => by rw [left_ok,ha]⟩
lemma R.r (h : R Γ f) : R Γ (fun x => (f x).unpair.2) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨right a,fun x => by rw [right_ok,ha]⟩
lemma R.fst (h : R Γ (fun x => Nat.pair (f x) (g x))) : R Γ f :=
  h.l.congr (fun x => by simp)
lemma R.snd (h : R Γ (fun x => Nat.pair (f x) (g x))) : R Γ g :=
  h.r.congr (fun x => by simp)
lemma R.nz (h : R Γ f) : Tst Γ (fun x => f x ≠ 0) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a, fun x => by rw [ha]⟩
lemma Tst.up (h : Tst Γ P) (m : Map Δ Γ) : Tst Δ (fun x => P (m x)) := by
  obtain ⟨a,ha⟩ := h
  exact ((m.pull (f:=fun x => eval (Γ.w x) (Γ.env x) a) ⟨a,fun _ => rfl⟩).nz).congr (fun x => ha _)
lemma Tst.ite (h : Tst Γ P) [DecidablePred P] (a : R Γ f) (b : R Γ g) :
    R Γ (fun x => if P x then f x else g x) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨.cond t u v,fun x => ?_⟩
  rw [ev_cond,hu,hv]
  unfold chooseNat
  specialize ht x
  dsimp only; split_ifs <;> tauto
lemma Tst.not (h : Tst Γ P) : Tst Γ (fun x => ¬ P x) := by
  classical
  exact (h.ite (k 0) (k 1)).nz.congr (fun x => by simp)
lemma Tst.and (h : Tst Γ P) (j : Tst Γ Q) : Tst Γ (fun x => P x ∧ Q x) := by
  classical
  exact (h.ite (j.ite (k 1) (k 0)) (k 0)).nz.congr (fun x => by simp)
lemma Tst.or (h : Tst Γ P) (j : Tst Γ Q) : Tst Γ (fun x => P x ∨ Q x) :=
  (h.not.and j.not).not.congr (fun _ => by tauto)
lemma R.lt (h : R Γ f) (j : R Γ g) : Tst Γ (fun x => f x < g x) :=
  (j.sub h).nz.congr (fun _ => by omega)
lemma R.eq (h : R Γ f) (j : R Γ g) : Tst Γ (fun x => f x = g x) :=
  ((h.lt j).or (j.lt h)).not.congr (fun _ => by omega)
lemma R.min (h : R Γ f) (j : R Γ g) : R Γ (fun x => min (f x) (g x)) :=
  ((h.lt j).ite h j).congr (fun _ => by split <;> omega)
lemma key_eq {A : Γ.X → Type} [∀ x, Indexer (A x)] {a b : ∀ x, A x}
    (h : KeyR Γ a) (j : KeyR Γ b) : Tst Γ (fun x => a x = b x) :=
  (h.eq j).congr fun _ => inj.eq_iff

/-- Extend the semantic points, leaving the machine registers unchanged. -/
def over (Γ : Ctx) (Y : Type) (m : Y → Γ.X) : Ctx where
  X := Y
  V := Γ.V
  w y := Γ.w (m y)
  env y := Γ.env (m y)
  bound := by obtain ⟨t,ht⟩ := Γ.bound; exact ⟨t, fun y => ht _⟩
def proj {Y : Type} (m : Y → Γ.X) : Map (over Γ Y m) Γ :=
  ⟨m,fun _ => rfl,by rintro f ⟨t,ht⟩;exact ⟨t,fun y => ht _⟩⟩

def extendBy (Γ : Ctx) (Y : Type) (m : Y → Γ.X) (v : Y → ℕ) : Ctx where
  X := Y
  V := Option Γ.V
  w y := Γ.w (m y)
  env y := fun i => Option.elim i (v y) (Γ.env (m y))
  bound := by
    obtain ⟨t,ht⟩ := Γ.bound
    refine ⟨.op .add (.var none) (rename some t),fun y i => ?_⟩
    rw [ev_op,op_add,rename_ok _ (Γ.env (m y)) (fun i => Option.elim i (v y) (Γ.env (m y))) t some (fun _ => rfl)]
    cases i with
    | none => exact Nat.le_add_right ..
    | some i => exact (ht _ i).trans (Nat.le_add_left ..)
def back {Y : Type} (m : Y → Γ.X) (v : Y → ℕ) : Map (extendBy Γ Y m v) Γ :=
  ⟨m,fun _ => rfl,by
    rintro f ⟨t,ht⟩
    exact ⟨rename some t, fun y => (rename_ok _ (Γ.env (m y)) _ t some (fun _ => rfl)).trans (ht _)⟩⟩
lemma fresh {Y : Type} (m : Y → Γ.X) (v : Y → ℕ) : R (extendBy Γ Y m v) v :=
  ⟨.var none, fun _ => rfl⟩
end Loop.U
