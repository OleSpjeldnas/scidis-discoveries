import UnaryPinwheelScheduling.PrimeLoop
open UnaryPinwheel
namespace Loop
variable {α β : Type}

def rename {α β : Type} (g : α → β) : Term α → Term β
  | .lit n => .lit n
  | .var i => .var (g i)
  | .len => .len
  | .get t => .get (rename g t)
  | .op o t u => .op o (rename g t) (rename g u)
  | .cond a b c => .cond (rename g a) (rename g b) (rename g c)
  | .loop a b c d => .loop (rename g a) (rename g b) (rename g c)
      (rename (Option.map (Option.map g)) d)

lemma ev_loop (v : Word) (x : α → ℕ) (a b c : Term α) (d : Term (Inner α)) :
    eval v x (.loop a b c d) =
    (iter (eval v x b) (eval v x c) (fun i z => run v (frame x i z) d) (eval v x a)).val := rfl

lemma iter_eq {f g : ℕ → ℕ → Result} (h : ∀ i z, (f i z).val = (g i z).val)
    (c a k : ℕ) : (iter c a f k).val = (iter c a g k).val := by
  induction k with
  | zero => rfl
  | succ i ih => simp only [iter,charge,ih,h]

@[simp] lemma ev_get (v : Word) (x : α → ℕ) (t : Term α) :
    eval v x (.get t) = (v[eval v x t]?.getD false).toNat := rfl

lemma rename_ok (v : Word) (x : α → ℕ) (y : β → ℕ) (t : Term α) (g : α → β)
    (h : ∀ i, y (g i) = x i) : eval v y (rename g t) = eval v x t := by
  induction t generalizing β with
  | lit | len => rfl
  | var i => exact h i
  | get t ih => simp only [rename,ev_get,ih x y g h]
  | op o a b i j => simp only [rename,ev_op,i x y g h,j x y g h]
  | cond a b c i j k => simp only [rename,ev_cond,i x y g h,j x y g h,k x y g h]
  | loop a b c d i j k l =>
    simp only [rename,ev_loop,i x y g h,j x y g h,k x y g h]
    apply iter_eq
    intro r z
    apply l (frame x r z) (frame y r z)
    rintro (_|(_|s))
    · rfl
    · rfl
    · exact h s

def extend (g : α → Term β) : Inner α → Term (Inner β)
  | none => acc
  | some none => idx
  | some (some i) => rename (fun j => some (some j)) (g i)

def plug {α β : Type} (g : α → Term β) : Term α → Term β
  | .lit n => .lit n
  | .var i => g i
  | .len => .len
  | .get t => .get (plug g t)
  | .op o t u => .op o (plug g t) (plug g u)
  | .cond a b c => .cond (plug g a) (plug g b) (plug g c)
  | .loop a b c d => .loop (plug g a) (plug g b) (plug g c) (plug (extend g) d)

lemma plug_ok (v : Word) (x : α → ℕ) (y : β → ℕ) (t : Term α) (g : α → Term β)
    (h : ∀ i, eval v y (g i) = x i) : eval v y (plug g t) = eval v x t := by
  induction t generalizing β with
  | lit | len => rfl
  | var i => exact h i
  | get t ih => simp only [plug,ev_get,ih x y g h]
  | op o a b i j => simp only [plug,ev_op,i x y g h,j x y g h]
  | cond a b c i j k => simp only [plug,ev_cond,i x y g h,j x y g h,k x y g h]
  | loop a b c d i j k l =>
    simp only [plug,ev_loop,i x y g h,j x y g h,k x y g h]
    apply iter_eq
    intro r z
    apply l (frame x r z) (frame y r z)
    rintro (_|(_|s))
    · rfl
    · rfl
    · exact (rename_ok v y (frame y r z) (g s) (fun j => some (some j)) (fun _ => rfl)).trans (h s)

def closed (t : Term Empty) : Term α := rename Empty.elim t
def app (t : Term Unit) (a : Term α) := plug (fun _ => a) t
@[simp] lemma closed_ok (v : Word) (x : α → ℕ) (t : Term Empty) :
    eval v x (closed t) = eval v Empty.elim t := rename_ok _ _ _ _ _ (fun i => i.elim)
@[simp] lemma app_ok (v : Word) (x : α → ℕ) (t : Term Unit) (a : Term α) :
    eval v x (app t a) = eval v (fun _ => eval v x a) t := plug_ok _ _ _ _ _ (fun _ => rfl)
def power (t : Term α) : ℕ → Term α
  | 0 => .lit 1
  | k+1 => .op .mul (power t k) t
@[simp] lemma power_ok (v : Word) (x : α → ℕ) (t : Term α) (k : ℕ) :
    eval v x (power t k) = (eval v x t)^k := by
  induction k with
  | zero => rfl
  | succ i ih => simp [power,ih,pow_succ]
def ceiling (k : ℕ) : Term α := power (.op .add .len (.lit 2)) k
@[simp] lemma ceiling_ok (v : Word) (x : α → ℕ) (k : ℕ) :
    eval v x (ceiling k) = (v.length+2)^k := power_ok ..
end Loop
#print axioms Loop.plug_ok
