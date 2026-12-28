import UnaryPinwheelScheduling.PinwheelEncoding
open UnaryPinwheel
namespace Scan
abbrev Sym := Bool × Bool × Bool
abbrev Row := List Sym
def t0 : Sym := (true,true,false)
def t1 : Sym := (true,true,true)
def up : Sym := (true,false,true)
def zz : Sym := (true,false,false)
def sep : Sym := (false,false,false)

inductive State
  | start (seen : Bool)
  | rp
  | ip (seen : Bool)
  | need (seen : Bool)
  | zeros (seen : Bool)
  | dead
  deriving DecidableEq
open State

def walk (p : State) (x y : Sym) (q : State) (c : Sym) : State :=
  if c = x then p else if c = y then q else dead

def tick (p : State) (c : Sym) : State :=
  match p with
  | .dead => dead
  | .rp => walk rp t0 zz (zeros true) c
  | .ip s => walk (ip s) t1 up (need s) c
  | .need s => if c = zz then zeros s else dead
  | .zeros s => walk (zeros s) zz sep (start s) c
  | .start s => if !s && (c == t0 || c == zz) then walk rp t0 zz (zeros true) c
    else walk (ip s) t1 up (need s) c

def read (p : State) (l : Row) : Prop := l.foldl tick p = start true

@[simp] lemma cons (p : State) (c : Sym) (l : Row) : read p (c::l) ↔ read (tick p c) l := Iff.rfl
@[simp] lemma nil (p : State) : read p [] ↔ p = start true := Iff.rfl
@[simp] lemma no (l : Row) : ¬ read dead l := by
  induction l with
  | nil => simp
  | cons x l ih => exact ih

lemma loop {p q : State} {x y : Sym} (hp : p ≠ start true) (hne : x ≠ y)
    (hstep : ∀ c, tick p c = walk p x y q c) (l : Row) :
    read p l ↔ ∃ n t, l = List.replicate n x ++ y :: t ∧ read q t := by
  constructor
  · induction l with
    | nil => simp [hp]
    | cons c l ih =>
      rw [cons,hstep,walk]
      split
      · next h =>
          subst c
          intro ht
          obtain ⟨n,t,rfl,hq⟩ := ih ht
          exact ⟨n+1,t,by rw [List.replicate_succ,List.cons_append],hq⟩
      · split
        · next h => subst c; exact fun hq => ⟨0,l,rfl,hq⟩
        · simp
  · rintro ⟨n,t,rfl,hq⟩
    induction n with
    | zero => simpa [hstep,walk,hne.symm] using hq
    | succ n ih => simpa [List.replicate_succ,hstep,walk] using ih

def rst (r u : ℕ) : Row := List.replicate r t0 ++ zz :: (List.replicate u zz ++ [sep])
def inc (r u : ℕ) : Row := List.replicate r t1 ++ up :: zz :: (List.replicate u zz ++ [sep])
lemma rp_iff (l : Row) : read rp l ↔ ∃ r u t, l = rst r u ++ t ∧ read (start true) t := by
  rw [loop (q:=zeros true) (x:=t0) (y:=zz) (by decide) (by decide) (fun _ => rfl)]
  have z := loop (p:=zeros true) (q:=start true) (x:=zz) (y:=sep) (by decide) (by decide)
    (fun _ => rfl)
  constructor
  · rintro ⟨r,v,rfl,h⟩
    obtain ⟨u,t,rfl,g⟩ := (z v).mp h
    exact ⟨r,u,t,by simp [rst],g⟩
  · rintro ⟨r,u,t,rfl,h⟩
    exact ⟨r,_,by simp [rst],(z _).mpr ⟨u,t,rfl,h⟩⟩
lemma ip_iff (s : Bool) (l : Row) :
    read (ip s) l ↔ ∃ r u t, l = inc r u ++ t ∧ read (start s) t := by
  rw [loop (q:=need s) (x:=t1) (y:=up) (by simp) (by decide) (fun _ => rfl)]
  have z := loop (p:=zeros s) (q:=start s) (x:=zz) (y:=sep) (by simp) (by decide)
    (fun _ => rfl)
  constructor
  · rintro ⟨r,v,rfl,h⟩
    cases v with
    | nil => simp at h
    | cons c v =>
      rw [cons,tick] at h
      split at h
      · next he =>
          subst c
          obtain ⟨u,t,rfl,g⟩ := (z v).mp h
          exact ⟨r,u,t,by simp [inc],g⟩
      · simp at h
  · rintro ⟨r,u,t,rfl,h⟩
    refine ⟨r,zz :: (List.replicate u zz ++ sep :: t),by simp [inc],?_⟩
    rw [cons,tick,ite_eq_left rfl]
    exact (z _).mpr ⟨u,t,rfl,h⟩

lemma start_iff (s : Bool) (l : Row) :
    read (start s) l ↔ (s = true ∧ l = []) ∨ (s = false ∧ read rp l) ∨ read (ip s) l := by
  cases l with
  | nil => simp
  | cons c l =>
    simp only [cons,List.cons_ne_nil, and_false,false_or]
    cases s
    · by_cases h : c = t0
      · subst c; simp [tick,walk,t0,t1,up,zz]
      by_cases e : c = zz
      · subst c; simp [tick,walk,t0,t1,up,zz]
      simp [tick,walk,h,e]
    · simp [tick]

inductive Parsed : Bool → Row → Prop
  | nil : Parsed true []
  | reset (r u : ℕ) {t} : Parsed true t → Parsed false (rst r u ++ t)
  | next (s : Bool) (r u : ℕ) {t} : Parsed s t → Parsed s (inc r u ++ t)

theorem parsed (s : Bool) (l : Row) : read (start s) l ↔ Parsed s l := by
  constructor
  · induction hl : l.length using Nat.strong_induction_on generalizing l s with
    | ind n ih =>
      rw [start_iff,rp_iff,ip_iff]
      rintro (⟨rfl,rfl⟩|⟨rfl,r,u,t,rfl,h⟩|⟨r,u,t,rfl,h⟩)
      · exact .nil
      · exact .reset r u (ih t.length (by simp [rst] at hl;omega) _ t rfl h)
      · exact .next s r u (ih t.length (by simp [inc] at hl;omega) _ t rfl h)
  · intro h
    induction h with
    | nil => rfl
    | reset r u _ ih => exact (start_iff ..).mpr (.inr (.inl ⟨rfl,(rp_iff _).mpr ⟨r,u,_,rfl,ih⟩⟩))
    | next s r u _ ih => exact (start_iff ..).mpr (.inr (.inr ((ip_iff ..).mpr ⟨r,u,_,rfl,ih⟩)))
end Scan
#print axioms Scan.parsed
