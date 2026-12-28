import UnaryPinwheelScheduling.Features
import UnaryPinwheelScheduling.Selectors
open UnaryPinwheel Guard
noncomputable section
namespace Machine
set_option linter.unusedSectionVars false
open scoped Classical
variable {Q A G : Type} [Fintype Q] [Fintype A] [Fintype G] {p : ℕ}
  [DecidableEq Q] [DecidableEq A] [DecidableEq G] [Canon.Indexer Q] [Canon.Indexer A] [Canon.Indexer G]
abbrev ticks (p : ℕ) (Q A G : Type) [Fintype Q] [Fintype A] [Fintype G] :=
  num (Key p Q A G)+1
abbrev Vertex (p : ℕ) (Q A G : Type) [Fintype Q] [Fintype A] [Fintype G] :=
  Key p Q A G ⊕ Fin (ticks p Q A G)
abbrev Choice (p : ℕ) (Q A G : Type) [Fintype Q] [Fintype A] [Fintype G] :=
  Obs Q A G × Fin (ticks p Q A G)
abbrev Bits (p : ℕ) (Q A G : Type) [Fintype Q] [Fintype A] [Fintype G] :=
  Vertex p Q A G → Bool

def data (x : Bits p Q A G) (i : Key p Q A G) := x (.inl i)
def clock (x : Bits p Q A G) (i : Fin (ticks p Q A G)) := x (.inr i)
def root (p : ℕ) (c : Config Q A G) : Bits p Q A G :=
  Sum.elim (repr p c) (fun _ => false)

def ask (j : Key p Q A G) : Req (Vertex p Q A G) := .pin (.inl (.inl j)) true
def tests (hp : 0 < p) (o : Obs Q A G) : List (Req (Vertex p Q A G)) :=
  let i : Fin p := ⟨0,hp⟩
  [ask (.inl o.1), ask (.inr (.inl (i,o.2.1))), ask (.inr (.inr (.inl (i,o.2.2.1)))),
   ask (.inr (.inr (.inr (.inl (i,o.2.2.2.1))))), ask (.inr (.inr (.inr (.inr (i,o.2.2.2.2)))))]
lemma match_tests (hp : 0 < p) (o : Obs Q A G) (x y : Bits p Q A G) (c : Config Q A G)
    (h : data x = repr p c) :
    Sat x y (tests hp o) ↔ observe c = o := by
  have a (i : Key p Q A G) : x (.inl i) = repr p c i := congrFun h i
  simp [Sat,tests,ask,holds,a,repr,bit,observe,Prod.ext_iff,List.head?_eq_getElem?]

def write (i : Key p Q A G) : Source (Key p Q A G) → Req (Vertex p Q A G)
  | .inl b => .pin (.inr (.inl i)) b
  | .inr j => .copy (.inl j) (.inl i)
lemma write_spec (x y : Bits p Q A G) (i : Key p Q A G) (v : Source (Key p Q A G)) :
    holds x y (write i v) ↔ data y i = readBit (data x) v := by
  cases v with
  | inl b => rfl
  | inr j => exact eq_comm

def bump (i : Fin (ticks p Q A G)) : List (Req (Vertex p Q A G)) :=
  .pin (.inl (.inr i)) false :: .pin (.inr (.inr i)) true ::
    (ls (Fin (ticks p Q A G))).map fun j => if i < j then .copy (.inr j) (.inr j) else .skip

lemma sat_map {I J : Type} [Fintype J] [Canon.Indexer J] (x y : I → Bool) (f : J → Req I) :
    Sat x y ((ls J).map f) ↔ ∀ j, holds x y (f j) := by simp [Sat]
lemma sat_append {I : Type} (x y : I → Bool) (u v : List (Req I)) :
    Sat x y (u++v) ↔ Sat x y u ∧ Sat x y v := by simp [Sat,or_imp,forall_and]
lemma bump_spec (x y : Bits p Q A G) (i : Fin (ticks p Q A G)) :
    Sat x y (bump i) ↔ Pivot (clock x) (clock y) i := by
  simp only [Sat,bump,List.forall_mem_cons,List.forall_mem_map,mem_ls,true_implies,Pivot,clock]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  by_cases e : i < j <;> simp [e,holds]

variable (M : Program Q A G) (v : Word)
def body (o : Obs Q A G) (i : Fin (ticks p Q A G)) : List (Req (Vertex p Q A G)) :=
  match M.out o.1 with
  | some false => [.ban]
  | some true => (ls (Vertex p Q A G)).map fun j => .pin (.inr j) (root p (start M v) j)
  | none => ((ls (Key p Q A G)).map fun j => write j (update p (signal M o) j)) ++ bump i
def rules (hp : 0 < p) (j : Choice p Q A G) := tests hp j.1 ++ body M v j.1 j.2

def Act (o : Obs Q A G) (x y : Bits p Q A G) : Prop :=
  match M.out o.1 with
  | some false => False
  | some true => y = root p (start M v)
  | none => (∀ j, data y j = readBit (data x) (update p (signal M o) j)) ∧
      val (clock x) < val (clock y)

lemma body_spec (o : Obs Q A G) (x y : Bits p Q A G) :
    (∃ i, Sat x y (body M v o i)) ↔ Act M v o x y := by
  unfold Act body
  cases M.out o.1 with
  | none =>
    simp only [sat_append,sat_map,write_spec,bump_spec,pivot_iff,exists_and_left]
  | some b =>
    cases b
    · simp [Sat,holds]
    · simp only [sat_map,holds,Sum.elim_inr,funext_iff]
      exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨⟨0,Nat.succ_pos _⟩,h⟩⟩

def Edge (hp : 0 < p) (x y : Bits p Q A G) := ∃ j, Sat x y (rules M v hp j)
lemma edge_spec (hp : 0 < p) (x y : Bits p Q A G) :
    Edge M v hp x y ↔ ∃ o, Sat x y (tests hp o) ∧ Act M v o x y := by
  simp only [Edge,rules,Prod.exists,sat_append,exists_and_left,body_spec]

lemma edge_repr (hp : 0 < p) (x y : Bits p Q A G) (c : Config Q A G)
    (hx : data x = repr p c) (hc : used c ≤ p) :
    Edge M v hp x y ↔
      match M.out c.pc with
      | some false => False
      | some true => y = root p (start M v)
      | none => data y = repr p (step M c) ∧ val (clock x) < val (clock y) := by
  rw [edge_spec]
  simp only [match_tests hp _ x y c hx,exists_eq_left']
  unfold Act
  rw [show (observe c).1 = c.pc from rfl]
  cases he : M.out c.pc with
  | some b => cases b <;> rfl
  | none =>
    simp only [signal_obs,hx,update_spec _ _ hc,step,he,↓reduceIte,funext_iff]
end Machine
