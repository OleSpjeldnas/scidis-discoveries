import ScalarMpc.Control
namespace ScalarMpc.Register.Source.Cmd
open Function
noncomputable section

def start (c : Cmd) (s : Store) : Reg := ⟨[c],s,fun _ => 0,0⟩
def doneAt (s : Store) : Reg := ⟨[],s,fun _ => 0,0⟩
def ReportsAt (x : Reg) (v : ℕ) := x.pc = [] ∧ x.main 1 = v
def Emits (c : Cmd) (v : ℕ) := ∃ t : ℕ, ReportsAt ((step c)^[t] (start c (fun _ => 0))) v

variable {p : Block} {s : ℕ → Store}
lemma stage (h : ∀ k, s (k+1) = p.exec (s k)) (k : ℕ) :
    Path (lower 0 p) (start (lower 0 p) (s k)) (doneAt (s (k+1))) := by
  rw [h k]
  exact trace (lower_ok p 0 (s k) (fun _ => 0) (fun _ _ => rfl)) _ []

lemma begins (h : ∀ k, s (k+1) = p.exec (s k)) (k : ℕ) :
    ∃ t : ℕ, (step (lower 0 p))^[t] (start (lower 0 p) (s 0)) = start (lower 0 p) (s k) := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨n,hn,_⟩ := stage h k
    refine ⟨(n+t)+1,?_⟩
    rw [iterate_succ_apply',iterate_add_apply,ht,hn]
    rfl

lemma only (h : ∀ k, s (k+1) = p.exec (s k)) (v t k : ℕ)
    (he : ReportsAt ((step (lower 0 p))^[t] (start (lower 0 p) (s k))) v) :
    ∃ j, s (j+1) 1 = v := by
  induction t using Nat.strong_induction_on generalizing k with
  | ind t ih =>
    obtain ⟨n,hn,hp⟩ := stage h k
    rcases lt_trichotomy t n with hlt|rfl|hgt
    · exact False.elim (hp t hlt he.1)
    · rw [hn] at he
      exact ⟨k,he.2⟩
    · let j := t - (n+1)
      have hj : j < t := by unfold j; omega
      have et : t = j+(n+1) := by unfold j; omega
      rw [et,iterate_add_apply,iterate_succ_apply',hn] at he
      exact ih j hj (k+1) he

theorem emit_iff (h : ∀ k, s (k+1) = p.exec (s k)) (hs : s 0 = fun _ => 0) (v : ℕ) :
    Emits (lower 0 p) v ↔ ∃ k, s (k+1) 1 = v := by
  unfold Emits
  rw [← hs]
  constructor
  · rintro ⟨t,ht⟩
    exact only h v t 0 ht
  · rintro ⟨k,hk⟩
    obtain ⟨t,ht⟩ := begins h k
    obtain ⟨n,hn,_⟩ := stage h k
    refine ⟨n+t,?_⟩
    rw [iterate_add_apply,ht,hn]
    exact ⟨rfl,hk⟩

end
end ScalarMpc.Register.Source.Cmd
