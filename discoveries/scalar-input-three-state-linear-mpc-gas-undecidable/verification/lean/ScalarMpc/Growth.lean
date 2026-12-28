import ScalarMpc.FiniteProgram
namespace ScalarMpc.Register.Source.Cmd
open Function
noncomputable section

def total : ℕ → Store → ℕ
  | 0, _ => 0
  | n+1, s => total n s + s n

lemma unchanged (n i : ℕ) (s : Store) (v : ℕ) (h : n ≤ i) :
    total n (update s i v) = total n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,update_of_ne (by omega : n ≠ i),ih (by omega),total]

lemma growth (n i : ℕ) (s : Store) (v : ℕ) (h : v ≤ s i+1) :
    total n (update s i v) ≤ total n s + 1 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total]
    by_cases e : n = i
    · subst n
      rw [unchanged _ _ _ _ le_rfl,update_self]
      omega
    · rw [update_of_ne e]; omega

def mass (n : ℕ) (x : Reg) := total n x.main + total n x.aux + x.tmp

theorem step_growth (n : ℕ) (c : Cmd) (x : Reg) :
    mass n (step c x) ≤ mass n x + 1 := by
  obtain ⟨l,s,a,r⟩ := x
  cases l with
  | nil => simp [mass,step]
  | cons p l =>
    cases p with
    | inc i => simp only [mass,step]; have := growth n i s (s i+1) le_rfl; omega
    | tick i => simp only [mass,step]; have := growth n i a (a i+1) le_rfl; omega
    | consume i p =>
      have := growth n i s (s i-1) (by omega)
      simp only [step]; split <;> simp only [mass] <;> omega
    | spend i p =>
      have := growth n i a (a i-1) (by omega)
      simp only [step]; split <;> simp only [mass] <;> omega
    | drain p => simp only [step]; split <;> simp only [mass] <;> omega
    | _ => simp [mass,step,add_assoc]

def atTime (c : Cmd) (t : ℕ) := (step c)^[t] (start c (fun _ => 0))

theorem spare (n : ℕ) (c : Cmd) (t : ℕ) :
    mass n (atTime c t) ≤ t := by
  induction t with
  | zero =>
    have zero (k : ℕ) : total k (fun _ => 0) = 0 := by
      induction k <;> simp_all [total]
    simp [atTime,mass,start,zero]
  | succ t ih =>
    have he : atTime c (t+1) = step c (atTime c t) := iterate_succ_apply' _ _ _
    rw [he]
    exact (step_growth _ _ _).trans (Nat.succ_le_succ ih)

end
end ScalarMpc.Register.Source.Cmd
