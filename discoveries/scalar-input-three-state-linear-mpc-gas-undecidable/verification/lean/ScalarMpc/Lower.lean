import ScalarMpc.Counters
namespace ScalarMpc.Register.Source.Cmd
open Function
noncomputable section

def Clean (k : ℕ) (a : Store) := ∀ j, k ≤ j → a j = 0

lemma spend_ok {k : ℕ} {p : Cmd} {f : Store → Store}
    (hp : ∀ s a, Clean (k+1) a → Runs p s a 0 (f s) a 0)
    (s a : Store) (ha : Clean k a) (n : ℕ) :
    Runs (spend k p) s (update a k n) 0 (f^[n] s) a 0 := by
  induction n generalizing s with
  | zero =>
    have h : update a k 0 = a := by simp [ha k le_rfl]
    rw [h]
    exact .s0 (ha k le_rfl)
  | succ n ih =>
    rw [iterate_succ_apply]
    have hc : Clean (k+1) (update a k n) := by
      intro j hj
      rw [update_of_ne (by omega : j ≠ k)]
      exact ha _ (by omega)
    exact .s1 (hp _ _ hc) (ih (f s))

lemma incs (j n : ℕ) (s : Store) :
    (fun t : Store => update t j (t j + 1))^[n] (update s j 0) = update s j n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih]; simp

def lower (k : ℕ) : Block → Cmd
  | .clear i => consume i nop
  | .inc i => inc i
  | .copy i j => seq (save i k) (seq (consume j nop) (spend k (inc j)))
  | .seq p q => seq (lower k p) (lower k q)
  | .loop i p => seq (save i k) (spend k (lower (k+1) p))

theorem lower_ok (p : Block) (k : ℕ) (s a : Store) (ha : Clean k a) :
    Runs (lower k p) s a 0 (p.exec s) a 0 := by
  induction p generalizing k s a with
  | clear i => exact clear s a i
  | inc i => exact .inc
  | copy i j =>
    refine .seq (save_ok s a i k (ha _ le_rfl)) (.seq (clear s _ j) ?_)
    have h := spend_ok (k := k) (p := inc j) (f := fun t => update t j (t j+1))
      (fun _ _ _ => .inc) (update s j 0) a ha (s i)
    rw [incs] at h
    exact h
  | seq p q hp hq => exact .seq (hp _ _ _ ha) (hq _ _ _ ha)
  | loop i p hp =>
    exact .seq (save_ok s a i k (ha _ le_rfl))
      (spend_ok (hp (k+1)) s a ha (s i))

end
end ScalarMpc.Register.Source.Cmd
