import UnaryPinwheelScheduling.PolyCalendarBoard
open UnaryPinwheel
noncomputable section
namespace PolyBridge
def limit (k : ℕ) := 2 * ((k+3)*(k+3))
lemma limit_mono : Monotone limit := by
  intro x y h
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
lemma square_bound {m : ℕ} (hm : 3 ≤ m) : 2*(m*m)+1 ≤ 4^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ]; nlinarith
lemma enough (k : ℕ) : k < (primesLE (limit k)).card := by
  let m := k+3
  have hm : 3 ≤ m := by unfold m; omega
  have h := prime_supply_bound (m*m) (by nlinarith)
  have b := square_bound hm
  by_contra! he
  change (primesLE (2*(m*m))).card ≤ k at he
  have hh : 4^(m*m) ≤ (4^m)^(k+1) := by
    rw [pow_succ, mul_comm _ (4^m)]
    exact h.trans (Nat.mul_le_mul b ((Nat.pow_le_pow_left (by omega : 2*(m*m) ≤ 4^m) _).trans
      (Nat.pow_le_pow_right (by positivity) he)))
  rw [← pow_mul] at hh
  exact (Nat.pow_lt_pow_right (by decide : 1 < 4)
    (Nat.mul_lt_mul_of_pos_left (by unfold m; omega : k+1 < m) (by omega)) |>.not_ge) hh
lemma cover {p n : ℕ} (hp : p.Prime) (i : ℕ) (h : p < primesAfter n i) :
    p ∈ Finset.range (n+1) ∪ (Finset.range i).image (primesAfter n) := by
  induction i with
  | zero =>
    apply Finset.mem_union_left
    apply Finset.mem_range.mpr
    by_contra! he
    exact h.not_ge (Nat.find_min' (Nat.exists_infinite_primes (n+1)) ⟨he,hp⟩)
  | succ i ih =>
    have le : p ≤ primesAfter n i := by
      by_contra! he
      exact h.not_ge (Nat.find_min' (Nat.exists_infinite_primes (primesAfter n i+1)) ⟨he,hp⟩)
    rw [show Finset.range (i+1) = insert i (Finset.range i) from Finset.range_add_one,Finset.image_insert,Finset.union_insert]
    rcases le.eq_or_lt with e|l
    · exact Finset.mem_insert.mpr (.inl e)
    · exact Finset.mem_insert_of_mem (ih l)
lemma prime_bound (n i : ℕ) : primesAfter n i ≤ limit (n+1+i) := by
  by_contra! h
  have sub : primesLE (limit (n+1+i)) ⊆
      Finset.range (n+1) ∪ (Finset.range i).image (primesAfter n) := by
    intro p hp
    obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hp
    exact cover hp i (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) h)
  exact (enough (n+1+i)).not_ge ((Finset.card_le_card sub).trans
    ((Finset.card_union_le ..).trans (by simp only [Finset.card_range, Nat.add_le_add_iff_left]; exact Finset.card_image_le.trans (Finset.card_range _).le)))
end PolyBridge
