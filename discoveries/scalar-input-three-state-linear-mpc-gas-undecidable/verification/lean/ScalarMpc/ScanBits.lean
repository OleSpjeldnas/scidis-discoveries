import ScalarMpc.Binary
namespace ScalarMpc.Register
open Function
noncomputable section

/-- The ordinary binary spelling of k, most significant bit first. -/
def binary (k : ℕ) : List Bool := if k = 0 then [false] else k.bits.reverse

namespace Binary
def shift (p : ℕ × List Bool) : ℕ × List Bool :=
  if p.1 = 0 then p else (p.1.div2, p.1.bodd :: p.2)

theorem prim_shift : Primrec shift :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.id
    ((Primrec.nat_div2.comp Primrec.fst).pair
    (Primrec.list_cons.comp (Primrec.nat_bodd.comp Primrec.fst) Primrec.snd))

lemma bits_cons (k : ℕ) (hk : k ≠ 0) : k.bits = k.bodd :: k.div2.bits := by
  have h := Nat.mod_add_div k 2
  rcases Nat.mod_two_eq_zero_or_one k with e|e
  · have eq : k = 2 * (k/2) := by omega
    rw [Nat.div2_bits_eq_tail,Nat.bodd_eq_bits_head,eq,Nat.bit0_bits _ (by omega)]
    rfl
  · have eq : k = 2 * (k/2) + 1 := by omega
    rw [Nat.div2_bits_eq_tail,Nat.bodd_eq_bits_head,eq,Nat.bit1_bits]
    rfl

lemma result (t k : ℕ) (hk : k ≤ t) (u : List Bool) :
    shift^[t] (k,u) = (0,k.bits.reverse ++ u) := by
  induction t generalizing k u with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hk; simp
  | succ t ih =>
    rw [iterate_succ_apply]
    by_cases h : k = 0
    · subst k
      simpa [shift] using ih 0 (by omega) u
    · rw [show shift (k,u) = (k.div2,k.bodd::u) by simp [shift,h],
        ih _ (by rw [Nat.div2_val]; omega), bits_cons k h]
      simp

theorem reverse_bits : Primrec (fun k : ℕ => k.bits.reverse) := by
  have ht : Primrec (fun k : ℕ => shift^[k] (k,[])) :=
    Primrec.nat_iterate Primrec.id (Primrec.id.pair (Primrec.const []))
      (prim_shift.comp Primrec.snd).to₂
  apply (Primrec.snd.comp ht).of_eq
  intro k
  simp [result k k le_rfl]

end Binary

theorem prim_binary : Primrec binary :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
    (Primrec.const [false]) Binary.reverse_bits

end
end ScalarMpc.Register
#print axioms ScalarMpc.Register.prim_binary
