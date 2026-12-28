import ScalarMpc.CommonLift
/-! Primitive-recursive arithmetic without relying on the behavior of the
default Denumerable instance for rationals. Numerators use two natural limbs
and denominators are strictly positive. -/
namespace ScalarMpc.Register
noncomputable section

def Effective (f : ℕ → ℚ) : Prop :=
  ∃ a b d : ℕ → ℕ, Primrec a ∧ Primrec b ∧ Primrec d ∧
    ∀ n, 0 < d n ∧ f n = ((a n:ℚ)-b n)/d n

namespace Effective
variable {f g : ℕ → ℚ}

theorem const (q : ℚ) : Effective (fun _ => q) := by
  refine ⟨_,_,_,Primrec.const q.num.toNat,Primrec.const (-q.num).toNat,Primrec.const q.den,
    fun n => ⟨q.den_pos,?_⟩⟩
  have h : (q.num.toNat:ℚ)-(-q.num).toNat = q.num := by
    exact_mod_cast Int.toNat_sub_toNat_neg q.num
  rw [h,q.num_div_den]

theorem add (h : Effective f) (k : Effective g) : Effective (fun n => f n + g n) := by
  obtain ⟨a,b,d,ha,hb,hd,h⟩ := h
  obtain ⟨x,y,z,hx,hy,hz,k⟩ := k
  refine ⟨_,_,_,Primrec.nat_add.comp (Primrec.nat_mul.comp ha hz) (Primrec.nat_mul.comp hx hd),
    Primrec.nat_add.comp (Primrec.nat_mul.comp hb hz) (Primrec.nat_mul.comp hy hd),
    Primrec.nat_mul.comp hd hz,fun n => ⟨Nat.mul_pos (h n).1 (k n).1,?_⟩⟩
  dsimp only; rw [(h n).2,(k n).2]
  have hp := (h n).1
  have hq := (k n).1
  push_cast; field_simp; ring

theorem neg (h : Effective f) : Effective (fun n => -f n) := by
  obtain ⟨a,b,d,ha,hb,hd,h⟩ := h
  exact ⟨_,_,_,hb,ha,hd,fun n => ⟨(h n).1,by dsimp only; rw [(h n).2]; ring⟩⟩

theorem sub (h : Effective f) (k : Effective g) : Effective (fun n => f n - g n) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Effective f) (k : Effective g) : Effective (fun n => f n * g n) := by
  obtain ⟨a,b,d,ha,hb,hd,h⟩ := h
  obtain ⟨x,y,z,hx,hy,hz,k⟩ := k
  refine ⟨_,_,_,Primrec.nat_add.comp (Primrec.nat_mul.comp ha hx) (Primrec.nat_mul.comp hb hy),
    Primrec.nat_add.comp (Primrec.nat_mul.comp ha hy) (Primrec.nat_mul.comp hb hx),
    Primrec.nat_mul.comp hd hz,fun n => ⟨Nat.mul_pos (h n).1 (k n).1,?_⟩⟩
  dsimp only; rw [(h n).2,(k n).2]
  push_cast; ring

theorem inv (h : Effective f) : Effective (fun n => (f n)⁻¹) := by
  obtain ⟨a,b,d,ha,hb,hd,h⟩ := h
  have ht := Primrec.nat_add.comp (Primrec.nat_sub.comp ha hb) (Primrec.nat_sub.comp hb ha)
  refine ⟨_,_,_,Primrec.nat_mul.comp hd ha,Primrec.nat_mul.comp hd hb,
    Primrec.ite (Primrec.eq.comp ha hb) (Primrec.const 1) (Primrec.nat_mul.comp ht ht),
    fun n => ?_⟩
  dsimp only; rw [(h n).2]
  by_cases he : a n = b n
  · simp [he]
  have hne : (a n:ℚ)-b n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
  simp only [ite_eq_right he]
  refine ⟨Nat.mul_pos (by omega) (by omega),?_⟩
  have hsq : (((a n-b n+(b n-a n))*(a n-b n+(b n-a n)):ℕ):ℚ) = ((a n:ℚ)-b n)^2 := by
    rcases le_total (b n) (a n) with h'|h'
    · simp only [Nat.sub_eq_zero_of_le h',add_zero,Nat.cast_mul,Nat.cast_sub h']; ring
    · simp only [Nat.sub_eq_zero_of_le h',zero_add,Nat.cast_mul,Nat.cast_sub h']; ring
  rw [hsq,inv_div,Nat.cast_mul,Nat.cast_mul]
  field_simp

theorem div (h : Effective f) (k : Effective g) : Effective (fun n => f n / g n) := by
  simpa only [div_eq_mul_inv] using h.mul k.inv

lemma natpow (b : ℕ) : Primrec (fun n : ℕ => b^n) := by
  have hm : Primrec₂ (fun (_ : ℕ) (x : ℕ) => x*b) :=
    Primrec.nat_mul.comp Primrec.snd (Primrec.const b)
  apply (Primrec.nat_iterate Primrec.id (Primrec.const 1) hm).of_eq
  intro n
  simp only [id_eq]
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ]

theorem parameter (A : Type) [Fintype A] : Effective (Stack.param A) := by
  let b := 2*Fintype.card A+4
  refine ⟨_,_,_,Primrec.const 1,Primrec.const 0,natpow b,fun n => ⟨by unfold b; positivity,?_⟩⟩
  simp [Stack.param,Stack.base,b,inv_pow]

end Effective
end
end ScalarMpc.Register
