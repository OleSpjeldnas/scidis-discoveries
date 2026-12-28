import UnaryPinwheelScheduling.SmallPrime
open UnaryPinwheel
noncomputable section
namespace PolyBridge
def Small {α : Type} (size f : α → ℕ) := ∃ d : ℕ, ∀ a, f a ≤ (size a + 2)^d

namespace Small
variable {α : Type} {s f g : α → ℕ}
lemma const (n : ℕ) : Small s (fun _ => n) :=
  ⟨n,fun a => (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left (by omega) n)⟩
lemma self (s : α → ℕ) : Small s s := ⟨1,fun a => by simp⟩
lemma mono (h : Small s f) (hle : ∀ a, g a ≤ f a) : Small s g := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun a => (hle a).trans (hd a)⟩
lemma mul (h : Small s f) (k : Small s g) : Small s (fun a => f a * g a) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := k
  exact ⟨d+e,fun a => by rw [pow_add];exact Nat.mul_le_mul (hd a) (he a)⟩
lemma add (h : Small s f) (k : Small s g) : Small s (fun a => f a + g a) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := k
  refine ⟨max d e+1,fun a => ?_⟩
  rw [pow_succ]
  have h1 := (hd a).trans (Nat.pow_le_pow_right (by omega) (le_max_left d e))
  have h2 := (he a).trans (Nat.pow_le_pow_right (by omega) (le_max_right d e))
  exact (show f a + g a ≤ (s a + 2) ^ max d e * 2 by omega).trans (Nat.mul_le_mul_left _ (by omega))
lemma lim (h : Small s f) : Small s (fun a => limit (f a)) :=
  (const 2).mul ((h.add (const 3)).mul (h.add (const 3)))
lemma compose {β : Type} (h : Small s f) (j : β → α) :
    Small (fun b => s (j b)) (fun b => f (j b)) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun b => hd (j b)⟩
lemma chain {t : α → ℕ} (h : Small s t) (k : Small t f) : Small s f := by
  obtain ⟨d,hd⟩ := h.add (const 2)
  obtain ⟨e,he⟩ := k
  exact ⟨d*e, fun a => by rw [pow_mul];exact (he a).trans (Nat.pow_le_pow_left (hd a) e)⟩
end Small

def peak (i : OrdinaryDaily) := Finset.univ.sup i.b
lemma job_bound (i : OrdinaryDaily) : i.m ≤ i.w * peak i := by
  have h : (i.m : ℚ) ≤ (i.w : ℚ) * (peak i : ℚ) := by
    rw [← i.hsat,Finset.sum_mul]
    calc
      (i.m : ℚ) = ∑ _ : Fin i.m, (1:ℚ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        have hj : i.b j ≤ peak i := Finset.le_sup (f:=i.b) (Finset.mem_univ j)
        have hp : (0:ℚ) < i.b j := by exact_mod_cast i.hb j
        rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hp,one_mul]
        exact_mod_cast hj
  exact_mod_cast h

lemma peak_max (i : OrdinaryDaily) : computableD i.b ≤ peak i := by
  apply Nat.le_of_lt_succ
  apply listMaxAux_lt (Nat.succ_pos _)
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact Nat.lt_succ_of_le (Finset.le_sup (f:=i.b) (Finset.mem_univ j))

lemma small_word {α : Type} {s : α → ℕ} (i : α → OrdinaryDaily)
    (w : Small s fun a => (i a).w) (b : Small s fun a => peak (i a)) :
    Small s fun a => (dailyToPinwheelWord (i a)).length := by
  let p := fun a => computableStretchParams (i a)
  have m : Small s (fun a => (i a).m) := (w.mul b).mono (fun a => job_bound _)
  have d : Small s (fun a => (p a).D) := w.mono (fun a => (p a).hD_lt_w.le)
  have B : Small s (fun a => (p a).B) := by
    apply ((Small.const 1).add (m.mul b)).mono
    intro a
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _ : Fin (i a).m, peak (i a) := Finset.sum_le_sum fun j _ =>
        (Nat.sub_le _ _).trans (Finset.le_sup (f:=(i a).b) (Finset.mem_univ j))
      _ = _ := by simp
  have H : Small s (fun a => (p a).H) := by
    apply (((Small.const 2).mul w).mul w).mono
    intro a
    exact (computableStretchParams_bounds (i a)).1.trans
      (Nat.mul_le_mul_left _ (max_le (i a).hw (p a).hD_lt_w.le))
  have T : Small s (fun a => (p a).T) :=
    (((Small.const 2).mul H).mul ((Small.const 1).add ((B.mul w).mul d))).mono
      (fun a => (computableStretchParams_bounds (i a)).2)
  have k : Small s (fun a => (p a).k) := by
    apply T.mono
    intro a
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (i a).hw)
  have mx : Small s (fun a => max 1 (computableD (i a).b)) :=
    ((Small.const 1).add b).mono fun a => max_le (Nat.le_add_right ..)
      ((peak_max _).trans (Nat.le_add_left ..))
  exact ((m.add (k.mul w)).mul (((T.mul mx).add d).add (Small.const 1))).mono
    (fun a => (dailyToPinwheelWord_size_bounds (i a)).2.2.2.2)
end PolyBridge
#print axioms PolyBridge.small_word
