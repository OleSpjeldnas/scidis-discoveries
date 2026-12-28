import UnaryPinwheelScheduling.Loop
open UnaryPinwheel PolyBridge
namespace Loop

def Bound {α : Type} (t : Term α) :=
  ∃ B : ℕ → ℕ, Small id B ∧ ∀ n (v : Word) (x : α → ℕ), v.length ≤ n →
    (∀ i, x i ≤ n) → (run v x t).work ≤ B n

theorem poly {α : Type} (t : Term α) : Bound t := by
  induction t with
  | lit i => exact ⟨_,Small.const (i+1),fun _ _ _ _ _ => by simp [run,charge]⟩
  | var i =>
    refine ⟨_,(Small.self id).add (Small.const 1),fun n v x _ hx => ?_⟩
    simpa [run,charge] using hx i
  | len =>
    refine ⟨_,(Small.self id).add (Small.const 1),fun n v x hv _ => ?_⟩
    simpa [run,charge] using hv
  | get t ht =>
    obtain ⟨B,h,k⟩ := ht
    refine ⟨_,h.add (Small.const 2),fun n v x hv hx => ?_⟩
    specialize k n v x hv hx
    simp only [run,charge]
    cases v[(run v x t).val]?.getD false <;> simp [Bool.toNat] <;> omega
  | op o t u ht hu =>
    obtain ⟨B,h,k⟩ := ht
    obtain ⟨C,g,l⟩ := hu
    refine ⟨_,(((h.add g).add (h.add g)).add (h.mul g)).add (Small.const 1),fun n v x hv hx => ?_⟩
    specialize k n v x hv hx
    specialize l n v x hv hx
    have a := (cost v x t).trans k
    have b := (cost v x u).trans l
    have := calc_le o (run v x t).val (run v x u).val
    have := Nat.mul_le_mul a b
    simp only [run,charge]
    omega
  | cond t u z ht hu hz =>
    obtain ⟨B,h,k⟩ := ht
    obtain ⟨C,g,l⟩ := hu
    obtain ⟨D,f,m⟩ := hz
    refine ⟨_,(((h.add g).add f).add (g.add f)).add (Small.const 1),fun n v x hv hx => ?_⟩
    specialize k n v x hv hx
    specialize l n v x hv hx
    specialize m n v x hv hx
    have := cost v x u
    have := cost v x z
    simp only [run,charge]
    split <;> omega
  | loop t u z body ht hu hz hb =>
    obtain ⟨B,h,k⟩ := ht
    obtain ⟨C,g,l⟩ := hu
    obtain ⟨D,f,m⟩ := hz
    obtain ⟨E,b,j⟩ := hb
    have r := ((Small.self id).add h).add g
    have y := r.chain (b.compose (fun n => n + B n + C n))
    have w := (h.add (Small.const 1)).mul ((g.add y).add (Small.const 1))
    refine ⟨_,((((h.add g).add f).add w).add g).add (Small.const 1),fun n v x hv hx => ?_⟩
    specialize k n v x hv hx
    specialize l n v x hv hx
    specialize m n v x hv hx
    have a := (cost v x t).trans k
    have d := (cost v x u).trans l
    let F := fun i z => run v (frame x i z) body
    have hi : ∀ i < (run v x t).val, ∀ q ≤ (run v x u).val,
        (F i q).work ≤ E (n+B n+C n) := by
      intro i hi q hq
      apply j _ _ _ (by omega)
      rintro (_|(_|i)) <;> simp only [frame]
      · omega
      · omega
      · exact (hx i).trans (by omega)
    have bound := (iter_work (a := (run v x z).val) _ hi).trans
      (Nat.mul_le_mul (Nat.add_le_add_right a 1) (Nat.add_le_add_right
        (Nat.add_le_add_right d (E (n+B n+C n))) 1))
    have val := (iter_cap (run v x u).val (run v x z).val F (run v x t).val).trans d
    simp only [run,charge]
    unfold F at bound val
    omega
end Loop
#print axioms Loop.poly
