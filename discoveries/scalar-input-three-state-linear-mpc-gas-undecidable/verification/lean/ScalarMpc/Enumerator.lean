import ScalarMpc.Recursion
import ScalarMpc.SuccessBit
namespace ScalarMpc.Register.Source
noncomputable section

/-- Running through all paired inputs makes a single bounded evaluation
per stage sufficient. Zero is a sentinel, never a requested positive value. -/
def output (k : ℕ) := bif E k.unpair.1 k.unpair.2 then k.unpair.1 + 1 else 0

lemma output_prim : Primrec output :=
  Primrec.cond (prim.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
    (Primrec.succ.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.const 0)

lemma output_reports (e : ℕ) : (∃ k, output k = e+1) ↔ Reports e := by
  constructor
  · rintro ⟨k,h⟩
    unfold output at h
    cases he : E k.unpair.1 k.unpair.2 <;> simp [he] at h
    exact ⟨k.unpair.2, h ▸ he⟩
  · rintro ⟨t,h⟩
    exact ⟨Nat.pair e t, by simp [output,h]⟩

def stages (p : Block) (k : ℕ) : Store := p.exec^[k] (fun _ => 0)

theorem enumerator : ∃ p : Block, (∀ k, stages p k 0 = k) ∧
    ∀ e, (∃ k, stages p (k+1) 1 = e+1) ↔ Reports e := by
  obtain ⟨q,hq⟩ := Block.compile (Nat.Primrec'.prim_iff₁.mpr output_prim)
    1 (fun _ => 0) (fun _ => Nat.zero_lt_one)
  let p := q.seq (.inc 0)
  have next (k) : stages p (k+1) = p.exec (stages p k) := Function.iterate_succ_apply' _ _ _
  have count (k) : stages p k 0 = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [next]
      simp [p,Block.exec,(hq (stages p k)).2 0 Nat.zero_lt_one,ih]
  refine ⟨p,count,fun e => ?_⟩
  rw [← output_reports]
  apply exists_congr
  intro k
  have ho := (hq (stages p k)).1
  simp only [Block.read,List.Vector.head_ofFn,count] at ho
  rw [next]
  simp only [p,Block.exec,Function.update_of_ne (by decide : (1:ℕ) ≠ 0)]
  rw [ho]

end
end ScalarMpc.Register.Source
