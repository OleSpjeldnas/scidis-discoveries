import ScalarMpc.ScanRegisters
namespace ScalarMpc.Register.Scan.Layout
open Classical Function Source Source.Cmd
noncomputable section

/-- A closed finite set of continuations suffices even for unreachable
stores. The branch bit can be evaluated by a dummy all-zero or all-one
store because a single instruction inspects at most one register. -/
structure FiniteCode (c : Cmd) where
  L : List (List Cmd)
  B : ℕ
  stop : [] ∈ L
  start : [c] ∈ L
  closed : Closed c L
  bound : ∀ l ∈ L, address l < B

namespace FiniteCode
variable {c : Cmd} (E : FiniteCode c)

abbrev Label := {l : List Cmd // l ∈ E.L}

instance : Fintype E.Label := Fintype.ofList E.L.attach (List.mem_attach _)

def program : Program E.Label (width E.B) where
  entry := ⟨[c],E.start⟩
  report := ⟨[],E.stop⟩
  dec u := dec E.B u.val
  inc u := inc E.B u.val
  next u z := ⟨Layout.next c u.val z,
    E.closed ⟨u.val,fun _ => bit z,fun _ => bit z,bit z⟩ u.property⟩

lemma succ (c : Cmd) (t : ℕ) : Cmd.atTime c (t+1) = Cmd.step c (Cmd.atTime c t) :=
  iterate_succ_apply' ..

def stage (t : ℕ) : E.Label := ⟨(Cmd.atTime c t).pc,by
  induction t with
  | zero => exact E.start
  | succ t ih => rw [succ]; exact E.closed _ ih⟩

def counters : Counters E.program where
  pos := by unfold width; omega
  q := E.stage
  v t := pack E.B (Cmd.atTime c t)
  start := Subtype.ext rfl
  zero := by
    intro i
    unfold pack
    split
    · rename_i h
      change val (Cmd.start c (fun _ => 0)) h.choose = 0
      cases h.choose <;> rfl
    · rfl
  dec t := (within E.B (E.stage t).val (E.bound _ (E.stage t).property)).1
  inc t := (within E.B (E.stage t).val (E.bound _ (E.stage t).property)).2
  next t := by
    apply Subtype.ext
    change Layout.next c (Cmd.atTime c t).pc _ = (Cmd.atTime c (t+1)).pc
    rw [succ]
    exact pc E.B c (Cmd.atTime c t)
  change t i hi _ := by
    rw [succ]
    exact Layout.change E.B c _ i hi

lemma miss (n : ℕ) : E.counters.trace.Miss n ↔ ¬ c.Emits n := by
  have q (t : ℕ) : E.counters.trace.q t = E.program.report ↔ (Cmd.atTime c t).pc = [] :=
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have x (t : ℕ) : E.counters.trace.x t (width E.B) = (Cmd.atTime c t).main 1 := by
    rw [Counters.first]
    change pack E.B (Cmd.atTime c t) (width E.B) = _
    rw [← code_first,pack_at]
    rfl
  unfold Trace.Miss
  simp only [q,x,Cmd.Emits,ReportsAt,Cmd.atTime,not_exists,not_and,ne_eq]

end FiniteCode
end
end ScalarMpc.Register.Scan.Layout
#print axioms ScalarMpc.Register.Scan.Layout.FiniteCode.miss
