import ScalarMpc.Lower
namespace ScalarMpc.Register.Source.Cmd
open Function
noncomputable section

structure Reg where
  pc : List Cmd
  main : Store
  aux : Store
  tmp : ℕ

/-- Empty continuation is the unique report instruction. Its successor
restarts the stage without touching counters. -/
def step (root : Cmd) : Reg → Reg
  | ⟨[],s,a,r⟩ => ⟨[root],s,a,r⟩
  | ⟨nop::l,s,a,r⟩ => ⟨l,s,a,r⟩
  | ⟨inc i::l,s,a,r⟩ => ⟨l,update s i (s i+1),a,r⟩
  | ⟨tick k::l,s,a,r⟩ => ⟨l,s,update a k (a k+1),r⟩
  | ⟨mark::l,s,a,r⟩ => ⟨l,s,a,r+1⟩
  | ⟨seq p q::l,s,a,r⟩ => ⟨p::q::l,s,a,r⟩
  | ⟨consume i p::l,s,a,r⟩ =>
      if s i = 0 then ⟨l,s,a,r⟩ else ⟨p::consume i p::l,update s i (s i-1),a,r⟩
  | ⟨spend k p::l,s,a,r⟩ =>
      if a k = 0 then ⟨l,s,a,r⟩ else ⟨p::spend k p::l,s,update a k (a k-1),r⟩
  | ⟨drain p::l,s,a,r⟩ =>
      if r = 0 then ⟨l,s,a,r⟩ else ⟨p::drain p::l,s,a,r-1⟩

def Path (c : Cmd) (x y : Reg) := ∃ n : ℕ, (step c)^[n] x = y ∧
  ∀ i < n, ((step c)^[i] x).pc ≠ []

lemma Path.single {c : Cmd} {x y : Reg} (h : x.pc ≠ []) (e : step c x = y) :
    Path c x y := by
  refine ⟨1,e,fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  exact h

lemma Path.trans {c : Cmd} {x y z : Reg} (h : Path c x y) (g : Path c y z) : Path c x z := by
  obtain ⟨m,e,he⟩ := h
  obtain ⟨n,f,hf⟩ := g
  refine ⟨n+m,by rw [iterate_add_apply,e,f],fun i hi => ?_⟩
  by_cases h : i < m
  · exact he _ h
  obtain ⟨j,rfl⟩ : ∃ j, i = j+m := ⟨i-m,by omega⟩
  rw [iterate_add_apply,e]
  exact hf j (by omega)

theorem trace {p s a r t b v} (h : Runs p s a r t b v) (c : Cmd) (l : List Cmd) :
    Path c ⟨p::l,s,a,r⟩ ⟨l,t,b,v⟩ := by
  induction h generalizing l with
  | nop | inc | tick | mark | d0 => exact .single (by simp) rfl
  | seq _ _ hp hq => exact .trans (.single (by simp) rfl) ((hp _).trans (hq l))
  | c0 he | s0 he => exact .single (by simp) (by simp [step,he])
  | c1 _ _ hp hq | s1 _ _ hp hq | d1 _ _ hp hq =>
    refine .trans (.single (by simp) ?_) ((hp _).trans (hq l))
    simp [step]

end
end ScalarMpc.Register.Source.Cmd
