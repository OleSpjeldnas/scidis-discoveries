import Geometry
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Stretch
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
namespace Frontier
open Lower Lower.Lane

variable {d : Region K} {js : List K} {x y z p q t u v s h : K}

def hit (t x : K) : K := if t < x then 1 else 0
abbrev hits (t : K) (js : List K) := tot (hit t) js

theorem hits_ge (t : K) (js : List K) : 0 ≤ hits t js :=
  tot_nonneg (by intro x _; unfold hit; grind)

theorem hits_mono (e : t ≤ u) (js : List K) : hits u js ≤ hits t js :=
  tot_le (by intro x _; unfold hit; grind)

theorem hits_vol (pos : ∀ x ∈ js, 0 < x) (pt : 0 ≤ t) (n : K)
    (large : n ≤ hits t js) : n*t ≤ mass js := by
  have h : hits t js*t ≤ mass js := by
    clear large
    induction js with
    | nil => simp only [hits,mass,tot]; grind
    | cons a js ih =>
      simp only [List.forall_mem_cons] at pos
      have := ih pos.2
      simp only [mass,hits,tot,id] at *
      simp only [hit] at *
      split <;> try split <;> try split
      all_goals grind
  have := OrderedRing.mul_le_mul_of_nonneg_left large pt
  grind

def Budget (f : K → K) (s b : K) : Prop :=
  ∀ l : List K, (∀ x ∈ l, 0 ≤ x) → mass l ≤ s → tot f l ≤ b

theorem budget_sum {a b c A B C : K} {f : K → K}
    (fit : Feasible [a,b,c] js) (sa : Budget f a A)
    (sb : Budget f b B) (sc : Budget f c C) : tot f js ≤ A+B+C := by
  obtain ⟨l,ok⟩ := fit
  have perm := ok.caps_eq
  have len := perm.length_eq
  simp only [List.length_map,List.length_cons,List.length_nil] at len
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, l = [i,j,k] := by
    match l with
    | [i,j,k] => exact ⟨i,j,k,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  rw [← tot_perm f ok.jobs_eq,tot_flat]
  have one (w : Bin K) (m : w ∈ [i,j,k]) :=
    fun (b : K) (h : Budget f w.s b) => h w.jobs (ok.nonneg w m) (ok.fit w m)
  have i' := one i (by simp)
  have j' := one j (by simp)
  have k' := one k (by simp)
  have eq : i.s=a ∧ ([j.s,k.s] : List K).Perm [b,c] ∨
      i.s=b ∧ ([j.s,k.s] : List K).Perm [a,c] ∨
      i.s=c ∧ ([j.s,k.s] : List K).Perm [a,b] := by
    have m : i.s ∈ [a,b,c] := perm.mem_iff.mp (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    simp only [List.map_cons,List.map_nil] at perm
    rcases m with e|e|e
    · exact .inl ⟨e,(show [a,j.s,k.s].Perm [a,b,c] by rw [e] at perm; exact perm).cons_inv⟩
    · right; left; refine ⟨e,?_⟩
      have p := perm.trans (List.Perm.swap _ _ _)
      rw [←e] at p; exact p.cons_inv
    · right; right; refine ⟨e,?_⟩
      have p := perm.trans (List.perm_middle (l₁:=[a,b]) (l₂:=[]) (a:=c))
      rw [←e] at p; exact p.cons_inv
  have two {m n : K} (p : [j.s,k.s].Perm [m,n]) : j.s=m ∧ k.s=n ∨ j.s=n ∧ k.s=m := by
    have h : j.s ∈ [m,n] := p.mem_iff.mp (by simp)
    have := tot_perm id p
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    simp only [tot,id] at this; grind
  simp only [tot]
  rcases eq with ⟨e,p⟩|⟨e,p⟩|⟨e,p⟩ <;> have := two p <;> grind

def ticket (t m s x : K) : K :=
  if t < x then 20 else if m < x then 2 else if s < x then 1 else 0

theorem ticket_mass {m : K} (sm : s ≤ m) (ps : 0 ≤ s)
    (nn : ∀ x ∈ js, 0 ≤ x) (all : ∀ x ∈ js, x ≤ t) :
    s * tot (ticket t m s) js ≤ 2*mass js := by
  induction js with
  | nil => simp only [tot,mass]; grind
  | cons a l ih =>
    simp only [List.forall_mem_cons] at nn all
    have := ih nn.2 all.2
    simp only [tot,mass,id] at *
    simp only [ticket] at *
    split <;> try split <;> try split
    all_goals grind

theorem ticket_budget {m e : K} (sm : s ≤ m) (ps : 0 ≤ s)
    (small : h ≤ 10*s) (big : h ≤ 2*t)
    (eok : (e=0 ∧ h ≤ t+s) ∨ (e=1 ∧ h ≤ t+2*s ∧ h ≤ t+m) ∨
      (e=2 ∧ h ≤ t+3*s ∧ h ≤ t+s+m)) :
    Budget (ticket t m s) h (20+e) := by
  intro l nn hl
  by_cases has : ∃ x ∈ l, t < x
  · obtain ⟨x,mx,hi⟩ := has
    obtain ⟨l,r,rfl⟩ := List.append_of_mem mx
    have p : (l++x::r).Perm (x::(l++r)) := List.perm_middle
    have mass' : mass (l++r) < h-t := by
      have := tot_perm id p
      simp only [tot,id,mass] at *; grind
    rw [tot_perm _ p,tot]
    have nn' : ∀ y ∈ l++r, 0 ≤ y := fun y my => nn y (p.mem_iff.mpr (by simp [my]))
    have all : ∀ y ∈ l++r, y ≤ t := by
      intro y my
      have : y ≤ mass (l++r) := tot_ge_one (f:=id) nn' my
      grind
    suffices rest : tot (ticket t m s) (l++r) ≤ e by
      simp only [ticket,ite_eq_left hi] at *; grind
    generalize l++r = w at *
    by_cases any : ∃ y ∈ w, s < y
    · obtain ⟨y,my,hy⟩ := any
      obtain ⟨l,r,rfl⟩ := List.append_of_mem my
      have p' : (l++y::r).Perm (y::(l++r)) := List.perm_middle
      have mass'' : y+mass (l++r) < h-t := by
        have := tot_perm id p'
        simp only [tot,id,mass] at *; grind
      have ly := all y (by simp)
      rw [tot_perm _ p',tot]
      have nn'' : ∀ z ∈ l++r, 0 ≤ z := fun z mz => nn' z (p'.mem_iff.mpr (by simp [mz]))
      have pos : 0 ≤ mass (l++r) := tot_nonneg nn''
      by_cases other : ∃ z ∈ l++r, s < z
      · obtain ⟨z,mz,hz⟩ := other
        obtain ⟨l',r',q⟩ := List.append_of_mem mz
        have p'' : (l++r).Perm (z::(l'++r')) := by rw [q]; exact List.perm_middle
        have lz := all z (p'.mem_iff.mpr (by simp [mz]))
        have mz' : z+mass (l'++r') = mass (l++r) := (tot_perm id p'').symm
        have nnz : ∀ u ∈ l'++r', 0 ≤ u :=
          fun u mu => nn'' u (p''.mem_iff.mpr (by simp [mu]))
        have pz : 0 ≤ mass (l'++r') := tot_nonneg nnz
        have zero : tot (ticket t m s) (l'++r') ≤ 0 := by
          apply tot_nonpos
          intro u mu
          have : u ≤ mass (l'++r') := tot_ge_one (f:=id) nnz mu
          unfold ticket; grind
        rw [tot_perm _ p'',tot]
        unfold ticket at *
        grind
      · have zero : tot (ticket t m s) (l++r) ≤ 0 := by
          apply tot_nonpos
          intro z mz
          have := all z (p'.mem_iff.mpr (by simp [mz]))
          have h : ¬ s < z := fun zz => other ⟨z,mz,zz⟩
          unfold ticket; grind
        unfold ticket at *
        grind
    · have zero : tot (ticket t m s) w ≤ 0 := by
        apply tot_nonpos
        intro y my
        have := all y my
        have h : ¬ s < y := fun yy => any ⟨y,my,yy⟩
        unfold ticket; grind
      grind
  · have all : ∀ y ∈ l, y ≤ t := by
      intro y my
      have h : ¬ t < y := fun yy => has ⟨y,my,yy⟩
      grind
    have := ticket_mass sm ps nn all
    apply Classical.byContradiction; intro bad
    have lt : 20 < tot (ticket t m s) l := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 20 ≤ tot (ticket t m s) l by grind) ps
    have sp : 0 < s := by
      by_cases se : s = 0
      · have zero : tot (ticket t m s) l ≤ 0 := by
          apply tot_nonpos
          intro y my
          have : y ≤ mass l := tot_ge_one (f:=id) nn my
          unfold ticket; grind
        grind
      · grind
    have := OrderedRing.mul_lt_mul_of_pos_left lt sp
    grind

end Frontier
end Stretch
