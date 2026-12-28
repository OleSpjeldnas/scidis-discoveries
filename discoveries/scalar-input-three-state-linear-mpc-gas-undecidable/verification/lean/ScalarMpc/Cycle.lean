import ScalarMpc.Compile
namespace ScalarMpc.Register
open Clock ClockBridge Filter
noncomputable section

def trailer : Code := [scale 1, scale 1, lin 2 (1/4)]
def repair := mulQ (1/2) ⋙ᵣ lower (13/20) ⋙ᵣ lower (13/20)

lemma repair_ok : Builds repair :=
  (buildM _ (by norm_num) (by norm_num)).comp
    ((buildL _ (by norm_num)).comp (buildL _ (by norm_num)))

lemma cancel (N j : ℕ) : repair ⋙ᵣ run N j trailer = skip := by
  simp only [repair, trailer, scale, run, lin_single, comp_skip]
  apply equal
  · simp [comp, total, lower, mulQ, skip]
  · intro x; simp [comp, total, lower, mulQ, skip]; ring

lemma trailing_adm {N : ℕ} (hN : 10 ≤ N) {w : Code} (hw : Ordinary N w)
    (hl : w.length = N-2) : ∀ i (hi : i < (w++trailer).length),
      (w++trailer)[i].Admissible N i := by
  intro i hi
  by_cases h : i < w.length
  · rw [List.getElem_append_left h]
    have hm := hw w[i] (List.getElem_mem h)
    simpa only [LocalPhase.Admissible, show i ≠ N by omega, show 0 ≠ N by omega,
      show ¬ (i = N-2 ∨ i = N-1) by omega, show ¬ (0 = N-2 ∨ 0 = N-1) by omega,
      ↓reduceIte] using hm
  rw [List.getElem_append_right (le_of_not_gt h)]
  rw [List.length_append, show trailer.length = 3 by rfl] at hi
  rcases (show i = N-2 ∨ i = N-1 ∨ i = N by omega) with rfl'|rfl'|rfl'
  · subst i
    simp only [show N-2-w.length = 0 by omega]
    norm_num [trailer, scale, lin, LocalPhase.Admissible, show N-2 ≠ N by omega]
  · subst i
    simp only [show N-1-w.length = 1 by omega]
    norm_num [trailer, scale, lin, LocalPhase.Admissible, show N-1 ≠ N by omega]
  · subst i
    simp only [show N-w.length = 2 by omega]
    norm_num [trailer, lin, LocalPhase.Admissible]

def Linked {N : ℕ} (S : PhaseSpec N) (w : Code) : Prop :=
  w.length = N+1 ∧ ∀ i (hi : i < w.length) (hi' : i < N+1), S.phases ⟨i,hi'⟩ = w[i]

theorem assemble {a : Act} (h : Builds a) :
    ∃ (N : ℕ) (S : PhaseSpec N) (w : Code), Linked S w ∧ run N 0 w = a := by
  obtain ⟨C,hC⟩ := h.comp repair_ok
  obtain ⟨p,hp,hN,hp'⟩ := (hC.and (size_large.and (eventually_ge_atTop (C+12)))).exists
  have hspace : 0 + C*p + 10 ≤ size p - 2 := by
    unfold size
    have : C*p + 12 ≤ 2*p^2 := by nlinarith
    omega
  obtain ⟨u,hu,hl,hr⟩ := hp 0 (by omega)
  obtain ⟨ha,hb,hc⟩ := pad_info hN (show 10 ≤ size p-2-u.length by omega)
  let v := u ++ pad (size p-2-u.length)
  have hv : v.length = size p - 2 := by unfold v; rw [List.length_append, hb]; omega
  have hw := trailing_adm hN (ordinary_append hu ha) hv
  let w := v ++ trailer
  have hwl : w.length = size p+1 := by
    unfold w
    rw [List.length_append, hv, show trailer.length = 3 by rfl]; omega
  let S : PhaseSpec (size p) :=
    ⟨hN, size_even p, fun i => w[i.val]'(by omega), fun i => hw _ (by change i.val < w.length; omega)⟩
  refine ⟨size p,S,w,⟨hwl,fun _ _ _ => rfl⟩,?_⟩
  unfold w v
  rw [run_append, run_append, hr, hc, comp_skip, assoc, cancel, comp_skip]

def infinite (a : Act) := ∃ x : ℕ → Pt, ∀ n, a.ok (x n) ∧ x (n+1) = a.go (x n)
def bounded (a : Act) := ∃ K : Set Pt, IsCompact K ∧ ∀ x, a.ok x → x ∈ K

variable {N : ℕ} (S : PhaseSpec N)

def atTime (t : ℕ) : Act :=
  let i : Fin (N+1) := ⟨t%(N+1), Nat.mod_lt _ (by omega)⟩
  ⟨fun x => S.evalPhaseJ 1 i x = S.evalPhaseF 1 i x, S.normStep 1 i⟩

lemma step_link {w : Code} (hw : Linked S w) (k i : ℕ) (hi : i < w.length) :
    atTime S (i+(N+1)*k) = single N i w[i] := by
  have h : i < N+1 := by rw [← hw.1]; exact hi
  have he : (⟨(i+(N+1)*k)%(N+1),Nat.mod_lt _ (by omega)⟩ : Fin (N+1)) = ⟨i,h⟩ := by
    apply Fin.ext
    exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt h)
  unfold atTime
  simp only [he]
  rw [← hw.2 i hi h]
  rfl

def Moves (x : ℕ → Pt) := ∀ t, x (t+1) = (atTime S t).go (x t)

lemma track {x : ℕ → Pt} (hm : Moves S x) (k j : ℕ) (w : Code)
    (hk : ∀ i (hi : i < w.length), atTime S (j+i+(N+1)*k) = single N (j+i) w[i]) :
    (run N j w).go (x (j+(N+1)*k)) = x (j+w.length+(N+1)*k) ∧
    ((run N j w).ok (x (j+(N+1)*k)) ↔
      ∀ i < w.length, (atTime S (j+i+(N+1)*k)).ok (x (j+i+(N+1)*k))) := by
  induction w generalizing j with
  | nil => simp [run, skip, total]
  | cons p w ih =>
    have h0 : atTime S (j+(N+1)*k) = single N j p := hk 0 (by simp)
    have h1 : (single N j p).go (x (j+(N+1)*k)) = x (j+1+(N+1)*k) := by
      rw [← h0, ← hm, show j+(N+1)*k+1 = j+1+(N+1)*k by omega]
    have htail : ∀ i (hi : i < w.length),
        atTime S (j+1+i+(N+1)*k) = single N (j+1+i) w[i] := by
      intro i hi
      rw [show j+1+i = j+(i+1) by omega]
      exact hk (i+1) (by simp [hi])
    obtain ⟨hg,ho⟩ := ih (j+1) htail
    simp only [run, comp, h1, hg, ho, List.length_cons, show j+1+w.length=j+(w.length+1) by omega,
      true_and]
    constructor
    · rintro ⟨ha,hb⟩ (_|i) hi
      · simpa [h0] using ha
      · simpa only [show j+1+i = j+(i+1) by omega] using hb i (by omega)
    · intro h
      refine ⟨by simpa [h0] using h 0 (by omega), fun i hi => ?_⟩
      simpa only [show j+1+i = j+(i+1) by omega] using h (i+1) (by omega)

lemma round_link {w : Code} (hw : Linked S w) {x : ℕ → Pt} (hm : Moves S x) (k : ℕ) :
    (run N 0 w).go (x ((N+1)*k)) = x ((N+1)*(k+1)) ∧
    ((run N 0 w).ok (x ((N+1)*k)) ↔
      ∀ i < N+1, (atTime S (i+(N+1)*k)).ok (x (i+(N+1)*k))) := by
  have h := track S hm k 0 w (fun i hi => by
    rw [zero_add]
    exact step_link S hw k i hi)
  simpa only [zero_add, hw.1, Nat.mul_succ, add_comm (N+1) ((N+1)*k)] using h

def SequenceFrom (x : Pt) : ℕ → Pt
  | 0 => x
  | t+1 => (atTime S t).go (SequenceFrom x t)

theorem runs_iff {w : Code} (hw : Linked S w) :
    S.HasCyclicRun ↔ infinite (run N 0 w) := by
  constructor
  · rintro ⟨x,hx⟩
    have hm : Moves S x := fun t => (hx t).2
    refine ⟨fun k => x ((N+1)*k),fun k => ?_⟩
    obtain ⟨hg,ho⟩ := round_link S hw hm k
    exact ⟨ho.mpr (fun i _ => (hx _).1), hg.symm⟩
  · rintro ⟨y,hy⟩
    let x := SequenceFrom S (y 0)
    have hm : Moves S x := by intro t; exact SequenceFrom.eq_2 _ _ _
    have hx (k : ℕ) : x ((N+1)*k) = y k := by
      induction k with
      | zero => simp [x, SequenceFrom]
      | succ k ih => rw [← (round_link S hw hm k).1, ih, (hy k).2]
    refine ⟨x, fun t => ⟨?_, hm t⟩⟩
    change (atTime S t).ok (x t)
    have h := (round_link S hw hm (t/(N+1))).2.mp (by rw [hx]; exact (hy _).1)
      (t%(N+1)) (Nat.mod_lt _ (by omega))
    simpa only [Nat.mod_add_div] using h

lemma max_cont : ∀ {l : List QPiece} (h : l ≠ []),
    Continuous (fun x : Pt => listMax (eval x) l h)
  | [_], _ => by simp only [listMax, eval]; fun_prop
  | _ :: a :: l, _ => by
    simp only [listMax]
    exact Continuous.max (by unfold eval; fun_prop) (max_cont (List.cons_ne_nil a l))

lemma min_cont : ∀ {l : List QPiece} (h : l ≠ []),
    Continuous (fun x : Pt => listMin (eval x) l h)
  | [_], _ => by simp only [listMin, eval]; fun_prop
  | _ :: a :: l, _ => by
    simp only [listMin]
    exact Continuous.min (by unfold eval; fun_prop) (min_cont (List.cons_ne_nil a l))

lemma run_cont (j : ℕ) (w : Code) : Continuous (run N j w).go := by
  induction w generalizing j with
  | nil => exact continuous_id
  | cons p w ih =>
    have h : Continuous (extremum N j p.Qlist p.hQ_ne) := by
      unfold extremum
      by_cases hb : 0 < Bval N 1 (j+1)
      · simp only [hb, ↓reduceIte]; exact max_cont p.hQ_ne
      · simp only [hb, ↓reduceIte]; exact min_cont p.hQ_ne
    rw [run]
    exact (ih _).comp (h.prodMk (continuous_snd.sub (continuous_const.mul h)))

theorem bounded_runs {w : Code} (hw : Linked S w) (hb : bounded (run N 0 w)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℕ → Pt, Moves S x → (∀ t, (atTime S t).ok (x t)) →
      ∀ t, |(x t).2 + (x t).1| ≤ M ∧ |(x t).2| ≤ M := by
  obtain ⟨K,hK,hb⟩ := hb
  have hc : IsCompact (⋃ i : Fin (N+1), (run N 0 (w.take i.val)).go '' K) :=
    isCompact_iUnion fun i => hK.image (run_cont _ _)
  obtain ⟨M,hM⟩ := hc.bddAbove_image
    (f := fun x : Pt => max |x.2+x.1| |x.2|) (by fun_prop)
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro x hm ho t
  let k := t/(N+1)
  let i : Fin (N+1) := ⟨t%(N+1), Nat.mod_lt _ (by omega)⟩
  have hstart : x ((N+1)*k) ∈ K :=
    hb _ ((round_link S hw hm k).2.mpr (fun _ _ => ho _))
  have ht : (w.take i.val).length = i.val := by
    rw [List.length_take, hw.1, min_eq_left i.isLt.le]
  have hpart := (track S hm k 0 (w.take i.val) (by
    intro j hj
    rw [zero_add, List.getElem_take]
    exact step_link S hw k _ _)).1
  rw [zero_add, zero_add, ht, show i.val + (N+1)*k = t by exact Nat.mod_add_div _ _] at hpart
  have hmem : x t ∈ ⋃ i : Fin (N+1), (run N 0 (w.take i.val)).go '' K :=
    Set.mem_iUnion.mpr ⟨i, _, hstart, hpart⟩
  exact max_le_iff.mp ((hM ⟨x t,hmem,rfl⟩).trans (le_max_right 0 M))

theorem toMPC {a : Act} (h : Builds a) (hb : bounded a) :
    ∃ (I : MPCInstance) (T : Vec3 → Vec3), I.Realizes T ∧
      (∀ i, I.h i = 0) ∧ (∀ i, I.d i = -1) ∧ I.b = ![0,0,1] ∧
      (IsGAS T ↔ ¬ infinite a) := by
  obtain ⟨n,S,w,hw,ha⟩ := assemble h
  subst a
  obtain ⟨M,hM,hb'⟩ := bounded_runs S hw hb
  obtain ⟨_,I,T,_,hR,hh,hd,hb,hiff⟩ :=
    S.exists_clock_to_MPC_of_bound M hM (fun x hx =>
      hb' x (fun t => (hx t).2) (fun t => (hx t).1))
  exact ⟨I,T,hR,hh,hd,hb,by rw [hiff, runs_iff S hw]⟩

end
end ScalarMpc.Register
