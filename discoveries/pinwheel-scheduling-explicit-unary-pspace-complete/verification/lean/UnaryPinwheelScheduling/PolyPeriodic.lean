import UnaryPinwheelScheduling.PolyRecover
noncomputable section
open UnaryPinwheel
namespace PolyBridge
open scoped Classical
set_option maxHeartbeats 600000
variable {I : OrdinaryDaily}

theorem periodic_run (S : OrdinaryDailySchedule I) :
    ∃ (R : OrdinaryDailySchedule I) (N : ℤ), 0 < N ∧ R.phase = S.phase ∧
      ∀ j t, R.hour j (t+N) = R.hour j t := by
  let L : ℕ := ∏ i, I.b i
  have lp : 0 < L := Nat.pos_of_ne_zero (by
    intro h
    obtain ⟨i,_,he⟩ := Finset.prod_eq_zero_iff.mp h
    have := I.hb i;omega)
  have ld (j) : I.b j ∣ L := Finset.dvd_prod_of_mem I.b (Finset.mem_univ j)
  obtain ⟨i,p,hp,he⟩ := Cal.first_repeat
    (fun i j (r : Fin L) => S.hour j ((i:ℤ)*L+r.val))
  let N : ℤ := (p:ℤ)*L
  have ln : (L:ℤ) ≤ N := by
    unfold N
    simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ p by omega) (Int.natCast_nonneg L)
  have np : 0 < N := by omega
  let rep := fun t : ℤ => (i:ℤ)*L + t % N
  have md (j) (t : ℤ) : rep t % I.b j = t % I.b j := by
    have a : (L:ℤ) ∣ rep t - t := by
      refine ⟨(i:ℤ) - p * (t / N), ?_⟩
      have := Int.emod_add_mul_ediv t N
      unfold rep
      rw [show t % N = t - N * (t / N) by omega]
      unfold N;ring
    exact (Int.modEq_iff_dvd.mpr ((Int.natCast_dvd_natCast.mpr (ld j)).trans a)).symm
  have step (j) (t : ℤ) : S.hour j (rep (t+I.b j)) = S.hour j (rep t + I.b j) := by
    have h₀ := Int.emod_nonneg t np.ne'
    have h₁ := Int.emod_lt_of_pos t np
    have hb := Nat.le_of_dvd lp (ld j)
    unfold rep
    rw [← Int.emod_add_emod t N (I.b j)]
    by_cases h : t % N + I.b j < N
    · rw [Int.emod_eq_of_lt (by omega) h,add_assoc]
    let r : Fin L := ⟨(t % N + I.b j - N).toNat, by omega⟩
    have hr : (r.val:ℤ) = t % N + I.b j - N := by simp only [r];omega
    have hq := congrFun (congrFun he j) r
    rw [Nat.cast_add,add_mul,hr] at hq
    rw [show (t % N + I.b j) % N = t % N + I.b j - N from by
          rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]]
    rw [←hq]
    congr 1
    unfold N;ring
  let R : OrdinaryDailySchedule I := { S with
    hour := fun j t => S.hour j (rep t)
    hdistinct := fun t j k h g => S.hdistinct _ j k ((md _ _).trans h) ((md _ _).trans g)
    hascent := by
      intro j t h
      rw [step]
      exact S.hascent _ _ ((md _ _).trans h) }
  exact ⟨R,N,np,rfl,fun j t => by simp only [R,rep,Int.add_emod_right]⟩
end PolyBridge
#print axioms PolyBridge.periodic_run

namespace PolyBridge
variable {I : OrdinaryDaily}
theorem stationary (R : OrdinaryDailySchedule I) {N : ℤ} (hp : 0 < N)
    (hr : ∀ j t, R.hour j (t+N) = R.hour j t)
    (j : Fin I.m) (hj : I.d j = 0) {t s : ℤ}
    (ht : t % I.b j = R.phase j) (hs : s % I.b j = R.phase j) :
    R.hour j t = R.hour j s := by
  have mono (a b : ℤ) (ha : a % I.b j = R.phase j) (hb : b % I.b j = R.phase j) :
      (R.hour j b).val ≤ (R.hour j a).val := by
    have iter (k : ℕ) : (R.hour j (a + k * I.b j)).val ≤ (R.hour j a).val := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
        have h := R.hascent j (a + k * I.b j) (by rw [Int.add_mul_emod_self_right];exact ha)
        rw [hj,add_zero] at h;exact h.trans ih
    have he : a ≡ b [ZMOD (I.b j:ℤ)] := ha.trans hb.symm
    obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp he
    let k := (q % N).toNat
    have hk : (k:ℤ) = q % N := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
    have hi : a + (k:ℤ)*I.b j + (q/N*I.b j)*N = b := by
      rw [hk,← show a + (b-a) = b by omega,hq]
      calc
        _ = a + (I.b j:ℤ)*(q%N + N*(q/N)) := by ring
        _ = _ := by rw [Int.emod_add_mul_ediv]
    have pe := periodic_int_of_step (P:=fun u => R.hour j u = R.hour j b)
      (c:=N) (fun u => by rw [hr]) (a+(k:ℤ)*I.b j) (q/N*I.b j)
    rw [hi] at pe
    rw [←pe.mp rfl]; exact iter k
  exact Fin.ext (le_antisymm (mono s t hs ht) (mono t s ht hs))

theorem rigid_run (S : OrdinaryDailySchedule I) :
    ∃ R : OrdinaryDailySchedule I, R.phase = S.phase ∧
      ∀ j, I.d j = 0 → ∀ t, t % I.b j = R.phase j → R.hour j t = R.hour j (R.phase j) := by
  obtain ⟨R,N,hp,h,hr⟩ := periodic_run S
  exact ⟨R,h,fun j hj t ht => stationary R hp hr j hj ht
    (Int.emod_eq_of_lt (R.hphase_lo j) (R.hphase_hi j))⟩
end PolyBridge
#print axioms PolyBridge.rigid_run
