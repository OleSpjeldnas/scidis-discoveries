import LReadChannel
import LReadChebyshev

/-!
# Integer CRC Hash for Local Edits (Lemma 6)

Pure-Std Lean 4 formalization of the constant-size integer CRC hash crcI
for the l-read channel, proving that any two distinct words differing only
in a local edit window of length at most 5 * l have distinct crcI values.
-/

/-! ## 1. CRC Prime Modulus qCRC -/

def qCRC (q l : Nat) : Nat :=
  nextPrime (q ^ (5 * l))

theorem isPrime_qCRC (q l : Nat) : IsPrime (qCRC q l) :=
  isPrime_nextPrime (q ^ (5 * l))

theorem qCRC_gt (q l : Nat) : q ^ (5 * l) < qCRC q l :=
  nextPrime_gt (q ^ (5 * l))

theorem qCRC_pos (q l : Nat) : 0 < qCRC q l :=
  (isPrime_qCRC q l).pos

theorem qCRC_le {q l : Nat} (hq : 1 ≤ q) : qCRC q l ≤ 64 * q ^ (5 * l) :=
  nextPrime_le_64_mul (q ^ (5 * l)) (Nat.pow_pos (by omega))

theorem qCRC_coprime {q l : Nat} (hq : 2 ≤ q) (hl : 1 ≤ l) :
    Nat.Coprime (qCRC q l) q := by
  have hp := isPrime_qCRC q l
  have hqlt : q < qCRC q l := by
    have h1 : q = q ^ 1 := (Nat.pow_one q).symm
    have h2 : q ^ 1 ≤ q ^ (5 * l) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 := qCRC_gt q l
    omega
  have hndvd : ¬ qCRC q l ∣ q := by
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  exact hp.coprime_of_not_dvd hndvd

theorem qCRC_coprime_pow {q l k : Nat} (hq : 2 ≤ q) (hl : 1 ≤ l) :
    Nat.Coprime (qCRC q l) (q ^ k) :=
  (qCRC_coprime hq hl).pow_right k

/-! ## 2. Base-q Integer Value of a Word -/

def wordVal {q : Nat} : Word q → Nat
  | [] => 0
  | a :: w => a.val + q * wordVal w

theorem wordVal_nil (q : Nat) : wordVal ([] : Word q) = 0 := rfl

theorem wordVal_cons {q : Nat} (a : Fin q) (w : Word q) :
    wordVal (a :: w) = a.val + q * wordVal w := rfl

theorem wordVal_append {q : Nat} :
    ∀ (u v : Word q), wordVal (u ++ v) = wordVal u + q ^ u.length * wordVal v
  | [], v => by simp [wordVal]
  | a :: u, v => by
    simp only [List.cons_append, wordVal, List.length_cons, Nat.pow_succ]
    rw [wordVal_append u v, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm q (q ^ u.length),
      Nat.add_assoc]

theorem wordVal_lt {q : Nat} : ∀ (w : Word q), wordVal w < q ^ w.length
  | [] => by simp [wordVal]
  | a :: w => by
    simp only [wordVal, List.length_cons, Nat.pow_succ, Nat.mul_comm (q ^ w.length) q]
    have hih := wordVal_lt w
    have ha := a.isLt
    have h1 : q * (wordVal w + 1) ≤ q * q ^ w.length := Nat.mul_le_mul_left q hih
    rw [Nat.mul_succ] at h1
    omega

theorem wordVal_inj {q : Nat} :
    ∀ {u v : Word q}, u.length = v.length → wordVal u = wordVal v → u = v
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | a :: u, b :: v, hlen, hval => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [wordVal] at hval
    have hqpos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
    have hmod : a.val = b.val := by
      have h1 : (a.val + q * wordVal u) % q = a.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
      have h2 : (b.val + q * wordVal v) % q = b.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
      rw [← h1, hval, h2]
    have hab : a = b := Fin.ext hmod
    have htail : wordVal u = wordVal v := by
      have hmul : q * wordVal u = q * wordVal v := by omega
      exact Nat.eq_of_mul_eq_mul_left hqpos hmul
    rw [hab, wordVal_inj hlen htail]

/-! ## 3. Integer CRC Hash crcI and Range Bounds -/

def crcI1 (l : Nat) {q : Nat} (w : Word q) : Nat :=
  w.length % (5 * l + 1)

def crcI2 (q l : Nat) (w : Word q) : Nat :=
  wordVal w % qCRC q l

def crcI (q l : Nat) (w : Word q) : Nat × Nat :=
  (crcI1 l w, crcI2 q l w)

def crcICode (q l : Nat) (w : Word q) : Nat :=
  crcI1 l w * qCRC q l + crcI2 q l w

theorem crcI1_lt (l : Nat) {q : Nat} (w : Word q) :
    crcI1 l w < 5 * l + 1 :=
  Nat.mod_lt _ (by omega)

theorem crcI2_lt (q l : Nat) (w : Word q) :
    crcI2 q l w < qCRC q l :=
  Nat.mod_lt _ (qCRC_pos q l)

theorem crcICode_lt (q l : Nat) (w : Word q) :
    crcICode q l w < (5 * l + 1) * qCRC q l := by
  unfold crcICode
  have h1 : crcI1 l w + 1 ≤ 5 * l + 1 := crcI1_lt l w
  have h2 : crcI2 q l w < qCRC q l := crcI2_lt q l w
  have h3 : (crcI1 l w + 1) * qCRC q l ≤ (5 * l + 1) * qCRC q l :=
    Nat.mul_le_mul_right (qCRC q l) h1
  rw [Nat.succ_mul] at h3
  omega

theorem crcICode_lt_explicit {q l : Nat} (hq : 1 ≤ q) (w : Word q) :
    crcICode q l w < (5 * l + 1) * (64 * q ^ (5 * l)) :=
  Nat.lt_of_lt_of_le (crcICode_lt q l w)
    (Nat.mul_le_mul_left (5 * l + 1) (qCRC_le hq))

theorem crcICode_eq_iff {q l : Nat} {w1 w2 : Word q} :
    crcICode q l w1 = crcICode q l w2 ↔ crcI q l w1 = crcI q l w2 := by
  constructor
  · intro h
    unfold crcICode at h
    have hqpos := qCRC_pos q l
    have h2 : crcI2 q l w1 = crcI2 q l w2 := by
      have ha : (crcI1 l w1 * qCRC q l + crcI2 q l w1) % qCRC q l = crcI2 q l w1 := by
        rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (crcI2_lt q l w1)]
      have hb : (crcI1 l w2 * qCRC q l + crcI2 q l w2) % qCRC q l = crcI2 q l w2 := by
        rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (crcI2_lt q l w2)]
      rw [← ha, h, hb]
    have h1 : crcI1 l w1 = crcI1 l w2 := by
      have hmul : crcI1 l w1 * qCRC q l = crcI1 l w2 * qCRC q l := by omega
      exact Nat.eq_of_mul_eq_mul_right hqpos hmul
    unfold crcI
    rw [h1, h2]
  · intro h
    unfold crcI at h
    have h1 : crcI1 l w1 = crcI1 l w2 := congrArg Prod.fst h
    have h2 : crcI2 q l w1 = crcI2 q l w2 := congrArg Prod.snd h
    unfold crcICode
    rw [h1, h2]

/-! ## 4. Modular Arithmetic Helpers and Lemma 6 -/

private theorem dvd_of_add_mod_eq {a b m : Nat} (hm : 0 < m)
    (h : (a + b) % m = a % m) : m ∣ b := by
  have h1 : (a % m + b % m) % m = a % m := by
    rw [← Nat.add_mod, h]
  have ha : a % m < m := Nat.mod_lt a hm
  have hb : b % m < m := Nat.mod_lt b hm
  have hbmod : b % m = 0 := by
    by_cases hlt : a % m + b % m < m
    · rw [Nat.mod_eq_of_lt hlt] at h1
      omega
    · have hsub : (a % m + b % m) % m = a % m + b % m - m := by
        have heq : a % m + b % m = m + (a % m + b % m - m) := by omega
        calc (a % m + b % m) % m
            = (m + (a % m + b % m - m)) % m := congrArg (· % m) heq
          _ = (a % m + b % m - m) % m := Nat.add_mod_left _ _
          _ = a % m + b % m - m := Nat.mod_eq_of_lt (by omega)
      rw [hsub] at h1
      omega
  exact Nat.dvd_of_mod_eq_zero hbmod

private theorem not_add_mod_eq_of_pos_lt {a d m : Nat} (hd0 : 0 < d) (hdm : d < m) :
    (a + d) % m ≠ a % m := by
  intro h
  have hdvd : m ∣ d := dvd_of_add_mod_eq (by omega) h
  have := Nat.le_of_dvd hd0 hdvd
  omega

/-- Lemma 6: Any two distinct words differing only in a local edit window of
    length at most 5 * l have distinct crcI values. -/
theorem crcI_ne_of_local_edit {q l : Nat} (hq : 2 ≤ q) (hl : 1 ≤ l)
    {P U V S : Word q}
    (hU : U.length ≤ 5 * l) (hV : V.length ≤ 5 * l)
    (hne : P ++ U ++ S ≠ P ++ V ++ S) :
    crcI q l (P ++ U ++ S) ≠ crcI q l (P ++ V ++ S) := by
  intro heq
  have h1 : (P ++ U ++ S).length % (5 * l + 1) = (P ++ V ++ S).length % (5 * l + 1) :=
    congrArg Prod.fst heq
  have h2 : wordVal (P ++ U ++ S) % qCRC q l = wordVal (P ++ V ++ S) % qCRC q l :=
    congrArg Prod.snd heq
  by_cases hlen : U.length = V.length
  · have hUVne : U ≠ V := by
      intro hUV
      exact hne (by rw [hUV])
    have hvalne : wordVal U ≠ wordVal V := fun hv => hUVne (wordVal_inj hlen hv)
    have hUlt : wordVal U < qCRC q l :=
      Nat.lt_trans (wordVal_lt U)
        (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hU) (qCRC_gt q l))
    have hVlt : wordVal V < qCRC q l :=
      Nat.lt_trans (wordVal_lt V)
        (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hV) (qCRC_gt q l))
    have hexpand : ∀ (W : Word q), W.length = U.length →
        wordVal (P ++ W ++ S) =
          wordVal P + q ^ P.length * wordVal W + q ^ (P.length + U.length) * wordVal S := by
      intro W hW
      rw [wordVal_append, wordVal_append, List.length_append, hW]
    have hval1 := hexpand U rfl
    have hval2 := hexpand V hlen.symm
    have hcop := qCRC_coprime_pow (k := P.length) hq hl
    by_cases hlt : wordVal U < wordVal V
    · have hdiff : wordVal (P ++ V ++ S) =
          wordVal (P ++ U ++ S) + q ^ P.length * (wordVal V - wordVal U) := by
        rw [hval1, hval2]
        have hmul : q ^ P.length * wordVal V =
            q ^ P.length * wordVal U + q ^ P.length * (wordVal V - wordVal U) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
        omega
      rw [hdiff] at h2
      have hdvd := dvd_of_add_mod_eq (qCRC_pos q l) h2.symm
      have hdvd' : qCRC q l ∣ wordVal V - wordVal U := hcop.dvd_of_dvd_mul_left hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd'
      omega
    · have hgt : wordVal V < wordVal U := by omega
      have hdiff : wordVal (P ++ U ++ S) =
          wordVal (P ++ V ++ S) + q ^ P.length * (wordVal U - wordVal V) := by
        rw [hval1, hval2]
        have hmul : q ^ P.length * wordVal U =
            q ^ P.length * wordVal V + q ^ P.length * (wordVal U - wordVal V) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
        omega
      rw [hdiff] at h2
      have hdvd := dvd_of_add_mod_eq (qCRC_pos q l) h2
      have hdvd' : qCRC q l ∣ wordVal U - wordVal V := hcop.dvd_of_dvd_mul_left hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd'
      omega
  · simp only [List.length_append] at h1
    by_cases hlt : U.length < V.length
    · have hlen_eq : P.length + V.length + S.length =
          (P.length + U.length + S.length) + (V.length - U.length) := by omega
      rw [hlen_eq] at h1
      exact not_add_mod_eq_of_pos_lt (by omega) (by omega) h1.symm
    · have hlen_eq : P.length + U.length + S.length =
          (P.length + V.length + S.length) + (U.length - V.length) := by omega
      rw [hlen_eq] at h1
      exact not_add_mod_eq_of_pos_lt (by omega) (by omega) h1

theorem crcICode_ne_of_local_edit {q l : Nat} (hq : 2 ≤ q) (hl : 1 ≤ l)
    {P U V S : Word q}
    (hU : U.length ≤ 5 * l) (hV : V.length ≤ 5 * l)
    (hne : P ++ U ++ S ≠ P ++ V ++ S) :
    crcICode q l (P ++ U ++ S) ≠ crcICode q l (P ++ V ++ S) := by
  intro h
  exact crcI_ne_of_local_edit hq hl hU hV hne (crcICode_eq_iff.mp h)
