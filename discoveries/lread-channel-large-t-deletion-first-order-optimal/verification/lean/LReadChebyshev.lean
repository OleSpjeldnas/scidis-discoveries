/-
LReadChebyshev: Elementary primality, Euclid's lemma, unique prime-power
factorization, primesUpTo / pi / nthPrime, central binomial coefficients,
Legendre's formula, and Erdos-Chebyshev bounds in Nat.log2.
Pure Std Lean 4 (no Mathlib, completely proved).
-/

/-! ## 1. Elementary Primality and Decidability -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p - 2)).all (fun d => p % d != 0)

theorem isPrimeBool_eq_true_iff (p : Nat) : isPrimeBool p = true ↔ IsPrime p := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range', bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hp, hall⟩
    refine ⟨hp, fun d hd => ?_⟩
    by_cases hd0 : d = 0
    · subst hd0
      rcases hd with ⟨k, hk⟩
      omega
    · have hdle : d ≤ p := Nat.le_of_dvd (by omega) hd
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdp : d = p
        · exact Or.inr hdp
        · exfalso
          have hmem : ∃ i, i < p - 2 ∧ d = 2 + 1 * i := ⟨d - 2, by omega, by omega⟩
          have hmod := hall d hmem
          exact hmod (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨hp, hdiv⟩
    refine ⟨hp, fun d hd => ?_⟩
    rcases hd with ⟨i, hi, rfl⟩
    intro hmod
    have hdvd : 2 + 1 * i ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hdiv (2 + 1 * i) hdvd with h1 | h2
    · omega
    · omega

instance : DecidablePred IsPrime := fun p =>
  if h : isPrimeBool p = true then
    isTrue ((isPrimeBool_eq_true_iff p).mp h)
  else
    isFalse (fun hp => h ((isPrimeBool_eq_true_iff p).mpr hp))

theorem IsPrime.two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1
theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := by have := hp.1 ; omega
theorem IsPrime.ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 := by have := hp.1 ; omega
theorem IsPrime.ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by have := hp.1 ; omega

theorem exists_prime_dvd : ∀ n, 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · simp only [IsPrime, not_and, Classical.not_forall, not_or] at hp
      rcases hp hn with ⟨d, hdvd, hd1, hdn⟩
      have hd0 : d ≠ 0 := by
        intro h0
        subst h0
        rcases hdvd with ⟨k, hk⟩
        omega
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hdlt : d < n := by omega
      have hd2 : 2 ≤ d := by omega
      rcases ih d hdlt hd2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdvd⟩

/-! ## 2. Euclid's Lemma and Unique Prime-Power Factorization -/

theorem IsPrime.coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (h : ¬ p ∣ a) :
    Nat.Coprime p a := by
  unfold Nat.Coprime
  have hdv : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hdv with h1 | h2
  · exact h1
  · exfalso
    apply h
    rw [← h2]
    exact Nat.gcd_dvd_right p a

theorem IsPrime.coprime_of_gt {p a : Nat} (hp : IsPrime p) (ha : 0 < a) (hlt : a < p) :
    Nat.Coprime p a :=
  hp.coprime_of_not_dvd (fun h => by have := Nat.le_of_dvd ha h ; omega)

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((hp.coprime_of_not_dvd ha).dvd_of_dvd_mul_left h)

theorem IsPrime.dvd_pow {p a : Nat} (hp : IsPrime p) : ∀ {k}, p ∣ a ^ k → p ∣ a
  | 0, h => by
    simp only [Nat.pow_zero] at h
    have := Nat.le_of_dvd (by omega) h
    have := hp.two_le
    omega
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact hp.dvd_pow h1
    · exact h2

theorem IsPrime.eq_of_dvd_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) :
    p = q := by
  rcases hq.2 p h with h1 | h2
  · exact absurd h1 hp.ne_one
  · exact h2

theorem IsPrime.dvd_prod {p : Nat} (hp : IsPrime p) :
    ∀ {L : List Nat}, p ∣ L.prod → ∃ x ∈ L, p ∣ x
  | [], h => by
    simp only [List.prod_nil] at h
    have := Nat.le_of_dvd (by omega) h
    have := hp.two_le
    omega
  | x :: xs, h => by
    simp only [List.prod_cons] at h
    rcases hp.dvd_mul h with hx | hxs
    · exact ⟨x, List.mem_cons_self, hx⟩
    · rcases hp.dvd_prod hxs with ⟨y, hy, hpy⟩
      exact ⟨y, List.mem_cons_of_mem x hy, hpy⟩

theorem IsPrime.coprime_pow_of_not_dvd {p a k : Nat} (hp : IsPrime p) (h : ¬ p ∣ a) :
    Nat.Coprime p (a ^ k) :=
  (hp.coprime_of_not_dvd h).pow_right k

def primePowProd (ps es : List Nat) : Nat :=
  (ps.zipWith (fun p e => p ^ e) es).prod

theorem primePowProd_not_dvd {p : Nat} (hp : IsPrime p) :
    ∀ {ps es : List Nat}, (∀ q ∈ ps, IsPrime q) → p ∉ ps → ¬ (p ∣ primePowProd ps es)
  | [], _, _, _, h => by
    simp only [primePowProd, List.zipWith_nil_left, List.prod_nil] at h
    have := Nat.le_of_dvd (by omega) h
    have := hp.two_le
    omega
  | _ :: _, [], _, _, h => by
    simp only [primePowProd, List.zipWith_nil_right, List.prod_nil] at h
    have := Nat.le_of_dvd (by omega) h
    have := hp.two_le
    omega
  | q :: ps, e :: es, hpr, hnot, h => by
    simp only [primePowProd, List.zipWith_cons_cons, List.prod_cons] at h
    have hq : IsPrime q := hpr q List.mem_cons_self
    have hne : p ≠ q := fun heq => hnot (heq ▸ List.mem_cons_self)
    rcases hp.dvd_mul h with h1 | h2
    · exact hne (hp.eq_of_dvd_prime hq (hp.dvd_pow h1))
    · exact primePowProd_not_dvd hp
        (fun r hr => hpr r (List.mem_cons_of_mem q hr))
        (fun hmem => hnot (List.mem_cons_of_mem q hmem)) h2

theorem primePowProd_inj :
    ∀ {ps es1 es2 : List Nat},
      ps.Nodup → (∀ p ∈ ps, IsPrime p) →
      es1.length = ps.length → es2.length = ps.length →
      primePowProd ps es1 = primePowProd ps es2 → es1 = es2
  | [], [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h1, _, _ => by simp at h1
  | [], _, _ :: _, _, _, _, h2, _ => by simp at h2
  | _ :: _, [], _, _, _, h1, _, _ => by simp at h1
  | _ :: _, _, [], _, _, _, h2, _ => by simp at h2
  | p :: ps, e1 :: es1, e2 :: es2, hnd, hpr, hlen1, hlen2, heq => by
    simp only [List.nodup_cons] at hnd
    rcases hnd with ⟨hnot, hnd'⟩
    have hp : IsPrime p := hpr p List.mem_cons_self
    have hpr' : ∀ q ∈ ps, IsPrime q := fun q hq => hpr q (List.mem_cons_of_mem p hq)
    simp only [primePowProd, List.zipWith_cons_cons, List.prod_cons] at heq
    have he : e1 = e2 := by
      by_cases hlt1 : e1 < e2
      · exfalso
        have hd : p ^ e2 = p ^ e1 * p ^ (e2 - e1) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt1)]
        rw [hd, Nat.mul_assoc] at heq
        have hP1 : primePowProd ps es1 = p ^ (e2 - e1) * primePowProd ps es2 :=
          Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) heq
        have hdvd : p ∣ primePowProd ps es1 := by
          rw [hP1]
          have hsub : e2 - e1 = (e2 - e1 - 1) + 1 := by omega
          rw [hsub, Nat.pow_succ]
          exact ⟨p ^ (e2 - e1 - 1) * primePowProd ps es2, by
            rw [Nat.mul_comm (p ^ (e2 - e1 - 1)) p, Nat.mul_assoc]⟩
        exact primePowProd_not_dvd hp hpr' hnot hdvd
      · by_cases hlt2 : e2 < e1
        · exfalso
          have hd : p ^ e1 = p ^ e2 * p ^ (e1 - e2) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt2)]
          rw [hd, Nat.mul_assoc] at heq
          have hP2 : p ^ (e1 - e2) * primePowProd ps es1 = primePowProd ps es2 :=
            Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) heq
          have hdvd : p ∣ primePowProd ps es2 := by
            rw [← hP2]
            have hsub : e1 - e2 = (e1 - e2 - 1) + 1 := by omega
            rw [hsub, Nat.pow_succ]
            exact ⟨p ^ (e1 - e2 - 1) * primePowProd ps es1, by
              rw [Nat.mul_comm (p ^ (e1 - e2 - 1)) p, Nat.mul_assoc]⟩
          exact primePowProd_not_dvd hp hpr' hnot hdvd
        · omega
    subst he
    have hrest : primePowProd ps es1 = primePowProd ps es2 :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) heq
    have htl := primePowProd_inj hnd' hpr' (by simpa using hlen1) (by simpa using hlen2) hrest
    rw [htl]

/-! ## 3. Primes Up To n, pi(n), Factorial, and nthPrime -/

def primesUpTo (n : Nat) : List Nat :=
  (List.range (n + 1)).filter isPrimeBool

def primesIn (a b : Nat) : List Nat :=
  (List.range' (a + 1) (b - a)).filter isPrimeBool

def pi (n : Nat) : Nat :=
  (primesUpTo n).length

theorem mem_primesUpTo {p n : Nat} : p ∈ primesUpTo n ↔ p ≤ n ∧ IsPrime p := by
  simp only [primesUpTo, List.mem_filter, List.mem_range, isPrimeBool_eq_true_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩

theorem mem_primesIn {p a b : Nat} : p ∈ primesIn a b ↔ a < p ∧ p ≤ b ∧ IsPrime p := by
  simp only [primesIn, List.mem_filter, List.mem_range', isPrimeBool_eq_true_iff]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hp⟩
    exact ⟨by omega, by omega, hp⟩
  · rintro ⟨h1, h2, hp⟩
    exact ⟨⟨p - (a + 1), by omega, by omega⟩, hp⟩

theorem primesUpTo_pairwise_lt (n : Nat) : (primesUpTo n).Pairwise (· < ·) := by
  unfold primesUpTo
  apply List.Pairwise.filter
  exact List.pairwise_lt_range

theorem primesUpTo_nodup (n : Nat) : (primesUpTo n).Nodup :=
  (primesUpTo_pairwise_lt n).imp (fun h => Nat.ne_of_lt h)

theorem primesIn_pairwise_lt (a b : Nat) : (primesIn a b).Pairwise (· < ·) := by
  unfold primesIn
  apply List.Pairwise.filter
  exact List.pairwise_lt_range'

theorem primesIn_nodup (a b : Nat) : (primesIn a b).Nodup :=
  (primesIn_pairwise_lt a b).imp (fun h => Nat.ne_of_lt h)

theorem range_split {a b : Nat} (h : a ≤ b) :
    List.range (b + 1) = List.range (a + 1) ++ List.range' (a + 1) (b - a) := by
  have h1 : List.range (b + 1) = List.range' 0 (b + 1) := by
    rw [List.range_eq_range']
  have h2 : List.range (a + 1) = List.range' 0 (a + 1) := by
    rw [List.range_eq_range']
  rw [h1, h2]
  have hlen : b + 1 = (a + 1) + (b - a) := by omega
  rw [hlen, ← List.range'_append]
  simp

theorem primesUpTo_split {a b : Nat} (h : a ≤ b) :
    primesUpTo b = primesUpTo a ++ primesIn a b := by
  unfold primesUpTo primesIn
  rw [range_split h, List.filter_append]

theorem pi_split {a b : Nat} (h : a ≤ b) :
    pi b = pi a + (primesIn a b).length := by
  unfold pi
  rw [primesUpTo_split h, List.length_append]

theorem pi_mono {a b : Nat} (h : a ≤ b) : pi a ≤ pi b := by
  rw [pi_split h]
  omega

theorem pi_sub_eq_primesIn_length {a b : Nat} (h : a ≤ b) :
    pi b - pi a = (primesIn a b).length := by
  rw [pi_split h]
  omega

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => by simp [fact]
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem dvd_fact : ∀ {k n : Nat}, 1 ≤ k → k ≤ n → k ∣ fact n
  | k, 0, hk1, hkn => by omega
  | k, n + 1, hk1, hkn => by
    simp only [fact]
    by_cases hkeq : k = n + 1
    · subst hkeq
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (dvd_fact hk1 (by omega)) (Nat.dvd_mul_left _ _)

theorem IsPrime.not_dvd_fact {p : Nat} (hp : IsPrime p) :
    ∀ {n : Nat}, n < p → ¬ p ∣ fact n
  | 0, _, h => by
    simp only [fact] at h
    have := Nat.le_of_dvd (by omega) h
    have := hp.two_le
    omega
  | n + 1, hlt, h => by
    simp only [fact] at h
    rcases hp.dvd_mul h with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos n) h1
      omega
    · exact hp.not_dvd_fact (by omega) h2

theorem exists_prime_gt (n : Nat) : ∃ p, n < p ∧ p ≤ fact n + 1 ∧ IsPrime p := by
  have hge2 : 2 ≤ fact n + 1 := by have := fact_pos n ; omega
  rcases exists_prime_dvd (fact n + 1) hge2 with ⟨p, hp, hdvd⟩
  have hle : p ≤ fact n + 1 := Nat.le_of_dvd (by omega) hdvd
  have hgt : n < p := by
    by_cases hnp : p ≤ n
    · exfalso
      have h1 : p ∣ fact n := dvd_fact (by have := hp.two_le ; omega) hnp
      have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hdvd
      have := Nat.le_of_dvd (by omega) h2
      have := hp.two_le
      omega
    · omega
  exact ⟨p, hgt, hle, hp⟩

def nextPrimeAux (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 =>
    if isPrimeBool n then n else nextPrimeAux (n + 1) k

theorem nextPrimeAux_ge (n : Nat) : ∀ k, n ≤ nextPrimeAux n k
  | 0 => Nat.le_refl n
  | k + 1 => by
    simp only [nextPrimeAux]
    split
    · exact Nat.le_refl n
    · exact Nat.le_trans (Nat.le_succ n) (nextPrimeAux_ge (n + 1) k)

theorem nextPrimeAux_prime_and_min :
    ∀ k n p, n ≤ p → p ≤ n + k → IsPrime p →
      IsPrime (nextPrimeAux n k) ∧ nextPrimeAux n k ≤ p
  | 0, n, p, h1, h2, hp => by
    have heq : n = p := by omega
    subst heq
    exact ⟨hp, Nat.le_refl n⟩
  | k + 1, n, p, h1, h2, hp => by
    simp only [nextPrimeAux]
    split
    · rename_i hn
      exact ⟨(isPrimeBool_eq_true_iff n).mp hn, h1⟩
    · rename_i hnn
      have hne : n ≠ p := by
        intro heq
        subst heq
        exact hnn ((isPrimeBool_eq_true_iff n).mpr hp)
      exact nextPrimeAux_prime_and_min k (n + 1) p (by omega) (by omega) hp

def nextPrime (n : Nat) : Nat :=
  nextPrimeAux (n + 1) (fact n)

theorem nextPrime_gt (n : Nat) : n < nextPrime n := by
  unfold nextPrime
  have := nextPrimeAux_ge (n + 1) (fact n)
  omega

theorem isPrime_nextPrime (n : Nat) : IsPrime (nextPrime n) := by
  rcases exists_prime_gt n with ⟨p, hgt, hle, hp⟩
  exact (nextPrimeAux_prime_and_min (fact n) (n + 1) p (by omega) (by omega) hp).1

theorem nextPrime_le_of_prime {n p : Nat} (hgt : n < p) (hp : IsPrime p) :
    nextPrime n ≤ p := by
  by_cases hle : p ≤ n + 1 + fact n
  · exact (nextPrimeAux_prime_and_min (fact n) (n + 1) p (by omega) hle hp).2
  · rcases exists_prime_gt n with ⟨q, hqgt, hqle, hqp⟩
    unfold nextPrime
    have h1 := (nextPrimeAux_prime_and_min (fact n) (n + 1) q (by omega) (by omega) hqp).2
    omega

def nthPrime : Nat → Nat
  | 0 => 2
  | k + 1 => nextPrime (nthPrime k)

theorem isPrime_nthPrime : ∀ k, IsPrime (nthPrime k)
  | 0 => by decide
  | k + 1 => isPrime_nextPrime (nthPrime k)

theorem nthPrime_lt_succ (k : Nat) : nthPrime k < nthPrime (k + 1) :=
  nextPrime_gt (nthPrime k)

theorem nthPrime_strictMono {i j : Nat} (h : i < j) : nthPrime i < nthPrime j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hij : i = j
    · subst hij
      exact nthPrime_lt_succ i
    · exact Nat.lt_trans (ih (by omega)) (nthPrime_lt_succ j)

theorem nthPrime_inj {i j : Nat} (h : nthPrime i = nthPrime j) : i = j := by
  by_cases h1 : i < j
  · exact absurd h (Nat.ne_of_lt (nthPrime_strictMono h1))
  · by_cases h2 : j < i
    · exact absurd h (Nat.ne_of_gt (nthPrime_strictMono h2))
    · omega

theorem nthPrime_ge_add_two : ∀ k, k + 2 ≤ nthPrime k
  | 0 => by decide
  | k + 1 => by
    have h1 := nthPrime_ge_add_two k
    have h2 := nthPrime_lt_succ k
    omega

theorem primesIn_nextPrime (n : Nat) :
    primesIn n (nextPrime n) = [nextPrime n] := by
  have hmem : nextPrime n ∈ primesIn n (nextPrime n) :=
    mem_primesIn.mpr ⟨nextPrime_gt n, Nat.le_refl _, isPrime_nextPrime n⟩
  have honly : ∀ x ∈ primesIn n (nextPrime n), x = nextPrime n := by
    intro x hx
    rcases mem_primesIn.mp hx with ⟨hgt, hle, hxp⟩
    have hge := nextPrime_le_of_prime hgt hxp
    omega
  have hnd := primesIn_nodup n (nextPrime n)
  cases hL : primesIn n (nextPrime n) with
  | nil =>
    rw [hL] at hmem
    cases hmem
  | cons x xs =>
    have hx : x = nextPrime n := honly x (by rw [hL] ; exact List.mem_cons_self)
    subst hx
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hy : y = nextPrime n :=
        honly y (by rw [hL] ; exact List.mem_cons_of_mem _ List.mem_cons_self)
      subst hy
      rw [hL] at hnd
      simp only [List.nodup_cons] at hnd
      exact absurd List.mem_cons_self hnd.1

theorem pi_nthPrime : ∀ k, pi (nthPrime k) = k + 1
  | 0 => by decide
  | k + 1 => by
    have hle : nthPrime k ≤ nthPrime (k + 1) := Nat.le_of_lt (nthPrime_lt_succ k)
    rw [pi_split hle, pi_nthPrime k]
    simp only [nthPrime, primesIn_nextPrime, List.length_singleton]

theorem pi_pred_nthPrime (k : Nat) : pi (nthPrime k - 1) = k := by
  have hp := isPrime_nthPrime k
  have hge : 1 ≤ nthPrime k := by have := hp.two_le ; omega
  have hsplit := pi_split (a := nthPrime k - 1) (b := nthPrime k) (by omega)
  have hIn : primesIn (nthPrime k - 1) (nthPrime k) = [nthPrime k] := by
    unfold primesIn
    have hsub : nthPrime k - (nthPrime k - 1) = 1 := by omega
    have hadd : nthPrime k - 1 + 1 = nthPrime k := by omega
    rw [hsub, hadd]
    simp only [List.range'_one, List.filter_cons, (isPrimeBool_eq_true_iff _).mpr hp,
      List.filter_nil, ↓reduceIte]
  rw [pi_nthPrime k, hIn, List.length_singleton] at hsplit
  omega

theorem nthPrime_le_of_pi_gt {k x : Nat} (h : k < pi x) : nthPrime k ≤ x := by
  by_cases hle : nthPrime k ≤ x
  · exact hle
  · exfalso
    have h1 : x ≤ nthPrime k - 1 := by omega
    have h2 : pi x ≤ pi (nthPrime k - 1) := pi_mono h1
    rw [pi_pred_nthPrime k] at h2
    omega

/-! ## 4. Binomial Coefficients and Central Binomial Bounds -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_eq_zero_of_lt (by omega), choose_eq_zero_of_lt (by omega)]
  | _, 0, h => by omega

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [choose, choose_self n, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_mul_fact : ∀ n k, k ≤ n →
    choose n k * fact k * fact (n - k) = fact n
  | n, 0, _ => by simp [choose, fact]
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    by_cases hkeq : k = n
    · subst hkeq
      simp [choose_self, fact]
    · have h1 := choose_mul_fact n k (by omega)
      have h2 := choose_mul_fact n (k + 1) (by omega)
      have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
      have hsub2 : n + 1 - (k + 1) = n - k := by omega
      rw [hsub2]
      simp only [choose, Nat.add_mul]
      have t1 : choose n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
        calc choose n k * fact (k + 1) * fact (n - k)
            = choose n k * ((k + 1) * fact k) * fact (n - k) := by rfl
          _ = (k + 1) * (choose n k * fact k * fact (n - k)) := by
              rw [Nat.mul_left_comm (choose n k), Nat.mul_assoc]
          _ = (k + 1) * fact n := by rw [h1]
      have t2 : choose n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
        calc choose n (k + 1) * fact (k + 1) * fact (n - k)
            = choose n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1))) := by
              rw [hsub1] ; rfl
          _ = (n - k) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by
              rw [Nat.mul_left_comm _ (n - k)]
          _ = (n - k) * fact n := by rw [h2]
      rw [t1, t2, ← Nat.add_mul]
      have hsum : (k + 1) + (n - k) = n + 1 := by omega
      rw [hsum]
      rfl

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  have hm := choose_mul_fact n k h
  have hf := fact_pos n
  by_cases hc : choose n k = 0
  · rw [hc] at hm
    simp at hm
    omega
  · omega

theorem choose_symm {n k : Nat} (h : k ≤ n) : choose n (n - k) = choose n k := by
  have h1 := choose_mul_fact n k h
  have h2 := choose_mul_fact n (n - k) (Nat.sub_le n k)
  rw [Nat.sub_sub_self h] at h2
  have hprod : choose n (n - k) * (fact (n - k) * fact k) = choose n k * (fact (n - k) * fact k) := by
    rw [← Nat.mul_assoc, h2, Nat.mul_comm (fact (n - k)) (fact k), ← Nat.mul_assoc, h1]
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos (n - k)) (fact_pos k)) hprod

theorem choose_step {n k : Nat} (h : k < n) :
    choose n (k + 1) * (k + 1) = choose n k * (n - k) := by
  have h1 := choose_mul_fact n k (Nat.le_of_lt h)
  have h2 := choose_mul_fact n (k + 1) h
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hprod : choose n (k + 1) * (k + 1) * (fact k * fact (n - (k + 1))) =
      choose n k * (n - k) * (fact k * fact (n - (k + 1))) := by
    calc choose n (k + 1) * (k + 1) * (fact k * fact (n - (k + 1)))
        = choose n (k + 1) * ((k + 1) * fact k) * fact (n - (k + 1)) := by
          simp only [Nat.mul_assoc]
      _ = choose n (k + 1) * fact (k + 1) * fact (n - (k + 1)) := rfl
      _ = fact n := h2
      _ = choose n k * fact k * fact (n - k) := h1.symm
      _ = choose n k * fact k * ((n - k) * fact (n - (k + 1))) := by rw [hsub] ; rfl
      _ = choose n k * (n - k) * (fact k * fact (n - (k + 1))) := by
          rw [Nat.mul_assoc (choose n k) (fact k), Nat.mul_left_comm (fact k) (n - k),
            ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc (choose n k * (n - k))]
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos k) (fact_pos (n - (k + 1)))) hprod

theorem choose_mono_left {n k : Nat} (h : 2 * k + 1 ≤ n) :
    choose n k ≤ choose n (k + 1) := by
  have hstep := choose_step (n := n) (k := k) (by omega)
  have hle : choose n k * (k + 1) ≤ choose n (k + 1) * (k + 1) := by
    rw [hstep]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos k)

theorem choose_le_central_left (m : Nat) : ∀ k, k ≤ m → choose (2 * m) k ≤ choose (2 * m) m := by
  intro k hk
  have hdiff : ∀ d, k + d = m → choose (2 * m) k ≤ choose (2 * m) m := by
    intro d
    induction d generalizing k with
    | zero =>
      intro h ; simp at h ; subst h ; exact Nat.le_refl _
    | succ d ih =>
      intro h
      have h1 : choose (2 * m) k ≤ choose (2 * m) (k + 1) := choose_mono_left (by omega)
      have h2 : choose (2 * m) (k + 1) ≤ choose (2 * m) m := ih (k + 1) (by omega) (by omega)
      exact Nat.le_trans h1 h2
  exact hdiff (m - k) (by omega)

theorem choose_le_central (m k : Nat) : choose (2 * m) k ≤ choose (2 * m) m := by
  by_cases h1 : k ≤ m
  · exact choose_le_central_left m k h1
  · by_cases h2 : k ≤ 2 * m
    · rw [← choose_symm h2]
      exact choose_le_central_left m (2 * m - k) (by omega)
    · rw [choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _

theorem sum_map_add (L : List Nat) (f g : Nat → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih] ; omega

theorem sum_choose : ∀ n, ((List.range (n + 1)).map (choose n)).sum = 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have hr : List.range (n + 2) = 0 :: (List.range (n + 1)).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hr, List.map_cons, List.sum_cons, choose_zero_right, List.map_map]
    have hfn : (fun x => choose (n + 1) (x + 1)) = (fun x => choose n x + choose n (x + 1)) := by
      funext x ; rfl
    change 1 + ((List.range (n + 1)).map (fun x => choose (n + 1) (x + 1))).sum = 2 ^ (n + 1)
    rw [hfn, sum_map_add, sum_choose n]
    have hshift : 1 + ((List.range (n + 1)).map (fun x => choose n (x + 1))).sum =
        ((List.range (n + 1)).map (choose n)).sum := by
      have htail : ((List.range (n + 1)).map (fun x => choose n (x + 1))).sum =
          ((List.range n).map (fun x => choose n (x + 1))).sum := by
        rw [List.range_succ, List.map_append, List.sum_append]
        simp [choose_eq_zero_of_lt (Nat.lt_succ_self n)]
      rw [htail]
      have hhead : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
        rw [List.range_succ_eq_map]
      rw [hhead, List.map_cons, List.sum_cons, choose_zero_right, List.map_map]
      rfl
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      rw [Nat.pow_succ] ; omega
    rw [hpow, ← sum_choose n]
    omega

theorem list_elem_le_sum {L : List Nat} {x : Nat} (hx : x ∈ L) : x ≤ L.sum := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem ; omega

theorem choose_le_two_pow (n k : Nat) : choose n k ≤ 2 ^ n := by
  by_cases h : k ≤ n
  · rw [← sum_choose n]
    apply list_elem_le_sum
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
  · rw [choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

theorem list_sum_le_length_mul_max (L : List Nat) (M : Nat) (h : ∀ x ∈ L, x ≤ M) :
    L.sum ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a List.mem_cons_self
    have has := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem four_pow_le_choose_central (m : Nat) :
    4 ^ m ≤ (2 * m + 1) * choose (2 * m) m := by
  have h4 : 4 ^ m = 2 ^ (2 * m) := by
    rw [Nat.pow_mul]
  rw [h4, ← sum_choose (2 * m)]
  have hlen : ((List.range (2 * m + 1)).map (choose (2 * m))).length = 2 * m + 1 := by simp
  have hmax := list_sum_le_length_mul_max
    ((List.range (2 * m + 1)).map (choose (2 * m))) (choose (2 * m) m) (fun x hx => by
      rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
      exact choose_le_central m k)
  rw [hlen] at hmax
  exact hmax

theorem list_two_elems_le_sum {L : List Nat} {i j : Nat}
    (hi : i < L.length) (hj : j < L.length) (hne : i ≠ j) :
    L[i] + L[j] ≤ L.sum := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
        have := list_elem_le_sum (List.getElem_mem (l := as) (n := j') (by simpa using hj))
        omega
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
        have := list_elem_le_sum (List.getElem_mem (l := as) (n := i') (by simpa using hi))
        omega
      | succ j' =>
        simp only [List.getElem_cons_succ, List.sum_cons]
        have := ih (i := i') (j := j') (by simpa using hi) (by simpa using hj) (by omega)
        omega

theorem choose_two_mul_succ_le (m : Nat) : choose (2 * m + 1) m ≤ 4 ^ m := by
  let L := (List.range (2 * m + 2)).map (choose (2 * m + 1))
  have hsum : L.sum = 2 ^ (2 * m + 1) := sum_choose (2 * m + 1)
  have hlen : L.length = 2 * m + 2 := by simp [L]
  have htwo := list_two_elems_le_sum (L := L) (i := m) (j := m + 1)
    (by omega) (by omega) (by omega)
  have hm : L[m]'(by omega) = choose (2 * m + 1) m := by simp [L]
  have hm1 : L[m + 1]'(by omega) = choose (2 * m + 1) (m + 1) := by simp [L]
  rw [hm, hm1, hsum] at htwo
  have hsym : choose (2 * m + 1) (m + 1) = choose (2 * m + 1) m := by
    have := choose_symm (n := 2 * m + 1) (k := m) (by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at this
    exact this
  rw [hsym] at htwo
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_comm]
  rw [hpow] at htwo
  omega

/-! ## 5. p-adic Valuation and Legendre's Formula -/

def vpAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if p ≤ 1 then 0
    else if n = 0 then 0
    else if n % p = 0 then 1 + vpAux p fuel (n / p)
    else 0

def vp (p n : Nat) : Nat := vpAux p n n

theorem vpAux_eq_of_ge {p : Nat} (hp : 2 ≤ p) :
    ∀ {f1 f2 n : Nat}, n ≤ f1 → n ≤ f2 → vpAux p f1 n = vpAux p f2 n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, n, h1, _ => by
    have hn : n = 0 := by omega
    subst hn
    simp [vpAux, show ¬ p ≤ 1 by omega]
  | _ + 1, 0, n, _, h2 => by
    have hn : n = 0 := by omega
    subst hn
    simp [vpAux, show ¬ p ≤ 1 by omega]
  | f1 + 1, f2 + 1, n, h1, h2 => by
    simp only [vpAux, show ¬ p ≤ 1 by omega, ↓reduceIte]
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      by_cases hmod : n % p = 0
      · simp only [hmod, ↓reduceIte]
        have hlt : n / p < n := Nat.div_lt_self (by omega) (by omega)
        congr 1
        exact vpAux_eq_of_ge hp (by omega) (by omega)
      · simp [hmod]

theorem vp_zero (p : Nat) : vp p 0 = 0 := by simp [vp, vpAux]

theorem vp_eq_zero_of_not_dvd {p n : Nat} (hp : 2 ≤ p) (h : ¬ p ∣ n) : vp p n = 0 := by
  cases n with
  | zero => exact vp_zero p
  | succ n' =>
    simp only [vp, vpAux, show ¬ p ≤ 1 by omega, ↓reduceIte, Nat.succ_ne_zero]
    have hmod : (n' + 1) % p ≠ 0 := fun hm => h (Nat.dvd_of_mod_eq_zero hm)
    simp [hmod]

theorem vp_mul_prime {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    vp p (p * n) = 1 + vp p n := by
  have hpn : 0 < p * n := Nat.mul_pos (by omega) hn
  unfold vp
  cases h : p * n with
  | zero => omega
  | succ m =>
    simp only [vpAux, show ¬ p ≤ 1 by omega, ↓reduceIte, Nat.succ_ne_zero]
    rw [← h]
    have hmod : (p * n) % p = 0 := Nat.mul_mod_right p n
    have hdiv : (p * n) / p = n := Nat.mul_div_right n (by omega)
    simp only [hmod, ↓reduceIte, hdiv]
    congr 1
    have hle : n ≤ m := by
      have : 2 * n ≤ p * n := Nat.mul_le_mul_right n hp
      omega
    exact vpAux_eq_of_ge hp hle (Nat.le_refl n)

theorem pow_vp_dvd {p : Nat} (hp : 2 ≤ p) : ∀ n, 1 ≤ n → p ^ vp p n ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨k, rfl⟩
      have hk : 1 ≤ k := by
        cases k with
        | zero => simp at hn
        | succ _ => omega
      have hlt : k < p * k := by
        have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp
        omega
      rw [vp_mul_prime hp (by omega), Nat.add_comm, Nat.pow_succ, Nat.mul_comm _ p]
      exact Nat.mul_dvd_mul_left p (ih k hlt hk)
    · rw [vp_eq_zero_of_not_dvd hp hdvd, Nat.pow_zero]
      exact Nat.one_dvd n

theorem not_pow_vp_succ_dvd {p : Nat} (hp : 2 ≤ p) : ∀ n, 1 ≤ n → ¬ (p ^ (vp p n + 1) ∣ n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨k, rfl⟩
      have hk : 1 ≤ k := by
        cases k with
        | zero => simp at hn
        | succ _ => omega
      have hlt : k < p * k := by
        have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp
        omega
      rw [vp_mul_prime hp (by omega)]
      have hexp : 1 + vp p k + 1 = (vp p k + 1) + 1 := by omega
      rw [hexp, Nat.pow_succ, Nat.mul_comm _ p]
      intro hmul
      exact ih k hlt hk ((Nat.mul_dvd_mul_iff_left (by omega)).mp hmul)
    · rw [vp_eq_zero_of_not_dvd hp hdvd]
      simpa using hdvd

theorem vp_mul {p : Nat} (hp : IsPrime p) :
    ∀ a b, 1 ≤ a → 1 ≤ b → vp p (a * b) = vp p a + vp p b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb
    by_cases hda : p ∣ a
    · rcases hda with ⟨k, rfl⟩
      have hk : 1 ≤ k := by cases k with | zero => simp at ha | succ _ => omega
      have hlt : k < p * k := by have := Nat.mul_le_mul_right k hp.two_le ; omega
      rw [Nat.mul_assoc, vp_mul_prime hp.two_le (Nat.mul_pos (by omega) (by omega)),
        vp_mul_prime hp.two_le (by omega), ih k hlt b hk hb]
      omega
    · rw [vp_eq_zero_of_not_dvd hp.two_le hda, Nat.zero_add]
      induction b using Nat.strongRecOn with
      | ind b ihb =>
        by_cases hdb : p ∣ b
        · rcases hdb with ⟨m, rfl⟩
          have hm : 1 ≤ m := by cases m with | zero => simp at hb | succ _ => omega
          have hlt : m < p * m := by have := Nat.mul_le_mul_right m hp.two_le ; omega
          rw [Nat.mul_left_comm, vp_mul_prime hp.two_le (Nat.mul_pos (by omega) (by omega)),
            vp_mul_prime hp.two_le (by omega), ihb m hlt hm]
        · rw [vp_eq_zero_of_not_dvd hp.two_le hdb]
          apply vp_eq_zero_of_not_dvd hp.two_le
          intro hab
          rcases hp.dvd_mul hab with h1 | h2
          · exact hda h1
          · exact hdb h2

def legendreSum (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if p ≤ 1 then 0
    else (n + 1) / p + legendreSum p ((n + 1) / p)
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (by omega)

theorem legendreSum_succ_eq (p n : Nat) (hp : 2 ≤ p) :
    legendreSum p (n + 1) = (n + 1) / p + legendreSum p ((n + 1) / p) := by
  rw [legendreSum]
  simp only [show ¬ p ≤ 1 by omega, ↓reduceIte]

theorem legendreSum_succ {p : Nat} (hp : IsPrime p) :
    ∀ n, legendreSum p (n + 1) = vp p (n + 1) + legendreSum p n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hdvd : p ∣ n + 1
    · rcases hdvd with ⟨q, hq⟩
      have hqpos : 1 ≤ q := by
        cases q with
        | zero => simp at hq
        | succ _ => omega
      have hdiv1 : (n + 1) / p = q := by rw [hq] ; exact Nat.mul_div_right q hp.pos
      have hdiv0 : n / p = q - 1 := by
        have h1 : n = p * (q - 1) + (p - 1) := by
          have : p * q = p * (q - 1) + p := by
            calc p * q = p * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hqpos]
              _ = p * (q - 1) + p := by rw [Nat.mul_add, Nat.mul_one]
          have := hp.two_le
          omega
        rw [h1, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.two_le ; omega)]
        omega
      have hleg1 : legendreSum p (n + 1) = q + legendreSum p q := by
        rw [legendreSum_succ_eq p n hp.two_le, hdiv1]
      have hleg0 : legendreSum p n = (q - 1) + legendreSum p (q - 1) := by
        cases n with
        | zero =>
          have := hp.two_le
          have : 2 * 1 ≤ p * q := Nat.mul_le_mul this hqpos
          omega
        | succ m =>
          rw [legendreSum_succ_eq p m hp.two_le, hdiv0]
      have hqlt : q - 1 < n := by
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp.two_le
        omega
      have hih := ih (q - 1) hqlt
      rw [Nat.sub_add_cancel hqpos] at hih
      rw [hleg1, hleg0, hih, hq, vp_mul_prime hp.two_le (by omega)]
      omega
    · rw [vp_eq_zero_of_not_dvd hp.two_le hdvd, Nat.zero_add]
      have hdiv : (n + 1) / p = n / p := by
        have hmod : (n + 1) % p ≠ 0 := fun hm => hdvd (Nat.dvd_of_mod_eq_zero hm)
        have h1 : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
        have h2 : n % p < p := Nat.mod_lt n hp.pos
        have h3 : n % p + 1 < p := by
          by_cases heq : n % p + 1 = p
          · exfalso
            apply hmod
            have : n + 1 = p * (n / p + 1) := by
              rw [Nat.mul_succ] ; omega
            rw [this, Nat.mul_mod_right]
          · omega
        have h4 : n + 1 = p * (n / p) + (n % p + 1) := by omega
        rw [h4, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h3, Nat.add_zero]
      cases n with
      | zero =>
        unfold legendreSum
        simp only [show ¬ p ≤ 1 by have := hp.two_le ; omega, ↓reduceIte]
        have h0 : 1 / p = 0 := Nat.div_eq_of_lt (by have := hp.two_le ; omega)
        simp [h0, legendreSum]
      | succ m =>
        rw [legendreSum_succ_eq p (m + 1) hp.two_le, legendreSum_succ_eq p m hp.two_le, hdiv]

theorem vp_fact_eq_legendreSum {p : Nat} (hp : IsPrime p) :
    ∀ n, vp p (fact n) = legendreSum p n
  | 0 => by
    simp only [fact, legendreSum]
    exact vp_eq_zero_of_not_dvd hp.two_le (fun h => by
      have := Nat.le_of_dvd (by omega) h ; have := hp.two_le ; omega)
  | n + 1 => by
    simp only [fact]
    rw [vp_mul hp (n + 1) (fact n) (by omega) (fact_pos n),
      vp_fact_eq_legendreSum hp n, legendreSum_succ hp n]

theorem legendreSum_eq_sum_div_pow {p : Nat} (hp : 2 ≤ p) :
    ∀ k n, n < p ^ (k + 1) →
      legendreSum p n = ((List.range k).map (fun j => n / p ^ (j + 1))).sum
  | 0, n, hn => by
    simp only [Nat.zero_add, Nat.pow_one] at hn
    simp only [List.range_zero, List.map_nil, List.sum_nil]
    cases n with
    | zero => simp [legendreSum]
    | succ m =>
      rw [legendreSum_succ_eq p m hp, Nat.div_eq_of_lt hn]
      simp [legendreSum]
  | k + 1, n, hn => by
    have hdiv_lt : n / p < p ^ (k + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rw [Nat.pow_succ] at hn
      exact hn
    have hhead : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hhead, List.map_cons, List.sum_cons, List.map_map]
    simp only [Nat.zero_add, Nat.pow_one]
    have hfn : (fun x => n / p ^ (x + 1 + 1)) = (fun x => (n / p) / p ^ (x + 1)) := by
      funext x
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm p]
    change legendreSum p n = n / p + ((List.range k).map (fun x => n / p ^ (x + 1 + 1))).sum
    rw [hfn, ← legendreSum_eq_sum_div_pow hp k (n / p) hdiv_lt]
    cases n with
    | zero => simp [legendreSum]
    | succ m =>
      rw [legendreSum_succ_eq p m hp]

theorem two_mul_div_le (m d : Nat) : (2 * m) / d ≤ 2 * (m / d) + 1 := by
  by_cases hd : d = 0
  · subst hd ; simp
  · have h1 := Nat.div_add_mod m d
    have h2 : m % d < d := Nat.mod_lt m (by omega)
    have h3 : 2 * m < d * (2 * (m / d) + 2) := by
      have : 2 * m = d * (2 * (m / d)) + 2 * (m % d) := by
        rw [Nat.mul_left_comm] ; omega
      rw [Nat.mul_add]
      omega
    have h4 : (2 * m) / d < 2 * (m / d) + 2 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm _ d] ; exact h3)
    omega

theorem sum_div_two_mul_le (p m : Nat) :
    ∀ k, ((List.range k).map (fun j => (2 * m) / p ^ (j + 1))).sum ≤
      2 * ((List.range k).map (fun j => m / p ^ (j + 1))).sum + k
  | 0 => by simp
  | k + 1 => by
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hih := sum_div_two_mul_le p m k
    have hlast := two_mul_div_le m (p ^ (k + 1))
    omega

theorem exists_pow_bracket {p : Nat} (hp : 2 ≤ p) :
    ∀ n, 1 ≤ n → ∃ k, p ^ k ≤ n ∧ n < p ^ (k + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : n < p
    · exact ⟨0, by simp [hn], by simpa using hlt⟩
    · have hdiv_pos : 1 ≤ n / p := by
        have : 1 * p ≤ n := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr this
      have hdiv_lt : n / p < n := Nat.div_lt_self (by omega) (by omega)
      rcases ih (n / p) hdiv_lt hdiv_pos with ⟨k, h1, h2⟩
      refine ⟨k + 1, ?_, ?_⟩
      · rw [Nat.pow_succ]
        exact Nat.le_trans (Nat.mul_le_mul_right p h1) (Nat.div_mul_le_self n p)
      · rw [Nat.pow_succ]
        exact (Nat.div_lt_iff_lt_mul (by omega)).mp h2

theorem pow_vp_choose_central_le {p m : Nat} (hp : IsPrime p) (hm : 1 ≤ m) :
    p ^ vp p (choose (2 * m) m) ≤ 2 * m := by
  rcases exists_pow_bracket hp.two_le (2 * m) (by omega) with ⟨k, hk1, hk2⟩
  have hmul := choose_mul_fact (2 * m) m (by omega)
  have hsub : 2 * m - m = m := by omega
  rw [hsub] at hmul
  have hvp : vp p (choose (2 * m) m) + vp p (fact m) + vp p (fact m) = vp p (fact (2 * m)) := by
    rw [← hmul, vp_mul hp _ (fact m) (Nat.mul_pos (choose_pos (by omega)) (fact_pos m)) (fact_pos m),
      vp_mul hp _ (fact m) (choose_pos (by omega)) (fact_pos m)]
  rw [vp_fact_eq_legendreSum hp m, vp_fact_eq_legendreSum hp (2 * m)] at hvp
  rw [legendreSum_eq_sum_div_pow hp.two_le k (2 * m) hk2,
    legendreSum_eq_sum_div_pow hp.two_le k m (by omega)] at hvp
  have hbound := sum_div_two_mul_le p m k
  have hvple : vp p (choose (2 * m) m) ≤ k := by omega
  exact Nat.le_trans (Nat.pow_le_pow_right hp.pos hvple) hk1

theorem prod_map_mul (L : List Nat) (f g : Nat → Nat) :
    (L.map (fun x => f x * g x)).prod = (L.map f).prod * (L.map g).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [Nat.mul_assoc (f x), Nat.mul_left_comm (g x), ← Nat.mul_assoc]

theorem prod_map_const_one (L : List Nat) (f : Nat → Nat) (h : ∀ x ∈ L, f x = 1) :
    (L.map f).prod = 1 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, h x List.mem_cons_self, Nat.one_mul]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem prod_map_single {L : List Nat} (hnd : L.Nodup) {x : Nat} (hx : x ∈ L) (f : Nat → Nat)
    (hother : ∀ y ∈ L, y ≠ x → f y = 1) : (L.map f).prod = f x := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [prod_map_const_one as f (fun y hy => hother y (List.mem_cons_of_mem x hy) (fun heq => hnd.1 (heq ▸ hy))),
        Nat.mul_one]
    · have hne : a ≠ x := fun heq => hnd.1 (heq ▸ hmem)
      rw [hother a List.mem_cons_self hne, Nat.one_mul]
      exact ih hnd.2 hmem (fun y hy => hother y (List.mem_cons_of_mem a hy))

theorem eq_prod_pow_vp (M : Nat) :
    ∀ n, 1 ≤ n → (∀ p, IsPrime p → p ∣ n → p ≤ M) →
      n = ((primesUpTo M).map (fun p => p ^ vp p n)).prod := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hfac
    by_cases hn1 : n = 1
    · subst hn1
      symm
      apply prod_map_const_one
      intro p hp
      have hpr := (mem_primesUpTo.mp hp).2
      rw [vp_eq_zero_of_not_dvd hpr.two_le (fun h => by
        have := Nat.le_of_dvd (by omega) h ; have := hpr.two_le ; omega), Nat.pow_zero]
    · rcases exists_prime_dvd n (by omega) with ⟨q, hq, hdvd⟩
      rcases hdvd with ⟨k, rfl⟩
      have hk : 1 ≤ k := by cases k with | zero => simp at hn | succ _ => omega
      have hlt : k < q * k := by have := Nat.mul_le_mul_right k hq.two_le ; omega
      have hfk : ∀ p, IsPrime p → p ∣ k → p ≤ M :=
        fun p hp hpk => hfac p hp (Nat.dvd_trans hpk (Nat.dvd_mul_left k q))
      have hih := ih k hlt hk hfk
      have hqmem : q ∈ primesUpTo M := mem_primesUpTo.mpr ⟨hfac q hq (Nat.dvd_mul_right q k), hq⟩
      have hqprod : ((primesUpTo M).map (fun p => p ^ vp p q)).prod = q := by
        rw [prod_map_single (primesUpTo_nodup M) hqmem]
        · have hvpq : vp q q = 1 := by
            have h1 := vp_mul_prime hq.two_le (n := 1) (by omega)
            rw [Nat.mul_one] at h1
            rw [h1, vp_eq_zero_of_not_dvd hq.two_le (fun h => by
              have := Nat.le_of_dvd (by omega) h ; have := hq.two_le ; omega)]
          rw [hvpq, Nat.pow_one]
        · intro p hp hne
          have hpr := (mem_primesUpTo.mp hp).2
          rw [vp_eq_zero_of_not_dvd hpr.two_le (fun h => hne (hpr.eq_of_dvd_prime hq h)),
            Nat.pow_zero]
      have hsplit : ((primesUpTo M).map (fun p => p ^ vp p (q * k))).prod =
          ((primesUpTo M).map (fun p => p ^ vp p q)).prod *
          ((primesUpTo M).map (fun p => p ^ vp p k)).prod := by
        rw [← prod_map_mul]
        congr 1
        apply List.map_congr_left
        intro p hp
        have hpr := (mem_primesUpTo.mp hp).2
        rw [vp_mul hpr q k (by have := hq.two_le ; omega) hk, Nat.pow_add]
      rw [hsplit, hqprod, ← hih]

theorem prod_map_le_pow (L : List Nat) (f : Nat → Nat) (B : Nat) (h : ∀ x ∈ L, f x ≤ B) :
    (L.map f).prod ≤ B ^ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm _ B]
    exact Nat.mul_le_mul (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem choose_central_le_pow_pi {m : Nat} (hm : 1 ≤ m) :
    choose (2 * m) m ≤ (2 * m) ^ pi (2 * m) := by
  have hfac : ∀ p, IsPrime p → p ∣ choose (2 * m) m → p ≤ 2 * m := by
    intro p hp hdvd
    have hmul := choose_mul_fact (2 * m) m (by omega)
    have hfact : p ∣ fact (2 * m) := by
      rw [← hmul]
      exact Nat.dvd_trans hdvd (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    by_cases hle : p ≤ 2 * m
    · exact hle
    · exact absurd hfact (hp.not_dvd_fact (by omega))
  rw [eq_prod_pow_vp (2 * m) (choose (2 * m) m) (choose_pos (by omega)) hfac]
  unfold pi
  apply prod_map_le_pow
  intro p hp
  exact pow_vp_choose_central_le (mem_primesUpTo.mp hp).2 hm

/-! ## 6. Nat.log2 Helpers and Erdos-Chebyshev Lower Bound on pi -/

theorem pow_log2_le {n : Nat} (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n :=
  Nat.log2_self_le (by omega)

theorem lt_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  by_cases hn : n = 0
  · subst hn ; decide
  · exact Nat.lt_log2_self

theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha ; simp
  · by_cases hlt : Nat.log2 b < Nat.log2 a
    · exfalso
      have h1 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a :=
        Nat.pow_le_pow_right (by omega) hlt
      have h2 := lt_pow_log2_succ b
      have h3 := pow_log2_le (n := a) (by omega)
      omega
    · omega

theorem two_pow_le_iff {a b : Nat} : 2 ^ a ≤ 2 ^ b ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hlt : b < a
    · exfalso
      have : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by omega) hlt
      omega
    · omega
  · exact Nat.pow_le_pow_right (by omega)

theorem pi_lower_central (m : Nat) (hm : 1 ≤ m) :
    2 * m ≤ (Nat.log2 (2 * m) + 1) * (pi (2 * m) + 1) := by
  let L := Nat.log2 (2 * m) + 1
  have h2m_lt : 2 * m < 2 ^ L := lt_pow_log2_succ (2 * m)
  have h1 := four_pow_le_choose_central m
  have h2 := choose_central_le_pow_pi hm
  have h3 : 2 ^ (2 * m) ≤ (2 * m + 1) * (2 * m) ^ pi (2 * m) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)
  have h4 : (2 * m + 1) * (2 * m) ^ pi (2 * m) ≤ 2 ^ L * (2 ^ L) ^ pi (2 * m) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.le_of_lt h2m_lt) _)
  have h5 : 2 ^ L * (2 ^ L) ^ pi (2 * m) = 2 ^ (L * (pi (2 * m) + 1)) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm]
  have h6 : 2 ^ (2 * m) ≤ 2 ^ (L * (pi (2 * m) + 1)) := by
    rw [← h5] ; exact Nat.le_trans h3 h4
  exact two_pow_le_iff.mp h6

theorem log2_add_three_le_half : ∀ x, 32 ≤ x → 2 * (Nat.log2 x + 2) ≤ x := by
  intro x hx
  have haux : ∀ k, 5 ≤ k → 2 * (k + 2) ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk5 : k = 4
      · subst hk5 ; decide
      · have := ih (by omega)
        rw [Nat.pow_succ]
        omega
  have hk5 : 5 ≤ Nat.log2 x := by
    have : 2 ^ 5 ≤ x := by omega
    have hlog := log2_mono this
    have h32 : Nat.log2 (2 ^ 5) = 5 := by decide
    omega
  exact Nat.le_trans (haux (Nat.log2 x) hk5) (pow_log2_le (by omega))

theorem pi_lower_mul (x : Nat) (hx : 32 ≤ x) :
    x ≤ 2 * (Nat.log2 x + 1) * pi x := by
  let m := x / 2
  have hm : 1 ≤ m := by omega
  have h2m_le : 2 * m ≤ x := by omega
  have h2m_ge : x - 1 ≤ 2 * m := by omega
  have hc := pi_lower_central m hm
  have hlog : Nat.log2 (2 * m) ≤ Nat.log2 x := log2_mono h2m_le
  have hpi : pi (2 * m) ≤ pi x := pi_mono h2m_le
  have h1 : x - 1 ≤ (Nat.log2 x + 1) * (pi x + 1) :=
    Nat.le_trans h2m_ge (Nat.le_trans hc (Nat.mul_le_mul (by omega) (by omega)))
  have h2 := log2_add_three_le_half x hx
  rw [Nat.mul_succ] at h1
  rw [Nat.mul_assoc]
  omega

/-! ## 7. Primorial Bound and Erdos-Chebyshev Upper Bound on pi -/

theorem prod_primes_dvd_of_forall_dvd :
    ∀ {L : List Nat} {n : Nat},
      L.Nodup → (∀ p ∈ L, IsPrime p) → (∀ p ∈ L, p ∣ n) → L.prod ∣ n
  | [], _, _, _, _ => Nat.one_dvd _
  | p :: ps, n, hnd, hpr, hdvd => by
    simp only [List.nodup_cons] at hnd
    simp only [List.prod_cons]
    have hp : IsPrime p := hpr p List.mem_cons_self
    have hps_dvd : ps.prod ∣ n :=
      prod_primes_dvd_of_forall_dvd hnd.2
        (fun q hq => hpr q (List.mem_cons_of_mem p hq))
        (fun q hq => hdvd q (List.mem_cons_of_mem p hq))
    have hcop : Nat.Coprime p ps.prod := by
      apply hp.coprime_of_not_dvd
      intro hdiv
      rcases hp.dvd_prod hdiv with ⟨q, hq, hpq⟩
      have hqp : IsPrime q := hpr q (List.mem_cons_of_mem p hq)
      have heq := hp.eq_of_dvd_prime hqp hpq
      exact hnd.1 (heq ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p List.mem_cons_self) hps_dvd

theorem prod_primesIn_even_le (m : Nat) : (primesIn m (2 * m)).prod ≤ 4 ^ m := by
  have hdvd : (primesIn m (2 * m)).prod ∣ choose (2 * m) m := by
    apply prod_primes_dvd_of_forall_dvd (primesIn_nodup m (2 * m))
    · intro p hp ; exact (mem_primesIn.mp hp).2.2
    · intro p hp
      rcases mem_primesIn.mp hp with ⟨hgt, hle, hpr⟩
      have hmul := choose_mul_fact (2 * m) m (by omega)
      have hsub : 2 * m - m = m := by omega
      rw [hsub] at hmul
      have hfact : p ∣ fact (2 * m) := dvd_fact (by have := hpr.two_le ; omega) hle
      rw [← hmul] at hfact
      rcases hpr.dvd_mul hfact with h1 | h2
      · rcases hpr.dvd_mul h1 with hc | hf
        · exact hc
        · exact absurd hf (hpr.not_dvd_fact hgt)
      · exact absurd h2 (hpr.not_dvd_fact hgt)
  have hle := Nat.le_of_dvd (choose_pos (by omega)) hdvd
  have h2 : choose (2 * m) m ≤ 4 ^ m := by
    have := choose_le_two_pow (2 * m) m
    rw [Nat.pow_mul] at this
    exact this
  exact Nat.le_trans hle h2

theorem prod_primesIn_odd_le (m : Nat) : (primesIn (m + 1) (2 * m + 1)).prod ≤ 4 ^ m := by
  have hdvd : (primesIn (m + 1) (2 * m + 1)).prod ∣ choose (2 * m + 1) m := by
    apply prod_primes_dvd_of_forall_dvd (primesIn_nodup (m + 1) (2 * m + 1))
    · intro p hp ; exact (mem_primesIn.mp hp).2.2
    · intro p hp
      rcases mem_primesIn.mp hp with ⟨hgt, hle, hpr⟩
      have hmul := choose_mul_fact (2 * m + 1) m (by omega)
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub] at hmul
      have hfact : p ∣ fact (2 * m + 1) := dvd_fact (by have := hpr.two_le ; omega) hle
      rw [← hmul] at hfact
      rcases hpr.dvd_mul hfact with h1 | h2
      · rcases hpr.dvd_mul h1 with hc | hf
        · exact hc
        · exact absurd hf (hpr.not_dvd_fact (by omega))
      · exact absurd h2 (hpr.not_dvd_fact hgt)
  exact Nat.le_trans (Nat.le_of_dvd (choose_pos (by omega)) hdvd) (choose_two_mul_succ_le m)

theorem primorial_le_four_pow : ∀ n, (primesUpTo n).prod ≤ 4 ^ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0 ; decide
    · by_cases hn1 : n = 1
      · subst hn1 ; decide
      · by_cases hn2 : n = 2
        · subst hn2 ; decide
        · by_cases heven : n % 2 = 0
          · let m := n / 2
            have hn : n = 2 * m := by omega
            have hmlt : m < n := by omega
            rw [hn, primesUpTo_split (a := m) (b := 2 * m) (by omega), List.prod_append]
            have h1 := ih m hmlt
            have h2 := prod_primesIn_even_le m
            calc (primesUpTo m).prod * (primesIn m (2 * m)).prod
                ≤ 4 ^ m * 4 ^ m := Nat.mul_le_mul h1 h2
              _ = 4 ^ (2 * m) := by rw [← Nat.pow_add, Nat.two_mul]
          · let m := n / 2
            have hn : n = 2 * m + 1 := by omega
            have hm1lt : m + 1 < n := by omega
            rw [hn, primesUpTo_split (a := m + 1) (b := 2 * m + 1) (by omega), List.prod_append]
            have h1 := ih (m + 1) hm1lt
            have h2 := prod_primesIn_odd_le m
            calc (primesUpTo (m + 1)).prod * (primesIn (m + 1) (2 * m + 1)).prod
                ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul h1 h2
              _ = 4 ^ (2 * m + 1) := by
                rw [← Nat.pow_add]
                congr 1 ; omega

theorem pow_le_prod_of_forall_ge (L : List Nat) (B : Nat) (h : ∀ x ∈ L, B ≤ x) :
    B ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.prod_cons, Nat.pow_succ, Nat.mul_comm _ B]
    exact Nat.mul_le_mul (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem pi_le_self (n : Nat) : pi n ≤ n := by
  by_cases hn : n = 0
  · subst hn ; decide
  · have hsub : primesUpTo n = primesIn 0 n := by
      have h := primesUpTo_split (a := 0) (b := n) (Nat.zero_le n)
      have h0 : primesUpTo 0 = [] := by decide
      rw [h0, List.nil_append] at h
      exact h
    unfold pi
    rw [hsub]
    unfold primesIn
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem add_one_le_two_pow_half : ∀ L, 6 ≤ L → L + 1 ≤ 2 ^ (L / 2) := by
  intro L hL
  induction L using Nat.strongRecOn with
  | ind L ih =>
    by_cases h6 : L = 6
    · subst h6 ; decide
    · by_cases h7 : L = 7
      · subst h7 ; decide
      · have hih := ih (L - 2) (by omega) (by omega)
        have hdiv : L / 2 = (L - 2) / 2 + 1 := by omega
        rw [hdiv, Nat.pow_succ]
        omega

theorem pi_upper_mul (x : Nat) (hx : 64 ≤ x) :
    (Nat.log2 x + 1) * pi x ≤ 7 * x := by
  let L := Nat.log2 x
  have hL6 : 6 ≤ L := by
    have : 2 ^ 6 ≤ x := by omega
    have hlog := log2_mono this
    have h64 : Nat.log2 (2 ^ 6) = 6 := by decide
    omega
  let k := L / 2
  have h2k_le : 2 * k ≤ L := by omega
  have hy_le : 2 ^ k ≤ x :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : k ≤ L)) (pow_log2_le (by omega))
  have hsplit := primesUpTo_split hy_le
  have hprod_le : (primesIn (2 ^ k) x).prod ≤ 4 ^ x := by
    have h1 := primorial_le_four_pow x
    rw [hsplit, List.prod_append] at h1
    have hpos : 0 < (primesUpTo (2 ^ k)).prod := by
      have hall : ∀ p ∈ primesUpTo (2 ^ k), 0 < p := fun p hp => (mem_primesUpTo.mp hp).2.pos
      have aux : ∀ L : List Nat, (∀ p ∈ L, 0 < p) → 0 < L.prod := by
        intro L hL
        induction L with
        | nil => simp
        | cons a as ih =>
          simp only [List.prod_cons]
          exact Nat.mul_pos (hL a List.mem_cons_self)
            (ih (fun y hy => hL y (List.mem_cons_of_mem a hy)))
      exact aux _ hall
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hpos) h1
  have hprod_ge : (2 ^ k) ^ (primesIn (2 ^ k) x).length ≤ (primesIn (2 ^ k) x).prod := by
    apply pow_le_prod_of_forall_ge
    intro p hp
    exact Nat.le_of_lt (mem_primesIn.mp hp).1
  have hpow : 2 ^ (k * (primesIn (2 ^ k) x).length) ≤ 2 ^ (2 * x) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.le_trans hprod_ge hprod_le
  have hkmul : k * (primesIn (2 ^ k) x).length ≤ 2 * x := two_pow_le_iff.mp hpow
  have h3k : L + 1 ≤ 3 * k := by omega
  have htail : (L + 1) * (primesIn (2 ^ k) x).length ≤ 6 * x := by
    calc (L + 1) * (primesIn (2 ^ k) x).length
        ≤ (3 * k) * (primesIn (2 ^ k) x).length := Nat.mul_le_mul_right _ h3k
      _ = 3 * (k * (primesIn (2 ^ k) x).length) := Nat.mul_assoc 3 k _
      _ ≤ 3 * (2 * x) := Nat.mul_le_mul_left 3 hkmul
      _ = 6 * x := by omega
  have hhead : (L + 1) * pi (2 ^ k) ≤ x := by
    have hpiy : pi (2 ^ k) ≤ 2 ^ k := pi_le_self (2 ^ k)
    have hLpow : L + 1 ≤ 2 ^ k := add_one_le_two_pow_half L hL6
    calc (L + 1) * pi (2 ^ k)
        ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hLpow hpiy
      _ = 2 ^ (2 * k) := by rw [← Nat.pow_add, Nat.two_mul]
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) h2k_le
      _ ≤ x := pow_log2_le (by omega)
  rw [pi_split hy_le, Nat.mul_add]
  change (L + 1) * pi (2 ^ k) + (L + 1) * (primesIn (2 ^ k) x).length ≤ 7 * x
  omega

/-! ## 8. Prime-Interval Lower Bound, Bertrand-Style Existence, and nthPrime Bound -/

theorem log2_64_mul (B : Nat) (hB : 1 ≤ B) : Nat.log2 (64 * B) = Nat.log2 B + 6 := by
  have h1 : 2 ^ (Nat.log2 B + 6) ≤ 64 * B := by
    rw [Nat.pow_add]
    have : 2 ^ 6 = 64 := by decide
    rw [this, Nat.mul_comm]
    exact Nat.mul_le_mul_left 64 (pow_log2_le hB)
  have h2 : 64 * B < 2 ^ (Nat.log2 B + 6 + 1) := by
    have hexp : Nat.log2 B + 6 + 1 = (Nat.log2 B + 1) + 6 := by omega
    rw [hexp, Nat.pow_add]
    have h64 : 2 ^ 6 = 64 := by decide
    rw [h64, Nat.mul_comm _ 64]
    exact Nat.mul_lt_mul_of_pos_left (lt_pow_log2_succ B) (by omega)
  have hge : Nat.log2 B + 6 ≤ Nat.log2 (64 * B) := by
    have := log2_mono h1
    have hpow : Nat.log2 (2 ^ (Nat.log2 B + 6)) = Nat.log2 B + 6 := by
      by_cases hlt : Nat.log2 (2 ^ (Nat.log2 B + 6)) < Nat.log2 B + 6
      · exfalso
        have hc := lt_pow_log2_succ (2 ^ (Nat.log2 B + 6))
        have hd : 2 ^ (Nat.log2 (2 ^ (Nat.log2 B + 6)) + 1) ≤ 2 ^ (Nat.log2 B + 6) :=
          Nat.pow_le_pow_right (by omega) hlt
        omega
      · by_cases hgt : Nat.log2 B + 6 < Nat.log2 (2 ^ (Nat.log2 B + 6))
        · exfalso
          have hc := pow_log2_le (n := 2 ^ (Nat.log2 B + 6)) (Nat.pow_pos (by omega))
          have hd : 2 ^ (Nat.log2 B + 6 + 1) ≤ 2 ^ Nat.log2 (2 ^ (Nat.log2 B + 6)) :=
            Nat.pow_le_pow_right (by omega) hgt
          omega
        · omega
    omega
  have hle : Nat.log2 (64 * B) ≤ Nat.log2 B + 6 := by
    by_cases hgt : Nat.log2 B + 6 < Nat.log2 (64 * B)
    · exfalso
      have hc := pow_log2_le (n := 64 * B) (by omega)
      have hd : 2 ^ (Nat.log2 B + 6 + 1) ≤ 2 ^ Nat.log2 (64 * B) :=
        Nat.pow_le_pow_right (by omega) hgt
      omega
    · omega
  omega

theorem pi_interval_lower_mul (B : Nat) (hB : 64 ≤ B) :
    9 * B ≤ (Nat.log2 B + 1) * (pi (64 * B) - pi B) := by
  have hL6 : 6 ≤ Nat.log2 B := by
    have : 2 ^ 6 ≤ B := by omega
    have hlog := log2_mono this
    have h64 : Nat.log2 (2 ^ 6) = 6 := by decide
    omega
  have hlo := pi_lower_mul (64 * B) (by omega)
  rw [log2_64_mul B (by omega)] at hlo
  have hhi := pi_upper_mul B hB
  have hlo' : 64 * B ≤ 4 * (Nat.log2 B + 1) * pi (64 * B) := by
    have : 2 * (Nat.log2 B + 6 + 1) * pi (64 * B) ≤ 4 * (Nat.log2 B + 1) * pi (64 * B) := by
      have : 2 * (Nat.log2 B + 6 + 1) ≤ 4 * (Nat.log2 B + 1) := by omega
      exact Nat.mul_le_mul_right _ this
    exact Nat.le_trans hlo this
  have h16 : 16 * B ≤ (Nat.log2 B + 1) * pi (64 * B) := by
    rw [Nat.mul_assoc] at hlo'
    omega
  have hmono : pi B ≤ pi (64 * B) := pi_mono (by omega)
  rw [Nat.mul_sub_left_distrib]
  omega

theorem pi_interval_lower (B : Nat) (hB : 64 ≤ B) :
    B / (Nat.log2 B + 1) ≤ pi (64 * B) - pi B := by
  have h := pi_interval_lower_mul B hB
  exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)

theorem exists_prime_between_small :
    (List.range' 1 63).all (fun x => !(primesIn x (64 * x)).isEmpty) = true := by
  decide

theorem exists_prime_between (x : Nat) (hx : 1 ≤ x) :
    ∃ Q, x < Q ∧ Q ≤ 64 * x ∧ IsPrime Q := by
  by_cases h64 : 64 ≤ x
  · have hmul := pi_interval_lower_mul x h64
    have hpos : 0 < (primesIn x (64 * x)).length := by
      rw [← pi_sub_eq_primesIn_length (by omega)]
      by_cases h0 : pi (64 * x) - pi x = 0
      · rw [h0] at hmul ; simp at hmul ; omega
      · omega
    cases hL : primesIn x (64 * x) with
    | nil => rw [hL] at hpos ; simp at hpos
    | cons Q Qs =>
      have hmem : Q ∈ primesIn x (64 * x) := by rw [hL] ; exact List.mem_cons_self
      rcases mem_primesIn.mp hmem with ⟨h1, h2, h3⟩
      exact ⟨Q, h1, h2, h3⟩
  · have hmem : x ∈ List.range' 1 63 := by
      rw [List.mem_range']
      exact ⟨x - 1, by omega, by omega⟩
    have hne := List.all_eq_true.mp exists_prime_between_small x hmem
    cases hL : primesIn x (64 * x) with
    | nil => rw [hL] at hne ; simp at hne
    | cons Q Qs =>
      have hQ : Q ∈ primesIn x (64 * x) := by rw [hL] ; exact List.mem_cons_self
      rcases mem_primesIn.mp hQ with ⟨h1, h2, h3⟩
      exact ⟨Q, h1, h2, h3⟩

theorem nextPrime_le_64_mul (x : Nat) (hx : 1 ≤ x) : nextPrime x ≤ 64 * x := by
  rcases exists_prime_between x hx with ⟨Q, hgt, hle, hQ⟩
  exact Nat.le_trans (nextPrime_le_of_prime hgt hQ) hle

theorem add_two_le_two_pow_succ : ∀ L, 1 ≤ L → L + 2 ≤ 2 ^ (L + 1) := by
  intro L hL
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases h0 : L = 0
    · subst h0 ; decide
    · have := ih (by omega)
      rw [Nat.pow_succ]
      omega

theorem nthPrime_le (N : Nat) :
    nthPrime N ≤ 8 * (N + 2) * (Nat.log2 (N + 2) + 2) := by
  by_cases hN0 : N = 0
  · subst hN0 ; decide
  · let M := N + 2
    let L := Nat.log2 M
    let x := 8 * M * (L + 2)
    have hL1 : 1 ≤ L := by
      have : 2 ^ 1 ≤ M := by omega
      have hlog := log2_mono this
      have h2 : Nat.log2 (2 ^ 1) = 1 := by decide
      omega
    have hx64 : 64 ≤ x := by
      have : 3 ≤ M := by omega
      have : 3 ≤ L + 2 := by omega
      have h1 : 3 * 3 ≤ M * (L + 2) := Nat.mul_le_mul (by omega) (by omega)
      have : x = 8 * (M * (L + 2)) := Nat.mul_assoc 8 M (L + 2)
      omega
    have hxlt : x < 2 ^ (2 * L + 5) := by
      have hM : M < 2 ^ (L + 1) := lt_pow_log2_succ M
      have hL2 : L + 2 ≤ 2 ^ (L + 1) := add_two_le_two_pow_succ L hL1
      have h8 : 8 = 2 ^ 3 := by decide
      calc x = 8 * (M * (L + 2)) := Nat.mul_assoc 8 M (L + 2)
        _ < 8 * (2 ^ (L + 1) * 2 ^ (L + 1)) := by
          apply Nat.mul_lt_mul_of_pos_left _ (by omega)
          exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hM (by omega))
            (Nat.mul_le_mul_left _ hL2)
        _ = 2 ^ (2 * L + 5) := by
          rw [h8, ← Nat.pow_add, ← Nat.pow_add]
          congr 1 ; omega
    have hlogx : Nat.log2 x ≤ 2 * L + 4 := by
      by_cases hgt : 2 * L + 4 < Nat.log2 x
      · exfalso
        have h1 := pow_log2_le (n := x) (by omega)
        have h2 : 2 ^ (2 * L + 5) ≤ 2 ^ Nat.log2 x := Nat.pow_le_pow_right (by omega) hgt
        omega
      · omega
    have hlo := pi_lower_mul x (by omega)
    have hlo' : x ≤ (4 * L + 10) * pi x :=
      Nat.le_trans hlo (Nat.mul_le_mul_right _ (by omega))
    have hNlt : (4 * L + 10) * N < x := by
      have h1 : (4 * L + 10) * N ≤ (4 * L + 10) * M := Nat.mul_le_mul_left _ (by omega)
      have h2 : (4 * L + 10) * M < (8 * (L + 2)) * M :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have h3 : (8 * (L + 2)) * M = x := by
        rw [Nat.mul_assoc, Nat.mul_comm (L + 2) M, ← Nat.mul_assoc]
      omega
    have hpi : N < pi x :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hNlt hlo')
    exact nthPrime_le_of_pi_gt hpi
