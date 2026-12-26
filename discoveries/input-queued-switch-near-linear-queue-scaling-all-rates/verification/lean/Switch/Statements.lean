import Switch.Defs

/-! # Interfaces between the modules. Each `...Statement` is proved in its own module. -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Switch

/-- Cut decomposition of any rate matrix into `O(log n)` classes and a residual of weight `≤ 1`. -/
def ClassesStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ lam : Fin n → Fin n → ℝ, Adm lam →
    ∃ (I : ℕ) (cls : Fin I → ClassData lam) (own : Fin n → Fin n → Option (Fin I)),
      (I : ℝ) ≤ 2 * Lam n ∧ (∀ c i j, (cls c).mask i j = true ↔ own i j = some c) ∧
      wt (masked lam (fun i j => (own i j).isNone)) ≤ 1

/-- Karger's bound on the number of small cuts. -/
def CutCountStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (Q : Fin n → Fin n → ℝ) (C : Finset (Port n)) (kap : ℝ),
    (∀ i j, 0 ≤ Q i j) → 0 < kap →
    (∀ S ⊆ C, S.Nonempty → S ≠ C → kap ≤ cutw Q C S) →
    ∀ r : ℕ, 2 ≤ r →
      (((C.powerset.filter (fun S => cutw Q C S ≤ r * kap / 2)).card : ℕ) : ℝ) ≤ Real.exp (r * Lam n)

/-- Number of arrivals of each pair of the mask in the slots of `T`. -/
def countOn {n : ℕ} (mask : Fin n → Fin n → Bool) (T : Finset ℕ) (ω : Om n) : QMat n :=
  maskN mask (fun i j => ∑ r ∈ T, (ω (r, i, j)).toNat)

/-- All rectangles of all parts are within `Δ/10 · cut` of `ℓ` times the rates. -/
def Good {n : ℕ} {lam : Fin n → Fin n → ℝ} (D : ClassData lam) (l D' : ℝ) (G : QMat n) : Prop :=
  ∀ c, ∀ S ⊆ cell D.part c,
    |rect (fun i j => (G i j : ℝ)) (cell D.part c) S - l * rect D.Q (cell D.part c) S|
      ≤ D' / 10 * cutw D.Q (cell D.part c) S

/-- Cut concentration. -/
def ConcentrationStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ lam : Fin n → Fin n → ℝ, Adm lam → ∀ (D : ClassData lam)
    (T : Finset ℕ) (t : ℕ) (H D' : ℝ), T.card ≤ t → Lam n ≤ H → 0 ≤ D' → D' ≤ t →
    5000 * t * H / D.kap ≤ D' ^ 2 →
    (mu lam).real {ω | ¬ Good D (T.card : ℝ) D' (countOn D.mask T ω)} ≤ Real.exp (-(12 * H))

/-- Exact-degree subgraphs (Hall / max-flow min-cut). -/
def FlowStatement : Prop :=
  ∀ (n : ℕ) (part : Port n → ℕ) (G : QMat n) (f : Port n → ℕ),
    (∀ i j, part (.inl i) ≠ part (.inr j) → G i j = 0) →
    (∀ c, (∑ i, if part (.inl i) = c then f (.inl i) else 0) =
          ∑ j, if part (.inr j) = c then f (.inr j) else 0) →
    (∀ c, ∀ S ⊆ cell part c,
      (∑ i, if Sum.inl i ∈ S then f (.inl i) else 0) ≤
        (∑ j, if Sum.inr j ∈ S then f (.inr j) else 0) +
        ∑ i, ∑ j, if Sum.inl i ∈ S ∧ Sum.inr j ∈ cell part c \ S then G i j else 0) →
    ∃ x : QMat n, (∀ i j, x i j ≤ G i j) ∧ ∀ v, deg x v = f v

/-- König: a bipartite multigraph with degrees `≤ d` is a union of `d` matchings. -/
def KoenigStatement : Prop :=
  ∀ (n d : ℕ) (M : QMat n), (∀ v, deg M v ≤ d) →
    ∃ s : Fin d → Sched n, ∀ i j, M i j = ∑ k, ((s k).1 i j).toNat

/-- Online dyadic distribution of batches. Stream `J` has blocks of `2^(k J)` frames; `Y J b` must be
sent during block `b` (frames `[b 2^k, (b+1) 2^k)`) and is known at its start. `F Y b` is what frame `b` sends. -/
def DyadicStatement : Prop :=
  ∀ (n : ℕ) (J : Type) [Fintype J] (k : J → ℕ) (g : J → Port n → ℝ) (d : ℕ),
    (∀ v, 1 + ∑ a, g a v / 2 ^ k a ≤ d) →
    ∃ F : (J → ℕ → QMat n) → ℕ → QMat n,
      (∀ Y Y' b, (∀ a b', b' * 2 ^ k a ≤ b → Y a b' = Y' a b') → F Y b = F Y' b) ∧
      ∀ Y, (∀ a b v, (deg (Y a b) v : ℝ) ≤ g a v) →
        (∀ b v, deg (F Y b) v ≤ d) ∧
        ∀ i j B,
          (∑ a, ∑ b' ∈ Finset.range (B / 2 ^ k a), Y a b' i j) ≤ ∑ b ∈ Finset.range B, F Y b i j ∧
          (∑ b ∈ Finset.range B, F Y b i j) ≤
            ∑ a, ∑ b' ∈ Finset.range ((B + 2 ^ k a - 1) / 2 ^ k a), Y a b' i j

/-- Leftover of block `b` (length `2^(h+m) τ` slots): arrivals of the class not selected at levels `< m`. -/
def leftover {n : ℕ} (mask : Fin n → Fin n → Bool) (τ h m : ℕ) (x : ℕ → ℕ → Om n → QMat n)
    (b : ℕ) (ω : Om n) : QMat n :=
  fun i u => maskN mask (arrivals ω (b * (2 ^ (h + m) * τ)) ((b + 1) * (2 ^ (h + m) * τ))) i u -
    ∑ j ∈ Finset.range m, ∑ b' ∈ Finset.Ico (b * 2 ^ (m - j)) ((b + 1) * 2 ^ (m - j)), x j b' ω i u

/-- Selected plus leftover packets whose block ended by slot `s`. -/
def collected {n : ℕ} (mask : Fin n → Fin n → Bool) (τ h m : ℕ) (x : ℕ → ℕ → Om n → QMat n)
    (s : ℕ) (ω : Om n) : QMat n :=
  fun i u => (∑ j ∈ Finset.range m, ∑ b ∈ Finset.range (s / (2 ^ (h + j) * τ)), x j b ω i u) +
    ∑ b ∈ Finset.range (s / (2 ^ (h + m) * τ)), leftover mask τ h m x b ω i u

/-- Multi-scale batching of one class. Level `j < m` uses blocks of `2^(h+j) τ` slots; `x j b` is the
selection made at the end of the `b`-th block from the arrivals of that block. -/
structure Scheme {n : ℕ} {lam : Fin n → Fin n → ℝ} (D : ClassData lam) (τ : ℕ) where
  h : ℕ
  m : ℕ
  x : ℕ → ℕ → Om n → QMat n
  f : ℕ → Port n → ℕ
  x_causal : ∀ j, j < m → ∀ b ω ω',
    AgreeOn (b * (2 ^ (h + j) * τ)) ((b + 1) * (2 ^ (h + j) * τ)) ω ω' → x j b ω = x j b ω'
  x_deg : ∀ j, j < m → ∀ b ω v, deg (x j b ω) v ≤ f j v
  f_cap : ∀ v, ∑ j ∈ Finset.range m, (f j v : ℝ) / 2 ^ (h + j) ≤ τ * degR D.Q v
  fit : ∀ s ω i u, collected D.mask τ h m x s ω i u ≤ maskN D.mask (arrivals ω 0 s) i u
  left_mean : ∀ b v, ∫ ω, (deg (leftover D.mask τ h m x b ω) v : ℝ) ∂(mu lam) ≤
    2 ^ (h + m) * degR D.Q v / 32
  left_sq : ∀ b v, ∫ ω, (deg (leftover D.mask τ h m x b ω) v : ℝ) ^ 2 ∂(mu lam) ≤
    (2 ^ (h + m) * degR D.Q v / 32) ^ 2
  unsel : ∀ s, ∫ ω, ((total (maskN D.mask (arrivals ω 0 s)) : ℝ) -
      total (collected D.mask τ h m x s ω)) ∂(mu lam) ≤ 3 * 2 ^ (h + m) * wt D.Q
  transit : ∑ j ∈ Finset.range m, ∑ i, (f j (.inl i) : ℝ) ≤ 2 * 2 ^ (h + m) * wt D.Q
  size : (2:ℝ) ^ (h + m) ≤ 10 ^ 9 * Lam n * τ / D.kap

def SchemeStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ lam : Fin n → Fin n → ℝ, Adm lam → ∀ (D : ClassData lam) (τ : ℕ),
    8 ≤ τ → Nonempty (Scheme D τ)

/-- `mm q` is a maximal matching of the nonempty queues of `q`. -/
def IsMaximal {n : ℕ} (mm : QMat n → Sched n) : Prop :=
  (∀ q i j, (mm q).1 i j = true → 0 < q i j) ∧
  ∀ q i j, 0 < q i j → (∃ j', (mm q).1 i j' = true) ∨ ∃ i', (mm q).1 i' j = true

def serve {n : ℕ} (mm : QMat n → Sched n) (q : QMat n) : QMat n :=
  fun i j => q i j - ((mm q).1 i j).toNat

/-- Terminal queue at the end of period `k`, before batch `R k` joins; `S` services per period. -/
def tqEnd {n : ℕ} (mm : QMat n → Sched n) (S : ℕ) (R : ℕ → QMat n) : ℕ → QMat n
  | 0 => 0
  | k + 1 => (serve mm)^[S] (tqEnd mm S R k + R k)

def TerminalStatement : Prop :=
  ∀ (n : ℕ), ∃ mm : QMat n → Sched n, IsMaximal mm ∧
    ∀ lam : Fin n → Fin n → ℝ, Adm lam → ∀ (S L : ℕ), 1 ≤ S → ∀ (R : ℕ → Om n → QMat n)
      (q : Port n → ℝ) (w : ℝ), (∀ v, 0 ≤ q v) → (∀ v, q v ≤ 1) → ∑ v, q v = 2 * w →
      (∀ k ω ω', AgreeOn (k * L) ((k + 1) * L) ω ω' → R k ω = R k ω') →
      (∀ k v, ∫ ω, (deg (R k ω) v : ℝ) ∂(mu lam) ≤ S * q v / 32) →
      (∀ k v, ∫ ω, (deg (R k ω) v : ℝ) ^ 2 ∂(mu lam) ≤ (S * q v / 32) ^ 2) →
      ∀ K, ∑ k ∈ Finset.range K, ∫ ω, (total (tqEnd mm S (fun k => R k ω) k) : ℝ) ∂(mu lam) ≤ K * (S * w)

/-- Batch-service queue of one residual pair: what is left of the earlier arrivals at the end of block `k`. -/
def yr {n : ℕ} (T c : ℕ) (i j : Fin n) (ω : Om n) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (yr T c i j ω k + arrivals ω (k * T) ((k + 1) * T) i j) - c

def ResidualStatement : Prop :=
  ∀ (n : ℕ) (lam : Fin n → Fin n → ℝ), Adm lam → ∀ (T c : ℕ) (i j : Fin n) (g : ℝ),
    0 < g → g ≤ c - T * lam i j →
    ∀ K, ∑ k ∈ Finset.range K, ∫ ω, (yr T c i j ω k : ℝ) ∂(mu lam) ≤ K * (T * lam i j / (2 * g))

/-- Tools for functions of finitely many slots. -/
def ProbToolsStatement : Prop :=
  ∀ (n : ℕ) (lam : Fin n → Fin n → ℝ),
    (∀ (β : Type) [MeasurableSpace β] (s t : ℕ) (f : Om n → β),
      (∀ ω ω', AgreeOn s t ω ω' → f ω = f ω') → Measurable f) ∧
    (∀ (s t : ℕ) (f : Om n → ℝ), (∀ ω ω', AgreeOn s t ω ω' → f ω = f ω') → Integrable f (mu lam)) ∧
    (∀ (s t s' t' : ℕ) (f g : Om n → ℝ), t ≤ s' → (∀ ω ω', AgreeOn s t ω ω' → f ω = f ω') →
      (∀ ω ω', AgreeOn s' t' ω ω' → g ω = g ω') →
      ∫ ω, f ω * g ω ∂(mu lam) = (∫ ω, f ω ∂(mu lam)) * ∫ ω, g ω ∂(mu lam)) ∧
    (Adm lam → ∀ r i j, ∫ ω, ((ω (r, i, j)).toNat : ℝ) ∂(mu lam) = lam i j) ∧
    ProbabilityTheory.iIndepFun (fun (e : ℕ × Fin n × Fin n) (ω : Om n) => ω e) (mu lam)

/-- Vanishing discount: a causal policy with long-run mean backlog `b` gives a stationary policy. -/
def StationaryStatement : Prop :=
  ∀ (n : ℕ) (lam : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ lam i j) → (∀ i j, lam i j < 1) →
    ∀ (ψ : CausalPolicy n) (b B0 : ℝ), 0 ≤ b →
      (∀ T : ℕ, ∑ t ∈ Finset.range T, ∫ ω, (total (qproc ψ t ω) : ℝ) ∂(mu lam) ≤ b * T + B0) →
      ∃ π : QMat n → Sched n, PosRec lam π ∧ cost lam π ≤ ENNReal.ofReal b

/-- The causal policy. -/
def PolicyStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ lam : Fin n → Fin n → ℝ, Adm lam → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    (∀ v, degR lam v ≤ 1 - ε) →
    ∃ (ψ : CausalPolicy n) (B0 : ℝ), ∀ T : ℕ,
      ∑ t ∈ Finset.range T, ∫ ω, (total (qproc ψ t ω) : ℝ) ∂(mu lam) ≤ C * Lam n ^ 3 * n / ε * T + B0

end Switch
