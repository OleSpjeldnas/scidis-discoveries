# Authenticated Byzantine Agreement with predictions needs no resilience gap: O(min{f, B/n}+1) rounds at t = ⌊(n−1)/2⌋

**Slug:** `authenticated-ba-predictions-optimal-resilience` · **Category:** `Research Result` · **Published:** `2026-12-17` · **Version:** `1.0.0`

## Abstract

We give a deterministic authenticated synchronous Byzantine Agreement protocol Π_n with classification predictions that tolerates the optimal number t = ⌊(n−1)/2⌋ of Byzantine processes, with no ε slack. For every n ≥ 3, every f ≤ t, every B ≤ n² and every binary input assignment, Π_n satisfies Agreement, Strong Unanimity and Termination. Every honest process decides within 10752·(min{f, B/n}+1) rounds, halts at most 7 rounds later, and honest processes send O(n⁵κ) bits in total. Here B is the number of wrong prediction bits held by honest processes and κ is the signature length. The protocol has three parts: a prediction-independent safety shell (phase king over a three-grade authenticated graded consensus, in which every process may use a different king in each phase), a round-robin king sequence that gives the O(f) bound, and a prediction-driven king selection that gives the O(B/n) bound. The selection uses id-windows with evenly spaced starts and a support-filtered candidate set of at most two elements, tried in both id orders. The proof is written by hand and is not machine-checked. An exact finite census (26,999,098 cases) checks the finite and arithmetic lemmas on bounded domains and runs 48 proposal-layer sanity simulations; it does not prove the theorem. The adversary is static and inputs are binary. The O(n⁵κ) bit complexity is far from the O(n²κ) known at fixed slack, so communication efficiency at optimal resilience is open.

## 1. Problem, Prior Work, and Contribution

### 1.1 Problem statement

In Byzantine Agreement with predictions, every process p holds a prediction a_p ∈ {0,1}ⁿ of which processes are honest. The predictions may be wrong, and the protocol does not know how wrong. With B the total number of wrong prediction bits held by honest processes, the goal is round complexity O(min{B/n, f}+1), which is constant for good predictions and never worse than the classical O(f+1) when predictions are useless. In the authenticated (PKI) synchronous setting the classical resilience limit is t < n/2. The question is whether the optimal t = ⌊(n−1)/2⌋ can be reached, or whether a gap t < (1/2 − ε)n is necessary.

### 1.2 Closest prior work

- **Byzantine Agreement with Predictions** (arXiv:2505.01793, Ben-David et al., PODC 2025) introduced the model with classification predictions and the cost measure B.
- **Predictions Can Only Help! Communication Efficient Byzantine Agreement with Predictions** (arXiv:2605.12935, Dufay, Dzulfikar, Gilbert) gives communication-efficient authenticated protocols, with O(n²κ) bits at t < (1/2 − ε)n. Its §8 asks whether the ε gap in the authenticated setting is needed.
- **Resilient Byzantine Agreement with Predictions** (arXiv:2605.19452) studies the trade-off between resilience and prediction accuracy.
- **Decoupling Faults from Uncertainty: Message-Efficient Byzantine Agreement with Local Predictions** (arXiv:2611.31202) studies a local-error promise model.
- arXiv:2611.11370 is prior work in the unauthenticated t < n/3 setting.
- **What is new.** The shell components (signed graded consensus, phase king) are classical. The new content is the prediction-driven king selection that never relies on a prediction-dependent quorum: evenly spaced id-windows (Lemmas 6 and 7) and a support-filtered candidate set of size at most two whose two id orders are both tried (Lemma 8). Together with the shell they show that the ε gap is not needed for the round bound. The author did no literature search, and the screen of later citing work was partial, so novelty is not verified.

### 1.3 Summary of contributions

- `T1`: the theorem of §3, the protocol Π_n at optimal resilience (hand proof, §4).
- `C1`: an exact finite census of the finite and arithmetic lemmas on bounded domains, with 48 proposal-layer sanity simulations. It is sanity evidence only (§4.8).

## 2. Setup, Definitions, and Assumptions

- Processes are 0, …, n−1 with n ≥ 3, and t = ⌊(n−1)/2⌋ is known. Rounds are synchronous and lock-step, all processes start in round 1, and channels are reliable and point-to-point.
- A PKI provides unforgeable signatures of κ bits, κ ≥ log n. Every signed statement carries a tag naming its protocol instance, phase and kind, so signatures cannot be replayed elsewhere. The phase index never exceeds n+2 and window indices are below n, so tags have O(log n) bits.
- A **static** adversary corrupts a set F of f ≤ t processes. f is unknown to the protocol. Corrupted processes behave arbitrarily but cannot forge signatures of processes outside F. H = [n] \ F is the set of honest processes, |H| = n − f ≥ (n+1)/2.
- Each process p receives a prediction a_p ∈ {0,1}ⁿ, where a_p[x] = 1 means "x is predicted honest". Let truth(x) = 1 iff x ∈ H. For p ∈ H, let e_p = #{x : a_p[x] ≠ truth(x)} (this includes p's bit about itself), and for any x let m_x = #{p ∈ H : a_p[x] ≠ truth(x)}. Then **B = Σ_{p∈H} e_p = Σ_x m_x ≤ |H|·n ≤ n²**. Bits held by Byzantine processes are not counted.
- Inputs are v_p ∈ {0,1}. **Agreement:** no two honest processes decide differently. **Strong Unanimity:** if every honest process has input v, every honest process that decides, decides v. **Termination:** every honest process decides.
- Round complexity is the round in which the last honest process decides. Bit complexity counts bits sent by honest processes.
- Notation: τ := n − t. Then τ > n/2, τ ≥ t+1 > f, and n − f ≥ τ. Let μ := min{f, B/n}.

## 3. Main Results

<a id="t1"></a>
### Theorem 1 (`T1`): optimal-resilience authenticated Byzantine Agreement with predictions

For every n ≥ 3 let t = ⌊(n−1)/2⌋. The protocol Π_n of §4.1 has the following properties for every f with 0 ≤ f ≤ t, every set F of f Byzantine processes, every Byzantine strategy, every prediction assignment (a_p)_{p∈[n]} (hence every 0 ≤ B ≤ n²) and every binary input assignment.

1. Agreement and Strong Unanimity hold.
2. Every honest process decides by round 10752·(min{f, B/n}+1) and halts at most 7 rounds later.
3. Honest processes send O(n⁵κ) bits in total.

The constant 10752 is universal; it does not depend on n, f or B. The constant and the bit bound are not optimized.

<a id="c1"></a>
### Finite census (`C1`): the finite and arithmetic lemmas pass exact bounded-domain checks

An exact-integer stdlib-only script (`verification/census.py`) checks, over the domains of §4.8, Lemma 2 (exhaustive abstract adversary enumeration, n ∈ {3, 4}), Lemma 3, Lemma 6 (all labelings, n ≤ 9), the inequalities used in Lemmas 7 and 9, the explicit round bound of Theorem 1, and 48 proposal-layer sanity simulations. 26,999,098 cases are checked and all pass. This is sanity evidence on bounded domains. It does not prove Theorem 1.

## 4. Method, Construction, and Evidence

### 4.1 The protocol Π_n

Π_n has three parts: (a) a prediction-independent safety shell (phase king over a three-grade graded consensus, where each process may use a different king in each phase), (b) a round-robin king sequence, which gives the O(f) bound, and (c) a prediction-driven king selection, which gives the O(B/n) bound. Only (c) reads the predictions, and safety never depends on (c). The protocol never uses f, B, H, G or Q*; those appear only in the analysis.

**Graded consensus GC (3 rounds, t < n/2).** Instance I, input w_p.

- **R1.** p sends the signed message ⟨I,1,w_p⟩_p to all.
- **R2.** For every value w for which p received valid R1 signatures on ⟨I,1,w⟩ from at least τ distinct processes, p sends the *echo message* ⟨I,2,w⟩_p to all, attached to τ of those signatures (its *justification*). An echo message for w is **valid** if it carries its signer's signature and τ valid signatures from distinct processes on ⟨I,1,w⟩.
- **R3.** For every signer y and value w, p forwards to all at most one valid echo message signed by y for w: the first one received in R2, with ties broken in a fixed deterministic order. *(Relay cap: a Byzantine y can make many distinct valid echo messages for the same w by attaching different justifications. The cap bounds honest forwarding at 2n messages per process; Lemma 2 needs only one forwarded witness per value.)*

*Output.* Let D_p be the set of valid echo messages p received in R2, W_D(p) the set of their values, and W_E(p) the set of values of all valid echo messages p has received by the end of R3. The *value* is u if W_D(p) = {u}, and otherwise p's input w_p. The *grade* is 1 iff some u satisfies (i) D_p contains echo messages for u from at least τ distinct signers and (ii) W_E(p) = {u}; the value is then u. Otherwise the grade is 0.

**Three-grade GC3 (6 rounds).** Run GC on input v to get (v_a, g_a), then run GC on v_a to get (v_b, g_b). The output value is v_b. The grade is 2 if g_a = g_b = 1, 1 if g_b = 1 and g_a = 0, and 0 if g_b = 0.

**Setup rounds 1–3 (these use predictions).**

- *Round 1 (reports).* p sends a_p to all. Let r_{y→p} be the vector p received from y, treated as all-zero if missing or malformed. Let T_p := {y : a_p[y] = 1}. The *local classification* is c_p(x) = 1 iff #{y ∈ T_p : r_{y→p}[x] = 1} > #{y ∈ T_p : r_{y→p}[x] ≠ 1}.
- *Guesses and windows* (computed from n alone). The guesses are the powers of two k with 32(k+1) ≤ n, in increasing order, and k_max(n) is the largest one (k_max := 0 if n < 64). For guess k let m_k := 8(k+1) and σ_k := n − t − k. Window (k, j), j = 0, …, m_k − 1, has start s_{k,j} := ⌊j·n/m_k⌋. The *proposal* π_p(k,j) is the first id x in the cyclic order s_{k,j}, s_{k,j}+1, … (mod n) with c_p(x) = 1, or ⊥ if there is none.
- *Round 2 (proposals).* For every window w with π_p(w) ≠ ⊥, p sends the signed message ⟨prop, w, π_p(w)⟩_p to all.
- *Round 3 (relay).* For every window w and signer y, p forwards to all the valid signatures of y on ⟨prop, w, ·⟩ received in round 2, at most two with distinct proposed ids (the first two in a fixed order). *(Relay cap: two conflicting signatures already prove equivocation, so a Byzantine signer cannot inflate honest traffic. Lemma 8 needs only the single signature a counting process received.)*
- *Candidate sets.* For a window w and process x, y is *counted for x at p* if (1) p received in round 2 a valid signature of y on ⟨prop, w, x⟩ (any process may have carried it), and (2) by the end of round 3 p has received no valid signature of y on ⟨prop, w, x'⟩ with x' ≠ x. Let sup_p(w, x) be the number of processes counted for x at p, and S_p(w) := {x : sup_p(w, x) ≥ σ_k} for a window w of guess k.

**Phases ℓ = 1, 2, … (7 rounds each; phase ℓ occupies rounds 3+7(ℓ−1)+1 … 3+7ℓ).** Every process keeps a current value, initially its input. In phase ℓ:

1. Run GC3 on the current value, obtaining (v, γ). Set the current value to v.
2. *King round (1 round).* Every process q sends the signed, phase-tagged message ⟨king, ℓ, v_q⟩_q to all, where v_q is its current value.
3. *Receive rule.* If γ = 0 and κ_p(ℓ) = x ≠ ⊥, and p received in this round exactly one value u ∈ {0,1} carried by valid signatures of x on ⟨king, ℓ, u⟩, then p sets its current value to u. Otherwise p keeps its value; this covers no message, a malformed message, an invalid signature, a wrong tag, or signatures of x on both values. If γ ≥ 1, p keeps its value. An honest king signs exactly one king message per phase and sends it to everyone, so if every honest p has κ_p(ℓ) = x ∈ H, every honest p with γ = 0 adopts v_x.
4. If γ = 2 and p has not decided, p decides v. It then runs through the end of phase ℓ+1 and halts.

**King assignment κ_p(ℓ).** In an odd phase ℓ = 2r−1 (round-robin), κ_p(ℓ) is process (r−1) mod n, the same for all p. In an even phase ℓ = 2s (prediction slot s), order the windows by guess (increasing k) and then by j. Each window contributes two consecutive slots: in the first κ_p := min S_p(w), in the second κ_p := max S_p(w), and κ_p := ⊥ if S_p(w) = ∅. After the last slot, κ_p := ⊥.

### 4.2 Safety shell

**Lemma 2 (GC).** If all honest processes run an instance of GC, then (i) if every honest input equals v, every honest process outputs (v, 1), and (ii) if some honest process outputs (u, 1), every honest process outputs value u.

*Proof.* (i) Every honest p receives R1 signatures on v from all n − f ≥ τ honest processes, so p sends an echo message for v, and every honest process receives echo messages for v from at least τ distinct signers in R2. A valid echo message for w ≠ v would need τ signatures on ⟨I,1,w⟩; honest processes sign only v and |F| ≤ t < τ, so none exists. Hence W_D(p) = W_E(p) = {v} and p outputs (v, 1).

(ii) Let honest p output (u, 1). D_p contains echo messages for u from at least τ > f distinct signers, so one is an honest h. Honest h sent its echo message for u to everyone in R2, so u ∈ W_D(p') for every honest p'. Suppose some honest p' held a valid echo message for w ≠ u in D_{p'}. Then p' forwarded in R3 a valid echo message for w (it forwards at least one per (signer, value) pair it holds, and the cap never drops the only such message), so w ∈ W_E(p), contradicting W_E(p) = {u}. Hence W_D(p') = {u} and p' outputs value u. ∎

**Lemma 3 (GC3).** If all honest processes run an instance of GC3, then (G1) if all honest inputs equal v, every honest process outputs (v, 2); (G2) if some honest process outputs (u, 2), every honest process outputs (u, γ) with γ ≥ 1; (G3) if some honest process outputs (u, γ) with γ ≥ 1, every honest process outputs value u.

*Proof.* (G1) Apply Lemma 2(i) twice. (G3) γ ≥ 1 means g_b = 1 with value u; by Lemma 2(ii) for the second GC, every honest v_b equals u. (G2) Let p have g_a = 1 with v_a = w. By Lemma 2(ii) every honest v_a equals w, so the second GC has unanimous input w and by Lemma 2(i) every honest process gets (w, 1) from it. Hence every honest γ ≥ 1, and the value is w = u. ∎

**Lemma 4 (shell).** For any king assignment whatsoever: (a) Strong Unanimity holds; (b) Agreement holds; (c) call phase ℓ *unifying* if some honest h satisfies κ_p(ℓ) = h for every honest p. If ℓ_u is the first unifying phase, every honest process decides by the end of phase ℓ_u + 1.

*Proof.* No honest process halts before the end of phase ℓ_0 + 1, where ℓ_0 is the first phase in which an honest process decides, so all honest processes run every GC3 instance up to phase ℓ_0 + 1.

(a) If all inputs equal v, G1 gives every honest process grade 2 with value v in phase 1, so all decide v.

(b) At phase ℓ_0 some honest p decides u with grade 2. By G2 every honest process has γ ≥ 1 and value u, so no honest process adopts a king value and all hold u. Any honest process deciding in phase ℓ_0 has grade 2, hence value u by G3. In phase ℓ_0 + 1 the GC3 input is unanimous u, so by G1 every honest process outputs (u, 2), keeps u, and every undecided process decides u. No honest process remains undecided after phase ℓ_0 + 1, so no other value is ever decided.

(c) If ℓ_0 ≤ ℓ_u, everyone decides by ℓ_0 + 1 ≤ ℓ_u + 1. Otherwise all honest processes are active in phase ℓ_u. Let v_h be h's value after GC3; h sends it to everyone. Honest processes with γ = 0 adopt v_h. An honest process with γ ≥ 1 holds some u, and by G3 every honest process, h included, holds value u after GC3, so u = v_h. All honest processes therefore hold v_h at the end of phase ℓ_u, and by G1 all get grade 2 in phase ℓ_u + 1 and decide. ∎

**Corollary (O(f) part).** Among processes 0, …, f at least one is honest. It is the king of round-robin phase 2r−1 for some r ≤ f+1, so ℓ_u ≤ 2(f+1) − 1.

### 4.3 Counting and local classification

The following are analysis objects only. β := 4B/|H|. G := {p ∈ H : e_p < |H|/4} (good views). Q* := {x : m_x ≥ |H|/4} (contested processes). A := H \ Q* and Z := F \ Q*.

**Lemma 1 (counting).** |Q*| ≤ β and |H \ G| ≤ β.

*Proof.* Each x ∈ Q* contributes m_x ≥ |H|/4 to B = Σ_x m_x, and each p ∈ H \ G contributes e_p ≥ |H|/4 to B = Σ_p e_p. ∎

**Lemma 5 (local classification).** For every p ∈ G and every x ∉ Q*, c_p(x) = truth(x). Hence every p ∈ G has c_p = 1 on A and c_p = 0 on Z.

*Proof.* Split e_p = e_p^H + e_p^F with e_p^H = #{y ∈ H : a_p[y] = 0} and e_p^F = #{y ∈ F : a_p[y] = 1} = |T_p ∩ F|. Then |T_p ∩ H| = |H| − e_p^H. Byzantine reports in T_p are arbitrary and there are at most e_p^F of them. An honest y ∈ T_p reports a_y, which is wrong about x for at most m_x of them.

- If x ∈ H: votes for 1 are at least |H| − e_p^H − m_x and votes against at most m_x + e_p^F, so (for minus against) ≥ |H| − e_p − 2m_x > |H| − |H|/4 − |H|/2 > 0.
- If x ∈ F: votes for 1 are at most m_x + e_p^F and votes against at least |H| − e_p^H − m_x, so (against minus for) ≥ |H| − e_p − 2m_x > 0. ∎

### 4.4 Windows

Call window (k, j) **good** if the cyclic interval [s_{k,j}, a) contains no element of Q*, where a is the first element of A at or after s_{k,j}. The set A is non-empty wherever we use it, because |A| ≥ |H| − |Q*| > 0.

**Lemma 6 (window counting).** Let n ≥ 1, 1 ≤ m ≤ n, g := ⌊n/m⌋ and s_j := ⌊jn/m⌋. Let Z_n be partitioned into A ≠ ∅, Z and Q. Then the number of bad windows (those with a Q-element in [s_j, a)) is at most (n − |A|)/g + |Q|.

*Proof.* If [s_j, a) contains a Q-element, this interval lies inside a single maximal cyclic run R of non-A positions, and R contains a Q-element. So every bad start lies in a run containing a Q-element. There are at most |Q| such runs, with total length at most n − |A|. Consecutive starts are at least g apart, also across the wrap-around, because n − ⌊(m−1)n/m⌋ ≥ n/m. So a run of length L < n contains at most ⌈L/g⌉ ≤ L/g + 1 starts. Summing over the runs gives the bound. ∎

**Lemma 7 (a good window exists).** Suppose 1 ≤ k, 32(k+1) ≤ n and β ≤ k. Then block k contains a good window, and every p ∈ G proposes the same honest process h ∈ A in that window.

*Proof.* By Lemma 1, |Q*| ≤ k, and n − |A| = |F| + |H ∩ Q*| ≤ t + k. Let m = 8(k+1) ≤ n/4. Then n/m ≥ 4, so g = ⌊n/m⌋ > n/m − 1 ≥ (3/4)(n/m). Since t + k < n/2 + n/32 = 17n/32 and k < m/8, Lemma 6 bounds the number of bad windows by (t+k)/g + k < (4/3)(17/32)·m + m/8 = (17/24 + 3/24)·m < m. So some window (k, j) is good. Let h be the first element of A at or after s_{k,j}. Every id in [s_{k,j}, h) lies in Z, because it contains no A-element (h is first) and no Q*-element (the window is good). By Lemma 5, every p ∈ G has c_p = 0 on [s_{k,j}, h) and c_p(h) = 1, hence π_p(k, j) = h. ∎

### 4.5 Candidate sets

**Lemma 8 (two candidates suffice).** Fix a window w of guess k with 32(k+1) ≤ n, and let U_w := ∪_{p∈H} S_p(w).

- (a) |U_w| ≤ 2.
- (b) If every p ∈ G proposes the same honest h in w and |G| ≥ σ_k, then one of the two slots of w is unifying, with king h.

*Proof.* (a) Let Sup_w(x) := {y : y is counted for x at some honest p}. The sets Sup_w(x) are pairwise disjoint. Suppose y is counted for x at honest p and for x' ≠ x at honest p'. Then p received y's signature on ⟨prop, w, x⟩ in round 2, and since y is counted at p, p received no other signature of y for w in round 2, so the relay cap does not drop it and p forwarded it in round 3. Hence p' holds conflicting signatures of y by the end of round 3, and y is not counted at p', a contradiction. Therefore Σ_x |Sup_w(x)| ≤ n. Each x ∈ U_w has |Sup_w(x)| ≥ σ_k, and 3σ_k = 3(n − t − k) ≥ 3((n+1)/2 − n/32 + 1) > n. So |U_w| ≤ 2.

(b) Every y ∈ G is honest. It sends its signed proposal h to everyone in round 2 and never signs another proposal for w, so y is counted for h at every honest p. Hence sup_p(w, h) ≥ |G| ≥ σ_k and h ∈ S_p(w) ⊆ U_w for every honest p. By (a), either U_w = {h} or U_w = {h, x} for a single x. If U_w = {h}, every S_p(w) = {h} and both slots have king h. If U_w = {h, x}, every S_p(w) is {h} or {h, x}; if h < x the first slot (min) has king h for everyone, otherwise the second slot (max) does. ∎

**Corollary (O(B/n) part).** Suppose n ≥ 64 and β ≤ k_max(n). Let K be the least power of two with K ≥ max(β, 1). Then K ≤ k_max and |H \ G| ≤ β ≤ K (Lemma 1), so |G| ≥ (n − f) − K ≥ σ_K. By Lemmas 7 and 8 some slot of block K is unifying (Lemma 7 is applied with k = K, which is valid because β ≤ K). Its slot index is at most end(K) := Σ_{k=1,2,4,…,K} 16(k+1) = 32K + 16·log₂K ≤ 48K ≤ 96·max(β, 1). So ℓ_u ≤ 2·end(K).

**Stress test (inverted process, f = t).** Take n ≥ 64, f = t, n = 2t+1, and one honest q0 whose prediction is fully inverted (B = n − 1). The Byzantine processes act toward q0 as an honest camp that calls H \ {q0} faulty. Then m_x = 1 for every x, and since t ≥ 4 (so |H| > 4) we have m_x < |H|/4, so Q* = ∅. Moreover G = H \ {q0} with |G| = t = σ_1. Because Q* = ∅, Lemma 5 gives c_p = truth on all of [n] for every p ∈ G, so for every window (1, j) all p ∈ G propose the first honest id at or after s_{1,j}, the same h for all of G. By Lemma 8(b), slot 1 or slot 2 of block 1 is unifying, that is phase 2 or phase 4, and every honest process decides by phase 5 whatever the adversary does. The process q0 cannot tell the camps apart, but it does not need to: it uses min S and then max S while G uses h in both. This is a constant number of rounds. For n < 64 the fallback bound f + 1 ≤ 32 is already constant (Lemma 9). The prediction-dependent quorum object does not exist: GC never uses predictions, and the candidate threshold σ_k > n/3 is not a majority.

### 4.6 Round bound

**Lemma 9.** Let μ := min{f, B/n}. Then ℓ_u ≤ 192·(min{f, β}+1), and every honest process decides by round 10752·(μ+1).

*Proof.* Let M := min{f+1, P*}, where P* is the index of the first unifying prediction slot (P* = ∞ if none). By the two corollaries, ℓ_u ≤ 2M.

- *Case n ≥ 64 and β ≤ k_max.* P* ≤ 96·max(β, 1) ≤ 96(β+1), so M ≤ min{f+1, 96(β+1)} ≤ 96(min{f, β}+1).
- *Case n < 64.* f + 1 ≤ t + 1 ≤ 32.
- *Case n ≥ 64 and β > k_max ≥ 1.* By maximality of k_max, 32(2k_max + 1) > n, so n < 64k_max + 32 < 64β + 32 and f + 1 ≤ (n+1)/2 < 32β + 16.5.

In the last two cases M ≤ f + 1 ≤ min{f+1, 32(β+1)} ≤ 32(min{f, β}+1). So in all cases ℓ_u ≤ 192(min{f, β}+1). By Lemma 4(c) every honest process decides by the end of phase ℓ_u + 1, which is round 3 + 7(ℓ_u + 1) ≤ 10 + 1344(min{f, β}+1).

Finally β = 4B/|H| ≤ 8B/(n+1) ≤ 8B/n, so min{f, β} ≤ min{f, 8B/n} ≤ 8μ, and the round bound becomes 10 + 1344(8μ + 1) = 10752μ + 1354 ≤ 10752(μ+1). ∎

### 4.7 Proof of Theorem 1

Agreement and Strong Unanimity follow from Lemma 4(a,b); these hold for any kings, hence for any predictions. Termination and the round bound follow from Lemma 4(c), the two corollaries and Lemma 9. A process halts at the end of the phase after it decides, at most 7 rounds later.

*Bits.* The O(f) corollary gives ℓ_u ≤ 2t+1, so at most ℓ_u + 2 ≤ 2t + 3 ≤ n + 2 phases are executed.

- A GC instance costs O(n²κ) bits in R1. In R2 each process sends at most two echo messages with τ signatures each to n processes, O(n³κ) in total. In R3, by the relay cap, each honest process forwards at most 2n such messages (one per signer and value) to n processes; each carries τ+1 signatures, so R3 costs O(n⁴κ) bits in total, whatever the Byzantine processes send.
- A phase therefore costs O(n⁴κ) bits and all phases together cost O(n⁵κ).
- Setup: round 1 costs n³ bits. Round 2 costs n² messages with at most Σ_k m_k ≤ n entries of O(κ) bits, O(n³κ). Round 3, by the relay cap, costs at most 2 signatures per (window, signer, receiver) and process: O(n) windows × n signers × 2 × n receivers × O(κ) per process, O(n⁴κ) in total.

The total is O(n⁵κ). ∎

### 4.8 Finite census and domain coverage (`C1`)

`verification/census.py` is deterministic, uses only the Python standard library and exact integers, and exits 0 iff all checks hold (about 18 s). It checks the following; the first three columns are the checked domain and the last says what is *not* covered.

| Group | Lemma | Checked domain | What the domain does not cover |
| :--- | :--- | :--- | :--- |
| GC | Lemma 2 | all adversary choices in an abstract message model (R1 vote counts per receiver, valid echo sends per receiver, R3 forwards), n ∈ {3, 4}, all f ≤ t, binary inputs | general n (proof in §4.2); the abstract model is not the full signature protocol |
| GC3 | Lemma 3 | all output profiles allowed by the GC interface, 3 honest processes, binary | general n (proof in §4.2) |
| WIN | Lemma 6 | all labelings of Z_n into {A, Z, Q}, n ≤ 9, all m ≤ n | n > 9 (proof in §4.4) |
| ADM | Lemma 7, 8(a) arithmetic | inequalities (t+k)/g + k < m and 3σ_k > n for n ∈ [64, 5000], 1 ≤ k ≤ n/32 − 1 | n > 5000 (symbolic proof in §4.4, §4.5); the combinatorial conclusion of Lemma 7 is not enumerated |
| FALL | Lemma 9 | t + 1 ≤ 32(k_max + 1) and end(K) ≤ 48K, n ∈ [3, 5000] | n > 5000 (symbolic proof in §4.6) |
| END | Theorem 1, item 2 | the exact schedule bound against 10752(μ+1): all n ≤ 80, all f ≤ t, all B ≤ n² (exhaustive); n ∈ [81, 3000], all f ≤ t, at every breakpoint of the piecewise-constant bound | n > 3000 (symbolic proof in §4.6); the schedule bound is the arithmetic form of Lemmas 4(c) and 9, not a protocol execution |
| SIM | Lemmas 5, 7, 8 | king-selection layer at f = t, n ∈ {65, 129}: 3 profiles × 6 Byzantine proposal strategies at n = 65 and 5 profiles × 6 at n = 129 (48 runs). The profiles are two camps with an inverted process, a contested process in front plus an inverted process, spread small errors, and two profiles inside the guaranteed regime β ≤ k_max. The strategies are silent, mimic q0, Byzantine candidate, second honest candidate, split and equivocate. In every run |U_w| ≤ 2 and a unifying slot appears at slot 1 or 2 | sanity only. The simulation omits selective round-3 disclosures and is not a proof. |

**Domain-coverage argument.** The census is evidence for finite, arithmetic parts of the proof and nothing more. Each census group covers a statement about finitely many small parameters or a closed-form inequality, and in every case where the census domain is bounded, the written proof of the same statement for all parameters is in §4.2–§4.6. In detail: Lemma 2 is exhaustively enumerated only for n ∈ {3, 4}, and Lemma 6 only for n ≤ 9; the arithmetic inequalities of Lemmas 7, 8 and 9 are checked up to n = 5000 (and the full round bound up to n = 3000 at all breakpoints), while §4.4–§4.6 prove them symbolically for all n. The conclusion of Lemma 7 (that every p ∈ G proposes the same honest process), the common-king property of Lemma 8(b) beyond the sampled adversaries, and the full protocol with signatures, relaying and arbitrary Byzantine behavior are covered only by the written proof. The checker therefore cannot refute Theorem 1 except through an arithmetic slip, and its success does not establish it.

## 5. Limitations and Open Questions

- **Static adversary, binary inputs.** Only a static adversary and binary inputs are claimed. Adaptivity: every argument uses only that processes never corrupted send identical signed messages to all and never sign conflicting statements, that at most t processes are corrupted overall, and unforgeability, with B defined over the never-corrupted set. We therefore expect the theorem against an adaptive adversary without after-the-fact message removal, but we claim and audit only the static case. Multi-valued inputs: Lemmas 2–4 use binary values only in the bit count, so multi-valued Strong Unanimity should follow with polynomial bits when the value domain is polynomial. We have not written that out.
- **Communication.** The O(n⁵κ) bit complexity is far above the O(n²κ) achieved at fixed slack t < (1/2 − ε)n. Communication efficiency at optimal resilience is open. The constant 10752 and the bit bound are not optimized.
- **Proof status.** The proof is by hand and not machine-checked. The census checks only finite and arithmetic lemmas (§4.8). The proposal-layer simulation omits selective round-3 disclosures.
- **Errata found in internal checking.** An internal automated check found a strictness slip (8B/(n+1) < 8B/n fails at B = 0; the proof uses ≤, which suffices). It also found that the stress-test assertions need the two-slot argument of Lemma 8 and the existence of block 1, which requires n ≥ 64. Both are fixed in this version.
- **Novelty.** The shell components are classical. The author did no literature search, and the screen of later citing work was partial, so priority and novelty are not verified.
- **Failed mechanisms (not part of the theorem).** Two earlier designs are refuted. (M1) Prediction-filtered Dolev–Strong interactive consistency fails at O(1) rounds, because a single honest process that trusts one Byzantine signer is handed a chain of Byzantine signatures at the last round that nobody else sees (this is the Dolev–Strong last-round problem), and a fully inverted process rejects all honest chains. (M2) Locally weighted classification with a rank-based common king fails: one contested process with the smallest id, classified honest by half of the good-view processes and faulty by the other half, shifts every later rank by one between the two halves. The repair is Theorem 1: evenly spaced id-windows, a support-filtered candidate set tried in both id orders, and all safety moved into the prediction-independent shell. A majority-support variant fails at f = t, which is why both candidates are tried.
- **Open.** Is O(n²κ) bits (or O(n³κ)) achievable at t = ⌊(n−1)/2⌋ with the same round bound? Does a matching lower bound hold in the constant?

## 6. Provenance, Verification Summary, and References

### 6.1 Provenance and review

The protocol, the proofs and the checker were produced by an automated research workflow and are published by Exoweight Discoveries. Two blind re-derivations of the proof by automated referees from different model families found no blocking defects; they raised the two errata of §5, which are fixed. These are internal automated checks. **No human, peer or external review has taken place.** The related literature was not searched by the authors, and the citing-work screen was partial.

### 6.2 Verification summary

| Claim ID | Method | Command / Reference | Outcome |
| :--- | :--- | :--- | :--- |
| `T1` | Analytical proof (hand-written) | §4 of this paper | Manual review; not machine-checked |
| `C1` | Exact computation | `python3 verification/census.py` (via `python3 tools/verify.py authenticated-ba-predictions-optimal-resilience`) | Exit 0; prints the line `CHECKS {…}` with all ten checks true and a summary line with `"cases_checked": 26999098` and `"endpoint_holds": true` |

### 6.3 References

1. Ben-David et al., *Byzantine Agreement with Predictions*, PODC 2025, arXiv:2505.01793.
2. Dufay, Dzulfikar, Gilbert, *Predictions Can Only Help! Communication Efficient Byzantine Agreement with Predictions*, arXiv:2605.12935.
3. *Resilient Byzantine Agreement with Predictions*, arXiv:2605.19452.
4. *Decoupling Faults from Uncertainty: Message-Efficient Byzantine Agreement with Local Predictions*, arXiv:2611.31202.
5. Prior work on the unauthenticated t < n/3 setting, arXiv:2611.11370 (cited by identifier only).
