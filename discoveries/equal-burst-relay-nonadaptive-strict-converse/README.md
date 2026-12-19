# A strict rate ceiling for non-adaptive equal-burst relay streaming

A relay that can adapt its transmitted packets to the first hop's erasures can approach the rate $(T-b)/T$ in the equal-burst setting. This result gives an explicit positive gap below that benchmark whenever the relay's transmitted sequence must be independent of the first hop's erasures and the delay $T$ leaves a nonzero remainder on division by $b$.

## Result

Every zero-error fixed-rate non-adaptive three-node streaming code in the equal-burst sliding-window model with integers $b≥2$, $p≥1$, $0<q<b$, and $T=(p+1)b+q$ satisfies $R≤bp(p+1)/(b(p+1)^2-q)$. The gap to $(T-b)/T$ is $q(b-q)/(T[b(p+1)^2-q])>0$, uniformly over packet sizes.

The numerical bound was previously known for ordinary coordinate forwarding. The argument extends it to arbitrary erasure-independent relay outputs. It permits nonlinear encoders, varying operations over time, and relay state that depends on what the relay receives, provided the emitted packets satisfy the output-independence condition.

## Proof idea

Causality and output independence imply that the relay's first $b$ transmitted packets are constant. After shifting away that constant prefix, the source and relay transmission streams are functions of source packets on a common clock. Decoding deadlines give both streams a bounded entropy deficit relative to the source. The proof compares several single-burst erasure patterns, all evaluated on the same source distribution. For each pattern, the prefix and suffix surrounding the erased block determine a common target. A conditional data-processing inequality bounds how much the block can contribute to knowledge of that target. The inequalities telescope over burst positions. Averaging over shifted time origins removes the remaining boundary terms and gives the claimed ceiling.

## Scope and Limitations

The exact non-adaptive capacity and tightness of this ceiling remain open. The theorem concerns equal bursts and zero-error recovery in the specified sliding-window model. The full argument is in [the paper](paper.md). Its entropy step is analytical, and the accompanying computation covers a polynomial identity and supporting finite checks. The size of the gap can vary with the delay and burst length, but for each admissible pair the bound is uniform over packet dimensions. The case of divisible delay is outside the strict-gap statement.

## Verification

The [verification instructions](verification/README.md) give the replay command and explain which checks it executes. Two internal automated reviews examined the written proof. The underlying prior-art check had a bounded forward-citation scope.
