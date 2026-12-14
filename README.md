# A five-sixths exponent bound for odd perfect numbers

Every odd perfect number N with k distinct prime factors satisfies N^6 < 2^(5 * 4^k). This lowers the exponent coefficient from 7/8 in Taylor’s bound to 5/6.

This is a necessary size bound in terms of the number of distinct prime divisors. It does not decide whether odd perfect numbers exist.

## Comparison and proof

Writing $k=\omega(N)$, the conclusion is $N<2^{(5/6)4^k}$. It saves $4^k/24$ in the base-two logarithm of the [7/8 bound of Bradley Arthur Taylor](https://zenodo.org/records/24949094). Both bounds have the same double-exponential scale.

The crossing argument reduces the terminal block to two distinct prime powers. PairBase encodes the arithmetic of a putative violation. Narrow uses simultaneous divisibility and a size estimate, while Wide uses a congruence below the modulus. Split and Link handle factor allocation and the product of increments. Assemble supplies the local estimate demanded by Reduction, then closes the global recursion. Solution identifies the internal divisor sum and prime count with Mathlib's Nat.Perfect and Nat.primeFactors.card. Taking sixth powers keeps the target in natural numbers.

## Upstream code

[Bradley Arthur Taylor’s source](https://github.com/batchatco/opn-dickson-nielsen/tree/763fd5e2d5e04290d50d785d6fc3dbeeb57efa22/lean) supplies Foundation and PhaseAmplification. Crossing extracts the initial part of DicksonNielsen with a compatibility change. Reduction adapts its terminal case split. We added module headers and exports. Historical compiler versions in upstream comments refer to that work. The 7/8 theorem is not assumed. Taylor’s code retains its [MIT notice](TAYLOR-LICENSE). No endorsement is implied.

## Check the statement and proof

Read [Challenge.lean](Challenge.lean) for the exact target and [Solution.lean](Solution.lean) for the proof. Only the isolated challenge uses a placeholder. The compared theorem is Nat.Perfect.odd_five_sixths. On Linux with the pinned Lean release, Lake and bubblewrap available, run

    lake exe cache get
    lake build
    lake comparator --config comparator.json

## Credit

Haowen Deng initiated and maintains this project. GPT-6.3 Astra produced the original project proof using Taylor’s work as detailed in the README. Codex assisted with migration, documentation and checking. Original contributions are licensed under [Apache-2.0](LICENSE). No independent peer review or claim of priority.
