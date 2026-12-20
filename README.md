# Erdős Problems

**English** · [Español](README.es.md)

Research notes and proofs about Erdős problems. Each problem has a short public summary, a precise statement of what remains open and instructions for reproducing the checks.

| Problem | Progress | Read | Verify |
| --- | --- | --- | --- |
| [#243 · Rational sums of reciprocals](problems/243/README.md) | Open · five equivalent criteria proved in Lean | [2-page PDF](problems/243/output/pdf/brief.pdf) · [Spanish notes](problems/243/notes/README.md) | [Lean](problems/243/lean/README.md) · [Finite checks](problems/243/checks/README.md) |

## What has been proved?

For problem 243, let $W_n=(\prod_{j<n}a_j)/a_n$. Under Erdős's hypotheses, eventual Sylvester recurrence is **equivalent** to an eventual upper bound on $W_{n+1}-W_n$. The proof allows arbitrary decreases. The missing step is to deduce this upper bound from the hypotheses alone.

A [second verified criterion](problems/243/companions.md) characterizes the recurrence by the existence of integer weights that give a rational sum of reciprocal tails. That existence statement is also open in general.

For a concrete test, the [classification of floor weights](problems/243/floor.md) gives a single explicit sum. If $x_n=\sum_{i\ge n}1/a_i$, the recurrence holds exactly when $\sum_n\lfloor a_n/2\rfloor x_{n+1}$ is rational.

The [record criterion](problems/243/records.md) works with the reduced numerators of the tails. In particular, rises by at most two on steps that set new records suffice, even with arbitrary drops and recoveries below the record.

The [rank bound](problems/243/rank.md) allows several weight columns. For example, two independent columns with rational sums and eventual bounds $|b_{n1}|/a_n\le W_n^{-0.7}$ and $|b_{n2}|/a_n\le W_n^{-0.4}$ suffice.

A separate [linear independence result](problems/243/ceiling.md) holds under the original hypotheses alone. For any positive rational $\gamma$, take $B_n=\lceil(a_n+1)/W_n^\gamma\rceil$. The sums of $B_n x_{n+1}$ over any partition into infinite sets are linearly independent over $\mathbb Q$ together with $1$.

[A sum of one suffices](problems/243/normalization.md). Lean verifies the reduction to any prescribed positive rational sum and any admissible finite prefix.

A [finite construction](problems/243/notes/erdos-243-patrones.md) shows that the reduced numerators can follow arbitrary finite patterns of nonzero jumps up to a common square factor. [Lean verifies the modular criterion](problems/243/lean/Erdos243/Realization.lean). The prime distribution argument is on paper.

[Read the proof outline](problems/243/README.md) · [Inspect the formal statement](problems/243/lean/Erdos243/Observable.lean) · [Original question](https://erdosproblemaday.com/problem/243)

## Reproduce the results

Run from the root with Python 3.11+ and, for the formal proofs, [Lean via elan](problems/243/lean/README.md).

```sh
python3 scripts/check.py
./problems/243/lean/verify.sh
```

The first command checks local links and reproduces the finite calculations. The second builds the Lean library, compares axiom dependencies and replays the proofs. The [research notes](problems/243/notes/README.md) are drafts that still need independent review.

## About this project

OpenAI Codex prepared the notes, code and formalization. The organization takes inspiration from [dotcsv/ErdosProblems](https://github.com/dotcsv/ErdosProblems). This is an independent project. The references for each result are listed in the corresponding problem folder. No claim of priority or external review is made.

Corrections are welcome. Please identify the file, the statement or line in question and, when possible, a counterexample or a reproducible check.
