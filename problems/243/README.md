# Erdős 243 · Rational sums of reciprocals

[Index](../../README.md) · **English** · [Español](README.es.md) · [Two-page PDF](output/pdf/brief.pdf)

**Open problem.** Lean verifies a necessary and sufficient condition in terms of upward increments. Deriving that condition in general remains open.

## Question

Let $(a_n)_{n\ge 0}$ be a strictly increasing sequence of positive integers with

$$
\lim_{n\to\infty}\frac{a_{n+1}}{a_n^2}=1,
\qquad \sum_{n\ge 0}\frac{1}{a_n}\in\mathbb Q.
$$

Must there be an $N$ such that $a_{n+1}=a_n^2-a_n+1$ for every $n\ge N$? [Original question](https://erdosproblemaday.com/problem/243) · [Progress report](https://erdosproblemaday.com/report/243).

The signed version permits a finite prefix of negative terms. [Lean proves the equivalence](lean/Erdos243/Catalogue.lean) between nonzero signed integers, positive integers and the summability-in-$\mathbb Q$ formulation of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/243.lean).

## Reduction to a sum of one

The [normalization argument](normalization.md) permits any fixed positive rational total and any admissible finite prefix of denominators. Only finitely many terms change. [Lean](lean/Erdos243/Normalization.lean) also proves an equivalent statement in terms of congruences with both initial values fixed to one.

## The verified criterion

Write $P_n=\prod_{j<n}a_j$, with $P_0=1$, and $W_n=P_n/a_n$. Under the hypotheses above,

$$
\begin{aligned}
&\exists N\ \forall n\ge N,\quad a_{n+1}=a_n^2-a_n+1\\
&\qquad\Longleftrightarrow\qquad
\exists B\in\mathbb R\ \exists M\ \forall n\ge M,\quad W_{n+1}-W_n\le B.
\end{aligned}
$$

Only upward differences are bounded. The proof allows arbitrary drops. See [`sylvester_iff_bounded_rises`](lean/Erdos243/Observable.lean).

### Proof outline

1. **Integral tails.** Write the sum as $p/q$ with $q>0$. Put $D_n=qP_n$ and $C_n=D_n\sum_{j\ge n}1/a_j$. Subtracting the prefix proves that $C_n$ is a positive integer. Then $D_{n+1}=a_nD_n$, $C_{n+1}=a_nC_n-D_n$ and $C_{n+1}/C_n\to1$. The last assertion follows because each tail is asymptotic to its first term. [Lean proof](lean/Erdos243/Tails.lean).
2. **Transfer of the bound.** The exact identity $C_n=qW_n+C_{n+1}/a_n$ has an eventually decreasing last term, since eventually $C_{n+2}<2C_{n+1}$ and $a_{n+1}\ge 2a_n$. A bound on the rises of $W$ therefore bounds the rises of $C$ by an integer $H\ge 1$.
3. **Escape.** A sufficiently late zero difference forces the next difference to vanish by divisibility by $C_{n+1}$ and a strict size bound. Two consecutive zero differences give the recurrence. If it fails, eventually the differences are nonzero integers of size $o(C_n)$, forcing $C_n\to\infty$. [Lean proof](lean/Erdos243/State.lean).
4. **A forbidden block.** Every common divisor of $C_n,D_n$ persists and divides some later positive rise. Thus it is $\le H$. After a largest such divisor $G$ is attained, the multipliers $a_i$ are pairwise coprime. A divisor $d$ shared by two would make $dG$ common to both states after the second. Choose $H$ later multipliers greater than $H$. Once they divide $D_m$, the Chinese remainder theorem produces a block of $H$ consecutive integers above $C_m$, each divisible by a chosen multiplier. No later numerator can land there, since that would produce a common divisor greater than $H$. Crossing requires a rise of at least $H+1$, a contradiction. [Lean proof](lean/Erdos243/Crossings.lean).
5. **Converse.** The recurrence gives $a_{n+1}-1=a_n(a_n-1)$. Thus $P_n/(a_n-1)$ is eventually constant, bounding $W_n$ and its upward differences.

### The missing step

The limit gives $W_{n+1}/W_n=a_n^2/a_{n+1}\to1$. This controls **relative change**. We need an upper bound on **absolute increases**. The auxiliary sequence $w_n=(n+1)^2$ illustrates why a ratio limit alone cannot suffice. It lacks the arithmetic structure required for an Erdős counterexample. The [original assertion](lean/Erdos243/Tails.lean) is defined as `Conjecture`. The [equivalence theorem](lean/Erdos243/Observable.lean) isolates exactly the estimate that remains to be proved.

## Another equivalence proved in Lean

Let $x_n=\sum_{i\ge n}1/a_i$. The recurrence is also equivalent to the existence of integer weights $b_n$, nonzero infinitely often, with $P_n|b_n|\le K a_n^2$ eventually and $\sum b_nx_{n+1}$ rational. A determinant divisible by $C_{n+1}$ eventually has absolute value smaller than that integer. [Step-by-step proof](companions.md) · [Lean source](lean/Erdos243/Companion.lean).

## An explicit test

The [complete classification of sums with floor weights](floor.md) yields a third equivalence. The sum $\sum_n\lfloor a_n/2\rfloor x_{n+1}$ is rational if and only if the recurrence holds. The sum $\sum_n a_n x_{n+1}$ is always irrational. [Formal theorems](lean/Erdos243/FloorWeights.lean).

## Records of the reduced numerators

Let $p_n$ be the numerator of $x_n$ in lowest terms and $R_n$ its running maximum. Put

$$
 E_2(N)=\sum_{n<N}\min\bigl\{R_{n+1}-R_n,(p_{n+1}-p_n-2)_+\bigr\}.
$$

The recurrence is equivalent to $E_2(N)=O(\sqrt{R_N})$. Only rises setting new records count. Arbitrarily large drops and recoveries below the previous record contribute zero. [Proof of the criterion](records.md) · [Lean](lean/Erdos243/Two.lean) · [Further restrictions for jumps up to four](notes/erdos-243-cuatro.md).

## Several rational sums

For each fixed $r\ge1$, the recurrence is equivalent to the existence of $r$ integer weight columns independent on every tail, with rational sums and $|b_{nj}|/a_n\le f_j(W_n)$ eventually for nonincreasing functions such that $x\prod_j f_j(x)\to0$. The proof allows arbitrary gaps between independent rows. [Rank inequality and application](rank.md) · [Lean](lean/Erdos243/RankWeights.lean).

## Independence under the original hypotheses alone

Take $B_n=\lceil(a_n+1)/W_n^\gamma\rceil$ with $\gamma>0$ rational and bounded integers $c_n$. Then $\sum c_n B_n x_{n+1}$ is rational if and only if $c_n=0$ eventually. It follows that all parts of any partition into infinite sets give linearly independent sums together with $1$. [Proof](ceiling.md) · [Lean](lean/Erdos243/Partitions.lean) · [Algebraic extension on paper](notes/erdos-243-techos.md).

## Inverting the tails

A [draft in Spanish](notes/erdos-243-grados.md) considers $a_n^2/a_{n+1}=1+\lambda/n+o(1/n)$ for $\lambda\ge1$. If the sum were rational, almost all inverse columns on certain intervals would require growing algebraic degree for a real solution. Whether the modular solutions from one infinite orbit rule out these high degrees under this rate assumption remains open. [Lean](lean/Erdos243/Inverse.lean) verifies the modular identity and a growth bound for affine branches. The algebraic geometry argument is on paper.

## What finite congruences allow

A [paper construction in Spanish](notes/erdos-243-patrones.md) realizes any finite list of nonzero signed integer jumps, multiplied by one common square, between prime reduced numerators. One can prescribe the positive rational sum and place the block arbitrarily late. Each sequence constructed is eventually Sylvester. [Lean](lean/Erdos243/Realization.lean) proves the realization criterion for repeated heights and the version that requires one fixed initial denominator for every finite horizon.

The inverse columns in a finite block can have [maximal algebraic degree](lean/Erdos243/Degree.lean). Even a [column with a solution modulo every positive integer](notes/erdos-243-local.md) can have no rational solution. [Lean checks this example](lean/Erdos243/LocalColumn.lean).

## When do two tails coincide?

The [separation note](notes/erdos-243-separacion.md) shows that for two sequences satisfying the hypotheses, $|a_n-b_m|\le\exp(\theta\min(n,m))$ at sufficiently large indices forces identical tails starting at those positions, for any fixed $0<\theta<(\log 2)/12800$. It treats linear relations as well and gives a criterion for identifying the preceding denominator. [Lean checks the final arithmetic argument](lean/Erdos243/Separation.lean). The hyperelliptic bound and the asymptotic argument are used on paper.

## How to review

| Material | Scope |
| --- | --- |
| [Lean project and commands](lean/README.md) | Hypotheses, integral tails, congruences and the criterion |
| [Axioms](checks/axioms.txt) · [Checker report](checks/lean-report.json) | Local audit of selected theorems |
| [Index of research notes](notes/README.md) | Spanish drafts awaiting independent review |
| [Python checks](checks/README.md) | Finite checks of identities and examples |

## Background and scope

The integral tails are related to [Koizumi, Theorem 16](https://arxiv.org/abs/2504.05933). The bounded-rise and forbidden-block argument draws on [Cook, §7](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf). See also [Bado](https://www.researchgate.net/publication/413940355_Prime-Support_Rigidity_and_Primitive_Pseudo-Greedy_Dynamics_Partial_Progress_on_Erdos_Problem_243) and [DotCSV's notes](https://github.com/dotcsv/ErdosProblems/tree/main/problems/243) for related criteria and credits. OpenAI Codex prepared the formalization and drafts. No claim of priority is made.

### What DotCSV published

[DotCSV's index](https://github.com/dotcsv/ErdosProblems/blob/main/problems/243/README.md) lists three EPAD submissions. Here $r_n=a_n^2/a_{n+1}$. Each verdict refers to the EPAD review of that submission on 18 December 2026.

| Submission | Scope of the claim | EPAD verdict |
| --- | --- | --- |
| [Regular rates](https://erdosproblemaday.com/submission/gjq7zh) | If $r_n=1+\lambda/n+o(n^{-\lambda})$ for fixed $\lambda>1$, the sum is irrational. DotCSV credits a [14 December antecedent](https://github.com/techno-optimist/erdos-frontier-atlas/tree/main/experiments/codex-243-tails-20261214). | VERIFIED |
| [Quadratic profiles](https://erdosproblemaday.com/submission/tfx7sg) | Runs of agreement of $C_n$ with a fixed quadratic polynomial and additional criteria on second differences. | PARTIAL |
| [One-sided bound](https://erdosproblemaday.com/submission/vn8hxe) | Recurrence under the eventual bound $r_n\le 1+1/n+c/(n\log n)$ for $c<5/3$. | UNVERIFIED |

These verdicts refer to the linked submissions. This project's [classification of ceiling weights](ceiling.md) and [rank inequality](rank.md) concern auxiliary sums. The Lean checks are local. None of these results by itself settles the general conjecture.

## Regenerate the briefs

[One Python file](build_brief.py) produces both PDFs. From this folder, in a Python 3.12 virtual environment, run the following commands. These dependencies are optional for reading and checking the results.

~~~sh
python -m pip install -r requirements-pdf.txt
python build_brief.py
~~~
