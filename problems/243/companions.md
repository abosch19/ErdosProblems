# A second rational sum

[Problem 243](README.md) · [Español](companions.es.md) · [Formal result](lean/Erdos243/Companion.lean)

**Equivalent criterion verified in Lean.** The existence statement about the weights remains open in general.

Under the original assumptions, let $P_n=\prod_{j<n}a_j$ with $P_0=1$ and let $x_n=\sum_{i\ge n}1/a_i$.

## Theorem

The Sylvester recurrence holds eventually **if and only if** there are integers $b_n$, nonzero infinitely often, and a constant $K\in\mathbb N$ such that

$$
P_n|b_n|\le K a_n^2\quad\text{eventually},
\qquad
\sum_{n\ge 0} b_n x_{n+1}\in\mathbb Q.
$$

The size bound ensures absolute convergence. The infinite support condition is essential because every $x_n$ is rational.

## Proof

Write $\sum 1/a_i=p/q$ with $q>0$. Put $D_n=qP_n$, $C_n=D_nx_n$ and $h_n=C_{n+1}-C_n$. The [integral tail construction](lean/Erdos243/Tails.lean) and [recurrences](lean/Erdos243/State.lean) give positive integers $C_n$, with $C_{n+1}/C_n\to1$ and

$$
h_{n+1}\equiv a_n^2h_n\pmod{C_{n+1}}.
$$

**1. Tail estimate.** Eventually $x_{n+1}\le 2/a_{n+1}\le 4/a_n^2$, hence $P_n|b_n x_{n+1}|\le 4K$. For every sufficiently large $n$ and all $j\ge0$ we have $P_{n+j}\ge 2^j P_n$. A geometric comparison proves [absolute convergence and the bound](lean/Erdos243/Weighted.lean)

$$
P_n\left|\sum_{i\ge n} b_i x_{i+1}\right|\le 8K.
$$

**2. A linear congruence.** If the second sum equals $u/v$ with $v>0$, set

$$
z_n=vD_n\sum_{i\ge n} b_i x_{i+1}.
$$

Then $z_0=qu$ and $z_{n+1}=a_n z_n-vb_nC_{n+1}$. These are bounded integers, nonzero infinitely often since otherwise the weights would eventually vanish.

**3. A vanishing determinant.** Squaring the linear congruence for $z$ and combining it with the jump congruence gives

$$
C_{n+1}\mid z_n^2 h_{n+1}-z_{n+1}^2 h_n.
$$

The right side is $o(C_{n+1})$ since $z$ is bounded and $h_n=o(C_n)$. It is therefore eventually zero. If the recurrence fails, all sufficiently late jumps are nonzero. Choose a late $i$ with $z_i\ne0$. Dividing by $h_nh_{n+1}$ and iterating gives $z_i^2h_n=z_n^2h_i$ for $n\ge i$. The jumps would be bounded, contradicting the [forbidden-block argument](README.md). See the [formal residue lemma](lean/Erdos243/Residues.lean).

**4. Converse.** Under eventual recurrence, $P_n/(a_n-1)$ is eventually constant. Choose $b_n=a_n-1$. These weights satisfy the size bound. The identity $1/a_n=1/(a_n-1)-1/(a_{n+1}-1)$ on the recurrent tail gives $x_{n+1}=1/(a_{n+1}-1)$. Thus $b_nx_{n+1}=1/a_n$ eventually. The difference between the two sums is rational. The [Lean proof](lean/Erdos243/Companion.lean) obtains the same identity through eventual constancy of $C_n$.

## Scope

It remains to show that some admissible weights give a rational sum for an arbitrary sequence satisfying the hypotheses. The choice $b_n=a_n-1$ already requires a bound on $P_n/a_n$ to meet the size condition. See the [background references](README.md) for the integral tails and forbidden blocks.
