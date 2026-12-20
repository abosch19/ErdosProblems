# Linear independence with ceiling weights

[Problem 243](README.md) · [Español](ceiling.es.md) · [Lean statement](lean/Erdos243/Partitions.lean)

Assume only the [hypotheses of problem 243](README.md). For a positive rational $\gamma$ define
$$
 x_n=\sum_{i\ge n}\frac1{a_i},\quad
 W_n=\frac{\prod_{i<n}a_i}{a_n},\quad
 B_n=\left\lceil\frac{a_n+1}{W_n^\gamma}\right\rceil.
$$

**Theorem.** For any bounded integer sequence $c_n$, the series $\sum_n c_n B_n x_{n+1}$ converges absolutely and
$$
 \boxed{\quad\sum_n c_n B_n x_{n+1}\in\mathbb Q
       \quad\Longleftrightarrow\quad c_n=0\text{ eventually}.\quad}
$$

Consequently, if the indices are partitioned into infinite sets $I_j$, the numbers
$$
 1,\qquad T_j=\sum_{n\in I_j} B_n x_{n+1}
$$
are linearly independent over $\mathbb Q$. For example, with $\gamma=1/2$, both the even and odd sums are irrational and no nontrivial rational linear combination of them is rational. Infinitely many parts are allowed. Each linear relation involves only finitely many of them.

Both the [classification](lean/Erdos243/Ceiling.lean) and [independence for partitions](lean/Erdos243/Partitions.lean) are verified in Lean. They hold whether the Sylvester recurrence is true or a counterexample exists.

## 1. Why the shift by one matters

Write $x_0=p/q$ in lowest terms, $D_n=q\prod_{i<n}a_i$ and $C_n=D_n x_n$. Then $C_n$ is a positive integer and $C_{n+1}/C_n\to1$. In particular $\log C_n=o(n)$. Erdős's ratio limit gives $a_nx_n\to1$, $a_n^2x_{n+1}\to1$ and growth of $a_n$ faster than any geometric progression.

Set $F_n=(q/C_n)^\gamma$. We have $0<F_n\le q^\gamma$ and
$$
 \frac1{W_n^\gamma}=F_n(a_n x_n)^\gamma,\qquad
 (a_n+1)(a_nx_n)^\gamma-a_n\longrightarrow 1+\gamma.
$$
The second limit uses $a_n x_n=1+a_nx_{n+1}$ and the derivative of $u^\gamma$ at $u=1$. Rounding up gives, for $L=1+\gamma/2>1$ and all large $n$,
$$
 L F_n\le B_n-a_nF_n\le(2+\gamma)q^\gamma+1. \tag{1}
$$
Thus $B_n=O(a_n)$ and comparison with $\sum 1/a_n$ proves absolute convergence. The corresponding lemmas in [Ceiling.lean](lean/Erdos243/Ceiling.lean) are `ceiling_limit` and `ceiling_estimate`.

## 2. An exact identity

If the sum is $u/v$ with $v>0$, put
$$
 z_n=vD_n\sum_{i\ge n}c_i B_i x_{i+1}.
$$
We have $z_0=qu$ and
$$
 z_{n+1}=a_nz_n-vc_n B_n C_{n+1}. \tag{2}
$$
Hence $z_n$ is an integer and the same comparison with the tails of $\sum 1/a_n$ gives $|z_n|=O(C_n)$. Rearranging (2) and applying (1) gives
$$
 \frac{z_n}{C_{n+1}}=vc_n F_n+O(1/a_n).
$$

Write $\gamma=k/t$ with $k,t$ positive integers. Both sides of the approximation are bounded, so the difference of their $t$-th powers is still $O(1/a_n)$. Consequently the integer
$$
 C_n^k z_n^t-q^k(vc_n C_{n+1})^t
   =O\left(\frac{C_n^k C_{n+1}^t}{a_n}\right)
$$
tends to zero and is eventually zero. Absolute values resolve the sign issue when $t$ is even. This gives
$$
 |z_n|=v |c_n| C_{n+1}F_n\quad\text{eventually}. \tag{3}
$$
[Formal proof of the exact identity](lean/Erdos243/Powers.lean).

## 3. The contradiction

By (1), (2), (3) and the reverse triangle inequality,
$$
 |z_{n+1}|\ \ge\ v |c_n| B_n C_{n+1}-a_n |z_n|\ \ge\ L|z_n|.
$$
Any nonzero term from this point on would yield geometric growth, contradicting $|z_n|=O(C_n)$ and $\log C_n=o(n)$. Thus $z_n$ is eventually zero and (3) gives eventual vanishing of $c_n$. The converse follows from rationality of each $x_n$.

For independence, clear denominators in any proposed relation and assign to $c_n$ the integer coefficient of the class containing $n$. The theorem forces all these coefficients to vanish since each class is infinite. The constant term must then vanish too.

**Scope.** The inevitability of the recurrence remains open. For integer exponents a [further result on algebraic independence](notes/erdos-243-techos.md) follows from additional arguments on paper.
