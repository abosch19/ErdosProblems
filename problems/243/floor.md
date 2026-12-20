# When is a sum with floor weights rational?

[Problem 243](README.md) · [Español](floor.es.md) · [Formal statement](lean/Erdos243/FloorWeights.lean)

**Classification verified in Lean.** This answers an auxiliary question for every real parameter. The original problem is still open.

Assume $a_n$ are strictly increasing positive integers, $a_{n+1}/a_n^2\to1$ and $x_0\in\mathbb Q$, where $x_n=\sum_{j\ge n}1/a_j$. For $\alpha\in\mathbb R$ define

$$
F(\alpha)=\sum_{n\ge0}\lfloor\alpha a_n\rfloor x_{n+1}.
$$

## Theorem

The series converges absolutely and $F(0)=0$. For $\alpha\ne0$, **$F(\alpha)$ is rational if and only if** all three conditions hold.

1. Eventually $a_{n+1}=a_n^2-a_n+1$.
2. The parameter $\alpha$ is rational and $0<\alpha<1$.
3. Its reduced denominator divides $a_n-1$ eventually.

Thus $F(\alpha)$ is irrational for every irrational parameter and also for every $\alpha<0$ or $\alpha\ge1$. In particular $F(1)$ is always irrational.

For $\alpha=1/2$, the third condition follows from the first since $a_{n+1}-1=a_n(a_n-1)$ is even. This gives

$$
\boxed{\quad F(1/2)\in\mathbb Q\quad\Longleftrightarrow\quad
a_{n+1}=a_n^2-a_n+1\ \text{eventually}.\quad}
$$

[Lean connects this statement to the Formal Conjectures formulation](lean/Erdos243.lean). Showing $F(1/2)$ rational under the original assumptions alone remains open.

## A short proof for floor weights

Write $x_0=p/q$ with $q>0$ and let $P_n=\prod_{j<n}a_j$, $D_n=qP_n$, $C_n=D_n x_n$. The $C_n$ are positive integers with $C_{n+1}/C_n\to1$. Hence $\log C_n=o(n)$, while $\log a_n$ eventually grows at least geometrically. Also $x_{n+1}\sim1/a_n^2$.

Let $b_n=\lfloor\alpha a_n\rfloor$. If $F(\alpha)=u/v$ with $v>0$, then

$$
z_n=v D_n\sum_{i\ge n} b_i x_{i+1}
$$

are integers, since $z_0=qu$ and $z_{n+1}=a_n z_n-v b_n C_{n+1}$. Each term $b_i x_{i+1}=O(1/a_i)$, proving absolute convergence and giving $z_n=O(C_n)$. Hence

$$
\frac{z_n}{v C_{n+1}}
=\frac{b_n}{a_n}+\frac{z_{n+1}}{v a_n C_{n+1}}
=\alpha+O(1/a_n).
$$

If two consecutive approximants differ, they are separated by at least $1/(v C_{n+1} C_{n+2})$. This eventually exceeds the sum of the errors. Thus the approximants eventually equal $\alpha\in\mathbb Q$.

Substitution into the recurrence for $z_n$ gives $b_n=\alpha(a_n-C_{n+2}/C_{n+1})$. The difference $\alpha(a_n-1)-b_n$ tends to zero and belongs to a fixed discrete subgroup of $\mathbb Q$. It eventually vanishes. Since $\alpha\ne0$, eventually $C_{n+2}=C_{n+1}$, forcing the recurrence. The equality $\lfloor\alpha a_n\rfloor=\alpha(a_n-1)$ gives $0\le\alpha<1$ and the denominator condition.

Conversely, those three conditions give $\lfloor\alpha a_n\rfloor=\alpha(a_n-1)$ and $x_{n+1}=1/(a_{n+1}-1)$ on a tail. Each late summand is $\alpha/a_n$, so the sum is rational.

## The stronger result formalized in Lean

Take any integer weights $b_n$ nonzero infinitely often. Set $W_n=P_n/a_n$ and $\beta_n=b_n/a_n$. Suppose

$$
W_n^2\,|\beta_{n+1}-\beta_n|\le K \quad\text{eventually}. \tag{1}
$$

Then $\sum b_n x_{n+1}$ converges absolutely and rationality forces the Sylvester recurrence. If $\beta_n\to\alpha$, rationality is equivalent to the recurrence together with eventual equality $b_n=\alpha(a_n-1)$. In particular this applies whenever $|b_n-\alpha a_n|=O(2^n)$.

At the scale of (1), the spacing argument in the short proof only bounds a determinant. The missing ingredient for this stronger conclusion is a second determinant.

1. **Estimate.** Eventually $1\ll W_n\asymp C_n$, $W_{n+1}\le2W_n$ and $a_{n+1}\ge8a_n$. Hence $W_n^2 2^n/a_n$ stays bounded and (1) gives $|\beta_n|\ll2^n$. Geometric comparison gives $|z_n|\ll2^n C_n$. We still have $z_n/(v C_{n+1})=\beta_n+O(2^n/a_n)$, so $L_n=z_nC_{n+2}-z_{n+1}C_{n+1}$ is bounded. [Estimates](lean/Erdos243/Slopes.lean) · [Transfer](lean/Erdos243/SlowVariation.lean).
2. **Three integer points.** With $h_n=C_{n+1}-C_n$, direct expansion shows that $C_{n+1}$ divides $L_{n-1}h_{n+1}-L_n h_n$. Since the $L_n$ are bounded and $h_n=o(C_n)$, this determinant eventually vanishes. If recurrence fails then eventually $h_n\ne0$ and $L_{n-1}/h_n$ is constant. A nonzero constant would bound the jumps, forcing recurrence by the [bounded-rise criterion](README.md). Hence $L_n=0$ on a tail. [Lean proof](lean/Erdos243/Brackets.lean).
3. **Fixed ratio.** Now $z_n/(vC_{n+1})$ is eventually constant. This rational constant is nonzero because the weights have infinite support. The argument above forces the recurrence, a contradiction. When $\beta_n$ converges, recurrence makes $C_n$ constant on a tail, so the integers $z_n$ converge. This gives the exact formula for $b_n$. [Formal classification](lean/Erdos243/Rigidity.lean).

The argument uses [Koizumi's integral tails](https://arxiv.org/abs/2504.05933) and [Cook's bounded-rise criterion, §7](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf). The short proof is included as a separate explanation of the floor case.
