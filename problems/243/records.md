# A criterion that counts only record-setting steps

[Problem 243](README.md) · [Español](records.es.md) · [Formal proof](lean/Erdos243/Two.lean)

Under [Erdős's hypotheses](README.md), write the tails in lowest terms and track their numerator records,
$$
 x_n=\sum_{i\ge n}\frac1{a_i}=\frac{p_n}{v_n},\qquad R_n=\max_{i\le n} p_i.
$$
For $K\ge1$ put
$$
 E_K(N)=\sum_{n<N}\min\bigl\{R_{n+1}-R_n,\ (p_{n+1}-p_n-K)_+\bigr\},
 \qquad t_+=\max\{t,0\}.
$$
Only a new record can contribute. If the record is 100 and the numerator goes from 90 to 101, this adds just one unit to $E_2$. A jump from 90 to 99 contributes zero. This definition uses the actual starting height. It differs from the excess of the record increments in [the earlier note](notes/erdos-243-records.md).

**Theorem verified in Lean.**
$$
 \boxed{\quad a_{n+1}=a_n^2-a_n+1\text{ eventually}
       \quad\Longleftrightarrow\quad E_2(N)=O(\sqrt{R_N}).\quad}
$$

In particular, it suffices to have $p_{n+1}\le p_n+2$ on all sufficiently late record-setting steps. Recoveries below the record and cancellations can be arbitrarily large.

## 1. What reduction does

Take $D_0$ to be the denominator of $x_0$, $D_{n+1}=a_nD_n$, $C_n=D_nx_n$ and $G_n=\gcd(C_n,D_n)$. Then $C_n=G_np_n$ and $D_n=G_nv_n$. Every common divisor persists, so $k_n=G_{n+1}/G_n$ is an integer. Subtracting $1/a_n$ gives
$$
 q_n=a_np_n-v_n=k_np_{n+1},\qquad
 k_nv_{n+1}=a_nv_n,\qquad
 \frac{q_n}{p_n}=\frac{C_{n+1}}{C_n}\to1 .
$$
In particular, $\gcd(p_n,p_{n+1})=1$. If the recurrence fails, $p_n\to\infty$. A bounded subsequence would force $q_n=p_n$ at arbitrarily late indices. This would give a zero jump in $C_n$, which [forces the recurrence](lean/Erdos243/State.lean) once $n$ is sufficiently large.

If a prime $P$ divides $a_n$ or $v_n$ and is missing from $v_{n+1}$, then $P\mid k_n$ and $P\mid q_n$. The first identity and coprimality force $P$ to divide **both** $a_n$ and $v_n$. The second identity gives $P^2\mid k_n$. [Reduction and loss of a prime](lean/Erdos243/Reduced.lean).

## 2. Crossing an odd multiple

Suppose an odd prime $P$ divides every $v_i$ for $s\le i\le N$. The $p_i$ avoid its multiples. At the first passage over an odd multiple of $P$ above $R_s$, a jump of size two would have two even endpoints. This is impossible. Each passage takes a jump of at least three. These levels occur every $2P$. A step crossing $b$ levels costs at least $b$ units, since for $b>1$ both the record gain and the actual jump are at least $2P(b-1)+2$.

Thus with $E=E_2$,
$$
 R_N < R_s+2P\bigl(1+E(N)-E(s)\bigr). \tag{1}
$$
[Formal proof of the periodic bound](lean/Erdos243/Records.lean).

## 3. A term with no small prime divisor

Fix an integer $T>0$ and let $H_n=\gcd(D_n,C_n T)$. Always $1\le H_n\le TC_n$. For $d=\gcd(a_n,T)$ we have
$$
 d H_n\mid H_{n+1}.
$$
Indeed, $dH_n$ divides $a_nD_n$, $a_nC_nT$ and $D_nT$. The first number is $D_{n+1}$ and the difference of the other two is $C_{n+1}T$. Thus $H_n$ at least doubles whenever $a_n$ and $T$ share a prime.

Fix $m$ so large that $3C_{n+1}\le4C_n$ for $n\ge m$. For any even $M\ge2C_m$, one of the $2M^2$ terms starting at $m$ has all its prime divisors greater than $M$. Otherwise, with $T=M!$, doubling at each step and the upper bound on the growth of $C$ give
$$
 2^{2M^2}\le H_{m+2M^2}\le M!\,2^{M^2}C_m.
$$
This is impossible. Writing $M=2B$ gives $M\le2^B$, $M!\le2^{2B^2}$ and $C_m\le B<2^{2B^2}$. [Formal proof](lean/Erdos243/SmallPrime.lean).

## 4. A prime that could never disappear

Assume the recurrence fails and $E(n)^2\le L R_n$ eventually for an integer $L\ge1$. Since $R_n\le R_0+2n+E(n)$, we get $R_n\le2R_0+4n+2L$ for large $n$.

Choose $m$ sufficiently large in §3 and then choose $M$ sufficiently large. We find $i\in[m,m+2M^2)$ and a prime $P\mid a_i$ with $P>M$ and $R_i\le16P^2$. We have $R_{i+1}\le2R_i$ by $p_{i+1}\le q_i\le2p_i$. If $P$ remains in the denominators from $i+1$ to $n$, (1) gives
$$
 R_n\le32P^2+2P(1+E(n))\le(70+8L)P^2 .
$$
For the last inequality, if $E(n)\ge4LP$, then $4P E(n)\le R_n$. If $E(n)<4LP$, substitute directly.

Now suppose $j\ge i$ is the first step with $P\nmid v_{j+1}$. For both $j=i$ and $j>i$ we have $R_j\le (70+8L)P^2$. By §1,
$$
 P^2p_{j+1}\le q_j\le2R_j\le2(70+8L)P^2.
$$
We can take $m$ large enough that $p_{j+1}>2(70+8L)$ for all $j\ge m$, a contradiction. So the prime persists forever and the bound on $R_n$ contradicts $p_n\to\infty$.

Conversely, the recurrence makes $C_n$ eventually constant, hence $p_{n+1}\le p_n$ eventually. The excess stabilizes. [Full proof](lean/Erdos243/Two.lean) · [Equivalence with the catalogue statement](lean/Erdos243.lean).

## What remains open

The limit in the original hypotheses gives $(p_{n+1}-p_n)_+=o(p_n)$. Proving a sufficient bound for every sequence in the question remains open. The [note on jumps up to four](notes/erdos-243-cuatro.md) studies larger record-setting jumps.

The argument builds on the rational states of [Koizumi](https://arxiv.org/abs/2504.05933), the divisibility obstructions of [Cook](https://wcook04.github.io/practical-formal-verification/papers/erdos243-reciprocal-tail-reasoning-surface.pdf) and the earlier notes on [primes](notes/erdos-243-primos.md) and [records](notes/erdos-243-records.md).
