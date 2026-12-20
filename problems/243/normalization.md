# It suffices to treat a reciprocal sum of one

[Problem 243](README.md) · [Español](normalization.es.md) · [Egyptian fractions](lean/Erdos243/Egyptian.lean) · [Lean proof](lean/Erdos243/Normalization.lean)

**Theorem.** Fix any positive rational $r$ and any finite increasing prefix of positive integers $p_0<\cdots<p_{k-1}$ such that $\sum_{i<k}1/p_i<r$. The empty prefix is allowed. Erdős 243 is equivalent to its restriction to sequences with precisely this prefix and sum $r$.

In particular, one can fix the sum at one and impose any fixed lower bound on the first denominator. A counterexample would give a counterexample for each such choice with the same infinite tail up to a shift.

## Changing the sum by finite modifications

Start with a sequence satisfying the hypotheses. Reserve the required prefix. Let $L$ be its last denominator, or zero. The remaining target $R=r-\sum_{i<k}1/p_i$ is positive.

1. Starting at $L+8$, take consecutive denominators while the remaining target strictly exceeds the next unit fraction. Divergence of the harmonic series gives a first unused denominator $B\ge L+8$ and a remainder $0<q\le1/B$.
2. Retain a tail of the original sequence with denominators at least $B$, successive ratios greater than six and sum $t<q$. Quadratic growth and convergence permit this choice. The tail sum is rational since the original sum is rational.
3. Apply the greedy Egyptian fraction algorithm to $q-t$. For a positive remainder $u/v$ with $Bu\le v$, set $d=\lceil v/u\rceil$. Subtraction of $1/d$ gives $(du-v)/(dv)$ with numerator strictly less than $u$. The algorithm terminates. Since $7(du-v)\le v$, the next denominator, if any, is at least $7d$.
4. If $d$ already occurs in the retained tail, keep the tail term and replace the greedy term by $1/(2d)+1/(3d)+1/(6d)$. No other term of the tail lies in $(d,6d]$, and the intervals $[d,6d]$ for different greedy terms are disjoint.
5. Sort the union of denominators. Only finitely many terms have been added or dropped. Quadratic growth and the eventual recurrence are both preserved under such changes.

See [`fill_below`](lean/Erdos243/Egyptian.lean) and [`prescribe_prefix`](lean/Erdos243/Normalization.lean). Some new terms may fall between early terms of the retained tail. The [binary construction for finite patterns](notes/erdos-243-patrones.md) uses freedom in the initial denominator to keep a particular finite block intact.

## A purely integral formulation

Let $c_i$ be positive integers with $c_0=1$ and suppose that for each positive integer $k$ one has $k|c_{i+1}-c_i|<c_i$ eventually. For $0\le i\le n$ set $M_i=\prod_{j=i}^n c_j$.

Assume that **for every** $n$ there are nonnegative integers $w_0,\ldots,w_n$ satisfying
$$
 \begin{aligned}
 w_0&\equiv1\pmod{M_0},\\
 w_i+c_{i+1}&\equiv0\pmod{c_i} && (i\le n),\\
 w_i(w_i+c_{i+1})&\equiv c_iw_{i+1}\pmod{M_i} && (i<n).
 \end{aligned}
$$
Erdős 243 is equivalent to the assertion that every such $c$ is eventually constant. See [`unit_residues_iff`](lean/Erdos243/Normalization.lean). The initial value one works at every horizon. Other residues may depend on $n$.

Indeed, set $D_0=1$. The [compatibility criterion](lean/Erdos243/Realization.lean) makes every division in $a_i=(D_i+c_{i+1})/c_i$, $D_{i+1}=a_iD_i$ exact. [Orbit reconstruction](lean/Erdos243/OrbitConverse.lean) gives reciprocal tails $c_i/D_i$, quadratic growth and eventual strict increase. If the Sylvester recurrence holds eventually then $h_i=c_{i+1}-c_i$ satisfies $h_{i+1}=a_i^2 h_i$ there. Thus $|h_i|/D_i$ is eventually nondecreasing. As $|h_i|=o(c_i)$ and $c_i/D_i\to0$, these jumps vanish. Conversely, constant heights give the recurrence directly.

A sum of one gives $c_0=D_0=1$ and the residues $w_i=D_i$. Normalization then gives the full equivalence. **Proving eventual constancy from these conditions remains open.**
