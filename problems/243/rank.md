# Rank of rational weighted tail sums

[Problem 243](README.md) · [Español](rank.es.md) · [Lean](lean/Erdos243/RankWeights.lean)

Suppose $a_n$ satisfies [Erdős's hypotheses](README.md). Write
$$
 x_n=\sum_{i\ge n}\frac1{a_i},\quad x_0=\frac pq,\quad
 W_n=\frac{\prod_{i<n}a_i}{a_n},\quad
 D_n=q\prod_{i<n}a_i,\quad C_n=D_n x_n.
$$
Fractions are in lowest terms with positive denominator. Indices start at zero. We have $C_n\in\mathbb Z_{>0}$ and $C_n\sim qW_n$.

For $r\ge1$ columns of integer weights $b_{nj}$, write
$$
 \beta_{nj}=\frac{b_{nj}}{a_n},\qquad S_j=\sum_{n\ge0}b_{nj}x_{n+1}.
$$
The columns are **independent on every tail** if, for every $m$, some $r$ rows of indices $\ge m$ have nonzero determinant. Equivalently, no nontrivial rational linear combination of the columns is eventually zero.

## A necessary bound

Assume independence on every tail. Bounded normalized weights $\beta_{nj}$ give absolute convergence. Suppose all the sums are rational, $S_j=u_j/v_j$. For each $L>1$, all sufficiently large $m$ and any bounds $|\beta_{nj}|\le t_j$ valid for all $n\ge m$, we have
$$
 \boxed{1\le L^{r+1}q\,r!\,W_m\prod_{j=1}^r v_j t_j.} \tag{1}
$$
The [formal proof](lean/Erdos243/RankWeights.lean) allows the bounds $t_j$ to be chosen afresh for each $m$.

### From the sums to integer residues

For large $n$, $a_n^2 x_{n+1}\le L$ by Erdős's ratio limit and $a_{n+1}x_{n+1}\to1$. Hence $|b_{nj}x_{n+1}|\le Lt_j/a_n$ for $n\ge m$, proving absolute convergence. Define rows $Z_n$ by
$$
 Z_{nj}=v_j D_n \sum_{i\ge n} b_{ij}x_{i+1},\qquad
 Z_{n+1,j}=a_nZ_{nj}-v_j b_{nj}C_{n+1}.
$$
All entries are integers since $Z_{0j}=q u_j$. On $n\ge m$ we have $|Z_{nj}|\le Lv_j t_j C_n$.

The $Z_n$ span $\mathbb Q^r$ on every tail. Their combinations $a_n Z_n-Z_{n+1}$ give the weight matrix with each row scaled by $C_{n+1}$ and each column scaled by $v_j$. These factors are nonzero.

### The first nonzero minor

Choose $n_1,\ldots,n_r\ge m$ minimizing $\sum_i n_i$ subject to $\Delta=\det(Z_{n_i})\ne0$. For every $i$ with $n_i>m$, subtract $a_{n_i-1}Z_{n_i-1}$ from row $i$. We can do this simultaneously. Upon multilinear expansion every term using at least one earlier row vanishes by minimality.

The determinant remains $\Delta$. The changed rows are integer multiples of $C_{n_i}$, leaving at most one unchanged row, of index $m$. Therefore
$$
 \prod_i C_{n_i}\le C_m|\Delta|.
$$
The Leibniz formula gives
$$
 |\Delta|\le r!\left(\prod_i C_{n_i}\right)\left(\prod_j Lv_j t_j\right).
$$
Cancel and use $C_m\le Lq W_m$ to obtain (1). No bound on gaps between the chosen rows is needed. [Formal determinant argument](lean/Erdos243/Rank.lean).

## An equivalent criterion at each rank

Fix $r\ge1$. Eventual Sylvester recurrence is equivalent to the existence of $r$ columns independent on every tail, with all $S_j$ rational and nonincreasing functions $f_j$ on $(0,\infty)$ satisfying
$$
 |\beta_{nj}|\le f_j(W_n)\quad\text{eventually},\qquad
 \lim_{x\to\infty}x\prod_j f_j(x)=0.
$$
In particular, bounds $|\beta_{nj}|\le K_j W_n^{-\gamma_j}$ with $\gamma_j\ge0$ and $\sum_j\gamma_j>1$ suffice. For two columns one could take exponents $0.7$ and $0.4$.

* If the recurrence fails, $C_n\to\infty$ and hence $W_n\to\infty$. There are arbitrarily large $m$ for which $W_m$ is minimal on its tail. Applying (1) with $t_j=f_j(W_m)$ gives a contradiction.
* If the recurrence holds, $W_n$ is eventually bounded by some $B$ and $a_n x_{n+1}=x_n$ for large $n$. For $0\le j<r$ take $e_{nj}=\mathbf1_{n\equiv 2j\bmod 2r}$ and $b_{nj}=a_n e_{nj}-e_{n+1,j}$. The even rows provide multiples of each coordinate vector. On the tail, each summand equals $e_{nj}x_n-e_{n+1,j}x_{n+1}$, so the sum telescopes. Every prefix is rational and $e_{nj}x_n$ tends to zero. Take $f_j(x)=\mathbf1_{x\le B}$.

[Construction and equivalence in Lean](lean/Erdos243/RankConverse.lean) · [Equivalence with the catalogue statement](lean/Erdos243.lean).

## Application to explicit sums

The following is a paper consequence of (1). Let $k\ge r\ge1$ and
$$
 d_n=\left\lfloor\frac{a_n}{(n+1)W_n^{1/r}}\right\rfloor,\qquad
 T_j=\sum_{n\equiv j\bmod k}d_n x_{n+1}\quad(0\le j<k).
$$
Then
$$
 \dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{1,T_0,\ldots,T_{k-1}\}\ge k-r+2.
$$
Indeed, $W_n$ is eventually bounded away from zero since $C_n\sim qW_n$ is a positive integer. Moreover $\log W_n=o(n)$ by $W_{n+1}/W_n\to1$, while $a_n$ grows at least geometrically. Thus $d_n>0$ eventually and the series converge absolutely.

If $r$ independent linear combinations of the $T_j$ had rational values, we could take integer coefficients. Their weight columns would be independent on every tail, since each residue class occurs infinitely often with $d_n>0$. There are arbitrarily large $m$ with $W_n\ge W_m/2$ for all $n\ge m$, by taking values close to the positive infimum of each tail. For some constant $K$ depending on the coefficients, we can take all the $t_j$ equal to $K/((m+1)W_m^{1/r})$. The right side of (1) tends to zero. Thus the map from $\mathbb Q^k$ to $\mathbb R/\mathbb Q$ defined by the $T_j$ has kernel of dimension at most $r-1$, giving the bound.

A [complementary result](ceiling.md) proves full linear independence for a different choice of weights involving a shift and rounding up.

The [Gram determinant note](notes/erdos-243-gram.md) studies the critical case of two residues of size $O(\sqrt{C_n})$ with independent pairs at bounded intervals. The [extension to variable intervals](notes/erdos-243-tramos.md) allows the distances to grow under a quantitative hypothesis. Its endpoint and divisibility lemmas are checked in [Lean](lean/Erdos243/Intervals.lean).

**Scope.** The rank bound and equivalence have been formalized. The last application is an additional deduction. Deriving a suitable family from Erdős's hypotheses alone, or proving the recurrence by another argument, remains open.
