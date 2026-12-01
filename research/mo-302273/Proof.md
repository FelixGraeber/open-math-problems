### Full generating function and positivity for every number of columns

Let $D_N$ count the even-descent tables minus the odd-descent tables in the original two-row problem. Set $D_0=1$. The exponential generating function, indexed by the total number of cells, is
$$
\sum_{N\ge0} D_N\frac{x^{2N}}{(2N)!}
=\frac{\cosh(\sqrt2 x)}{\cosh(\sqrt2 x)-(x/\sqrt2)\sinh(\sqrt2 x)}.
$$
In particular, all differences are strictly positive. An integer recurrence which computes them directly is
$$
D_N=2^N+\sum_{j=2}^{N}(j-1)2^j\binom{2N}{2j}D_{N-j}.
$$
It gives $2,8,144,3200,152320,8672256,785483776$ for $1\le N\le7$.

**Proof.** Give each cell an independent uniform point on $[0,1)$ and replace the points by their ranks. The resulting table is uniform. Regard the interval as a circle and join the two points of each column by a chord. The sign contributed by two consecutive columns is $-1$ exactly when the two chords cross. Indeed, among the six ways to interleave the endpoints of two pairs, exactly the two alternating orders have an odd number of inversions between the pairs. Ties have probability zero.

A chord has a uniform starting point for its clockwise shorter arc, independent of its length $d$. The random variable $u=2d$ is uniform on $[0,1]$. For a fixed chord of short-arc length $d$ and a new random chord with prescribed short-arc length $e$, the probability of crossing is $2\min(d,e)$. To see this, the clockwise start of the new arc must lie in the symmetric difference of the old arc and its translate by $-e$. Their overlap has length $\max(d-e,0)$ because $d,e\le 1/2$. Thus the mean sign between chords of scaled lengths $u,w$ is $1-2\min(u,w)$.

Continuing the chain from a fixed chord gives a function of its length alone by rotational invariance. Integrating one chord at a time therefore gives, for $N\ge1$,
$$
\frac{D_N}{(2N)!}=\int_0^1 (K^{N-1}\mathbf1)(u)\,du,\qquad
(Kf)(u)=\int_0^1(1-2\min(u,w))\,f(w)\,dw .
$$
Since $\lVert K\rVert_{\infty\to\infty}\le1$, the series $G=\sum_{j\ge0}z^jK^j\mathbf1$ converges uniformly for $|z|<1$ and $G=1+zKG$. Put $I=\int_0^1G$. Differentiating the split integral at $w=u$ gives
$$
G''(u)=2zG(u),\qquad G'(1)=0,\qquad G(0)=1+zI .
$$
For small positive $z$, set $a=\sqrt{2z}$. Then $G(u)=C\cosh(a(1-u))$ and $I=C\sinh(a)/a$. The boundary equation determines $C$, so
$$
1+zI=\frac{\cosh a}{\cosh a-(a/2)\sinh a}.
$$
Substitution $z=x^2$ proves the claimed generating function near zero and hence its coefficient identity. The coefficient of $x^{2j}/(2j)!$ in the denominator is $(1-j)2^j$. Multiplication and comparison of coefficients give the displayed recurrence, which proves $D_N>0$ by induction. This also gives a literal injection if one is desired: order odd tables and even tables lexicographically, then send the $j$th odd table to the $j$th even table.

The merged statement by Genbox and its accompanying formal proof establish the first three terms. The argument here gives the exact series, an integer recurrence, and positivity for all $N$. [Original MathOverflow question](https://mathoverflow.net/questions/302273/permutation-statistics-in-multiple-rows) · [Original parallel question](https://math.stackexchange.com/questions/2810939/permutation-statistics-in-multiple-rows)
