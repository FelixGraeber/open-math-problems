# Farthest-first insertion distances for random points in the square

Take independent uniform points in the unit square. Start with the first point, and at every subsequent step select a sample point farthest from the selected set. Write $R_i$ for the distance of the $i$th selected point to its nearest predecessor. For every $2\le i\le n$ put $k=n-i+1$ and $s_{n,i}=\sqrt{k/(ni)}$.

**The rank-uniform answer.** There are absolute constants $0<c<C<\infty$ such that
$$c s_{n,i}\le \mathbb E R_i\le C s_{n,i}.$$
More precisely, for every $t>0$,
$$\Pr(R_i\le t s_{n,i})\le 8\pi t^2,$$
and for $t\ge14$,
$$\Pr(R_i>t s_{n,i})\le \exp(-kt^2/768).$$
These bounds hold for each rank with the same constants. They give the order in probability as well as in expectation. For $i<n$, the profile proposed for fixed $n$ in Tom Solberg's question thus has a prefactor of order $n^{-1/2}$. Replacing $n-i$ by $n-i+1$ also gives the correct nonzero last insertion distance. [Original question](https://mathoverflow.net/questions/402538/probabilistic-behavior-of-greedy-point-selection-in-the-plane)

**Sharp behavior near the end.** If $k\to\infty$ and $k=o(n)$, then
$$\frac{nR_{n-k+1}}{\sqrt k}\longrightarrow\sqrt{2/\pi}$$
in probability and in every finite positive moment. For fixed $k\ge1$,
$$\frac{\pi}{2}n^2R_{n-k+1}^2\Longrightarrow \operatorname{Gamma}(k,1),$$
where the second parameter denotes rate. In particular $\mathbb E R_n\sim 1/(\sqrt{2}\,n)$. These assertions allow arbitrary tie breaking. The sample has distinct points and pairwise distinct interpoint distances almost surely.

## Lower tail at every rank

The first $i-1$ selected points cover the entire sample by closed disks of radius $R_i$. Let $L=\min(n,2i)$ and consider only the first $L$ points in their original independent sampling order. On $R_i\le r$, assign those points to covering disks. A disk assigned $b$ points contributes at least $b-1$ unordered pairs within distance $2r$ if $b\ge1$. Thus at least $L-i+1$ close pairs occur among these $L$ points. Any specified pair has probability at most $4\pi r^2$ to be this close, by conditioning on one endpoint. Markov's inequality gives
$$\Pr(R_i\le r)\le 2\pi r^2 L^2/(L-i+1).$$
When $L=2i$ the ratio $L^2/(L-i+1)$ is at most $4i$. When $L=n<2i$ it equals $n^2/k\le 2ni/k$. Since $i\le ni/k$, setting $r=t s_{n,i}$ gives the first bound. Taking any sufficiently small absolute $t>0$ yields the expectation lower bound.

## Upper tail at every rank

The first $i$ selected points are pairwise at distance at least $R_i$: the successive radii decrease as the selected set grows. The disks of radius $R_i/2$ about those points have disjoint interiors and fit in a square of side $1+R_i\le1+\sqrt2$. Hence $R_i\le 2(1+\sqrt2)/\sqrt{\pi i}<3/\sqrt i$. If $i\le 3n/4$, then $s_{n,i}\ge 1/(2\sqrt i)$ and the asserted upper-tail event is empty for $t\ge14$.

Suppose $i>3n/4$ and take $0<r\le\sqrt2$. Divide the square into $M=\lceil\sqrt2/r\rceil^2\le 8/r^2$ equiprobable cells of diameter at most $r$, assigning boundaries arbitrarily. If $R_i>r$, the $i$ selected points occupy distinct cells. In particular at most $k-1$ of the $n$ draws can be repetitions of previously occupied cells. Reveal $a=\lceil n/2\rceil$ independent draws, leaving $b=\lfloor n/2\rfloor\ge n/3$. If these first $a$ draws occupy fewer than $i-b$ cells, the desired event is impossible. Otherwise they occupy at least $i-b\ge n/4$ cells. Conditionally on this initial configuration the number $H$ of the last $b$ draws landing in a cell occupied at time $a$ is binomial, with mean
$$\mu\ge b n/(4M)\ge n^2 r^2/96.$$
Each such draw is a repetition, so $R_i>r$ requires $H<k$. For $n^2r^2\ge192k$ the multiplicative Chernoff bound gives $\Pr(H<k)\le e^{-\mu/8}\le e^{-n^2r^2/768}$. The same upper bound survives conditioning, including the impossible initial configurations. For $r>\sqrt2$ the probability is zero. Now $n^2(t s_{n,i})^2=t^2kn/i\ge t^2k$. This proves the upper tail. Integrating it gives the expectation upper bound and uniform bounds on every positive moment of $R_i/s_{n,i}$.

## Threshold graph near the last steps

Connect two sample points when their distance is at most $r$. Run the traversal until the next insertion distance is at most $r$, counting the starting point as selected. The selected set is a maximal independent set in this graph: it is pairwise separated by more than $r$ and every unselected vertex is within $r$ of a selected one. Let $D(r)$ count the unselected vertices, $P(r)$ count the edges, and $W(r)$ count unordered pairs of distinct edges with a common endpoint. Then
$$P(r)-2W(r)\le D(r)\le P(r),\qquad
 R_{n-k+1}\le r\ \Longleftrightarrow\ D(r)\ge k.$$
For the upper bound choose one incident edge to a selected vertex for each unselected vertex; such edges are distinct. Every isolated edge component contributes exactly one unselected vertex. Every edge outside such components touches another edge, so at most $2W(r)$ edges can lie outside them. This proves the lower bound, including when the threshold graph is empty. In particular the last insertion distance equals the sample minimum pair distance.

For $r\downarrow0$, a prescribed pair is adjacent with probability $p_r=\pi r^2+O(r^3)$, since the disk is entirely in the square unless its center lies in a boundary strip of area at most $4r$. Two specified incident edges both occur with probability at most $(\pi r^2)^2$ by conditioning on their common vertex. Disjoint edges have independent indicators. Consequently
$$\mathbb E P(r)=\binom n2 p_r,\quad
\operatorname{Var} P(r)=O(n^2r^2+n^3r^4),\quad
\mathbb E W(r)=O(n^3r^4).$$
Fix $u>0$ and put $r=u\sqrt{k}/n$. If $k\to\infty$ and $k=o(n)$, Chebyshev's and Markov's inequalities give $P(r)/k\to\pi u^2/2$ and $W(r)/k\to0$ in probability. The same limit holds for $D(r)/k$. Taking $u$ on either side of $\sqrt{2/\pi}$ proves the first sharp limit. The upper tail already established gives uniform integrability of every fixed positive power of $nR_{n-k+1}/\sqrt{k}$, since $n/i\to1$.

For fixed $k$ put $r=u/n$. Now $W(r)=0$ with probability tending to one. Also $P(r)$ converges in law to a Poisson variable of mean $\lambda=\pi u^2/2$. For completeness, in the $h$th factorial moment of $P(r)$ the ordered $h$-tuples of vertex-disjoint unordered pairs contribute $(n)_{2h}p_r^h/2^h\to\lambda^h$. For any other fixed graph shape with $v$ vertices and $c$ connected components the contribution is $O(n^v r^{2(v-c)})$. Indeed, expose one root per component and then a spanning forest: each newly exposed vertex falls in a disk of area at most $\pi r^2$. Such a shape has a component on at least three vertices, so $v>2c$ and the bound tends to zero. Only finitely many shapes occur at each order. The limiting factorial moments determine the Poisson law. Thus
$$\Pr(n R_{n-k+1}>u)\ \longrightarrow e^{-\pi u^2/2}\sum_{j=0}^{k-1}\frac{(\pi u^2/2)^j}{j!}.$$
This is the claimed gamma law after squaring and rescaling. The same upper bound gives convergence of all fixed positive moments, including the stated mean of the last radius.

## Attribution

Tom Solberg proposed the shape of the profile. In a source comment, fedja identified the expected $i^{-1/2}$ order in the early regime. The Poisson limit for short interpoint distances is classical, as in Silverman and Brown (1978). The threshold-graph comparison above transfers it to the greedy ranks and controls the whole growing terminal window. The bounds here leave open whether a limiting multiplicative constant exists throughout the bulk when $i/n$ approaches a fixed number in $(0,1)$. [Source comment](https://mathoverflow.net/questions/402538/probabilistic-behavior-of-greedy-point-selection-in-the-plane#comment1029341_402538) · [Silverman and Brown, *Short distances, flat triangles and Poisson limits*](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/short-distances-flat-triangles-and-poisson-limits/A053AD5D9363B62A654350283A295A00)
