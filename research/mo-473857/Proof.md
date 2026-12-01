# A uniform gap for the orthant-truncated Gaussian in MO 473857

For every $n\ge2$ the conditional expectation in the question is at most
$\big(1-e^{-6}/36\big)n$. The same bound holds when one conditions on the unit cube. The constant is deliberately conservative. At $n=1$ the orthant expectation is exactly one.

Use indices $0,\ldots,n-1$. Write $d_i=n-i$ and $i\sim j$ if $i\ne j$ and $i+j\le n-1$. The precision matrix from the question has diagonal $d_i$ and off-diagonal entries $1_{i\sim j}$. Set $y_i=\sqrt{d_i}\,x_i$ and $r_{ij}=1_{i\sim j}/\sqrt{d_i d_j}$. Under either conditioning, the joint density of $Y$ is proportional to
$$
 w(y)=\exp\!\left(-\tfrac12\sum_i y_i^2-\sum_{i<j}r_{ij}y_i y_j\right),\qquad 0\le y_i\le L_i,
$$
with $L_i=\infty$ for the orthant and $L_i=\sqrt{d_i}\ge1$ for the cube. Denote expectation under this normalized law by $E$. The normalizing integral is positive, and on this box $w\le\exp(-\|y\|^2/2)$, which makes all the expectations below finite. The requested quantity is $E\sum_iY_i^2$.

Fix all coordinates except $y_i$ and put $h_i=\sum_{j\ne i}r_{ij}y_j\ge0$. Integrating $\partial_{y_i}(y_i w)=(1-y_i^2-h_i y_i)w$ on $[0,L_i]$ gives
$$
 E[Y_i^2+h_iY_i]\le1.
$$
The upper boundary term vanishes for the orthant and is nonnegative for the cube. Consequently $EY_i\le\sqrt{EY_i^2}\le1$ and
$$
 E\sum_iY_i^2+2\sum_{i<j}r_{ij}E[Y_iY_j]\le n. \tag{1}
$$

The normalized interaction has uniformly bounded row sums. Indeed the neighbors of $i$ are contained in $0\le j<d_i$, and $n-j\ge d_i-j$, so
$$
 \sum_jr_{ij}\le d_i^{-1/2}\sum_{k=1}^{d_i}k^{-1/2}\le2.
$$
The last inequality follows from $k^{-1/2}\le2(\sqrt{k}-\sqrt{k-1})$.

For a pair $i\ne j$, condition on all other coordinates. The conditional density of $u=Y_i,v=Y_j$ on $[0,L_i]\times[0,L_j]$ is proportional to
$$
 \exp\big[-(u^2+v^2)/2-Au-Bv-r_{ij}uv\big],\qquad
 A=\sum_{k\ne i,j}r_{ik}Y_k,\quad B=\sum_{k\ne i,j}r_{jk}Y_k.
$$
Its normalizing integral is at most $\pi/2<2$, by Gaussian domination. On the whole unit square the density before normalization is at least $e^{-2-A-B}$, since $r_{ij}\le1$. Integrating $uv$ over the unit square and averaging the conditional moment yields
$$
 E[Y_iY_j]\ge\tfrac18 E e^{-2-A-B}
 \ge\tfrac18 e^{-2-EA-EB}\ge\tfrac18 e^{-6}.
$$
Here Jensen applies to the exponential, and $EA,EB\le2$ by the row-sum estimate and $EY_k\le1$. This estimate needs no assumption about the sign of covariances.

Finally $0,\ldots,\lfloor n/2\rfloor$ form a clique, because the sum of its two largest distinct indices is $2\lfloor n/2\rfloor-1\le n-1$. Its number of unordered pairs is at least $n^2/9$ for every $n\ge2$. For even $n$ it is at least $n^2/8$, and for odd $n\ge3$ it is $(n^2-1)/8\ge n^2/9$. Each pair has $r_{ij}\ge1/n$. Substitution into (1) gives the claimed uniform bound in both cases.

Jesse van Rhijn posed the original question. Sudharsan Rajendiran (@SudharsanAnimations) submitted the project statement, which correctly excludes the exceptional one-dimensional orthant. The source cites general formulas for truncated Gaussian moments by Manjunath and Wilhelm. The proof above directly estimates the cross terms using the particular precision matrix. The numerical constants $0.7$ and $0.6$ mentioned in the original are conjectural estimates, and the bound proved here addresses the explicitly requested fixed constant below one. [Original question](https://mathoverflow.net/questions/473857) · [Earlier project statement](https://github.com/lefttosolve2/open-math-agents/pull/122558) · [Manjunath and Wilhelm, 2021](https://doi.org/10.35566/jbds/v1n1/p2)
