# A recurrence for the labelled three-vertex census

Brendan McKay asks for the number of labelled simple graphs with prescribed edge count and number of triples spanning an odd number of edges. He also asks for the distribution of all four induced three-vertex edge counts. The following recurrence computes both tables in **polynomial space and at most** $2^{n^2/3+O(n\log n)}$ **bit operations**, compared with $2^{\binom n2}$ labelled graphs. It uses the vertex labels throughout. The existing OMA statement records the complement symmetry already noticed by McKay. [Original question](https://mathoverflow.net/questions/194345/counting-labelled-graphs-according-to-sets-of-size-3)

For a finite vertex set $V$, assign each potential edge $uv$ two monomials $w_{uv}(0),w_{uv}(1)$ in $x,z_0,z_1,z_2,z_3$. Define

$$
F(V,w)=\sum_{G\text{ on }V}\ \prod_{uv\in\binom V2} w_{uv}(g_{uv})
               \prod_{T\in\binom V3}z_{e_G(T)},
$$

where $g_{uv}$ is the edge indicator and $e_G(T)$ counts the three possible edges in $T$. Start with $w_{uv}(b)=x^b$. The coefficient of $x^e\prod_j z_j^{t_j}$ counts exactly the graphs with that profile. Substituting $(z_0,z_1,z_2,z_3)=(1,y,1,y)$ gives the requested $G(n,e,t)$ as the coefficient of $x^e y^t$.

**Recurrence.** Partition $V=A\sqcup B$ into halves whose sizes differ by at most one. For each binary assignment $c$ to the $|A||B|$ cross pairs put $W_c=\prod_{u\in A,v\in B}w_{uv}(c_{uv})$. For $uv$ inside $A$ set

$$
w^c_{uv}(b)=w_{uv}(b)\prod_{j\in B}z_{b+c_{uj}+c_{vj}}.
$$

For $uv$ inside $B$, use the same rule with $j\in A$, taking $c$ on unordered pairs. Then

$$
F(V,w)=\sum_c W_c\, F(A,w^c|_A)\,F(B,w^c|_B),\qquad F(\varnothing,w)=F(\{v\},w)=1.
$$

To prove this identity, fix the cross edges. Every triple meeting both halves has just one internal pair $uv$, so its contribution is now a function of the single bit $g_{uv}$. The definition of $w^c$ includes that contribution exactly once. Triples lying entirely within one half remain in its generating function. The two internal edge assignments can be chosen independently. Multiplication and then summation over $c$ count each labelled graph exactly once.

**Cost.** All intermediate monomials have $x$-degree at most $\binom n2$ and each $z_j$-degree at most $\binom n3$. To see this even for weights inherited across recursive levels, follow an original triple. It stays intact while its three vertices remain together, then attaches to its unique internal pair at the first split that separates the three. Its marker becomes fixed when that pair is assigned. The marker is never copied into two factors. The same accounting applies to original edges. Thus each polynomial has at most polynomially many coefficients in the original $n$. Coefficients have $O(n^2+1)$ bits: for variables all set to one they sum to the number of internal binary assignments. All arithmetic at one combination step takes polynomial time and space, including direct polynomial multiplication.

The work of a recursive call on $m$ vertices is bounded by $2^{\lfloor m^2/4\rfloor}$ times the sum of the two child costs plus a polynomial in $n$. At depth $j$ along a path, $m\le n/2^j+1$. The sum of the cross-pair exponents along any path is at most
$\sum_{j<\lceil\log_2 n\rceil}(n/2^j+1)^2/4 = n^2/3+O(n+\log n)$.
There are at most $2^j$ choices of which child to enter through depth $j$. This gives the stated bound (indeed $2^{n^2/3+O(n)}\operatorname{poly}(n)$). Enumerating the cross assignments one at a time and retaining only the current recursion path, partial sums and one completed child table takes polynomial space.

The accompanying exact Python implementation checks the entire five-parameter table against direct graph enumeration for $0\le n\le6$. At $n=6$ the 112 nonempty profile classes account for all 32,768 labelled graphs.
