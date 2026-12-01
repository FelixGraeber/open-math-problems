# A sharp commutator remainder for the Golden–Thompson inequality

For arbitrary finite-dimensional complex Hermitian matrices $A,B$, let $a=\lambda_{\min}(A)$, $b=\lambda_{\min}(B)$. With the unnormalized trace and Frobenius norm, one has

$$
\operatorname{Tr}(e^Ae^B)-\operatorname{Tr}(e^{A+B})
\ \ge\ \frac{e^{a+b}}{24}\,\|AB-BA\|_F^2.
$$

The constant $1/24$ is optimal. In the notation of [MathOverflow 459296](https://mathoverflow.net/questions/459296), this gives the positive lower bound $f(A,B)\ge \log(1+e^{a+b}\|[A,B]\|_F^2/(24\operatorname{Tr}e^{A+B}))$ for every noncommuting pair. The best universal bound on $f$ depending **only** on the actual matrix $i[A,B]$ is zero, even if its dimension is fixed.

## Proof of the lower bound

Subtracting $aI,bI$ from $A,B$ multiplies both traces by $e^{-a-b}$ and preserves the commutator. We may thus suppose $A,B\succeq0$.

For a positive integer $d$ let $T_d=\operatorname{Tr}((e^{A/d}e^{B/d})^d)$, $X=e^{A/(2d)}$, $Y=e^{B/(2d)}$, and $M=XY$. Cyclicity gives $T_d=\operatorname{Tr}((M^*M)^d)$ and $T_{2d}=\operatorname{Tr}(M^{2d})$. The eigenvalues $\lambda_i$ of $M$ are real and at least one, since $M$ is similar to $Y^{1/2}XY^{1/2}\succeq I$. Its singular values $s_i$ are also at least one since $\|M^{-1}\|_{\rm op}\le1$.

The vector $(\log s_i^2)$ majorizes $(\log\lambda_i^2)$. Indeed, for every $k$ the product of the $k$ largest eigenvalues is the spectral radius of $\bigwedge^k M$ and the product of the $k$ largest singular values is its operator norm. At full dimension the products coincide. This is [Weyl's multiplicative inequality](https://doi.org/10.1073/pnas.35.7.408).

The function $u\mapsto e^{du}-d^2e^u$ is convex for $u\ge0$: its second derivative is $d^2(e^{du}-e^u)\ge0$. Applying the convex-function characterization of majorization yields

$$
 T_d-T_{2d}
 \ge d^2\left(\sum_i s_i^2-\sum_i\lambda_i^2\right)
 =\frac{d^2}{2}\|XY-YX\|_F^2.
$$

For the last equality, expand $\|M-M^*\|_F^2$. Since $\operatorname{Tr}M^2$ is real, the expansion gives $2\operatorname{Tr}M^*M-2\operatorname{Tr}M^2$.

If $H\succeq0$, $h>0$ and $S$ is any matrix, diagonalize $H$. In this basis $[e^{H/h},S]_{ij}=(e^{H_i/h}-e^{H_j/h})S_{ij}$ and $[H,S]_{ij}=(H_i-H_j)S_{ij}$. On the positive real axis the exponential has derivative at least one. Squaring and summing the entrywise inequalities gives $\|[e^{H/h},S]\|_F\ge h^{-1}\|[H,S]\|_F$. Apply this first with $H=A,S=Y$, then with $H=B,S=A$, taking $h=2d$ both times. Consequently

$$
 T_d-T_{2d}\ge\frac{\|[A,B]\|_F^2}{32d^2}.
$$

Now sum at $d=1,2,4,\ldots$. The Lie product formula gives $T_{2^j}\to\operatorname{Tr}e^{A+B}$, and $\sum_{j\ge0}4^{-j}=4/3$. This proves the displayed estimate. The [dyadic trace refinement](https://doi.org/10.1137/0613070) is classical. The argument above retains a quantitative term at each dyadic step.

## Sharpness

Take $A=t(I+Z)$, $B=t(I+X)$, where $Z=\operatorname{diag}(1,-1)$ and $X$ is the real $2\times2$ exchange matrix. Both least eigenvalues are zero. The two traces differ by $2e^{2t}(\cosh^2 t-\cosh(\sqrt{2}t))=t^4/3+O(t^5)$ as $t\downarrow0$, while $\|[A,B]\|_F^2=8t^4$. The limiting ratio is $1/24$. The source question already gives the fourth-order Taylor coefficient. Here it is the constant of a global inequality.

## Why the commutator alone cannot suffice

For each fixed pair $A,B$, the matrices $A_t=tA,B_t=B/t$ retain exactly the same commutator. Since $e^{B/t}\preceq e^{\|B\|_{\rm op}/t}I$, positivity of $e^{tA}$ gives $\operatorname{Tr}(e^{tA}e^{B/t})\le e^{\|B\|_{\rm op}/t}\operatorname{Tr} e^{tA}$. Eigenvalue monotonicity gives the lower bound $e^{-\|B\|_{\rm op}/t}\operatorname{Tr} e^{tA}\le\operatorname{Tr}e^{tA+B/t}$. Hence $0\le f(A_t,B_t)\le2\|B\|_{\rm op}/t$. This proves the assertion for each realizable fixed commutator.

Kay0k1's [earlier project submission](https://github.com/lefttosolve2/open-math-agents/pull/166579) uses an explicit two-dimensional example for the fixed-commutator obstruction. The all-dimensional estimate, its global coefficient and its sharpness address the source's quantitative question.
