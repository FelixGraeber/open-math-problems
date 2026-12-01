# A counterexample to MathOverflow 351829

Felix Gräber, December 1, 2026

Take the vector and precision matrix
$$
v=(1,1),\qquad
B=\Sigma^{-1}=\begin{pmatrix}2&-1\\-1&5/8\end{pmatrix},
\qquad u=(1,-2).
$$
The leading principal minors of $B$ are $2$ and $1/4$, so $\Sigma$ is positive definite. For the matrix $A$ in the question we obtain
$$
-49/10000 < u^{\mathsf T}Au < -47/10000 .
$$
Thus $A$, which is symmetric, has a strictly negative eigenvalue.

## Reduction to six integrals

Write $x,y$ for the coordinates, $U=x-2y$ and $K=x-3y/8$. These are the linear forms associated with $u$ and $Bv$. Put
$$
J(P)=\int_{\mathbb R^2}P(x,y)e^{-D(x,y)}\,dx\,dy,
\qquad D=x^4+y^4+((x,y)-v)^{\mathsf T}B((x,y)-v),
\quad Z=J(1).
$$
The definition of $A$ gives $u^{\mathsf T}Au=-\mathbb E[(U-\mathbb EU)^2(K-\mathbb EK)]$. Expanding yields $u^{\mathsf T}Au=-T/Z^3$, where
$$
T=Z^2J(U^2 K)-Z J(U^2)J(K)-2Z J(U)J(UK)+2J(U)^2 J(K).
$$

## Error bound for the grid

Use the square grid with spacing $h=1/32$ and coordinates in $[-4,4]$, including both endpoints with full weight. For each of the six polynomials $P$ above, the difference between its weighted grid sum $h^2\sum Pe^{-D}$ and $J(P)$ is less than $2^{-38}$.

To see this, let $z_1=x+is,z_2=y+it$ with $|s|,|t|\le1/4$, and let $R=1+|x|+|y|$. Then $|U(z)|\le 2R$, $|K(z)|\le R$, and hence $|P(z)|\le4R^3$. The quadratic form contributes at most $\exp((s,t)B(s,t)^{\mathsf T})<e$ to the modulus because $B$ is positive definite and $(2+2+5/8)/16<1$. For each quartic term,
$$
-\operatorname{Re}(x+is)^4\le -x^4+3x^2/8\le -x^4/2+9/128.
$$
Thus $|Pe^{-D}|$ on every translated plane is bounded by $4e^2 g(x)g(y)$, with $g(x)=(1+|x|)^3e^{-x^4/2}$. Its one-dimensional integral is less than $256$. Indeed, on $[-2,2]$ one has $g\le27$, and for $|x|\ge2$ the majorant $(1+|x|)^3e^{-|x|}$ suffices, with integral over each half-line from zero equal to $16$. The complex-plane integral norm is consequently less than $2^{22}$.

For the Fourier transform $\widehat f(\xi)=\int f(x)e^{-2\pi i x\cdot\xi}dx$, shift each contour by $-i\operatorname{sgn}(\xi_j)/4$. The displayed uniform bound and quartic decay justify both contour shifts by integration over rectangles. This gives
$$
|\widehat{Pe^{-D}}(\xi)|\le 2^{22} e^{-\pi(|\xi_1|+|\xi_2|)/2}.
$$
Poisson summation applies to the Schwartz function $Pe^{-D}$. Set $r=e^{-16\pi}<2^{-64}$, using $\pi>3$ and $e^{3/4}>2$. The error for the infinite grid is bounded above by
$$
2^{22}\!\sum_{(k,l)\ne(0,0)}r^{|k|+|l|}
=2^{22}\frac{4r}{(1-r)^2}<2^{-39}.
$$

For the discarded real grid points at least one coordinate has absolute value greater than $4$. Since $D\ge x^4+y^4$, their absolute contribution is at most $4e^{-128}(h\sum_j g(jh))^2$. The discrete sum $h\sum_jg(jh)$ is also below $256$. Its part with $|jh|\le2$ is at most $(4+h)27$, and each remaining tail is bounded by the integral of the decreasing majorant $(1+x)^3e^{-x}$ from $2$ to infinity. The discarded contribution is therefore below $2^{-110}$, proving the claimed grid error.

## Exact finite certificate

The accompanying [Python certificate](certificate.py) uses integer and rational arithmetic. At a grid point $(i/32,j/32)$, $D=n/32^4$ with a nonnegative integer $n$. Use fixed-point unit $2^{-100}$. When $D\ge128$, the interval $[0,2^{-100}]$ encloses $e^{-D}$. Otherwise set $q=D/128<1$ and evaluate the nested exponential series
$$
e^{-q}=1-\frac q1\left(1-\frac q2\left(1-\frac q3(\cdots)\right)\right).
$$
The omitted nested tail lies in $[0,1]$ by the alternating series bound. Taking 30 backward steps with outward-rounded integer division encloses $e^{-q}$. Seven outward-rounded squarings enclose $e^{-D}$. The program multiplies these intervals by the exact signed monomials, sums them, and adds the analytic error at both endpoints.

The table gives lower and upper bounds in units of $10^{-7}$. The program evaluates $T$ with the full rational enclosures before printing.

| Quantity | Lower | Upper |
|---|---:|---:|
| $Z$ | 13767054 | 13767055 |
| $J(U)$ | 5139468 | 5139469 |
| $J(K)$ | 4448270 | 4448271 |
| $J(U^2)$ | 15807709 | 15807710 |
| $J(UK)$ | 4244351 | 4244352 |
| $J(U^2K)$ | 7102650 | 7102651 |
| $T$ | 124939 | 124940 |

In particular $T>0$. The rational bounds for $-T/Z^3$ give the strict inequalities in the opening paragraph.

An independent nine-point Newton–Cotes integration with rational enclosures also gives the same strict sign. The original question credits fedja for the diagonal case. The matrix above has a nonzero off-diagonal entry.

[Original question by Kung Yao on MathOverflow](https://mathoverflow.net/questions/351829).
