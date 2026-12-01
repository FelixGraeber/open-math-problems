# Sharp real root counts for sums of shifted radicals

Felix Graeber with OpenAI Codex · 1 December 2026

Let the endpoints satisfy $a_1<b_1<a_2<b_2<\cdots<a_n<b_n$, and let the real coefficients $k_j$ be nonzero as a vector. Write
$$
 F(x)=\sum_j k_j\sqrt{x-a_j},\qquad
 G(x)=\sum_j k_j\bigl(\sqrt{x-a_j}-\sqrt{x-b_j}\bigr).
$$
For $n\ge2$, each function can have **any number from zero to $n-1$ of distinct real roots** on its stated closed ray ($x\ge a_n$ for $F$, $x\ge b_n$ for $G$). More precisely, any prescribed $n-1$ distinct points of the relevant ray can be its entire root set. For $n=1$, $F$ has exactly the endpoint root $a_1$, and $G$ has none. The zero coefficient vector makes each function identically zero.

The source gives the first few cases for $F$. Richard Stanley's sign-product argument in the comments gives an algebraic bound for arbitrary choices of complex square-root values. The real bounds below also handle $G$ and determine the sharp maximum. [Original question, answer and comments](https://mathoverflow.net/questions/447673/the-number-of-roots-of-the-sum-of-radicals)

## A Rolle argument for translates of a power

Let $t_1<\dots<t_m$. For a nonintegral real exponent $p$, a nontrivial linear combination of $(x-t_j)^p$ has at most $m-1$ distinct zeros on $x>t_m$. For $m=1$ the assertion follows from positivity of the base. For $m\ge2$, divide by $(x-t_1)^p$. The derivative of the quotient is
$$
 p(x-t_1)^{-p-1}\sum_{j=2}^m c_j(t_j-t_1)(x-t_j)^{p-1}.
$$
If all $c_j$ for $j\ge2$ vanish, the quotient is a nonzero constant. Otherwise, the displayed sum has a nonzero coefficient vector. The induction hypothesis at exponent $p-1$ bounds its number of distinct zeros by $m-2$. Rolle's theorem puts a different derivative zero between each two consecutive zeros of the quotient. This proves the assertion by induction.

For $p=1/2$ and $m\ge2$ the bound still holds on the **closed** ray $x\ge t_m$. The first divisor is positive at $t_m$, the quotient is continuous there, and every derivative zero produced by Rolle lies strictly above $t_m$. This proves the upper bound for $F$, including a possible root at the endpoint.

## Paired increments

Suppose that $G$ vanished at $n$ points $b_n\le x_1<\cdots<x_n$. Form the real $n\times n$ matrix
$$
 M_{ij}=\sqrt{x_i-a_j}-\sqrt{x_i-b_j}.
$$
Its nonzero right kernel vector $k$ gives a nonzero left kernel vector $d$. Thus the function
$$
 H(t)=\sum_{i=1}^n d_i\sqrt{x_i-t}
$$
satisfies $H(a_j)=H(b_j)$ for every $j$. It is continuous at the endpoints of these intervals, even when $b_n=x_1$. In their interiors it is differentiable. Rolle supplies $t_j\in(a_j,b_j)$ with
$$
             \sum_i d_i(x_i-t_j)^{-1/2}=0 .
$$
These $n$ points are distinct. Put $u=-t$, with translates at $-x_n<\cdots<-x_1$. Since $t_j<b_n\le x_1$, all $-t_j$ lie strictly above the largest translate. The preceding power result at $p=-1/2$ allows at most $n-1$ zeros. This contradiction proves the upper bound for $G$.

## Prescribing the roots

Imposing zeros at any given $n-1$ distinct points means solving $n-1$ homogeneous linear equations in $n$ unknown coefficients. A nonzero solution exists. The upper bound makes these its entire real root set. For any $1\le r<n-1$, use only the first $r+1$ columns of the respective family and choose $r$ zeros on the original ray. The same argument excludes further zeros there. To obtain zero roots, take just the first coefficient nonzero. For $F$ this uses $a_n>a_1$ when $n\ge2$.

## The complex interpretation in the comments

If all square-root signs are permitted independently, the number of distinct complex abscissae can exceed $n$. For $n=5$, take the five shifts $0,1,2,3,4$ and all coefficients one. The product over the sixteen sign patterns with the first sign fixed is
$$
 -1215x^8+19440x^7-112320x^6+259200x^5-78720x^4-476160x^3+348160x^2+204800x+4096.
$$
Its leading coefficient is nonzero modulo 101 and its greatest common divisor with its derivative over $\mathbb F_{101}$ is 1, so it has eight distinct complex roots. At each one some choice of the five square-root values makes the signed sum vanish. The accompanying exact-arithmetic script computes both the product and its coprimality certificate. This example concerns the union over the square-root choices.

More generally, for $m\ge2$ the product over the $2^{m-1}$ representatives of the sign choices is even in each formal radical and has total degree $2^{m-1}$ in those radicals. After replacing their squares by $x-t_j$ it has degree at most $2^{m-2}$. It is a nonzero polynomial for distinct real shifts and a nonzero coefficient vector, since the real result prevents any of the finitely many signed sums from vanishing identically on the open ray. This also gives a bound for the roots of any specified single complex branch, as a subset of the union.
