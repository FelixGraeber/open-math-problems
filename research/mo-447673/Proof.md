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

### The sharp bound when all complex square-root choices are allowed

Fix $n\ge 2$ pairwise distinct complex shifts $a_1,\ldots,a_n$. Count $x\in\mathbb C$ whenever there is a choice of one square root of each $x-a_i$ for which the sum vanishes. Richard Stanley's sign-product argument in the original comments gives the upper bound $d=2^{n-2}$. For every such choice of shifts, generic coefficients attain exactly $d$ distinct complex abscissae. The exceptional coefficient vectors lie in the zero set of a nonzero polynomial. This also holds for generic real coefficient vectors.

To prove sharpness, initially treat the coefficients $k_1,\ldots,k_n$ as indeterminates. Put $K=\mathbb C(x)$, let $r_i^2=x-a_i$, and form
$$
 P(x,k)=\prod_{\substack{\epsilon_i\in\{1,-1\}\\ \epsilon_1=1}}
       \left(\sum_{i=1}^n \epsilon_i k_i r_i\right).
$$
Every sign change of the radicals permutes the factors up to sign. Flipping the first radical contributes a minus sign to all $2^{n-1}$ factors after renormalization, with total sign $+1$. Thus the product, even as a formal polynomial in independent $r_i$, contains only even powers of each radical. It is homogeneous of degree $2^{n-1}$ in the radicals, so substituting $r_i^2=x-a_i$ gives $P\in\mathbb C[x,k_1,\ldots,k_n]$ with $\deg_x P\le d$. For each $i$ the coefficient of the pure monomial $k_i^{2^{n-1}}$ is $\pm(x-a_i)^d$. In particular $\deg_x P=d$ before specialization.

The square classes of the $x-a_i$ in $K^\times/(K^\times)^2$ are independent because a product over a nonempty subset has a simple zero at every shift in that subset, whereas a square has even order there. Consequently the multiquadratic extension $E=K(r_1,\ldots,r_n)$ has all $2^n$ independent sign changes as Galois automorphisms. In $E[k_1,\ldots,k_n]$ the displayed linear factors are pairwise nonproportional, since their first coefficients all equal $r_1$. The Galois group acts transitively on their classes up to scalar. Any factor over $K$ would therefore select a Galois-invariant subset of those classes, which can only be empty or the full set. This proves irreducibility in $K[k_1,\ldots,k_n]$.

The displayed pure coefficients have greatest common divisor $1$ in $\mathbb C[x]$, so Gauss's lemma gives irreducibility in $\mathbb C[x,k_1,\ldots,k_n]$. Regarding $x$ as the variable now, this irreducible polynomial of positive $x$-degree has no nonconstant factor depending only on $k$. Another application of Gauss's lemma makes it irreducible in $\mathbb C(k_1,\ldots,k_n)[x]$. Characteristic zero makes it separable. Its $x$-leading coefficient and discriminant are therefore nonzero polynomials in $k$. Wherever their product is nonzero, the specialized polynomial has $d$ distinct roots. Such specializations exist in $\mathbb R^n$ as well, because a nonzero complex polynomial cannot vanish on all of $\mathbb R^n$.

At every particular $x$, evaluating the displayed product at any chosen roots of $x-a_i$ tests all sign choices modulo a simultaneous sign change. Therefore its polynomial zeros are exactly the multivalued abscissae in question. For arbitrary nonzero constant coefficient vectors the product cannot vanish identically because the distinct radicals $r_i$ are linearly independent over $K$ (apply the individual sign changes to any putative relation). This proves the upper bound even at exceptional specializations. For a single fixed analytic determination on a prescribed domain, its zeros form a subset of those abscissae. The sharp count above concerns their union over all choices.
