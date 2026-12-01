# Two hypergeometric families attached to \(x^k-x+1\)

For every integer \(k\ge 3\), both identities proposed by Tito Piezas III hold. Put \(p=k-1\), \(P(x)=x^k-x+1\), and sum over the \(k\) distinct complex roots \(r\) of \(P\). Using the principal logarithm, the identities are

\[
\frac{A_k}{p(p-1)}
=\int_1^\infty\frac{px-k}{P(x)}\,dx
=-\sum_{P(r)=0}r\operatorname{Log}(1-r),
\qquad
\frac{B_k}{k}
=\int_1^\infty\frac{dx}{xP(x)}
=-\sum_{P(r)=0}\frac{\operatorname{Log}(1-r)}{pr-k}.
\]

Here \(A_k,B_k\) have the parameters in the [original question](https://math.stackexchange.com/q/2084716). The first proof below extends Noam D. Elkies's \(k=3\) derivation. The general integral and root sum for the second family were given earlier by Piezas. [Elkies's derivation](https://math.stackexchange.com/a/517115) · [Piezas's general formula](https://math.stackexchange.com/a/2083483)

## The two series

Let \(X_c\) have upper parameters \(1,(c+j)/p\) for \(0\le j<p\), lower parameters \((k+j)/k\) for \(1\le j<k\), and argument \(p^p/k^k\). Thus \(A_k=X_{p-1}\) and \(B_k=X_p\). Write \((b)_m\) for the rising factorial. The identity \(\prod_{j=0}^{d-1}((b+j)/d)_n=d^{-dn}(b)_{dn}\) shows that the \(n\)-th term of \(X_c\) is \(n!(c)_{pn}/(k)_{kn}\). Indeed, completing the lower product adds the omitted factor \((1)_n=n!\). It follows that the two normalized series respectively have terms
\[
a_n=\frac{\Gamma(p(n+1)-1)\,n!}{\Gamma(k(n+1))},
\qquad
b_n=\frac{(p(n+1))!\,n!}{(k(n+1))!}
=\frac{1}{(n+1)\binom{k(n+1)}{n+1}}.
\]
For example \(a_0=1/[p(p-1)]\) and \(b_0=1/k\).

## The two integrals

Set \(h(u)=u^p(1-u)\) on \([0,1]\). Its maximum is \(p^p/k^k<1\). The change of variable \(u=1/x\) turns the two proposed integrals into
\[
I_A=\int_0^1\frac{h'(u)}{u(1-h(u))}\,du,\qquad
I_B=\int_0^1\frac{u^p}{1-h(u)}\,du.
\]
For \(I_A\), integrate by parts with \(L(u)=-\log(1-h(u))\). Since \(L(1)=0\) and \(L(u)/u=O(u^{p-1})\) as \(u\downarrow0\), the boundary term vanishes. Expanding \(L\) and integrating nonnegative terms gives
\[
 I_A=\int_0^1\frac{L(u)}{u^2}\,du
 =\sum_{n=0}^\infty\frac{1}{n+1}
   \int_0^1 u^{p(n+1)-2}(1-u)^{n+1}\,du
 =\sum_{n=0}^\infty a_n.
\]
The last step is Euler's beta integral. For \(I_B\), the geometric series and the same integral give
\[
 I_B=\sum_{n=0}^\infty\int_0^1u^{p(n+1)}(1-u)^n\,du
 =\sum_{n=0}^\infty b_n.
\]
In both cases the interchange follows from monotone convergence. All endpoint integrals are finite since \(p\ge2\) and \(1-h\) is bounded away from zero.

## Residues and the logarithm branch

At every root \(r\), the equation \(r^k=r-1\) yields \(rP'(r)=pr-k\). A repeated root would therefore be \(k/p>1\), whereas \(P(x)\ge1\) for real \(x\ge1\). The residue of \((px-k)/P(x)\) at \(r\) is \(r\). The residue of \(1/[xP(x)]\) there is \(1/(pr-k)\), with an additional residue \(1\) at zero. Each rational function is the sum of the corresponding simple fractions. Both are \(O(x^{-2})\) at infinity, so the sum of the residues in each decomposition is zero.

For \(x\ge1\), the path \(x-r\) either stays off the real axis or lies on its positive half. Thus \(\operatorname{Log}(x-r)\) is a single-valued primitive of \(1/(x-r)\) along the full integration path. As \(R\to\infty\), \(\operatorname{Log}(R-r)=\log R+o(1)\). The \(\log R\) terms cancel by the residue sum and the extra pole at zero contributes \(\log1=0\) at the lower limit. Evaluation at \(x=1\) yields both finite root sums with the stated signs. Conjugate roots contribute conjugate terms.

## Earlier work and the registered statement

- Vladimir Reshetnikov posed the cubic \(A_3\) evaluation in 2013. Elkies derived its integral with the beta function, the logarithm series, and integration by parts. Piezas subsequently wrote the cubic root sum and proposed the formula for all \(k\) in January 2017. The proof above applies Elkies's calculation to \(u^{k-1}(1-u)\). [Original cubic question](https://math.stackexchange.com/q/516263) · [Elkies's proof](https://math.stackexchange.com/a/517115) · [Piezas's cubic root sum](https://math.stackexchange.com/a/2084733) · [Piezas's general question](https://math.stackexchange.com/q/2084716)
- For \(B_k\), Piezas stated the integral and the root sum for every \(k>1\) on 4 January 2017, in response to Mc Cheng. Przemo subsequently derived the general integral and root sum and supplied a generating-function extension. [Piezas's answer](https://math.stackexchange.com/a/2083483) · [Przemo's derivation](https://math.stackexchange.com/a/2425185)
- Piezas posed the \(C_3\) question separately. David H used a beta integral to derive a rational integral for \(C_3\). Piezas's update states the general identity \(k\sum_{n\ge1}\binom{kn}{n}^{-1}=\int_1^\infty P(x)^{-2}\,dx\). [David H's answer](https://math.stackexchange.com/a/2091623) · [Piezas's update](https://math.stackexchange.com/q/2091474)
- The registered Lean statement asks for the individual \(k=3\) coefficient formulas. Frodan reported a successful checker run for that statement on the project board. The all-\(k\) argument here is a mathematical manuscript. [Registered Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mse-2084716.lean) · [Project record](https://lefttosolve.com/p/mse-2084716)

A numerical check for every integer from 3 through 12 independently compares the hypergeometric series, quadrature and the principal-logarithm root sums. The largest observed absolute discrepancy was below \(2\times10^{-15}\). [Reproducible check](mse2084716-check.py)
