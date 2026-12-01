## From Migalobe's integral to a derivative in the fractional order

Write $c=1/10$, $t=2$, and $F(\alpha)=E_\alpha(-ct^\alpha)$, where $E_\alpha(z)=\sum_{n\ge0}z^n/\Gamma(1+n\alpha)$. For every $0<\alpha<1$, the integral $f$ in MO-439204 satisfies
$$
f(\alpha)=\frac\pi c F'(\alpha).
$$
In particular strict convexity of this particular $F$ implies the requested strict increase of $f$.

**Proof.** Mainardi's spectral formula, equations (2.12)–(2.13), represents $E_\alpha(-T^\alpha)$ as the Laplace integral of $r^{\alpha-1}\sin(\pi\alpha)/[\pi(r^{2\alpha}+2r^\alpha\cos(\pi\alpha)+1)]$ at time $T$. For *each fixed* $\alpha$ set $T=tc^{1/\alpha}$ and substitute $r=s/c^{1/\alpha}$. This gives
$$
F(\alpha)=\frac c\pi\int_0^\infty e^{-ts}H(\alpha,s)\,ds,\qquad
H(\alpha,s)=\frac{s^{\alpha-1}\sin(\pi\alpha)}{s^{2\alpha}+2c s^\alpha\cos(\pi\alpha)+c^2}.
$$
Writing $u=s^\alpha$, $D=u^2+2cu\cos(\pi\alpha)+c^2$, ordinary differentiation yields
$$
\partial_\alpha H
=\frac{s^{\alpha-1}}{D^2}\left[\pi\cos(\pi\alpha)(u^2+c^2)
-\sin(\pi\alpha)(\log s)(u^2-c^2)+2\pi cu\right].
$$
This gives exactly the numerator, sign, squared denominator, and exponential in the original question. [Mainardi, published paper](https://doi.org/10.3934/dcdsb.2014.19.2267) · [Equations (2.12)–(2.13)](https://arxiv.org/pdf/1305.0161#page=4) · [Migalobe's question](https://mathoverflow.net/questions/439204/monotonicity-of-a-function-defined-by-an-integral)

To justify the differentiation fix $0<a\le\alpha\le b<1$. Since $2cu/(u+c)^2\le1/2$, one has $D\ge\cos^2(\pi b/2)(u+c)^2$. Both $|H|$ and $|\partial_\alpha H|$ are therefore bounded by a constant depending only on $b$ times $(1+|\log s|)s^{\alpha-1}/(u+c)^2$. For $0<s\le1$ this is bounded by $C c^{-2}(1+|\log s|)s^{a-1}$. For $1\le s$ it is bounded by $C(1+\log s)s^{-1-a}$. Both majorants are integrable. Differentiation under the integral follows locally everywhere in $(0,1)$.

### The earlier sign question

Migalobe's preceding question asks whether the very same $f$ is negative. Iosif Pinelis's response explicitly leaves monotonicity to a separate question. It claims $f>0$ near zero, but the printed equation (2) uses $+(s^{2\alpha}-c^2)\log s$ where the source has the opposite sign. Dropping positive terms yields the *negative* of the stated bound. The claimed positive-endpoint behavior is also ruled out by the exact limit below. [Earlier question and answer](https://mathoverflow.net/a/438245)

For $0<c<1$ let $h(v)=t^v/\Gamma(1+v)$. By Stirling's formula and the digamma asymptotic, $h,h'$ are bounded on $[0,\infty)$ for fixed $t>0$. Thus $\sum(-c)^nh(n\alpha)$ and its first differentiated series converge uniformly for $0\le\alpha\le1$. The derivative series gives
$$
f(0+)=-\frac{\pi(\log t+\gamma)}{(1+c)^2}<0\qquad(t=2).
$$
Here $h'(0)=\log t+\gamma$ and $\sum_{n\ge1} n(-c)^n=-c/(1+c)^2$.

There is also an elementary negative upper endpoint. Let $x=ct=1/5$, $L=\log2+\gamma$, $H_n=\sum_{j=1}^n j^{-1}$ and $\operatorname{Ein}(z)=\int_0^z(1-e^{-u})/u\,du$. Since $\psi(1+n)=H_n-\gamma$,
$$
 F'(1-)=\left.\sum_{n\ge1}\frac{nz^n}{n!}(L-H_n)\right|_{z=-x}
 =1-e^{-x}-x e^{-x}\big[L-\operatorname{Ein}(-x)\big].
$$
Indeed $S(z)=\sum H_n z^n/n!$ satisfies $S'-S=(e^z-1)/z$ by $H_{n+1}-H_n=1/(n+1)$ and $S(0)=0$. Thus $S=e^z\operatorname{Ein}(z)$, giving the formula. The inequality $\gamma>1-\log2$ follows from strict increase of $H_n-\log(n+1)$ to $\gamma$; consequently $L>1$. Also $-\operatorname{Ein}(-x)=\int_0^x(e^u-1)/u\,du\ge x$. For $0<x<1/2$,
$$
\frac{e^x-1}{x}\le1+\frac{x}{2(1-x)}<1+x.
$$
This proves $F'(1-)<0$. Once the interval certificate proves $F''>0$, the original integral is strictly increasing and negative throughout $(0,1)$.

### Scope of the literature and formalization

Ashurov and Sulaymonov investigate monotonicity of Mittag–Leffler functions in the order. This concerns the sign of a *first* order-derivative. The closely related *Critical fractional orders and quadratic loss of sensitivity in Mittag–Leffler dynamics*, Theorem 5.2, studies critical orders of $E_\alpha(\lambda t^\alpha)$ for sufficiently small $|\lambda|$ at observation times in $(e^{-\gamma},e^{1-\gamma})$. Our $t=2$ lies beyond that interval. Neither cited theorem supplies the strict positive second derivative throughout $(0,1)$ at the specified numerical parameters. The original author's comment that the parameter could be varied motivates a further question; the proof above and its accompanying certificate settle the displayed pair $(1/10,2)$. [Order monotonicity paper](https://arxiv.org/abs/2501.01724) · [Critical fractional orders, Theorem 5.2](https://jf2.hep.com.cn/736b8ba683a848d99d99e503a3991a58.pdf)
