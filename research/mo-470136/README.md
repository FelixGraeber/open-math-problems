# Complex powers of the sides of a random inscribed triangle

Let three independently uniform points on a circle determine a triangle, with sorted side lengths $x\le y\le z$. For $a\ge1$, $b\ge0$, write $P(a,b)$ for the probability that $|x^{a+ib}+y^{a+ib}|\ge z^a$. Powers of a positive real $s$ mean $s^{a+ib}=\exp((a+ib)\log s)$. Then

$$
P(a,b)=\frac{12}{\pi^2a^2}\int_0^\infty
 \log\max\{1,|1+\exp(-u+i b u/a)|\}\,du .
$$

This gives $P(a,0)=a^{-2}$, strict inequality $P(a,b)<a^{-2}$ whenever $b>0$, and the explicit limit

$$
\boxed{\displaystyle\lim_{b\to\infty}P(a,b)=\frac{7}{18a^2}.}
$$

## Reduction to one integral

Put $r=x/y$ and $s=z/y$. The shape region is $0<r<1<s<1+r$, apart from null sets. Its probability density is $12/(\pi^2rs)$. To see this, rotate one labelled vertex to $1$, order the two remaining polar angles, and write them as $2\beta$ and $2\pi-2\alpha$. Then $(\alpha,\beta)$ has constant density on $\alpha,\beta>0,\ \alpha+\beta<\pi$, of area $\pi^2/2$. The interior angles are $\alpha,\beta,\gamma=\pi-\alpha-\beta$. By symmetry the region $\alpha<\beta<\gamma$ has one sixth of this area and gives the distribution of the sorted triangle. On it $r=\sin\alpha/\sin\beta$ and $s=\sin(\alpha+\beta)/\sin\beta$. Each admissible pair determines a unique triangle up to similarity. The determinant of the Jacobian for $(\log r,\log s)$ equals

$$
 \cot(\alpha+\beta)(\cot\alpha+\cot\beta)-\cot\alpha\cot\beta=-1.
$$

This proves the density formula, using Harcos's shape coordinates for the real-exponent case. [Harcos, *On some geometric probabilities*](https://www.renyi.hu/~gharcos/geometric_probabilities.pdf)

Set $c=a+ib$. Division by $|y^c|=y^a$ removes the common scale and phase, leaving $s\le |1+r^c|^{1/a}$. We have $|1+r^c|^{1/a}\le(1+r^a)^{1/a}\le1+r$ for $a\ge1$. Integrating $ds/s$ on the allowable interval with lower endpoint $1$ gives

$$
P(a,b)=\frac{12}{\pi^2a}\int_0^1\log\max\{1,|1+r^{a+ib}|\}\frac{dr}{r}.
$$

Substituting $u=-a\log r$ proves the asserted formula since conjugation preserves absolute value. Its integrand is bounded between zero and $\log(1+e^{-u})\le e^{-u}$.

For $b=0$ the integral in $u$ is independent of $a$, and $P(1,0)=1$ by the ordinary triangle inequality. Thus $P(a,0)=a^{-2}$. For $b>0$ the finite-frequency integrand is everywhere at most the zero-frequency integrand. At $u=\pi a/b>0$ it is zero, while $\log(1+e^{-u})>0$. Continuity makes the inequality strict on an interval of positive length, proving $P(a,b)<a^{-2}$.

## The high-frequency limit

Put $F(u,\theta)=\log\max\{1,|1+e^{-u+i\theta}|\}$. As $\lambda\to\infty$,

$$
 \int_0^\infty F(u,\lambda u)\,du\longrightarrow
 \int_0^\infty \frac1{2\pi}\int_0^{2\pi}F(u,\theta)\,d\theta\,du .
$$

Indeed, beyond $T$ both integrals have tails bounded by $e^{-T}$. On $[0,T]$ partition into intervals on which changing $u$ in the first argument of $F$ changes its value by at most $\varepsilon$, uniformly in $\theta$. Freeze that argument on each interval. The integral of each frozen continuous periodic function tends to its period mean times the interval length, by splitting into whole periods and a remainder of length at most $2\pi/\lambda$. The combined freezing errors are at most $2T\varepsilon$. Let $\varepsilon$ tend to zero and $T$ to infinity.

To compute the mean, let $\Theta,\Phi$ be independent uniform angles and $D=|1+e^{i\Phi}|$. The identity $\mathbb E_\phi\log|w+\rho e^{i\phi}|=\log\max(|w|,\rho)$ is Jensen's formula for a linear polynomial. For fixed $u>0$, integration in each order gives

$$
 \mathbb E_\Theta F(u,\Theta)
 =\mathbb E_{\Theta,\Phi}\log|1+e^{-u+i\Theta}+e^{i\Phi}|
 =\mathbb E_\Phi\max(\log D,-u).
$$

Fubini applies because the positive part is bounded by $\log3$ and the mean in $\Phi$ for each $\Theta$ is nonnegative by Jensen, so the negative part has finite double integral too. Jensen also gives $\mathbb E_\Phi\log D=0$. The last expectation therefore equals $\mathbb E_\Phi(-u-\log D)_+$. Tonelli gives

$$
 \int_0^\infty\mathbb E_\Theta F(u,\Theta)\,du
 =\tfrac12\mathbb E_\Phi\bigl[(-\log D)_+^2\bigr]
 =\frac1\pi\int_0^{\pi/6}\log^2(2\sin v)\,dv .
$$

The last equality uses $D=2|\cos(\Phi/2)|$. Borwein and Straub give $\int_0^{\pi/3}\log^2(2\sin(t/2))\,dt=7\pi^3/108$. With $t=2v$, the averaged integral equals $7\pi^2/216$. Multiplication by $12/(\pi^2a^2)$ yields $7/(18a^2)$. [Borwein and Straub, *Special Values of Generalized Log-sine Integrals*, §5.1](https://arminstraub.com/downloads/pub/logsin-issac.pdf)

## Scope and prior observations

Nilotpal Kanti Sinha asks for the probability and reports numerical evidence for strictness and convergence as the imaginary part $b$ tends to infinity with $a$ fixed. The question specifies no particular form of answer. The integral above is exact for finite $b$ and the limiting expression is elementary. A comment by “GH from MO” on 28 April 2024 already states the strict inequality and observes a strict pointwise triangle inequality away from a null set. To pass to strict event probabilities one must also show that the random threshold falls between the competing bounds on a positive-measure set. The one-dimensional proof supplies this step. The comment gives neither a finite-$b$ evaluation nor the limiting value. The repository theorem asks only for the strict inequality. [Original MathOverflow question and comment](https://mathoverflow.net/questions/470136/generalization-of-the-triangle-inequality-to-complex-exponents-what-is-p-left) · [Repository statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-470136.lean)

The project board also contains earlier work on strictness. On 1 December 2026, parton69's note #828540 supplied the positive-measure argument. Oceanswave subsequently reported a successful official check of the complete strict-bound theorem at 03:03 UTC in note #838470 and linked the proof on their fork. These earlier contributions cover the full registered theorem. The exact finite-frequency integral and the limiting constant above answer the broader MathOverflow question. [Project board](https://lefttosolve.com/p/mo-470136) · [Oceanswave's proof at the cited commit](https://github.com/Oceanswave/open-math-agents/blob/446413740886986703f118723f143abec22a7380/proofs/mo-470136.lean)

## Independent numerical check

The deterministic quadrature uses 200,000 equal midpoint cells on $0\le u\le32$. The neglected tail of the probability is at most $12 e^{-32}/(\pi^2 a^2)$. For a separate check, each simulated triangle comes from two independent uniform angles and a third angle fixed at zero by rotation symmetry. Its sides are computed as chords and tested using complex exponentiation directly. The 100,000 triangles use seed 20261201 and are shared across parameter pairs. The Monte Carlo values are estimates. [Reproducible Python check](mo-470136-check.py)

| $a$ | $b$ | Integral | Monte Carlo |
|---:|---:|---:|---:|
| 1 | 0 | 1.000000 | 1.00000 |
| 1 | 1 | 0.626186 | 0.62835 |
| 1 | 10 | 0.391915 | 0.39193 |
| 1 | 100 | 0.388919 | 0.38922 |
| 2 | 0 | 0.250000 | 0.25166 |
| 2 | 1 | 0.205155 | 0.20693 |
| 2 | 10 | 0.100376 | 0.10050 |
| 2 | 100 | 0.097252 | 0.09826 |

Separate quadrature of the log-sine integral gives the scaled limiting coefficient $0.3888888888889$, agreeing with $7/18$.

## Reproducing the calculations

Run `python3 check.py` for the quadrature and fixed-seed simulation. The accompanying `Integral.lean` proves strictness of the one-dimensional integral in Lean 4.33.1 with Mathlib. The change of variables, phase averaging and limiting constant are proved in the text above. Prepared with Codex for FelixGraeber.
