# Strict increase of the integral in MathOverflow 439204

With the coefficient $c=1/10$ and the exponential weight $e^{-2s}$ printed in [the question](https://mathoverflow.net/questions/439204), the function $f$ is **strictly increasing and strictly negative throughout $0<x<1$**. The proof below includes a finite reproducible interval-arithmetic certificate. It concerns the specified numerical parameters.

Define

$$
 F(x)=\sum_{n=0}^\infty\frac{(-1/10)^n2^{nx}}{\Gamma(1+nx)}
     = E_x(-2^x/10).
$$

The first equality serves as the definition at both endpoints. For $0<x<1$, the classical spectral representation of $E_x(-t^x)$, with the spectral variable rescaled by $c^{1/x}$, gives

$$
 F(x)=\frac{c}{\pi}\int_0^\infty e^{-2s}\,
 \frac{s^{x-1}\sin(\pi x)}{s^{2x}+2c s^x\cos(\pi x)+c^2}\,ds.
$$

See [Mainardi, equations $2.12$–(2.13)](https://arxiv.org/pdf/1305.0161#page=4). Differentiating the quotient gives exactly the numerator in the question, including the minus sign before the logarithmic term. Thus $f=(\pi/c)F'$. Differentiation under the integral is valid on every compact subinterval of $(0,1)$. If $a\le x\le b<1$, $a>0$, the denominator before squaring is at least $\cos^2(\pi b/2)(s^x+c)^2$. On $0<s\le1$ a dominating function for the differentiated integrand is $C s^{a-1}(1+|\log s|)$, and at infinity the exponential dominates the powers and logarithm.

Let $U_n(x)=(-1/10)^n 2^{nx}/\Gamma(1+nx)$, $y=1+nx$. The exact second derivative is

$$
 U_n''=n^2U_n\{(\log 2-\psi(y))^2-\psi_1(y)\},
$$

where $\psi,\psi_1$ are the digamma and trigamma functions. For $x\in[0,1]$, $n\ge1$, we have $1\le y\le n+1$, $1/\Gamma(y)\le e^2<8$ by the Euler integral on $[1,2]$, $0<\psi_1(y)\le\pi^2/6<2$, and $-1<\psi(y)\le H_n-\gamma\le n$. It follows that each of $|U_n|,|U_n'|,|U_n''|$ is bounded by $48n^4/5^n$. This proves uniform convergence of the differentiated series on the closed interval. From $n=21$ onward the ratio of successive majorants is at most $(22/21)^4/5<1/4$. The omitted part of each series after term 20 consequently has absolute value at most

$$
 T=\frac{4}{3}\frac{48\cdot21^4}{5^{21}}
   =\frac{12446784}{476837158203125}.
$$

The accompanying [certificate](certificate.py) evaluates the first 20 second derivatives by interval Taylor arithmetic. For a closed dyadic cell $I=[j/2^k,(j+1)/2^k]$, it extracts twice the coefficient of $t^2$ from each term evaluated at $I+t$. Arb's interval operations enclose that derivative for **every** point of the cell. The certificate accepts a cell only if the resulting lower bound, after subtracting $T$, exceeds $1/1000$. Otherwise it bisects the cell and requires both children to pass. Starting at $[0,1]$, 3,650 leaf cells suffice, with greatest depth 16. The first-order calculation at $x=1$, adding $T$ to the upper bound, gives $F'(1)<-3/50$.

In particular $f'(x)=(\pi/c)F''(x)>\pi/100$ on $(0,1)$. Since $F'$ is increasing and $F'(1)<0$, the negativity assertion follows as well.

To reproduce the finite certificate, install `python-flint==0.8.0` and run `python certificate.py` with Python assertions enabled. The certificate uses 96-bit Arb ball arithmetic and exact rational arithmetic for the series tail. No random samples or quadratures enter the proof. The spectral representation is prior work. [The earlier discussion by Iosif Pinelis](https://mathoverflow.net/a/438245) suggested checking monotonicity of this integral separately.

The [analytical details](Bridge.md) also give a proof of the sign at the right endpoint using elementary bounds and compare the result with prior work on the fractional order.
