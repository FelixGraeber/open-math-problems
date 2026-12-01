# The harmonic Ramanujan sum at 256

The identity in Question 1 follows from the first shifted coefficient of a hypergeometric period. Guillera and Rogers evaluated that coefficient in 2012. The substitution below answers the posted question and keeps the source of the result explicit. [MathOverflow 507693](https://mathoverflow.net/questions/507693/ramanujans-pi-series-and-harmonic-numbers) · [Guillera–Rogers, Theorem 2, equation (22)](https://arxiv.org/pdf/1206.3981#page=9)

Write \(a_n=((1/2)_n/n!)^3\), \(F(z)=\sum_{n\ge0}a_nz^n\), and \(G(z)=\sum_{n\ge0}a_n(H_{2n}-H_n)z^n\). Here \(H_0=0\). Put
\[
 t=(1-\sqrt{1-z})/2,\qquad
 U(t)={}_2F_1(1/2,1/2;1;t),\qquad
 q=\exp[-\pi U(1-t)/U(t)]\quad(0<z<1).
\]
Then
\[
 6G(z)=F(z)\log(64q/z). \tag{1}
\]

To see directly how the published theorem gives (1), set
\[
 y_x(z)=\sum_{n\ge0}\left(\frac{(1/2)_{n+x}}{(1)_{n+x}}\right)^3 z^{n+x}
\]
with the rising factorials continued by the gamma function. The logarithmic derivative in \(x\) of the \(n\)-th summand at zero is
\[
 \log z + 3[\psi(n+1/2)-\psi(n+1)]
 =\log(z/64)+6(H_{2n}-H_n).
\]
This uses the duplication identity at \(1/2\) and the digamma recurrence. The sum can be differentiated term by term on compact subsets of \(0<z<1\), since the geometric factor uniformly dominates the gamma ratios and their derivatives near \(x=0\). Equation (22) in the cited theorem states \(\partial_x y_x(z)|_0=F(z)\log q\) near the origin. Real-analytic continuation along \(0<z<1\) gives (1) on this interval. The elliptic nome convention here corresponds to \(z=4\lambda(q)(1-\lambda(q))\). [Guillera, equation (2.45)](https://arxiv.org/pdf/0907.1547#page=9)

At \(z=1/4\), \(t=(2-\sqrt3)/4=k_3^2\), where \(k_3=\sqrt{2}(\sqrt3-1)/4\) is the order-three singular modulus. The standard singular values in modulus convention are
\[
 \frac{K(\sqrt{1-k_3^2})}{K(k_3)}=\sqrt3,\qquad
 K(k_3)=\frac{3^{1/4}\Gamma(1/3)^3}{2^{7/3}\pi}.
\]
Consequently \(q=e^{-\pi\sqrt3}\). The quadratic transformation and Clausen's identity give \(F(z)=U(t)^2\), and \(U(t)=2K(\sqrt t)/\pi\). It follows that \(F(1/4)=\sqrt3\,\Gamma(1/3)^6/(2^{8/3}\pi^4)\). [Singular modulus and gamma evaluation, equations (3.1), (3.9), (3.11)](https://arxiv.org/pdf/1606.04355#page=6)

Finally \(a_n4^{-n}=\binom{2n}{n}^3/256^n\). Substitution into (1) proves the requested equality
\[
 \boxed{\displaystyle
 \sum_{n=0}^{\infty}(H_{2n}-H_n)\frac{\binom{2n}{n}^3}{256^n}
 =\frac{\log256-\pi\sqrt3}{6}
   \frac{\sqrt3\,\Gamma(1/3)^6}{4\,2^{2/3}\pi^4}.}
\]

## A differential-equation derivation of (1)

Let \(\theta=z\,d/dz\) and \(L=\theta^3-z(\theta+1/2)^3\). Form the auxiliary solution
\[
 B_\epsilon(z)=z^\epsilon\sum_{n\ge0}
 \left[\prod_{j=1}^{n}\frac{j-1/2+\epsilon}{j+\epsilon}\right]^3 z^n.
\]
The successive coefficients cancel in \(LB_\epsilon=\epsilon^3z^\epsilon\). Differentiating at zero shows that \(Y=F\log z+6G\) solves \(LY=0\).

For clarity about the second solution, the Gauss equation for \(u(z)={}_2F_1(1/4,1/4;1;z)\) is
\[
 z(1-z)u''+(1-3z/2)u'-u/16=0 .
\]
Under \(z=4t(1-t)\) this becomes
\(t(1-t)u_{tt}+(1-2t)u_t-u/4=0\); a pair of independent solutions is \(U(t),V(t)=U(1-t)\). The products of two solutions of the first equation solve its symmetric square, which is \(Lw=0\). This follows either by differentiating the products or by substituting the displayed second-order equation three times. In fact, \(U^2,UV,V^2\) form a basis for the third-order equation: their quotient by \(U^2\) gives \(1,V/U,(V/U)^2\), and \(V/U\) is nonconstant. Since the analytic solution of \(Lw=0\) with \(w(0)=1\) is unique by its coefficient recurrence, \(F=U^2\).

It follows that \(W=(\log64)U^2-\pi UV=F\log(64q)\) also solves \(LW=0\). As \(t\) tends to zero, \(U=1+O(t)\), \(V=(1/\pi)\log(16/t)+O(t|\log t|)\), and \(z=4t(1-t)\). Thus \(W-Y\to0\). In the displayed basis any solution tending to zero at the origin has zero coefficients: \(V\) diverges logarithmically and \(U\to 1\). This proves \(Y=W\), which is (1).

The broader question about \(\operatorname{Re}\sum f'(n)\) has the same explanation whenever the normalized period satisfies the shifted coefficient identity and \(q=e^{2\pi i\tau}\). Then \(\operatorname{Re}\log q=-2\pi\operatorname{Im}\tau\). Guillera–Rogers explicitly give that coefficient for three choices of \(s\) in Theorem 2, equations (22), (25), and (28). The proof above treats the registered \(s=1/2,\ z=1/4\) instance. The source's universal quantifier over other series calls for matching their modular parametrizations and branches individually. [Guillera–Rogers](https://arxiv.org/pdf/1206.3981#page=9)
