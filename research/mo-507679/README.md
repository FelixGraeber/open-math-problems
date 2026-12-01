# The 34 proposed vanishing harmonic series

Among the 34 equations posted by Zhi-Wei Sun, 32 hold as written. Equations (16) and (24) have positive sums. In (16) replace \(-\log6\) by \(-3\log6\) after expanding the fraction. In (24) replace \(-5\log2\) inside the numerator by \(-15\log2\). These two changes give 34 vanishing series. Carlo Beenakker's answer to the source proposed parameter differentiation for the first example. The shifted hypergeometric evaluations of Guillera and Rogers and the singular moduli tabulated by Cohen and Guillera furnish the evaluations below. [Original question, equations (1)–(34) and posted answer](https://mathoverflow.net/questions/507679/vanishing-series-involving-harmonic-numbers) · [Guillera–Rogers, Theorem 2](https://arxiv.org/pdf/1206.3981#page=9) · [Cohen–Guillera, §3, table on p. 7](https://arxiv.org/pdf/2101.12592v1#page=7)

## Two incorrect constants

In (16), the harmonic weight is \(3(H_{3n}-H_n)+2(H_{2n}-H_n)\ge0\). Its binomial coefficient and denominator are positive. The printed constant \(2\sqrt6\pi/3-\log6\) is positive, so even the term at \(n=0\) rules out vanishing. The exact residual is \(2\log6\,F_{1/3}(1/2)\simeq3.84241694859\), with \(F\) defined below.

In (24), the exact residual is \((10/3)\log2\,F_{1/6}(-27/512)\simeq2.30220309426\). This is positive because \(F_s(z)={}_2F_1(s/2,(1-s)/2;1;z)^2>0\) on the negative real axis by Euler's integral for the Gauss function.

There is also a direct estimate for (24) that does not require modular forms. The constant \(c=(\sqrt{11}\pi-5\log2)/3\) lies between \(4/3\) and 6, using \(3<\pi<4\), \(3<\sqrt{11}<4\) and \(0<\log2<1\). The \(k\)-th absolute binomial coefficient divided by \(32768^k\) is at most \(16^{-k}\) by \(\binom{m}{j}\le2^m\). The harmonic weight lies in \([0,12k]\). For \(k=j+1\), \(j+1\le2^j\), so the entire tail after the positive constant term has absolute value at most \(\sum_{j\ge0}(18/16)8^{-j}=9/7<4/3\).

## One identity for the four signatures

Let \(s\in\{1/2,1/3,1/4,1/6\}\). Define
\[
 A_s(n)=\frac{(1/2)_n(s)_n(1-s)_n}{(n!)^3},\qquad F_s(z)=\sum_{n\ge0}A_s(n)z^n .
\]
The following table gives the binomial coefficient \(B_n=M^n A_s(n)\), the harmonic factor \(h_n\) used in Sun's question, and its multiplier \(m\).

| \(s\) | \(M\) | \(B_n\) | \(h_n\) | \(m\) |
|---|---:|---|---|---:|
| \(1/2\) | 64 | \(\binom{2n}{n}^3\) | \(H_{2n}-H_n\) | 6 |
| \(1/3\) | 108 | \(\binom{2n}{n}^2\binom{3n}{n}\) | \(3H_{3n}+2H_{2n}-5H_n\) | 1 |
| \(1/4\) | 256 | \(\binom{2n}{n}^2\binom{4n}{2n}\) | \(H_{4n}-H_n\) | 4 |
| \(1/6\) | 1728 | \(\binom{2n}{n}\binom{3n}{n}\binom{6n}{3n}\) | \(2H_{6n}-H_{3n}-H_n\) | 3 |

For a signed denominator \(D\), take the modular parameter \(\tau\) with \(J_N(\tau)=D/M\), where the levels \(N\) corresponding to these four rows are \(4,3,2,1\). Select the cusp branch in Cohen–Guillera's table and put \(R=2\operatorname{Im}\tau\), \(q=e^{2\pi i\tau}\). Then
\[
 \boxed{\displaystyle \sum_{n\ge0}\frac{B_n}{D^n}
       \left(h_n+\frac{\pi R-\log|D|}{m}\right)=0.}\tag{*}
\]

Here is a proof that covers all four signatures and both signs. Put \(z=M/D=1/J_N(\tau)\). For \(0<|z|<1\), differentiate at \(x=0\) the Frobenius family
\[
 |z|^x\sum_{n\ge0}z^n\prod_{j=0}^{n-1}
 \frac{(j+1/2+x)(j+s+x)(j+1-s+x)}{(j+1+x)^3}.
\]
Its derivative is \(Y=F_s\log|z|+\sum_{n\ge0}A_s(n)mh_n z^n\). Indeed \(mh_n\) is the sum over \(0\le j<n\) of
\((j+1/2)^{-1}+(j+s)^{-1}+(j+1-s)^{-1}-3(j+1)^{-1}\), as follows by collecting residue classes in ordinary harmonic sums. The geometric decay permits termwise differentiation. With \(\theta=z\,d/dz\) and \(L=\theta^3-z(\theta+1/2)(\theta+s)(\theta+1-s)\), the series before differentiation is mapped by \(L\) to \(x^3|z|^x\). Therefore \(LY=0\).

Set \(g={}_2F_1(s/2,(1-s)/2;1;z)\). Clausen's identity gives \(g^2=F_s\). The Gauss equation for \(g\) has derivative coefficient \((1-3z/2)/(z(1-z))\) after division by its leading coefficient. Reduction of order supplies a basis \(g,gv\) with \(\theta v=1/(g^2\sqrt{1-z})\). Their symmetric square solves \(L=0\); the products \(g^2,g^2v,g^2v^2\) are linearly independent since \(v\) is nonconstant. By the modular differential identity \(q\,dz/dq=z\sqrt{1-z}F_s(z)\), we can take \(v=\log|q|\) on the positive and negative cusp rays. The cusp expansion \(z=Mq+O(q^2)\) gives \(v=\log|z|-\log M+o(1)\). Hence \(F_s(v+\log M)-Y\) is a solution tending to zero at the cusp. No nonzero linear combination of the three displayed solutions can have that limit. Thus
\[
 \sum_{n\ge0}A_s(n)mh_nz^n=F_s(z)(\log M+\log|q|-\log|z|).
\]
Substitute \(|q|=e^{-\pi R}\) and \(|z|=M/|D|\) to obtain (*). The modular differential identity is equation (2.34) in Guillera; for the levels and explicit modular functions see §§2.2–2.4 of Cohen–Guillera. For the endpoint \(z=-1\) in (2), Stirling gives \(A_s(n)=O(n^{-3/2})\) and \(h_n\) stays bounded. Dominated convergence takes the identity from \(-1<z<0\) to \(-1\). [Guillera, equation (2.34)](https://arxiv.org/pdf/0907.1547#page=7) · [Cohen–Guillera, §§2.2–2.4](https://arxiv.org/pdf/2101.12592v1#page=5)

## Checking each named singular modulus

The entries in each table cell correspond in order to the question numbers at left. The Cohen–Guillera row gives \(J_N(\tau)\) and \(\tau\) exactly, so the table verifies \(D=MJ_N(\tau)\) and \(R^2=4(\operatorname{Im}\tau)^2\) without fitting a numerical parameter. Applying (*) yields every printed constant except the two recorded above. [Cohen–Guillera, 36 CM points](https://arxiv.org/pdf/2101.12592v1#page=7)

| Source equations | Signed \(D\) | \(R^2\) | Cohen–Guillera rows |
|---|---|---|---|
| 1–3 | \(-512,-64,4096\) | \(4,2,7\) | 34, 33, 36 |
| 4–7 | \(648,-1024,48^2,-63^2\) | \(4,5,6,7\) | 18, 12, 19, 13 |
| 8–11 | \(12^4,28^4,-12288,-2^{10}3^4\) | \(10,18,9,13\) | 20, 21, 14, 15 |
| 12–15 | \(-2^{10}21^4,1584^2,396^4,-2^{14}3^4\cdot5\) | \(37,22,58,25\) | 17, 22, 23, 16 |
| 16–19 | \(216,1458,(-12)^3,-8640\) | \(8/3,16/3,17/3,25/3\) | 30, 31, 25, 26 |
| 20–23 | \(15^3,(-48)^3,(-300)^3,-326592\) | \(20/3,41/3,89/3,49/3\) | 32, 27, 29, 28 |
| 24–27 | \(-2^{15},(-15)^3,20^3,54000\) | \(11,7,8,12\) | 2, 1, 8, 9 |
| 28–31 | \(66^3,(-96)^3,-3\cdot160^3,255^3\) | \(16,19,27,28\) | 10, 3, 4, 11 |
| 32–34 | \((-960)^3,(-5280)^3,(-640320)^3\) | \(43,67,163\) | 5, 6, 7 |

The two remaining rows of the Cohen–Guillera table are 24 and 35. They have \(D=-192\) and \(D=256\), respectively, and correspond to the inhomogeneous identities in MathOverflow 507666 and 507693. Formula (*) also gives the normalized real logarithmic derivative asked about in Question 3 of 507693 for all 36 classical convergent tabulated entries. With \(f(x)=B_x D^{-x}\) defined through gamma interpolation, the real part of \(f'(n)/f(n)\) is \(m h_n-\log|D|\). Thus (*) reads \(\operatorname{Re}\sum_{n\ge0}f'(n)=-2\pi\operatorname{Im}\tau\sum_{n\ge0}f(n)\). [MathOverflow 507693](https://mathoverflow.net/questions/507693/ramanujans-pi-series-and-harmonic-numbers)
