# A quadratic extension of a finite-quotient PID with an ideal class of infinite order

**Theorem.** There is a principal ideal domain $A$ with fraction field $\mathbb Q(t)$ such that every quotient by a nonzero ideal is finite and the integral closure $B$ of $A$ in $\mathbb Q(\sqrt t)$ is free of rank two over $A$. The maximal ideal $(3,\sqrt t-1)B$ has infinite order in $\operatorname{Cl}(B)$.

This answers the existence question in the closing discussion of Alexander Stasinski's paper and in his MathOverflow post. The construction uses pairs of evaluations at opposite $p$-adic units. A separate rational prime detects each possible imbalance between conjugate irreducible factors. [A. Stasinski, *A Uniform Proof of the Finiteness of the Class Group of a Global Field*, American Mathematical Monthly 128 (2021), p. 247](https://doi.org/10.1080/00029890.2021.1855036) · [MathOverflow 351976 (2020)](https://mathoverflow.net/questions/351976)

## 1. Choosing the primes and evaluation points

Take $u$ transcendental over $\mathbb Q$, put $t=u^2$, and set $K=\mathbb Q(t)$ and $L=\mathbb Q(u)$. The involution $\sigma(u)=-u$ of $L$ fixes $K$. Since $u$ satisfies $X^2-t$ and is moved by $\sigma$, the extension has degree two and fixed field $K$.

Let $\mathcal G$ denote the nonconstant primitive irreducible polynomials in $\mathbb Z[u]$ with positive leading coefficient. The operation $g^*(u)=(-1)^{\deg g}g(-u)$ permutes $\mathcal G$. Enumerate its orbits as $O_1,O_2,\ldots$, including the one-element orbits. At each two-element orbit $O_j$, choose one representative $g_j$. We choose a fresh rational prime $q_j\ge 5$ and a residue $r_j\in\mathbb F_{q_j}^{\times}$ such that

1. $g_j(r_j)=0$ and $g_j(-r_j)\ne 0$ modulo $q_j$.
2. For $i<j$ and $h\in O_i$, both $h(r_j)$ and $h(-r_j)$ are nonzero modulo $q_j$.

To see that the choices exist, first observe that a nonconstant polynomial $g\in\mathbb Z[X]$ has a root modulo some prime outside any prescribed finite set $T$. Set $M=\prod_{p\in T}p$, choose $a$ with $c=g(a)\ne0$, and expand $g(a+cMX)/c$. This is a nonconstant polynomial in $1+MX\mathbb Z[X]$. Some integer value has absolute value greater than one, and any prime dividing it lies outside $T$ and divides the corresponding value of $g$.

Apply this observation to $g_j$. Exclude $2,3$, all previously chosen primes, and all primes dividing its leading coefficient or its constant term. Its constant term is nonzero because $u$ belongs to a one-element orbit. Also exclude the prime divisors of $\operatorname{Res}(g_j,g_j^*)$ and of $\operatorname{Res}(g_j,h)$ for every $h$ in every earlier orbit. These finitely many resultants are nonzero because the corresponding polynomials are distinct irreducibles over $\mathbb Q$. A common root modulo a prime forces that prime to divide the resultant. Every root $r_j$ at a remaining prime therefore has the required properties, including avoidance at $-r_j$ because the earlier orbits are closed under $h\mapsto h^*$.

Put $S=\{3\}\cup\{q_j:|O_j|=2\}$. For $q=q_j$, take $\alpha_q\in\mathbb Z_q$ congruent to $r_j$ modulo $q$ and transcendental over $\mathbb Q$. Take $\alpha_3\in 1+3\mathbb Z_3$ transcendental over $\mathbb Q$. These choices exist because every residue ball is uncountable and the elements algebraic over $\mathbb Q$ form a countable set. Each $\alpha_q$ is a unit.

Evaluation at $u=\pm\alpha_q$ gives field embeddings $L\hookrightarrow\mathbb Q_q$. In particular every nonzero polynomial denominator stays nonzero. Write $v_q^\pm(f)=v_q(f(\pm\alpha_q))$, with the usual normalization $v_q(q)=1$ and $v_q(0)=+\infty$. These valuations have the same restriction $w_q$ to $K$. For rational primes $p$, one has $w_q(p)=1$ if $p=q$ and $w_q(p)=0$ otherwise.

**Finite character.** For every $f\in L^\times$, both $v_q^+(f)$ and $v_q^-(f)$ vanish for all but finitely many $q\in S$. Indeed, a fixed polynomial $h\in O_i$ evaluates to a unit at both signs for every auxiliary prime $q_j$ with $j>i$, by condition 2. The remaining places for this polynomial comprise the marked prime $3$ and finitely many auxiliary primes. By unique factorization every $f\in L^\times$ has a factorization $c\prod_{h\in\mathcal G}h^{e_h}$ with $c\in\mathbb Q^\times$ and finitely many nonzero exponents $e_h\in\mathbb Z$. The rational coefficient has nonzero valuation at only finitely many primes. This proves the claim for numerators and denominators alike.

## 2. The base is a PID with finite quotients

Define
$$
 A=\{a\in K:w_q(a)\ge0\text{ for every }q\in S\}.
$$
It contains $\mathbb Z[t]$, so its fraction field is $K$. For every $a\in A\setminus\{0\}$ the finite-character property gives a positive integer
$$
 n(a)=\prod_{q\in S}q^{w_q(a)}.
$$
The valuations on rational primes show that $a/n(a)$ and $n(a)/a$ both belong to $A$. Thus $a$ is associated in $A$ to $n(a)$. If $I$ is a nonzero ideal, it contains $n(a)$ for every nonzero $a\in I$. Write $I\cap\mathbb Z=d\mathbb Z$ with $d>0$. Then $d\in I$ and $d\mid n(a)$ in $\mathbb Z$ for every such $a$, so $I=dA$. This also covers ideals with no a priori finite generating set.

For $q\in S$, $e\ge1$, evaluation at $t=\alpha_q^2$ induces a surjection $A\to\mathbb Z_q/q^e\mathbb Z_q$, since integer representatives lie in $A$. Its kernel is $q^e A$. Indeed a kernel element has $w_q(a)\ge e$, and dividing by $q^e$ preserves integrality at every other chosen place. The powers of distinct rational primes generate pairwise comaximal ideals by Bézout in $\mathbb Z$. The Chinese remainder theorem now gives $A/aA\simeq\mathbb Z/n(a)\mathbb Z$ for every nonzero $a\in A$, including units. In particular the maximal ideals of $A$ are exactly $qA$ for $q\in S$, with residue field $\mathbb F_q$.

## 3. The quadratic extension is a Dedekind domain

Define
$$
 B=\{f\in L:v_q^+(f),v_q^-(f)\ge0\text{ for every }q\in S\}.
$$
It is an intersection of valuation rings of $L$ and hence integrally closed in $L$. Each $f\in L$ has a unique expression $a(t)+u b(t)$ with $a,b\in K$. The evaluations of $a$ and $b$ at $t=\alpha_q^2$ are respectively
$$
 \frac{f(\alpha_q)+f(-\alpha_q)}{2},\qquad
 \frac{f(\alpha_q)-f(-\alpha_q)}{2\alpha_q}.
$$
The denominators are units in $\mathbb Z_q$ since $q$ is odd and $\alpha_q$ is a unit. Thus $f\in B$ implies $a,b\in A$. The converse follows by evaluation. Consequently $B=A\oplus uA=A[u]$, with presentation $A[U]/(U^2-t)$. Its fraction field is $L$. It is integral over $A$, hence is the integral closure of $A$ in $L$ by the integral closedness just proved.

As a finite module over a PID, $B$ is Noetherian. If $\mathfrak p$ is a nonzero prime of $B$, choose $0\ne f\in\mathfrak p$. The involution permutes the two evaluations at each $q$, so $\sigma f\in B$ and $0\ne f\sigma f\in\mathfrak p\cap A$. Its contraction is then a nonzero prime $qA$ of the PID $A$. The domain $B/\mathfrak p$ is a quotient of the finite ring $B/qB$, and thus is a field. Every nonzero prime is therefore maximal. The element $3$ is a nonunit since it has positive valuation at the marked place. Hence $B$ is a Dedekind domain.

## 4. A maximal ideal of infinite order

Let $P=(3,u-1)B$. In $A/3A=\mathbb F_3$ the residue of $t$ is $\alpha_3^2\equiv1$. The presentation in §3 gives $B/P\simeq\mathbb F_3$, so $P$ is maximal and nonzero.

Suppose $P^m=fB$ for $m\ge1$ and $f\in L^\times$. As $P^m\subseteq B$, also $f\in B$. Extend this equality of ideals along each evaluation homomorphism $B\to\mathbb Z_q$. For $q\ne3$, the image of $3$ is a unit. At $q=3$ the positive evaluation sends $P$ to generators of $(3)$, since $\alpha_3\equiv1$, and the negative evaluation sends it to generators of the unit ideal, since $-\alpha_3-1\equiv1$. Extension of ideals commutes with their powers. Writing $\delta_q(f)=v_q^+(f)-v_q^-(f)$, we obtain
$$
 \delta_{q_j}(f)=0\quad (|O_j|=2),\qquad \delta_3(f)=m. \tag{1}
$$

Factor $f=c\prod h^{e_h}$ as in §1. A rational constant contributes zero to every $\delta_q$. A one-element orbit also contributes zero, since its two evaluations agree up to a sign. For each two-element orbit with representative $g$, its contribution is $(e_g-e_{g^*})\delta_q(g)$, because the evaluations of $g^*$ exchange those of $g$ up to sign.

If some pair has unequal exponents, let $j$ be the largest index of such a pair, which exists by finite support. At $q_j$ all earlier polynomial factors have unit evaluations at both signs. All later orbits contribute zero because their exponents agree within each pair. For $g_j$ itself the positive evaluation has strictly positive, finite valuation, and the negative evaluation is a unit by condition 1. It follows that
$$
 \delta_{q_j}(f)=(e_{g_j}-e_{g_j^*})v_{q_j}^+(g_j)\ne0,
$$
contrary to (1). Thus the exponents agree in every pair. But then $\delta_q(f)=0$ at every $q$, including $3$, contrary to $\delta_3(f)=m$. No positive power of $P$ is principal. Its class therefore generates an infinite cyclic subgroup of $\operatorname{Cl}(B)$. $\square$

**The norm condition.** Stasinski's finiteness theorem imposes a quasi-triangle inequality on the base ideal norm. Its failure here is visible already on rational integers. Since $2\notin S$, the two elements $2^{2\cdot3^{k-1}}$ and $-1$ are units of $A$ for every $k\ge1$. Their sum is nonzero and divisible by $3^k$ by Euler's theorem. Thus each summand has ideal norm $1$, while their sum has ideal norm at least $3^k$ by §2.

## Relation to earlier work

Stasinski points to examples of Goldman and Heitmann concerning finite quotients and large class groups, and to the theorem of Leedham-Green on the class groups of quadratic integral closures of PIDs. Clark gives a realization of the latter theorem using elliptic Dedekind domains. Peruginelli studies rings between $\mathbb Z[X]$ and $\mathbb Q[X]$ using evaluations at families of elements of $\mathbb Z_p$ transcendental over $\mathbb Q$. In the construction above the residue-avoidance condition provides finite character in the full rational function field, and the additional choice of a detecting prime for each two-element orbit proves that the marked class survives with infinite order. [Stasinski's discussion and references](https://mathoverflow.net/questions/351976) · [P. L. Clark, *Elliptic Dedekind Domains Revisited*](https://arxiv.org/abs/0805.1082) · [G. Peruginelli, *Polynomial Dedekind domains with finite residue fields of prime characteristic*](https://arxiv.org/abs/2207.04280)
