# Conditional tests for factorial collisions

These arguments motivate the finite checks in [the computation guide](../README.md).
They are informal. Both limiting hypotheses S and R remain unproved.
The computations check selected finite inequalities and examples only.

## 1. A prime-divisor test with an exact finite threshold

For $N\ge4$ put
$$
 W=\prod_{2N<p\le 2N+\lfloor\sqrt N\rfloor}p,\qquad
 H(J)=\gcd\left(W,\prod_{2\le n\le N,\ n\bmod d\in J}(n!-1)\right).
$$
Here and below the window product runs over primes. Use any integer $d\ge2$ and let $h=\omega(H(\mathbb Z/d))$ count distinct primes. Work only when $h>0$. For uniform $j$-element subsets $J$ of the $d$ classes let
$$
 A_j=\mathbb E\,\omega(H(J))/h,\quad B_j=A_{d-j},\quad
 L_j=\frac{A_j+B_j-1}{A_jB_j}\qquad(0<j<d).
$$
The two fractions are positive, since any hit class is selected with positive probability. The numerator is the mean fraction of the $h$ primes hit by **both** products. In particular $0\le L_j\le1$. These statistics use distinct prime support, without estimating valuations, largest prime factors or the distribution of factorial values at individual primes.

Let $c=L_{\lfloor d/2\rfloor}$ and let $\Delta$ be the maximum of $|L_j-c|$ for $\lceil d/4\rceil\le j\le\lfloor d/2\rfloor$. For $d\ge16K$, $K\ge1$ and $c>0$, the following is a finite sufficient test for the existence of a prime having at least $K+1$ hit classes.
$$
 \Delta < \frac{(2K)!\,c^{2K-1}}{16^K[32K(K+1)]^{2K}}. \tag{1}
$$
Such a prime has at least $K+1$ distinct indices $n\in[2,N]$ with $n!\equiv1$. The additional indices $0,1,p-2$ are disjoint from these, so the interval conclusion allowing a singleton holds through $K+3$ blocks.

**Proof.** Suppose each hit prime meets $r_p\le K$ classes. With $(x)_r=x(x-1)\cdots(x-r+1)$ form
$$
 P(z)=\frac1h\sum_{p\mid H(\mathbb Z/d)}\frac{(dz)_{r_p}}{(d)_{r_p}}.
$$
Avoiding the hit classes gives $A_j=1-P(1-j/d)$ and $B_j=1-P(j/d)$ by sampling without replacement. This is exact even when indices coincide modulo $d$. We have $P(1)=1$ and
$P'(1)=h^{-1}\sum_p\sum_{i=0}^{r_p-1}d/(d-i)\ge1$.

Set $T=1-c+cP$. The polynomial has degree at most $K$, $T(1)=1$, and $T'(1)\ge c$. Some complex root $w$ satisfies $|1-w|\le K/c$, since $T'(1)/T(1)$ is the sum of $(1-w)^{-1}$ over its roots with multiplicity. For $G(z)=T(z)T(1-z)-(1-c)$ we have
$$
 G(j/d)=cA_jB_j(c-L_j),\qquad |G(w)|=1-c.
$$
At the middle cut both miss probabilities are at least $4^{-K}$ since each factor in the falling-factorial ratios is at least $1/4$. Thus $1-c=(1-A)(1-B)/(AB)\ge16^{-K}$ there.

Interpolate at the $2K+1$ nodes $x_i=\lfloor d(1/3+i/(6K))\rfloor/d$, $0\le i\le2K$. They lie in $[1/4,3/4]$ and have successive spacing at least $1/(16K)$. Symmetry $L_j=L_{d-j}$ gives $|G(x_i)|\le c\Delta$. Each distance from $w$ to a node is at most $(K+1)/c$. In the Lagrange formula the $i$th denominator has modulus at least $i!(2K-i)!/(16K)^{2K}$. Summing gives
$$
 16^{-K}\le |G(w)|\le c\Delta\, [32K(K+1)/c]^{2K}/(2K)!,
$$
contradicting (1).

**Unresolved input S.** Along a sequence with $d\to\infty$ and $h>0$, show $c>0$ and $\Delta=o(c^a)$ for every fixed positive integer $a$. By (1) this would answer the original question affirmatively. It suffices to have $c$ bounded below by a positive constant and $\Delta\to0$. The criterion concerns balanced splits only, and allows windows containing a vanishing fraction of the available primes. For perspective, a hypothetical limiting distribution of the number of hit classes given a hit, with generating function $(e^{\lambda z}-1)/(e^\lambda-1)$ for $\lambda>0$, gives $L=1-e^{-\lambda}$ for independent thinning. This calculation motivates the ratio. No such law is used.

There are infinitely many nonempty windows. For $n\ge7$ congruent to 1 modulo 6 take any prime divisor $p$ of $n!-1$. Then $p>n$ and $n\ne p-2$ since $n+2$ is composite. Pairing inverses gives $(p-1)!\equiv-1$ and hence
$$
 n!(p-1-n)!\equiv(-1)^{n+1}.
$$
Thus $\min(n,p-1-n)$ is at least two and at most $N=(p-1)/2$, and its factorial is one. This $p=2N+1$ lies in the window. As $n$ grows, so does $p$. No assertion on primes in every short interval is needed.

This argument cannot force even $c>0$ along an unbounded sequence. At $N=8$ only 17 occurs, with just the hit at 5. At $N=10$ only 23 occurs, with hits at 4 and 8. Modulus two merges them and modulus three separates them. Thus nonemptiness alone does not give the needed overlap. Positivity requires at least one prime shared by two **different** classes. The additional flatness condition needs substantially more control. The ratio is a potential target for comparing the supports of products on disjoint progressions.

## 2. A test using separate image sizes at balanced cuts

Use $q=p-1$, $f(n)=n!\bmod p$ for $1\le n\le q$, and $m_y=|f^{-1}(y)|$ for nonzero $y$. For $s\in\mathbb F_p$, $a\ne0$, order the indices by the least residues of $g(n)=a/(s+n)$, with inverse zero defined as zero. Each order extends to a permutation of the whole field. At cut $t$ let $U,V$ be the fractions of the $q$ outputs missing from the image of the indices with $g(n)<\lfloor pt\rfloor$ and those with $g(n)\ge\lfloor pt\rfloor$, respectively.

**Unresolved input R.** Along a sequence $p\to\infty$, for each rational $t\in[1/4,1/2]$ find sets $S_{p,t}$ of distinct parameter pairs of size $\omega(p)$ such that
$$
 \mathbb E_{S_{p,t}}UV-\mathbb E_{S_{p,1/2}}UV\longrightarrow0. \tag{2}
$$
Here $\omega(p)$ denotes a size whose ratio to $p$ tends to infinity. In §1 the function $\omega$ counts prime divisors. The sets may depend on the cut. For example all shifts and the first $\lfloor\sqrt p\rfloor$ slopes would be enough if (2) held. One need not specify the limit of either average. No joint membership counts between the two images are used.

**Why (2) suffices.** Suppose $M_+(p)=\max_y m_y\le K$ and put
$$
 P(z)=q^{-1}\sum_{y\ne0}z^{m_y},\qquad Q(t)=P(t)P(1-t).
$$
Here $P(1)=P'(1)=1$ so by the logarithmic derivative argument there is a root $w$ with $|1-w|\le K$. Convexity in the exponent gives $P(1/2)\ge1/2$. Interpolate $Q(t)-Q(1/2)$ at $t_i=1/4+i/(8K)$ for $0\le i\le 2K$. Its modulus at $w$ is at least $1/4$. The same denominator calculation now gives
$$
 \max_i |Q(t_i)-Q(1/2)| \ \ge\ \eta_K
 =\frac{(2K)!}{4[16K(K+1)]^{2K}}. \tag{3}
$$
For $|S|\ge pR$, $1\le R\le q$, we prove
$$
 \big|\mathbb E_S UV-Q(t)\big|
 \le E_K(R)=\frac6R+2\sqrt{\frac{1+8K(3+\log R)^{2K}}R}. \tag{4}
$$
Taking the minimum $R$ on the finite grid, the observed oscillation plus $2E_K(R)$ is therefore at least $\eta_K$. This contradicts (2) for every fixed cap. It also gives a finite lower-bound test by contraposition. The analytic error bound is large for small primes.

### Proof of (4)

For any distinct field indices $n_1,\ldots,n_r$ and any nonzero vector of frequencies discard the zero coefficients. For the remaining $u\le r$ terms, the rational function $\sum_i h_i/(s+n_i)$ has at most $u-1$ zeros away from its poles. After clearing denominators the numerator does not vanish identically, by evaluation at any pole. Counting the poles as possible additional zeros gives $Z\le2u-1$. The mean over the full parameter set of the additive character with phase $\sum_i h_i g(n_i)$ is $(Z-1)/q$, by summing over nonzero $a$ first. Thus its absolute value is at most $2r/q$.

For either side let $I$ be the indicator of the **opposite** interval in the field. Its mean is $\alpha$. Convolve it with the uniform distribution on $0,\ldots,b-1$ for $b=\lceil p/R\rceil$, obtaining $w$ with the same mean. For each permutation the missing fraction is the average over $y$ of $\prod_{n:f(n)=y} I(g(n))$, with an empty product of one. Replacing $I$ by $w$ changes this average by at most
$$
 q^{-1}\sum_x|w(x)-I(x)|\le (b-1)/q\le 2/R.
$$
Indeed each shift by $j$ changes at most $2j$ entries and products of factors in $[0,1]$ telescope.

With normalized Fourier coefficients $\widehat w(h)=p^{-1}\sum_x w(x)e^{-2\pi i h x/p}$, the sum of absolute coefficients is at most $B=3+\log R$. For least positive absolute frequency $l$, the geometric series and $\sin(\pi l/p)\ge2l/p$ give the bound $(2l)^{-1}\min(1,p/(2bl))$. Pair both signs, sum $1/l$ through $\lfloor R\rfloor$ and bound the remaining series by $R/(2\lfloor R\rfloor)\le1$. The zero mode contributes at most one.

Let $X$ be the smoothed missing fraction. For the full set of parameters, Fourier expansion of each product and the frequency bound give
$$
 |\mathbb E X-P(\alpha)|\le 2K B^K/q,\quad
 |\mathbb E X^2-P(\alpha)^2|\le(1+4K B^{2K})/q.
$$
The second bound uses disjoint fibers for unequal outputs and a total error at most $1/q$ on the diagonal. Consequently $\mathbb E(X-P(\alpha))^2\le(1+8K B^{2K})/q$. Restricting to $S$ multiplies the mean square by at most $q/R$. Cauchy–Schwarz bounds the mean absolute deviation. The rounding error is at most $1/p$ since $P'\le1$ on $[0,1]$. Applying the resulting bound to each factor of $UV$ proves (4).

**What this leaves open.** The order calculation applies to every function of $q$ indices into $q$ outputs. A bijection gives $P(z)=z$ and oscillation $1/16$ between quarter and half cuts. Relabeling its outputs cannot change these image sizes. Proving (2) requires a factorial-specific estimate. In particular a total of $o(p)$ repeated occurrences beyond the first in each fiber would force that same bijection profile up to $o(1)$ uniformly, contradicting (2). Conversely flatness does not specify a Poisson law even at the level of generating functions. For $\phi=(1+\sqrt5)/2$ the function
$$
 P(z)=\frac{\phi}{\phi+1}\frac{\phi+z}{\phi+1-z}
$$
has positive Taylor coefficients, $P(1)=P'(1)=1$ and $P(t)P(1-t)=P(0)$ identically. It has a pole and is not an exponential. These are sufficient tests. Unbounded multiplicities by themselves need not force flatness for abstract arrays, as changing $\lfloor\sqrt q\rfloor$ entries of a bijection to one common value shows.

## 3. Exact small test and the negative direction

For distinct inputs the pair of ordered labels is uniform over distinct outputs. For two nonzero different labels their ratio uniquely fixes $s$, then either label fixes $a$. A zero label forces that input to be the pole and the other determines $a$. Thus at an integer cut $2\le j<p$, with $D$ missing outputs in the entire image, the raw sum of **numbers** missing on the left over the $pq$ masks satisfies
$$
 \sum_{a,s} qU \ge q^2(p-j)+D j(j-1),
 \quad\text{with strict inequality exactly when }M_+(p)\ge3.
$$
To see this, a fiber of size $m>0$ with $x$ selected contributes $(x-1)_+$ duplicates, at least $x(x-1)/m$. Its expected contribution is therefore at least $(m-1)j(j-1)/(pq)$ and $\sum_{m_y>0}(m_y-1)=D$. The expected number selected is $qj/p$. Equality holds for every $m\le2$. If $m\ge3$, send a first input to the pole and two others to $u,cu$ with $c\ne0,1$. Varying $a$ lets $u$ range over the nonzero field. The set $\{1,\ldots,j-1\}$ cannot be invariant under multiplication by $c$, since its sum $j(j-1)/2$ is nonzero modulo the odd prime. Thus some mask gives $2\le x<m$, a strict gain. This is a finite diagnostic for one step. Pair uniformity alone gives no such identity at every order.

For a negative answer we need an absolute cap on $M_0$, the largest multiplicity including index zero. Consider a full fiber at residue $y$ with $m$ indices. Write $c_d$ for the number of its pairs at positive distance $d$. For $d<p$, every lower index is a root of the monic degree-$d$ polynomial $\prod_{i=1}^d(X+i)-1$, whence $c_d\le d$. For even $d$ reflection of both indices preserves equality. When $y^4\ne1$, the reflected value $\pm1/y$ differs from $y$, so the reflected pairs give another $c_d$ distinct roots. Hence $2c_d\le d$ in this case.

Slide a length-$H$ window across the indices, including the $H-1$ overhangs on each side so that each index is counted $H$ times. The $p+H-1$ counts have sum $mH$ and square sum
$$
 mH+2\sum_{d=1}^{H-1}(H-d)c_d.
$$
Cauchy–Schwarz bounds this below by $(mH)^2/(p+H-1)$. For $1\le H\le p$ it is at most $mH+H(H^2-1)/3$, improved to $mH+H^3/4$ if $H$ is even and $y^4\ne1$, by summing the even-distance saving $H(H^2-4)/12$. Taking $H$ near $p^{1/3}$ gives only $O(p^{2/3})$. Even all these packing inequalities together admit formal sizes $m\le\sqrt p$ as $p$ grows. Indeed for $H\le\sqrt p$ the term $mH$ alone suffices and for $H>\sqrt p$ the cubic term dominates $H^2$ once $p\ge16$. This is an obstruction to deriving a cap from the displayed bounds alone.
