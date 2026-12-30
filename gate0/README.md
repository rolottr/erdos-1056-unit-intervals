# Finite checks for Erdős #1056

Run `./verify.sh` from the repository root. Every result here is computational.
The Lean theorems have the same scope as in v0.1.0. Neither a uniform bound
nor an unbounded family follows from these calculations.

## How long can a chain be?

Write $M_0(p)$ for the largest number of equal residues among
$0!,\ldots,(p-1)!$ modulo a prime $p$. Write $M_+(p)$ for the same maximum
starting at $1!$. In a common residue class, consecutive selected indices
$x<y$ give the interval $[x+1,y+1)$ of product one. Conversely a chain
cannot cross a multiple of $p$. Translate it into $[1,p]$ and subtract
one from each boundary to obtain equal factorials. So the longest chain
has $M_0-1$ intervals. Removing index zero loses at most one, and forces
every gap to be at least two because $(x+1)!/x!$ equals one only at $x=0$
in the allowed range. For example $[1,2),[2,4)$ work modulo 5, while the
first two-block chain without a singleton occurs modulo 11.

[census.cpp](census.cpp) sieves the odd primes and counts residues
incrementally, first for positive indices and then adding $0!$. It checks
Wilson's endpoint for every prime. The census rejects any peak above 13. A separate
check on each increment prevents byte overflow, including in the sample runs. Each product $x$ is less than $2^{64}$,
so multiplying by $\lfloor 2^{64}/p\rfloor$ and taking the high word
underestimates $\lfloor x/p\rfloor$ by at most one. A conditional
subtraction gives the exact remainder.

The [expected output](census.txt) uses two different ranges.

* Through **2,200,000**, the record lines give each successive new peak
  under each convention. The totals count 162,661 odd primes,
  171,740,398,595 indices including zero, 17 primes with $M_0=13$
  and 10 with $M_+=13$. Both maxima stay below 14. The omitted prime 2
  has only two indices, so it cannot change the 13-interval bound.
* For **5 through 2,000,000**, the four histograms start at multiplicity
  zero. The first two count primes by $M_0$ and $M_+$ respectively.
  The last two count nonzero residues by full-index multiplicity, split
  into $y^4\ne1$ and $y^4=1$. The latter are $\pm1$ and, when $p\equiv1$
  modulo 4, the two signs of $((p-1)/2)!$. The check finds seven and five
  residues of multiplicity 13 respectively. These frequencies do not
  establish a distribution law.

The [sample certificate](samples.txt) contains nine additional rows. Each
gives a count of primes, then two histograms indexed from 0 to 17 for
$M_0$ and $M_+$ in that order. The sample definitions below use primes
between 5 and 20,000,000 unless a narrower range is specified.

1. Every 500th prime above 2,000,000, starting with the first.
2. Three rows for primes with $p-1$ having no prime factor exceeding
   3, 5 and 7 respectively.
3. All safe primes through 2,000,000, then those with zero-based rank
   divisible by 100 in the entire safe-prime list.
4. Two rows for $p\ge61$ with at least one or at least two indices
   $2\le m\le60$ satisfying $m!\equiv\pm1\pmod p$.
5. Primes through 50,000 whose Wilson quotient modulo $p$ has a
   representative of absolute value at most 10.
6. All primes from 10,426,000 through 10,430,000.

The final nine rows list individual primes and their two maxima. These
include Andersen's and Lee's primes. Samples above 2,200,000 give no
exhaustive lower bound.

[collisions.py](collisions.py) checks explicit examples directly, including
13 equal indices at 540307, 1239971, 1260401 and 1285969. It also checks
the singleton criterion through 500 and Wilson reflection through 4000.
Its small polynomial and factorial gcd tests cover 64 adjacent pairs of
widths and 561 pairs of indices. In the latter test the restriction
$p\le2b+1$ is checked only for gcd primes above 23. Indeed
$\gcd(4!-1,8!-1)=23>17$.

## Choosing the widths first

For positive widths $d_i$ let $s_i$ be their partial sums with $s_0=0$.
Set $f_i(X)=\prod_{s_{i-1}<j\le s_i}(X+j)-1$.
A common root in the prime field specifies a valid starting shift.
A common root in an extension field alone does not. For example, widths
$(2,2)$ have a common irreducible quadratic modulo two. For $(7,3,4)$
the pairwise resultants have gcd 23, yet the three polynomials have no
common root there.

[widths/verify.py](widths/verify.py) reduces modulo a shortest monic
generator, spans the ideal with successive shifts of the other generators
and eliminates integer rows from highest degree down. The constant pivot
$N$ generates the integers in the ideal. A linear row $LX+c$ with
positive least slope gives $L\mid N$ and $L\mid c$ by eliminating $X$
against $NX$. Thus with $m=-c/L$, every $Lf_i(m)$ lies in the ideal,
as $L(X-m)$ does. If $N/L>1$, any prime divisor of that quotient works
at $m$. This is a sufficient test. The complete prime-field check takes
the gcd of the reductions with $X^p-X$ at primes dividing the pairwise
resultant gcd. It also counts roots directly for candidate primes up to 101.

The [small certificate](widths/constants.json) counts ordered tuples
with every width between 1 and 4. The columns count tuples, never roots.

| Blocks | Total | Pair gcd > 1 | N > 1 | Prime dividing N above span | Prime-field solution | N/L > 1 |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 16 | 12 | 12 | 11 | 11 | 11 |
| 3 | 64 | 12 | 12 | 3 | 3 | 3 |
| 4 | 256 | 18 | 18 | 1 | 1 | 1 |
| 5 | 1024 | 33 | 33 | 0 | 0 | 0 |

[widths/families.py](widths/families.py) uses a second integer elimination
routine in [centered.py](centered.py). Its columns count all tuples, those
for which stripping all prime factors shared with every width leaves 1,
and those with prime-field solutions. A prime dividing all widths cannot
work since each block contains a multiple of it. Of 1,331 triples of widths
2 through 12, 14 work. No quadruple with widths 2 through 8 or quintuple
with widths 2 through 5 works. The checker also tests equal widths,
progressions and even palindromes. Among the 125 five-block palindromes
with even widths through 10, exactly two retain an extra factor of 3,
$(2,10,2,10,2)$ and $(10,2,10,2,10)$. Both have a quadratic common
factor modulo 3 with no prime-field root.

For even $t$ put $A_t=(2t-1)!!-2^t$. Among all 11,175 pairs of even
indices from 2 through 300, exactly five gcds exceed one. They are the
distinct primes 311, 331, 359, 439 and 971. For each pair $a<b$ the
checker verifies four unit products at the factorial indices
$m-b,m-a,m,m+a,m+b$ with $m=(p-1)/2$.

## Two complementary sets of indices

The [C++ probe](cuts/probe.cpp) and [Python replay](cuts/verify_1056_r1.py)
must independently reproduce [968 rows](cuts/witness.txt) byte for byte.
They share definitions, domains and the published Lee indices.

| Row | Meaning |
|---|---|
| F | Prime, positive and full maxima, least maximizing full residue, then its indices. All primes through 257 plus 599, 3011, 52163. |
| C | Prime, slope limit, cut, then sums of missing counts on each side and of their products. There are 683 cuts across the two slope ranges through prime 47. |
| Z | Prime, tuple length, number of normalized frequency choices including the tuples, and largest zero count. There are 18,675 cases through prime 11. |
| S | Window parameter, modulus, number of hit primes, then total hits by subset size. There are 53 nonempty windows with four moduli each. |
| W | Prime, common residue and Lee's 17 factorial indices for 16 intervals. |

The cut test orders positive indices by $a/(n+s)$ modulo $p$ with inverse
zero set to zero. It takes all shifts and slopes from 1 through either
$\lfloor\sqrt p\rfloor$ or $p-1$. A cut separates labels below $j$ from the
rest. For the full set of slopes, write $D$ for the number of missing
nonzero factorial residues and $q=p-1$. The summed left missing count
at $2\le j<p$ is compared with $q^2(p-j)+Dj(j-1)$. The excess is positive
exactly when the positive maximum is at least three in these tests.
At the middle cuts for 11 and 17 the excesses are 12 and 90.

The support test uses primes in $(2N,2N+\lfloor\sqrt N\rfloor]$ that
divide some $n!-1$ for $2\le n\le N$, with $4\le N\le128$. It groups $n$
modulo 2, 3, 5 or 7 and compares direct hits with gcds of products over
subsets of classes. The [conditional arguments](cuts/criteria.md) explain
what stronger estimates would suffice. Those estimates remain open.

For [Lee's example](https://github.com/Paulee314/erdos1056), C++ multiplies
directly. Python uses Wilson reflection and polynomial interpolation on
blocks of 4096 factors. The two results agree at residue 140320727 modulo
169916011. The computation checks existence only.

## Fault controls

[run.sh](run.sh) expects rejection with exit code 10 and a matching
diagnostic for each deliberately bad case. These include a wrong maximum,
a false cap, changed and repeated endpoints, a composite modulus, a zero
factor, an incorrect least prime and an excessively tight numerical bound.
Positive cases must also succeed. The fixed certificates and their script
digests are compared on each run.
