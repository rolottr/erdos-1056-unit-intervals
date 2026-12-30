# Prior work on Erdős #1056

All links and search results below refer to the **2026-12-30 UTC** release check.
The general question remains open in the sources checked. This is a survey of
reported work, not an independent review of every proof or a priority claim.

## Statement and trackers

* [T. F. Bloom's catalogue](https://www.erdosproblems.com/1056) cites Guy,
  *Unsolved Problems in Number Theory*, 3rd ed. (2004), A15. Erdős's 1979
  example uses 11 for two intervals. Andrzej Mąkowski (1983) gives three
  intervals at 17. Noll and Simmons asked about arbitrarily many equal
  factorials. The catalogue had no proof exposition or archived proof claim.
* [Erdős Ledger API](https://erdosledger.com/api/problems/1056), release
  `9bb162059bdbf36ddfdc4f097f2b4684fc78dcbc` dated **2026-12-26**, marked
  both the problem and its sole part open. Its four claims concern the two
  examples above, Andersen's finite records and the tetrad construction.
  The eight reports include duplicate listings for two projects.
* [Erdős Problems AI](https://erdosproblems.ai/wiki/problems/diophantine_problems/E1056)
  and its [problem page](https://erdosproblems.ai/problems/1056) list four claims and an open problem. It explains the distinction
  between allowing the interval containing only 1 and requiring longer blocks.
* [Erdős Problem a Day](https://erdosproblemaday.com/problem/1056) lists OPEN.
  [MathMining](https://mathmining.xyz/) likewise shows open metadata and
  the same two partial submissions. [Martini, 2026-12-20](https://erdosproblemaday.com/submission/zyruxb)
  is the earlier release here, marked partial. [Juan Rusakiewicz, 2026-12-23](https://erdosproblemaday.com/submission/h2mzrc)
  is marked verified for a **partial** upper bound using short collisions.
* Palomar Registry searches for [1056](https://data.palomar-registry.org/api/v1/results?q=1056)
  and [erdos 1056](https://data.palomar-registry.org/api/v1/results?q=erdos%201056)
  returned no entries at revision 4680. Search coverage depends on indexing.

## Formal statements and open changes

The [Formal Conjectures file at 384a0d0](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/1056.lean)
has SHA-256 `b261c97ce0276438362f63127fb643c03d99d23ae17f216432cda47ca2f804c9`.
Both the main and Noll–Simmons questions carry the research-open label.
The file proves cases 2, 3 and 4 through 6. AItoBit contributed cases 4 through 6 on 2026-12-15 in
[PR #10564](https://github.com/google-deepmind/formal-conjectures/pull/10564).
Of 2,511 open pull requests examined by changed path, only
[PR #4198](https://github.com/google-deepmind/formal-conjectures/pull/4198)
touched this file. Its patch changes an import and moves `open Nat`.
This live comparison leaves the original statement provenance in NOTICE intact.

The [audit directory at f8283af](https://github.com/BoltonBailey/formal-conjectures-ai-review/tree/f8283af4375fe25618d75b115a5e95e4513fb7dc/audits/FormalConjectures/ErdosProblems/1056)
contains four severity-1 records for the two questions and cases 2 and 3.
They address statement alignment and the examples. Neither open PR
([#2](https://github.com/BoltonBailey/formal-conjectures-ai-review/pull/2),
[#4](https://github.com/BoltonBailey/formal-conjectures-ai-review/pull/4))
changed this directory. Open-PR lists are moving snapshots.

## Numerical precedents and related arguments

[OEIS A060427](https://oeis.org/A060427/b060427.txt) lists the least primes
for the positive-index convention through 16. Jens Kruse Andersen's
[Prime Puzzles 27](https://www.primepuzzles.net/problems/prob_027.htm)
entry of 2007-05-04 reaches 14. [Paul J. Lee](https://github.com/Paulee314/erdos1056)
reports 15 and 16 at 34,614,961 and 169,916,011 (Ledger date 2026-10-30).
The 17 indices in the new dual replay are Lee's. [David Balsa's census](https://github.com/davidbp87-droid/erdos-1056-K-census-1e6)
covers the full-index maximum through one million, including the three
13-fold hits at 52,163, 540,307 and 778,699.

[Octavio A. Agustín-Aquino and José Hernández Santiago](https://github.com/octavioalberto/tetrads)
give infinitely many primes with four positive factorial indices of residue
one (2026-06-03). Adding index zero gives a fifth. Yi Yu's 2026-12-01
notes report [length bounds](https://zenodo.org/records/24730214),
[infinitude](https://zenodo.org/records/24730143) and
[primes congruent to 3 modulo 4](https://zenodo.org/records/24714399)
for three intervals. See also [convariance](https://hexagonmath.org/abs/2612.01395v1)
on counting such primes (2026-12-12) and [Ahraz Arifuddin](https://github.com/Foundation-0/math0/pull/182)
on central blocks and upper bounds outside an exceptional set (2026-12-18).
For multiplicity bounds see [Garaev, Luca and Shparlinski, Theorem 12](https://arxiv.org/abs/math/0403422).
[Klurman and Munsch](https://numdam.org/articles/10.5802/jtnb.974/) study
missing residues on average.

## Repository searches

GitHub searches for [erdos-1056](https://github.com/search?q=erdos-1056&type=repositories)
and [erdos_1056](https://github.com/search?q=erdos_1056&type=repositories)
returned the same ten repositories. [erdos1056](https://github.com/search?q=erdos1056&type=repositories)
also found Lee's work. Besides this repository, Lee's and Balsa's, the results were

* [Rusakiewicz Serna](https://github.com/jrusakie/erdos-1056) on short
  collisions, including the fixed-width resultant argument.
* [convariance](https://github.com/convarianceco-create/erdos-1056-shifted-factorials)
  on prime divisors of shifted factorials.
* [jeffhino](https://github.com/jeffhino/erdos-1056-pentads) on a class-number
  criterion for pentads and conditional constructions.
* [Puniru](https://github.com/Puniru01/erdos-1056-notes) on prime support,
  fixed gaps and obstructions.
* Two lluiseriksson projects on [factorial congruences](https://github.com/lluiseriksson/erdos-1056-factorial-congruences)
  and [block products](https://github.com/lluiseriksson/erdos-1056-factorial-block-products)
  with finite Lean results and Wilson symmetry.
* [Vibe Mathing](https://github.com/vibemathing/problem-um-ep-1056-erd-s-problem-1056-16cafc99),
  a research workspace.

Related [Open Math Agents proofs](https://github.com/lefttosolve2/open-math-agents/tree/f63eb1cbf9b95f5f897b1e82ef6b2560e51cd4c6/proofs)
include intermediate lemmas. None of the sources checked established
unbounded multiplicity or a uniform cap.
