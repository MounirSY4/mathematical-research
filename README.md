# Mathematical research

**Mounir Sy** · Additive combinatorics, number theory and enumeration

[![Lean verification](https://github.com/MounirSY4/mathematical-research/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/MounirSY4/mathematical-research/actions/workflows/verify.yml) &nbsp; [Browse by topic](CATALOGUE.md) · [All 29 papers](#results-by-stage) · [Verification](VERIFICATION.md) · [Releases](https://github.com/MounirSY4/mathematical-research/releases) · [Cite](#citation)

## Selected results

| Question | Main result | Files |
| :-- | :-- | :-- |
| **[Green’s Problem 33](CATALOGUE.md#012) and [its prime variant](CATALOGUE.md#013)** | For every sufficiently large $N$, a set of $(\sqrt 2+o(1))\sqrt N$ residues modulo $N$ represents every residue as a sum of two distinct members. The leading constant is sharp. | [Paper](results/013-strict-bases/Directions.pdf) · [Lean](results/013-strict-bases/Directions.lean#L4062) |
| **[Sidon completion](CATALOGUE.md#028) and [its sharp threshold](CATALOGUE.md#029)** | Every infinite set of positive integers with unique unordered four-term sums extends to a set realizing each positive difference exactly once. With three-term uniqueness, the completion problem is complete analytic. | [Paper](results/029-completion-threshold/TripleCompletion.pdf) · [Lean](results/029-completion-threshold/TripleCompletion.lean#L3810) |
| **[Cilleruelo–Nathanson’s upper-limit question (2007)](CATALOGUE.md#027)** | For each $h\ge 3$, there is a unique representation basis of order $h$ for the integers with at least $c_h N^{1/h}$ elements in $[-N,N]$ for infinitely many $N$, for some $c_h>0$. | [Paper](results/027-signed-bases/SignedBases.pdf) · [Lean](results/027-signed-bases/SignedBases.lean#L3240) |

## Results by stage

[1 · Counting](#stage-1) &nbsp; [2 · Cyclic bases](#stage-2) &nbsp; [3 · Finite groups](#stage-3) &nbsp; [4 · Sidon sets](#stage-4) &nbsp; [5 · Completion](#stage-5)

The stages follow release order, newest first. Dates are in UTC. Select a number for the theorem, Lean source and verification report, or a title for the paper. Each outcome refers to the question or variant named in its row.

<a id="stage-5"></a>

### 5 · Infinite bases and Sidon completion

20 December 2026 · [v1.15.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.15.0) – [v1.19.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.19.0)

Paper [029](CATALOGUE.md#029) combines the construction in [027](CATALOGUE.md#027) with the reduction in [028](CATALOGUE.md#028). A $B_h$ set has unique unordered sums of $h$ terms, with repetition allowed.

| Paper | Outcome | What the proof establishes |
| :-- | :-- | :-- |
| [029](CATALOGUE.md#029) · [Sidon completion](results/029-completion-threshold/TripleCompletion.pdf) | Sharp threshold | Every infinite positive $B_4$ set extends to a perfect difference set. For $B_3$ inputs, no Borel test decides completion. For unique $m$-term sums over the integers the sharp input order is $2m$ for $m\ge 2$. |
| [028](CATALOGUE.md#028) · [Cilleruelo–Nathanson 4.2](results/028-sidon-completion/SidonCompletion.pdf) | Classification | A transfinite criterion characterizes the Sidon sets that extend to perfect difference sets. |
| [027](CATALOGUE.md#027) · [Cilleruelo–Nathanson · Upper limit](results/027-signed-bases/SignedBases.pdf) | **Solved** | For each $h\ge 3$, a unique representation basis of the integers attains the optimal growth rate $N^{1/h}$ infinitely often. |
| [026](CATALOGUE.md#026) · [Erdős 1194](results/026-perfect-differences/PerfectDifferences.pdf) | Improved bound | One infinite ruler realizes each distance $n\ge 1$ exactly once, with larger endpoint $O(n^{2.99})$. The optimal rate remains open. |
| [025](CATALOGUE.md#025) · [Erdős 338](results/025-distinct-summands/DistinctSummands.pdf) | Partial | For a basis of order $h\ge2$ with counting function $A(n)$, $2h$ distinct summands suffice if $A(n)=O(n^{1/h})$, and $3h-1$ suffice if $A(n)^{h-1}=o(n)$. |

<a id="stage-4"></a>

### 4 · Sidon sets and representation counts

19 December 2026 · [v1.7.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.7.0) – [v1.14.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.14.0)

Paper [017](CATALOGUE.md#017) gives a counterexample to the gap conjecture. The results on Green’s Problems 31 and 34 leave both problems open.

| Paper | Outcome | What the proof establishes |
| :-- | :-- | :-- |
| [024](CATALOGUE.md#024) · [Green 34 · Triple sums](results/024-triple-sums/TripleSums.pdf) | Partial | On a dense Sidon set, a bounded number of values determines any real-valued map preserving triple-sum equalities. |
| [023](CATALOGUE.md#023) · [Green 31 · Intervals](results/023-sidon-correction/SidonCorrection.pdf) | Improved bound | For $N\ge 10^{16}$ the constant term in the upper bound drops from $4/9$ to $5/12$. |
| [022](CATALOGUE.md#022) · [Green 34 · Counting](results/022-sum-codes/SumCodes.pdf) | Partial | For fixed $g$, the number of sets in $[0,N)$ with at most $g$ unordered representations per sum is $\exp(\Theta_g(\sqrt N))$. |
| [021](CATALOGUE.md#021) · [Sidon sets modulo nine](results/021-nine-sidon/NineSidon.pdf) | Exact case | The maximum in $(\mathbb Z/9\mathbb Z)^2$ is eight. In every dimension the maximum has square-root order. |
| [020](CATALOGUE.md#020) · [Babai’s conjecture](results/020-odd-sidon/OddSidon.pdf) | Improved bound | Every abelian group of odd order $n$ has a Sidon set of size at least $n^{9/25}/8$. The target exponent is $1/2$. |
| [019](CATALOGUE.md#019) · [Infinite rulers](results/019-infinite-rulers/InfiniteRulers.pdf) | Improved bound | For $g\ge 2$, a ruler with each distance realized $g$ times and each sum at most $g$ times satisfies $\limsup A(N)/\sqrt N\ge\sqrt{g-1}$, where $A(N)$ counts marks below $N$. |
| [018](CATALOGUE.md#018) · [Green 34 · Digit cuts](results/018-digit-cuts/DigitCuts.pdf) | Partial | In a dense $B_2[g]$ set, at most $\lfloor\log_2 g\rfloor$ well-separated digit cuts can have sublogarithmic mutual information. This is sharp. |
| [017](CATALOGUE.md#017) · [Carter–O’Bryant–Tao 7.4](results/017-sidon-gaps/SmallGaps.pdf) | **Disproved** | Sidon sets of size $k$ in $[0,k^2)$ with largest consecutive gap $o(k^{3/2})$ give counterexamples at $\gamma=1$, $b=0$. |

<a id="stage-3"></a>

### 3 · Bases in finite groups

19 December 2026 · [v1.4.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.4.0) – [v1.6.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.6.0)

Paper [014](CATALOGUE.md#014) uses [013](CATALOGUE.md#013) to determine the minimum mean representation count asymptotically. The dihedral proof in [015](CATALOGUE.md#015) uses the cyclic construction from [011](CATALOGUE.md#011).

| Paper | Outcome | What the proof establishes |
| :-- | :-- | :-- |
| [016](CATALOGUE.md#016) · [Li–Yip, Question 2](results/016-power-bases/PowerBases.pdf) | Solved for square orders | Normalized additive and difference basis sizes converge for powers of finite abelian groups of square order. For other orders the proof gives limits along each parity. |
| [015](CATALOGUE.md#015) · [Banakh–Gavrylkiv, Question 10](results/015-dihedral/Dihedral.pdf) | **Solved** | The dihedral difference characteristic has supremum $8/\sqrt{22}$, attained at order 22. |
| [014](CATALOGUE.md#014) · [Ding–Zhao 3.3 and 3.5](results/014-mean-peak/MeanPeak.pdf) | **Disproved** | The minimum mean tends to two. For large cyclic orders, no basis minimizes both the mean and the maximum representation count. Conjecture 3.4 remains open. |

<a id="stage-2"></a>

### 2 · Cyclic bases, graphs and finite planes

17–18 December 2026 · [v1.0.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.0.0) – [v1.3.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.3.0)

The proof of Green’s Problem 33 in [012](CATALOGUE.md#012) uses the matchings from [010](CATALOGUE.md#010) and the exceptional-set construction from [011](CATALOGUE.md#011). Paper [013](CATALOGUE.md#013) extends the result to all sufficiently large orders and applies it to finite planes.

| Paper | Outcome | What the proof establishes |
| :-- | :-- | :-- |
| [013](CATALOGUE.md#013) · [Green 33 · Prime variant](results/013-strict-bases/Directions.pdf) | **Solved** | Every sufficiently large cyclic group of order $N$ admits a basis of size $(\sqrt 2+o(1))\sqrt N$ with distinct summands. |
| [013](CATALOGUE.md#013) · [Granville 5.2](results/013-strict-bases/Directions.pdf) | Sharp asymptotic | The minimum number of points determining every direction in a finite plane of order $q$ is $(\sqrt 2+o(1))\sqrt q$. Exact minima and higher dimensions remain open here. |
| [012](CATALOGUE.md#012) · [Green 33](results/012-green-33/Green33.pdf) | **Solved** | An asymptotically optimal additive basis exists for arbitrarily large cyclic orders. The construction also gives a sharp limit for directed circulants. |
| [011](CATALOGUE.md#011) · [Banakh–Gavrylkiv 4.20](results/011-cyclic-bases/CyclicBases.pdf) | **Solved** | The minimum size of a cyclic difference basis is $(1+o(1))\sqrt N$ over all orders $N$. |
| [010](CATALOGUE.md#010) · [Pikhurko 7](results/010-pikhurko/Pikhurko.pdf) | **Solved** | The maximum edge count of an edge-magic graph on $n$ vertices, divided by $n^2$, converges. The proof gives a supremum formula for the limit. |

<a id="stage-1"></a>

### 1 · Counting, recurrences and Pell equations

17 December 2026 · [v1.0.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.0.0)

Paper [008](CATALOGUE.md#008) uses the array recurrence in [004](CATALOGUE.md#004) to complete a conditional proof of the tiling identity. Papers [002](CATALOGUE.md#002) and [003](CATALOGUE.md#003) leave the full 392 problem open.

| Paper | Outcome | What the proof establishes |
| :-- | :-- | :-- |
| [009](CATALOGUE.md#009) · [Telescoping certificates](results/009-sum-certificates/SumCertificates.pdf) | Method | A Lean checker verifies finite telescoping identities, including both Hanna recurrences. |
| [008](CATALOGUE.md#008) · [Fault-free tilings](results/008-tiling-bridge/TilingBridge.pdf) | **Solved** | For $n\ge4$ the number of fault-free L-tetromino tilings of a $4\times 2n$ rectangle equals the corresponding binary array count. |
| [007](CATALOGUE.md#007) · [Kimberling’s array](results/007-odd-fusion/OddFusion.pdf) | Alternative proof | All zeros of the row polynomials lie on the unit circle. Hudi He gave an earlier proof. |
| [006](CATALOGUE.md#006) · [Hanna’s rows](results/006-hanna-rows/HannaRows.pdf) | Generalization | One recurrence of order five works for every row of the binomial array. |
| [005](CATALOGUE.md#005) · [Hanna’s diagonal](results/005-hanna-diagonal/HannaDiagonal.pdf) | **Solved** | The binomial sum satisfies Mathar’s five-term recurrence. |
| [004](CATALOGUE.md#004) · [Three-column arrays](results/004-majority-arrays/MajorityArrays.pdf) | **Solved** | Arrays in which each cell agrees with at most half its neighbors have a counting recurrence of minimal order three. |
| [003](CATALOGUE.md#003) · [392 problem · Multiplicity](results/003-pell-multiplicity/Multiplicity.pdf) | Partial | For each $r\ge 1$, every progression of critical indices contains a subprogression with at least $r$ valid multipliers at every index. |
| [002](CATALOGUE.md#002) · [392 problem · Gaps](results/002-critical-gaps/LargeGaps.pdf) | Partial | No finite list of starting pairs for the specified Pell orbits covers every critical index. |
| [001](CATALOGUE.md#001) · [Separated permutations](results/001-separated-permutations/SeparatedPermutations.pdf) | Generalization | For every fixed $k\ge2$ the minimal eventual recurrence has order $\lceil k/2\rceil$. |

## Verification

Each paper comes with a standalone Lean 4.33.0 source and a verification report. The [verification guide](VERIFICATION.md) explains how to compile each proof with Mathlib 4.33.0, inspect axiom dependencies and replay it in a fresh kernel. Formal verification checks the stated theorems. Priority and peer review require separate assessment.

## Citation

Cite the paper by title, result number and release. Use the [individual BibTeX entries](CITATIONS.bib) or the [collection citation](CITATION.cff).

[Papers and reports · CC BY 4.0](LICENSES/CC-BY-4.0.txt) · [Code · Apache 2.0](LICENSES/Apache-2.0.txt) · [Attribution](NOTICE)

Mounir Sy directed this work with OpenAI Codex.
