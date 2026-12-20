# Research catalogue

[Overview](README.md) · [Results by stage](README.md#results-by-stage) · [Verification](VERIFICATION.md) · [Cite a paper](CITATIONS.bib) · [Cite the collection](CITATION.cff)

Each paper has a permanent number. Select a topic or jump directly to a paper. Each entry links to the current files, its stage in the collection and its first GitHub release.

| Topic | Papers |
| :-- | :-- |
| [Perfect differences and integer bases](#perfect-differences-and-integer-bases) | [029](#029) · [028](#028) · [027](#027) · [026](#026) · [019](#019) · [025](#025) |
| [Cyclic bases and finite geometry](#cyclic-bases-and-finite-geometry) | [012](#012) · [013](#013) · [014](#014) · [011](#011) · [010](#010) |
| [Bases in other finite groups](#bases-in-other-finite-groups) | [015](#015) · [016](#016) |
| [Finite Sidon sets](#finite-sidon-sets) | [017](#017) · [023](#023) · [020](#020) · [021](#021) · [018](#018) · [022](#022) · [024](#024) |
| [Enumeration and tilings](#enumeration-and-tilings) | [001](#001) · [004](#004) · [008](#008) |
| [Recurrences and summation](#recurrences-and-summation) | [005](#005) · [006](#006) · [009](#009) · [007](#007) |
| [Pell equations](#pell-equations) | [002](#002) · [003](#003) |

The last line of each entry links directly to Lean definitions and theorems. The scope and references distinguish the formal result from the broader question.

## Perfect differences and integer bases

<a id="029"></a>

### 029 · The sharp threshold for completing a Sidon set

**Sharp threshold** · [Paper](results/029-completion-threshold/TripleCompletion.pdf) · [Lean source](results/029-completion-threshold/TripleCompletion.lean) · [Verification report](results/029-completion-threshold/Verification.pdf) · [Stage 5](README.md#stage-5) · [v1.19.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.19.0)

A set has the $B_h$ property if each sum of $h$ of its elements determines the summands up to order, with repetition allowed. Can we keep all the elements of an infinite $B_h$ set of positive integers and add marks until every positive distance occurs exactly once?

For $h=3$ the problem is complete analytic. No Borel test decides it, even with a prescribed admissible finite beginning and arbitrarily sparse growth. For $h\ge 4$ every input has a completion. One can choose it by a pointwise limit of continuous maps. No continuous choice works on all completable inputs. In the sense of Baire category, a typical infinite Sidon set is already perfect, whereas a typical infinite $B_3$ set has no completion.

Fix $m\ge 2$. Every infinite $B_h$ subset of the integers extends to a unique unordered $m$-term sum basis of the integers if and only if $h\ge 2m$. The same threshold holds for simultaneous mixed sums and differences of total order $m$ on positive inputs. The descriptive complexity classification concerns perfect differences.

The proof combines the constructions of [027](#027) and [028](#028). The new reduction preserves three-term uniqueness. The threshold refines the containment question in [Cilleruelo and Nathanson, Problem 4.2](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/combinatorica.pdf#page=12).

[Difference dichotomy](results/029-completion-threshold/TripleCompletion.lean#L3810) · [Prescribed beginning](results/029-completion-threshold/TripleCompletion.lean#L3854) · [Choice of completion](results/029-completion-threshold/TripleCompletion.lean#L4433) · [Generic behavior](results/029-completion-threshold/TripleCompletion.lean#L4667) · [Mixed signs](results/029-completion-threshold/TripleCompletion.lean#L1355) · [Unique sums](results/029-completion-threshold/TripleCompletion.lean#L1369)

<a id="028"></a>

### 028 · The complexity of completing a Sidon set

**Classification** · [Paper](results/028-sidon-completion/SidonCompletion.pdf) · [Lean source](results/028-sidon-completion/SidonCompletion.lean) · [Verification report](results/028-sidon-completion/Verification.pdf) · [Stage 5](README.md#stage-5) · [v1.18.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.18.0)

Which Sidon sets of positive integers are contained in a perfect difference set? The class is complete analytic. No Borel test works even when every input lies between two fixed infinite Sidon sets.

[Cilleruelo and Nathanson, Problem 4.2](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/combinatorica.pdf#page=12) asked for a criterion for containment. Their [2006 preprint, Problem 2](https://arxiv.org/pdf/math/0609244#page=10) already gives a counterexample to universal completion. Here a position records finitely many additional points. Eliminate a position once all its successors have been eliminated. The initial position survives exactly when a completion exists.

Every analytic subset of Baire space reduces continuously to completion, even with any consistent finite initial segment and an arbitrary sparsity requirement on all positive Sidon extensions. On inputs known to admit a completion, no Borel selector always finds one.

For the differences $10^{8n}$, the families of simultaneous requests attainable in positive Sidon extensions are precisely the nonempty analytic hereditary families. In particular, one input admits a maximal extension missing just $10^{8n}$ for each choice of $n$, yet admits no perfect extension.

[Definitions](results/028-sidon-completion/SidonCompletion.lean#L51) · [Criterion](results/028-sidon-completion/SidonCompletion.lean#L1377) · [Analyticity](results/028-sidon-completion/SidonCompletion.lean#L1260) · [Local complexity](results/028-sidon-completion/SidonCompletion.lean#L1903) · [Request families](results/028-sidon-completion/SidonCompletion.lean#L1724) · [No Borel growth bounds](results/028-sidon-completion/SidonCompletion.lean#L2175) · [One omission](results/028-sidon-completion/SidonCompletion.lean#L2236)

<a id="027"></a>

### 027 · Dense integer bases with prescribed representation functions

**Resolution of the upper-limit question** · [Paper](results/027-signed-bases/SignedBases.pdf) · [Lean source](results/027-signed-bases/SignedBases.lean) · [Verification report](results/027-signed-bases/Verification.pdf) · [Stage 5](README.md#stage-5) · [v1.17.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.17.0)

For each $h\ge 3$, there is a set $A$ of integers such that every integer is a sum of $h$ elements of $A$ in exactly one way, up to order. Repetitions are allowed. The same set has at least $c_h N^{1/h}$ elements in $[-N,N]$ for infinitely many $N$, for some $c_h>0$. Counting shows that the exponent is best possible.

[Cilleruelo and Nathanson (2007), p. 4](https://arxiv.org/pdf/0708.2853#page=4) discuss the higher-order question after Theorem 3. Their Corollary 3 allows a loss tending to infinity arbitrarily slowly. Here one can remove that loss even for prescribed representation counts with finitely many zeros. The construction uses separated finite sets to preserve all previous representations.

[Wang and Yang](https://arxiv.org/pdf/2611.01871v2#page=2) obtained positive upper limits for $B_h$ sets of positive integers, which require at most one representation. Our integer basis also covers every integer. For positive $B_h$ sets separately, we extend their range of attainable upper limits from $h^{-2/h}$ to $(a^2+ab+b^2)^{-1/h}$ whenever $a+b=h$ with coprime positive $a,b$. For $2\le m\le h$, an infinite positive $B_h$ set can be maximal $B_m$ exactly when $h<2m$.

The growth assertion concerns infinitely many radii. The best leading constant and the possibility of this growth at every sufficiently large radius are separate questions.

[Unique basis](results/027-signed-bases/SignedBases.lean#L3240) · [Prescribed counts](results/027-signed-bases/SignedBases.lean#L2742) · [Counting bound](results/027-signed-bases/SignedBases.lean#L1771) · [Positive sets](results/027-signed-bases/SignedBases.lean#L2847) · [Maximality cutoff](results/027-signed-bases/SignedBases.lean#L3230)

<a id="026"></a>

### 026 · Perfect difference sets and unique sums with exponent 2.99

**Partial result** · [Paper](results/026-perfect-differences/PerfectDifferences.pdf) · [Lean source](results/026-perfect-differences/PerfectDifferences.lean) · [Verification report](results/026-perfect-differences/Verification.pdf) · [Stage 5](README.md#stage-5) · [v1.16.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.16.0)

On an infinite ruler, mark positive integers so that every positive distance $n$ occurs exactly once. How far along the ruler must you look to find the two marks? There is a single ruler on which the larger mark is always $O(n^{2.99})$. On the whole integer line, a second set gives the same bound for both unique differences and unique unordered sums.

[Schulze and collaborators](https://github.com/schulzee/erdos1194-upper-bound) obtained $O(n^3/\log n)$. The construction builds on the written $O(n^{2.9999})$ estimate of [Davis and collaborators](https://itsdavis.com/solved-conjectures/results/erdos-1194-perfect-differences/proof/). The saving in the exponent below 3 increases from $0.0001$ to $0.01$. The optimal growth in [Erdős #1194](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=12) remains open.

[Chen and Fang](https://doi.org/10.1016/j.ejc.2024.104080) established simultaneous uniqueness with a binary restriction. Here both entries in the unique representation of a nonzero target $z$ have absolute value $O(|z|^{2.99})$. For each operation and each sign, exactly $\Theta(M^{200/299})$ targets with $1\le |z|\le M$ have both entries below $|z|^{2.99}/5$ in absolute value in this construction.

[Positive differences](results/026-perfect-differences/PerfectDifferences.lean#L4220) · [Simultaneous uniqueness](results/026-perfect-differences/PerfectDifferences.lean#L4115) · [Signed counts](results/026-perfect-differences/PerfectDifferences.lean#L4951) · [Positive counts](results/026-perfect-differences/PerfectDifferences.lean#L4967)

<a id="019"></a>

### 019 · Dense infinite rulers with prescribed representation functions

**Improved bounds** · [Paper](results/019-infinite-rulers/InfiniteRulers.pdf) · [Lean source](results/019-infinite-rulers/InfiniteRulers.lean) · [Verification report](results/019-infinite-rulers/Verification.pdf) · [Stage 4](README.md#stage-4) · [v1.9.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.9.0)

For every $g\ge2$ there is an infinite set of nonnegative integers with every positive difference represented exactly $g$ times, every sum represented at most $g$ times up to order, and $\limsup |A\cap[0,N)|/\sqrt N\ge\sqrt{g-1}$. This improves the $\sqrt{g/2}$ lower bound in [O'Bryant, Theorem 3](https://arxiv.org/pdf/2606.28651v3#page=9) for every $g\ge3$. The upper bound is $\sqrt g$.

On the full integer line one may prescribe both representation functions when they are eventually at least $r+1$ for $r\ge1$. The construction extends any compatible finite set. For each pair of integers $a,w$ with $w>0$, the same set has upper limit at least $\sqrt{rw}$ in $[aN,(a+w)N)$ after normalization by $\sqrt N$. For $r=1$ this improves [Fang's symmetric-interval guarantee](https://doi.org/10.1137/20M1338873) from $1/\sqrt2$ to $\sqrt2$.

The half-line construction bounds sum multiplicity and makes no claim of eventual coverage. The ordinary Sidon case $g=1$ remains outside the argument.

[Finite blocks](results/019-infinite-rulers/InfiniteRulers.lean#L261) · [Mixed pairs](results/019-infinite-rulers/InfiniteRulers.lean#L531) · [Prescribed functions](results/019-infinite-rulers/InfiniteRulers.lean#L1062) · [Half-line](results/019-infinite-rulers/InfiniteRulers.lean#L1071) · [Symmetric intervals](results/019-infinite-rulers/InfiniteRulers.lean#L1145) · [Infinite rulers](results/019-infinite-rulers/InfiniteRulers.lean#L1154)

<a id="025"></a>

### 025 · Distinct summands in sparse additive bases

**Quantitative bounds** · [Paper](results/025-distinct-summands/DistinctSummands.pdf) · [Lean source](results/025-distinct-summands/DistinctSummands.lean) · [Verification report](results/025-distinct-summands/Verification.pdf) · [Stage 5](README.md#stage-5) · [v1.15.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.15.0)

Suppose every sufficiently large integer is a sum of at most $h$ elements of $A$ with repetitions allowed, where $h\ge2$. Put $M(n)=1+|A\cap[1,n]|$. If $M(n)=O(n^{1/h})$, every sufficiently large $n$ is a sum of exactly $2h$ distinct positive elements of $A$. If $M(n)^{h-1}=o(n)$, exactly $3h-1$ distinct positive summands suffice.

[Yi Yu](https://aixiv.online/abs/2612.00771) obtained $3h$ summands under the second hypothesis. The shorter representations come with a smaller guaranteed count. In the thin case, one can choose $\gg M(n)$ pairwise disjoint representations with every term larger than a fixed positive multiple of $n$. These are quantitative results for two growth conditions in the setting of [Erdős #338](https://www.erdosproblems.com/338). The optimal order in these classes remains a separate question.

[Ordinary order](results/025-distinct-summands/DistinctSummands.lean#L650) · [Representations](results/025-distinct-summands/DistinctSummands.lean#L837) · [Thin count](results/025-distinct-summands/DistinctSummands.lean#L1093) · [Disjoint representations](results/025-distinct-summands/DistinctSummands.lean#L1223) · [Sparse count](results/025-distinct-summands/DistinctSummands.lean#L1815) · [Sparse order](results/025-distinct-summands/DistinctSummands.lean#L1906)

[Back to topics](#research-catalogue)

## Cyclic bases and finite geometry

<a id="012"></a>

### 012 · Thin additive bases in cyclic groups and directed circulants of diameter two

**Resolution** · [Paper](results/012-green-33/Green33.pdf) · [Lean source](results/012-green-33/Green33.lean) · [Verification report](results/012-green-33/Verification.pdf) · [Stage 2](README.md#stage-2) · [v1.2.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.2.0)

For arbitrarily large $q$, a set $A$ of $(\sqrt 2+o(1))\sqrt q$ residues modulo $q$ suffices to cover every residue as a sum of two elements. This answers [Green’s Problem 33](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18) in the [Formal Conjectures formulation](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/33.lean). The orders in this construction are composite.

The proof uses the compatible matchings of [010](#010), adapts [Davis’s representation intervals](https://itsdavis.com/solved-conjectures/results/erdos-819-quasi-sidon/sharp/) to cover sums and shares the cost of exceptional residues as in [011](#011). The spacing of the constructions gives a second theorem. The maximum order of a directed circulant of outdegree $d$ and diameter exactly two is asymptotic to $d^2/2$ over all degrees. Compare [Bevan, Erskine and Lewis](https://arxiv.org/abs/1506.04962) and [Madrigal](https://airr.science/papers/ARR-2026-2QBTAXJ71M8D2RG4/versions/v1/).

[`Thin.scale`](results/012-green-33/Green33.lean#L2315) · [`Green33.green_33`](results/012-green-33/Green33.lean#L2409) · [Definition of diameter](results/012-green-33/Green33.lean#L2442) · [`DirectedCycle.diameter_two_limit`](results/012-green-33/Green33.lean#L2595)

<a id="013"></a>

### 013 · Restricted additive bases in cyclic groups and directions in finite planes

**Resolution of the prime variant** · **Sharp asymptotic in dimension two** · [Paper](results/013-strict-bases/Directions.pdf) · [Lean source](results/013-strict-bases/Directions.lean) · [Verification report](results/013-strict-bases/Verification.pdf) · [Stage 2](README.md#stage-2) · [v1.3.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.3.0)

For every sufficiently large $N$, a set of $(\sqrt 2+o(1))\sqrt N$ residues modulo $N$ covers every residue as a sum of two distinct members. Counting unordered pairs gives the matching lower bound. This answers the [prime-order question following Green’s Problem 33](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18).

The main argument occupies pp. 1–5. It starts with the bases of [012](#012) and controls the carry in the integer construction of [010](#010). Section 3 explains how to choose one period for five consecutive sums in almost every block. Shared progressions as in [011](#011) cover the remaining exceptions.

For a field of order $q$, applying the construction at $N=q-1$ gives the sharp leading constant $\sqrt 2$ for the minimum number of points determining all directions in the plane. Compare [Granville’s Problem 5.2 in Croot and Lev](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=18) and [Caprace and de la Harpe, pp. 38–39](https://arxiv.org/pdf/1807.04992#page=38). The paper leaves exact minima and higher dimensions open.

[`Strict.all_orders`](results/013-strict-bases/Directions.lean#L4062) · [`Strict.green_33_prime`](results/013-strict-bases/Directions.lean#L4077) · [Definition of a direction](results/013-strict-bases/Directions.lean#L4104) · [`FinitePlane.all_fields`](results/013-strict-bases/Directions.lean#L4219)

<a id="014"></a>

### 014 · Mean and maximum representation counts in cyclic bases

**Resolution** · [Paper](results/014-mean-peak/MeanPeak.pdf) · [Lean source](results/014-mean-peak/MeanPeak.lean) · [Verification report](results/014-mean-peak/Verification.pdf) · [Stage 3](README.md#stage-3) · [v1.4.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.4.0)

Let $\ell_m$ be the minimum mean number of ordered representations of a residue as a sum from a basis of the cyclic group of order $m$. Let $K_m$ be the smallest size among bases minimizing the maximum count. We prove $\ell_m\to2$ and $K_m^2>m\ell_m$ for every sufficiently large $m$. In any sequence of bases whose means tend to two, the maximum tends to infinity. This answers [Ding–Zhao Conjectures 3.3 and 3.5](https://arxiv.org/pdf/2307.12311v6#page=6) in the negative. Section 4 gives a necessary condition for a violation of 3.4, which remains open here.

The circulants of [Bevan, Erskine and Lewis, Theorem 10(a)](https://arxiv.org/pdf/1506.04962#page=9) already imply $\liminf\ell_m\le8/3$. The limit over all orders follows from [013](#013). The separation uses [Vajpeyi’s energy argument](https://doi.org/10.5281/zenodo.24442355) and a direct uniform bound. The parallel difference limit follows from [011](#011). The Lean file adapts the plane argument from [Asaka-Astronage](https://github.com/Asaka-Astronage/erdos-logarithmic-representations).

[`MeanPeak.ell_limit`](results/014-mean-peak/MeanPeak.lean#L5733) · [Peak divergence](results/014-mean-peak/MeanPeak.lean#L5795) · [Strict inequality](results/014-mean-peak/MeanPeak.lean#L5824) · [Necessary condition for 3.4](results/014-mean-peak/MeanPeak.lean#L5925)

<a id="011"></a>

### 011 · Cyclic difference bases

**Resolution** · [Paper](results/011-cyclic-bases/CyclicBases.pdf) · [Lean source](results/011-cyclic-bases/CyclicBases.lean) · [Verification report](results/011-cyclic-bases/Verification.pdf) · [Stage 2](README.md#stage-2) · [v1.1.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.1.0)

For every positive integer $N$, let $\Delta(C_N)$ be the least size of a subset of the cyclic group of order $N$ whose differences cover the group. The ratio $\Delta(C_N)/\sqrt N$ tends to one. This answers [Banakh and Gavrylkiv’s Problem 4.20](https://arxiv.org/pdf/1702.02631v6#page=10). Problems 4.21 through 4.23 follow by restriction to primes and prime powers. The paper counts these as consequences of a single result.

The construction uses [Singer’s theorem](https://doi.org/10.1090/S0002-9947-1938-1501951-4) and adapts the shared repairs of [010](#010) to changes of modulus. The file proves the finite-field input directly.

[`CyclicBasis.delta`](results/011-cyclic-bases/CyclicBases.lean#L611) · [`CyclicBasis.Digit.transfer`](results/011-cyclic-bases/CyclicBases.lean#L180) · [`CyclicBasis.problem420`](results/011-cyclic-bases/CyclicBases.lean#L927) · [Consequences](results/011-cyclic-bases/CyclicBases.lean#L944)

<a id="010"></a>

### 010 · Edge-magic graph density

**Resolution** · [Paper](results/010-pikhurko/Pikhurko.pdf) · [Lean source](results/010-pikhurko/Pikhurko.lean) · [Verification report](results/010-pikhurko/Verification.pdf) · [Stage 2](README.md#stage-2) · [v1.0.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.0.0)

Pikhurko asks whether the maximum number of edges in an edge-magic simple graph on $n$ vertices, divided by $n^2$, converges. The proof gives convergence and a supremum formula. The numerical value of the limit remains undetermined by the formula.

See [Problem 7, p. 2101](https://opikhurko.warwick.ac.uk/E/Pikhurko06dm.pdf#page=5). The proof adapts C. Davis’s [sparse-difference](https://itsdavis.com/solved-conjectures/results/erdos-819-quasi-sidon/sharp/) and [two-stamp](https://itsdavis.com/solved-conjectures/results/rohrbach-finite-bases/) constructions and Discovery Lab’s work on [restricted additive bases](https://github.com/yukari-C-byte/restricted-additive-2-bases).

[`Pikhurko.problem7_simpleGraph`](results/010-pikhurko/Pikhurko.lean#L2914) · [`Pikhurko.tendsto_M`](results/010-pikhurko/Pikhurko.lean#L2798) · [`Pikhurko.amplification`](results/010-pikhurko/Pikhurko.lean#L2599)

[Back to topics](#research-catalogue)

## Bases in other finite groups

<a id="015"></a>

### 015 · The sharp difference characteristic of finite dihedral groups

**Resolution** · [Paper](results/015-dihedral/Dihedral.pdf) · [Lean source](results/015-dihedral/Dihedral.lean) · [Verification report](results/015-dihedral/Verification.pdf) · [Stage 3](README.md#stage-3) · [v1.5.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.5.0)

Write $\Delta(G)$ for the least size of $B\subseteq G$ with $BB^{-1}=G$. For $D_{2n}$ of order $2n$ we prove

$$
\sup_{n\ge1}\frac{\Delta(D_{2n})}{\sqrt{2n}}=\frac{\Delta(D_{22})}{\sqrt{22}}=\frac{8}{\sqrt{22}}.
$$

[Banakh and Gavrylkiv](https://arxiv.org/pdf/1704.02472#page=4) computed the value at order 22 and proved the proposed bound for $n\ge1\,212\,464$. This answers their Question 10 affirmatively. Two integer sets supply an interval of mixed sums and a shorter interval of differences. The [Singer construction](https://doi.org/10.1090/S0002-9947-1938-1501951-4) from [011](#011) then scales the intervals to cover every order, without requiring divisibility. The kernel checks all 24 intermediate intervals and the normalized cases at order 22.

[Integer construction](results/015-dihedral/Dihedral.lean#L88) · [Transfer](results/015-dihedral/Dihedral.lean#L443) · [All orders](results/015-dihedral/Dihedral.lean#L675) · [Lower bound](results/015-dihedral/Dihedral.lean#L814) · [Supremum](results/015-dihedral/Dihedral.lean#L908)

<a id="016"></a>

### 016 · Limits for additive and difference bases in powers of finite abelian groups

**Resolution** · [Paper](results/016-power-bases/PowerBases.pdf) · [Lean source](results/016-power-bases/PowerBases.lean) · [Verification report](results/016-power-bases/Verification.pdf) · [Stage 3](README.md#stage-3) · [v1.6.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.6.0)

For fixed $g\ge1$, let $\nu_g(X)$ and $\eta_g(X)$ be the least sizes of subsets of $X$ representing every target at least $g$ times as an ordered sum and difference, respectively. When $G$ is a nontrivial finite abelian group of square order, both ratios

$$
\frac{\nu_g(G^n)}{\sqrt{g|G|^n}},\qquad \frac{\eta_g(G^n)}{\sqrt{g|G|^n}}
$$

converge as $n$ increases. This gives the additive analogue requested in [Li and Yip, Section 5, Question 2](https://arxiv.org/pdf/2509.24034#page=16) throughout their Theorem 1.8 class and for every other nontrivial square order. For every nontrivial finite abelian group, each ratio converges along each parity. The values of the limits and agreement between parities at nonsquare orders remain outside the result.

[Schmutz and Tait](https://arxiv.org/abs/2501.11736) proved parity convergence for differences at odd prime order. [Li and Yip](https://arxiv.org/abs/2509.24034) extended the difference results under additional group hypotheses. Here, distinct labels use complementary sets. A shared set of auxiliary summands handles all repeated labels. The representation condition is a lower bound and allows high peaks.

[Three layers](results/016-power-bases/PowerBases.lean#L197) · [Diagonal correction](results/016-power-bases/PowerBases.lean#L493) · [Transfer bound](results/016-power-bases/PowerBases.lean#L640) · [Additive limit](results/016-power-bases/PowerBases.lean#L773) · [Difference limit](results/016-power-bases/PowerBases.lean#L779) · [Parity limits](results/016-power-bases/PowerBases.lean#L786)

[Back to topics](#research-catalogue)

## Finite Sidon sets

<a id="017"></a>

### 017 · Dense Sidon sets with small maximum gap

**Resolution** · [Paper](results/017-sidon-gaps/SmallGaps.pdf) · [Lean source](results/017-sidon-gaps/SmallGaps.lean) · [Verification report](results/017-sidon-gaps/Verification.pdf) · [Stage 4](README.md#stage-4) · [v1.7.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.7.0)

For every $\varepsilon>0$ and every sufficiently large prime $p$, one can place $k=p-1$ marks in $[0,k^2)$ so that all positive differences are distinct and every pair of consecutive marks is less than $\varepsilon k^{3/2}$ apart. This contradicts [Carter, O’Bryant and Tao, Conjecture 7.4](https://arxiv.org/pdf/2610.36207v2#page=26) for $\gamma=1$ and $b=0$. The result does not address a prescribed positive saving $bk^{3/2}$ in diameter.

We choose a unit dilation of [Ruzsa’s modular set](https://doi.org/10.4064/aa-65-3-259-282) using a fourth moment at prime multiples of frequencies. The proof includes a plane curve point estimate by Stepanov’s method. [Shakan](https://blog.georgeshakan.com/a-large-gap-in-a-dilate-of-a-set/) suggested a stronger bound for all dilations in 2020. The result here is existential in the dilation.

[Plane curves](results/017-sidon-gaps/SmallGaps.lean#L905) · [Fourth moment](results/017-sidon-gaps/SmallGaps.lean#L1904) · [Unit dilation](results/017-sidon-gaps/SmallGaps.lean#L2328) · [Consecutive gaps](results/017-sidon-gaps/SmallGaps.lean#L2944) · [Prime orders](results/017-sidon-gaps/SmallGaps.lean#L3089) · [No positive constant](results/017-sidon-gaps/SmallGaps.lean#L3111)

<a id="023"></a>

### 023 · An integrality correction for finite Sidon sets

**Explicit upper-bound improvement** · [Paper](results/023-sidon-correction/SidonCorrection.pdf) · [Lean source](results/023-sidon-correction/SidonCorrection.lean) · [Verification report](results/023-sidon-correction/Verification.pdf) · [Stage 4](README.md#stage-4) · [v1.13.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.13.0)

For all $N\ge 10^{16}$ the maximum size of a Sidon subset of $\{1,\ldots,N\}$ is at most $\sqrt N+(2\sqrt2/3)N^{1/4}+5/12$. The previous [explicit estimate of Nakamoto Umaru](https://doi.org/10.5281/zenodo.24852846) has $4/9$ in the last term and applies from $10^7$. The saving of $1/36$ lowers the integer upper bound by one whenever $N=(72j^2)^2+81j^2$ with $j\ge10^4$.

The proof compares two moving windows whose target counts differ by nearly one half. Integrality forces a positive squared error. This refines the upper bound in [Green’s Problem 31](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=17) while leaving the $N^{1/4}$ coefficient and the lower bound unchanged.

The Lean file adapts the [SidonUpperBound project](https://github.com/hhmm-umr/finite-sidon-upper-bound/tree/d0fed5eb17a0426516170aabfd993b93ab1614cd) under Apache 2.0. The new argument begins with [the half-step comparison](results/023-sidon-correction/SidonCorrection.lean#L3764).

[Squared error](results/023-sidon-correction/SidonCorrection.lean#L3906) · [Every Sidon set](results/023-sidon-correction/SidonCorrection.lean#L4160) · [Maximum](results/023-sidon-correction/SidonCorrection.lean#L4211) · [Infinite sequence](results/023-sidon-correction/SidonCorrection.lean#L4290)

<a id="020"></a>

### 020 · A uniform lower bound for Sidon sets in abelian groups of odd order

**Improved bound** · [Paper](results/020-odd-sidon/OddSidon.pdf) · [Lean source](results/020-odd-sidon/OddSidon.lean) · [Verification report](results/020-odd-sidon/Verification.pdf) · [Stage 4](README.md#stage-4) · [v1.10.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.10.0)

Every finite abelian group of odd order $n$ contains a Sidon set $S$ satisfying $n^9\le(8|S|)^{25}$. Thus $|S|\ge n^{9/25}/8$. All sums, including doubles, are unique up to order.

For an elementary abelian subgroup $U$ of odd characteristic $p$, a Sidon set $B$ in the quotient lifts to a Sidon set in the group with $|U||B|\le p^2|S|^2$. A product inequality combines two iterations of this bound with a mixed-radix interval construction. The subgroup needs no complement.

This improves the exponent in [Babai and Sós, Theorem 4.2](https://doi.org/10.1016/S0195-6698%2885%2980001-9) on the odd-order class. [Bajnok, Conjecture C.29 and Problem C.30](https://arxiv.org/pdf/1705.07444v2#page=181) records Babai’s square-root target, also related to the question following [Green’s Problem 31](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=17). This does not settle the conjecture or improve the interval bounds in Problem 31.

[Sidon definition](results/020-odd-sidon/OddSidon.lean#L46) · [Interval construction](results/020-odd-sidon/OddSidon.lean#L344) · [Three estimates](results/020-odd-sidon/OddSidon.lean#L783) · [Uniform bound](results/020-odd-sidon/OddSidon.lean#L828) · [Quotient lemma](results/020-odd-sidon/OddSidon.lean#L877)

<a id="021"></a>

### 021 · Sidon sets in powers of the cyclic group of order nine

**Exact case and uniform family bound** · [Paper](results/021-nine-sidon/NineSidon.pdf) · [Lean source](results/021-nine-sidon/NineSidon.lean) · [Verification report](results/021-nine-sidon/Verification.pdf) · [Stage 4](README.md#stage-4) · [v1.11.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.11.0)

Write $G_k=(\mathbb Z/9\mathbb Z)^k$ and let $\sigma(G)$ be the largest size of a set whose two-term sums determine the unordered pair, including doubles. For all $k\ge 0$ we prove $(3^k+1)/2\le\sigma(G_k)\le 3^k$. In dimension two, $\sigma(G_2)=8$.

[Bajnok](https://arxiv.org/pdf/1705.07444v2#page=180) gives eight points on p. 156 in the discussion of Problem C.23. We exclude nine by an affine normalization and eight finite searches checked by the Lean kernel. This settles the case $(9,2)$, leaving the general classification open.

In arbitrary dimension, length-two Witt addition recovers an unordered pair from its sum except at zero. Choosing one element from each pair of opposites gives the square-root scale in [Babai’s conjecture, C.29](https://arxiv.org/pdf/1705.07444v2#page=181) for these groups. For general abelian groups of odd order, see [020](#020). The finite-group question occurs in the comments after [Green’s Problem 31](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=17). The interval bounds in that problem are unchanged.

[Sidon condition](results/021-nine-sidon/NineSidon.lean#L38) · [Construction](results/021-nine-sidon/NineSidon.lean#L223) · [Search completeness](results/021-nine-sidon/NineSidon.lean#L391) · [Exact maximum](results/021-nine-sidon/NineSidon.lean#L695) · [Combined theorem](results/021-nine-sidon/NineSidon.lean#L727)

<a id="018"></a>

### 018 · Digit cuts in dense sets with bounded representation functions

**Partial result** · [Paper](results/018-digit-cuts/DigitCuts.pdf) · [Lean source](results/018-digit-cuts/DigitCuts.lean) · [Verification report](results/018-digit-cuts/Verification.pdf) · [Stage 4](README.md#stage-4) · [v1.8.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.8.0)

Let $A\subset[0,N)$ have at least $c\sqrt N$ elements and at most $g$ unordered representations of each sum, including diagonals. At a modulus $m$, record the quotient and remainder of a uniformly chosen element after a shift. If the successive ratios of the moduli, including the endpoints $1$ and $N$, are at least $N^\eta$ for fixed $\eta>0$, at most $\lfloor\log_2 g\rfloor$ cuts can have mutual information $o(\log N)$. Products of Sidon alphabets attain this number.

For $g=2$ or $3$, subsets with sublogarithmic information at two separated cuts have overlap $o(\sqrt N)$. The proof also gives a necessary condition on every sufficiently long prefix of a hypothetical bounded asymptotic basis.

This addresses [Green’s Problem 34](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18) with a sharp restriction on digit decompositions. A classification, [Erdős 158](https://www.erdosproblems.com/158) and the Erdős–Turán conjecture remain open here. [Davis’s rectangle estimate](https://itsdavis.com/solved-conjectures/results/erdos-158-two-representations/boxes/) varies the prefix length along a chain of moduli. This result fixes a finite set and allows unrelated moduli.

[Product estimate](results/018-digit-cuts/DigitCuts.lean#L543) · [General bound](results/018-digit-cuts/DigitCuts.lean#L875) · [Two cuts](results/018-digit-cuts/DigitCuts.lean#L886) · [Packing](results/018-digit-cuts/DigitCuts.lean#L1231) · [Overlap](results/018-digit-cuts/DigitCuts.lean#L1243) · [Sharpness](results/018-digit-cuts/DigitCuts.lean#L1617) · [Basis restriction](results/018-digit-cuts/DigitCuts.lean#L1680)

<a id="022"></a>

### 022 · Counting sets with bounded sum representations

**Structural and counting theorem** · [Paper](results/022-sum-codes/SumCodes.pdf) · [Lean source](results/022-sum-codes/SumCodes.lean) · [Verification report](results/022-sum-codes/Verification.pdf) · [Stage 4](README.md#stage-4) · [v1.12.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.12.0)

For each fixed integer $g\ge 1$, the number of subsets of $[0,N)$ with at most $g$ unordered representations of each sum, including doubles, is $\exp(\Theta_g(\sqrt N))$. A small subset of each admissible set determines a smaller set of possible locations. Iterating this reduction gives the upper bound.

This gives a counting result toward [Green’s Problem 34](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18). The algebraic structure of near-extremal sets remains open. For $g=1$, [Saxton and Thomason, Theorem 2.11](https://arxiv.org/pdf/1204.6595#page=9) give stronger constants. The argument uses conditional sampling as in [Campos and Samotij](https://arxiv.org/abs/2408.06617) and a weighted estimate for blocks of equal-sum pairs.

[Family](results/022-sum-codes/SumCodes.lean#L1082) · [Encoding theorem](results/022-sum-codes/SumCodes.lean#L855) · [Explicit bounds](results/022-sum-codes/SumCodes.lean#L1223) · [Combined theorem](results/022-sum-codes/SumCodes.lean#L1244)

<a id="024"></a>

### 024 · Triple-sum relations in dense Sidon sets

**Structural theorem** · [Paper](results/024-triple-sums/TripleSums.pdf) · [Lean source](results/024-triple-sums/TripleSums.lean) · [Verification report](results/024-triple-sums/Verification.pdf) · [Stage 4](README.md#stage-4) · [v1.14.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.14.0)

For any nonempty finite $A$ of nonnegative integers, real-valued maps preserving equalities of triple sums are determined by their values on a common subset of size at most $1+9|3A|/|2A|$. If $A\subseteq[0,N)$ has at most $g$ unordered representations per sum and $N\le D|A|^2$, then $1+54gD$ values suffice. On a Sidon set every real-valued map preserves equalities of pair sums.

This answers a structural question in the setting of [Green’s Problem 34](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18). Each fixed domain yields polynomially many images in the interval for fixed $g,D$. Along $N=2p^2$ for odd primes $p$, exponentially many domains in $p$ are necessary to cover the class with $g=1,D=8$ by these maps. The result leaves open a classification by algebraic constructions.

[Dimension](results/024-triple-sums/TripleSums.lean#L209) · [Determination](results/024-triple-sums/TripleSums.lean#L292) · [Dense sets](results/024-triple-sums/TripleSums.lean#L317) · [Covering bound](results/024-triple-sums/TripleSums.lean#L391) · [Prime examples](results/024-triple-sums/TripleSums.lean#L526)

[Back to topics](#research-catalogue)

## Enumeration and tilings

<a id="001"></a>

### 001 · Minimal recurrences for separated permutations

**Generalization** · [Paper](results/001-separated-permutations/SeparatedPermutations.pdf) · [Lean source](results/001-separated-permutations/SeparatedComplete.lean) · [Verification report](results/001-separated-permutations/Verification.pdf) · [Stage 1](README.md#stage-1) · [v1.0.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.0.0)

Count permutations of $2n+k$ consecutive integers for which adjacent differences exceed $n$ in absolute value. For every fixed $k\ge 2$, the minimal eventual constant-coefficient recurrence has order $\lceil k/2\rceil$. Its characteristic roots are $j(k-j)$ for $1\le j\le\lceil k/2\rceil$, counted with multiplicity.

The formalization also treats circular permutations and ratios for the linear count.

[`Separated.open_minimal`](results/001-separated-permutations/SeparatedComplete.lean#L2472) · [`Separated.open_recurrence`](results/001-separated-permutations/SeparatedComplete.lean#L2476) · [`Separated.exact_order`](results/001-separated-permutations/SeparatedComplete.lean#L3532)

<a id="004"></a>

### 004 · Three-column binary arrays

**Resolution** · [Paper](results/004-majority-arrays/MajorityArrays.pdf) · [Lean source](results/004-majority-arrays/MajorityArrays.lean) · [Verification report](results/004-majority-arrays/Verification.pdf) · [Stage 1](README.md#stage-1) · [v1.0.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.0.0)

Count arrays in which each cell agrees with at most half its orthogonal neighbors. For positive heights the count is twice $a_n$, where $a_0=0$, $a_1=1$, $a_2=4$, $a_3=9$ and $a_{n+4}=2a_{n+3}+a_{n+1}$. The recurrence has minimal order three over characteristic-zero fields.

The generating function and first-difference identity concern [A183304](https://oeis.org/A183304). The count supplies a premise for [008](#008).

[`MajorityArrays.main`](results/004-majority-arrays/MajorityArrays.lean#L361) · [`MajorityArrays.minimal`](results/004-majority-arrays/MajorityArrays.lean#L335)

<a id="008"></a>

### 008 · Fault-free tilings and binary arrays

**Resolution** · [Paper](results/008-tiling-bridge/TilingBridge.pdf) · [Lean source](results/008-tiling-bridge/TilingBridge.lean) · [Verification report](results/008-tiling-bridge/Verification.pdf) · [Stage 1](README.md#stage-1) · [v1.0.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.0.0)

For every $n\ge 4$, the number of L-tetromino tilings of a $4\times 2n$ rectangle with no vertical fault equals the number of admissible $(n-1)\times 3$ binary arrays. The formalization connects the cell and row definitions at the boundaries as well as in the interior.

The recurrence from [004](#004) supplies the missing hypothesis of a [conditional proof by Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/79615). The original statement is by @blakestone-x and the conditional proof by @nnkostov. The source retains the original credits and Apache 2.0 license. See [A084481](https://oeis.org/A084481) and [A183304](https://oeis.org/A183304).

[`TilingBridge.literal`](results/008-tiling-bridge/TilingBridge.lean#L2751) · [`TilingBridge.identity`](results/008-tiling-bridge/TilingBridge.lean#L2748)

[Back to topics](#research-catalogue)

## Recurrences and summation

<a id="005"></a>

### 005 · Hanna’s diagonal binomial sum

**Resolution** · [Paper](results/005-hanna-diagonal/HannaDiagonal.pdf) · [Lean source](results/005-hanna-diagonal/HannaDiagonal.lean) · [Verification report](results/005-hanna-diagonal/Verification.pdf) · [Stage 1](README.md#stage-1) · [v1.0.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.0.0)

The defining sum of [A137644](https://oeis.org/A137644) satisfies R. J. Mathar’s five-term recurrence. The proof checks the endpoints of a finite difference and derives a second-order differential equation for the ordinary generating function.

The statement includes the four initial values $1,3,16,95$.

[`HannaDiagonal.main`](results/005-hanna-diagonal/HannaDiagonal.lean#L277)

<a id="006"></a>

### 006 · A uniform recurrence for Hanna’s rows

**Generalization** · [Paper](results/006-hanna-rows/HannaRows.pdf) · [Lean source](results/006-hanna-rows/HannaRows.lean) · [Verification report](results/006-hanna-rows/Verification.pdf) · [Stage 1](README.md#stage-1) · [v1.0.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.0.0)

One recurrence of order five applies to every row of [A137634](https://oeis.org/A137634). In row two, the proof gives a second recurrence with quadratic coefficients for [A137637](https://oeis.org/A137637) and a differential equation for the generating function.

Both recurrences hold from column five onward.

[`HannaRows.main`](results/006-hanna-rows/HannaRows.lean#L384) · [`HannaRows.all_rows`](results/006-hanna-rows/HannaRows.lean#L253) · [`HannaRows.row_two`](results/006-hanna-rows/HannaRows.lean#L319)

<a id="009"></a>

### 009 · Finite telescoping certificates

**Method** · [Paper](results/009-sum-certificates/SumCertificates.pdf) · [Lean source](results/009-sum-certificates/SumCertificates.lean) · [Verification report](results/009-sum-certificates/Verification.pdf) · [Stage 1](README.md#stage-1) · [v1.0.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.0.0)

A finite rational sum vanishes exactly when its terms are consecutive differences of a sequence with equal endpoints. The Lean checker verifies the differences and both endpoints. Applications include the two Hanna recurrences, weighted binomial sums, squares and Franel numbers.

The file develops the examples from [005](#005) and [006](#006) as applications of the checker.

[`SumCertificates.sound`](results/009-sum-certificates/SumCertificates.lean#L26) · [`SumCertificates.complete`](results/009-sum-certificates/SumCertificates.lean#L32) · [`SumCertificates.franel`](results/009-sum-certificates/SumCertificates.lean#L688)

<a id="007"></a>

### 007 · Unit-circle zeros of Kimberling’s array

**Alternative proof** · [Paper](results/007-odd-fusion/OddFusion.pdf) · [Lean source](results/007-odd-fusion/OddFusion.lean) · [Verification report](results/007-odd-fusion/Verification.pdf) · [Stage 1](README.md#stage-1) · [v1.0.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.0.0)

Every complex zero of every row polynomial of [A202674](https://oeis.org/A202674) has modulus one. The proof starts with the antidiagonals of the odd-number self-fusion matrix and reduces the question to a statement about pairs of geometric sums.

Peter Bala posed the question on 7 December 2026. [Hudi He’s proof](https://oeis.org/A202674/a202674.pdf), dated 12 December, includes a [Lean formalization](https://github.com/BBBOYRE/oeis-lean-proofs/blob/7ee52867d635dba5fd353c647720a2553eb3d89f/A202674.lean). The argument here uses a recurrence in the row index and proves a nonvanishing result for pairs of geometric sums of arbitrary degrees.

[`OddFusion.roots_on_circle`](results/007-odd-fusion/OddFusion.lean#L281) · [`OddFusion.main`](results/007-odd-fusion/OddFusion.lean#L260)

[Back to topics](#research-catalogue)

## Pell equations

<a id="002"></a>

### 002 · Large gaps in the 392 problem

**Partial result** · [Paper](results/002-critical-gaps/LargeGaps.pdf) · [Lean source](results/002-critical-gaps/CriticalGaps.lean) · [Verification report](results/002-critical-gaps/Verification.pdf) · [Stage 1](README.md#stage-1) · [v1.0.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.0.0)

Given any bound, an entire arithmetic progression of critical indices forces every witness to have a larger gap $|u^2-2v^2|$. In particular, any finite set of starting pairs for the specified Pell orbits misses an entire progression.

This obstructs a class of constructions for [A260896](https://oeis.org/A260896). It does not rule out witnesses from other constructions.

[`CriticalGaps.unbounded_gaps`](results/002-critical-gaps/CriticalGaps.lean#L527) · [`CriticalGaps.finite_starters`](results/002-critical-gaps/CriticalGaps.lean#L588)

<a id="003"></a>

### 003 · Multiplicity in the 392 problem

**Partial result** · [Paper](results/003-pell-multiplicity/Multiplicity.pdf) · [Lean source](results/003-pell-multiplicity/PellMultiplicity.lean) · [Verification report](results/003-pell-multiplicity/Verification.pdf) · [Stage 1](README.md#stage-1) · [v1.0.0](https://github.com/MounirSY4/mathematical-research/releases/tag/v1.0.0)

For any positive integer $r$, every arithmetic progression of critical indices with positive common difference contains a subprogression on which at least $r$ distinct multipliers work. There are also progressions with many multipliers where every witness has a large gap.

The argument uses the obstruction from [002](#002). It leaves existence at every required index of [A260896](https://oeis.org/A260896) unresolved.

[`PellMultiplicity.many_on_progressions`](results/003-pell-multiplicity/PellMultiplicity.lean#L611) · [`PellMultiplicity.many_and_large`](results/003-pell-multiplicity/PellMultiplicity.lean#L1069)

[Back to topics](#research-catalogue)
