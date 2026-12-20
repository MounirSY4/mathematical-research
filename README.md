# Mathematical research

**Mounir Sy** · Combinatorics and number theory

[![Lean verification](https://github.com/MounirSY4/mathematical-research/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/MounirSY4/mathematical-research/actions/workflows/verify.yml)
`29 research notes` `29 Lean formalizations` `Lean 4.33.0` `Mathlib 4.33.0`

[Catalogue](CATALOGUE.md) · [Verification](VERIFICATION.md) · [How to cite](#citation) · [Releases](https://github.com/MounirSY4/mathematical-research/releases)

## Featured results

### The sharp threshold for completing a Sidon set

Every infinite set of positive integers with unique unordered four-term sums extends to a set realizing each positive distance exactly once. For three-term sums the completion problem is complete analytic. Repeated summands are allowed.

[Read the paper](results/029-completion-threshold/TripleCompletion.pdf) · [Threshold in Lean](results/029-completion-threshold/TripleCompletion.lean#L3810) · [Higher orders](results/029-completion-threshold/TripleCompletion.lean#L1369) · [Prior work and scope](CATALOGUE.md#029) · [Verification report](results/029-completion-threshold/Verification.pdf)

### The complexity of completing a Sidon set

*Cilleruelo and Nathanson · [Problem 4.2 (2008)](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/combinatorica.pdf#page=12)*

Which Sidon sets of positive integers are contained in a perfect difference set? The class is complete analytic. No Borel test works even when every input lies between two fixed infinite Sidon sets.

One infinite Sidon set admits an extension representing every positive difference except $10^{8n}$, for any prescribed $n\ge 0$. The same starting set has no extension representing them all exactly once.

[Read the paper](results/028-sidon-completion/SidonCompletion.pdf) · [Complexity in Lean](results/028-sidon-completion/SidonCompletion.lean#L1903) · [One omission](results/028-sidon-completion/SidonCompletion.lean#L2236) · [Prior work and scope](CATALOGUE.md#028) · [Verification report](results/028-sidon-completion/Verification.pdf)

### Dense integer bases with prescribed representation functions

*Cilleruelo and Nathanson · [The upper-limit question for unique representation bases (2007)](https://arxiv.org/pdf/0708.2853#page=4)*

For each $h\ge 3$, there is a set $A$ of integers such that every integer is a sum of $h$ elements of $A$ in exactly one way, up to order. Repetitions are allowed. The same set has at least $c_h N^{1/h}$ elements in $[-N,N]$ for infinitely many $N$, for some $c_h>0$. Counting shows that the exponent is best possible.

[Read the paper](results/027-signed-bases/SignedBases.pdf) · [Unique representations in Lean](results/027-signed-bases/SignedBases.lean#L3240) · [Prescribed counts](results/027-signed-bases/SignedBases.lean#L2742) · [Prior work and scope](CATALOGUE.md#027) · [Verification report](results/027-signed-bases/Verification.pdf)

### Perfect difference sets and unique sums with exponent 2.99

*Progress on [Erdős #1194](https://www.erdosproblems.com/1194)*

On an infinite ruler, mark positive integers so that every positive distance $n$ occurs exactly once. How far along the ruler must you look to find the two marks? There is a single ruler on which the larger mark is always $O(n^{2.99})$. On the whole integer line, a second set gives the same bound for both unique differences and unique unordered sums.

[Read the paper](results/026-perfect-differences/PerfectDifferences.pdf) · [Positive integers in Lean](results/026-perfect-differences/PerfectDifferences.lean#L4220) · [Sums and differences in Lean](results/026-perfect-differences/PerfectDifferences.lean#L4115) · [Prior work and scope](CATALOGUE.md#026) · [Verification report](results/026-perfect-differences/Verification.pdf)

### Distinct summands in sparse additive bases

Suppose every sufficiently large integer is a sum of at most $h$ elements of $A$ with repetitions allowed, where $h\ge2$. Put $M(n)=1+|A\cap[1,n]|$. If $M(n)=O(n^{1/h})$, every sufficiently large $n$ is a sum of exactly $2h$ distinct positive elements of $A$. If $M(n)^{h-1}=o(n)$, exactly $3h-1$ distinct positive summands suffice.

[Read the paper](results/025-distinct-summands/DistinctSummands.pdf) · [Thin case in Lean](results/025-distinct-summands/DistinctSummands.lean#L1191) · [Sparse case](results/025-distinct-summands/DistinctSummands.lean#L1906) · [Prior work and scope](CATALOGUE.md#025) · [Verification report](results/025-distinct-summands/Verification.pdf)

### Restricted additive bases in cyclic groups and directions in finite planes

*Ben Green · [Prime variant after Problem 33](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18) · Andrew Granville · [Problem 5.2 in Croot and Lev](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=18)*

Choose the number of positions on a clock in advance. How few positions can we mark so that every position is a sum of two **distinct** marks? For every sufficiently large order $N$, a set $A$ of residues exists with

$$
\{x+y:x,y\in A,\ x\ne y\}=\mathbb Z/N\mathbb Z,\qquad |A|=(\sqrt{2}+o(1))\sqrt N.
$$

This includes prime orders. At order $q-1$, the construction gives points on the hyperbola $xy=1$ over a field of size $q$. Their chords realize every nonzero slope. Two extra points supply the axes. The minimum number of points determining every direction in the plane is $(\sqrt{2}+o(1))\sqrt q$ over all finite fields.

[Read the paper](results/013-strict-bases/Directions.pdf) · [All orders in Lean](results/013-strict-bases/Directions.lean#L4062) · [Prime orders](results/013-strict-bases/Directions.lean#L4077) · [Finite planes](results/013-strict-bases/Directions.lean#L4219) · [Verification report](results/013-strict-bases/Verification.pdf)

### An integrality correction for finite Sidon sets

*Upper bound in [Green’s Problem 31](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=17)*

For all $N\ge 10^{16}$ the maximum size of a Sidon subset of $\{1,\ldots,N\}$ is at most $\sqrt N+(2\sqrt2/3)N^{1/4}+5/12$. The previous [explicit estimate of Nakamoto Umaru](https://doi.org/10.5281/zenodo.24852846) has $4/9$ in the last term and applies from $10^7$. The saving of $1/36$ lowers the integer upper bound by one whenever $N=(72j^2)^2+81j^2$ with $j\ge10^4$.

[Read the paper](results/023-sidon-correction/SidonCorrection.pdf) · [Bound in Lean](results/023-sidon-correction/SidonCorrection.lean#L4211) · [Strict comparison](results/023-sidon-correction/SidonCorrection.lean#L4283) · [Verification report](results/023-sidon-correction/Verification.pdf)

### A uniform lower bound for Sidon sets in abelian groups of odd order

*A bound toward [Babai’s conjecture](https://arxiv.org/pdf/1705.07444v2#page=181) and the group question after [Green’s Problem 31](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=17)*

Every finite abelian group of odd order $n$ contains a Sidon set of size at least $n^{9/25}/8$, uniformly in its rank. The exponent improves on the classical $1/3$ on this class. The conjectured exponent is $1/2$. For powers of the cyclic group of order nine, [note 021](results/021-nine-sidon/NineSidon.pdf) reaches this scale and gives the exact maximum in dimension two.

[Read the paper](results/020-odd-sidon/OddSidon.pdf) · [Odd-order theorem in Lean](results/020-odd-sidon/OddSidon.lean#L828) · [Prior work and scope](CATALOGUE.md#020) · [Verification report](results/020-odd-sidon/Verification.pdf)

### Dense infinite rulers with prescribed representation functions

*Improved lower bounds for [infinite rulers](https://arxiv.org/pdf/2606.28651v3#page=9) and [generalized perfect difference sumsets](https://doi.org/10.1137/20M1338873)*

For every $g\ge2$ one set of nonnegative integers realizes each positive difference exactly $g$ times, has at most $g$ unordered representations of any sum, and satisfies $\limsup A(N)/\sqrt N\ge\sqrt{g-1}$. On the full integer line both counts can be prescribed.

[Read the paper](results/019-infinite-rulers/InfiniteRulers.pdf) · [Infinite rulers in Lean](results/019-infinite-rulers/InfiniteRulers.lean#L1154) · [Prior work and scope](CATALOGUE.md#019) · [Verification report](results/019-infinite-rulers/Verification.pdf)

### Digit cuts in dense sets with bounded representation functions

*Structural result toward [Green’s Problem 34](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18)*

For a dense $B_2[g]$ set in $[0,N)$, at most $\lfloor\log_2 g\rfloor$ polynomially separated interior cuts can have $o(\log N)$ mutual information between quotient and remainder. This number is sharp. The moduli need no divisibility relation. [Note 022](results/022-sum-codes/SumCodes.pdf) gives a complementary counting bound for the whole family. [Note 024](results/024-triple-sums/TripleSums.pdf) bounds the number of values needed to determine a map preserving triple-sum equalities.

[Read the paper](results/018-digit-cuts/DigitCuts.pdf) · [Information bound in Lean](results/018-digit-cuts/DigitCuts.lean#L875) · [Prior work and scope](CATALOGUE.md#018) · [Verification report](results/018-digit-cuts/Verification.pdf)

### Dense Sidon sets with small maximum gap

*Carter, O’Bryant and Tao · [Conjecture 7.4](https://arxiv.org/pdf/2610.36207v2#page=26)*

For every sufficiently large prime $p$ there is a Sidon set of $k=p-1$ integers in $[0,k^2)$ whose largest consecutive gap is $o(k^{3/2})$. This disproves the proposed positive lower bound at $\gamma=1$ and $b=0$.

[Read the paper](results/017-sidon-gaps/SmallGaps.pdf) · [Main theorem in Lean](results/017-sidon-gaps/SmallGaps.lean#L3089) · [Prior work and scope](CATALOGUE.md#017) · [Verification report](results/017-sidon-gaps/Verification.pdf)

## Research catalogue

Each title links to the paper. The [full catalogue](CATALOGUE.md) gives the scope, principal declarations and verification report for each result.

| ID | Paper | Field | Lean source |
| :-- | :-- | :-- | :-- |
| 029 | [The sharp threshold for completing a Sidon set](results/029-completion-threshold/TripleCompletion.pdf) | Additive number theory and descriptive set theory | [Proof](results/029-completion-threshold/TripleCompletion.lean) |
| 028 | [The complexity of completing a Sidon set](results/028-sidon-completion/SidonCompletion.pdf) | Additive number theory and descriptive set theory | [Proof](results/028-sidon-completion/SidonCompletion.lean) |
| 027 | [Dense integer bases with prescribed representation functions](results/027-signed-bases/SignedBases.pdf) | Additive number theory | [Proof](results/027-signed-bases/SignedBases.lean) |
| 026 | [Perfect difference sets and unique sums with exponent 2.99](results/026-perfect-differences/PerfectDifferences.pdf) | Additive number theory | [Proof](results/026-perfect-differences/PerfectDifferences.lean) |
| 025 | [Distinct summands in sparse additive bases](results/025-distinct-summands/DistinctSummands.pdf) | Additive number theory | [Proof](results/025-distinct-summands/DistinctSummands.lean) |
| 024 | [Triple-sum relations in dense Sidon sets](results/024-triple-sums/TripleSums.pdf) | Additive combinatorics | [Proof](results/024-triple-sums/TripleSums.lean) |
| 023 | [An integrality correction for finite Sidon sets](results/023-sidon-correction/SidonCorrection.pdf) | Additive combinatorics | [Proof](results/023-sidon-correction/SidonCorrection.lean) |
| 022 | [Counting sets with bounded sum representations](results/022-sum-codes/SumCodes.pdf) | Additive combinatorics | [Proof](results/022-sum-codes/SumCodes.lean) |
| 021 | [Sidon sets in powers of the cyclic group of order nine](results/021-nine-sidon/NineSidon.pdf) | Additive combinatorics | [Proof](results/021-nine-sidon/NineSidon.lean) |
| 020 | [A uniform lower bound for Sidon sets in abelian groups of odd order](results/020-odd-sidon/OddSidon.pdf) | Additive combinatorics | [Proof](results/020-odd-sidon/OddSidon.lean) |
| 019 | [Dense infinite rulers with prescribed representation functions](results/019-infinite-rulers/InfiniteRulers.pdf) | Additive combinatorics | [Proof](results/019-infinite-rulers/InfiniteRulers.lean) |
| 018 | [Digit cuts in dense sets with bounded representation functions](results/018-digit-cuts/DigitCuts.pdf) | Additive combinatorics | [Proof](results/018-digit-cuts/DigitCuts.lean) |
| 017 | [Dense Sidon sets with small maximum gap](results/017-sidon-gaps/SmallGaps.pdf) | Additive combinatorics | [Proof](results/017-sidon-gaps/SmallGaps.lean) |
| 016 | [Limits for additive and difference bases in powers of finite abelian groups](results/016-power-bases/PowerBases.pdf) | Additive combinatorics | [Proof](results/016-power-bases/PowerBases.lean) |
| 015 | [The sharp difference characteristic of finite dihedral groups](results/015-dihedral/Dihedral.pdf) | Combinatorial group theory | [Proof](results/015-dihedral/Dihedral.lean) |
| 014 | [Mean and maximum representation counts in cyclic bases](results/014-mean-peak/MeanPeak.pdf) | Additive combinatorics | [Proof](results/014-mean-peak/MeanPeak.lean) |
| 013 | [Restricted cyclic bases and directions in finite planes](results/013-strict-bases/Directions.pdf) | Additive combinatorics and finite geometry | [Proof](results/013-strict-bases/Directions.lean) |
| 012 | [Thin cyclic bases and directed circulants](results/012-green-33/Green33.pdf) | Additive combinatorics and graph theory | [Proof](results/012-green-33/Green33.lean) |
| 011 | [Cyclic difference bases](results/011-cyclic-bases/CyclicBases.pdf) | Additive combinatorics | [Proof](results/011-cyclic-bases/CyclicBases.lean) |
| 010 | [Edge-magic graph density](results/010-pikhurko/Pikhurko.pdf) | Extremal graph theory | [Proof](results/010-pikhurko/Pikhurko.lean) |
| 009 | [Finite telescoping certificates](results/009-sum-certificates/SumCertificates.pdf) | Symbolic summation | [Proof](results/009-sum-certificates/SumCertificates.lean) |
| 008 | [Fault-free L-tetromino tilings](results/008-tiling-bridge/TilingBridge.pdf) | Enumerative combinatorics | [Proof](results/008-tiling-bridge/TilingBridge.lean) |
| 007 | [Unit-circle zeros of Kimberling’s array](results/007-odd-fusion/OddFusion.pdf) | Polynomials | [Proof](results/007-odd-fusion/OddFusion.lean) |
| 006 | [Hanna’s row recurrences](results/006-hanna-rows/HannaRows.pdf) | Binomial sums | [Proof](results/006-hanna-rows/HannaRows.lean) |
| 005 | [Hanna’s diagonal recurrence](results/005-hanna-diagonal/HannaDiagonal.pdf) | Binomial sums | [Proof](results/005-hanna-diagonal/HannaDiagonal.lean) |
| 004 | [Three-column binary arrays](results/004-majority-arrays/MajorityArrays.pdf) | Enumerative combinatorics | [Proof](results/004-majority-arrays/MajorityArrays.lean) |
| 003 | [Multiplicity in the 392 problem](results/003-pell-multiplicity/Multiplicity.pdf) | Number theory | [Proof](results/003-pell-multiplicity/PellMultiplicity.lean) |
| 002 | [Large gaps in the 392 problem](results/002-critical-gaps/LargeGaps.pdf) | Number theory | [Proof](results/002-critical-gaps/CriticalGaps.lean) |
| 001 | [Separated permutations](results/001-separated-permutations/SeparatedPermutations.pdf) | Enumerative combinatorics | [Proof](results/001-separated-permutations/SeparatedComplete.lean) |

## How the proofs connect

Arrows show where an argument or construction enters another result. Each Lean file stands on its own with Mathlib.

```mermaid
flowchart LR
  A["002 · Gap obstruction"] --> B["003 · Multiplicity and large gaps"]
  C["004 · Array recurrence"] --> D["008 · Tiling identity"]
  E["Conditional tiling proof"] --> D
  F["005 · Diagonal recurrence"] --> H["009 · Telescoping certificates"]
  G["006 · Row recurrences"] --> H
  I["Sparse differences and two-stamp constructions"] --> K["010 · Edge-magic graphs"]
  J["Restricted additive bases"] --> K
  K --> L["011 · Cyclic difference bases"]
  M["Singer difference sets"] --> L
  K --> N["012 · Thin cyclic bases and directed circulants"]
  L --> N
  K --> O["013 · Restricted cyclic bases"]
  L --> O
  N --> O
  O --> P["013 · Directions in finite planes"]
  O --> Q["014 · Mean and maximum representation counts"]
  L --> Q
  L --> R["015 · Dihedral difference bases"]
  S["Complementary sets in group extensions"] --> T["016 · Bases in powers of finite groups"]
  U["Ruzsa sets and plane curves"] --> V["017 · Small gaps in dense Sidon sets"]
  W["Shared offsets in disjoint translates"] --> X["018 · Information in digit cuts"]
  U --> Y["019 · Prescribed differences and sums"]
  Z["Coset representatives and finite-field parabolas"] --> AA["020 · Sidon sets in odd-order groups"]
  AB["Witt addition and affine changes of coordinates"] --> AC["021 · Sidon sets in powers of Z/9Z"]
  AD["Weighted sampling and equal-sum pairs"] --> AE["022 · Counting sets with bounded sum representations"]
  AF["Umaru’s window estimates and integral counts"] --> AG["023 · Finite Sidon bound"]
  AE -->|Sidon construction| AH["024 · Triple-sum relations"]
  AI["Dimension bound from translates"] --> AH
  AJ["Popular differences and the Plünnecke–Ruzsa inequality"] --> AK["025 · Distinct summands in sparse bases"]
  AL["Overlapping congruence tests and signed pairs"] --> AM["026 · Perfect differences and unique sums"]
  AN["Separated finite sets and prescribed representations"] --> AO["027 · Dense integer bases"]
  AP["Compatible choices and unique differences"] --> AQ["028 · Sidon completion"]
```

## Verification

Each directory contains a paper, a Lean file and a verification report. The [verification guide](VERIFICATION.md) explains how to compile the proofs, inspect their axiom dependencies and replay them in a fresh kernel environment. The badge links to the latest checks on `main`.

The collection includes partial results and proof methods. Formal verification checks the Lean statements. Historical priority, the correspondence between a statement and its intended problem, and peer review require separate assessment.

## Citation

Cite the specific paper by author and title. Include the result ID and a link to the version you used. Copy a [BibTeX entry for an individual paper](CITATIONS.bib) or use the [citation file for the collection](CITATION.cff).

The papers and reports use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The Lean code and scripts use [Apache 2.0](LICENSES/Apache-2.0.txt). See [reuse terms](LICENSE) and [attribution notices](NOTICE).

## Acknowledgments

Mounir Sy directed this work with OpenAI Codex.

The catalogue credits earlier work used in the [restricted basis construction](CATALOGUE.md#013), the [cyclic sum construction](CATALOGUE.md#012), the [edge-magic construction](CATALOGUE.md#010) and the [tiling proof](CATALOGUE.md#008).
