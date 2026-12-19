# Mathematical research

**Mounir Sy** · Combinatorics and number theory

[![Lean verification](https://github.com/MounirSY4/mathematical-research/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/MounirSY4/mathematical-research/actions/workflows/verify.yml)
`19 research notes` `19 Lean formalizations` `Lean 4.33.0` `Mathlib 4.33.0`

[Catalogue](CATALOGUE.md) · [Verification](VERIFICATION.md) · [How to cite](#citation) · [Releases](https://github.com/MounirSY4/mathematical-research/releases)

## Featured results

### Dense infinite rulers with prescribed representation functions

*Improved lower bounds for [infinite rulers](https://arxiv.org/pdf/2606.28651v3#page=9) and [generalized perfect difference sumsets](https://doi.org/10.1137/20M1338873)*

For every $g\ge2$ one set of nonnegative integers realizes each positive difference exactly $g$ times, has at most $g$ unordered representations of any sum, and satisfies $\limsup A(N)/\sqrt N\ge\sqrt{g-1}$. On the full integer line both counts can be prescribed.

[Read the paper](results/019-infinite-rulers/InfiniteRulers.pdf) · [Infinite rulers in Lean](results/019-infinite-rulers/InfiniteRulers.lean#L1154) · [Prior work and scope](CATALOGUE.md#019) · [Verification report](results/019-infinite-rulers/Verification.pdf)

### Digit cuts in dense sets with bounded representation functions

*Structural result toward [Green’s Problem 34](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18)*

For a dense $B_2[g]$ set in $[0,N)$, at most $\lfloor\log_2 g\rfloor$ polynomially separated interior cuts can have $o(\log N)$ mutual information between quotient and remainder. This number is sharp. The moduli need no divisibility relation.

[Read the paper](results/018-digit-cuts/DigitCuts.pdf) · [Information bound in Lean](results/018-digit-cuts/DigitCuts.lean#L875) · [Prior work and scope](CATALOGUE.md#018) · [Verification report](results/018-digit-cuts/Verification.pdf)

### Dense Sidon sets with small maximum gap

*Carter, O’Bryant and Tao · [Conjecture 7.4](https://arxiv.org/pdf/2610.36207v2#page=26)*

For every sufficiently large prime $p$ there is a Sidon set of $k=p-1$ integers in $[0,k^2)$ whose largest consecutive gap is $o(k^{3/2})$. This disproves the proposed positive lower bound at $\gamma=1$ and $b=0$.

[Read the paper](results/017-sidon-gaps/SmallGaps.pdf) · [Main theorem in Lean](results/017-sidon-gaps/SmallGaps.lean#L3089) · [Prior work and scope](CATALOGUE.md#017) · [Verification report](results/017-sidon-gaps/Verification.pdf)

### Limits for additive and difference bases in powers of finite abelian groups

*Li and Yip · [Section 5, Question 2](https://arxiv.org/pdf/2509.24034#page=16)*

Require every element of $G^n$ to have at least $g$ ordered representations by sums of two marks. For any nontrivial finite abelian group $G$ of square order, the minimum number of marks divided by $\sqrt{g|G|^n}$ converges for every fixed $g\ge1$. The same conclusion holds for differences. For arbitrary nontrivial finite abelian groups, we obtain separate limits along even and odd exponents.

[Read the paper](results/016-power-bases/PowerBases.pdf) · [Additive limit in Lean](results/016-power-bases/PowerBases.lean#L773) · [Prior work and scope](CATALOGUE.md#016) · [Verification report](results/016-power-bases/Verification.pdf)

### The sharp difference characteristic of finite dihedral groups

*Banakh and Gavrylkiv · [Question 10](https://arxiv.org/pdf/1704.02472#page=4)*

How many symmetries of a regular polygon suffice to express every symmetry as a quotient of two chosen ones? For the dihedral group of order $2n$, the minimum is at most $8\sqrt{n/11}$. The regular 11-gon attains equality.

[Read the paper](results/015-dihedral/Dihedral.pdf) · [Supremum in Lean](results/015-dihedral/Dihedral.lean#L908) · [Prior work and scope](CATALOGUE.md#015) · [Verification report](results/015-dihedral/Verification.pdf)

### Mean and maximum representation counts in cyclic bases

*Ding and Zhao · [Conjectures 3.3 and 3.5](https://arxiv.org/pdf/2307.12311v6#page=6)*

Can one additive basis minimize both the average and the largest number of ways to represent a residue? For every sufficiently large cyclic group the answer is **no**. The minimum mean tends to two, counting ordered pairs. Along any sequence of bases approaching that mean, the maximum tends to infinity. Other bases keep the maximum bounded.

[Read the paper](results/014-mean-peak/MeanPeak.pdf) · [Separation in Lean](results/014-mean-peak/MeanPeak.lean#L5824) · [Prior work and scope](CATALOGUE.md#014) · [Verification report](results/014-mean-peak/Verification.pdf)

### Restricted additive bases in cyclic groups and directions in finite planes

*Ben Green · [Prime variant after Problem 33](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18) · Andrew Granville · [Problem 5.2 in Croot and Lev](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=18)*

Choose the number of positions on a clock in advance. How few positions can we mark so that every position is a sum of two **distinct** marks? For every sufficiently large order $N$, a set $A$ of residues exists with

$$
\{x+y:x,y\in A,\ x\ne y\}=\mathbb Z/N\mathbb Z,\qquad |A|=(\sqrt{2}+o(1))\sqrt N.
$$

This includes prime orders. At order $q-1$, the construction gives points on the hyperbola $xy=1$ over a field of size $q$. Their chords realize every nonzero slope. Two extra points supply the axes. The minimum number of points determining every direction in the plane is $(\sqrt{2}+o(1))\sqrt q$ over all finite fields.

[Read the paper](results/013-strict-bases/Directions.pdf) · [All orders in Lean](results/013-strict-bases/Directions.lean#L4062) · [Prime orders](results/013-strict-bases/Directions.lean#L4077) · [Finite planes](results/013-strict-bases/Directions.lean#L4219) · [Verification report](results/013-strict-bases/Verification.pdf)

### Thin additive bases in cyclic groups and directed circulants of diameter two

*Ben Green · [100 Open Problems, Problem 33](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18)*

How few marks on a clock can generate every position by adding two marked positions? A mark can be used twice. For arbitrarily large orders $q$, there are sets $A$ with

$$
A+A=\mathbb Z/q\mathbb Z,\qquad |A|=(\sqrt{2}+o(1))\sqrt q.
$$

Counting unordered pairs shows that the constant is optimal. The same construction gives a sharp graph bound. The largest directed circulant of outdegree $d$ and diameter two has $(1/2+o(1))d^2$ vertices as $d$ grows. [Result 013](CATALOGUE.md#013) extends the additive result to prescribed orders.

[Read the paper](results/012-green-33/Green33.pdf) · [Green 33 in Lean](results/012-green-33/Green33.lean#L2409) · [Graph theorem](results/012-green-33/Green33.lean#L2595) · [Verification report](results/012-green-33/Verification.pdf)

### Difference bases in cyclic groups of arbitrary order

*Banakh and Gavrylkiv · [Problem 4.20 and its consequences](https://arxiv.org/pdf/1702.02631v6#page=10) · 2017*

How many marks on a circle of $N$ equally spaced positions suffice to realize every displacement as a difference of two marks? If $\Delta(C_N)$ is the minimum, then

$$
\lim_{N\to\infty} \frac{\Delta(C_N)}{\sqrt N}=1.
$$

The proof compares two integer representatives of each displacement. In most blocks, signed division absorbs the carry caused by changing the modulus. One shared set of extra marks covers the exceptional blocks.

[Read the paper](results/011-cyclic-bases/CyclicBases.pdf) · [Inspect the Lean theorem](results/011-cyclic-bases/CyclicBases.lean#L927) · [Verification report](results/011-cyclic-bases/Verification.pdf)

### Convergence of the maximum edge density of edge-magic graphs

*Oleg Pikhurko, Problem 7 · [2003 preprint](https://arxiv.org/abs/math/0309029) · [2006 publication, p. 2101](https://opikhurko.warwick.ac.uk/E/Pikhurko06dm.pdf#page=5)*

An edge-magic labelling assigns the integers from $1$ to $n+m$ exactly once to the vertices and edges of a graph. Each edge and its two endpoints must have the same total label sum as every other edge.

Let $M(n)$ be the largest number of edges in an edge-magic simple graph on $n$ vertices. How does this maximum grow? The paper proves that

$$
\lim_{n\to\infty}\frac{M(n)}{n^2}
= \sup_{k\in\mathbb{N},\ k\ge 4}\frac{k^2+M(k^2)}{(k^2+25k)^2}.
$$

The construction amplifies a finite labelling and repairs the missing sums. The formula establishes convergence and leaves the numerical value of the limit undetermined.

[Read the paper](results/010-pikhurko/Pikhurko.pdf) · [Inspect the Lean theorem](results/010-pikhurko/Pikhurko.lean#L2914) · [Verification report](results/010-pikhurko/Verification.pdf)

## Research catalogue

Each title links to the paper. The [full catalogue](CATALOGUE.md) gives the scope, principal declarations and verification report for each result.

| ID | Paper | Field | Lean source |
| :-- | :-- | :-- | :-- |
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
