# Mathematical research

**Mounir Sy** · Combinatorics and number theory

[![Lean verification](https://github.com/MounirSY4/mathematical-research/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/MounirSY4/mathematical-research/actions/workflows/verify.yml)
`10 research notes` `10 Lean formalizations` `Lean 4.33.0` `Mathlib 4.33.0`

[Catalogue](CATALOGUE.md) · [Verification](VERIFICATION.md) · [How to cite](#citation) · [Releases](https://github.com/MounirSY4/mathematical-research/releases)

## Featured result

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
  E["Open Math Agents · Conditional proof"] --> D
  F["005 · Diagonal recurrence"] --> H["009 · Telescoping certificates"]
  G["006 · Row recurrences"] --> H
  I["Cinna Davis · Sparse differences and two-stamp constructions"] --> K["010 · Edge-magic graphs"]
  J["Discovery Lab · Restricted additive bases"] --> K
```

## Verification

Each directory contains a paper, a Lean file and a verification report. The [verification guide](VERIFICATION.md) explains how to compile the proofs, inspect their axiom dependencies and replay them in a fresh kernel environment. The badge links to the latest checks on `main`.

The collection includes partial results and proof methods. Formal verification checks the Lean statements. Historical priority, the correspondence between a statement and its intended problem, and peer review require separate assessment.

## Citation

Cite the specific paper by author and title. Include the result ID and a link to the version you used. Copy a [BibTeX entry for an individual paper](CITATIONS.bib) or use the [citation file for the collection](CITATION.cff).

The papers and reports use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The Lean code and scripts use [Apache 2.0](LICENSES/Apache-2.0.txt). See [reuse terms](LICENSE) and [attribution notices](NOTICE).


## Acknowledgments

Mounir Sy directed this work with OpenAI Codex.

The edge-magic construction draws on Cinna Davis’s [sparse-difference](https://itsdavis.com/solved-conjectures/results/erdos-819-quasi-sidon/sharp/) and [two-stamp](https://itsdavis.com/solved-conjectures/results/rohrbach-finite-bases/) constructions and Discovery Lab’s [restricted additive bases](https://github.com/yukari-C-byte/restricted-additive-2-bases). The tiling proof builds on [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/79615), with the original statement by @blakestone-x and the conditional proof by @nnkostov.
