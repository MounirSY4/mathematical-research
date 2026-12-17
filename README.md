# Mathematical research

**Mounir Sy** · Combinatorics and number theory

Ten research notes with single-file Lean proofs and verification reports. Each report identifies the formal statements, their assumptions and the scope of the verification. The collection includes partial results and reusable methods. Lean checks the stated theorems. Historical priority and independent mathematical review are separate questions.

## Edge-magic graphs

[Oleg Pikhurko’s Problem 7](https://opikhurko.warwick.ac.uk/E/Pikhurko06dm.pdf#page=5) asks whether $M(n)/n^2$ converges, where $M(n)$ is the maximum number of edges in an edge-magic simple graph on $n$ vertices.

The proof establishes convergence and gives a supremum formula. The numerical value of the limit remains undetermined by this argument. In Lean, start with `Pikhurko.Attainable` and `Pikhurko.problem7_simpleGraph`. The key finite estimate is `Pikhurko.amplification`.

[Paper](results/010-pikhurko/Pikhurko.pdf) · [Lean proof](results/010-pikhurko/Pikhurko.lean) · [Verification report](results/010-pikhurko/Verification.pdf)

## Results

| No. | Subject | Result | Files |
| --- | --- | --- | --- |
| 010 | Edge-magic graphs | Convergence of the normalized maximum edge count | [Paper](results/010-pikhurko/Pikhurko.pdf) · [Lean](results/010-pikhurko/Pikhurko.lean) · [Report](results/010-pikhurko/Verification.pdf) |
| 009 | Finite telescoping | A certificate checker that accounts for endpoint terms | [Paper](results/009-sum-certificates/SumCertificates.pdf) · [Lean](results/009-sum-certificates/SumCertificates.lean) · [Report](results/009-sum-certificates/Verification.pdf) |
| 008 | Fault-free tilings | An identity relating A084481 and A183304 | [Paper](results/008-tiling-bridge/TilingBridge.pdf) · [Lean](results/008-tiling-bridge/TilingBridge.lean) · [Report](results/008-tiling-bridge/Verification.pdf) |
| 007 | Odd-number fusion | Unit-circle zeros of the antidiagonal polynomials | [Paper](results/007-odd-fusion/OddFusion.pdf) · [Lean](results/007-odd-fusion/OddFusion.lean) · [Report](results/007-odd-fusion/Verification.pdf) |
| 006 | Hanna’s array | A uniform row recurrence and a lower-degree recurrence for row two | [Paper](results/006-hanna-rows/HannaRows.pdf) · [Lean](results/006-hanna-rows/HannaRows.lean) · [Report](results/006-hanna-rows/Verification.pdf) |
| 005 | Hanna’s diagonal | A recurrence and a differential equation for the generating function | [Paper](results/005-hanna-diagonal/HannaDiagonal.pdf) · [Lean](results/005-hanna-diagonal/HannaDiagonal.lean) · [Report](results/005-hanna-diagonal/Verification.pdf) |
| 004 | Majority arrays | Counting three-column binary arrays and determining the minimal recurrence order | [Paper](results/004-majority-arrays/MajorityArrays.pdf) · [Lean](results/004-majority-arrays/MajorityArrays.lean) · [Report](results/004-majority-arrays/Verification.pdf) |
| 003 | Pell multiplicity | Arbitrarily many admissible multipliers on selected progressions | [Paper](results/003-pell-multiplicity/Multiplicity.pdf) · [Lean](results/003-pell-multiplicity/PellMultiplicity.lean) · [Report](results/003-pell-multiplicity/Verification.pdf) |
| 002 | Critical gaps | Obstructions to bounded-gap constructions in a Pell family | [Paper](results/002-critical-gaps/LargeGaps.pdf) · [Lean](results/002-critical-gaps/CriticalGaps.lean) · [Report](results/002-critical-gaps/Verification.pdf) |
| 001 | Separated permutations | Minimal recurrences for every separation parameter $k \ge 2$ | [Paper](results/001-separated-permutations/SeparatedPermutations.pdf) · [Lean](results/001-separated-permutations/SeparatedComplete.lean) · [Report](results/001-separated-permutations/Verification.pdf) |

Notes 002 and 003 concern [OEIS A260896](https://oeis.org/A260896). The existence question for every required index remains outside their scope. Note 008 combines the array recurrence in 004 with a [conditional proof from Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/79615).

## Check a proof

Install [Elan](https://github.com/leanprover/elan) and run the following commands from a terminal. The toolchain and Lake manifest pin Lean 4.33.0 and Mathlib revision `db584cd6d46c92f209a44c0f1c829460d327499d`.

```sh
git clone https://github.com/MounirSY4/mathematical-research.git
cd mathematical-research
lake exe cache get
lake env lean results/010-pikhurko/Pikhurko.lean
```

To check the full collection, run the following from the repository root after fetching the cache.

```sh
for proof in results/*/*.lean; do
  lake env lean "$proof" || exit 1
done
```

Each file prints axiom dependencies. See the individual reports for the original verification procedure and kernel replay details.

## Acknowledgments

Mounir Sy directed this work with OpenAI Codex.

The edge-magic graph proof draws on Cinna Davis’s sparse-difference and two-stamp constructions and Discovery Lab’s work on restricted additive bases. The paper gives the references. The tiling formalization retains the original contributors’ credits and Apache 2.0 license.
