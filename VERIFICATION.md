# Verify the collection

[Overview](README.md) · [Catalogue and theorem links](CATALOGUE.md) · [GitHub Actions](https://github.com/MounirSY4/mathematical-research/actions/workflows/verify.yml)

Each Lean file is self-contained apart from its Mathlib imports. Two files can include the same helper declarations, so check each in its own process. The scripts use Bash, Git, standard command-line utilities and [Elan](https://github.com/leanprover/elan).

## Reproduce version 1.19.0

Clone the public release on macOS or Linux. Omit `--branch v1.19.0` to check the latest commit instead.

```bash
git clone --branch v1.19.0 https://github.com/MounirSY4/mathematical-research.git
cd mathematical-research
shasum -a 256 -c results/SHA256SUMS
lean --version
bash scripts/cache.sh
lake env bash scripts/verify.sh
```

On Linux, `sha256sum --check results/SHA256SUMS` also works. The cache command fetches the imported Mathlib modules and their dependencies. If a cache download fails, check network access and retry the command. Use the full Lean toolchain, including `leantar` and `leanchecker`.

The final command compiles every source, checks its axiom reports and runs `leanchecker --fresh` on its compiled module. It stops on failure. For this release, expect the following final line.

```text
Passed 29 files, 4138 axiom reports and 29 fresh replays.
```

## Inspect a single proof

After fetching the cache, pass any one of the [catalogued Lean files](CATALOGUE.md) to the same command.

```bash
lake env bash scripts/verify.sh results/013-strict-bases/Directions.lean
```

The script prints a fresh directory under `.lake/checks/`. Each module has a copy of the exact Lean source, a compiled object, a `build.log` containing the axiom output, and a `replay.log`. For result 013, compare [the all-orders theorem](results/013-strict-bases/Directions.lean#L4062) and [the prime variant](results/013-strict-bases/Directions.lean#L4077) with [Green’s question](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=18). The [direction condition](results/013-strict-bases/Directions.lean#L4104) and [finite-field theorem](results/013-strict-bases/Directions.lean#L4219) give the geometric consequence.

For a direct check without the script or fresh replay, run

```bash
lake env lean -DwarningAsError=true results/013-strict-bases/Directions.lean
```

## Pinned environment

| Component | Release | Revision |
| :-- | :-- | :-- |
| [Lean](lean-toolchain) | 4.33.0 | `d8b18978322de05a8f3dba51ef03cf5461676c17` |
| [Mathlib](lake-manifest.json) | 4.33.0 | `db584cd6d46c92f209a44c0f1c829460d327499d` |

The [Lake configuration](lakefile.toml) supplies Mathlib. Use the verification script for the collection. A plain `lake build` does not check the standalone result files.

## Axiom reports

| ID | Source | Reports |
| :-- | :-- | --: |
| 029 | [TripleCompletion.lean](results/029-completion-threshold/TripleCompletion.lean) | 355 |
| 028 | [SidonCompletion.lean](results/028-sidon-completion/SidonCompletion.lean) | 179 |
| 027 | [SignedBases.lean](results/027-signed-bases/SignedBases.lean) | 204 |
| 026 | [PerfectDifferences.lean](results/026-perfect-differences/PerfectDifferences.lean) | 333 |
| 025 | [DistinctSummands.lean](results/025-distinct-summands/DistinctSummands.lean) | 79 |
| 024 | [TripleSums.lean](results/024-triple-sums/TripleSums.lean) | 52 |
| 023 | [SidonCorrection.lean](results/023-sidon-correction/SidonCorrection.lean) | 135 |
| 022 | [SumCodes.lean](results/022-sum-codes/SumCodes.lean) | 122 |
| 021 | [NineSidon.lean](results/021-nine-sidon/NineSidon.lean) | 91 |
| 020 | [OddSidon.lean](results/020-odd-sidon/OddSidon.lean) | 71 |
| 019 | [InfiniteRulers.lean](results/019-infinite-rulers/InfiniteRulers.lean) | 99 |
| 018 | [DigitCuts.lean](results/018-digit-cuts/DigitCuts.lean) | 148 |
| 017 | [SmallGaps.lean](results/017-sidon-gaps/SmallGaps.lean) | 242 |
| 016 | [PowerBases.lean](results/016-power-bases/PowerBases.lean) | 54 |
| 015 | [Dihedral.lean](results/015-dihedral/Dihedral.lean) | 60 |
| 014 | [MeanPeak.lean](results/014-mean-peak/MeanPeak.lean) | 444 |
| 013 | [Directions.lean](results/013-strict-bases/Directions.lean) | 327 |
| 012 | [Green33.lean](results/012-green-33/Green33.lean) | 222 |
| 011 | [CyclicBases.lean](results/011-cyclic-bases/CyclicBases.lean) | 52 |
| 010 | [Pikhurko.lean](results/010-pikhurko/Pikhurko.lean) | 256 |
| 009 | [SumCertificates.lean](results/009-sum-certificates/SumCertificates.lean) | 108 |
| 008 | [TilingBridge.lean](results/008-tiling-bridge/TilingBridge.lean) | 200 |
| 007 | [OddFusion.lean](results/007-odd-fusion/OddFusion.lean) | 43 |
| 006 | [HannaRows.lean](results/006-hanna-rows/HannaRows.lean) | 64 |
| 005 | [HannaDiagonal.lean](results/005-hanna-diagonal/HannaDiagonal.lean) | 42 |
| 004 | [MajorityArrays.lean](results/004-majority-arrays/MajorityArrays.lean) | 56 |
| 003 | [PellMultiplicity.lean](results/003-pell-multiplicity/PellMultiplicity.lean) | 46 |
| 002 | [CriticalGaps.lean](results/002-critical-gaps/CriticalGaps.lean) | 25 |
| 001 | [SeparatedComplete.lean](results/001-separated-permutations/SeparatedComplete.lean) | 29 |
| | **Total** | **4138** |

The [script](scripts/verify.sh) treats Lean warnings as errors. It screens the source for `sorry`, `admit`, `axiom` and `native_decide`. It requires one report per explicit `#print axioms` command. Each report must list no axioms or a subset of `propext`, `Classical.choice` and `Quot.sound`.

These are counts of reports. They include definitions and supporting lemmas, and some declarations occur in more than one file. The verification PDF in each directory identifies the principal theorems and describes the original checks.

## Fresh replay and scope

[LeanChecker](https://github.com/leanprover/lean4/blob/v4.33.0/src/LeanChecker.lean) replays the module and its imports in an empty Lean environment with `--fresh`. This uses Lean’s own kernel. Reviewers still need to compare the formal definitions with the mathematical questions. Verification does not establish priority or peer review.

The [workflow](.github/workflows/verify.yml) checks the [87 file hashes](results/SHA256SUMS) and runs the same script on Ubuntu with up to three concurrent processes. It runs on pushes to `main`, pull requests and manual requests. New runs queue behind an active check on the same ref. The run summary lists each source that completed compilation, axiom audit and fresh replay.
