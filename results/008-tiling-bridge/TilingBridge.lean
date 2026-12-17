import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional identity between A084481 and A183304
Mounir Sy. 13 December 2026. Distributed under Apache-2.0 (text at end).

Parts I and II adapted from the Open Math Agents project,
https://github.com/lefttosolve2/open-math-agents/pull/79615
Proof head 0cf6c1e572e25cd56e11d9c42815246afeb25555.
Original statement by @blakestone-x, conditional proof by @nnkostov.
Changes: combined imports, removed the outstanding statement stub,
and bound the conditional theorem directly to its proof here.
Part III extracts the array recurrence from MajorityArrays (M. Sy).
Part IV supplies the equivalence and closes the implication.
-/

/- Part I -/

/-!
# A084481 and A183304

Source: https://oeis.org/A084481 and https://oeis.org/A183304
Credit: @blakestone-x

Mathar (2022) proposes an implication from the generating function of the
binary-array count to the equality of the two counts at indices greater than 3.
The hypothesis below gives the coefficients after clearing the denominator.
-/

namespace OMA.S_oeis_a084481

abbrev TileCell (n : ℕ) := Fin 4 × Fin (2 * n)
abbrev LatticePoint := ℤ × ℤ

/-- The directions of the long and short arms are perpendicular coordinate units. -/
def perpendicularUnits (u v : LatticePoint) : Prop :=
  ((u.1 = 0 ∧ (u.2 = 1 ∨ u.2 = -1)) ∧
   (v.2 = 0 ∧ (v.1 = 1 ∨ v.1 = -1))) ∨
  ((u.2 = 0 ∧ (u.1 = 1 ∨ u.1 = -1)) ∧
   (v.1 = 0 ∧ (v.2 = 1 ∨ v.2 = -1)))

/-- The set of four lattice cells of an L, allowing every rotation and reflection. -/
def isLTile {n : ℕ} (t : Finset (TileCell n)) : Prop :=
  ∃ (c u v : LatticePoint), perpendicularUnits u v ∧
    t.image (fun a => ((a.1.val : ℤ), (a.2.val : ℤ))) =
      {c, (c.1 + u.1, c.2 + u.2), (c.1 + 2*u.1, c.2 + 2*u.2),
          (c.1 + v.1, c.2 + v.2)}

/-- Every cell is covered exactly once, and every interior vertical cut crosses a tile. -/
def faultFreeTiling {n : ℕ} (tiles : Finset (Finset (TileCell n))) : Prop :=
  (∀ t ∈ tiles, isLTile t) ∧
  (∀ c : TileCell n, ∃! t : Finset (TileCell n), t ∈ tiles ∧ c ∈ t) ∧
  (∀ k : ℕ, 0 < k → k < 2*n →
    ∃ t ∈ tiles, (∃ a ∈ t, a.2.val < k) ∧ (∃ b ∈ t, k ≤ b.2.val))

noncomputable def tilingCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (@faultFreeTiling n)).card

abbrev ArrayCell (n : ℕ) := Fin n × Fin 3

/-- Orthogonal neighbors share an edge inside the rectangle. -/
def adjacent {n : ℕ} (a b : ArrayCell n) : Prop :=
  (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
  (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))

noncomputable def neighbors {n : ℕ} (a : ArrayCell n) : Finset (ArrayCell n) := by
  classical
  exact Finset.univ.filter (adjacent a)

/-- No cell agrees with a strict majority of its neighbors. -/
def validArray {n : ℕ} (bits : ArrayCell n → Bool) : Prop :=
  ∀ a, 2 * ((neighbors a).filter (fun b => bits a = bits b)).card ≤ (neighbors a).card

/-- A183304 is half the number of valid arrays. Its series has zero constant term. -/
noncomputable def arrayCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (@validArray n)).card / 2

/-- Coefficientwise form of B(x) = x(1+x)^2/(1-2x-x^3). -/
def arrayGeneratingFunction : Prop :=
  arrayCount 0 = 0 ∧ arrayCount 1 = 1 ∧ arrayCount 2 = 4 ∧ arrayCount 3 = 9 ∧
  ∀ k : ℕ, arrayCount (k+4) = 2 * arrayCount (k+3) + arrayCount (k+1)

/-- The conditional equality of A084481 and twice the preceding term of A183304. -/
def Target : Prop :=
  arrayGeneratingFunction → ∀ n : ℕ, 3 < n → tilingCount n = 2 * arrayCount (n-1)

end OMA.S_oeis_a084481

/- Part II -/

/-!
Proof of OEIS A084481 / A183304 conditional identity (Mathar 2022).

Every L-tetromino in `Fin 4 × Fin (2*n)` has a unique leftmost column `c` and anchored shape
`p : Fin 20` of width 2 or 3. Partitioning a tiling by leftmost column yields a sequence of
column slices `w : Fin (2*n) → Fin 53` (the 53 pairwise-disjoint subsets of `Fin 20`, each of
size at most 2). Tracking the occupied cells protruding into the next two columns yields a
23-state finite automaton whose fault-free walks of length `2*n` are in bijection with
`faultFreeTiling`. The resulting transfer-matrix count `dp (2*n - 1) sStart` satisfies
`dp (m + 12) s = 2 * dp (m + 10) s + dp (m + 6) s` for all `m` and all 23 states `s`, with
initial values `18, 38, 84` at `n = 4, 5, 6`, matching `2 * arrayCount (n - 1)` for all `n > 3`.
-/

namespace OMA.P_oeis_a084481

open OMA.S_oeis_a084481

private abbrev Mask := Fin 4 → Bool
private abbrev State := Mask × Mask

private def mkMask (b0 b1 b2 b3 : Bool) : Mask := fun r =>
  match r.val with
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | _ => b3

private def emptyMask : Mask := fun _ => false
private def emptyState : State := (emptyMask, emptyMask)

private def patIn (p : Fin 20) (r : Fin 4) (dc : Fin 3) : Bool :=
  match p.val with
  | 0 => (r == 0 && dc == 0) || (r == 0 && dc == 1) || (r == 0 && dc == 2) || (r == 1 && dc == 0)
  | 1 => (r == 0 && dc == 0) || (r == 0 && dc == 1) || (r == 0 && dc == 2) || (r == 1 && dc == 2)
  | 2 => (r == 0 && dc == 0) || (r == 0 && dc == 1) || (r == 1 && dc == 0) || (r == 2 && dc == 0)
  | 3 => (r == 0 && dc == 0) || (r == 0 && dc == 1) || (r == 1 && dc == 1) || (r == 2 && dc == 1)
  | 4 => (r == 0 && dc == 0) || (r == 1 && dc == 0) || (r == 1 && dc == 1) || (r == 1 && dc == 2)
  | 5 => (r == 0 && dc == 0) || (r == 1 && dc == 0) || (r == 2 && dc == 0) || (r == 2 && dc == 1)
  | 6 => (r == 0 && dc == 1) || (r == 1 && dc == 1) || (r == 2 && dc == 0) || (r == 2 && dc == 1)
  | 7 => (r == 0 && dc == 2) || (r == 1 && dc == 0) || (r == 1 && dc == 1) || (r == 1 && dc == 2)
  | 8 => (r == 1 && dc == 0) || (r == 1 && dc == 1) || (r == 1 && dc == 2) || (r == 2 && dc == 0)
  | 9 => (r == 1 && dc == 0) || (r == 1 && dc == 1) || (r == 1 && dc == 2) || (r == 2 && dc == 2)
  | 10 => (r == 1 && dc == 0) || (r == 1 && dc == 1) || (r == 2 && dc == 0) || (r == 3 && dc == 0)
  | 11 => (r == 1 && dc == 0) || (r == 1 && dc == 1) || (r == 2 && dc == 1) || (r == 3 && dc == 1)
  | 12 => (r == 1 && dc == 0) || (r == 2 && dc == 0) || (r == 2 && dc == 1) || (r == 2 && dc == 2)
  | 13 => (r == 1 && dc == 0) || (r == 2 && dc == 0) || (r == 3 && dc == 0) || (r == 3 && dc == 1)
  | 14 => (r == 1 && dc == 1) || (r == 2 && dc == 1) || (r == 3 && dc == 0) || (r == 3 && dc == 1)
  | 15 => (r == 1 && dc == 2) || (r == 2 && dc == 0) || (r == 2 && dc == 1) || (r == 2 && dc == 2)
  | 16 => (r == 2 && dc == 0) || (r == 2 && dc == 1) || (r == 2 && dc == 2) || (r == 3 && dc == 0)
  | 17 => (r == 2 && dc == 0) || (r == 2 && dc == 1) || (r == 2 && dc == 2) || (r == 3 && dc == 2)
  | 18 => (r == 2 && dc == 0) || (r == 3 && dc == 0) || (r == 3 && dc == 1) || (r == 3 && dc == 2)
  | 19 => (r == 2 && dc == 2) || (r == 3 && dc == 0) || (r == 3 && dc == 1) || (r == 3 && dc == 2)
  | _ => false

private def patWidth (p : Fin 20) : ℕ :=
  match p.val with
  | 0 => 3
  | 1 => 3
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | 5 => 2
  | 6 => 2
  | 7 => 3
  | 8 => 3
  | 9 => 3
  | 10 => 2
  | 11 => 2
  | 12 => 3
  | 13 => 2
  | 14 => 2
  | 15 => 3
  | 16 => 3
  | 17 => 3
  | 18 => 3
  | 19 => 3
  | _ => 2

private def patWit (p : Fin 20) : ℤ × ℤ × LatticePoint × LatticePoint :=
  match p.val with
  | 0 => (0, 0, (0, 1), (1, 0))
  | 1 => (0, 2, (0, -1), (1, 0))
  | 2 => (0, 0, (1, 0), (0, 1))
  | 3 => (0, 1, (1, 0), (0, -1))
  | 4 => (1, 0, (0, 1), (-1, 0))
  | 5 => (2, 0, (-1, 0), (0, 1))
  | 6 => (2, 1, (-1, 0), (0, -1))
  | 7 => (1, 2, (0, -1), (-1, 0))
  | 8 => (1, 0, (0, 1), (1, 0))
  | 9 => (1, 2, (0, -1), (1, 0))
  | 10 => (1, 0, (1, 0), (0, 1))
  | 11 => (1, 1, (1, 0), (0, -1))
  | 12 => (2, 0, (0, 1), (-1, 0))
  | 13 => (3, 0, (-1, 0), (0, 1))
  | 14 => (3, 1, (-1, 0), (0, -1))
  | 15 => (2, 2, (0, -1), (-1, 0))
  | 16 => (2, 0, (0, 1), (1, 0))
  | 17 => (2, 2, (0, -1), (1, 0))
  | 18 => (3, 0, (0, 1), (-1, 0))
  | 19 => (3, 2, (0, -1), (-1, 0))
  | _ => (0, 0, (0, 1), (1, 0))

private def patBitMask (p : Fin 20) : ℕ :=
  match p.val with
  | 0 => 15
  | 1 => 39
  | 2 => 75
  | 3 => 147
  | 4 => 57
  | 5 => 201
  | 6 => 210
  | 7 => 60
  | 8 => 120
  | 9 => 312
  | 10 => 600
  | 11 => 1176
  | 12 => 456
  | 13 => 1608
  | 14 => 1680
  | 15 => 480
  | 16 => 960
  | 17 => 2496
  | 18 => 3648
  | 19 => 3840
  | _ => 0

private def orients (o : Fin 8) : LatticePoint × LatticePoint :=
  match o.val with
  | 0 => ((0, 1), (1, 0))
  | 1 => ((0, 1), (-1, 0))
  | 2 => ((0, -1), (1, 0))
  | 3 => ((0, -1), (-1, 0))
  | 4 => ((1, 0), (0, 1))
  | 5 => ((1, 0), (0, -1))
  | 6 => ((-1, 0), (0, 1))
  | _ => ((-1, 0), (0, -1))

private def orientPat (r0 : Fin 4) (c0 : Fin 3) (o : Fin 8) : Fin 20 :=
  match (r0.val, c0.val, o.val) with
  | (0, 0, 0) => ⟨0, by decide⟩
  | (0, 0, 4) => ⟨2, by decide⟩
  | (0, 1, 5) => ⟨3, by decide⟩
  | (0, 2, 2) => ⟨1, by decide⟩
  | (1, 0, 0) => ⟨8, by decide⟩
  | (1, 0, 1) => ⟨4, by decide⟩
  | (1, 0, 4) => ⟨10, by decide⟩
  | (1, 1, 5) => ⟨11, by decide⟩
  | (1, 2, 2) => ⟨9, by decide⟩
  | (1, 2, 3) => ⟨7, by decide⟩
  | (2, 0, 0) => ⟨16, by decide⟩
  | (2, 0, 1) => ⟨12, by decide⟩
  | (2, 0, 6) => ⟨5, by decide⟩
  | (2, 1, 7) => ⟨6, by decide⟩
  | (2, 2, 2) => ⟨17, by decide⟩
  | (2, 2, 3) => ⟨15, by decide⟩
  | (3, 0, 1) => ⟨18, by decide⟩
  | (3, 0, 6) => ⟨13, by decide⟩
  | (3, 1, 7) => ⟨14, by decide⟩
  | (3, 2, 3) => ⟨19, by decide⟩
  | _ => ⟨0, by decide⟩

private def sliceList (sl : Fin 53) : List (Fin 20) :=
  match sl.val with
  | 0 => []
  | 1 => [⟨0, by decide⟩]
  | 2 => [⟨0, by decide⟩, ⟨14, by decide⟩]
  | 3 => [⟨0, by decide⟩, ⟨15, by decide⟩]
  | 4 => [⟨0, by decide⟩, ⟨16, by decide⟩]
  | 5 => [⟨0, by decide⟩, ⟨17, by decide⟩]
  | 6 => [⟨0, by decide⟩, ⟨18, by decide⟩]
  | 7 => [⟨0, by decide⟩, ⟨19, by decide⟩]
  | 8 => [⟨1, by decide⟩]
  | 9 => [⟨1, by decide⟩, ⟨10, by decide⟩]
  | 10 => [⟨1, by decide⟩, ⟨11, by decide⟩]
  | 11 => [⟨1, by decide⟩, ⟨12, by decide⟩]
  | 12 => [⟨1, by decide⟩, ⟨13, by decide⟩]
  | 13 => [⟨1, by decide⟩, ⟨14, by decide⟩]
  | 14 => [⟨1, by decide⟩, ⟨16, by decide⟩]
  | 15 => [⟨1, by decide⟩, ⟨17, by decide⟩]
  | 16 => [⟨1, by decide⟩, ⟨18, by decide⟩]
  | 17 => [⟨1, by decide⟩, ⟨19, by decide⟩]
  | 18 => [⟨2, by decide⟩]
  | 19 => [⟨2, by decide⟩, ⟨14, by decide⟩]
  | 20 => [⟨2, by decide⟩, ⟨19, by decide⟩]
  | 21 => [⟨3, by decide⟩]
  | 22 => [⟨3, by decide⟩, ⟨13, by decide⟩]
  | 23 => [⟨3, by decide⟩, ⟨18, by decide⟩]
  | 24 => [⟨3, by decide⟩, ⟨19, by decide⟩]
  | 25 => [⟨4, by decide⟩]
  | 26 => [⟨4, by decide⟩, ⟨16, by decide⟩]
  | 27 => [⟨4, by decide⟩, ⟨17, by decide⟩]
  | 28 => [⟨4, by decide⟩, ⟨18, by decide⟩]
  | 29 => [⟨4, by decide⟩, ⟨19, by decide⟩]
  | 30 => [⟨5, by decide⟩]
  | 31 => [⟨5, by decide⟩, ⟨19, by decide⟩]
  | 32 => [⟨6, by decide⟩]
  | 33 => [⟨6, by decide⟩, ⟨19, by decide⟩]
  | 34 => [⟨7, by decide⟩]
  | 35 => [⟨7, by decide⟩, ⟨16, by decide⟩]
  | 36 => [⟨7, by decide⟩, ⟨17, by decide⟩]
  | 37 => [⟨7, by decide⟩, ⟨18, by decide⟩]
  | 38 => [⟨7, by decide⟩, ⟨19, by decide⟩]
  | 39 => [⟨8, by decide⟩]
  | 40 => [⟨8, by decide⟩, ⟨19, by decide⟩]
  | 41 => [⟨9, by decide⟩]
  | 42 => [⟨9, by decide⟩, ⟨18, by decide⟩]
  | 43 => [⟨10, by decide⟩]
  | 44 => [⟨11, by decide⟩]
  | 45 => [⟨12, by decide⟩]
  | 46 => [⟨13, by decide⟩]
  | 47 => [⟨14, by decide⟩]
  | 48 => [⟨15, by decide⟩]
  | 49 => [⟨16, by decide⟩]
  | 50 => [⟨17, by decide⟩]
  | 51 => [⟨18, by decide⟩]
  | 52 => [⟨19, by decide⟩]
  | _ => []

private def slicePats (sl : Fin 53) : Finset (Fin 20) := (sliceList sl).toFinset

private def sliceIn (sl : Fin 53) (r : Fin 4) (dc : Fin 3) : Bool :=
  (sliceList sl).any (fun p => patIn p r dc)

private def sliceMask0 (sl : Fin 53) : Fin 16 :=
  match sl.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨11, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨15, by decide⟩
  | 5 => ⟨7, by decide⟩
  | 6 => ⟨15, by decide⟩
  | 7 => ⟨11, by decide⟩
  | 8 => ⟨1, by decide⟩
  | 9 => ⟨15, by decide⟩
  | 10 => ⟨3, by decide⟩
  | 11 => ⟨7, by decide⟩
  | 12 => ⟨15, by decide⟩
  | 13 => ⟨9, by decide⟩
  | 14 => ⟨13, by decide⟩
  | 15 => ⟨5, by decide⟩
  | 16 => ⟨13, by decide⟩
  | 17 => ⟨9, by decide⟩
  | 18 => ⟨7, by decide⟩
  | 19 => ⟨15, by decide⟩
  | 20 => ⟨15, by decide⟩
  | 21 => ⟨1, by decide⟩
  | 22 => ⟨15, by decide⟩
  | 23 => ⟨13, by decide⟩
  | 24 => ⟨9, by decide⟩
  | 25 => ⟨3, by decide⟩
  | 26 => ⟨15, by decide⟩
  | 27 => ⟨7, by decide⟩
  | 28 => ⟨15, by decide⟩
  | 29 => ⟨11, by decide⟩
  | 30 => ⟨7, by decide⟩
  | 31 => ⟨15, by decide⟩
  | 32 => ⟨4, by decide⟩
  | 33 => ⟨12, by decide⟩
  | 34 => ⟨2, by decide⟩
  | 35 => ⟨14, by decide⟩
  | 36 => ⟨6, by decide⟩
  | 37 => ⟨14, by decide⟩
  | 38 => ⟨10, by decide⟩
  | 39 => ⟨6, by decide⟩
  | 40 => ⟨14, by decide⟩
  | 41 => ⟨2, by decide⟩
  | 42 => ⟨14, by decide⟩
  | 43 => ⟨14, by decide⟩
  | 44 => ⟨2, by decide⟩
  | 45 => ⟨6, by decide⟩
  | 46 => ⟨14, by decide⟩
  | 47 => ⟨8, by decide⟩
  | 48 => ⟨4, by decide⟩
  | 49 => ⟨12, by decide⟩
  | 50 => ⟨4, by decide⟩
  | 51 => ⟨12, by decide⟩
  | 52 => ⟨8, by decide⟩
  | _ => ⟨0, by decide⟩

private def sliceMask1 (sl : Fin 53) : Fin 16 :=
  match sl.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨15, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨5, by decide⟩
  | 6 => ⟨9, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨1, by decide⟩
  | 9 => ⟨3, by decide⟩
  | 10 => ⟨15, by decide⟩
  | 11 => ⟨5, by decide⟩
  | 12 => ⟨9, by decide⟩
  | 13 => ⟨15, by decide⟩
  | 14 => ⟨5, by decide⟩
  | 15 => ⟨5, by decide⟩
  | 16 => ⟨9, by decide⟩
  | 17 => ⟨9, by decide⟩
  | 18 => ⟨1, by decide⟩
  | 19 => ⟨15, by decide⟩
  | 20 => ⟨9, by decide⟩
  | 21 => ⟨7, by decide⟩
  | 22 => ⟨15, by decide⟩
  | 23 => ⟨15, by decide⟩
  | 24 => ⟨15, by decide⟩
  | 25 => ⟨2, by decide⟩
  | 26 => ⟨6, by decide⟩
  | 27 => ⟨6, by decide⟩
  | 28 => ⟨10, by decide⟩
  | 29 => ⟨10, by decide⟩
  | 30 => ⟨4, by decide⟩
  | 31 => ⟨12, by decide⟩
  | 32 => ⟨7, by decide⟩
  | 33 => ⟨15, by decide⟩
  | 34 => ⟨2, by decide⟩
  | 35 => ⟨6, by decide⟩
  | 36 => ⟨6, by decide⟩
  | 37 => ⟨10, by decide⟩
  | 38 => ⟨10, by decide⟩
  | 39 => ⟨2, by decide⟩
  | 40 => ⟨10, by decide⟩
  | 41 => ⟨2, by decide⟩
  | 42 => ⟨10, by decide⟩
  | 43 => ⟨2, by decide⟩
  | 44 => ⟨14, by decide⟩
  | 45 => ⟨4, by decide⟩
  | 46 => ⟨8, by decide⟩
  | 47 => ⟨14, by decide⟩
  | 48 => ⟨4, by decide⟩
  | 49 => ⟨4, by decide⟩
  | 50 => ⟨4, by decide⟩
  | 51 => ⟨8, by decide⟩
  | 52 => ⟨8, by decide⟩
  | _ => ⟨0, by decide⟩

private def sliceMask2 (sl : Fin 53) : Fin 16 :=
  match sl.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨13, by decide⟩
  | 6 => ⟨9, by decide⟩
  | 7 => ⟨13, by decide⟩
  | 8 => ⟨3, by decide⟩
  | 9 => ⟨3, by decide⟩
  | 10 => ⟨3, by decide⟩
  | 11 => ⟨7, by decide⟩
  | 12 => ⟨3, by decide⟩
  | 13 => ⟨3, by decide⟩
  | 14 => ⟨7, by decide⟩
  | 15 => ⟨15, by decide⟩
  | 16 => ⟨11, by decide⟩
  | 17 => ⟨15, by decide⟩
  | 18 => ⟨0, by decide⟩
  | 19 => ⟨0, by decide⟩
  | 20 => ⟨12, by decide⟩
  | 21 => ⟨0, by decide⟩
  | 22 => ⟨0, by decide⟩
  | 23 => ⟨8, by decide⟩
  | 24 => ⟨12, by decide⟩
  | 25 => ⟨2, by decide⟩
  | 26 => ⟨6, by decide⟩
  | 27 => ⟨14, by decide⟩
  | 28 => ⟨10, by decide⟩
  | 29 => ⟨14, by decide⟩
  | 30 => ⟨0, by decide⟩
  | 31 => ⟨12, by decide⟩
  | 32 => ⟨0, by decide⟩
  | 33 => ⟨12, by decide⟩
  | 34 => ⟨3, by decide⟩
  | 35 => ⟨7, by decide⟩
  | 36 => ⟨15, by decide⟩
  | 37 => ⟨11, by decide⟩
  | 38 => ⟨15, by decide⟩
  | 39 => ⟨2, by decide⟩
  | 40 => ⟨14, by decide⟩
  | 41 => ⟨6, by decide⟩
  | 42 => ⟨14, by decide⟩
  | 43 => ⟨0, by decide⟩
  | 44 => ⟨0, by decide⟩
  | 45 => ⟨4, by decide⟩
  | 46 => ⟨0, by decide⟩
  | 47 => ⟨0, by decide⟩
  | 48 => ⟨6, by decide⟩
  | 49 => ⟨4, by decide⟩
  | 50 => ⟨12, by decide⟩
  | 51 => ⟨8, by decide⟩
  | 52 => ⟨12, by decide⟩
  | _ => ⟨0, by decide⟩

private def singleSliceIdx (p : Fin 20) : Fin 53 :=
  match p.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨8, by decide⟩
  | 2 => ⟨18, by decide⟩
  | 3 => ⟨21, by decide⟩
  | 4 => ⟨25, by decide⟩
  | 5 => ⟨30, by decide⟩
  | 6 => ⟨32, by decide⟩
  | 7 => ⟨34, by decide⟩
  | 8 => ⟨39, by decide⟩
  | 9 => ⟨41, by decide⟩
  | 10 => ⟨43, by decide⟩
  | 11 => ⟨44, by decide⟩
  | 12 => ⟨45, by decide⟩
  | 13 => ⟨46, by decide⟩
  | 14 => ⟨47, by decide⟩
  | 15 => ⟨48, by decide⟩
  | 16 => ⟨49, by decide⟩
  | 17 => ⟨50, by decide⟩
  | 18 => ⟨51, by decide⟩
  | 19 => ⟨52, by decide⟩
  | _ => ⟨0, by decide⟩

private def pairSliceIdx (p1 p2 : Fin 20) : Fin 53 :=
  match (p1.val, p2.val) with
  | (0, 14) => ⟨2, by decide⟩
  | (0, 15) => ⟨3, by decide⟩
  | (0, 16) => ⟨4, by decide⟩
  | (0, 17) => ⟨5, by decide⟩
  | (0, 18) => ⟨6, by decide⟩
  | (0, 19) => ⟨7, by decide⟩
  | (1, 10) => ⟨9, by decide⟩
  | (1, 11) => ⟨10, by decide⟩
  | (1, 12) => ⟨11, by decide⟩
  | (1, 13) => ⟨12, by decide⟩
  | (1, 14) => ⟨13, by decide⟩
  | (1, 16) => ⟨14, by decide⟩
  | (1, 17) => ⟨15, by decide⟩
  | (1, 18) => ⟨16, by decide⟩
  | (1, 19) => ⟨17, by decide⟩
  | (2, 14) => ⟨19, by decide⟩
  | (2, 19) => ⟨20, by decide⟩
  | (3, 13) => ⟨22, by decide⟩
  | (3, 18) => ⟨23, by decide⟩
  | (3, 19) => ⟨24, by decide⟩
  | (4, 16) => ⟨26, by decide⟩
  | (4, 17) => ⟨27, by decide⟩
  | (4, 18) => ⟨28, by decide⟩
  | (4, 19) => ⟨29, by decide⟩
  | (5, 19) => ⟨31, by decide⟩
  | (6, 19) => ⟨33, by decide⟩
  | (7, 16) => ⟨35, by decide⟩
  | (7, 17) => ⟨36, by decide⟩
  | (7, 18) => ⟨37, by decide⟩
  | (7, 19) => ⟨38, by decide⟩
  | (8, 19) => ⟨40, by decide⟩
  | (9, 18) => ⟨42, by decide⟩
  | _ => ⟨0, by decide⟩

private def sliceInv (l : List (Fin 20)) : Fin 53 :=
  match l with
  | [] => ⟨0, by decide⟩
  | [⟨0, _⟩] => ⟨1, by decide⟩
  | [⟨1, _⟩] => ⟨8, by decide⟩
  | [⟨2, _⟩] => ⟨18, by decide⟩
  | [⟨3, _⟩] => ⟨21, by decide⟩
  | [⟨4, _⟩] => ⟨25, by decide⟩
  | [⟨5, _⟩] => ⟨30, by decide⟩
  | [⟨6, _⟩] => ⟨32, by decide⟩
  | [⟨7, _⟩] => ⟨34, by decide⟩
  | [⟨8, _⟩] => ⟨39, by decide⟩
  | [⟨9, _⟩] => ⟨41, by decide⟩
  | [⟨10, _⟩] => ⟨43, by decide⟩
  | [⟨11, _⟩] => ⟨44, by decide⟩
  | [⟨12, _⟩] => ⟨45, by decide⟩
  | [⟨13, _⟩] => ⟨46, by decide⟩
  | [⟨14, _⟩] => ⟨47, by decide⟩
  | [⟨15, _⟩] => ⟨48, by decide⟩
  | [⟨16, _⟩] => ⟨49, by decide⟩
  | [⟨17, _⟩] => ⟨50, by decide⟩
  | [⟨18, _⟩] => ⟨51, by decide⟩
  | [⟨19, _⟩] => ⟨52, by decide⟩
  | [⟨0, _⟩, ⟨14, _⟩] => ⟨2, by decide⟩
  | [⟨0, _⟩, ⟨15, _⟩] => ⟨3, by decide⟩
  | [⟨0, _⟩, ⟨16, _⟩] => ⟨4, by decide⟩
  | [⟨0, _⟩, ⟨17, _⟩] => ⟨5, by decide⟩
  | [⟨0, _⟩, ⟨18, _⟩] => ⟨6, by decide⟩
  | [⟨0, _⟩, ⟨19, _⟩] => ⟨7, by decide⟩
  | [⟨1, _⟩, ⟨10, _⟩] => ⟨9, by decide⟩
  | [⟨1, _⟩, ⟨11, _⟩] => ⟨10, by decide⟩
  | [⟨1, _⟩, ⟨12, _⟩] => ⟨11, by decide⟩
  | [⟨1, _⟩, ⟨13, _⟩] => ⟨12, by decide⟩
  | [⟨1, _⟩, ⟨14, _⟩] => ⟨13, by decide⟩
  | [⟨1, _⟩, ⟨16, _⟩] => ⟨14, by decide⟩
  | [⟨1, _⟩, ⟨17, _⟩] => ⟨15, by decide⟩
  | [⟨1, _⟩, ⟨18, _⟩] => ⟨16, by decide⟩
  | [⟨1, _⟩, ⟨19, _⟩] => ⟨17, by decide⟩
  | [⟨2, _⟩, ⟨14, _⟩] => ⟨19, by decide⟩
  | [⟨2, _⟩, ⟨19, _⟩] => ⟨20, by decide⟩
  | [⟨3, _⟩, ⟨13, _⟩] => ⟨22, by decide⟩
  | [⟨3, _⟩, ⟨18, _⟩] => ⟨23, by decide⟩
  | [⟨3, _⟩, ⟨19, _⟩] => ⟨24, by decide⟩
  | [⟨4, _⟩, ⟨16, _⟩] => ⟨26, by decide⟩
  | [⟨4, _⟩, ⟨17, _⟩] => ⟨27, by decide⟩
  | [⟨4, _⟩, ⟨18, _⟩] => ⟨28, by decide⟩
  | [⟨4, _⟩, ⟨19, _⟩] => ⟨29, by decide⟩
  | [⟨5, _⟩, ⟨19, _⟩] => ⟨31, by decide⟩
  | [⟨6, _⟩, ⟨19, _⟩] => ⟨33, by decide⟩
  | [⟨7, _⟩, ⟨16, _⟩] => ⟨35, by decide⟩
  | [⟨7, _⟩, ⟨17, _⟩] => ⟨36, by decide⟩
  | [⟨7, _⟩, ⟨18, _⟩] => ⟨37, by decide⟩
  | [⟨7, _⟩, ⟨19, _⟩] => ⟨38, by decide⟩
  | [⟨8, _⟩, ⟨19, _⟩] => ⟨40, by decide⟩
  | [⟨9, _⟩, ⟨18, _⟩] => ⟨42, by decide⟩
  | _ => ⟨0, by decide⟩

private def patDisj (p1 p2 : Fin 20) : Bool :=
  decide (∀ (r : Fin 4) (dc : Fin 3), ¬ (patIn p1 r dc = true ∧ patIn p2 r dc = true))

private def stateOf (s : Fin 23) : State :=
  match s.val with
  | 0 => (mkMask false false false false, mkMask false false false false)
  | 1 => (mkMask true true false false, mkMask true true false false)
  | 2 => (mkMask true true false false, mkMask false true true false)
  | 3 => (mkMask true false true false, mkMask true false true false)
  | 4 => (mkMask false true true false, mkMask true true false false)
  | 5 => (mkMask false true true false, mkMask false true true false)
  | 6 => (mkMask false true true false, mkMask false false true true)
  | 7 => (mkMask true true true false, mkMask true false false false)
  | 8 => (mkMask true true true false, mkMask false false true false)
  | 9 => (mkMask true false false true, mkMask true true false false)
  | 10 => (mkMask true false false true, mkMask true false false true)
  | 11 => (mkMask true false false true, mkMask false false true true)
  | 12 => (mkMask false true false true, mkMask false true false true)
  | 13 => (mkMask true true false true, mkMask false true false false)
  | 14 => (mkMask true true false true, mkMask false false false true)
  | 15 => (mkMask false false true true, mkMask false true true false)
  | 16 => (mkMask false false true true, mkMask false false true true)
  | 17 => (mkMask true false true true, mkMask true false false false)
  | 18 => (mkMask true false true true, mkMask false false true false)
  | 19 => (mkMask false true true true, mkMask false true false false)
  | 20 => (mkMask false true true true, mkMask false false false true)
  | 21 => (mkMask true true true true, mkMask false false false false)
  | 22 => (mkMask true true true true, mkMask true true true true)
  | _ => emptyState

private def stateMask0 (s : Fin 23) : Fin 16 :=
  match s.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨6, by decide⟩
  | 7 => ⟨7, by decide⟩
  | 8 => ⟨7, by decide⟩
  | 9 => ⟨9, by decide⟩
  | 10 => ⟨9, by decide⟩
  | 11 => ⟨9, by decide⟩
  | 12 => ⟨10, by decide⟩
  | 13 => ⟨11, by decide⟩
  | 14 => ⟨11, by decide⟩
  | 15 => ⟨12, by decide⟩
  | 16 => ⟨12, by decide⟩
  | 17 => ⟨13, by decide⟩
  | 18 => ⟨13, by decide⟩
  | 19 => ⟨14, by decide⟩
  | 20 => ⟨14, by decide⟩
  | 21 => ⟨15, by decide⟩
  | 22 => ⟨15, by decide⟩
  | _ => ⟨0, by decide⟩

private def stateMask1 (s : Fin 23) : Fin 16 :=
  match s.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨6, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨3, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨12, by decide⟩
  | 7 => ⟨1, by decide⟩
  | 8 => ⟨4, by decide⟩
  | 9 => ⟨3, by decide⟩
  | 10 => ⟨9, by decide⟩
  | 11 => ⟨12, by decide⟩
  | 12 => ⟨10, by decide⟩
  | 13 => ⟨2, by decide⟩
  | 14 => ⟨8, by decide⟩
  | 15 => ⟨6, by decide⟩
  | 16 => ⟨12, by decide⟩
  | 17 => ⟨1, by decide⟩
  | 18 => ⟨4, by decide⟩
  | 19 => ⟨2, by decide⟩
  | 20 => ⟨8, by decide⟩
  | 21 => ⟨0, by decide⟩
  | 22 => ⟨15, by decide⟩
  | _ => ⟨0, by decide⟩

private def sStart : Fin 23 := ⟨0, by decide⟩
private def sEnd : Fin 23 := ⟨21, by decide⟩

private def stepOk (st : State) (sl : Fin 53) : Bool :=
  decide ((∀ r : Fin 4, ¬ (st.1 r = true ∧ sliceIn sl r 0 = true)) ∧
          (∀ r : Fin 4, ¬ (st.2 r = true ∧ sliceIn sl r 1 = true)) ∧
          (∀ r : Fin 4, (st.1 r || sliceIn sl r 0) = true))

private def nextState (st : State) (sl : Fin 53) : State :=
  (fun r => st.2 r || sliceIn sl r 1, fun r => sliceIn sl r 2)

private def stateEdges (s : Fin 23) : List (Fin 53 × Fin 23) :=
  match s.val with
  | 0 => [(⟨4, by decide⟩, ⟨3, by decide⟩), (⟨6, by decide⟩, ⟨10, by decide⟩), (⟨9, by decide⟩, ⟨1, by decide⟩), (⟨12, by decide⟩, ⟨9, by decide⟩), (⟨19, by decide⟩, ⟨21, by decide⟩), (⟨20, by decide⟩, ⟨11, by decide⟩), (⟨22, by decide⟩, ⟨21, by decide⟩), (⟨26, by decide⟩, ⟨5, by decide⟩), (⟨28, by decide⟩, ⟨12, by decide⟩), (⟨31, by decide⟩, ⟨16, by decide⟩)]
  | 1 => [(⟨49, by decide⟩, ⟨8, by decide⟩), (⟨51, by decide⟩, ⟨14, by decide⟩)]
  | 2 => [(⟨51, by decide⟩, ⟨20, by decide⟩)]
  | 3 => [(⟨38, by decide⟩, ⟨22, by decide⟩)]
  | 4 => []
  | 5 => [(⟨17, by decide⟩, ⟨22, by decide⟩)]
  | 6 => []
  | 7 => [(⟨47, by decide⟩, ⟨21, by decide⟩), (⟨52, by decide⟩, ⟨11, by decide⟩)]
  | 8 => [(⟨52, by decide⟩, ⟨16, by decide⟩)]
  | 9 => [(⟨45, by decide⟩, ⟨8, by decide⟩)]
  | 10 => [(⟨36, by decide⟩, ⟨22, by decide⟩), (⟨39, by decide⟩, ⟨13, by decide⟩), (⟨45, by decide⟩, ⟨18, by decide⟩)]
  | 11 => [(⟨39, by decide⟩, ⟨19, by decide⟩)]
  | 12 => [(⟨15, by decide⟩, ⟨22, by decide⟩)]
  | 13 => [(⟨48, by decide⟩, ⟨5, by decide⟩), (⟨50, by decide⟩, ⟨6, by decide⟩)]
  | 14 => [(⟨32, by decide⟩, ⟨21, by decide⟩), (⟨48, by decide⟩, ⟨15, by decide⟩), (⟨50, by decide⟩, ⟨16, by decide⟩)]
  | 15 => [(⟨1, by decide⟩, ⟨7, by decide⟩)]
  | 16 => [(⟨1, by decide⟩, ⟨17, by decide⟩), (⟨25, by decide⟩, ⟨19, by decide⟩)]
  | 17 => [(⟨34, by decide⟩, ⟨1, by decide⟩), (⟨41, by decide⟩, ⟨2, by decide⟩), (⟨44, by decide⟩, ⟨21, by decide⟩)]
  | 18 => [(⟨34, by decide⟩, ⟨4, by decide⟩), (⟨41, by decide⟩, ⟨5, by decide⟩)]
  | 19 => [(⟨8, by decide⟩, ⟨1, by decide⟩)]
  | 20 => [(⟨8, by decide⟩, ⟨9, by decide⟩), (⟨21, by decide⟩, ⟨21, by decide⟩)]
  | 21 => [(⟨0, by decide⟩, ⟨0, by decide⟩)]
  | 22 => [(⟨0, by decide⟩, ⟨21, by decide⟩)]
  | _ => []

private def edgeNext (s : Fin 23) (sl : Fin 53) : Option (Fin 23) :=
  match (s.val, sl.val) with
  | (0, 4) => some ⟨3, by decide⟩
  | (0, 6) => some ⟨10, by decide⟩
  | (0, 9) => some ⟨1, by decide⟩
  | (0, 12) => some ⟨9, by decide⟩
  | (0, 19) => some ⟨21, by decide⟩
  | (0, 20) => some ⟨11, by decide⟩
  | (0, 22) => some ⟨21, by decide⟩
  | (0, 26) => some ⟨5, by decide⟩
  | (0, 28) => some ⟨12, by decide⟩
  | (0, 31) => some ⟨16, by decide⟩
  | (1, 49) => some ⟨8, by decide⟩
  | (1, 51) => some ⟨14, by decide⟩
  | (2, 51) => some ⟨20, by decide⟩
  | (3, 38) => some ⟨22, by decide⟩
  | (5, 17) => some ⟨22, by decide⟩
  | (7, 47) => some ⟨21, by decide⟩
  | (7, 52) => some ⟨11, by decide⟩
  | (8, 52) => some ⟨16, by decide⟩
  | (9, 45) => some ⟨8, by decide⟩
  | (10, 36) => some ⟨22, by decide⟩
  | (10, 39) => some ⟨13, by decide⟩
  | (10, 45) => some ⟨18, by decide⟩
  | (11, 39) => some ⟨19, by decide⟩
  | (12, 15) => some ⟨22, by decide⟩
  | (13, 48) => some ⟨5, by decide⟩
  | (13, 50) => some ⟨6, by decide⟩
  | (14, 32) => some ⟨21, by decide⟩
  | (14, 48) => some ⟨15, by decide⟩
  | (14, 50) => some ⟨16, by decide⟩
  | (15, 1) => some ⟨7, by decide⟩
  | (16, 1) => some ⟨17, by decide⟩
  | (16, 25) => some ⟨19, by decide⟩
  | (17, 34) => some ⟨1, by decide⟩
  | (17, 41) => some ⟨2, by decide⟩
  | (17, 44) => some ⟨21, by decide⟩
  | (18, 34) => some ⟨4, by decide⟩
  | (18, 41) => some ⟨5, by decide⟩
  | (19, 8) => some ⟨1, by decide⟩
  | (20, 8) => some ⟨9, by decide⟩
  | (20, 21) => some ⟨21, by decide⟩
  | (21, 0) => some ⟨0, by decide⟩
  | (22, 0) => some ⟨21, by decide⟩
  | _ => none

-- Computable DP and linear-time memoized vector version
private def dp : ℕ → Fin 23 → ℕ
  | 0, s => if s = sEnd then 1 else 0
  | m + 1, s =>
    if s = sEnd then 0
    else ((stateEdges s).map (fun e => if e.2 = sStart then 0 else dp m e.2)).sum

private def dpStep (v : List ℕ) : List ℕ :=
  (List.finRange 23).map (fun s =>
    if s = sEnd then 0
    else ((stateEdges s).map (fun e => if e.2 = sStart then 0 else v.getD e.2.val 0)).sum)

private def dpVec : ℕ → List ℕ
  | 0 => (List.finRange 23).map (fun s => if s = sEnd then 1 else 0)
  | m + 1 => dpStep (dpVec m)

private lemma getD_map_finRange {n : ℕ} (f : Fin n → ℕ) (s : Fin n) :
    ((List.finRange n).map f).getD s.val 0 = f s := by
  simp [List.getD]

private lemma dp_eq_dpVec (m : ℕ) : ∀ s : Fin 23, dp m s = (dpVec m).getD s.val 0 := by
  induction m with
  | zero =>
    intro s
    simp only [dp, dpVec]
    rw [getD_map_finRange]
  | succ m ih =>
    intro s
    simp only [dp, dpVec, dpStep]
    rw [getD_map_finRange]
    by_cases hs : s = sEnd
    · simp only [hs, ↓reduceIte]
    · simp only [hs, ↓reduceIte]
      congr 1
      refine List.map_congr_left ?_
      intro e _
      by_cases he : e.2 = sStart
      · simp only [he, ↓reduceIte]
      · simp only [he, ↓reduceIte]
        exact ih e.2

private lemma dpVec_0 : dpVec 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] := by decide
private lemma dpVec_1 : dpVec 1 = [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1] := by
  rw [show dpVec 1 = dpStep (dpVec 0) from rfl, dpVec_0]; decide
private lemma dpVec_2 : dpVec 2 = [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] := by
  rw [show dpVec 2 = dpStep (dpVec 1) from rfl, dpVec_1]; decide
private lemma dpVec_3 : dpVec 3 = [6, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0] := by
  rw [show dpVec 3 = dpStep (dpVec 2) from rfl, dpVec_2]; decide
private lemma dpVec_4 : dpVec 4 = [0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0] := by
  rw [show dpVec 4 = dpStep (dpVec 3) from rfl, dpVec_3]; decide
private lemma dpVec_5 : dpVec 5 = [10, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 3, 1, 0, 0] := by
  rw [show dpVec 5 = dpStep (dpVec 4) from rfl, dpVec_4]; decide
private lemma dpVec_6 : dpVec 6 = [0, 6, 1, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 1, 6, 0, 0, 0, 0, 0, 0] := by
  rw [show dpVec 6 = dpStep (dpVec 5) from rfl, dpVec_5]; decide
private lemma dpVec_7 : dpVec 7 = [18, 0, 0, 0, 0, 0, 0, 3, 6, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 6, 3, 0, 0] := by
  rw [show dpVec 7 = dpStep (dpVec 6) from rfl, dpVec_6]; decide
private lemma dpVec_8 : dpVec 8 = [0, 13, 3, 0, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 3, 13, 0, 0, 0, 0, 0, 0] := by
  rw [show dpVec 8 = dpStep (dpVec 7) from rfl, dpVec_7]; decide
private lemma dpVec_9 : dpVec 9 = [38, 0, 0, 0, 0, 0, 0, 6, 13, 0, 0, 0, 0, 0, 16, 0, 0, 16, 0, 13, 6, 0, 0] := by
  rw [show dpVec 9 = dpStep (dpVec 8) from rfl, dpVec_8]; decide
private lemma dpVec_10 : dpVec 10 = [0, 29, 6, 0, 0, 0, 0, 0, 0, 13, 0, 13, 0, 0, 0, 6, 29, 0, 0, 0, 0, 0, 0] := by
  rw [show dpVec 10 = dpStep (dpVec 9) from rfl, dpVec_9]; decide
private lemma dpVec_11 : dpVec 11 = [84, 0, 0, 0, 0, 0, 0, 13, 29, 0, 0, 0, 0, 0, 35, 0, 0, 35, 0, 29, 13, 0, 0] := by
  rw [show dpVec 11 = dpStep (dpVec 10) from rfl, dpVec_10]; decide
private lemma dpVec_12 : dpVec 12 = [0, 64, 13, 0, 0, 0, 0, 0, 0, 29, 0, 29, 0, 0, 0, 13, 64, 0, 0, 0, 0, 0, 0] := by
  rw [show dpVec 12 = dpStep (dpVec 11) from rfl, dpVec_11]; decide

private lemma dp_base_rec : ∀ s : Fin 23, dp 12 s = 2 * dp 10 s + dp 6 s := by
  intro s
  rw [dp_eq_dpVec 12, dp_eq_dpVec 10, dp_eq_dpVec 6, dpVec_12, dpVec_10, dpVec_6]
  revert s
  decide

private lemma dp_init : dp 7 sStart = 18 ∧ dp 9 sStart = 38 ∧ dp 11 sStart = 84 := by
  rw [dp_eq_dpVec 7, dp_eq_dpVec 9, dp_eq_dpVec 11, dpVec_7, dpVec_9, dpVec_11]
  decide

private lemma dp_rec (m : ℕ) : ∀ s : Fin 23, dp (m + 12) s = 2 * dp (m + 10) s + dp (m + 6) s := by
  induction m with
  | zero => exact dp_base_rec
  | succ m ih =>
    intro s
    have h1 : m + 1 + 12 = (m + 12) + 1 := by omega
    have h2 : m + 1 + 10 = (m + 10) + 1 := by omega
    have h3 : m + 1 + 6 = (m + 6) + 1 := by omega
    rw [h1, h2, h3]
    simp only [dp]
    by_cases hs : s = sEnd
    · simp only [hs, ↓reduceIte]
    · simp only [hs, ↓reduceIte]
      have hsum : ∀ l : List (Fin 53 × Fin 23),
          (l.map (fun e => if e.2 = sStart then 0 else dp (m + 12) e.2)).sum =
            2 * (l.map (fun e => if e.2 = sStart then 0 else dp (m + 10) e.2)).sum +
              (l.map (fun e => if e.2 = sStart then 0 else dp (m + 6) e.2)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons e es ihl =>
          simp only [List.map_cons, List.sum_cons]
          by_cases he : e.2 = sStart
          · simp only [he, ↓reduceIte]
            omega
          · simp only [he, ↓reduceIte]
            have := ih e.2
            omega
      exact hsum (stateEdges s)

-- Fast O(1)-kernel decide properties
private lemma patIn_width_bound :
    ∀ (p : Fin 20) (r : Fin 4) (dc : Fin 3), patIn p r dc = true → dc.val < patWidth p := by
  decide

private lemma patIn_col0_nonempty : ∀ p : Fin 20, ∃ r : Fin 4, patIn p r 0 = true := by
  decide

private lemma patIn_col1_nonempty : ∀ p : Fin 20, ∃ r : Fin 4, patIn p r 1 = true := by
  decide

private lemma patIn_col2_iff_width3 :
    ∀ p : Fin 20, (∃ r : Fin 4, patIn p r 2 = true) ↔ patWidth p = 3 := by
  decide

private lemma patWidth_bounds : ∀ p : Fin 20, 2 ≤ patWidth p ∧ patWidth p ≤ 3 := by
  decide

private lemma patIn_eq_testBit :
    ∀ (p : Fin 20) (r : Fin 4) (dc : Fin 3),
      patIn p r dc = (patBitMask p).testBit (3 * r.val + dc.val) := by
  decide

private lemma patBitMask_inj :
    ∀ p1 p2 : Fin 20, patBitMask p1 = patBitMask p2 → p1 = p2 := by
  decide

private lemma patBitMask_lt : ∀ p : Fin 20, patBitMask p < 4096 := by
  decide

private lemma patIn_inj (p1 p2 : Fin 20)
    (h : ∀ (r : Fin 4) (dc : Fin 3), patIn p1 r dc = patIn p2 r dc) : p1 = p2 := by
  apply patBitMask_inj
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 12
  · let r : Fin 4 := ⟨k / 3, by omega⟩
    let dc : Fin 3 := ⟨k % 3, by omega⟩
    have hk_eq : 3 * r.val + dc.val = k := by dsimp only [r, dc]; omega
    rw [← hk_eq, ← patIn_eq_testBit p1 r dc, ← patIn_eq_testBit p2 r dc]
    exact h r dc
  · have hpow : 4096 ≤ 2 ^ k := by
      have h12 : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      exact h12
    have h1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (patBitMask_lt p1) hpow)
    have h2 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (patBitMask_lt p2) hpow)
    rw [h1, h2]

private lemma patDisj_iff_bitMask (p1 p2 : Fin 20) :
    patDisj p1 p2 = true ↔ (patBitMask p1 &&& patBitMask p2) = 0 := by
  simp only [patDisj, decide_eq_true_eq]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < 12
    · let r : Fin 4 := ⟨k / 3, by omega⟩
      let dc : Fin 3 := ⟨k % 3, by omega⟩
      have hk_eq : 3 * r.val + dc.val = k := by dsimp only [r, dc]; omega
      rw [← hk_eq, ← patIn_eq_testBit p1 r dc, ← patIn_eq_testBit p2 r dc]
      have hnot := h r dc
      cases h1 : patIn p1 r dc <;> cases h2 : patIn p2 r dc <;> simp_all
    · have hpow : 4096 ≤ 2 ^ k := by
        have h12 : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        exact h12
      have h1 := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (patBitMask_lt p1) hpow)
      simp [h1]
  · intro hand r dc ⟨h1, h2⟩
    have hbit := congrArg (fun x => x.testBit (3 * r.val + dc.val)) hand
    rw [Nat.testBit_and, Nat.zero_testBit, ← patIn_eq_testBit p1 r dc, ← patIn_eq_testBit p2 r dc,
      h1, h2] at hbit
    cases hbit

private def inFourPts (r0 c0 : ℤ) (u v : LatticePoint) (r c : ℤ) : Bool :=
  (r == r0 && c == c0) ||
  (r == r0 + u.1 && c == c0 + u.2) ||
  (r == r0 + 2 * u.1 && c == c0 + 2 * u.2) ||
  (r == r0 + v.1 && c == c0 + v.2)

private lemma inFourPts_iff (r0 c0 : ℤ) (u v : LatticePoint) (r c : ℤ) :
    inFourPts r0 c0 u v r c = true ↔
      (r, c) ∈ ({(r0, c0), (r0 + u.1, c0 + u.2), (r0 + 2 * u.1, c0 + 2 * u.2),
        (r0 + v.1, c0 + v.2)} : Finset LatticePoint) := by
  unfold inFourPts
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, or_assoc]

private lemma patWit_valid_bool :
    ∀ p : Fin 20,
      let (r0, c0, u, v) := patWit p
      (((u.1 = 0 ∧ (u.2 = 1 ∨ u.2 = -1)) ∧ (v.2 = 0 ∧ (v.1 = 1 ∨ v.1 = -1))) ∨
       ((u.2 = 0 ∧ (u.1 = 1 ∨ u.1 = -1)) ∧ (v.1 = 0 ∧ (v.2 = 1 ∨ v.2 = -1)))) ∧
      (0 ≤ r0 ∧ r0 < 4 ∧ 0 ≤ c0 ∧ c0 < (patWidth p : ℤ)) ∧
      (0 ≤ r0 + u.1 ∧ r0 + u.1 < 4 ∧ 0 ≤ c0 + u.2 ∧ c0 + u.2 < (patWidth p : ℤ)) ∧
      (0 ≤ r0 + 2 * u.1 ∧ r0 + 2 * u.1 < 4 ∧ 0 ≤ c0 + 2 * u.2 ∧ c0 + 2 * u.2 < (patWidth p : ℤ)) ∧
      (0 ≤ r0 + v.1 ∧ r0 + v.1 < 4 ∧ 0 ≤ c0 + v.2 ∧ c0 + v.2 < (patWidth p : ℤ)) ∧
      (∀ (r : Fin 4) (dc : Fin 3),
        patIn p r dc = inFourPts r0 c0 u v (r.val : ℤ) (dc.val : ℤ)) := by
  decide

private lemma patWit_valid (p : Fin 20) :
    let (r0, c0, u, v) := patWit p
    let pts : Finset LatticePoint :=
      {(r0, c0), (r0 + u.1, c0 + u.2), (r0 + 2 * u.1, c0 + 2 * u.2), (r0 + v.1, c0 + v.2)}
    (((u.1 = 0 ∧ (u.2 = 1 ∨ u.2 = -1)) ∧ (v.2 = 0 ∧ (v.1 = 1 ∨ v.1 = -1))) ∨
     ((u.2 = 0 ∧ (u.1 = 1 ∨ u.1 = -1)) ∧ (v.1 = 0 ∧ (v.2 = 1 ∨ v.2 = -1)))) ∧
    (∀ z ∈ pts, 0 ≤ z.1 ∧ z.1 < 4 ∧ 0 ≤ z.2 ∧ z.2 < (patWidth p : ℤ)) ∧
    (∀ (r : Fin 4) (dc : Fin 3),
      patIn p r dc = true ↔ ((r.val : ℤ), (dc.val : ℤ)) ∈ pts) := by
  have hb := patWit_valid_bool p
  rcases hpat : patWit p with ⟨r0, c0, u, v⟩
  rw [hpat] at hb
  rcases hb with ⟨hperp, hb0, hb1, hb2, hb3, hiff⟩
  refine ⟨hperp, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hb0
    · exact hb1
    · exact hb2
    · exact hb3
  · intro r dc
    rw [hiff r dc, inFourPts_iff]

private lemma orientPat_spec :
    ∀ (r0 : Fin 4) (c0 : Fin 3) (o : Fin 8),
      let uv := orients o
      let u := uv.1
      let v := uv.2
      (0 ≤ (r0.val : ℤ) + u.1 ∧ (r0.val : ℤ) + u.1 < 4 ∧ 0 ≤ (c0.val : ℤ) + u.2 ∧ (c0.val : ℤ) + u.2 < 3) →
      (0 ≤ (r0.val : ℤ) + 2 * u.1 ∧ (r0.val : ℤ) + 2 * u.1 < 4 ∧ 0 ≤ (c0.val : ℤ) + 2 * u.2 ∧ (c0.val : ℤ) + 2 * u.2 < 3) →
      (0 ≤ (r0.val : ℤ) + v.1 ∧ (r0.val : ℤ) + v.1 < 4 ∧ 0 ≤ (c0.val : ℤ) + v.2 ∧ (c0.val : ℤ) + v.2 < 3) →
      ((c0.val : ℤ) = 0 ∨ (c0.val : ℤ) + u.2 = 0 ∨ (c0.val : ℤ) + 2 * u.2 = 0 ∨ (c0.val : ℤ) + v.2 = 0) →
      ∀ (r : Fin 4) (dc : Fin 3),
        patIn (orientPat r0 c0 o) r dc = inFourPts (r0.val : ℤ) (c0.val : ℤ) u v (r.val : ℤ) (dc.val : ℤ) := by
  decide

private lemma exists_pat_of_orient (r0 : Fin 4) (c0 : Fin 3) (o : Fin 8) :
    let uv := orients o
    let u := uv.1
    let v := uv.2
    let pts : Finset LatticePoint :=
      {((r0.val : ℤ), (c0.val : ℤ)), ((r0.val : ℤ) + u.1, (c0.val : ℤ) + u.2),
        ((r0.val : ℤ) + 2 * u.1, (c0.val : ℤ) + 2 * u.2),
        ((r0.val : ℤ) + v.1, (c0.val : ℤ) + v.2)}
    (∀ z ∈ pts, 0 ≤ z.1 ∧ z.1 < 4 ∧ 0 ≤ z.2 ∧ z.2 < 3) →
    (∃ z ∈ pts, z.2 = 0) →
    ∃ p : Fin 20, ∀ (r : Fin 4) (dc : Fin 3),
      patIn p r dc = true ↔ ((r.val : ℤ), (dc.val : ℤ)) ∈ pts := by
  dsimp only
  intro hbounds hzero
  have hb1 := hbounds ((r0.val : ℤ) + (orients o).1.1, (c0.val : ℤ) + (orients o).1.2) (by simp)
  have hb2 := hbounds ((r0.val : ℤ) + 2 * (orients o).1.1, (c0.val : ℤ) + 2 * (orients o).1.2) (by simp)
  have hb3 := hbounds ((r0.val : ℤ) + (orients o).2.1, (c0.val : ℤ) + (orients o).2.2) (by simp)
  have hz : (c0.val : ℤ) = 0 ∨ (c0.val : ℤ) + (orients o).1.2 = 0 ∨
      (c0.val : ℤ) + 2 * (orients o).1.2 = 0 ∨ (c0.val : ℤ) + (orients o).2.2 = 0 := by
    rcases hzero with ⟨z, hz, hz2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · left; exact hz2
    · right; left; exact hz2
    · right; right; left; exact hz2
    · right; right; right; exact hz2
  refine ⟨orientPat r0 c0 o, fun r dc => ?_⟩
  rw [orientPat_spec r0 c0 o hb1 hb2 hb3 hz r dc, inFourPts_iff]

private lemma orients_perp :
    ∀ o : Fin 8, perpendicularUnits (orients o).1 (orients o).2 := by
  intro o
  unfold perpendicularUnits
  revert o
  decide

private lemma orients_col_span :
    ∀ o : Fin 8,
      ((orients o).1.2 = 0 ∧ ((orients o).2.2 = 1 ∨ (orients o).2.2 = -1)) ∨
      (((orients o).1.2 = 1 ∨ (orients o).1.2 = -1) ∧ (orients o).2.2 = 0) := by
  decide

private lemma perpendicularUnits_iff_orients (u v : LatticePoint) :
    perpendicularUnits u v ↔ ∃ o : Fin 8, orients o = (u, v) := by
  constructor
  · intro h
    rcases h with ⟨⟨hu1, hu2⟩, ⟨hv2, hv1⟩⟩ | ⟨⟨hu2, hu1⟩, ⟨hv1, hv2⟩⟩
    · rcases hu2 with hu2 | hu2 <;> rcases hv1 with hv1 | hv1
      · exact ⟨⟨0, by decide⟩, by ext <;> simp [orients, hu1, hu2, hv1, hv2]⟩
      · exact ⟨⟨1, by decide⟩, by ext <;> simp [orients, hu1, hu2, hv1, hv2]⟩
      · exact ⟨⟨2, by decide⟩, by ext <;> simp [orients, hu1, hu2, hv1, hv2]⟩
      · exact ⟨⟨3, by decide⟩, by ext <;> simp [orients, hu1, hu2, hv1, hv2]⟩
    · rcases hu1 with hu1 | hu1 <;> rcases hv2 with hv2 | hv2
      · exact ⟨⟨4, by decide⟩, by ext <;> simp [orients, hu1, hu2, hv1, hv2]⟩
      · exact ⟨⟨5, by decide⟩, by ext <;> simp [orients, hu1, hu2, hv1, hv2]⟩
      · exact ⟨⟨6, by decide⟩, by ext <;> simp [orients, hu1, hu2, hv1, hv2]⟩
      · exact ⟨⟨7, by decide⟩, by ext <;> simp [orients, hu1, hu2, hv1, hv2]⟩
  · rintro ⟨o, ho⟩
    have hp := orients_perp o
    rw [ho] at hp
    exact hp

private lemma sliceList_sorted :
    ∀ sl : Fin 53, (sliceList sl).Pairwise (fun a b => a.val < b.val) := by
  decide

private lemma sliceInv_left : ∀ sl : Fin 53, sliceInv (sliceList sl) = sl := by
  decide

private lemma eq_of_pairwise_lt_mem_iff (l1 l2 : List (Fin 20))
    (h1 : l1.Pairwise (fun a b => a.val < b.val))
    (h2 : l2.Pairwise (fun a b => a.val < b.val))
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      have := (hmem y).mpr (List.mem_cons_self ..)
      cases this
  | cons x xs ih =>
    cases l2 with
    | nil =>
      have := (hmem x).mp (List.mem_cons_self ..)
      cases this
    | cons y ys =>
      rw [List.pairwise_cons] at h1 h2
      have hx : x ∈ y :: ys := (hmem x).mp (List.mem_cons_self ..)
      have hy : y ∈ x :: xs := (hmem y).mpr (List.mem_cons_self ..)
      have hxy : x = y := by
        simp only [List.mem_cons] at hx hy
        rcases hx with rfl | hx
        · rfl
        · rcases hy with rfl | hy
          · rfl
          · have hlt1 := h2.1 x hx
            have hlt2 := h1.1 y hy
            omega
      subst hxy
      congr 1
      apply ih ys h1.2 h2.2
      intro z
      have hzx : z ≠ x → (z ∈ xs ↔ z ∈ ys) := by
        intro hne
        have hz := hmem z
        simp only [List.mem_cons, hne, false_or] at hz
        exact hz
      by_cases hzx' : z = x
      · subst hzx'
        have hx1 : z ∉ xs := fun h => Nat.lt_irrefl _ (h1.1 z h)
        have hx2 : z ∉ ys := fun h => Nat.lt_irrefl _ (h2.1 z h)
        simp [hx1, hx2]
      · exact hzx hzx'

private lemma slicePats_inj (sl1 sl2 : Fin 53) (h : slicePats sl1 = slicePats sl2) : sl1 = sl2 := by
  have hmem : ∀ x, x ∈ sliceList sl1 ↔ x ∈ sliceList sl2 := by
    intro x
    have hx := congrArg (fun s => x ∈ s) h
    simpa [slicePats, List.mem_toFinset] using hx
  have hl : sliceList sl1 = sliceList sl2 :=
    eq_of_pairwise_lt_mem_iff _ _ (sliceList_sorted sl1) (sliceList_sorted sl2) hmem
  rw [← sliceInv_left sl1, ← sliceInv_left sl2, hl]

private lemma sliceList_disj_bm :
    ∀ sl : Fin 53,
      (match sliceList sl with
      | [p1, p2] => (patBitMask p1 &&& patBitMask p2) == 0
      | _ => true) = true := by
  decide

private lemma slicePats_disj (sl : Fin 53) (p1 p2 : Fin 20)
    (hp1 : p1 ∈ slicePats sl) (hp2 : p2 ∈ slicePats sl) (hne : p1 ≠ p2) :
    patDisj p1 p2 = true := by
  have hbm := sliceList_disj_bm sl
  simp only [slicePats, List.mem_toFinset] at hp1 hp2
  rw [patDisj_iff_bitMask]
  cases h : sliceList sl with
  | nil => rw [h] at hp1; cases hp1
  | cons a t =>
    cases t with
    | nil =>
      rw [h] at hp1 hp2
      simp only [List.mem_singleton] at hp1 hp2
      exact absurd (hp1.trans hp2.symm) hne
    | cons b t' =>
      cases t' with
      | nil =>
        rw [h] at hbm hp1 hp2
        simp only [beq_iff_eq] at hbm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
        rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
        · exact absurd rfl hne
        · exact hbm
        · rw [Nat.and_comm]; exact hbm
        · exact absurd rfl hne
      | cons c t'' =>
        have hlen : (sliceList sl).length ≤ 2 := by
          have : ∀ x : Fin 53, (sliceList x).length ≤ 2 := by decide
          exact this sl
        rw [h] at hlen
        simp at hlen

private lemma exists_slice_empty : slicePats ⟨0, by decide⟩ = ∅ := by decide

private lemma singleSliceIdx_spec : ∀ p : Fin 20, sliceList (singleSliceIdx p) = [p] := by
  decide

private lemma exists_slice_single (p : Fin 20) : ∃ sl : Fin 53, slicePats sl = {p} :=
  ⟨singleSliceIdx p, by simp [slicePats, singleSliceIdx_spec p]⟩

private lemma pairSliceIdx_spec :
    ∀ p1 p2 : Fin 20, p1.val < p2.val → (patBitMask p1 &&& patBitMask p2) = 0 →
      sliceList (pairSliceIdx p1 p2) = [p1, p2] := by
  decide

private lemma exists_slice_pair (p1 p2 : Fin 20) (hne : p1 ≠ p2)
    (hdisj : patDisj p1 p2 = true) :
    ∃ sl : Fin 53, slicePats sl = {p1, p2} := by
  rw [patDisj_iff_bitMask] at hdisj
  have hlt_or : p1.val < p2.val ∨ p2.val < p1.val := by
    have : p1.val ≠ p2.val := fun h => hne (Fin.ext h)
    omega
  rcases hlt_or with hlt | hlt
  · exact ⟨pairSliceIdx p1 p2, by simp [slicePats, pairSliceIdx_spec p1 p2 hlt hdisj]⟩
  · rw [Nat.and_comm] at hdisj
    exact ⟨pairSliceIdx p2 p1, by simp [slicePats, pairSliceIdx_spec p2 p1 hlt hdisj, Finset.pair_comm]⟩

private lemma no_third_disj_slice :
    ∀ (sl : Fin 53) (p3 : Fin 20),
      (match sliceList sl with
      | [p1, p2] => !(((patBitMask p1 &&& patBitMask p3) == 0) && ((patBitMask p2 &&& patBitMask p3) == 0))
      | _ => true) = true := by
  decide

private lemma no_three_disj (p1 p2 p3 : Fin 20) (h12 : p1 ≠ p2) (_h13 : p1 ≠ p3) (_h23 : p2 ≠ p3) :
    ¬ (patDisj p1 p2 = true ∧ patDisj p1 p3 = true ∧ patDisj p2 p3 = true) := by
  rintro ⟨d12, d13, d23⟩
  rw [patDisj_iff_bitMask] at d12 d13 d23
  have hlt_or : p1.val < p2.val ∨ p2.val < p1.val := by
    have : p1.val ≠ p2.val := fun h => h12 (Fin.ext h)
    omega
  rcases hlt_or with hlt | hlt
  · have hno := no_third_disj_slice (pairSliceIdx p1 p2) p3
    rw [pairSliceIdx_spec p1 p2 hlt d12] at hno
    simp [d13, d23] at hno
  · rw [Nat.and_comm] at d12
    have hno := no_third_disj_slice (pairSliceIdx p2 p1) p3
    rw [pairSliceIdx_spec p2 p1 hlt d12] at hno
    simp [d13, d23] at hno

private lemma sliceIn_iff (sl : Fin 53) (r : Fin 4) (dc : Fin 3) :
    sliceIn sl r dc = true ↔ ∃ p ∈ slicePats sl, patIn p r dc = true := by
  unfold sliceIn slicePats
  simp [List.any_eq_true, List.mem_toFinset]

-- Bitmask bridge lemmas (Fin 16, instant decide)
private lemma mask_disj_iff :
    ∀ a b : Fin 16,
      (∀ r : Fin 4, ¬ (a.val.testBit r.val = true ∧ b.val.testBit r.val = true)) ↔
        (a.val &&& b.val) = 0 := by
  decide

private lemma mask_cover_iff :
    ∀ a b : Fin 16,
      (∀ r : Fin 4, (a.val.testBit r.val || b.val.testBit r.val) = true) ↔
        (a.val ||| b.val) = 15 := by
  decide

private lemma mask_or_testBit :
    ∀ (a b : Fin 16) (r : Fin 4),
      (a.val.testBit r.val || b.val.testBit r.val) = (a.val ||| b.val).testBit r.val := by
  decide

private lemma mask_eq_iff :
    ∀ a b : Fin 16, (∀ r : Fin 4, a.val.testBit r.val = b.val.testBit r.val) ↔ a = b := by
  decide

private lemma stateOf_eq_mask :
    ∀ (s : Fin 23) (r : Fin 4),
      (stateOf s).1 r = (stateMask0 s).val.testBit r.val ∧
      (stateOf s).2 r = (stateMask1 s).val.testBit r.val := by
  decide

private lemma sliceIn_eq_mask :
    ∀ (sl : Fin 53) (r : Fin 4),
      sliceIn sl r 0 = (sliceMask0 sl).val.testBit r.val ∧
      sliceIn sl r 1 = (sliceMask1 sl).val.testBit r.val ∧
      sliceIn sl r 2 = (sliceMask2 sl).val.testBit r.val := by
  decide

private def stepOkMask (s : Fin 23) (sl : Fin 53) : Bool :=
  (((stateMask0 s).val &&& (sliceMask0 sl).val) == 0) &&
  (((stateMask1 s).val &&& (sliceMask1 sl).val) == 0) &&
  (((stateMask0 s).val ||| (sliceMask0 sl).val) == 15)

private lemma stepOk_eq_mask (s : Fin 23) (sl : Fin 53) :
    stepOk (stateOf s) sl = stepOkMask s sl := by
  apply Bool.eq_iff_iff.mpr
  simp only [stepOk, stepOkMask, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  have h1 : (∀ r : Fin 4, ¬ ((stateOf s).1 r = true ∧ sliceIn sl r 0 = true)) ↔
      ((stateMask0 s).val &&& (sliceMask0 sl).val) = 0 := by
    rw [← mask_disj_iff (stateMask0 s) (sliceMask0 sl)]
    exact forall_congr' (fun r => by rw [(stateOf_eq_mask s r).1, (sliceIn_eq_mask sl r).1])
  have h2 : (∀ r : Fin 4, ¬ ((stateOf s).2 r = true ∧ sliceIn sl r 1 = true)) ↔
      ((stateMask1 s).val &&& (sliceMask1 sl).val) = 0 := by
    rw [← mask_disj_iff (stateMask1 s) (sliceMask1 sl)]
    exact forall_congr' (fun r => by rw [(stateOf_eq_mask s r).2, (sliceIn_eq_mask sl r).2.1])
  have h3 : (∀ r : Fin 4, ((stateOf s).1 r || sliceIn sl r 0) = true) ↔
      ((stateMask0 s).val ||| (sliceMask0 sl).val) = 15 := by
    rw [← mask_cover_iff (stateMask0 s) (sliceMask0 sl)]
    exact forall_congr' (fun r => by rw [(stateOf_eq_mask s r).1, (sliceIn_eq_mask sl r).1])
  rw [h1, h2, h3, and_assoc]

private lemma stateMask_inj :
    ∀ s1 s2 : Fin 23, stateMask0 s1 = stateMask0 s2 → stateMask1 s1 = stateMask1 s2 → s1 = s2 := by
  decide

private lemma stateOf_inj (s1 s2 : Fin 23) (h : stateOf s1 = stateOf s2) : s1 = s2 := by
  apply stateMask_inj
  · rw [← mask_eq_iff]
    intro r
    rw [← (stateOf_eq_mask s1 r).1, ← (stateOf_eq_mask s2 r).1, h]
  · rw [← mask_eq_iff]
    intro r
    rw [← (stateOf_eq_mask s1 r).2, ← (stateOf_eq_mask s2 r).2, h]

private lemma stateOf_sStart : stateOf sStart = emptyState := by decide

private lemma stateOf_fst_empty_iff :
    ∀ s : Fin 23, (stateOf s).1 = emptyMask ↔ s = sStart := by
  decide

private lemma stateEdges_nodup : ∀ s : Fin 23, (stateEdges s).Nodup := by
  decide

private lemma stateEdges_fst_nodup :
    ∀ s : Fin 23, ((stateEdges s).map Prod.fst).Nodup := by
  decide

private lemma edgeNext_spec :
    ∀ (s : Fin 23) (sl : Fin 53),
      (match edgeNext s sl with
      | some s' =>
        stepOkMask s sl &&
        (stateEdges s).any (fun e => e == (sl, s')) &&
        (((stateMask1 s).val ||| (sliceMask1 sl).val) == (stateMask0 s').val) &&
        ((sliceMask2 sl).val == (stateMask1 s').val)
      | none => !stepOkMask s sl) = true := by
  decide

private lemma stateEdges_mem_edgeNext :
    ∀ s : Fin 23, (stateEdges s).all (fun e => edgeNext s e.1 == some e.2) = true := by
  decide

private lemma nextState_eq_of_masks (s : Fin 23) (sl : Fin 53) (s' : Fin 23)
    (h1 : ((stateMask1 s).val ||| (sliceMask1 sl).val) = (stateMask0 s').val)
    (h2 : (sliceMask2 sl).val = (stateMask1 s').val) :
    nextState (stateOf s) sl = stateOf s' := by
  apply Prod.ext
  · funext r
    simp only [nextState]
    rw [(stateOf_eq_mask s r).2, (sliceIn_eq_mask sl r).2.1, mask_or_testBit, h1,
      (stateOf_eq_mask s' r).1]
  · funext r
    simp only [nextState]
    rw [(sliceIn_eq_mask sl r).2.2, h2, (stateOf_eq_mask s' r).2]

private lemma stateEdges_iff (s : Fin 23) (sl : Fin 53) :
    stepOk (stateOf s) sl = true ↔
      ∃ s' : Fin 23, (sl, s') ∈ stateEdges s ∧ nextState (stateOf s) sl = stateOf s' := by
  rw [stepOk_eq_mask]
  have hspec := edgeNext_spec s sl
  cases h : edgeNext s sl with
  | none =>
    rw [h] at hspec
    simp only [Bool.not_eq_true'] at hspec
    constructor
    · intro htrue; rw [hspec] at htrue; cases htrue
    · rintro ⟨s', hmem, _⟩
      have hall := List.all_eq_true.mp (stateEdges_mem_edgeNext s) (sl, s') hmem
      simp [h] at hall
  | some s' =>
    rw [h] at hspec
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hspec
    rcases hspec with ⟨⟨⟨hok, ⟨e, he_mem, he_eq⟩⟩, hm1⟩, hm2⟩
    rw [he_eq] at he_mem
    constructor
    · intro _
      exact ⟨s', he_mem, nextState_eq_of_masks s sl s' hm1 hm2⟩
    · intro _; exact hok

private lemma stateEdges_sound (s : Fin 23) (sl : Fin 53) (s' : Fin 23)
    (hmem : (sl, s') ∈ stateEdges s) :
    stepOk (stateOf s) sl = true ∧ nextState (stateOf s) sl = stateOf s' := by
  have hall := List.all_eq_true.mp (stateEdges_mem_edgeNext s) (sl, s') hmem
  simp only [beq_iff_eq] at hall
  have hspec := edgeNext_spec s sl
  rw [hall] at hspec
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hspec
  rcases hspec with ⟨⟨⟨hok, _⟩, hm1⟩, hm2⟩
  rw [stepOk_eq_mask]
  exact ⟨hok, nextState_eq_of_masks s sl s' hm1 hm2⟩

private lemma edgeNext_sStart_iff :
    ∀ (s : Fin 23) (sl : Fin 53),
      edgeNext s sl = some sStart → s = sEnd ∧ sl = ⟨0, by decide⟩ := by
  decide

private lemma stepOk_to_empty_iff (s : Fin 23) (sl : Fin 53)
    (hok : stepOk (stateOf s) sl = true) (hnxt : nextState (stateOf s) sl = emptyState) :
    s = sEnd ∧ sl = ⟨0, by decide⟩ := by
  rcases (stateEdges_iff s sl).mp hok with ⟨s', hmem, hs'⟩
  have heq : s' = sStart := stateOf_inj s' sStart (hs'.symm.trans (hnxt.trans stateOf_sStart.symm))
  subst heq
  have hall := List.all_eq_true.mp (stateEdges_mem_edgeNext s) (sl, sStart) hmem
  simp only [beq_iff_eq] at hall
  exact edgeNext_sStart_iff s sl hall

private lemma stepOk_sEnd_only_zero (sl : Fin 53) (hok : stepOk (stateOf sEnd) sl = true) :
    sl = ⟨0, by decide⟩ := by
  rw [stepOk_eq_mask] at hok
  have : ∀ x : Fin 53, stepOkMask sEnd x = true → x = ⟨0, by decide⟩ := by decide
  exact this sl hok

private lemma exists_slice_of_disj (S : Finset (Fin 20))
    (hdisj : ∀ p1 ∈ S, ∀ p2 ∈ S, p1 ≠ p2 → patDisj p1 p2 = true) :
    ∃ sl : Fin 53, slicePats sl = S := by
  have hle : S.card ≤ 2 := by
    by_contra hgt
    have h3 : 2 < S.card := Nat.lt_of_not_le hgt
    rcases Finset.two_lt_card.mp h3 with ⟨p1, hp1, p2, hp2, p3, hp3, h12, h13, h23⟩
    exact no_three_disj p1 p2 p3 h12 h13 h23
      ⟨hdisj p1 hp1 p2 hp2 h12, hdisj p1 hp1 p3 hp3 h13, hdisj p2 hp2 p3 hp3 h23⟩
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with hc0 | hc1 | hc2
  · rw [Finset.card_eq_zero.mp hc0]
    exact ⟨⟨0, by decide⟩, exists_slice_empty⟩
  · rcases Finset.card_eq_one.mp hc1 with ⟨p, rfl⟩
    exact exists_slice_single p
  · rcases Finset.card_eq_two.mp hc2 with ⟨p1, p2, hne, rfl⟩
    exact exists_slice_pair p1 p2 hne (hdisj p1 (by simp) p2 (by simp) hne)

-- Shifted L-tiles
private def toZ {n : ℕ} (a : TileCell n) : LatticePoint := ((a.1.val : ℤ), (a.2.val : ℤ))

private lemma toZ_inj {n : ℕ} {a b : TileCell n} (h : toZ a = toZ b) : a = b := by
  rcases a with ⟨r1, c1⟩
  rcases b with ⟨r2, c2⟩
  simp only [toZ, Prod.mk.injEq] at h
  ext <;> dsimp only <;> omega

private def shiftPat {n : ℕ} (p : Fin 20) (c : ℕ) : Finset (TileCell n) :=
  Finset.univ.filter (fun a => ∃ dc : Fin 3, a.2.val = c + dc.val ∧ patIn p a.1 dc = true)

private lemma mem_shiftPat_iff {n : ℕ} (p : Fin 20) (c : ℕ) (a : TileCell n) :
    a ∈ shiftPat p c ↔ ∃ dc : Fin 3, a.2.val = c + dc.val ∧ patIn p a.1 dc = true := by
  simp [shiftPat]

private lemma shiftPat_inj {n : ℕ} {p1 p2 : Fin 20} {c1 c2 : ℕ}
    (h1 : c1 + patWidth p1 ≤ 2 * n) (h2 : c2 + patWidth p2 ≤ 2 * n)
    (heq : (shiftPat p1 c1 : Finset (TileCell n)) = shiftPat p2 c2) :
    p1 = p2 ∧ c1 = c2 := by
  have hc1_le : c1 ≤ c2 := by
    rcases patIn_col0_nonempty p2 with ⟨r, hr⟩
    have hw2 := (patWidth_bounds p2).1
    have hmem2 : (r, ⟨c2, by omega⟩) ∈ (shiftPat p2 c2 : Finset (TileCell n)) := by
      rw [mem_shiftPat_iff]
      exact ⟨0, by simp, hr⟩
    rw [← heq, mem_shiftPat_iff] at hmem2
    rcases hmem2 with ⟨dc, hdc, _⟩
    dsimp only at hdc
    omega
  have hc2_le : c2 ≤ c1 := by
    rcases patIn_col0_nonempty p1 with ⟨r, hr⟩
    have hw1 := (patWidth_bounds p1).1
    have hmem1 : (r, ⟨c1, by omega⟩) ∈ (shiftPat p1 c1 : Finset (TileCell n)) := by
      rw [mem_shiftPat_iff]
      exact ⟨0, by simp, hr⟩
    rw [heq, mem_shiftPat_iff] at hmem1
    rcases hmem1 with ⟨dc, hdc, _⟩
    dsimp only at hdc
    omega
  have hc : c1 = c2 := le_antisymm hc1_le hc2_le
  subst hc
  refine ⟨?_, rfl⟩
  apply patIn_inj
  intro r dc
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hp1
    have hdc_lt : dc.val < patWidth p1 := patIn_width_bound p1 r dc hp1
    have hmem : (r, ⟨c1 + dc.val, by omega⟩) ∈ (shiftPat p1 c1 : Finset (TileCell n)) := by
      rw [mem_shiftPat_iff]
      exact ⟨dc, rfl, hp1⟩
    rw [heq, mem_shiftPat_iff] at hmem
    rcases hmem with ⟨dc', hdc', hp2⟩
    dsimp only at hdc'
    have hdc_eq : dc' = dc := Fin.ext (by omega)
    simpa [hdc_eq] using hp2
  · intro hp2
    have hdc_lt : dc.val < patWidth p2 := patIn_width_bound p2 r dc hp2
    have hmem : (r, ⟨c1 + dc.val, by omega⟩) ∈ (shiftPat p2 c1 : Finset (TileCell n)) := by
      rw [mem_shiftPat_iff]
      exact ⟨dc, rfl, hp2⟩
    rw [← heq, mem_shiftPat_iff] at hmem
    rcases hmem with ⟨dc', hdc', hp1⟩
    dsimp only at hdc'
    have hdc_eq : dc' = dc := Fin.ext (by omega)
    simpa [hdc_eq] using hp1

private lemma isLTile_of_shiftPat {n : ℕ} (p : Fin 20) (c : ℕ) (hc : c + patWidth p ≤ 2 * n) :
    isLTile (shiftPat p c : Finset (TileCell n)) := by
  have hvalid := patWit_valid p
  rcases hpat : patWit p with ⟨r0, c0, u, v⟩
  rw [hpat] at hvalid
  rcases hvalid with ⟨hperp, hbounds, hiff⟩
  refine ⟨(r0, c0 + (c : ℤ)), u, v, hperp, ?_⟩
  ext ⟨x, y⟩
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, hxy⟩
    rw [mem_shiftPat_iff] at ha
    rcases ha with ⟨dc, hdc, hpin⟩
    have hmem := (hiff a.1 dc).mp hpin
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    simp only [Prod.mk.injEq] at hxy ⊢
    rcases hxy with ⟨hx, hy⟩
    have hy' : y = (dc.val : ℤ) + (c : ℤ) := by omega
    rcases hmem with h | h | h | h
    · left; simp only [Prod.mk.injEq] at h; omega
    · right; left; simp only [Prod.mk.injEq] at h; omega
    · right; right; left; simp only [Prod.mk.injEq] at h; omega
    · right; right; right; simp only [Prod.mk.injEq] at h; omega
  · intro hxy
    have hmem_base : (x, y - (c : ℤ)) ∈
        ({(r0, c0), (r0 + u.1, c0 + u.2), (r0 + 2 * u.1, c0 + 2 * u.2),
          (r0 + v.1, c0 + v.2)} : Finset LatticePoint) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy ⊢
      rcases hxy with h | h | h | h
      · left; omega
      · right; left; omega
      · right; right; left; omega
      · right; right; right; omega
    have hb := hbounds (x, y - (c : ℤ)) hmem_base
    have hw3 := (patWidth_bounds p).2
    let r : Fin 4 := ⟨x.toNat, by omega⟩
    let dc : Fin 3 := ⟨(y - (c : ℤ)).toNat, by omega⟩
    have hreq : (r.val : ℤ) = x := by dsimp only [r]; omega
    have hdceq : (dc.val : ℤ) = y - (c : ℤ) := by dsimp only [dc]; omega
    have hpin : patIn p r dc = true := (hiff r dc).mpr (by simpa [hreq, hdceq] using hmem_base)
    have hdc_lt : dc.val < patWidth p := patIn_width_bound p r dc hpin
    refine ⟨(r, ⟨c + dc.val, by omega⟩), ?_, ?_⟩
    · rw [mem_shiftPat_iff]
      exact ⟨dc, rfl, hpin⟩
    · simp only [Prod.mk.injEq]
      omega

private lemma isLTile_to_shiftPat {n : ℕ} {t : Finset (TileCell n)} (ht : isLTile t) :
    ∃ (p : Fin 20) (c : ℕ), c + patWidth p ≤ 2 * n ∧ t = shiftPat p c := by
  rcases ht with ⟨cp, u, v, hperp, himg⟩
  rcases (perpendicularUnits_iff_orients u v).mp hperp with ⟨o, ho⟩
  let pts : Finset LatticePoint :=
    {cp, (cp.1 + u.1, cp.2 + u.2), (cp.1 + 2 * u.1, cp.2 + 2 * u.2), (cp.1 + v.1, cp.2 + v.2)}
  have hpts_bounds : ∀ z ∈ pts, 0 ≤ z.1 ∧ z.1 < 4 ∧ 0 ≤ z.2 ∧ z.2 < (2 * n : ℤ) := by
    intro z hz
    have hz' : z ∈ t.image (fun a => ((a.1.val : ℤ), (a.2.val : ℤ))) := by rw [himg]; exact hz
    rcases Finset.mem_image.mp hz' with ⟨a, _, rfl⟩
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hb0 := hpts_bounds cp (by simp [pts])
  have hb1 := hpts_bounds (cp.1 + u.1, cp.2 + u.2) (by simp [pts])
  have hb2 := hpts_bounds (cp.1 + 2 * u.1, cp.2 + 2 * u.2) (by simp [pts])
  have hb3 := hpts_bounds (cp.1 + v.1, cp.2 + v.2) (by simp [pts])
  let cZ : ℤ := min (min cp.2 (cp.2 + u.2)) (min (cp.2 + 2 * u.2) (cp.2 + v.2))
  have hcZ_nonneg : 0 ≤ cZ := by
    simp only [cZ, le_min_iff]
    exact ⟨⟨hb0.2.2.1, hb1.2.2.1⟩, ⟨hb2.2.2.1, hb3.2.2.1⟩⟩
  have hspan : (u.2 = 0 ∧ (v.2 = 1 ∨ v.2 = -1)) ∨ ((u.2 = 1 ∨ u.2 = -1) ∧ v.2 = 0) := by
    have hs := orients_col_span o
    rw [ho] at hs
    exact hs
  have hdiff0 : 0 ≤ cp.2 - cZ ∧ cp.2 - cZ < 3 := by
    simp only [cZ]; omega
  have hdiff1 : 0 ≤ cp.2 + u.2 - cZ ∧ cp.2 + u.2 - cZ < 3 := by
    simp only [cZ]; omega
  have hdiff2 : 0 ≤ cp.2 + 2 * u.2 - cZ ∧ cp.2 + 2 * u.2 - cZ < 3 := by
    simp only [cZ]; omega
  have hdiff3 : 0 ≤ cp.2 + v.2 - cZ ∧ cp.2 + v.2 - cZ < 3 := by
    simp only [cZ]; omega
  let r0 : Fin 4 := ⟨cp.1.toNat, by omega⟩
  let c0 : Fin 3 := ⟨(cp.2 - cZ).toNat, by omega⟩
  have hr0_eq : (r0.val : ℤ) = cp.1 := by dsimp only [r0]; omega
  have hc0_eq : (c0.val : ℤ) = cp.2 - cZ := by dsimp only [c0]; omega
  let basePts : Finset LatticePoint :=
    {((r0.val : ℤ), (c0.val : ℤ)), ((r0.val : ℤ) + u.1, (c0.val : ℤ) + u.2),
      ((r0.val : ℤ) + 2 * u.1, (c0.val : ℤ) + 2 * u.2),
      ((r0.val : ℤ) + v.1, (c0.val : ℤ) + v.2)}
  have hbase_mem : ∀ z, z ∈ basePts ↔ (z.1, z.2 + cZ) ∈ pts := by
    intro ⟨x, y⟩
    simp only [basePts, pts, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hr0_eq, hc0_eq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact Prod.ext (by omega) (by omega)
      · right; left; constructor <;> omega
      · right; right; left; constructor <;> omega
      · right; right; right; constructor <;> omega
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        constructor <;> omega
      · right; left; constructor <;> omega
      · right; right; left; constructor <;> omega
      · right; right; right; constructor <;> omega
  have hbase_bounds : ∀ z ∈ basePts, 0 ≤ z.1 ∧ z.1 < 4 ∧ 0 ≤ z.2 ∧ z.2 < 3 := by
    intro z hz
    simp only [basePts, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp only [hr0_eq, hc0_eq] <;> omega
  have hbase_zero : ∃ z ∈ basePts, z.2 = 0 := by
    have hmin_eq : cZ = cp.2 ∨ cZ = cp.2 + u.2 ∨ cZ = cp.2 + 2 * u.2 ∨ cZ = cp.2 + v.2 := by
      simp only [cZ]; omega
    rcases hmin_eq with h | h | h | h
    · exact ⟨((r0.val : ℤ), (c0.val : ℤ)), by simp [basePts], by omega⟩
    · exact ⟨((r0.val : ℤ) + u.1, (c0.val : ℤ) + u.2), by simp [basePts], by omega⟩
    · exact ⟨((r0.val : ℤ) + 2 * u.1, (c0.val : ℤ) + 2 * u.2), by simp [basePts], by omega⟩
    · exact ⟨((r0.val : ℤ) + v.1, (c0.val : ℤ) + v.2), by simp [basePts], by omega⟩
  have hpat_ex := exists_pat_of_orient r0 c0 o
  rw [ho] at hpat_ex
  rcases hpat_ex hbase_bounds hbase_zero with ⟨p, hp⟩
  dsimp only at hp
  let c : ℕ := cZ.toNat
  have hc_eq : (c : ℤ) = cZ := by omega
  have ht_eq : t = shiftPat p c := by
    ext a
    rw [mem_shiftPat_iff]
    constructor
    · intro ha
      have hmem : ((a.1.val : ℤ), (a.2.val : ℤ)) ∈ pts := by
        dsimp only [pts]
        rw [← himg]
        exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
      have hmemB : ((a.1.val : ℤ), (a.2.val : ℤ) - cZ) ∈ basePts := by
        rw [hbase_mem]; simpa using hmem
      have hb := hbase_bounds _ hmemB
      let dc : Fin 3 := ⟨((a.2.val : ℤ) - cZ).toNat, by omega⟩
      have hdceq : (dc.val : ℤ) = (a.2.val : ℤ) - cZ := by dsimp only [dc]; omega
      have hpin : patIn p a.1 dc = true := (hp a.1 dc).mpr (by
        have hmemB' : ((a.1.val : ℤ), (dc.val : ℤ)) ∈ basePts := by simpa [hdceq] using hmemB
        exact hmemB')
      exact ⟨dc, by omega, hpin⟩
    · rintro ⟨dc, hdc, hpin⟩
      have hmemB : ((a.1.val : ℤ), (dc.val : ℤ)) ∈ basePts := (hp a.1 dc).mp hpin
      have hmemP : ((a.1.val : ℤ), (a.2.val : ℤ)) ∈ pts := by
        have := (hbase_mem _).mp hmemB
        have hadd : (dc.val : ℤ) + cZ = (a.2.val : ℤ) := by omega
        simpa [hadd] using this
      dsimp only [pts] at hmemP
      rw [← himg] at hmemP
      rcases Finset.mem_image.mp hmemP with ⟨a', ha', heq⟩
      have haa' : a' = a := toZ_inj heq
      simpa [haa'] using ha'
  have hc_bound : c + patWidth p ≤ 2 * n := by
    have hwb := patWidth_bounds p
    have hw23 : patWidth p = 2 ∨ patWidth p = 3 := by omega
    rcases hw23 with hw2 | hw3
    · rcases patIn_col1_nonempty p with ⟨r, hr⟩
      have hmemB : ((r.val : ℤ), (1 : ℤ)) ∈ basePts := (hp r 1).mp hr
      have hmemP : ((r.val : ℤ), (1 : ℤ) + cZ) ∈ pts := (hbase_mem _).mp hmemB
      have hb := hpts_bounds _ hmemP
      omega
    · rcases (patIn_col2_iff_width3 p).mpr hw3 with ⟨r, hr⟩
      have hmemB : ((r.val : ℤ), (2 : ℤ)) ∈ basePts := (hp r 2).mp hr
      have hmemP : ((r.val : ℤ), (2 : ℤ) + cZ) ∈ pts := (hbase_mem _).mp hmemB
      have hb := hpts_bounds _ hmemP
      omega
  exact ⟨p, c, hc_bound, ht_eq⟩

-- State trajectory of a slice walk
private def runState {L : ℕ} (init : State) (w : Fin L → Fin 53) : ℕ → State
  | 0 => init
  | c + 1 =>
    if h : c < L then nextState (runState init w c) (w ⟨c, h⟩) else runState init w c

private lemma runState_succ {L : ℕ} (init : State) (w : Fin L → Fin 53) (c : ℕ) (hc : c < L) :
    runState init w (c + 1) = nextState (runState init w c) (w ⟨c, hc⟩) := by
  simp [runState, hc]

private lemma runState_empty_inv {L : ℕ} (w : Fin L → Fin 53) (c : ℕ) (hc : c ≤ L) (r : Fin 4) :
    ((runState emptyState w c).1 r = true ↔
      (∃ h1 : 0 < c, sliceIn (w ⟨c - 1, by omega⟩) r 1 = true) ∨
      (∃ h2 : 1 < c, sliceIn (w ⟨c - 2, by omega⟩) r 2 = true)) ∧
    ((runState emptyState w c).2 r = true ↔
      ∃ h1 : 0 < c, sliceIn (w ⟨c - 1, by omega⟩) r 2 = true) := by
  induction c with
  | zero =>
    simp [runState, emptyState, emptyMask]
  | succ c ih =>
    have hc' : c < L := by omega
    rw [runState_succ emptyState w c hc']
    simp only [nextState, Bool.or_eq_true]
    have ihc := ih (by omega)
    constructor
    · rw [ihc.2]
      constructor
      · rintro (⟨h1, h2⟩ | h1)
        · right
          refine ⟨by omega, ?_⟩
          simpa using h2
        · left
          refine ⟨by omega, ?_⟩
          simpa using h1
      · rintro (⟨_, h1⟩ | ⟨h2, h2'⟩)
        · right; simpa using h1
        · left
          refine ⟨by omega, ?_⟩
          have hsub : c + 1 - 2 = c - 1 := by omega
          simpa [hsub] using h2'
    · constructor
      · intro h
        exact ⟨by omega, by simpa using h⟩
      · rintro ⟨_, h⟩
        simpa using h

private def ValidWalkFrom (s : Fin 23) (L : ℕ) (w : Fin L → Fin 53) : Prop :=
  (∀ c : Fin L, stepOk (runState (stateOf s) w c.val) (w c) = true) ∧
  runState (stateOf s) w L = emptyState ∧
  (∀ k : ℕ, k < L → 0 < k → runState (stateOf s) w k ≠ emptyState)

private instance decValidWalkFrom (s : Fin 23) (L : ℕ) : DecidablePred (ValidWalkFrom s L) := by
  intro w
  unfold ValidWalkFrom
  infer_instance

private lemma runState_reachable {s : Fin 23} {L : ℕ} {w : Fin L → Fin 53}
    (hstep : ∀ c : Fin L, stepOk (runState (stateOf s) w c.val) (w c) = true) :
    ∀ k : ℕ, k ≤ L → ∃ sk : Fin 23, runState (stateOf s) w k = stateOf sk := by
  intro k hk
  induction k with
  | zero => exact ⟨s, rfl⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨sk, hsk⟩
    have hlt : k < L := by omega
    have hok : stepOk (stateOf sk) (w ⟨k, hlt⟩) = true := by
      rw [← hsk]
      exact hstep ⟨k, hlt⟩
    rcases (stateEdges_iff sk (w ⟨k, hlt⟩)).mp hok with ⟨sk', _, hnxt⟩
    refine ⟨sk', ?_⟩
    rw [runState_succ _ _ k hlt, hsk, hnxt]

private lemma walk_pat_fits {n : ℕ} {w : Fin (2 * n) → Fin 53}
    (hw : ValidWalkFrom sStart (2 * n) w) (c : Fin (2 * n)) (p : Fin 20)
    (hp : p ∈ slicePats (w c)) : c.val + patWidth p ≤ 2 * n := by
  have hwb := patWidth_bounds p
  have hend : runState emptyState w (2 * n) = emptyState := by
    simpa [stateOf_sStart] using hw.2.1
  have hinv := runState_empty_inv w (2 * n) (le_refl _)
  have hc_lt : c.val + 1 < 2 * n := by
    by_contra hge
    have hceq : c.val = 2 * n - 1 := by omega
    rcases patIn_col1_nonempty p with ⟨r, hr⟩
    have hsl : sliceIn (w ⟨2 * n - 1, by omega⟩) r 1 = true := by
      have hfin : (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) = c := Fin.ext (by dsimp only; omega)
      rw [hfin]
      exact (sliceIn_iff _ r 1).mpr ⟨p, hp, hr⟩
    have h1 : (runState emptyState w (2 * n)).1 r = true :=
      (hinv r).1.mpr (Or.inl ⟨by omega, hsl⟩)
    rw [hend] at h1
    simp [emptyState, emptyMask] at h1
  have hw23 : patWidth p = 2 ∨ patWidth p = 3 := by omega
  rcases hw23 with hw2 | hw3
  · omega
  · by_contra hge
    have hceq : c.val = 2 * n - 2 := by omega
    rcases (patIn_col2_iff_width3 p).mpr hw3 with ⟨r, hr⟩
    have hsl : sliceIn (w ⟨2 * n - 2, by omega⟩) r 2 = true := by
      have hfin : (⟨2 * n - 2, by omega⟩ : Fin (2 * n)) = c := Fin.ext (by dsimp only; omega)
      rw [hfin]
      exact (sliceIn_iff _ r 2).mpr ⟨p, hp, hr⟩
    have h1 : (runState emptyState w (2 * n)).1 r = true :=
      (hinv r).1.mpr (Or.inr ⟨by omega, hsl⟩)
    rw [hend] at h1
    simp [emptyState, emptyMask] at h1

private def walkToTiling {n : ℕ} (w : Fin (2 * n) → Fin 53) : Finset (Finset (TileCell n)) :=
  Finset.univ.biUnion (fun c : Fin (2 * n) => (slicePats (w c)).image (fun p => shiftPat p c.val))

private lemma walkToTiling_valid {n : ℕ} {w : Fin (2 * n) → Fin 53}
    (hw : ValidWalkFrom sStart (2 * n) w) : faultFreeTiling (walkToTiling w) := by
  have hst0 : stateOf sStart = emptyState := stateOf_sStart
  have hstep : ∀ c : Fin (2 * n), stepOk (runState emptyState w c.val) (w c) = true := by
    simpa [hst0] using hw.1
  have hff_st : ∀ k : ℕ, k < 2 * n → 0 < k → runState emptyState w k ≠ emptyState := by
    simpa [hst0] using hw.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simp only [walkToTiling, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at ht
    rcases ht with ⟨c, p, hp, rfl⟩
    exact isLTile_of_shiftPat p c.val (walk_pat_fits hw c p hp)
  · intro ⟨r, x⟩
    have hstep_x := hstep x
    simp only [stepOk, decide_eq_true_eq] at hstep_x
    have hinv_x := runState_empty_inv w x.val (by omega) r
    -- Unique (c, p) with p ∈ slicePats (w c) and (r, x) ∈ shiftPat p c
    have hex_pair : ∃ c : Fin (2 * n), ∃ p ∈ slicePats (w c), (r, x) ∈ shiftPat p c.val := by
      have hcov := hstep_x.2.2 r
      simp only [Bool.or_eq_true] at hcov
      rcases hcov with hprev | hcur
      · rcases hinv_x.1.mp hprev with ⟨h1, hsl1⟩ | ⟨h2, hsl2⟩
        · rcases (sliceIn_iff _ r 1).mp hsl1 with ⟨p, hp, hpin⟩
          refine ⟨⟨x.val - 1, by omega⟩, p, hp, ?_⟩
          rw [mem_shiftPat_iff]
          exact ⟨1, by simp; omega, hpin⟩
        · rcases (sliceIn_iff _ r 2).mp hsl2 with ⟨p, hp, hpin⟩
          refine ⟨⟨x.val - 2, by omega⟩, p, hp, ?_⟩
          rw [mem_shiftPat_iff]
          exact ⟨2, by simp; omega, hpin⟩
      · rcases (sliceIn_iff _ r 0).mp hcur with ⟨p, hp, hpin⟩
        refine ⟨x, p, hp, ?_⟩
        rw [mem_shiftPat_iff]
        exact ⟨0, by simp, hpin⟩
    rcases hex_pair with ⟨c0, p0, hp0, hmem0⟩
    refine ⟨shiftPat p0 c0.val, ⟨?_, hmem0⟩, ?_⟩
    · simp only [walkToTiling, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨c0, p0, hp0, rfl⟩
    · rintro t ⟨ht_mem, hrx⟩
      simp only [walkToTiling, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at ht_mem
      rcases ht_mem with ⟨c1, p1, hp1, rfl⟩
      rw [mem_shiftPat_iff] at hmem0 hrx
      rcases hmem0 with ⟨dc0, hdc0, hpin0⟩
      rcases hrx with ⟨dc1, hdc1, hpin1⟩
      have hc_eq : c1 = c0 := by
        by_contra hne
        have hcol_neq : c1.val ≠ c0.val := fun h => hne (Fin.ext h)
        -- Two distinct columns cover (r, x) -> violates stepOk disjointness
        have h0_in : sliceIn (w c0) r dc0 = true := (sliceIn_iff _ r dc0).mpr ⟨p0, hp0, hpin0⟩
        have h1_in : sliceIn (w c1) r dc1 = true := (sliceIn_iff _ r dc1).mpr ⟨p1, hp1, hpin1⟩
        have hcase : ∀ (ca cb : Fin (2 * n)) (dca dcb : Fin 3),
            x.val = ca.val + dca.val → x.val = cb.val + dcb.val →
            dca.val < dcb.val →
            sliceIn (w ca) r dca = true → sliceIn (w cb) r dcb = true → False := by
          intro ca cb dca dcb hxa hxb hlt hsa hsb
          have hdca_val : dca.val = 0 ∨ dca.val = 1 := by omega
          rcases hdca_val with h0 | h1
          · have hca_eq : ca = x := Fin.ext (by omega)
            have hdca0 : dca = 0 := Fin.ext h0
            rw [hca_eq, hdca0] at hsa
            have hprev : (runState emptyState w x.val).1 r = true := by
              rw [hinv_x.1]
              have hdcb_val : dcb.val = 1 ∨ dcb.val = 2 := by omega
              rcases hdcb_val with hd1 | hd2
              · left
                refine ⟨by omega, ?_⟩
                have hcb_eq : cb = ⟨x.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                have hdcb1 : dcb = 1 := Fin.ext hd1
                simpa [hcb_eq, hdcb1] using hsb
              · right
                refine ⟨by omega, ?_⟩
                have hcb_eq : cb = ⟨x.val - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                have hdcb2 : dcb = 2 := Fin.ext hd2
                simpa [hcb_eq, hdcb2] using hsb
            exact hstep_x.1 r ⟨hprev, hsa⟩
          · have hdcb2 : dcb = 2 := Fin.ext (by omega)
            have hdca1 : dca = 1 := Fin.ext h1
            have hstep_ca := hstep ca
            simp only [stepOk, decide_eq_true_eq] at hstep_ca
            have hinv_ca := runState_empty_inv w ca.val (by omega) r
            have hprev2 : (runState emptyState w ca.val).2 r = true := by
              rw [hinv_ca.2]
              refine ⟨by omega, ?_⟩
              have hcb_eq : cb = ⟨ca.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              simpa [hcb_eq, hdcb2] using hsb
            rw [hdca1] at hsa
            exact hstep_ca.2.1 r ⟨hprev2, hsa⟩
        have hlt_or : dc0.val < dc1.val ∨ dc1.val < dc0.val := by omega
        rcases hlt_or with hlt | hlt
        · exact hcase c0 c1 dc0 dc1 hdc0 hdc1 hlt h0_in h1_in
        · exact hcase c1 c0 dc1 dc0 hdc1 hdc0 hlt h1_in h0_in
      subst hc_eq
      have hdc_eq : dc1 = dc0 := Fin.ext (by omega)
      subst hdc_eq
      have hp_eq : p1 = p0 := by
        by_contra hpne
        have hdisj := slicePats_disj (w c1) p1 p0 hp1 hp0 hpne
        simp only [patDisj, decide_eq_true_eq] at hdisj
        exact hdisj r dc1 ⟨hpin1, hpin0⟩
      subst hp_eq
      rfl
  · intro k hk0 hklt
    rcases runState_reachable hw.1 k (by omega) with ⟨sk, hsk⟩
    have hsk_ne : sk ≠ sStart := by
      intro heq
      subst heq
      rw [hst0] at hsk
      exact hff_st k hklt hk0 hsk
    have hfst_ne : (stateOf sk).1 ≠ emptyMask := fun h => hsk_ne ((stateOf_fst_empty_iff sk).mp h)
    have hex_r : ∃ r : Fin 4, (runState emptyState w k).1 r = true := by
      by_contra hnone
      apply hfst_ne
      funext r
      have hr : (runState emptyState w k).1 r ≠ true := fun h => hnone ⟨r, h⟩
      rw [← hst0, hsk] at hr
      cases hval : (stateOf sk).1 r
      · rfl
      · exact absurd hval hr
    rcases hex_r with ⟨r, hr⟩
    have hinv_k := (runState_empty_inv w k (by omega) r).1.mp hr
    rcases hinv_k with ⟨_, hsl1⟩ | ⟨h2, hsl2⟩
    · rcases (sliceIn_iff _ r 1).mp hsl1 with ⟨p, hp, hpin⟩
      let c : Fin (2 * n) := ⟨k - 1, by omega⟩
      refine ⟨shiftPat p c.val, ?_, ?_, ?_⟩
      · simp only [walkToTiling, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨c, p, hp, rfl⟩
      · rcases patIn_col0_nonempty p with ⟨r0, hr0⟩
        refine ⟨(r0, c), ?_, by simp [c]; omega⟩
        rw [mem_shiftPat_iff]
        exact ⟨0, by simp [c], hr0⟩
      · refine ⟨(r, ⟨k, hklt⟩), ?_, by simp⟩
        rw [mem_shiftPat_iff]
        exact ⟨1, by simp [c]; omega, hpin⟩
    · rcases (sliceIn_iff _ r 2).mp hsl2 with ⟨p, hp, hpin⟩
      let c : Fin (2 * n) := ⟨k - 2, by omega⟩
      refine ⟨shiftPat p c.val, ?_, ?_, ?_⟩
      · simp only [walkToTiling, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨c, p, hp, rfl⟩
      · rcases patIn_col0_nonempty p with ⟨r0, hr0⟩
        refine ⟨(r0, c), ?_, by simp [c]; omega⟩
        rw [mem_shiftPat_iff]
        exact ⟨0, by simp [c], hr0⟩
      · refine ⟨(r, ⟨k, hklt⟩), ?_, by simp⟩
        rw [mem_shiftPat_iff]
        exact ⟨2, by simp [c]; omega, hpin⟩

private lemma walkToTiling_inj {n : ℕ} {w1 w2 : Fin (2 * n) → Fin 53}
    (hw1 : ValidWalkFrom sStart (2 * n) w1) (hw2 : ValidWalkFrom sStart (2 * n) w2)
    (heq : walkToTiling w1 = walkToTiling w2) : w1 = w2 := by
  funext c
  apply slicePats_inj
  ext p
  constructor
  · intro hp
    have hmem : shiftPat p c.val ∈ walkToTiling w1 := by
      simp only [walkToTiling, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨c, p, hp, rfl⟩
    rw [heq] at hmem
    simp only [walkToTiling, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hmem
    rcases hmem with ⟨c', p', hp', hsh⟩
    have h1 := walk_pat_fits hw1 c p hp
    have h2 := walk_pat_fits hw2 c' p' hp'
    rcases shiftPat_inj h2 h1 hsh with ⟨rfl, hc⟩
    have hceq : c' = c := Fin.ext hc
    simpa [hceq] using hp'
  · intro hp
    have hmem : shiftPat p c.val ∈ walkToTiling w2 := by
      simp only [walkToTiling, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨c, p, hp, rfl⟩
    rw [← heq] at hmem
    simp only [walkToTiling, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hmem
    rcases hmem with ⟨c', p', hp', hsh⟩
    have h1 := walk_pat_fits hw2 c p hp
    have h2 := walk_pat_fits hw1 c' p' hp'
    rcases shiftPat_inj h2 h1 hsh with ⟨rfl, hc⟩
    have hceq : c' = c := Fin.ext hc
    simpa [hceq] using hp'

private lemma walkToTiling_surj {n : ℕ} {T : Finset (Finset (TileCell n))}
    (hT : faultFreeTiling T) :
    ∃ w : Fin (2 * n) → Fin 53, ValidWalkFrom sStart (2 * n) w ∧ walkToTiling w = T := by
  classical
  let colSet : Fin (2 * n) → Finset (Fin 20) := fun c =>
    Finset.univ.filter (fun p => c.val + patWidth p ≤ 2 * n ∧ shiftPat p c.val ∈ T)
  have hcol_disj : ∀ (c : Fin (2 * n)), ∀ p1 ∈ colSet c, ∀ p2 ∈ colSet c,
      p1 ≠ p2 → patDisj p1 p2 = true := by
    intro c p1 hp1 p2 hp2 hne
    simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    simp only [patDisj, decide_eq_true_eq]
    intro r dc ⟨h1, h2⟩
    have hdc_lt : dc.val < patWidth p1 := patIn_width_bound p1 r dc h1
    let a : TileCell n := (r, ⟨c.val + dc.val, by omega⟩)
    have ha1 : a ∈ shiftPat p1 c.val := (mem_shiftPat_iff p1 c.val a).mpr ⟨dc, rfl, h1⟩
    have ha2 : a ∈ shiftPat p2 c.val := (mem_shiftPat_iff p2 c.val a).mpr ⟨dc, rfl, h2⟩
    rcases hT.2.1 a with ⟨t0, _, huniq⟩
    have heq1 : shiftPat p1 c.val = t0 := huniq _ ⟨hp1.2, ha1⟩
    have heq2 : shiftPat p2 c.val = t0 := huniq _ ⟨hp2.2, ha2⟩
    have hpeq := (shiftPat_inj hp1.1 hp2.1 (heq1.trans heq2.symm)).1
    exact hne hpeq
  have hex_sl : ∀ c : Fin (2 * n), ∃ sl : Fin 53, slicePats sl = colSet c :=
    fun c => exists_slice_of_disj (colSet c) (hcol_disj c)
  choose w hw_eq using hex_sl
  have hT_eq : walkToTiling w = T := by
    ext t
    simp only [walkToTiling, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨c, p, hp, rfl⟩
      rw [hw_eq c] at hp
      simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp.2
    · intro ht
      rcases isLTile_to_shiftPat (hT.1 t ht) with ⟨p, c, hc, rfl⟩
      have hw2 := (patWidth_bounds p).1
      refine ⟨⟨c, by omega⟩, p, ?_, rfl⟩
      rw [hw_eq ⟨c, by omega⟩]
      simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hc, ht⟩
  have hmem_tile : ∀ (c : Fin (2 * n)) (r : Fin 4) (dc : Fin 3),
      sliceIn (w c) r dc = true →
        ∃ p ∈ colSet c, patIn p r dc = true ∧ ∃ hlt : c.val + dc.val < 2 * n,
          shiftPat p c.val ∈ T ∧ (r, ⟨c.val + dc.val, hlt⟩) ∈ (shiftPat p c.val : Finset (TileCell n)) := by
    intro c r dc h
    rcases (sliceIn_iff _ r dc).mp h with ⟨p, hp, hpin⟩
    rw [hw_eq c] at hp
    have hp' := hp
    simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
    have hdc_lt : dc.val < patWidth p := patIn_width_bound p r dc hpin
    refine ⟨p, hp, hpin, by omega, hp'.2, ?_⟩
    rw [mem_shiftPat_iff]
    exact ⟨dc, rfl, hpin⟩
  have hno_overlap : ∀ (c1 c2 : Fin (2 * n)) (r : Fin 4) (dc1 dc2 : Fin 3),
      c1 ≠ c2 → c1.val + dc1.val = c2.val + dc2.val →
      ¬ (sliceIn (w c1) r dc1 = true ∧ sliceIn (w c2) r dc2 = true) := by
    intro c1 c2 r dc1 dc2 hne heq ⟨h1, h2⟩
    rcases hmem_tile c1 r dc1 h1 with ⟨p1, hp1, _, hlt1, ht1, ha1⟩
    rcases hmem_tile c2 r dc2 h2 with ⟨p2, hp2, _, hlt2, ht2, ha2⟩
    simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    let a : TileCell n := (r, ⟨c1.val + dc1.val, hlt1⟩)
    have ha2' : a ∈ shiftPat p2 c2.val := by
      have hfin : (⟨c2.val + dc2.val, hlt2⟩ : Fin (2 * n)) = ⟨c1.val + dc1.val, hlt1⟩ := Fin.ext heq.symm
      simpa [a, hfin] using ha2
    rcases hT.2.1 a with ⟨t0, _, huniq⟩
    have hsh := (huniq _ ⟨ht1, ha1⟩).trans (huniq _ ⟨ht2, ha2'⟩).symm
    have hceq := (shiftPat_inj hp1.1 hp2.1 hsh).2
    exact hne (Fin.ext hceq)
  refine ⟨w, ?_, hT_eq⟩
  have hst0 : stateOf sStart = emptyState := stateOf_sStart
  refine ⟨?_, ?_, ?_⟩
  · intro c
    rw [hst0]
    simp only [stepOk, decide_eq_true_eq]
    have hinv_c := runState_empty_inv w c.val (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro r ⟨hprev, hcur⟩
      rcases (hinv_c r).1.mp hprev with ⟨h1, hsl1⟩ | ⟨h2, hsl2⟩
      · exact hno_overlap ⟨c.val - 1, by omega⟩ c r 1 0
          (by intro h; have := congrArg Fin.val h; simp at this; omega)
          (by simp; omega) ⟨hsl1, hcur⟩
      · exact hno_overlap ⟨c.val - 2, by omega⟩ c r 2 0
          (by intro h; have := congrArg Fin.val h; simp at this; omega)
          (by simp; omega) ⟨hsl2, hcur⟩
    · intro r ⟨hprev, hcur⟩
      rcases (hinv_c r).2.mp hprev with ⟨h1, hsl2⟩
      exact hno_overlap ⟨c.val - 1, by omega⟩ c r 2 1
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        (by simp; omega) ⟨hsl2, hcur⟩
    · intro r
      simp only [Bool.or_eq_true]
      rcases hT.2.1 (r, c) with ⟨t0, ⟨ht0, hmem0⟩, _⟩
      rw [← hT_eq] at ht0
      simp only [walkToTiling, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at ht0
      rcases ht0 with ⟨c0, p0, hp0, rfl⟩
      rw [mem_shiftPat_iff] at hmem0
      rcases hmem0 with ⟨dc, hdc, hpin⟩
      have hsl : sliceIn (w c0) r dc = true := (sliceIn_iff _ r dc).mpr ⟨p0, hp0, hpin⟩
      have hdc_cases : dc = 0 ∨ dc = 1 ∨ dc = 2 := by
        rcases dc with ⟨v, hv⟩
        have h012 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases h012 with rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; rfl
      rcases hdc_cases with rfl | rfl | rfl
      · right
        have hceq : c0 = c := Fin.ext (by dsimp only at hdc; omega)
        simpa [hceq] using hsl
      · left
        rw [(hinv_c r).1]
        left
        refine ⟨by dsimp only at hdc; omega, ?_⟩
        have hceq : c0 = ⟨c.val - 1, by omega⟩ := Fin.ext (by dsimp only at hdc ⊢; omega)
        simpa [hceq] using hsl
      · left
        rw [(hinv_c r).1]
        right
        refine ⟨by dsimp only at hdc; omega, ?_⟩
        have hceq : c0 = ⟨c.val - 2, by omega⟩ := Fin.ext (by dsimp only at hdc ⊢; omega)
        simpa [hceq] using hsl
  · rw [hst0]
    ext r
    · cases hval : (runState emptyState w (2 * n)).1 r
      · rfl
      · exfalso
        rcases (runState_empty_inv w (2 * n) (le_refl _) r).1.mp hval with ⟨_, hsl1⟩ | ⟨_, hsl2⟩
        · rcases hmem_tile ⟨2 * n - 1, by omega⟩ r 1 hsl1 with ⟨_, _, _, hlt, _, _⟩
          simp at hlt; omega
        · rcases hmem_tile ⟨2 * n - 2, by omega⟩ r 2 hsl2 with ⟨_, _, _, hlt, _, _⟩
          simp at hlt; omega
    · cases hval : (runState emptyState w (2 * n)).2 r
      · rfl
      · exfalso
        rcases (runState_empty_inv w (2 * n) (le_refl _) r).2.mp hval with ⟨_, hsl2⟩
        rcases hmem_tile ⟨2 * n - 1, by omega⟩ r 2 hsl2 with ⟨_, _, _, hlt, _, _⟩
        simp at hlt; omega
  · intro k hklt hk0 hst_empty
    rw [hst0] at hst_empty
    rcases hT.2.2 k hk0 hklt with ⟨t0, ht0, ⟨a, ha, halt⟩, ⟨b, hb, hbge⟩⟩
    rw [← hT_eq] at ht0
    simp only [walkToTiling, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at ht0
    rcases ht0 with ⟨c0, p0, hp0, rfl⟩
    rw [mem_shiftPat_iff] at ha hb
    rcases ha with ⟨dca, hdca, _⟩
    rcases hb with ⟨dcb, hdcb, hpinb⟩
    have hc0_lt : c0.val < k := by omega
    have hcase : c0.val = k - 1 ∨ (2 ≤ k ∧ c0.val = k - 2) := by
      have := dcb.isLt
      omega
    have hinv_k := runState_empty_inv w k (by omega)
    rcases hcase with h1 | ⟨hk2, h2⟩
    · rcases patIn_col1_nonempty p0 with ⟨r1, hr1⟩
      have hsl : sliceIn (w ⟨k - 1, by omega⟩) r1 1 = true := by
        have hceq : (⟨k - 1, by omega⟩ : Fin (2 * n)) = c0 := Fin.ext (by dsimp only; omega)
        rw [hceq]
        exact (sliceIn_iff _ r1 1).mpr ⟨p0, hp0, hr1⟩
      have htrue : (runState emptyState w k).1 r1 = true := (hinv_k r1).1.mpr (Or.inl ⟨hk0, hsl⟩)
      rw [hst_empty] at htrue
      simp [emptyState, emptyMask] at htrue
    · have hdcb2 : dcb = 2 := Fin.ext (by have := dcb.isLt; omega)
      subst hdcb2
      have hsl : sliceIn (w ⟨k - 2, by omega⟩) b.1 2 = true := by
        have hceq : (⟨k - 2, by omega⟩ : Fin (2 * n)) = c0 := Fin.ext (by dsimp only; omega)
        rw [hceq]
        exact (sliceIn_iff _ b.1 2).mpr ⟨p0, hp0, hpinb⟩
      have htrue : (runState emptyState w k).1 b.1 = true :=
        (hinv_k b.1).1.mpr (Or.inr ⟨by omega, hsl⟩)
      rw [hst_empty] at htrue
      simp [emptyState, emptyMask] at htrue

private lemma tilingCount_eq_walkCard (n : ℕ) :
    tilingCount n = (Finset.univ.filter (ValidWalkFrom sStart (2 * n))).card := by
  classical
  unfold tilingCount
  symm
  refine Finset.card_bij (fun w _ => walkToTiling w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact walkToTiling_valid hw
  · intro w1 hw1 w2 hw2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    exact walkToTiling_inj hw1 hw2 heq
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rcases walkToTiling_surj hT with ⟨w, hw, heq⟩
    exact ⟨w, by simp [hw], heq⟩

-- Connect walk cardinality to computable DP
private lemma runState_cons {L : ℕ} (init : State) (sl : Fin 53) (w : Fin L → Fin 53) (k : ℕ) :
    runState init (Fin.cons sl w) (k + 1) = runState (nextState init sl) w k := by
  induction k with
  | zero =>
    simp [runState]
  | succ k ih =>
    by_cases hk : k < L
    · have hk' : k + 1 < L + 1 := by omega
      rw [runState_succ init (Fin.cons sl w) (k + 1) hk', runState_succ _ w k hk, ih]
      have hfin : (⟨k + 1, hk'⟩ : Fin (L + 1)) = (⟨k, hk⟩ : Fin L).succ := rfl
      rw [hfin, Fin.cons_succ]
    · have hk' : ¬ (k + 1 < L + 1) := by omega
      simp only [runState, hk, hk', ↓reduceDIte]
      exact ih

private lemma mem_foldr_union {α β : Type*} [DecidableEq β] (l : List α) (f : α → Finset β) (y : β) :
    y ∈ l.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ l, y ∈ f a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨a, ha, hy⟩)
      · exact ⟨x, Or.inl rfl, h⟩
      · exact ⟨a, Or.inr ha, hy⟩
    · rintro ⟨a, rfl | ha, hy⟩
      · exact Or.inl hy
      · exact Or.inr ⟨a, ha, hy⟩

private lemma card_foldr_union {α β : Type*} [DecidableEq β] (l : List α) (f : α → Finset β)
    (hnd : l.Nodup) (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Disjoint (f a) (f b)) :
    (l.foldr (fun a acc => f a ∪ acc) ∅).card = (l.map (fun a => (f a).card)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hnd
    rw [Finset.card_union_of_disjoint]
    · congr 1
      exact ih hnd.2 (fun a ha b hb =>
        hdisj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    · rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases (mem_foldr_union xs f y).mp hy2 with ⟨a, ha, hya⟩
      have hne : x ≠ a := fun h => hnd.1 (h ▸ ha)
      exact Finset.disjoint_left.mp
        (hdisj x (List.mem_cons_self ..) a (List.mem_cons_of_mem _ ha) hne) hy1 hya

private lemma walkCard_eq_dp (m : ℕ) :
    ∀ s : Fin 23, (Finset.univ.filter (ValidWalkFrom s (m + 1))).card = dp m s := by
  induction m with
  | zero =>
    intro s
    simp only [dp]
    by_cases hs : s = sEnd
    · subst hs
      simp only [↓reduceIte]
      have hflt : Finset.univ.filter (ValidWalkFrom sEnd 1) = {fun _ => ⟨0, by decide⟩} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hw
          have h0 := hw.1 0
          simp only [runState] at h0
          have hsl0 := stepOk_sEnd_only_zero (w 0) h0
          funext i
          have hi : i = 0 := Fin.ext (by omega)
          subst hi
          exact hsl0
        · rintro rfl
          refine ⟨?_, ?_, ?_⟩
          · intro c
            have hc : c = 0 := Fin.ext (by omega)
            subst hc
            decide
          · decide
          · intro k hk1 hk0; omega
      rw [hflt, Finset.card_singleton]
    · simp only [hs, ↓reduceIte]
      apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro w _ hw
      have h0 := hw.1 0
      simp only [runState] at h0
      have hend := hw.2.1
      have hend' : nextState (stateOf s) (w 0) = emptyState := by
        rw [runState_succ _ _ 0 (by omega)] at hend
        simpa [runState] using hend
      have hse := (stepOk_to_empty_iff s (w 0) h0 hend').1
      exact hs hse
  | succ m ih =>
    intro s
    simp only [dp]
    by_cases hs : s = sEnd
    · subst hs
      simp only [↓reduceIte]
      apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro w _ hw
      have h0 := hw.1 0
      simp only [Fin.val_zero, runState] at h0
      have hsl0 := stepOk_sEnd_only_zero (w 0) h0
      have h1 : runState (stateOf sEnd) w 1 = emptyState := by
        rw [runState_succ _ _ 0 (by omega)]
        have h0fin : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := rfl
        rw [h0fin, hsl0]
        simp only [runState]
        decide
      exact hw.2.2 1 (by omega) (by omega) h1
    · simp only [hs, ↓reduceIte]
      let S := Finset.univ.filter (ValidWalkFrom s (m + 2))
      let branch : Fin 53 × Fin 23 → Finset (Fin (m + 2) → Fin 53) := fun e =>
        if e.2 = sStart then ∅
        else (Finset.univ.filter (ValidWalkFrom e.2 (m + 1))).image (fun w' => Fin.cons e.1 w')
      have hpart : S = (stateEdges s).foldr (fun e acc => branch e ∪ acc) ∅ := by
        ext w
        rw [mem_foldr_union]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hw
          have h0 := hw.1 0
          simp only [Fin.val_zero, runState] at h0
          rcases (stateEdges_iff s (w 0)).mp h0 with ⟨s', he_mem, hnxt⟩
          have hs'_ne : s' ≠ sStart := by
            intro heq
            subst heq
            have h1 : runState (stateOf s) w 1 = emptyState := by
              rw [runState_succ _ _ 0 (by omega)]
              have h0fin : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := rfl
              rw [h0fin]
              simp only [runState, hnxt, stateOf_sStart]
            exact hw.2.2 1 (by omega) (by omega) h1
          refine ⟨(w 0, s'), he_mem, ?_⟩
          simp only [branch, hs'_ne, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          let w' : Fin (m + 1) → Fin 53 := fun i => w i.succ
          have hw_eq : Fin.cons (w 0) w' = w := by
            funext i
            refine Fin.cases ?_ ?_ i
            · simp
            · intro j; simp [w']
          refine ⟨w', ?_, hw_eq⟩
          have hrun : ∀ k, runState (stateOf s') w' k = runState (stateOf s) w (k + 1) := by
            intro k
            rw [← hw_eq, runState_cons, hnxt]
          refine ⟨?_, ?_, ?_⟩
          · intro c
            rw [hrun c.val]
            simpa [w'] using hw.1 c.succ
          · rw [hrun (m + 1)]
            exact hw.2.1
          · intro k hklt hk0
            rw [hrun k]
            exact hw.2.2 (k + 1) (by omega) (by omega)
        · rintro ⟨⟨sl, s'⟩, he_mem, hmem⟩
          by_cases hs' : s' = sStart
          · simp [branch, hs'] at hmem
          · simp only [branch, hs', ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and] at hmem
            rcases hmem with ⟨w', hw', rfl⟩
            rcases stateEdges_sound s sl s' he_mem with ⟨hok, hnxt⟩
            have hrun : ∀ k, runState (stateOf s) (Fin.cons sl w') (k + 1) =
                runState (stateOf s') w' k := by
              intro k
              rw [runState_cons, hnxt]
            refine ⟨?_, ?_, ?_⟩
            · intro c
              refine Fin.cases ?_ ?_ c
              · simpa [runState] using hok
              · intro j
                simpa [hrun j.val] using hw'.1 j
            · rw [hrun (m + 1)]
              exact hw'.2.1
            · intro k hklt hk0
              cases k with
              | zero => omega
              | succ k =>
                rw [hrun k]
                cases k with
                | zero =>
                  simp only [runState]
                  intro heq
                  exact hs' (stateOf_inj s' sStart (heq.trans stateOf_sStart.symm))
                | succ k =>
                  exact hw'.2.2 (k + 1) (by omega) (by omega)
      rw [show (Finset.univ.filter (ValidWalkFrom s (m + 2))).card = S.card from rfl, hpart]
      rw [card_foldr_union (stateEdges s) branch (stateEdges_nodup s)]
      · congr 1
        refine List.map_congr_left ?_
        intro e _
        by_cases he : e.2 = sStart
        · simp [branch, he]
        · simp only [branch, he, ↓reduceIte]
          rw [Finset.card_image_of_injective]
          · exact ih e.2
          · intro a b hab
            funext i
            have := congrFun hab i.succ
            simpa using this
      · intro e1 hm1 e2 hm2 hne
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        by_cases h1 : e1.2 = sStart
        · simp [branch, h1] at hw1
        · by_cases h2 : e2.2 = sStart
          · simp [branch, h2] at hw2
          · simp only [branch, h1, ↓reduceIte, Finset.mem_image] at hw1
            simp only [branch, h2, ↓reduceIte, Finset.mem_image] at hw2
            rcases hw1 with ⟨w1, _, rfl⟩
            rcases hw2 with ⟨w2, _, hcons⟩
            have hsl_eq : e1.1 = e2.1 := by
              have := congrFun hcons 0
              simpa using this.symm
            have hnodup := stateEdges_fst_nodup s
            have heq_e : e1 = e2 := by
              have hnodup_map : ∀ l : List (Fin 53 × Fin 23), (l.map Prod.fst).Nodup →
                  ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b := by
                intro l hl
                induction l with
                | nil => intro a ha; cases ha
                | cons x xs ihl =>
                  simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl
                  intro a ha b hb hab
                  simp only [List.mem_cons] at ha hb
                  rcases ha with rfl | ha <;> rcases hb with rfl | hb
                  · rfl
                  · exfalso; exact hl.1 ⟨b, hb, hab.symm⟩
                  · exfalso; exact hl.1 ⟨a, ha, hab⟩
                  · exact ihl hl.2 a ha b hb hab
              exact hnodup_map (stateEdges s) hnodup e1 hm1 e2 hm2 hsl_eq
            exact hne heq_e

private lemma tilingCount_eq_dp (n : ℕ) (hn : 1 ≤ n) :
    tilingCount n = dp (2 * n - 1) sStart := by
  rw [tilingCount_eq_walkCard n]
  have h2n : 2 * n = (2 * n - 1) + 1 := by omega
  rw [h2n]
  exact walkCard_eq_dp (2 * n - 1) sStart

private lemma main_proof : Target := by
  intro hgf n hn
  rcases hgf with ⟨h0, h1, h2, h3, hrec⟩
  have hB4 : arrayCount 4 = 19 := by
    have h4 := hrec 0
    simp only [Nat.zero_add, h3, h1] at h4
    omega
  have hB5 : arrayCount 5 = 42 := by
    have h5 := hrec 1
    simp only [show 1 + 4 = 5 from rfl, show 1 + 3 = 4 from rfl, show 1 + 1 = 2 from rfl,
      hB4, h2] at h5
    omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h4 : n = 4
    · subst h4
      rw [tilingCount_eq_dp 4 (by omega)]
      simp only [show 2 * 4 - 1 = 7 from rfl, dp_init.1, show 4 - 1 = 3 from rfl, h3]
    · by_cases h5 : n = 5
      · subst h5
        rw [tilingCount_eq_dp 5 (by omega)]
        simp only [show 2 * 5 - 1 = 9 from rfl, dp_init.2.1, show 5 - 1 = 4 from rfl, hB4]
      · by_cases h6 : n = 6
        · subst h6
          rw [tilingCount_eq_dp 6 (by omega)]
          simp only [show 2 * 6 - 1 = 11 from rfl, dp_init.2.2, show 6 - 1 = 5 from rfl, hB5]
        · have hn7 : 7 ≤ n := by omega
          let m := 2 * n - 13
          have hm1 : 2 * n - 1 = m + 12 := by omega
          have hm2 : 2 * (n - 1) - 1 = m + 10 := by omega
          have hm3 : 2 * (n - 3) - 1 = m + 6 := by omega
          have ht : tilingCount n = 2 * tilingCount (n - 1) + tilingCount (n - 3) := by
            rw [tilingCount_eq_dp n (by omega), tilingCount_eq_dp (n - 1) (by omega),
              tilingCount_eq_dp (n - 3) (by omega), hm1, hm2, hm3]
            exact dp_rec m sStart
          have ih1 := ih (n - 1) (by omega) (by omega)
          have ih3 := ih (n - 3) (by omega) (by omega)
          have hB := hrec (n - 5)
          have hidx1 : n - 5 + 4 = n - 1 := by omega
          have hidx2 : n - 5 + 3 = n - 2 := by omega
          have hidx3 : n - 5 + 1 = n - 4 := by omega
          have hidx4 : n - 1 - 1 = n - 2 := by omega
          have hidx5 : n - 3 - 1 = n - 4 := by omega
          rw [hidx1, hidx2, hidx3] at hB
          rw [hidx4] at ih1
          rw [hidx5] at ih3
          omega

end OMA.P_oeis_a084481

theorem OMA.solution : OMA.S_oeis_a084481.Target := OMA.P_oeis_a084481.main_proof

/- Part III -/

/-!
# Three-column binary arrays without a strict local majority
Mounir Sy. OEIS A183304.

An array consists of n ordered triples of bits. A cell passes if at most half
of its existing orthogonal neighbors have its value. All counts below use
this test, including the top, bottom, and single-row cases.
-/

namespace MajorityArrays
noncomputable section
open scoped Classical

abbrev Row := Bool × Bool × Bool
abbrev Grid (n : ℕ) := Fin n → Row

def passes (bit : Bool) (neighbors : List Bool) : Bool :=
  decide (2 * neighbors.count bit ≤ neighbors.length)

def vertical (u w : Option Row) (get : Row → Bool) : List Bool :=
  (u.map get).toList ++ (w.map get).toList

def legal (u : Option Row) (v : Row) (w : Option Row) : Bool :=
  passes v.1 (v.2.1 :: vertical u w (·.1)) &&
  passes v.2.1 (v.1 :: v.2.2 :: vertical u w (·.2.1)) &&
  passes v.2.2 (v.2.1 :: vertical u w (·.2.2))

def above {n : ℕ} (pre : Option Row) (g : Grid n) (i : Fin n) : Option Row :=
  if 0 < i.val then some (g ⟨i.val - 1, by omega⟩) else pre

def below {n : ℕ} (g : Grid n) (i : Fin n) : Option Row :=
  if h : i.val + 1 < n then some (g ⟨i.val + 1, h⟩) else none

def ValidFrom {n : ℕ} (pre : Option Row) (g : Grid n) : Prop :=
  ∀ i, legal (above pre g i) (g i) (below g i) = true

def rawCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun g : Grid n => ValidFrom none g).card

/-- At positive heights the division is exact. At zero we take the integer quotient. -/
def a (n : ℕ) : ℕ := rawCount n / 2

def prepend {k : ℕ} (v : Row) (f : Grid k) : Grid (k+1) :=
  Fin.cons v f

theorem splitSum {k : ℕ} (F : Grid (k+1) → ℕ) :
    (∑ g, F g) = ∑ v : Row, ∑ f : Grid k, F (prepend v f) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Row)) F,
      Fintype.sum_prod_type]
  rfl

theorem above_succ {k : ℕ} (pre : Option Row) (v : Row) (f : Grid k) (i : Fin k) :
    above pre (prepend v f) i.succ = above (some v) f i := by
  unfold above
  rw [if_pos (by simp : 0 < i.succ.val)]
  split
  · next h =>
      have e : (⟨i.succ.val - 1, by omega⟩ : Fin (k+1)) =
          (⟨i.val - 1, by omega⟩ : Fin k).succ := by ext; simp; omega
      rw [e, prepend, Fin.cons_succ]
  · next h =>
      have e : (⟨i.succ.val - 1, by omega⟩ : Fin (k+1)) = 0 := by ext; simp; omega
      rw [e, prepend, Fin.cons_zero]

theorem below_succ {k : ℕ} (v : Row) (f : Grid k) (i : Fin k) :
    below (prepend v f) i.succ = below f i := by
  unfold below
  by_cases h : i.val + 1 < k
  · rw [dif_pos (by simpa using h : i.succ.val + 1 < k + 1), dif_pos h]
    change some (prepend v f (⟨i.val + 1, h⟩ : Fin k).succ) = _
    rw [prepend, Fin.cons_succ]
  · rw [dif_neg (by simpa using h : ¬ i.succ.val + 1 < k + 1), dif_neg h]

theorem firstRow {k : ℕ} (pre : Option Row) (v w : Row) (f : Grid k) :
    ValidFrom pre (prepend v (prepend w f)) ↔
    legal pre v (some w) = true ∧ ValidFrom (some v) (prepend w f) := by
  unfold ValidFrom
  rw [Fin.forall_fin_succ]
  apply and_congr
  · have hb : below (prepend v (prepend w f)) 0 = some w := by
      rw [below, dif_pos (by simp)]
      change some (prepend v (prepend w f) (0 : Fin (k+1)).succ) = _
      simp [prepend]
    rw [hb]
    simp [above, prepend]
  · apply forall_congr'
    intro i
    rw [above_succ, below_succ]
    simp only [prepend, Fin.cons_succ]

def completions (k : ℕ) (pre : Option Row) (v : Row) : ℕ :=
  ∑ f : Grid k, if ValidFrom pre (prepend v f) then 1 else 0

theorem raw_split (k : ℕ) : rawCount (k+1) = ∑ v, completions k none v := by
  rw [rawCount, Finset.card_filter, splitSum]
  rfl

theorem bottom (pre : Option Row) (v : Row) :
    completions 0 pre v = if legal pre v none then 1 else 0 := by
  rw [completions, Fintype.sum_unique]
  simp [ValidFrom, Fin.forall_fin_succ, above, below, prepend]

theorem nextRow (k : ℕ) (pre : Option Row) (v : Row) :
    completions (k+1) pre v =
    ∑ w, if legal pre v (some w) then completions k (some v) w else 0 := by
  rw [completions, splitSum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : legal pre v (some w) = true <;> simp [firstRow, h, completions]

/- A table entry counts the ways to finish below a specified pair of rows.
   The fourth coordinate handles constant upper rows. -/
structure State where
  p : ℕ
  r : ℕ
  t : ℕ
  z : ℕ

def seed : State := ⟨1, 0, 1, 1⟩

def step (x : State) : State :=
  ⟨x.r + x.t, x.p + x.r, 2*x.r + x.t, x.p + 2*x.r⟩

def state : ℕ → State
  | 0 => seed
  | k+1 => step (state k)

def readout (x : State) : ℕ := 3*x.p + 5*x.r + x.t

def code (v : Row) : ℕ := 4*v.1.toNat + 2*v.2.1.toNat + v.2.2.toNat

def weight (x : State) (u v : Row) : ℕ :=
  match code u, code v with
  | 0, 2 | 2, 2 | 5, 5 | 7, 5 => x.p
  | 0, 3 | 0, 6 | 7, 1 | 7, 4 => x.z
  | 0, 5 | 2, 5 | 5, 2 | 7, 2 => x.r + x.t
  | 1, 2 | 1, 5 | 3, 2 | 3, 5 | 4, 2 | 4, 5 | 6, 2 | 6, 5 => x.t
  | 1, 4 | 2, 3 | 2, 6 | 3, 6 | 4, 1 | 5, 1 | 5, 4 | 6, 3 => x.r
  | 1, 6 | 3, 4 | 4, 3 | 6, 1 => x.p + x.r
  | _, _ => 0

theorem rowSum (f : Row → ℕ) :
    (∑ v, f v) =
      f (false, false, false) +
      f (false, false, true) +
      f (false, true, false) +
      f (false, true, true) +
      f (true, false, false) +
      f (true, false, true) +
      f (true, true, false) +
      f (true, true, true) := by
  simp only [Row, Fintype.sum_prod_type, Fintype.sum_bool]
  ac_rfl

set_option maxHeartbeats 4000000 in
theorem table_bottom (u v : Row) :
    (if legal (some u) v none then 1 else 0) = weight seed u v := by
  rcases u with ⟨_ | _, _ | _, _ | _⟩ <;>
    rcases v with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

set_option maxHeartbeats 8000000 in
theorem table_step (x : State) (u v : Row) :
    (∑ w, if legal (some u) v (some w) then weight x v w else 0) =
    weight (step x) u v := by
  rw [rowSum]
  rcases u with ⟨_ | _, _ | _, _ | _⟩ <;>
    rcases v with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [legal, passes, vertical, weight, code, step] <;> ring

theorem table_correct (k : ℕ) (u v : Row) :
    completions k (some u) v = weight (state k) u v := by
  induction k generalizing u v with
  | zero => rw [bottom, state, table_bottom]
  | succ k ih =>
    rw [nextRow, state, ← table_step]
    simp only [ih]

set_option maxHeartbeats 4000000 in
theorem table_top (x : State) :
    (∑ u, ∑ v, if legal none u (some v) then weight x u v else 0) =
      2 * readout x := by
  simp only [rowSum]
  simp [legal, passes, vertical, weight, code, readout]
  ring

theorem one_row : rawCount 1 = 2 := by
  rw [raw_split, rowSum]
  simp only [bottom]
  rfl

theorem raw_formula (k : ℕ) : rawCount (k+2) = 2 * readout (state k) := by
  rw [raw_split, ← table_top]
  simp only [nextRow, table_correct]

theorem exact_half (n : ℕ) : rawCount (n+1) = 2 * a (n+1) := by
  unfold a
  cases n with
  | zero => rw [one_row]
  | succ k => rw [raw_formula]; omega

theorem a_zero : a 0 = 0 := by
  rw [a, rawCount, Finset.card_filter, Fintype.sum_unique]
  split <;> rfl

theorem a_one : a 1 = 1 := by rw [a, one_row]

theorem formula (k : ℕ) : a (k+2) = readout (state k) := by
  rw [a, raw_formula]
  omega

theorem a_two : a 2 = 4 := by rw [formula]; rfl
theorem a_three : a 3 = 9 := by rw [formula]; rfl

theorem cubic (x : State) :
    readout (step (step (step x))) = 2 * readout (step (step x)) + readout x := by
  simp only [readout, step]
  ring

theorem recurrence (k : ℕ) : a (k+4) = 2 * a (k+3) + a (k+1) := by
  cases k with
  | zero => rw [formula, a_three, a_one]; rfl
  | succ n =>
    rw [formula, formula, formula, state, state, state]
    exact cubic (state n)

end
end MajorityArrays

/- Part IV -/

namespace TilingBridge
open MajorityArrays OMA.S_oeis_a084481
noncomputable section
open scoped Classical

variable {n : ℕ}

def readBit (r : Row) (j : Fin 3) : Bool :=
  if j = 0 then r.1 else if j = 1 then r.2.1 else r.2.2

def flatten (n : ℕ) : Grid n ≃ (ArrayCell n → Bool) where
  toFun g a := readBit (g a.1) a.2
  invFun b i := (b (i,0), b (i,1), b (i,2))
  left_inv _ := rfl
  right_inv b := by
    funext ⟨i,j⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;> rfl

def vert (i : Fin n) (j : Fin 3) : List (ArrayCell n) :=
  (if 0 < i.val then [(⟨i.val-1, by omega⟩,j)] else []) ++
  (if h : i.val+1 < n then [(⟨i.val+1,h⟩,j)] else [])

def cells (i : Fin n) (j : Fin 3) : List (ArrayCell n) :=
  if j = 0 then (i,1) :: vert i j
  else if j = 1 then (i,0) :: (i,2) :: vert i j
  else (i,1) :: vert i j

theorem cells_exact (i : Fin n) (j : Fin 3) :
    neighbors (i,j) = (cells i j).toFinset := by
  ext ⟨a,b⟩
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;>
    by_cases hu : 0 < i.val <;> by_cases hd : i.val+1 < n <;>
    simp [neighbors, adjacent, cells, vert, hu, hd] <;>
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one] <;> omega

theorem cells_distinct (i : Fin n) (j : Fin 3) : (cells i j).Nodup := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;>
    by_cases hu : 0 < i.val <;> by_cases hd : i.val+1 < n <;>
    simp [cells, vert, hu, hd]

theorem count_eq {α : Type} [DecidableEq α] (f : α → Bool) (v : Bool) (l : List α) (h : l.Nodup) :
    (l.toFinset.filter fun x => v = f x).card = (l.map f).count v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, Finset.filter_insert, List.map_cons, List.count_cons]
    by_cases hv : v = f a
    · rw [if_pos hv, Finset.card_insert_of_notMem (by simp [ha]), ih hl]
      simp [hv]
    · simp [hv, Ne.symm hv, ih hl]

theorem vert_map (g : Grid n) (i : Fin n) (j : Fin 3) :
    (vert i j).map (flatten n g) =
      vertical (above none g i) (below g i) (fun r => readBit r j) := by
  by_cases hu : 0 < i.val <;> by_cases hd : i.val+1 < n <;>
    simp [vert, vertical, above, below, hu, hd] <;> first | exact ⟨rfl,rfl⟩ | rfl

theorem valid_iff (g : Grid n) : validArray (flatten n g) ↔ ValidFrom none g := by
  unfold validArray ValidFrom
  rw [Prod.forall]
  apply forall_congr'
  intro i
  have cols (P : Fin 3 → Prop) : (∀ j, P j) ↔ (P 0 ∧ P 1) ∧ P 2 := by
    refine ⟨fun h => ⟨⟨h 0,h 1⟩,h 2⟩, ?_⟩
    rintro ⟨⟨h0,h1⟩,h2⟩ j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;> assumption
  rw [cols]
  simp only [cells_exact,
    List.toFinset_card_of_nodup (cells_distinct _ _), legal, Bool.and_eq_true,
    passes, decide_eq_true_eq]
  have eqn (j : Fin 3) := count_eq (flatten n g) (flatten n g (i,j)) _ (cells_distinct i j)
  rw [eqn 0, eqn 1, eqn 2]
  have len (j : Fin 3) : (vert i j).length =
      (vertical (above none g i) (below g i) (fun r => readBit r j)).length := by
    rw [← vert_map, List.length_map]
  simp [cells, vert_map, len]
  rfl

theorem counts (n : ℕ) : arrayCount n = a n := by
  unfold arrayCount a rawCount
  rw [Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp (flatten n)]
  simp only [valid_iff]

theorem premise : arrayGeneratingFunction := by
  unfold arrayGeneratingFunction
  simp only [counts]
  exact ⟨a_zero, a_one, a_two, a_three, recurrence⟩

theorem identity (n : ℕ) (hn : 3 < n) : tilingCount n = 2 * arrayCount (n-1) :=
  OMA.solution premise n hn

theorem literal (n : ℕ) (hn : 3 < n) : tilingCount n = rawCount (n-1) := by
  rw [identity n hn, counts, show n-1 = n-2+1 by omega, exact_half]

end
end TilingBridge

/- Audit of the named declarations above. -/
#print axioms OMA.S_oeis_a084481.TileCell
#print axioms OMA.S_oeis_a084481.LatticePoint
#print axioms OMA.S_oeis_a084481.perpendicularUnits
#print axioms OMA.S_oeis_a084481.isLTile
#print axioms OMA.S_oeis_a084481.faultFreeTiling
#print axioms OMA.S_oeis_a084481.tilingCount
#print axioms OMA.S_oeis_a084481.ArrayCell
#print axioms OMA.S_oeis_a084481.adjacent
#print axioms OMA.S_oeis_a084481.neighbors
#print axioms OMA.S_oeis_a084481.validArray
#print axioms OMA.S_oeis_a084481.arrayCount
#print axioms OMA.S_oeis_a084481.arrayGeneratingFunction
#print axioms OMA.S_oeis_a084481.Target
#print axioms OMA.P_oeis_a084481.Mask
#print axioms OMA.P_oeis_a084481.State
#print axioms OMA.P_oeis_a084481.mkMask
#print axioms OMA.P_oeis_a084481.emptyMask
#print axioms OMA.P_oeis_a084481.emptyState
#print axioms OMA.P_oeis_a084481.patIn
#print axioms OMA.P_oeis_a084481.patWidth
#print axioms OMA.P_oeis_a084481.patWit
#print axioms OMA.P_oeis_a084481.patBitMask
#print axioms OMA.P_oeis_a084481.orients
#print axioms OMA.P_oeis_a084481.orientPat
#print axioms OMA.P_oeis_a084481.sliceList
#print axioms OMA.P_oeis_a084481.slicePats
#print axioms OMA.P_oeis_a084481.sliceIn
#print axioms OMA.P_oeis_a084481.sliceMask0
#print axioms OMA.P_oeis_a084481.sliceMask1
#print axioms OMA.P_oeis_a084481.sliceMask2
#print axioms OMA.P_oeis_a084481.singleSliceIdx
#print axioms OMA.P_oeis_a084481.pairSliceIdx
#print axioms OMA.P_oeis_a084481.sliceInv
#print axioms OMA.P_oeis_a084481.patDisj
#print axioms OMA.P_oeis_a084481.stateOf
#print axioms OMA.P_oeis_a084481.stateMask0
#print axioms OMA.P_oeis_a084481.stateMask1
#print axioms OMA.P_oeis_a084481.sStart
#print axioms OMA.P_oeis_a084481.sEnd
#print axioms OMA.P_oeis_a084481.stepOk
#print axioms OMA.P_oeis_a084481.nextState
#print axioms OMA.P_oeis_a084481.stateEdges
#print axioms OMA.P_oeis_a084481.edgeNext
#print axioms OMA.P_oeis_a084481.dp
#print axioms OMA.P_oeis_a084481.dpStep
#print axioms OMA.P_oeis_a084481.dpVec
#print axioms OMA.P_oeis_a084481.getD_map_finRange
#print axioms OMA.P_oeis_a084481.dp_eq_dpVec
#print axioms OMA.P_oeis_a084481.dpVec_0
#print axioms OMA.P_oeis_a084481.dpVec_1
#print axioms OMA.P_oeis_a084481.dpVec_2
#print axioms OMA.P_oeis_a084481.dpVec_3
#print axioms OMA.P_oeis_a084481.dpVec_4
#print axioms OMA.P_oeis_a084481.dpVec_5
#print axioms OMA.P_oeis_a084481.dpVec_6
#print axioms OMA.P_oeis_a084481.dpVec_7
#print axioms OMA.P_oeis_a084481.dpVec_8
#print axioms OMA.P_oeis_a084481.dpVec_9
#print axioms OMA.P_oeis_a084481.dpVec_10
#print axioms OMA.P_oeis_a084481.dpVec_11
#print axioms OMA.P_oeis_a084481.dpVec_12
#print axioms OMA.P_oeis_a084481.dp_base_rec
#print axioms OMA.P_oeis_a084481.dp_init
#print axioms OMA.P_oeis_a084481.dp_rec
#print axioms OMA.P_oeis_a084481.patIn_width_bound
#print axioms OMA.P_oeis_a084481.patIn_col0_nonempty
#print axioms OMA.P_oeis_a084481.patIn_col1_nonempty
#print axioms OMA.P_oeis_a084481.patIn_col2_iff_width3
#print axioms OMA.P_oeis_a084481.patWidth_bounds
#print axioms OMA.P_oeis_a084481.patIn_eq_testBit
#print axioms OMA.P_oeis_a084481.patBitMask_inj
#print axioms OMA.P_oeis_a084481.patBitMask_lt
#print axioms OMA.P_oeis_a084481.patIn_inj
#print axioms OMA.P_oeis_a084481.patDisj_iff_bitMask
#print axioms OMA.P_oeis_a084481.inFourPts
#print axioms OMA.P_oeis_a084481.inFourPts_iff
#print axioms OMA.P_oeis_a084481.patWit_valid_bool
#print axioms OMA.P_oeis_a084481.patWit_valid
#print axioms OMA.P_oeis_a084481.orientPat_spec
#print axioms OMA.P_oeis_a084481.exists_pat_of_orient
#print axioms OMA.P_oeis_a084481.orients_perp
#print axioms OMA.P_oeis_a084481.orients_col_span
#print axioms OMA.P_oeis_a084481.perpendicularUnits_iff_orients
#print axioms OMA.P_oeis_a084481.sliceList_sorted
#print axioms OMA.P_oeis_a084481.sliceInv_left
#print axioms OMA.P_oeis_a084481.eq_of_pairwise_lt_mem_iff
#print axioms OMA.P_oeis_a084481.slicePats_inj
#print axioms OMA.P_oeis_a084481.sliceList_disj_bm
#print axioms OMA.P_oeis_a084481.slicePats_disj
#print axioms OMA.P_oeis_a084481.exists_slice_empty
#print axioms OMA.P_oeis_a084481.singleSliceIdx_spec
#print axioms OMA.P_oeis_a084481.exists_slice_single
#print axioms OMA.P_oeis_a084481.pairSliceIdx_spec
#print axioms OMA.P_oeis_a084481.exists_slice_pair
#print axioms OMA.P_oeis_a084481.no_third_disj_slice
#print axioms OMA.P_oeis_a084481.no_three_disj
#print axioms OMA.P_oeis_a084481.sliceIn_iff
#print axioms OMA.P_oeis_a084481.mask_disj_iff
#print axioms OMA.P_oeis_a084481.mask_cover_iff
#print axioms OMA.P_oeis_a084481.mask_or_testBit
#print axioms OMA.P_oeis_a084481.mask_eq_iff
#print axioms OMA.P_oeis_a084481.stateOf_eq_mask
#print axioms OMA.P_oeis_a084481.sliceIn_eq_mask
#print axioms OMA.P_oeis_a084481.stepOkMask
#print axioms OMA.P_oeis_a084481.stepOk_eq_mask
#print axioms OMA.P_oeis_a084481.stateMask_inj
#print axioms OMA.P_oeis_a084481.stateOf_inj
#print axioms OMA.P_oeis_a084481.stateOf_sStart
#print axioms OMA.P_oeis_a084481.stateOf_fst_empty_iff
#print axioms OMA.P_oeis_a084481.stateEdges_nodup
#print axioms OMA.P_oeis_a084481.stateEdges_fst_nodup
#print axioms OMA.P_oeis_a084481.edgeNext_spec
#print axioms OMA.P_oeis_a084481.stateEdges_mem_edgeNext
#print axioms OMA.P_oeis_a084481.nextState_eq_of_masks
#print axioms OMA.P_oeis_a084481.stateEdges_iff
#print axioms OMA.P_oeis_a084481.stateEdges_sound
#print axioms OMA.P_oeis_a084481.edgeNext_sStart_iff
#print axioms OMA.P_oeis_a084481.stepOk_to_empty_iff
#print axioms OMA.P_oeis_a084481.stepOk_sEnd_only_zero
#print axioms OMA.P_oeis_a084481.exists_slice_of_disj
#print axioms OMA.P_oeis_a084481.toZ
#print axioms OMA.P_oeis_a084481.toZ_inj
#print axioms OMA.P_oeis_a084481.shiftPat
#print axioms OMA.P_oeis_a084481.mem_shiftPat_iff
#print axioms OMA.P_oeis_a084481.shiftPat_inj
#print axioms OMA.P_oeis_a084481.isLTile_of_shiftPat
#print axioms OMA.P_oeis_a084481.isLTile_to_shiftPat
#print axioms OMA.P_oeis_a084481.runState
#print axioms OMA.P_oeis_a084481.runState_succ
#print axioms OMA.P_oeis_a084481.runState_empty_inv
#print axioms OMA.P_oeis_a084481.ValidWalkFrom
#print axioms OMA.P_oeis_a084481.decValidWalkFrom
#print axioms OMA.P_oeis_a084481.runState_reachable
#print axioms OMA.P_oeis_a084481.walk_pat_fits
#print axioms OMA.P_oeis_a084481.walkToTiling
#print axioms OMA.P_oeis_a084481.walkToTiling_valid
#print axioms OMA.P_oeis_a084481.walkToTiling_inj
#print axioms OMA.P_oeis_a084481.walkToTiling_surj
#print axioms OMA.P_oeis_a084481.tilingCount_eq_walkCard
#print axioms OMA.P_oeis_a084481.runState_cons
#print axioms OMA.P_oeis_a084481.mem_foldr_union
#print axioms OMA.P_oeis_a084481.card_foldr_union
#print axioms OMA.P_oeis_a084481.walkCard_eq_dp
#print axioms OMA.P_oeis_a084481.tilingCount_eq_dp
#print axioms OMA.P_oeis_a084481.main_proof
#print axioms OMA.solution
#print axioms MajorityArrays.Row
#print axioms MajorityArrays.Grid
#print axioms MajorityArrays.passes
#print axioms MajorityArrays.vertical
#print axioms MajorityArrays.legal
#print axioms MajorityArrays.above
#print axioms MajorityArrays.below
#print axioms MajorityArrays.ValidFrom
#print axioms MajorityArrays.rawCount
#print axioms MajorityArrays.a
#print axioms MajorityArrays.prepend
#print axioms MajorityArrays.splitSum
#print axioms MajorityArrays.above_succ
#print axioms MajorityArrays.below_succ
#print axioms MajorityArrays.firstRow
#print axioms MajorityArrays.completions
#print axioms MajorityArrays.raw_split
#print axioms MajorityArrays.bottom
#print axioms MajorityArrays.nextRow
#print axioms MajorityArrays.State
#print axioms MajorityArrays.seed
#print axioms MajorityArrays.step
#print axioms MajorityArrays.state
#print axioms MajorityArrays.readout
#print axioms MajorityArrays.code
#print axioms MajorityArrays.weight
#print axioms MajorityArrays.rowSum
#print axioms MajorityArrays.table_bottom
#print axioms MajorityArrays.table_step
#print axioms MajorityArrays.table_correct
#print axioms MajorityArrays.table_top
#print axioms MajorityArrays.one_row
#print axioms MajorityArrays.raw_formula
#print axioms MajorityArrays.exact_half
#print axioms MajorityArrays.a_zero
#print axioms MajorityArrays.a_one
#print axioms MajorityArrays.formula
#print axioms MajorityArrays.a_two
#print axioms MajorityArrays.a_three
#print axioms MajorityArrays.cubic
#print axioms MajorityArrays.recurrence
#print axioms TilingBridge.readBit
#print axioms TilingBridge.flatten
#print axioms TilingBridge.vert
#print axioms TilingBridge.cells
#print axioms TilingBridge.cells_exact
#print axioms TilingBridge.cells_distinct
#print axioms TilingBridge.count_eq
#print axioms TilingBridge.vert_map
#print axioms TilingBridge.valid_iff
#print axioms TilingBridge.counts
#print axioms TilingBridge.premise
#print axioms TilingBridge.identity
#print axioms TilingBridge.literal

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
