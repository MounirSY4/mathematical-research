/-
An integrality correction for finite Sidon sets
Mounir Sy, 19 December 2026. Mounir Sy directed this work with OpenAI Codex.

Copyright 2026 The SidonUpperBound Authors.
Copyright 2026 Mounir Sy.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modified from Nakamoto Umaru, An Exact Closed-Form Upper Bound for Finite Sidon Sets
https://github.com/hhmm-umr/finite-sidon-upper-bound
commit d0fed5eb17a0426516170aabfd993b93ab1614cd, Apache-2.0.
The first five sections adapt the source definitions, renewal and kernel
lemmas, scale estimates and integral identities to a single Lean 4.33.0
file. Refined reuses the integrability calculations. Final adapts the
maximizer selection. The half-step argument, residual estimate, improved
inequality and integral comparison sequence are developed below.

See interval_sidon_improved, maximum_sidon_improved and
SidonRefinement.arbitrarily_large.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-! ## Defs (adapted from SidonUpperBound) -/

section
/-! ### Sidon sets in an interval -/


variable {α : Type*} [AddCommMonoid α]

/-- A Sidon set is a set such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon (A : Set α) : Prop := ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Finset

instance (A : Finset α) [DecidableEq α] : Decidable (IsSidon (A : Set α)) := by
  refine decidable_of_iff (∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)) ?_
  rfl

/-- The maximum size of a Sidon set in the supplied `Finset`. -/
def maxSidonSubsetCard (A : Finset α) [DecidableEq α] : ℕ :=
  (A.powerset.filter fun B : Finset α ↦ IsSidon (B : Set α)).sup Finset.card

end Finset

namespace Green31

/-- Let $F(N)$ be the largest Sidon subset of $[N]$. -/
noncomputable def F (N : ℕ) : ℝ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)
end Green31
end

/-! ## Renewal (adapted from SidonUpperBound) -/

section
/-!
# The Uniform Renewal Function $U$

This file establishes Lemmas 1 and 2 of the proof:
- Definition of the uniform renewal function $U(x)$ and its delay-difference $U'(x) = U(x) - U(x-1)$.
- Continuity of $U$ on $[0, \infty)$ and the differential-delay identity $U'(x) = U(x) - U(x-1)$
  for all $x > 0, x \neq 1$.
- Two exact conserved quantities for $x \ge 1$:
  $U(x) - \int_{x-1}^x U(u)\,du = 1$ and $\int_0^1 t\,U(x - 1 + t)\,dt = x$.
- Exponential convergence $|U'(x) - 2| \le 2^{-\lfloor x \rfloor} \le 2 \cdot 2^{-x}$,
  positivity $U'(x) > 0$, monotonicity of $U$, and $|U(x) - (2x + 2/3)| \le 3 \cdot 2^{-x}$
  for all $x \ge 0$.
-/


open MeasureTheory Set Filter
open scoped Topology

namespace SidonUpperBound

/-! ### Piecewise Fundamental Theorem of Calculus helpers -/

/-- FTC on `[a, b]` when `HasDerivAt` holds on `(a, b) \ {c}`. -/
theorem integral_eq_sub_of_hasDerivAt_except {f f' : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, x ≠ c → HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ x in a..b, f' x = f b - f a := by
  by_cases hc : c ∈ Ioo a b
  · have hac : a ≤ c := le_of_lt hc.1
    have hcb : c ≤ b := le_of_lt hc.2
    have h1 : ∫ x in a..c, f' x = f c - f a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac
        (hcont.mono (Icc_subset_Icc_right hcb))
        (fun x hx ↦ hderiv x ⟨hx.1, lt_trans hx.2 hc.2⟩ (ne_of_lt hx.2))
        (hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hac hcb)))
    have h2 : ∫ x in c..b, f' x = f b - f c :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcb
        (hcont.mono (Icc_subset_Icc_left hac))
        (fun x hx ↦ hderiv x ⟨lt_trans hc.1 hx.1, hx.2⟩ (ne_of_gt hx.1))
        (hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hac hcb)))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hac hcb)))
      (hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hac hcb)))
    linarith
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
      (fun x hx ↦ hderiv x hx (fun hxc ↦ hc (hxc ▸ hx))) hint

/-- FTC on `[a, b]` when `HasDerivAt` holds on `(a, b) \ {c₁, c₂}`. -/
theorem integral_eq_sub_of_hasDerivAt_except₂ {f f' : ℝ → ℝ} {a b c₁ c₂ : ℝ}
    (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, x ≠ c₁ → x ≠ c₂ → HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ x in a..b, f' x = f b - f a := by
  by_cases hc₁ : c₁ ∈ Ioo a b
  · have hac : a ≤ c₁ := le_of_lt hc₁.1
    have hcb : c₁ ≤ b := le_of_lt hc₁.2
    have h1 : ∫ x in a..c₁, f' x = f c₁ - f a :=
      integral_eq_sub_of_hasDerivAt_except (c := c₂) hac
        (hcont.mono (Icc_subset_Icc_right hcb))
        (fun x hx hxc₂ ↦ hderiv x ⟨hx.1, lt_trans hx.2 hc₁.2⟩ (ne_of_lt hx.2) hxc₂)
        (hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hac hcb)))
    have h2 : ∫ x in c₁..b, f' x = f b - f c₁ :=
      integral_eq_sub_of_hasDerivAt_except (c := c₂) hcb
        (hcont.mono (Icc_subset_Icc_left hac))
        (fun x hx hxc₂ ↦ hderiv x ⟨lt_trans hc₁.1 hx.1, hx.2⟩ (ne_of_gt hx.1) hxc₂)
        (hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hac hcb)))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hac hcb)))
      (hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hac hcb)))
    linarith
  · exact integral_eq_sub_of_hasDerivAt_except (c := c₂) hab hcont
      (fun x hx hxc₂ ↦ hderiv x hx (fun hxc₁ ↦ hc₁ (hxc₁ ▸ hx)) hxc₂) hint

/-- If `f` is continuous on `[a, b]` with zero derivative on `(a, b) \ {c₁, c₂}`, then `f b = f a`. -/
theorem eq_of_hasDerivAt_zero_except₂ {f : ℝ → ℝ} {a b c₁ c₂ : ℝ}
    (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, x ≠ c₁ → x ≠ c₂ → HasDerivAt f 0 x) :
    f b = f a := by
  have h := integral_eq_sub_of_hasDerivAt_except₂ (f' := fun _ ↦ (0 : ℝ)) hab hcont hderiv
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at h
  linarith

/-! ### Definition and Lemma 1: Uniform Renewal Function $U$ -/

/-- The `k`-th summand of the uniform renewal function, supported on `[k, ∞)`. -/
noncomputable def uTerm (k : ℕ) (x : ℝ) : ℝ :=
  if (k : ℝ) ≤ x then
    (-1 : ℝ) ^ k * (x - k) ^ k / (k.factorial : ℝ) * Real.exp (x - k)
  else 0

/-- The uniform renewal function `U(x)` on `ℝ`: zero for `x < 0` and
`∑_{k=0}^{⌊x⌋} ((-1)^k (x - k)^k / k!) e^{x - k}` for `x ≥ 0`. -/
noncomputable def U (x : ℝ) : ℝ :=
  if x < 0 then 0
  else ∑ k ∈ Finset.range (Nat.floor x + 1),
    (-1 : ℝ) ^ k * (x - k) ^ k / (k.factorial : ℝ) * Real.exp (x - k)

/-- The delay-difference `U'(x) := U(x) - U(x - 1)`, which agrees with the derivative of `U`
for all `x > 0, x ≠ 1`. -/
noncomputable def U' (x : ℝ) : ℝ := U x - U (x - 1)

theorem uTerm_of_lt {k : ℕ} {x : ℝ} (hx : x < k) : uTerm k x = 0 := by
  simp [uTerm, not_le.mpr hx]

theorem uTerm_of_le {k : ℕ} {x : ℝ} (hx : (k : ℝ) ≤ x) :
    uTerm k x = (-1 : ℝ) ^ k * (x - k) ^ k / (k.factorial : ℝ) * Real.exp (x - k) := by
  simp [uTerm, hx]

theorem uTerm_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) : uTerm 0 x = Real.exp x := by
  simp [uTerm, hx]

theorem uTerm_self_of_pos {k : ℕ} (hk : 0 < k) : uTerm k (k : ℝ) = 0 := by
  simp [uTerm, zero_pow (Nat.ne_of_gt hk)]

theorem U_of_neg {x : ℝ} (hx : x < 0) : U x = 0 := by
  simp [U, hx]

theorem U_eq_sum_uTerm {M : ℕ} {x : ℝ} (hx : x < M) :
    U x = ∑ k ∈ Finset.range M, uTerm k x := by
  by_cases hx0 : x < 0
  · rw [U_of_neg hx0]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ uTerm_of_lt (lt_of_lt_of_le hx0 (Nat.cast_nonneg k))
  · push Not at hx0
    rw [U, if_neg (not_lt.mpr hx0)]
    have hle : Nat.floor x + 1 ≤ M := by
      have h1 : Nat.floor x < M := (Nat.floor_lt hx0).mpr hx
      omega
    rw [← Finset.sum_subset (Finset.range_mono hle)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkf : k ≤ Nat.floor x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkx : (k : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hkf) (Nat.floor_le hx0)
      rw [uTerm_of_le hkx]
    · intro k _ hk
      have hkf : Nat.floor x + 1 ≤ k := Nat.not_lt.mp (by simpa [Finset.mem_range] using hk)
      have hxk : x < (k : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hkf)
      exact uTerm_of_lt hxk

theorem U_of_mem_Icc_zero_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : U x = Real.exp x := by
  have hx2 : x < ((2 : ℕ) : ℝ) := by norm_num; linarith
  rw [U_eq_sum_uTerm hx2, Finset.sum_range_succ, Finset.sum_range_one]
  rw [uTerm_zero_of_nonneg hx0]
  have h1 : uTerm 1 x = 0 := by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · simpa using uTerm_self_of_pos Nat.one_pos
    · exact uTerm_of_lt (show x < ((1 : ℕ) : ℝ) by norm_num; exact hlt)
  rw [h1, add_zero]

theorem U_zero : U 0 = 1 := by
  rw [U_of_mem_Icc_zero_one le_rfl (by norm_num), Real.exp_zero]

theorem U_one : U 1 = Real.exp 1 :=
  U_of_mem_Icc_zero_one (by norm_num) le_rfl

theorem U_of_mem_Icc_one_two {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    U x = Real.exp x - (x - 1) * Real.exp (x - 1) := by
  have hx3 : x < ((3 : ℕ) : ℝ) := by norm_num; linarith
  rw [U_eq_sum_uTerm hx3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [uTerm_zero_of_nonneg (by linarith), uTerm_of_le (show ((1 : ℕ) : ℝ) ≤ x by norm_num; exact hx1)]
  have h2 : uTerm 2 x = 0 := by
    rcases eq_or_lt_of_le hx2 with rfl | hlt
    · simpa using uTerm_self_of_pos (by norm_num : 0 < 2)
    · exact uTerm_of_lt (show x < ((2 : ℕ) : ℝ) by norm_num; exact hlt)
  rw [h2]
  simp
  ring

theorem continuous_uTerm_of_pos {k : ℕ} (hk : 0 < k) : Continuous (uTerm k) := by
  let p : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ k * (x - k) ^ k / (k.factorial : ℝ) * Real.exp (x - k)
  have hp_cont : Continuous p := by fun_prop
  have h_eq : uTerm k = fun x ↦ if (k : ℝ) ≤ x then p x else 0 := rfl
  rw [h_eq]
  refine Continuous.if_le hp_cont continuous_const continuous_const continuous_id ?_
  intro x hx
  have hxk : x = (k : ℝ) := hx.symm
  simp [p, hxk, zero_pow (Nat.ne_of_gt hk)]

theorem continuousOn_U_Ici : ContinuousOn U (Ici 0) := by
  intro x hx
  have hxM : x < ((Nat.floor x + 2 : ℕ) : ℝ) := by
    have : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    push_cast
    linarith
  have h_ev : U =ᶠ[𝓝[Ici 0] x] fun y ↦ ∑ k ∈ Finset.range (Nat.floor x + 2), uTerm k y := by
    have hmem : Iio ((Nat.floor x + 2 : ℕ) : ℝ) ∈ 𝓝[Ici 0] x :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hxM)
    filter_upwards [hmem] with y hy
    exact U_eq_sum_uTerm hy
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ h_ev (U_eq_sum_uTerm hxM)
  have hterm : ∀ k : ℕ, ContinuousWithinAt (uTerm k) (Ici 0) x := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : uTerm 0 =ᶠ[𝓝[Ici 0] x] Real.exp := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact uTerm_zero_of_nonneg hy
      exact Real.continuous_exp.continuousWithinAt.congr_of_eventuallyEq h0
        (uTerm_zero_of_nonneg hx)
    · exact (continuous_uTerm_of_pos hk).continuousWithinAt
  have hsum_cont : ∀ s : Finset ℕ, ContinuousWithinAt (fun y ↦ ∑ k ∈ s, uTerm k y) (Ici 0) x := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuousWithinAt_const
    | cons a s has ih =>
      simp_rw [Finset.sum_cons]
      exact (hterm a).add ih
  exact hsum_cont _

theorem continuousAt_U {x : ℝ} (hx : x ≠ 0) : ContinuousAt U x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have h_ev : U =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
      exact U_of_neg hy
    exact continuousAt_const.congr h_ev.symm
  · exact continuousOn_U_Ici.continuousAt (Ici_mem_nhds hgt)

theorem measurable_U : Measurable U := by
  refine measurable_of_isOpen fun s hs ↦ ?_
  have h1 : U ⁻¹' s = (Iio (0 : ℝ) ∩ (fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' s) ∪ (Ici (0 : ℝ) ∩ U ⁻¹' s) := by
    ext x
    by_cases hx : x < 0
    · simp [hx, not_le.mpr hx, U_of_neg hx]
    · simp [hx, not_lt.mp hx]
  rw [h1]
  refine MeasurableSet.union (measurableSet_Iio.inter (measurable_const hs.measurableSet)) ?_
  obtain ⟨u, hu, heq⟩ := continuousOn_iff'.mp continuousOn_U_Ici s hs
  rw [Set.inter_comm, heq]
  exact hu.measurableSet.inter measurableSet_Ici

theorem measurable_U' : Measurable U' :=
  measurable_U.sub (measurable_U.comp (measurable_id.sub measurable_const))

theorem continuousOn_U'_Ici : ContinuousOn U' (Ici 1) := by
  refine (continuousOn_U_Ici.mono (Ici_subset_Ici.mpr (by norm_num))).sub ?_
  exact continuousOn_U_Ici.comp (continuous_id.sub continuous_const).continuousOn
    (fun x hx ↦ by simp only [mem_Ici] at hx ⊢; linarith)

theorem U'_of_mem_Ico_zero_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : U' x = Real.exp x := by
  rw [U', U_of_mem_Icc_zero_one hx0 (le_of_lt hx1), U_of_neg (by linarith), sub_zero]

theorem continuousAt_U' {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) : ContinuousAt U' x := by
  refine (continuousAt_U hx0).sub ?_
  exact (continuousAt_U (sub_ne_zero.mpr hx1)).comp (f := fun y : ℝ ↦ y - 1)
    (continuousAt_id.sub continuousAt_const)

/-- Auxiliary polynomial-exponential factor for the `k`-th term of `U`. -/
private noncomputable def uPoly (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (x - k) ^ k / (k.factorial : ℝ) * Real.exp (x - k)

theorem hasDerivAt_uPoly_succ (j : ℕ) (x : ℝ) :
    HasDerivAt (uPoly (j + 1)) (uPoly (j + 1) x - uPoly j (x - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y - ((j + 1 : ℕ) : ℝ)) 1 x :=
    (hasDerivAt_id x).sub_const _
  have hpow : HasDerivAt (fun y : ℝ ↦ (y - ((j + 1 : ℕ) : ℝ)) ^ (j + 1))
      (((j + 1 : ℕ) : ℝ) * (x - ((j + 1 : ℕ) : ℝ)) ^ j * 1) x := h1.pow (j + 1)
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (y - ((j + 1 : ℕ) : ℝ)))
      (Real.exp (x - ((j + 1 : ℕ) : ℝ)) * 1) x := h1.exp
  have hmul := ((hpow.const_mul ((-1 : ℝ) ^ (j + 1))).div_const ((j + 1).factorial : ℝ)).mul hexp
  refine hmul.congr_deriv ?_
  have hfac : (((j + 1).factorial : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hsub : x - ((j + 1 : ℕ) : ℝ) = x - 1 - (j : ℝ) := by
    push_cast
    ring
  have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simp only [uPoly, pow_succ, hfac, hsub]
  field_simp [hne, hfac_ne]
  ring

theorem hasDerivAt_uTerm_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (uTerm 0) (uTerm 0 x) x := by
  have h_ev : uTerm 0 =ᶠ[𝓝 x] Real.exp := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact uTerm_zero_of_nonneg (le_of_lt hy)
  rw [uTerm_zero_of_nonneg (le_of_lt hx)]
  exact (Real.hasDerivAt_exp x).congr_of_eventuallyEq h_ev

theorem hasDerivAt_uTerm_one {x : ℝ} (hx : x ≠ 1) :
    HasDerivAt (uTerm 1) (uTerm 1 x - uTerm 0 (x - 1)) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have h_ev : uTerm 1 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
      exact uTerm_of_lt (show y < ((1 : ℕ) : ℝ) by norm_num; exact hy)
    rw [uTerm_of_lt (show x < ((1 : ℕ) : ℝ) by norm_num; exact hlt),
      uTerm_of_lt (show x - 1 < ((0 : ℕ) : ℝ) by norm_num; linarith), sub_self]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev
  · have h_ev : uTerm 1 =ᶠ[𝓝 x] uPoly 1 := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
      exact uTerm_of_le (show ((1 : ℕ) : ℝ) ≤ y by norm_num; exact le_of_lt hy)
    have hderiv := hasDerivAt_uPoly_succ 0 x
    rw [uTerm_of_le (show ((1 : ℕ) : ℝ) ≤ x by norm_num; exact le_of_lt hgt),
      uTerm_of_le (show ((0 : ℕ) : ℝ) ≤ x - 1 by norm_num; linarith)]
    exact hderiv.congr_of_eventuallyEq h_ev

theorem hasDerivAt_uTerm_ge_two {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    HasDerivAt (uTerm (j + 1)) (uTerm (j + 1) x - uTerm j (x - 1)) x := by
  rcases lt_trichotomy x ((j + 1 : ℕ) : ℝ) with hlt | rfl | hgt
  · have h_ev : uTerm (j + 1) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
      exact uTerm_of_lt hy
    have hlt' : x - 1 < (j : ℝ) := by push_cast at hlt; linarith
    rw [uTerm_of_lt hlt, uTerm_of_lt hlt', sub_self]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev
  · have hval : uTerm (j + 1) ((j + 1 : ℕ) : ℝ) - uTerm j (((j + 1 : ℕ) : ℝ) - 1) = 0 := by
      have hsub : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
      rw [hsub, uTerm_self_of_pos (Nat.succ_pos j), uTerm_self_of_pos hj, sub_self]
    rw [hval]
    have hL : HasDerivWithinAt (uTerm (j + 1)) 0 (Iic ((j + 1 : ℕ) : ℝ)) ((j + 1 : ℕ) : ℝ) := by
      refine (hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
      · rcases eq_or_lt_of_le (mem_Iic.mp hy) with rfl | hlt
        · exact uTerm_self_of_pos (Nat.succ_pos j)
        · exact uTerm_of_lt hlt
      · exact uTerm_self_of_pos (Nat.succ_pos j)
    have hR : HasDerivWithinAt (uTerm (j + 1)) 0 (Ici ((j + 1 : ℕ) : ℝ)) ((j + 1 : ℕ) : ℝ) := by
      have hp0 := hasDerivAt_uPoly_succ j ((j + 1 : ℕ) : ℝ)
      have hderiv0 : uPoly (j + 1) ((j + 1 : ℕ) : ℝ) - uPoly j (((j + 1 : ℕ) : ℝ) - 1) = 0 := by
        simp [uPoly, zero_pow (Nat.succ_ne_zero j), zero_pow (Nat.ne_of_gt hj)]
      rw [hderiv0] at hp0
      refine hp0.hasDerivWithinAt.congr (fun y hy ↦ uTerm_of_le hy) (uTerm_of_le le_rfl)
    have hU := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hU
    exact hU
  · have h_ev : uTerm (j + 1) =ᶠ[𝓝 x] uPoly (j + 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
      exact uTerm_of_le (le_of_lt hy)
    have hge' : (j : ℝ) ≤ x - 1 := by push_cast at hgt; linarith
    rw [uTerm_of_le (le_of_lt hgt), uTerm_of_le hge']
    exact (hasDerivAt_uPoly_succ j x).congr_of_eventuallyEq h_ev

/-- **Lemma 1 (Differential-delay equation).** For all `x > 0` with `x ≠ 1`,
`U` has derivative `U'(x) = U(x) - U(x - 1)` at `x`. -/
theorem hasDerivAt_U {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    HasDerivAt U (U' x) x := by
  let M : ℕ := Nat.floor x + 2
  have hxM : x < (M : ℝ) := by
    have : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    simp only [M]
    push_cast
    linarith
  have h_ev : U =ᶠ[𝓝 x] fun y ↦ ∑ k ∈ Finset.range M, uTerm k y := by
    filter_upwards [isOpen_Iio.mem_nhds hxM] with y hy
    exact U_eq_sum_uTerm hy
  have hsum : HasDerivAt (fun y ↦ ∑ k ∈ Finset.range M, uTerm k y)
      (∑ k ∈ Finset.range M,
        (uTerm k x - if k = 0 then 0 else uTerm (k - 1) (x - 1))) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    match k with
    | 0 =>
      simpa using hasDerivAt_uTerm_zero hx0
    | 1 =>
      simpa using hasDerivAt_uTerm_one hx1
    | j + 2 =>
      simpa using hasDerivAt_uTerm_ge_two (j := j + 1) (Nat.succ_pos j) x
  refine (hsum.congr_of_eventuallyEq h_ev).congr_deriv ?_
  rw [Finset.sum_sub_distrib, ← U_eq_sum_uTerm hxM]
  have hM_pos : 1 ≤ M := by omega
  have hM_eq : M = (M - 1) + 1 := by omega
  have hshift :
      (∑ k ∈ Finset.range M, if k = 0 then (0 : ℝ) else uTerm (k - 1) (x - 1)) =
      ∑ j ∈ Finset.range (M - 1), uTerm j (x - 1) := by
    rw [hM_eq, Finset.sum_range_succ']
    simp
  rw [hshift]
  have hx1M : x - 1 < ((M - 1 : ℕ) : ℝ) := by
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub hM_pos]
      norm_num
    linarith
  rw [← U_eq_sum_uTerm hx1M, U']

/-! ### Interval integrability and FTC for `U` and `U'` -/

theorem intervalIntegrable_U (a b : ℝ) : IntervalIntegrable U volume a b := by
  have h_le : ∀ p q : ℝ, p ≤ q → IntervalIntegrable U volume p q := by
    intro p q hpq
    by_cases h0p : 0 ≤ p
    · exact (continuousOn_U_Ici.mono
        (fun x hx ↦ le_trans h0p (Set.mem_Icc.mp hx).1)).intervalIntegrable_of_Icc hpq
    · by_cases hq0 : q ≤ 0
      · have hne : ∀ᵐ x ∂volume, x ≠ q := by
          rw [ae_iff]
          simp
        exact intervalIntegrable_const.congr_ae <| by
          filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with x hx hxq
          rw [uIoc_of_le hpq] at hx
          exact (U_of_neg (lt_of_lt_of_le (lt_of_le_of_ne hx.2 hxq) hq0)).symm
      · push Not at h0p hq0
        have h1 : IntervalIntegrable U volume p 0 := by
          have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
            rw [ae_iff]
            simp
          exact intervalIntegrable_const.congr_ae <| by
            filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with x hx hx0
            rw [uIoc_of_le (le_of_lt h0p)] at hx
            exact (U_of_neg (lt_of_le_of_ne hx.2 hx0)).symm
        have h2 : IntervalIntegrable U volume 0 q :=
          (continuousOn_U_Ici.mono (fun x hx ↦ (Set.mem_Icc.mp hx).1)).intervalIntegrable_of_Icc
            (le_of_lt hq0)
        exact h1.trans h2
  rcases le_total a b with hab | hba
  · exact h_le a b hab
  · exact (h_le b a hba).symm

theorem intervalIntegrable_U' (a b : ℝ) : IntervalIntegrable U' volume a b := by
  refine (intervalIntegrable_U a b).sub ?_
  simpa using (intervalIntegrable_U (a - 1) (b - 1)).comp_sub_right 1

theorem integral_U'_eq_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, U' t = U b - U a :=
  integral_eq_sub_of_hasDerivAt_except (c := 1) hab
    (continuousOn_U_Ici.mono (fun _ hx ↦ le_trans ha (mem_Icc.mp hx).1))
    (fun _ hx hx1 ↦ hasDerivAt_U (lt_of_le_of_lt ha hx.1) hx1)
    (intervalIntegrable_U' a b)

/-! ### Lemma 2: Conserved Quantities and Exponential Convergence -/

/-- **Lemma 2(1a).** For all `x ≥ 1`, `U(x) - ∫_{x-1}^x U(u) du = 1`. -/
theorem renewal_F1 {x : ℝ} (hx : 1 ≤ x) : U x - ∫ u in (x - 1)..x, U u = 1 := by
  let F1 : ℝ → ℝ := fun y ↦ U y - ((∫ u in (0 : ℝ)..y, U u) - ∫ u in (0 : ℝ)..(y - 1), U u)
  have hF1_eq : ∀ y : ℝ, F1 y = U y - ∫ u in (y - 1)..y, U u := by
    intro y
    simp only [F1]
    rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_U 0 y)
      (intervalIntegrable_U 0 (y - 1))]
  have hcont : ContinuousOn F1 (Icc 1 x) := by
    refine (continuousOn_U_Ici.mono (fun y hy ↦ show (0 : ℝ) ≤ y by linarith [hy.1])).sub ?_
    refine (intervalIntegral.continuous_primitive
      (fun a b ↦ intervalIntegrable_U a b) 0).continuousOn.sub ?_
    exact ((intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_U a b) 0).comp
      (continuous_id.sub continuous_const)).continuousOn
  have hderiv : ∀ y ∈ Ioo 1 x, y ≠ 1 → y ≠ 1 → HasDerivAt F1 0 y := by
    intro y hy _ _
    have hy1 : 1 < y := hy.1
    have hU : HasDerivAt U (U y - U (y - 1)) y := hasDerivAt_U (by linarith) (ne_of_gt hy1)
    have hI1 : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, U u) (U y) y :=
      intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_U 0 y)
        measurable_U.stronglyMeasurable.stronglyMeasurableAtFilter
        (continuousAt_U (by linarith))
    have hI2 : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..(t - 1), U u) (U (y - 1)) y := by
      have hbase : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, U u) (U (y - 1)) (y - 1) :=
        intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_U 0 (y - 1))
          measurable_U.stronglyMeasurable.stronglyMeasurableAtFilter
          (continuousAt_U (by linarith))
      simpa [Function.comp_def] using hbase.comp y ((hasDerivAt_id y).sub_const 1)
    have htot := hU.fun_sub (hI1.fun_sub hI2)
    refine htot.congr_deriv ?_
    ring
  have hconst := eq_of_hasDerivAt_zero_except₂ hx hcont hderiv
  rw [← hF1_eq x, hconst, hF1_eq 1]
  have hInt : ∫ u in ((1 : ℝ) - 1)..1, U u = Real.exp 1 - 1 := by
    have hsub : (1 : ℝ) - 1 = 0 := by norm_num
    rw [hsub]
    have hcongr : ∫ u in (0 : ℝ)..1, U u = ∫ u in (0 : ℝ)..1, Real.exp u :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le (by norm_num)] at hu
        exact U_of_mem_Icc_zero_one hu.1 hu.2
    rw [hcongr, integral_exp, Real.exp_zero]
  rw [U_one, hInt]
  ring

/-- **Lemma 2(1b).** For all `x ≥ 1`, `∫_0^1 t * U(x - 1 + t) dt = x`. -/
theorem renewal_F2 {x : ℝ} (hx : 1 ≤ x) : ∫ t in (0 : ℝ)..1, t * U (x - 1 + t) = x := by
  have hint_idU : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ u * U u) volume a b := by
    intro a b
    exact (intervalIntegrable_U a b).continuousOn_mul continuousOn_id
  let H1 : ℝ → ℝ := fun y ↦ ∫ u in (0 : ℝ)..y, U u
  let H2 : ℝ → ℝ := fun y ↦ ∫ u in (0 : ℝ)..y, u * U u
  let F2 : ℝ → ℝ := fun y ↦ (H2 y - H2 (y - 1)) - (y - 1) * (H1 y - H1 (y - 1))
  have hF2_eq : ∀ y : ℝ, F2 y = ∫ t in (0 : ℝ)..1, t * U (y - 1 + t) := by
    intro y
    have h1 : H1 y - H1 (y - 1) = ∫ u in (y - 1)..y, U u :=
      intervalIntegral.integral_interval_sub_left (intervalIntegrable_U 0 y)
        (intervalIntegrable_U 0 (y - 1))
    have h2 : H2 y - H2 (y - 1) = ∫ u in (y - 1)..y, u * U u :=
      intervalIntegral.integral_interval_sub_left (hint_idU 0 y) (hint_idU 0 (y - 1))
    have hlin : (∫ u in (y - 1)..y, u * U u) - (y - 1) * (∫ u in (y - 1)..y, U u) =
        ∫ u in (y - 1)..y, (u - (y - 1)) * U u := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hint_idU (y - 1) y)
          ((intervalIntegrable_U (y - 1) y).const_mul (y - 1))]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    have hcomp : ∫ t in (0 : ℝ)..1, t * U (y - 1 + t) =
        ∫ u in (y - 1)..y, (u - (y - 1)) * U u := by
      have hc := intervalIntegral.integral_comp_add_left
        (fun u ↦ (u - (y - 1)) * U u) (y - 1) (a := (0 : ℝ)) (b := 1)
      have h0 : y - 1 + 0 = y - 1 := by ring
      have h1' : y - 1 + 1 = y := by ring
      rw [h0, h1'] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [show F2 y = (H2 y - H2 (y - 1)) - (y - 1) * (H1 y - H1 (y - 1)) from rfl, h1, h2, hlin,
      hcomp]
  have hcont_H1 : Continuous H1 :=
    intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_U a b) 0
  have hcont_H2 : Continuous H2 :=
    intervalIntegral.continuous_primitive hint_idU 0
  have hcont : ContinuousOn (fun y ↦ F2 y - y) (Icc 1 x) := by
    have : Continuous (fun y ↦ F2 y - y) :=
      (((hcont_H2.sub (hcont_H2.comp (continuous_id.sub continuous_const))).sub
        ((continuous_id.sub continuous_const).mul
          (hcont_H1.sub (hcont_H1.comp (continuous_id.sub continuous_const))))).sub
        continuous_id)
    exact this.continuousOn
  have hderiv : ∀ y ∈ Ioo 1 x, y ≠ 1 → y ≠ 1 → HasDerivAt (fun y ↦ F2 y - y) 0 y := by
    intro y hy _ _
    have hy1 : 1 < y := hy.1
    have hH1_y : HasDerivAt H1 (U y) y :=
      intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_U 0 y)
        measurable_U.stronglyMeasurable.stronglyMeasurableAtFilter
        (continuousAt_U (by linarith))
    have hH1_y1 : HasDerivAt (fun t ↦ H1 (t - 1)) (U (y - 1)) y := by
      have hb : HasDerivAt H1 (U (y - 1)) (y - 1) :=
        intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_U 0 (y - 1))
          measurable_U.stronglyMeasurable.stronglyMeasurableAtFilter
          (continuousAt_U (by linarith))
      simpa [Function.comp_def] using hb.comp y ((hasDerivAt_id y).sub_const 1)
    have hmeas2 : StronglyMeasurable (fun u ↦ u * U u) :=
      (measurable_id.mul measurable_U).stronglyMeasurable
    have hH2_y : HasDerivAt H2 (y * U y) y :=
      intervalIntegral.integral_hasDerivAt_right (hint_idU 0 y)
        hmeas2.stronglyMeasurableAtFilter
        (continuousAt_id.mul (continuousAt_U (by linarith)))
    have hH2_y1 : HasDerivAt (fun t ↦ H2 (t - 1)) ((y - 1) * U (y - 1)) y := by
      have hb : HasDerivAt H2 ((y - 1) * U (y - 1)) (y - 1) :=
        intervalIntegral.integral_hasDerivAt_right (hint_idU 0 (y - 1))
          hmeas2.stronglyMeasurableAtFilter
          (continuousAt_id.mul (continuousAt_U (by linarith)))
      simpa [Function.comp_def] using hb.comp y ((hasDerivAt_id y).sub_const 1)
    have hF2d := ((hH2_y.fun_sub hH2_y1).fun_sub
      (((hasDerivAt_id y).sub_const 1).fun_mul (hH1_y.fun_sub hH1_y1))).fun_sub (hasDerivAt_id y)
    refine hF2d.congr_deriv ?_
    have hdiff : H1 y - H1 (y - 1) = ∫ u in (y - 1)..y, U u :=
      intervalIntegral.integral_interval_sub_left (intervalIntegrable_U 0 y)
        (intervalIntegrable_U 0 (y - 1))
    have hF1 := renewal_F1 (le_of_lt hy1)
    simp only [id_eq]
    rw [hdiff]
    linarith
  have hconst := eq_of_hasDerivAt_zero_except₂ hx hcont hderiv
  have hF2_1 : F2 1 = 1 := by
    rw [hF2_eq 1]
    have hcongr : ∫ t in (0 : ℝ)..1, t * U (1 - 1 + t) = ∫ t in (0 : ℝ)..1, t * Real.exp t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht
        have harg : (1 : ℝ) - 1 + t = t := by ring
        rw [harg, U_of_mem_Icc_zero_one ht.1 ht.2]
    rw [hcongr]
    have hftc : ∫ t in (0 : ℝ)..1, t * Real.exp t =
        ((1 : ℝ) - 1) * Real.exp 1 - ((0 : ℝ) - 1) * Real.exp 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ (t - 1) * Real.exp t) (fun t _ ↦ ?_) ?_
      · have hd := ((hasDerivAt_id t).sub_const 1).fun_mul (Real.hasDerivAt_exp t)
        refine hd.congr_deriv ?_
        simp only [id_eq]
        ring
      · exact (by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp t).intervalIntegrable 0 1
    rw [hftc, Real.exp_zero]
    ring
  rw [← hF2_eq x]
  linarith

/-- Integration-by-parts identity `∫_0^1 t * U'(x - 1 + t) dt = 1` for all `x ≥ 1`. -/
theorem integral_mul_U'_eq_one {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (0 : ℝ)..1, t * U' (x - 1 + t) = 1 := by
  have hint_prod : IntervalIntegrable (fun u ↦ (u - (x - 1)) * U' u) volume (x - 1) x :=
    (intervalIntegrable_U' (x - 1) x).continuousOn_mul
      (continuous_id.sub continuous_const).continuousOn
  have hftc : ∫ u in (x - 1)..x, (U u + (u - (x - 1)) * U' u) =
      (x - (x - 1)) * U x - ((x - 1) - (x - 1)) * U (x - 1) := by
    refine integral_eq_sub_of_hasDerivAt_except (f := fun u ↦ (u - (x - 1)) * U u) (c := 1)
      (by linarith) ?_ ?_ ((intervalIntegrable_U (x - 1) x).add hint_prod)
    · exact (continuous_id.sub continuous_const).continuousOn.mul
        (continuousOn_U_Ici.mono (fun u hu ↦ show (0 : ℝ) ≤ u by linarith [hu.1]))
    · intro u hu hu1
      have hd := ((hasDerivAt_id u).sub_const (x - 1)).fun_mul
        (hasDerivAt_U (by linarith [hu.1]) hu1)
      refine hd.congr_deriv ?_
      simp only [id_eq]
      ring
  rw [intervalIntegral.integral_add (intervalIntegrable_U (x - 1) x) hint_prod] at hftc
  have hF1 := renewal_F1 hx
  have hcomp : ∫ t in (0 : ℝ)..1, t * U' (x - 1 + t) =
      ∫ u in (x - 1)..x, (u - (x - 1)) * U' u := by
    have hc := intervalIntegral.integral_comp_add_left
      (fun u ↦ (u - (x - 1)) * U' u) (x - 1) (a := (0 : ℝ)) (b := 1)
    have h0 : x - 1 + 0 = x - 1 := by ring
    have h1 : x - 1 + 1 = x := by ring
    rw [h0, h1] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hcomp]
  linarith

/-- Self-reproducing integral identity for `v(x) = U'(x) - 2` when `x ≥ 1`. -/
theorem U'_sub_two_eq_integral {x : ℝ} (hx : 1 ≤ x) :
    U' x - 2 = ∫ t in (0 : ℝ)..1, (1 - 2 * t) * (U' (x - 1 + t) - 2) := by
  have hint_shift : IntervalIntegrable (fun t ↦ U' (x - 1 + t)) volume 0 1 := by
    have h := (intervalIntegrable_U' (x - 1 + 0) (x - 1 + 1)).comp_add_left (x - 1)
    simpa using h
  have havg : ∫ t in (0 : ℝ)..1, U' (x - 1 + t) = U' x := by
    have hc := intervalIntegral.integral_comp_add_left U' (x - 1) (a := (0 : ℝ)) (b := 1)
    have h0 : x - 1 + 0 = x - 1 := by ring
    have h1 : x - 1 + 1 = x := by ring
    rw [h0, h1] at hc
    rw [hc, integral_U'_eq_sub (by linarith) (by linarith), U']
  have hmom := integral_mul_U'_eq_one hx
  have h_one : ∫ _t in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  have h_t : ∫ t in (0 : ℝ)..1, (t : ℝ) = 1 / 2 := by
    rw [integral_id]
    norm_num
  have h_congr : ∫ t in (0 : ℝ)..1, (1 - 2 * t) * (U' (x - 1 + t) - 2) =
      ∫ t in (0 : ℝ)..1, (U' (x - 1 + t) - 2 * (t * U' (x - 1 + t)) - 2 * (1 : ℝ) + 4 * t) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h_congr]
  have hint_tU : IntervalIntegrable (fun t ↦ t * U' (x - 1 + t)) volume 0 1 :=
    hint_shift.continuousOn_mul continuousOn_id
  have hint_4t : IntervalIntegrable (fun t : ℝ ↦ 4 * t) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ 4 * t).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add
      (((hint_shift.sub (hint_tU.const_mul 2)).sub intervalIntegrable_const)) hint_4t,
    intervalIntegral.integral_sub
      (hint_shift.sub (hint_tU.const_mul 2)) intervalIntegrable_const,
    intervalIntegral.integral_sub hint_shift (hint_tU.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    havg, hmom, h_one, h_t]
  ring

theorem integral_abs_one_sub_two_mul :
    ∫ t in (0 : ℝ)..1, |1 - 2 * t| = 1 / 2 := by
  have hcont : Continuous (fun t : ℝ ↦ |1 - 2 * t|) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
    (hcont.intervalIntegrable (μ := volume) 0 (1 / 2))
    (hcont.intervalIntegrable (μ := volume) (1 / 2) 1)
  rw [← hsplit]
  have h1 : ∫ t in (0 : ℝ)..(1 / 2), |1 - 2 * t| = ∫ t in (0 : ℝ)..(1 / 2), (1 - 2 * t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      exact abs_of_nonneg (by linarith [ht.2])
  have h2 : ∫ t in (1 / 2 : ℝ)..1, |1 - 2 * t| = ∫ t in (1 / 2 : ℝ)..1, (2 * t - 1) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      rw [abs_of_nonpos (by linarith [ht.1])]
      ring
  rw [h1, h2]
  have hv1 : ∫ t in (0 : ℝ)..(1 / 2), (1 - 2 * t) = 1 / 4 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ ↦ 2 * t).intervalIntegrable 0 (1 / 2)),
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hv2 : ∫ t in (1 / 2 : ℝ)..1, (2 * t - 1) = 1 / 4 := by
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦ 2 * t).intervalIntegrable (1 / 2) 1)
      intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
  rw [hv1, hv2]
  norm_num

/-- **Lemma 2(2a).** On each unit interval `[n, n + 1]`, `|U'(x) - 2| ≤ 2^(-n)`. -/
theorem abs_U'_sub_two_le_zpow :
    ∀ (n : ℕ) (x : ℝ), (n : ℝ) ≤ x → x ≤ (n : ℝ) + 1 → |U' x - 2| ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  intro n
  induction n with
  | zero =>
    intro x hx0 hx1
    simp only [Nat.cast_zero, zero_add, neg_zero, zpow_zero] at hx0 hx1 ⊢
    have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he_gt2 : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · rw [U', U_one, sub_self, U_zero]
      rw [abs_le]
      constructor <;> linarith
    · rw [U'_of_mem_Ico_zero_one hx0 hlt]
      have hge1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
      have hlt3 : Real.exp x < 3 := lt_trans (Real.exp_lt_exp.mpr hlt) he_lt
      rw [abs_le]
      constructor <;> linarith
  | succ n ih =>
    have hcomp : IsCompact (Icc ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1)) := isCompact_Icc
    have hne : (Icc ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1)).Nonempty :=
      nonempty_Icc.mpr (by linarith)
    have hcont : ContinuousOn (fun y ↦ |U' y - 2|)
        (Icc ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1)) := by
      refine ((continuousOn_U'_Ici.mono (fun y hy ↦ ?_)).sub continuousOn_const).abs
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact le_trans h1 hy.1
    obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hcomp.exists_isMaxOn hne hcont
    set M := |U' x₀ - 2|
    have hx₀_ge1 : 1 ≤ x₀ := by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact le_trans h1 hx₀_mem.1
    have hB_bound : ∀ t ∈ Icc (0 : ℝ) 1,
        |U' (x₀ - 1 + t) - 2| ≤ max ((2 : ℝ) ^ (-(n : ℤ))) M := by
      intro t ht
      have hu_lo : (n : ℝ) ≤ x₀ - 1 + t := by
        have h1 := hx₀_mem.1
        push_cast at h1
        linarith [ht.1]
      have hu_hi : x₀ - 1 + t ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
        have h2 := hx₀_mem.2
        linarith [ht.2]
      by_cases hle : x₀ - 1 + t ≤ (n : ℝ) + 1
      · exact le_trans (ih (x₀ - 1 + t) hu_lo hle) (le_max_left _ _)
      · push Not at hle
        have hmem : x₀ - 1 + t ∈ Icc ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1) := by
          refine ⟨?_, hu_hi⟩
          push_cast
          linarith
        exact le_trans (hx₀_max hmem) (le_max_right _ _)
    have hint_f : IntervalIntegrable
        (fun t ↦ (1 - 2 * t) * (U' (x₀ - 1 + t) - 2)) volume 0 1 := by
      have h1 : IntervalIntegrable (fun t ↦ U' (x₀ - 1 + t)) volume 0 1 := by
        have h := (intervalIntegrable_U' (x₀ - 1 + 0) (x₀ - 1 + 1)).comp_add_left (x₀ - 1)
        simpa using h
      exact (h1.sub intervalIntegrable_const).continuousOn_mul
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
    have hint_g : IntervalIntegrable
        (fun t ↦ |1 - 2 * t| * max ((2 : ℝ) ^ (-(n : ℤ))) M) volume 0 1 :=
      (Continuous.mul (by fun_prop) continuous_const).intervalIntegrable 0 1
    have hM_le : M ≤ (1 / 2) * max ((2 : ℝ) ^ (-(n : ℤ))) M := by
      calc M = |∫ t in (0 : ℝ)..1, (1 - 2 * t) * (U' (x₀ - 1 + t) - 2)| := by
            rw [← U'_sub_two_eq_integral hx₀_ge1]
        _ ≤ ∫ t in (0 : ℝ)..1, |(1 - 2 * t) * (U' (x₀ - 1 + t) - 2)| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ t in (0 : ℝ)..1, |1 - 2 * t| * max ((2 : ℝ) ^ (-(n : ℤ))) M := by
            refine intervalIntegral.integral_mono_on (by norm_num) hint_f.abs hint_g fun t ht ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hB_bound t ht) (abs_nonneg _)
        _ = (∫ t in (0 : ℝ)..1, |1 - 2 * t|) * max ((2 : ℝ) ^ (-(n : ℤ))) M :=
            intervalIntegral.integral_mul_const _ _
        _ = (1 / 2) * max ((2 : ℝ) ^ (-(n : ℤ))) M := by
            rw [integral_abs_one_sub_two_mul]
    have hM_final : M ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
      have hpow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (1 / 2) * (2 : ℝ) ^ (-(n : ℤ)) := by
        have : (-((n + 1 : ℕ) : ℤ)) = -1 + (-(n : ℤ)) := by omega
        rw [this, zpow_add₀ (by norm_num)]
        norm_num
      rw [hpow]
      rcases le_total M ((2 : ℝ) ^ (-(n : ℤ))) with hle | hge
      · rw [max_eq_left hle] at hM_le
        exact hM_le
      · rw [max_eq_right hge] at hM_le
        have hM0 : M ≤ 0 := by linarith
        have hpos : (0 : ℝ) ≤ (1 / 2) * (2 : ℝ) ^ (-(n : ℤ)) := by positivity
        linarith
    intro x hx1 hx2
    exact le_trans (hx₀_max ⟨hx1, hx2⟩) hM_final

/-- **Lemma 2(2b).** For all `x ≥ 0`, `|U'(x) - 2| ≤ 2 * 2^(-x)`. -/
theorem abs_U'_sub_two_le {x : ℝ} (hx : 0 ≤ x) : |U' x - 2| ≤ 2 * (2 : ℝ) ^ (-x) := by
  let n := Nat.floor x
  have h1 : (n : ℝ) ≤ x := Nat.floor_le hx
  have h2 : x ≤ (n : ℝ) + 1 := le_of_lt (Nat.lt_floor_add_one x)
  have hbound := abs_U'_sub_two_le_zpow n x h1 h2
  refine le_trans hbound ?_
  have hrz : (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_intCast]
    simp
  rw [hrz]
  have hmul : 2 * (2 : ℝ) ^ (-x) = (2 : ℝ) ^ (1 - x) := by
    calc (2 : ℝ) * (2 : ℝ) ^ (-x)
        = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-x) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + (-x)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (-x)).symm
      _ = (2 : ℝ) ^ (1 - x) := by ring_nf
  rw [hmul]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- `U'(x) > 0` for all `x ≥ 0`. -/
theorem U'_pos {x : ℝ} (hx : 0 ≤ x) : 0 < U' x := by
  by_cases h1 : x < 1
  · rw [U'_of_mem_Ico_zero_one hx h1]
    exact Real.exp_pos x
  · push Not at h1
    by_cases h2 : x ≤ 2
    · rw [U', U_of_mem_Icc_one_two h1 h2, U_of_mem_Icc_zero_one (by linarith) (by linarith)]
      have hfactor : Real.exp x - (x - 1) * Real.exp (x - 1) - Real.exp (x - 1) =
          (Real.exp 1 - x) * Real.exp (x - 1) := by
        have hexp : Real.exp x = Real.exp 1 * Real.exp (x - 1) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      rw [hfactor]
      have he_gt2 : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      exact mul_pos (by linarith) (Real.exp_pos _)
    · push Not at h2
      have hbound := abs_U'_sub_two_le_zpow (Nat.floor x) x (Nat.floor_le hx)
        (le_of_lt (Nat.lt_floor_add_one x))
      have hfl : 2 ≤ Nat.floor x := (Nat.le_floor_iff hx).mpr (by exact_mod_cast le_of_lt h2)
      have hpow : (2 : ℝ) ^ (-(Nat.floor x : ℤ)) ≤ (2 : ℝ) ^ (-(2 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hq : (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
      rw [hq] at hpow
      have habs : |U' x - 2| ≤ 1 / 4 := le_trans hbound hpow
      linarith [(abs_le.mp habs).1]

/-- `U` is monotone increasing on all of `ℝ`. -/
theorem monotone_U : Monotone U := by
  intro a b hab
  by_cases ha : a < 0
  · rw [U_of_neg ha]
    by_cases hb : b < 0
    · rw [U_of_neg hb]
    · push Not at hb
      have hint : 0 ≤ ∫ t in (0 : ℝ)..b, U' t :=
        intervalIntegral.integral_nonneg hb (fun t ht ↦ le_of_lt (U'_pos ht.1))
      rw [integral_U'_eq_sub le_rfl hb, U_zero] at hint
      linarith
  · push Not at ha
    have hint : 0 ≤ ∫ t in a..b, U' t :=
      intervalIntegral.integral_nonneg hab (fun t ht ↦ le_of_lt (U'_pos (le_trans ha ht.1)))
    rw [integral_U'_eq_sub ha hab] at hint
    linarith

theorem U_nonneg (x : ℝ) : 0 ≤ U x := by
  by_cases hx : x < 0
  · rw [U_of_neg hx]
  · push Not at hx
    have h := monotone_U hx
    rw [U_zero] at h
    linarith

/-- Elementary numerical bound `2 / log 2 < 3`, from `e < 2.8` giving `e^2 < 8 = 2^3`. -/
theorem two_div_log_two_lt_three : 2 / Real.log 2 < 3 := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog_pos]
  have he : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 < 8 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]
  have h8 : (8 : ℝ) = Real.exp (3 * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [h8, Real.exp_lt_exp] at he2
  exact he2

/-- Difference bound for `E(x) = U(x) - 2x`. -/
theorem abs_E_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |(U y - 2 * y) - (U x - 2 * x)| ≤ (2 / Real.log 2) * (2 : ℝ) ^ (-x) := by
  have hdiff : (U y - 2 * y) - (U x - 2 * x) = ∫ u in x..y, (U' u - 2) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_U' x y) intervalIntegrable_const,
      integral_U'_eq_sub hx hxy]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hdiff]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrpow_eq : ∀ u : ℝ, (2 : ℝ) ^ (-u) = Real.exp (-(Real.log 2 * u)) := fun u ↦ by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hint_exp : ∫ u in x..y, 2 * (2 : ℝ) ^ (-u) =
      (2 / Real.log 2) * ((2 : ℝ) ^ (-x) - (2 : ℝ) ^ (-y)) := by
    have hcongr : ∫ u in x..y, 2 * (2 : ℝ) ^ (-u) =
        ∫ u in x..y, 2 * Real.exp (-(Real.log 2 * u)) :=
      intervalIntegral.integral_congr fun u _ ↦ by rw [hrpow_eq]
    rw [hcongr]
    have hftc : ∫ u in x..y, 2 * Real.exp (-(Real.log 2 * u)) =
        (-(2 / Real.log 2) * Real.exp (-(Real.log 2 * y))) -
        (-(2 / Real.log 2) * Real.exp (-(Real.log 2 * x))) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ -(2 / Real.log 2) * Real.exp (-(Real.log 2 * u))) (fun u _ ↦ ?_) ?_
      · have hlin : HasDerivAt (fun t : ℝ ↦ -(Real.log 2 * t)) (-Real.log 2) u := by
          simpa using ((hasDerivAt_id u).const_mul (Real.log 2)).fun_neg
        have hd := hlin.exp.const_mul (-(2 / Real.log 2))
        refine hd.congr_deriv ?_
        field_simp [ne_of_gt hlog_pos]
      · exact (by fun_prop : Continuous fun u : ℝ ↦ 2 * Real.exp (-(Real.log 2 * u))).intervalIntegrable x y
    rw [hftc, ← hrpow_eq y, ← hrpow_eq x]
    ring
  have h1 : |∫ u in x..y, (U' u - 2)| ≤ ∫ u in x..y, |U' u - 2| :=
    intervalIntegral.abs_integral_le_integral_abs hxy
  have h2 : ∫ u in x..y, |U' u - 2| ≤ ∫ u in x..y, 2 * (2 : ℝ) ^ (-u) := by
    refine intervalIntegral.integral_mono_on hxy
      ((intervalIntegrable_U' x y).sub intervalIntegrable_const).abs
      ((Continuous.const_mul (by fun_prop (disch := norm_num)) 2).intervalIntegrable x y) fun u hu ↦ ?_
    exact abs_U'_sub_two_le (le_trans hx hu.1)
  have h3 : (2 / Real.log 2) * ((2 : ℝ) ^ (-x) - (2 : ℝ) ^ (-y)) ≤
      (2 / Real.log 2) * (2 : ℝ) ^ (-x) := by
    have hpy : (0 : ℝ) < (2 : ℝ) ^ (-y) := Real.rpow_pos_of_pos (by norm_num) (-y)
    have hcoeff : 0 < 2 / Real.log 2 := div_pos (by norm_num) hlog_pos
    nlinarith
  linarith

/-- **Lemma 2(3).** For all `x ≥ 0`, `|U(x) - (2x + 2/3)| ≤ 3 * 2^(-x)`. -/
theorem abs_U_sub_linear_le {x : ℝ} (hx : 0 ≤ x) :
    |U x - (2 * x + 2 / 3)| ≤ 3 * (2 : ℝ) ^ (-x) := by
  have hlog_lt := two_div_log_two_lt_three
  have hgap : 0 < (3 - 2 / Real.log 2) * (2 : ℝ) ^ (-x) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) (-x))
  have hEy : ∀ y : ℝ, 1 ≤ y → |(U y - 2 * y) - 2 / 3| ≤ 6 * (2 : ℝ) ^ (-y) := by
    intro y hy
    have hF2 := renewal_F2 hy
    have h_ident : ((U y - 2 * y) - 2 / 3) / 2 =
        ∫ t in (0 : ℝ)..1, t * ((U y - 2 * y) - (U (y - 1 + t) - 2 * (y - 1 + t))) := by
      have hint_shift : IntervalIntegrable (fun t ↦ U (y - 1 + t)) volume 0 1 := by
        have h := (intervalIntegrable_U (y - 1 + 0) (y - 1 + 1)).comp_add_left (y - 1)
        simpa using h
      have hint_tU : IntervalIntegrable (fun t ↦ t * U (y - 1 + t)) volume 0 1 :=
        hint_shift.continuousOn_mul continuousOn_id
      have h_t : ∫ t in (0 : ℝ)..1, (t : ℝ) = 1 / 2 := by
        rw [integral_id]
        norm_num
      have h_t2 : ∫ t in (0 : ℝ)..1, (t : ℝ) ^ 2 = 1 / 3 := by
        rw [integral_pow]
        norm_num
      have h_split :
          (∫ t in (0 : ℝ)..1, t * ((U y - 2 * y) - (U (y - 1 + t) - 2 * (y - 1 + t)))) =
          ∫ t in (0 : ℝ)..1, (((U y - 2) * t + 2 * t ^ 2) - t * U (y - 1 + t)) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      have hint_lin : IntervalIntegrable (fun t : ℝ ↦ (U y - 2) * t) volume 0 1 :=
        (by fun_prop : Continuous fun t : ℝ ↦ (U y - 2) * t).intervalIntegrable 0 1
      have hint_quad : IntervalIntegrable (fun t : ℝ ↦ 2 * t ^ 2) volume 0 1 :=
        (by fun_prop : Continuous fun t : ℝ ↦ 2 * t ^ 2).intervalIntegrable 0 1
      rw [h_split,
        intervalIntegral.integral_sub (hint_lin.add hint_quad) hint_tU,
        intervalIntegral.integral_add hint_lin hint_quad,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        h_t, h_t2, hF2]
      ring
    have hint_diff : IntervalIntegrable
        (fun t ↦ t * ((U y - 2 * y) - (U (y - 1 + t) - 2 * (y - 1 + t)))) volume 0 1 := by
      have h1 : IntervalIntegrable (fun t ↦ U (y - 1 + t)) volume 0 1 := by
        have h := (intervalIntegrable_U (y - 1 + 0) (y - 1 + 1)).comp_add_left (y - 1)
        simpa using h
      have hpoly : IntervalIntegrable (fun t : ℝ ↦ (U y - 2 * y) + 2 * (y - 1 + t)) volume 0 1 :=
        (by fun_prop : Continuous fun t : ℝ ↦ (U y - 2 * y) + 2 * (y - 1 + t)).intervalIntegrable 0 1
      have hsub : IntervalIntegrable
          (fun t ↦ (U y - 2 * y) - (U (y - 1 + t) - 2 * (y - 1 + t))) volume 0 1 := by
        convert hpoly.sub h1 using 1
        ext t
        ring
      exact hsub.continuousOn_mul continuousOn_id
    have hbound_int : |∫ t in (0 : ℝ)..1,
        t * ((U y - 2 * y) - (U (y - 1 + t) - 2 * (y - 1 + t)))| ≤ 3 * (2 : ℝ) ^ (-y) := by
      calc |∫ t in (0 : ℝ)..1, t * ((U y - 2 * y) - (U (y - 1 + t) - 2 * (y - 1 + t)))|
          ≤ ∫ t in (0 : ℝ)..1, |t * ((U y - 2 * y) - (U (y - 1 + t) - 2 * (y - 1 + t)))| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ t in (0 : ℝ)..1, t * (6 * (2 : ℝ) ^ (-y)) := by
            refine intervalIntegral.integral_mono_on (by norm_num) hint_diff.abs
              ((continuous_id.mul continuous_const).intervalIntegrable 0 1) fun t ht ↦ ?_
            rw [abs_mul, abs_of_nonneg ht.1]
            refine mul_le_mul_of_nonneg_left ?_ ht.1
            have hE := abs_E_sub_le (x := y - 1 + t) (y := y) (by linarith [ht.1]) (by linarith [ht.2])
            have hpow : (2 : ℝ) ^ (-(y - 1 + t)) ≤ 2 * (2 : ℝ) ^ (-y) := by
              have hmul : 2 * (2 : ℝ) ^ (-y) = (2 : ℝ) ^ (1 - y) := by
                calc (2 : ℝ) * (2 : ℝ) ^ (-y)
                    = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-y) := by rw [Real.rpow_one]
                  _ = (2 : ℝ) ^ (1 + (-y)) :=
                      (Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (-y)).symm
                  _ = (2 : ℝ) ^ (1 - y) := by ring_nf
              rw [hmul]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [ht.1])
            have hpos_pow : 0 ≤ (2 : ℝ) ^ (-(y - 1 + t)) :=
              le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
            nlinarith
        _ = (∫ t in (0 : ℝ)..1, (t : ℝ)) * (6 * (2 : ℝ) ^ (-y)) :=
            intervalIntegral.integral_mul_const _ _
        _ = 3 * (2 : ℝ) ^ (-y) := by
            rw [integral_id]
            norm_num
            ring
    rw [← h_ident, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbound_int
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hgap (by norm_num : (0 : ℝ) < 6))
    (show (1 / 2 : ℝ) < 1 by norm_num)
  let y : ℝ := max x 1 + n
  have hxy : x ≤ y := by
    have : x ≤ max x 1 := le_max_left x 1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hy1 : 1 ≤ y := by
    have : 1 ≤ max x 1 := le_max_right x 1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h2y : (2 : ℝ) ^ (-y) ≤ (1 / 2 : ℝ) ^ n := by
    have hpow : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hpow]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : 0 ≤ max x 1 := le_trans (by norm_num) (le_max_right x 1)
    linarith
  have h6 : 6 * (2 : ℝ) ^ (-y) ≤ (3 - 2 / Real.log 2) * (2 : ℝ) ^ (-x) := by
    have h6' : 6 * (1 / 2 : ℝ) ^ n < (3 - 2 / Real.log 2) * (2 : ℝ) ^ (-x) := by
      rwa [lt_div_iff₀ (by norm_num : (0 : ℝ) < 6), mul_comm] at hn
    linarith
  have htri : |U x - (2 * x + 2 / 3)| ≤
      |(U y - 2 * y) - (U x - 2 * x)| + |(U y - 2 * y) - 2 / 3| := by
    have heq : U x - (2 * x + 2 / 3) =
        -((U y - 2 * y) - (U x - 2 * x)) + ((U y - 2 * y) - 2 / 3) := by ring
    rw [heq]
    calc |-((U y - 2 * y) - (U x - 2 * x)) + ((U y - 2 * y) - 2 / 3)|
        ≤ |-((U y - 2 * y) - (U x - 2 * x))| + |(U y - 2 * y) - 2 / 3| := abs_add_le _ _
      _ = |(U y - 2 * y) - (U x - 2 * x)| + |(U y - 2 * y) - 2 / 3| := by rw [abs_neg]
  have h1 := abs_E_sub_le hx hxy
  have h2 := hEy y hy1
  linarith

end SidonUpperBound
end

/-! ## Kernel (adapted from SidonUpperBound) -/

section
/-!
# Symmetric Boxcar Kernel, Boundary Weight $\psi_r$, and Energy Bounds

This file establishes Lemmas 3 and 4 of the proof:
- Definition of the symmetric boxcar kernel $f_r(t) = \mathbf{1}_{[(1-r)/2, (1+r)/2]}(t)$
  and boundary weight $\psi_r(u) = \frac{1}{2}(U(u - (1-r)/2) - U(u - (1+r)/2))$.
- **Lemma 3**: $\Phi(s) = \int_0^1 4r \left(\int_0^1 \psi_r(s + t) f_r(t)\,dt\right) dr = 1$
  for all $s \ge 0$.
- **Lemma 4**: $2 \int_0^1 4r \left(\int_0^R \psi_r(u)^2\,du\right) dr - (2R - 1)
  \le \frac{2}{3} + 61 \cdot 2^{-R}$ for all $R \ge 4$.
- Global decay bound $|\psi_r(u) - r| \le 6 \cdot 2^{-u}$ for all $r \in [0, 1]$ and $u \ge 0$.
-/


open MeasureTheory Set Filter
open scoped Topology

namespace SidonUpperBound

/-! ### Reusable integration helpers -/

/-- Any measurable function bounded on `uIcc a b` is interval-integrable on `a..b`. -/
theorem intervalIntegrable_of_measurable_bounded {g : ℝ → ℝ} {a b C : ℝ}
    (hm : Measurable g) (hb : ∀ x ∈ uIcc a b, |g x| ≤ C) :
    IntervalIntegrable g volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  have hmem : x ∈ uIcc a b := uIoc_subset_uIcc hx
  have h1 : |g x| ≤ C := hb x hmem
  have hC : 0 ≤ C := le_trans (abs_nonneg _) h1
  simpa [Real.norm_eq_abs, abs_of_nonneg hC] using h1

/-- Fubini swap for an iterated interval integral of a function continuous on `[a, b] × [c, d]`. -/
theorem intervalIntegral_swap_continuousOn {a b c d : ℝ} {g : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, g x y) = ∫ y in c..d, ∫ x in a..b, g x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
    have hint_cc : IntegrableOn (Function.uncurry g) (Icc a b ×ˢ Icc c d)
        (volume.prod volume) :=
      hg.integrableOn_compact hcomp
    exact hint_cc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

/-! ### Definitions of $f_r$, $\psi_r$, $\delta_r$, and $\Phi$ -/

/-- The symmetric boxcar kernel `f_r(t) = 1_{[(1-r)/2, (1+r)/2]}(t)`. -/
noncomputable def f (r t : ℝ) : ℝ :=
  if (1 - r) / 2 ≤ t ∧ t ≤ (1 + r) / 2 then 1 else 0

/-- The boundary weight `ψ_r(u) = (U(u - (1 - r)/2) - U(u - (1 + r)/2)) / 2`. -/
noncomputable def psi (r u : ℝ) : ℝ :=
  (U (u - (1 - r) / 2) - U (u - (1 + r) / 2)) / 2

/-- The deviation `δ_r(u) = ψ_r(u) - r`. -/
noncomputable def delta (r u : ℝ) : ℝ := psi r u - r

/-- The boundary overlap functional `Φ(s) = ∫_0^1 4r (∫_0^1 ψ_r(s + t) f_r(t) dt) dr`. -/
noncomputable def Phi (s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, 4 * r * (∫ t in (0 : ℝ)..1, psi r (s + t) * f r t)

theorem f_symm (r t : ℝ) : f r (1 - t) = f r t := by
  simp only [f]
  congr 1
  exact propext ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

theorem f_of_mem {r t : ℝ} (h1 : (1 - r) / 2 ≤ t) (h2 : t ≤ (1 + r) / 2) : f r t = 1 := by
  simp [f, h1, h2]

theorem f_of_lt {r t : ℝ} (h : t < (1 - r) / 2) : f r t = 0 := by
  simp [f, not_le.mpr h]

theorem f_of_gt {r t : ℝ} (h : (1 + r) / 2 < t) : f r t = 0 := by
  simp [f, not_le.mpr h]

theorem measurable_f (r : ℝ) : Measurable (f r) := by
  change Measurable (fun t ↦ if (1 - r) / 2 ≤ t ∧ t ≤ (1 + r) / 2 then (1 : ℝ) else 0)
  exact measurable_const.ite measurableSet_Icc measurable_const

theorem measurable_psi (r : ℝ) : Measurable (psi r) :=
  ((measurable_U.comp (measurable_id.sub measurable_const)).sub
    (measurable_U.comp (measurable_id.sub measurable_const))).div_const 2

theorem abs_U_le_of_le {x M : ℝ} (h : x ≤ M) : |U x| ≤ U M := by
  rw [abs_of_nonneg (U_nonneg x)]
  exact monotone_U h

theorem abs_psi_le_bound {r u M : ℝ} (hu : u ≤ M) :
    |psi r u| ≤ U (M - (1 - r) / 2) + U (M - (1 + r) / 2) := by
  have h1 : |U (u - (1 - r) / 2)| ≤ U (M - (1 - r) / 2) := abs_U_le_of_le (by linarith)
  have h2 : |U (u - (1 + r) / 2)| ≤ U (M - (1 + r) / 2) := abs_U_le_of_le (by linarith)
  rw [psi, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_sub (U (u - (1 - r) / 2)) (U (u - (1 + r) / 2))
  linarith [U_nonneg (M - (1 - r) / 2), U_nonneg (M - (1 + r) / 2)]

theorem intervalIntegrable_psi (r a b : ℝ) : IntervalIntegrable (psi r) volume a b := by
  refine intervalIntegrable_of_measurable_bounded (measurable_psi r)
    (C := U (max a b - (1 - r) / 2) + U (max a b - (1 + r) / 2)) fun u hu ↦ ?_
  have hle : u ≤ max a b := (mem_uIcc.mp hu).elim (fun h ↦ le_trans h.2 (le_max_right a b))
    (fun h ↦ le_trans h.2 (le_max_left a b))
  exact abs_psi_le_bound hle

theorem intervalIntegrable_psi_sq (r a b : ℝ) :
    IntervalIntegrable (fun u ↦ psi r u ^ 2) volume a b := by
  refine intervalIntegrable_of_measurable_bounded ((measurable_psi r).pow_const 2)
    (C := (U (max a b - (1 - r) / 2) + U (max a b - (1 + r) / 2)) ^ 2) fun u hu ↦ ?_
  have hle : u ≤ max a b := (mem_uIcc.mp hu).elim (fun h ↦ le_trans h.2 (le_max_right a b))
    (fun h ↦ le_trans h.2 (le_max_left a b))
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_psi_le_bound hle) 2

theorem continuousAt_psi {r u : ℝ} (h1 : u ≠ (1 - r) / 2) (h2 : u ≠ (1 + r) / 2) :
    ContinuousAt (psi r) u := by
  unfold psi
  refine ContinuousAt.div_const ?_ 2
  refine ContinuousAt.sub ?_ ?_
  · exact (continuousAt_U (sub_ne_zero.mpr h1)).comp (f := fun x : ℝ ↦ x - (1 - r) / 2)
      (continuousAt_id.sub continuousAt_const)
  · exact (continuousAt_U (sub_ne_zero.mpr h2)).comp (f := fun x : ℝ ↦ x - (1 + r) / 2)
      (continuousAt_id.sub continuousAt_const)

/-! ### Inner integral of $\psi_r(s + t) f_r(t)$ -/

/-- Auxiliary inner integral `H(s, r) = ∫_{(1-r)/2}^{(1+r)/2} ψ_r(s + t) dt`. -/
noncomputable def H (s r : ℝ) : ℝ :=
  ∫ t in ((1 - r) / 2)..((1 + r) / 2), psi r (s + t)

theorem integral_psi_mul_f {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ) :
    ∫ t in (0 : ℝ)..1, psi r (s + t) * f r t = H s r := by
  set a : ℝ := (1 - r) / 2 with ha_def
  set b : ℝ := (1 + r) / 2 with hb_def
  have ha0 : 0 ≤ a := by linarith [ha_def]
  have hab : a ≤ b := by linarith [ha_def, hb_def]
  have hb1 : b ≤ 1 := by linarith [hb_def]
  have hint_prod : ∀ p q : ℝ, IntervalIntegrable (fun t ↦ psi r (s + t) * f r t) volume p q := by
    intro p q
    have hm : Measurable (fun t ↦ psi r (s + t) * f r t) :=
      ((measurable_psi r).comp (measurable_const.add measurable_id)).mul (measurable_f r)
    refine intervalIntegrable_of_measurable_bounded hm (C :=
        U (s + max p q - (1 - r) / 2) + U (s + max p q - (1 + r) / 2)) fun t ht ↦ ?_
    have hle : t ≤ max p q := (mem_uIcc.mp ht).elim (fun h ↦ le_trans h.2 (le_max_right p q))
      (fun h ↦ le_trans h.2 (le_max_left p q))
    have hf_le : |f r t| ≤ 1 := by
      unfold f
      split_ifs <;> norm_num
    rw [abs_mul]
    calc |psi r (s + t)| * |f r t| ≤ |psi r (s + t)| * 1 :=
          mul_le_mul_of_nonneg_left hf_le (abs_nonneg _)
      _ = |psi r (s + t)| := mul_one _
      _ ≤ _ := abs_psi_le_bound (by linarith)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint_prod 0 a) (hint_prod a 1)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint_prod a b) (hint_prod b 1)
  rw [← hsplit1, ← hsplit2]
  have hleft : ∫ t in (0 : ℝ)..a, psi r (s + t) * f r t = 0 := by
    have hne : ∀ᵐ t ∂volume, t ≠ a := by rw [ae_iff]; simp
    have hcongr : ∫ t in (0 : ℝ)..a, psi r (s + t) * f r t = ∫ _t in (0 : ℝ)..a, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with t hta ht
      rw [uIoc_of_le ha0] at ht
      rw [f_of_lt (by linarith [lt_of_le_of_ne ht.2 hta, ha_def]), mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : ∫ t in b..1, psi r (s + t) * f r t = 0 := by
    have hcongr : ∫ t in b..1, psi r (s + t) * f r t = ∫ _t in b..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [uIoc_of_le hb1] at ht
      rw [f_of_gt (by linarith [ht.1, hb_def]), mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have hmid : ∫ t in a..b, psi r (s + t) * f r t = ∫ t in a..b, psi r (s + t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    rw [f_of_mem (by linarith [ht.1, ha_def]) (by linarith [ht.2, hb_def]), mul_one]
  rw [hleft, hright, hmid, zero_add, add_zero, H]

theorem H_eq_sub_integrals (s r : ℝ) :
    H s r = ((∫ y in s..(s + r), U y) - (∫ z in (s - r)..s, U z)) / 2 := by
  unfold H psi
  rw [intervalIntegral.integral_div]
  have h1 : IntervalIntegrable (fun t ↦ U (s + t - (1 - r) / 2)) volume
      ((1 - r) / 2) ((1 + r) / 2) := by
    refine intervalIntegrable_of_measurable_bounded
      (measurable_U.comp ((measurable_const.add measurable_id).sub measurable_const))
      (C := U (s + max ((1 - r) / 2) ((1 + r) / 2) - (1 - r) / 2)) fun t ht ↦ ?_
    have hle : t ≤ max ((1 - r) / 2) ((1 + r) / 2) :=
      (mem_uIcc.mp ht).elim (fun h ↦ le_trans h.2 (le_max_right _ _))
        (fun h ↦ le_trans h.2 (le_max_left _ _))
    exact abs_U_le_of_le (by linarith)
  have h2 : IntervalIntegrable (fun t ↦ U (s + t - (1 + r) / 2)) volume
      ((1 - r) / 2) ((1 + r) / 2) := by
    refine intervalIntegrable_of_measurable_bounded
      (measurable_U.comp ((measurable_const.add measurable_id).sub measurable_const))
      (C := U (s + max ((1 - r) / 2) ((1 + r) / 2) - (1 + r) / 2)) fun t ht ↦ ?_
    have hle : t ≤ max ((1 - r) / 2) ((1 + r) / 2) :=
      (mem_uIcc.mp ht).elim (fun h ↦ le_trans h.2 (le_max_right _ _))
        (fun h ↦ le_trans h.2 (le_max_left _ _))
    exact abs_U_le_of_le (by linarith)
  rw [intervalIntegral.integral_sub h1 h2]
  have hc1 : ∫ t in ((1 - r) / 2)..((1 + r) / 2), U (s + t - (1 - r) / 2) =
      ∫ y in s..(s + r), U y := by
    have hc := intervalIntegral.integral_comp_add_left U (s - (1 - r) / 2)
      (a := (1 - r) / 2) (b := (1 + r) / 2)
    have ha : s - (1 - r) / 2 + (1 - r) / 2 = s := by ring
    have hb : s - (1 - r) / 2 + (1 + r) / 2 = s + r := by ring
    rw [ha, hb] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1
    ring
  have hc2 : ∫ t in ((1 - r) / 2)..((1 + r) / 2), U (s + t - (1 + r) / 2) =
      ∫ z in (s - r)..s, U z := by
    have hc := intervalIntegral.integral_comp_add_left U (s - (1 + r) / 2)
      (a := (1 - r) / 2) (b := (1 + r) / 2)
    have ha : s - (1 + r) / 2 + (1 - r) / 2 = s - r := by ring
    have hb : s - (1 + r) / 2 + (1 + r) / 2 = s := by ring
    rw [ha, hb] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1
    ring
  rw [hc1, hc2]

theorem continuous_H : Continuous (Function.uncurry H) := by
  let P : ℝ → ℝ := fun y ↦ ∫ u in (0 : ℝ)..y, U u
  have hP : Continuous P :=
    intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_U a b) 0
  have heq : Function.uncurry H = fun p : ℝ × ℝ ↦
      (P (p.1 + p.2) - 2 * P p.1 + P (p.1 - p.2)) / 2 := by
    ext ⟨s, r⟩
    simp only [Function.uncurry, H_eq_sub_integrals]
    have h1 : ∫ y in s..(s + r), U y = P (s + r) - P s :=
      (intervalIntegral.integral_interval_sub_left (intervalIntegrable_U 0 (s + r))
        (intervalIntegrable_U 0 s)).symm
    have h2 : ∫ z in (s - r)..s, U z = P s - P (s - r) :=
      (intervalIntegral.integral_interval_sub_left (intervalIntegrable_U 0 s)
        (intervalIntegrable_U 0 (s - r))).symm
    rw [h1, h2]
    ring
  rw [heq]
  exact (((hP.comp (continuous_fst.add continuous_snd)).sub
    (continuous_const.mul (hP.comp continuous_fst))).add
    (hP.comp (continuous_fst.sub continuous_snd))).div_const 2

/-! ### Lemma 3: Exact Boundary Constant Identity $\Phi(s) \equiv 1$ -/

/-- **Lemma 3.** For every real `s ≥ 0`, `Φ(s) = 1`. -/
theorem Phi_eq_one {s : ℝ} (hs : 0 ≤ s) : Phi s = 1 := by
  let A : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, U (s + u)
  let B : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, U (s - u)
  have hA_eq : ∀ r : ℝ, A r = ∫ y in s..(s + r), U y := fun r ↦ by
    have hc := intervalIntegral.integral_comp_add_left U s (a := (0 : ℝ)) (b := r)
    simp [A]
  have hB_eq : ∀ r : ℝ, B r = ∫ z in (s - r)..s, U z := fun r ↦ by
    have hc := intervalIntegral.integral_comp_sub_left U s (a := (0 : ℝ)) (b := r)
    simp [B]
  have hint_sadd : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ U (s + u)) volume a b := fun a b ↦ by
    have h := (intervalIntegrable_U (s + a) (s + b)).comp_add_left s
    simpa using h
  have hint_ssub : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ U (s - u)) volume a b := fun a b ↦ by
    have h := (intervalIntegrable_U (s - b) (s - a)).comp_sub_left s
    simpa using h.symm
  have hA_cont : Continuous A := intervalIntegral.continuous_primitive hint_sadd 0
  have hB_cont : Continuous B := intervalIntegral.continuous_primitive hint_ssub 0
  have hPhi_split : Phi s = (∫ r in (0 : ℝ)..1, 2 * r * A r) - ∫ r in (0 : ℝ)..1, 2 * r * B r := by
    unfold Phi
    have hcongr : ∫ r in (0 : ℝ)..1, 4 * r * (∫ t in (0 : ℝ)..1, psi r (s + t) * f r t) =
        ∫ r in (0 : ℝ)..1, (2 * r * A r - 2 * r * B r) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hr
      rw [integral_psi_mul_f hr.1 hr.2 s, H_eq_sub_integrals, ← hA_eq r, ← hB_eq r]
      ring
    rw [hcongr, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun r : ℝ ↦ 2 * r * A r).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun r : ℝ ↦ 2 * r * B r).intervalIntegrable 0 1)]
  -- Integration by parts on `A`: `∫_0^1 2r A(r) dr = ∫_0^1 (1 - r^2) U(s + r) dr`.
  have hIBP_A : ∫ r in (0 : ℝ)..1, 2 * r * A r = ∫ r in (0 : ℝ)..1, (1 - r ^ 2) * U (s + r) := by
    have hint1 : IntervalIntegrable (fun r ↦ 2 * r * A r) volume 0 1 :=
      (by fun_prop : Continuous fun r : ℝ ↦ 2 * r * A r).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun r ↦ (r ^ 2 - 1) * U (s + r)) volume 0 1 :=
      (hint_sadd 0 1).continuousOn_mul
        (by fun_prop : Continuous fun r : ℝ ↦ r ^ 2 - 1).continuousOn
    have hftc : ∫ r in (0 : ℝ)..1, (2 * r * A r + (r ^ 2 - 1) * U (s + r)) =
        ((1 : ℝ) ^ 2 - 1) * A 1 - ((0 : ℝ) ^ 2 - 1) * A 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r ↦ (r ^ 2 - 1) * A r)
        (by norm_num) ?_ ?_ (hint1.add hint2)
      · exact (by fun_prop : Continuous fun r : ℝ ↦ (r ^ 2 - 1) * A r).continuousOn
      · intro r hr
        have hAd : HasDerivAt A (U (s + r)) r := by
          refine intervalIntegral.integral_hasDerivAt_right (hint_sadd 0 r)
            (measurable_U.comp (measurable_const.add measurable_id)).stronglyMeasurable.stronglyMeasurableAtFilter
            ((continuousAt_U (by linarith [hr.1])).comp (f := fun u : ℝ ↦ s + u)
              (continuousAt_const.add continuousAt_id))
        have hd := (((hasDerivAt_id r).pow 2).sub_const 1).fun_mul hAd
        refine hd.congr_deriv ?_
        simp only [Pi.pow_apply, id_eq]
        ring
    have hA0 : A 0 = 0 := by simp [A]
    rw [hA0, intervalIntegral.integral_add hint1 hint2] at hftc
    have hneg : ∫ r in (0 : ℝ)..1, (r ^ 2 - 1) * U (s + r) =
        -(∫ r in (0 : ℝ)..1, (1 - r ^ 2) * U (s + r)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    rw [hneg] at hftc
    linarith
  -- Integration by parts on `B` (except at `r = s`): `∫_0^1 2r B(r) dr = ∫_0^1 (1 - r^2) U(s - r) dr`.
  have hIBP_B : ∫ r in (0 : ℝ)..1, 2 * r * B r =
      ∫ t in (0 : ℝ)..1, (2 * t - t ^ 2) * U (s + t - 1) := by
    have hint1 : IntervalIntegrable (fun r ↦ 2 * r * B r) volume 0 1 :=
      (by fun_prop : Continuous fun r : ℝ ↦ 2 * r * B r).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun r ↦ (r ^ 2 - 1) * U (s - r)) volume 0 1 :=
      (hint_ssub 0 1).continuousOn_mul
        (by fun_prop : Continuous fun r : ℝ ↦ r ^ 2 - 1).continuousOn
    have hftc : ∫ r in (0 : ℝ)..1, (2 * r * B r + (r ^ 2 - 1) * U (s - r)) =
        ((1 : ℝ) ^ 2 - 1) * B 1 - ((0 : ℝ) ^ 2 - 1) * B 0 := by
      refine integral_eq_sub_of_hasDerivAt_except (f := fun r ↦ (r ^ 2 - 1) * B r) (c := s)
        (by norm_num) ?_ ?_ (hint1.add hint2)
      · exact (by fun_prop : Continuous fun r : ℝ ↦ (r ^ 2 - 1) * B r).continuousOn
      · intro r hr hrs
        have hBd : HasDerivAt B (U (s - r)) r := by
          refine intervalIntegral.integral_hasDerivAt_right (hint_ssub 0 r)
            (measurable_U.comp (measurable_const.sub measurable_id)).stronglyMeasurable.stronglyMeasurableAtFilter
            ((continuousAt_U (sub_ne_zero.mpr hrs.symm)).comp (f := fun u : ℝ ↦ s - u)
              (continuousAt_const.sub continuousAt_id))
        have hd := (((hasDerivAt_id r).pow 2).sub_const 1).fun_mul hBd
        refine hd.congr_deriv ?_
        simp only [Pi.pow_apply, id_eq]
        ring
    have hB0 : B 0 = 0 := by simp [B]
    rw [hB0, intervalIntegral.integral_add hint1 hint2] at hftc
    have hneg : ∫ r in (0 : ℝ)..1, (r ^ 2 - 1) * U (s - r) =
        -(∫ r in (0 : ℝ)..1, (1 - r ^ 2) * U (s - r)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    rw [hneg] at hftc
    have hsub : ∫ r in (0 : ℝ)..1, (1 - r ^ 2) * U (s - r) =
        ∫ t in (0 : ℝ)..1, (2 * t - t ^ 2) * U (s + t - 1) := by
      have hc := intervalIntegral.integral_comp_sub_left
        (fun r ↦ (1 - r ^ 2) * U (s - r)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      have h0 : (1 : ℝ) - 1 = 0 := by norm_num
      have h1 : (1 : ℝ) - 0 = 1 := by norm_num
      rw [h0, h1] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have harg : s - (1 - t) = s + t - 1 := by ring
      rw [harg]
      ring
    linarith
  -- Combine via `U(s + t) - U(s + t - 1) = U'(s + t)` and integrate `(2t - t^2) U'(s + t)` by parts.
  have hint_U's : IntervalIntegrable (fun t ↦ U' (s + t)) volume 0 1 := by
    have h := (intervalIntegrable_U' (s + 0) (s + 1)).comp_add_left s
    simpa using h
  have hint_p1 : IntervalIntegrable (fun t ↦ (1 - t ^ 2) * U (s + t)) volume 0 1 :=
    (hint_sadd 0 1).continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2).continuousOn
  have hint_p2 : IntervalIntegrable (fun t ↦ (2 * t - t ^ 2) * U (s + t - 1)) volume 0 1 := by
    have hU : IntervalIntegrable (fun t ↦ U (s + t - 1)) volume 0 1 := by
      refine intervalIntegrable_of_measurable_bounded
        (measurable_U.comp ((measurable_const.add measurable_id).sub measurable_const))
        (C := U (s + 1)) fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num)] at ht
      exact abs_U_le_of_le (by linarith [ht.2])
    exact hU.continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦ 2 * t - t ^ 2).continuousOn
  have hint_12 : IntervalIntegrable (fun t ↦ (1 - 2 * t) * U (s + t)) volume 0 1 :=
    (hint_sadd 0 1).continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦ 1 - 2 * t).continuousOn
  have hint_22 : IntervalIntegrable (fun t ↦ (2 - 2 * t) * U (s + t)) volume 0 1 :=
    (hint_sadd 0 1).continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦ 2 - 2 * t).continuousOn
  have hint_q : IntervalIntegrable (fun t ↦ (2 * t - t ^ 2) * U' (s + t)) volume 0 1 :=
    hint_U's.continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦ 2 * t - t ^ 2).continuousOn
  have hcombine : (∫ t in (0 : ℝ)..1, (1 - t ^ 2) * U (s + t)) -
      (∫ t in (0 : ℝ)..1, (2 * t - t ^ 2) * U (s + t - 1)) =
      (∫ t in (0 : ℝ)..1, (1 - 2 * t) * U (s + t)) +
      (∫ t in (0 : ℝ)..1, (2 * t - t ^ 2) * U' (s + t)) := by
    rw [← intervalIntegral.integral_sub hint_p1 hint_p2,
      ← intervalIntegral.integral_add hint_12 hint_q]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    unfold U'
    ring
  have hIBP_U : ∫ t in (0 : ℝ)..1, ((2 - 2 * t) * U (s + t) + (2 * t - t ^ 2) * U' (s + t)) =
      U (s + 1) := by
    have hftc : ∫ t in (0 : ℝ)..1, ((2 - 2 * t) * U (s + t) + (2 * t - t ^ 2) * U' (s + t)) =
        (2 * (1 : ℝ) - 1 ^ 2) * U (s + 1) - (2 * (0 : ℝ) - 0 ^ 2) * U (s + 0) := by
      refine integral_eq_sub_of_hasDerivAt_except (f := fun t ↦ (2 * t - t ^ 2) * U (s + t))
        (c := 1 - s) (by norm_num) ?_ ?_ (hint_22.add hint_q)
      · exact (by fun_prop : Continuous fun t : ℝ ↦ 2 * t - t ^ 2).continuousOn.mul
          (continuousOn_U_Ici.comp (continuous_const.add continuous_id).continuousOn
            (fun t ht ↦ show (0 : ℝ) ≤ s + t by linarith [ht.1]))
      · intro t ht hts
        have hst1 : s + t ≠ 1 := fun h ↦ hts (by linarith)
        have hUd : HasDerivAt (fun u ↦ U (s + u)) (U' (s + t)) t := by
          have hb := hasDerivAt_U (by linarith [ht.1]) hst1
          simpa [Function.comp_def] using hb.comp t ((hasDerivAt_id t).const_add s)
        have hpoly : HasDerivAt (fun u : ℝ ↦ 2 * u - u ^ 2) (2 - 2 * t) t := by
          have hd := ((hasDerivAt_id t).const_mul 2).fun_sub ((hasDerivAt_id t).pow 2)
          refine hd.congr_deriv ?_
          simp only [id_eq]
          ring
        have hd := hpoly.fun_mul hUd
        refine hd.congr_deriv ?_
        ring
    linarith
  have hfinal_int : (∫ t in (0 : ℝ)..1, (1 - 2 * t) * U (s + t)) +
      (∫ t in (0 : ℝ)..1, (2 * t - t ^ 2) * U' (s + t)) =
      U (s + 1) - ∫ u in s..(s + 1), U u := by
    have hsplit : ∫ t in (0 : ℝ)..1, ((2 - 2 * t) * U (s + t) + (2 * t - t ^ 2) * U' (s + t)) =
        (∫ t in (0 : ℝ)..1, (2 - 2 * t) * U (s + t)) +
        (∫ t in (0 : ℝ)..1, (2 * t - t ^ 2) * U' (s + t)) :=
      intervalIntegral.integral_add hint_22 hint_q
    have hdiff : (∫ t in (0 : ℝ)..1, (2 - 2 * t) * U (s + t)) -
        (∫ t in (0 : ℝ)..1, (1 - 2 * t) * U (s + t)) = ∫ u in s..(s + 1), U u := by
      rw [← intervalIntegral.integral_sub hint_22 hint_12]
      have hcongr : ∫ t in (0 : ℝ)..1, ((2 - 2 * t) * U (s + t) - (1 - 2 * t) * U (s + t)) =
          ∫ t in (0 : ℝ)..1, U (s + t) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hcongr, ← hA_eq 1]
    linarith
  have hF1 := renewal_F1 (x := s + 1) (by linarith)
  have hsub : s + 1 - 1 = s := by ring
  rw [hsub] at hF1
  rw [hPhi_split, hIBP_A, hIBP_B, hcombine, hfinal_int, hF1]

/-! ### Lemma 4: Exact Boundary $L^2$-Energy Bound -/

/-- Fixed-`r` identity obtained by differentiating both sides in `R` (avoiding inner 2D Fubini). -/
theorem fixed_r_energy_identity {r R : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hR : 0 ≤ R) :
    H 0 r + ∫ s in (0 : ℝ)..R, U' s * H s r =
      (∫ u in (0 : ℝ)..(R + (1 - r) / 2), 2 * psi r u ^ 2) +
      U R * (∫ u in (R + (1 - r) / 2)..(R + (1 + r) / 2), psi r u) -
      ∫ u in (R + (1 - r) / 2)..(R + (1 + r) / 2), psi r u * U (u - (1 + r) / 2) := by
  set a : ℝ := (1 - r) / 2 with ha_def
  set b : ℝ := (1 + r) / 2 with hb_def
  have ha0 : 0 ≤ a := by linarith [ha_def]
  have hab : a ≤ b := by linarith [ha_def, hb_def]
  have hint_prodU : ∀ p q : ℝ, IntervalIntegrable (fun u ↦ psi r u * U (u - b)) volume p q := by
    intro p q
    have hm : Measurable (fun u ↦ psi r u * U (u - b)) :=
      (measurable_psi r).mul (measurable_U.comp (measurable_id.sub measurable_const))
    refine intervalIntegrable_of_measurable_bounded hm (C :=
      (U (max p q - (1 - r) / 2) + U (max p q - (1 + r) / 2)) * U (max p q - b)) fun u hu ↦ ?_
    have hle : u ≤ max p q := (mem_uIcc.mp hu).elim (fun h ↦ le_trans h.2 (le_max_right p q))
      (fun h ↦ le_trans h.2 (le_max_left p q))
    have h2 : |U (u - b)| ≤ U (max p q - b) := abs_U_le_of_le (by linarith)
    rw [abs_mul]
    exact mul_le_mul (abs_psi_le_bound hle) h2 (abs_nonneg _)
      (add_nonneg (U_nonneg _) (U_nonneg _))
  have hint_U'H : ∀ p q : ℝ, IntervalIntegrable (fun s ↦ U' s * H s r) volume p q := by
    intro p q
    exact (intervalIntegrable_U' p q).mul_continuousOn
      ((continuous_H.comp (continuous_id.prodMk continuous_const)).continuousOn)
  let I1 : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, 2 * psi r u ^ 2
  let I2 : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, psi r u
  let I3 : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, psi r u * U (u - b)
  let L : ℝ → ℝ := fun x ↦ H 0 r + ∫ s in (0 : ℝ)..x, U' s * H s r
  let RHS : ℝ → ℝ := fun x ↦
    I1 (x + a) + U x * (I2 (x + b) - I2 (x + a)) - (I3 (x + b) - I3 (x + a))
  have hRHS_eq : ∀ x : ℝ, RHS x =
      (∫ u in (0 : ℝ)..(x + a), 2 * psi r u ^ 2) +
      U x * (∫ u in (x + a)..(x + b), psi r u) -
      ∫ u in (x + a)..(x + b), psi r u * U (u - b) := by
    intro x
    simp only [RHS, I1, I2, I3]
    rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_psi r 0 (x + b))
        (intervalIntegrable_psi r 0 (x + a)),
      intervalIntegral.integral_interval_sub_left (hint_prodU 0 (x + b))
        (hint_prodU 0 (x + a))]
  have hI1_cont : Continuous I1 :=
    intervalIntegral.continuous_primitive
      (fun p q ↦ (intervalIntegrable_psi_sq r p q).const_mul 2) 0
  have hI2_cont : Continuous I2 :=
    intervalIntegral.continuous_primitive (fun p q ↦ intervalIntegrable_psi r p q) 0
  have hI3_cont : Continuous I3 :=
    intervalIntegral.continuous_primitive hint_prodU 0
  have hL_cont : Continuous L :=
    continuous_const.add (intervalIntegral.continuous_primitive hint_U'H 0)
  have hD_cont : ContinuousOn (fun x ↦ RHS x - L x) (Icc 0 R) := by
    have hRHS_cont : ContinuousOn RHS (Icc 0 R) := by
      refine ((hI1_cont.comp (continuous_id.add continuous_const)).continuousOn.add
        ((continuousOn_U_Ici.mono (fun (x : ℝ) (hx : x ∈ Icc 0 R) ↦ hx.1)).mul
          (((hI2_cont.comp (continuous_id.add continuous_const)).sub
            (hI2_cont.comp (continuous_id.add continuous_const))).continuousOn))).sub
        (((hI3_cont.comp (continuous_id.add continuous_const)).sub
          (hI3_cont.comp (continuous_id.add continuous_const))).continuousOn)
    exact hRHS_cont.sub hL_cont.continuousOn
  have hD_deriv : ∀ x ∈ Ioo 0 R, x ≠ 1 → x ≠ r → HasDerivAt (fun t ↦ RHS t - L t) 0 x := by
    intro x hx hx1 hxr
    have hx0 : 0 < x := hx.1
    have hxa_a : x + a ≠ (1 - r) / 2 := by linarith [ha_def]
    have hxa_b : x + a ≠ (1 + r) / 2 := fun h ↦ hxr (by linarith [ha_def])
    have hxb_a : x + b ≠ (1 - r) / 2 := by linarith [hb_def]
    have hxb_b : x + b ≠ (1 + r) / 2 := by linarith [hb_def]
    have hmeas1 : StronglyMeasurable (fun u ↦ 2 * psi r u ^ 2) :=
      (measurable_const.mul ((measurable_psi r).pow_const 2)).stronglyMeasurable
    have hmeas2 : StronglyMeasurable (psi r) := (measurable_psi r).stronglyMeasurable
    have hmeas3 : StronglyMeasurable (fun u ↦ psi r u * U (u - b)) :=
      ((measurable_psi r).mul (measurable_U.comp (measurable_id.sub measurable_const))).stronglyMeasurable
    have hmeasL : StronglyMeasurable (fun s ↦ U' s * H s r) :=
      (measurable_U'.mul
        (continuous_H.comp (continuous_id.prodMk continuous_const)).measurable).stronglyMeasurable
    have hI1d : HasDerivAt (fun t ↦ I1 (t + a)) (2 * psi r (x + a) ^ 2) x := by
      have hb : HasDerivAt I1 (2 * psi r (x + a) ^ 2) (x + a) :=
        intervalIntegral.integral_hasDerivAt_right
          ((intervalIntegrable_psi_sq r 0 (x + a)).const_mul 2)
          hmeas1.stronglyMeasurableAtFilter
          (continuousAt_const.mul ((continuousAt_psi hxa_a hxa_b).pow 2))
      simpa [Function.comp_def] using hb.comp x ((hasDerivAt_id x).add_const a)
    have hI2db : HasDerivAt (fun t ↦ I2 (t + b)) (psi r (x + b)) x := by
      have hb : HasDerivAt I2 (psi r (x + b)) (x + b) :=
        intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_psi r 0 (x + b))
          hmeas2.stronglyMeasurableAtFilter (continuousAt_psi hxb_a hxb_b)
      simpa [Function.comp_def] using hb.comp x ((hasDerivAt_id x).add_const b)
    have hI2da : HasDerivAt (fun t ↦ I2 (t + a)) (psi r (x + a)) x := by
      have hb : HasDerivAt I2 (psi r (x + a)) (x + a) :=
        intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_psi r 0 (x + a))
          hmeas2.stronglyMeasurableAtFilter (continuousAt_psi hxa_a hxa_b)
      simpa [Function.comp_def] using hb.comp x ((hasDerivAt_id x).add_const a)
    have hI3db : HasDerivAt (fun t ↦ I3 (t + b)) (psi r (x + b) * U (x + b - b)) x := by
      have hb : HasDerivAt I3 (psi r (x + b) * U (x + b - b)) (x + b) :=
        intervalIntegral.integral_hasDerivAt_right (hint_prodU 0 (x + b))
          hmeas3.stronglyMeasurableAtFilter
          ((continuousAt_psi hxb_a hxb_b).mul
            ((continuousAt_U (sub_ne_zero.mpr (by rw [hb_def]; exact hxb_b))).comp
              (f := fun u : ℝ ↦ u - b) (continuousAt_id.sub continuousAt_const)))
      simpa [Function.comp_def] using hb.comp x ((hasDerivAt_id x).add_const b)
    have hI3da : HasDerivAt (fun t ↦ I3 (t + a)) (psi r (x + a) * U (x + a - b)) x := by
      have hb : HasDerivAt I3 (psi r (x + a) * U (x + a - b)) (x + a) :=
        intervalIntegral.integral_hasDerivAt_right (hint_prodU 0 (x + a))
          hmeas3.stronglyMeasurableAtFilter
          ((continuousAt_psi hxa_a hxa_b).mul
            ((continuousAt_U (sub_ne_zero.mpr (by rw [hb_def]; exact hxa_b))).comp
              (f := fun u : ℝ ↦ u - b) (continuousAt_id.sub continuousAt_const)))
      simpa [Function.comp_def] using hb.comp x ((hasDerivAt_id x).add_const a)
    have hLd : HasDerivAt L (U' x * H x r) x := by
      have hb : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, U' s * H s r) (U' x * H x r) x :=
        intervalIntegral.integral_hasDerivAt_right (hint_U'H 0 x)
          hmeasL.stronglyMeasurableAtFilter
          ((continuousAt_U' (ne_of_gt hx0) hx1).mul
            ((continuous_H.comp (continuous_id.prodMk continuous_const)).continuousAt))
      exact hb.const_add (H 0 r)
    have hUd : HasDerivAt U (U' x) x := hasDerivAt_U hx0 hx1
    have htot := ((hI1d.fun_add (hUd.fun_mul (hI2db.fun_sub hI2da))).fun_sub
      (hI3db.fun_sub hI3da)).fun_sub hLd
    refine htot.congr_deriv ?_
    have hI2_diff : I2 (x + b) - I2 (x + a) = H x r := by
      simp only [I2, H]
      rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_psi r 0 (x + b))
        (intervalIntegrable_psi r 0 (x + a))]
      exact (intervalIntegral.integral_comp_add_left (psi r) x (a := a) (b := b)).symm
    have hpsi_val : 2 * psi r (x + a) = U x - U (x + a - b) := by
      simp only [psi]
      have harg1 : x + a - (1 - r) / 2 = x := by linarith [ha_def]
      have harg2 : x + a - (1 + r) / 2 = x + a - b := by linarith [hb_def]
      rw [harg1, harg2]
      ring
    have hxb_sub : x + b - b = x := by ring
    rw [hI2_diff, hxb_sub]
    linear_combination psi r (x + a) * hpsi_val
  have hconst := eq_of_hasDerivAt_zero_except₂ hR hD_cont hD_deriv
  have h0 : RHS 0 - L 0 = 0 := by
    rw [hRHS_eq 0]
    simp only [L, intervalIntegral.integral_same, add_zero, zero_add, U_zero, one_mul]
    have hleft0 : ∫ u in (0 : ℝ)..a, 2 * psi r u ^ 2 = 0 := by
      have hne : ∀ᵐ u ∂volume, u ≠ a := by rw [ae_iff]; simp
      have hcongr : ∫ u in (0 : ℝ)..a, 2 * psi r u ^ 2 = ∫ _u in (0 : ℝ)..a, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne] with u hua hu
        rw [uIoc_of_le ha0] at hu
        have hlt : u < a := lt_of_le_of_ne hu.2 hua
        have hpsi0 : psi r u = 0 := by
          rw [psi, U_of_neg (by linarith [ha_def]), U_of_neg (by linarith [ha_def, hb_def])]
          norm_num
        rw [hpsi0]
        ring
      rw [hcongr, intervalIntegral.integral_zero]
    have hmid0 : ∫ u in a..b, psi r u * U (u - b) = 0 := by
      have hne : ∀ᵐ u ∂volume, u ≠ b := by rw [ae_iff]; simp
      have hcongr : ∫ u in a..b, psi r u * U (u - b) = ∫ _u in a..b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne] with u hub hu
        rw [uIoc_of_le hab] at hu
        rw [U_of_neg (by linarith [lt_of_le_of_ne hu.2 hub]), mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    have hH0 : H 0 r = ∫ u in a..b, psi r u := by
      simp [H, a, b]
    rw [hleft0, hmid0, hH0]
    ring
  rw [← hRHS_eq R]
  linarith

/-- Outer Fubini swap on `[0, R] × [0, 1]` for `4r U'(s) H(s, r)`. -/
theorem swap_U'_mul_H {R : ℝ} (hR : 1 ≤ R) :
    (∫ s in (0 : ℝ)..R, U' s * (∫ r in (0 : ℝ)..1, 4 * r * H s r)) =
      ∫ r in (0 : ℝ)..1, 4 * r * (∫ s in (0 : ℝ)..R, U' s * H s r) := by
  have hint_s : ∀ r : ℝ, IntervalIntegrable (fun s ↦ U' s * H s r) volume 0 R := fun r ↦
    (intervalIntegrable_U' 0 R).mul_continuousOn
      ((continuous_H.comp (continuous_id.prodMk continuous_const)).continuousOn)
  have hint_s01 : ∀ r : ℝ, IntervalIntegrable (fun s ↦ U' s * H s r) volume 0 1 := fun r ↦
    (hint_s r).mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le (by norm_num) hR))
  have hint_s1R : ∀ r : ℝ, IntervalIntegrable (fun s ↦ U' s * H s r) volume 1 R := fun r ↦
    (hint_s r).mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le (by norm_num) hR))
  have hPhi_eq : ∀ s : ℝ, 0 ≤ s → ∫ r in (0 : ℝ)..1, 4 * r * H s r = 1 := fun s hs ↦ by
    calc (∫ r in (0 : ℝ)..1, 4 * r * H s r)
        = Phi s := by
          unfold Phi
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le (by norm_num)] at hr
          rw [integral_psi_mul_f hr.1 hr.2 s]
      _ = 1 := Phi_eq_one hs
  -- Split LHS at `s = 1`.
  have hLHS_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ U' s * ∫ r in (0 : ℝ)..1, 4 * r * H s r) volume a b := by
    intro a b ha hab
    refine (intervalIntegrable_U' a b).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le hab] at hs
    rw [hPhi_eq s (le_trans ha (le_of_lt hs.1)), mul_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hLHS_int 0 1 le_rfl (by norm_num)) (hLHS_int 1 R (by norm_num) hR)]
  -- Swap on `[0, 1] × [0, 1]` by replacing `U' s` with `exp s` a.e.
  have hswap01 : (∫ s in (0 : ℝ)..1, U' s * (∫ r in (0 : ℝ)..1, 4 * r * H s r)) =
      ∫ r in (0 : ℝ)..1, 4 * r * (∫ s in (0 : ℝ)..1, U' s * H s r) := by
    have h1 : (∫ s in (0 : ℝ)..1, U' s * (∫ r in (0 : ℝ)..1, 4 * r * H s r)) =
        ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, 4 * r * Real.exp s * H s r := by
      have hne : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with s hs1 hs
      rw [uIoc_of_le (by norm_num)] at hs
      rw [U'_of_mem_Ico_zero_one (le_of_lt hs.1) (lt_of_le_of_ne hs.2 hs1),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    have hcont01 : ContinuousOn (Function.uncurry fun s r : ℝ ↦ 4 * r * Real.exp s * H s r)
        (Icc 0 1 ×ˢ Icc 0 1) := by
      have : Continuous (fun p : ℝ × ℝ ↦ 4 * p.2 * Real.exp p.1 * Function.uncurry H p) :=
        (((continuous_const.mul continuous_snd).mul (Real.continuous_exp.comp continuous_fst)).mul
          continuous_H)
      exact this.continuousOn
    have hsw := intervalIntegral_swap_continuousOn (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1) hcont01
    rw [h1, hsw]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    have hne : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with s hs1 hs
    rw [uIoc_of_le (by norm_num)] at hs
    rw [U'_of_mem_Ico_zero_one (le_of_lt hs.1) (lt_of_le_of_ne hs.2 hs1)]
    ring
  -- Swap on `[1, R] × [0, 1]` directly by `ContinuousOn`.
  have hswap1R : (∫ s in (1 : ℝ)..R, U' s * (∫ r in (0 : ℝ)..1, 4 * r * H s r)) =
      ∫ r in (0 : ℝ)..1, 4 * r * (∫ s in (1 : ℝ)..R, U' s * H s r) := by
    have h1 : (∫ s in (1 : ℝ)..R, U' s * (∫ r in (0 : ℝ)..1, 4 * r * H s r)) =
        ∫ s in (1 : ℝ)..R, ∫ r in (0 : ℝ)..1, 4 * r * U' s * H s r := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    have hcont1R : ContinuousOn (Function.uncurry fun s r : ℝ ↦ 4 * r * U' s * H s r)
        (Icc 1 R ×ˢ Icc 0 1) := by
      have hU'c : ContinuousOn (fun p : ℝ × ℝ ↦ U' p.1) (Icc 1 R ×ˢ Icc 0 1) :=
        continuousOn_U'_Ici.comp continuous_fst.continuousOn (fun p hp ↦ hp.1.1)
      exact (((continuous_const.mul continuous_snd).continuousOn.mul hU'c).mul
        continuous_H.continuousOn)
    have hsw := intervalIntegral_swap_continuousOn hR (by norm_num : (0 : ℝ) ≤ 1) hcont1R
    rw [h1, hsw]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  -- Recombine the `r`-integrals.
  have hcont_r01 : Continuous (fun r : ℝ ↦ 4 * r * ∫ s in (0 : ℝ)..1, U' s * H s r) := by
    have heq : (fun r : ℝ ↦ 4 * r * ∫ s in (0 : ℝ)..1, U' s * H s r) =
        fun r : ℝ ↦ 4 * r * ∫ s in (0 : ℝ)..1, Real.exp s * H s r := by
      ext r
      congr 1
      have hne : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with s hs1 hs
      rw [uIoc_of_le (by norm_num)] at hs
      rw [U'_of_mem_Ico_zero_one (le_of_lt hs.1) (lt_of_le_of_ne hs.2 hs1)]
    rw [heq]
    have hint_param : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.exp s * H s r) := by
      have hcont_f : Continuous (fun p : ℝ × ℝ ↦ Real.exp p.2 * Function.uncurry H (p.2, p.1)) :=
        (Real.continuous_exp.comp continuous_snd).mul
          (continuous_H.comp (continuous_snd.prodMk continuous_fst))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_f 0 1
    exact (continuous_const.mul continuous_id).mul hint_param
  have hcont_r1R : ContinuousOn (fun r : ℝ ↦ 4 * r * ∫ s in (1 : ℝ)..R, U' s * H s r) (Icc 0 1) := by
    have heq : EqOn (fun r : ℝ ↦ ∫ s in (1 : ℝ)..R, U' s * H s r)
        (fun r : ℝ ↦ ∫ s in (1 : ℝ)..R, U' (max 1 s) * H s r) (Icc 0 1) := by
      intro r _
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hR] at hs
      rw [max_eq_right hs.1]
    have hU'_glob : Continuous (fun s : ℝ ↦ U' (max 1 s)) :=
      continuousOn_U'_Ici.comp_continuous (continuous_const.max continuous_id)
        (fun s ↦ le_max_left 1 s)
    have hcont_f : Continuous (fun p : ℝ × ℝ ↦ U' (max 1 p.2) * Function.uncurry H (p.2, p.1)) :=
      (hU'_glob.comp continuous_snd).mul
        (continuous_H.comp (continuous_snd.prodMk continuous_fst))
    have hc : Continuous (fun r : ℝ ↦ ∫ s in (1 : ℝ)..R, U' (max 1 s) * H s r) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_f 1 R
    exact (continuous_const.mul continuous_id).continuousOn.mul (hc.continuousOn.congr heq)
  rw [hswap01, hswap1R,
    ← intervalIntegral.integral_add (hcont_r01.intervalIntegrable 0 1)
      (hcont_r1R.intervalIntegrable_of_Icc (by norm_num))]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals (hint_s01 r) (hint_s1R r)]

/-- Tail integrand for a fixed `r ∈ [0, 1]` at width `R`. -/
noncomputable def tailInner (R r : ℝ) : ℝ :=
  (∫ v in (0 : ℝ)..((1 - r) / 2), 2 * psi r (R + v) ^ 2) +
  ∫ v in ((1 - r) / 2)..((1 + r) / 2),
    psi r (R + v) * (U R - U (R + v - (1 + r) / 2))

/-- Exact decomposition `U(R) = 2 ∫_0^1 4r (∫_0^R ψ_r(u)^2 du) dr + ∫_0^1 4r tailInner(R, r) dr`
together with integrability of the tail integrand. -/
theorem U_eq_energy_add_tail {R : ℝ} (hR : 1 ≤ R) :
    (U R = 2 * (∫ r in (0 : ℝ)..1, 4 * r * (∫ u in (0 : ℝ)..R, psi r u ^ 2)) +
      ∫ r in (0 : ℝ)..1, 4 * r * tailInner R r) ∧
    IntervalIntegrable (fun r ↦ 4 * r * tailInner R r) volume 0 1 := by
  have hUR_ftc : U R = Phi 0 + ∫ s in (0 : ℝ)..R, U' s * (∫ r in (0 : ℝ)..1, 4 * r * H s r) := by
    have hPhi_eq : ∀ s : ℝ, 0 ≤ s → ∫ r in (0 : ℝ)..1, 4 * r * H s r = 1 := fun s hs ↦ by
      calc (∫ r in (0 : ℝ)..1, 4 * r * H s r)
          = Phi s := by
            unfold Phi
            refine intervalIntegral.integral_congr fun r hr ↦ ?_
            rw [uIcc_of_le (by norm_num)] at hr
            rw [integral_psi_mul_f hr.1 hr.2 s]
        _ = 1 := Phi_eq_one hs
    have hcongr : ∫ s in (0 : ℝ)..R, U' s * (∫ r in (0 : ℝ)..1, 4 * r * H s r) =
        ∫ s in (0 : ℝ)..R, U' s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by linarith)] at hs
      rw [hPhi_eq s hs.1, mul_one]
    rw [Phi_eq_one le_rfl, hcongr, integral_U'_eq_sub le_rfl (by linarith), U_zero]
    ring
  have hPhi0 : Phi 0 = ∫ r in (0 : ℝ)..1, 4 * r * H 0 r := by
    unfold Phi
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hr
    rw [integral_psi_mul_f hr.1 hr.2 0]
  have hH0_int : IntervalIntegrable (fun r : ℝ ↦ 4 * r * H 0 r) volume 0 1 :=
    (((continuous_const.mul continuous_id : Continuous fun r : ℝ ↦ 4 * r).mul
      (continuous_H.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable 0 1
  have hint_sw : IntervalIntegrable (fun r ↦ 4 * r * ∫ s in (0 : ℝ)..R, U' s * H s r) volume 0 1 := by
    have heq : EqOn (fun r : ℝ ↦ 4 * r * ∫ s in (0 : ℝ)..R, U' s * H s r)
        (fun r : ℝ ↦ 4 * r * (∫ s in (0 : ℝ)..1, Real.exp s * H s r) +
          4 * r * (∫ s in (1 : ℝ)..R, U' (max 1 s) * H s r)) (Icc 0 1) := by
      intro r _
      dsimp only
      have hint_s : IntervalIntegrable (fun s ↦ U' s * H s r) volume 0 R :=
        (intervalIntegrable_U' 0 R).mul_continuousOn
          ((continuous_H.comp (continuous_id.prodMk continuous_const)).continuousOn)
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hint_s.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le (by norm_num) hR)))
        (hint_s.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le (by norm_num) hR)))
      rw [← hsp, mul_add]
      congr 1
      · congr 1
        have hne : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne] with s hs1 hs
        rw [uIoc_of_le (by norm_num)] at hs
        rw [U'_of_mem_Ico_zero_one (le_of_lt hs.1) (lt_of_le_of_ne hs.2 hs1)]
      · congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hR] at hs
        rw [max_eq_right hs.1]
    have hU'_glob : Continuous (fun s : ℝ ↦ U' (max 1 s)) :=
      continuousOn_U'_Ici.comp_continuous (continuous_const.max continuous_id)
        (fun s ↦ le_max_left 1 s)
    have hc1 : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..1, Real.exp s * H s r) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((Real.continuous_exp.comp continuous_snd).mul
          (continuous_H.comp (continuous_snd.prodMk continuous_fst))) 0 1
    have hc2 : Continuous (fun r : ℝ ↦ ∫ s in (1 : ℝ)..R, U' (max 1 s) * H s r) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((hU'_glob.comp continuous_snd).mul
          (continuous_H.comp (continuous_snd.prodMk continuous_fst))) 1 R
    have hcont : ContinuousOn (fun r ↦ 4 * r * ∫ s in (0 : ℝ)..R, U' s * H s r) (Icc 0 1) :=
      (((continuous_const.mul continuous_id).mul hc1).add
        ((continuous_const.mul continuous_id).mul hc2)).continuousOn.congr heq
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  have hpointwise : ∀ r ∈ Icc (0 : ℝ) 1,
      H 0 r + ∫ s in (0 : ℝ)..R, U' s * H s r =
        2 * (∫ u in (0 : ℝ)..R, psi r u ^ 2) + tailInner R r := by
    intro r hr
    rw [fixed_r_energy_identity hr.1 hr.2 (by linarith)]
    set a : ℝ := (1 - r) / 2 with ha_def
    set b : ℝ := (1 + r) / 2 with hb_def
    have hab : a ≤ b := by linarith [ha_def, hb_def, hr.1]
    have hsplit : ∫ u in (0 : ℝ)..(R + a), 2 * psi r u ^ 2 =
        (∫ u in (0 : ℝ)..R, 2 * psi r u ^ 2) + ∫ u in R..(R + a), 2 * psi r u ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_psi_sq r 0 R).const_mul 2)
        ((intervalIntegrable_psi_sq r R (R + a)).const_mul 2)).symm
    have hshift1 : ∫ u in R..(R + a), 2 * psi r u ^ 2 =
        ∫ v in (0 : ℝ)..a, 2 * psi r (R + v) ^ 2 := by
      have hc := intervalIntegral.integral_comp_add_left (fun u ↦ 2 * psi r u ^ 2) R
        (a := (0 : ℝ)) (b := a)
      simpa using hc.symm
    have hshift2 : U R * (∫ u in (R + a)..(R + b), psi r u) -
        (∫ u in (R + a)..(R + b), psi r u * U (u - b)) =
        ∫ v in a..b, psi r (R + v) * (U R - U (R + v - b)) := by
      have hint_p : IntervalIntegrable (fun u ↦ psi r u * U (u - b)) volume (R + a) (R + b) := by
        have hm : Measurable (fun u ↦ psi r u * U (u - b)) :=
          (measurable_psi r).mul (measurable_U.comp (measurable_id.sub measurable_const))
        refine intervalIntegrable_of_measurable_bounded hm (C :=
          (U (R + b - (1 - r) / 2) + U (R + b - (1 + r) / 2)) * U (R + b - b)) fun u hu ↦ ?_
        rw [uIcc_of_le (by linarith)] at hu
        have h2 : |U (u - b)| ≤ U (R + b - b) := abs_U_le_of_le (by linarith [hu.2])
        rw [abs_mul]
        exact mul_le_mul (abs_psi_le_bound hu.2) h2 (abs_nonneg _)
          (add_nonneg (U_nonneg _) (U_nonneg _))
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub
          ((intervalIntegrable_psi r (R + a) (R + b)).const_mul (U R)) hint_p]
      have hc := intervalIntegral.integral_comp_add_left
        (fun u ↦ U R * psi r u - psi r u * U (u - b)) R (a := a) (b := b)
      rw [← hc]
      refine intervalIntegral.integral_congr fun v _ ↦ by ring
    rw [hsplit, hshift1, intervalIntegral.integral_const_mul, tailInner]
    linarith
  have hpsi_sq_int : IntervalIntegrable
      (fun r ↦ 4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) volume 0 1 := by
    have hm_joint : Measurable (fun p : ℝ × ℝ ↦ psi p.1 p.2 ^ 2) := by
      unfold psi
      exact (((measurable_U.comp (measurable_snd.sub
        ((measurable_const.sub measurable_fst).div_const 2))).sub
        (measurable_U.comp (measurable_snd.sub
          ((measurable_const.add measurable_fst).div_const 2)))).div_const 2).pow_const 2
    have hm_int : Measurable (fun r : ℝ ↦ ∫ u in (0 : ℝ)..R, psi r u ^ 2) := by
      simp_rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ R)]
      exact hm_joint.stronglyMeasurable.integral_prod_right'.measurable
    refine intervalIntegrable_of_measurable_bounded
      ((measurable_const.mul measurable_id).mul hm_int)
      (C := 4 * (R * (2 * U (R + 1)) ^ 2)) fun r hr ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hr
    have hbound_u : |∫ u in (0 : ℝ)..R, psi r u ^ 2| ≤ R * (2 * U (R + 1)) ^ 2 := by
      calc |∫ u in (0 : ℝ)..R, psi r u ^ 2|
          ≤ ∫ u in (0 : ℝ)..R, |psi r u ^ 2| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ _u in (0 : ℝ)..R, (2 * U (R + 1)) ^ 2 := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (intervalIntegrable_psi_sq r 0 R).abs intervalIntegrable_const fun u hu ↦ ?_
            have h1 : U (R - (1 - r) / 2) ≤ U (R + 1) := monotone_U (by linarith [hr.1, hr.2])
            have h2 : U (R - (1 + r) / 2) ≤ U (R + 1) := monotone_U (by linarith [hr.1, hr.2])
            have hp : |psi r u| ≤ 2 * U (R + 1) := by
              have hb := abs_psi_le_bound (r := r) hu.2
              linarith
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) hp 2
        _ = R * (2 * U (R + 1)) ^ 2 := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg hr.1]
    have h4r : 4 * r ≤ 4 := by linarith [hr.2]
    exact mul_le_mul h4r hbound_u (abs_nonneg _) (by norm_num)
  have htail_int : IntervalIntegrable (fun r ↦ 4 * r * tailInner R r) volume 0 1 := by
    have hsum_int : IntervalIntegrable
        (fun r ↦ 4 * r * (H 0 r + ∫ s in (0 : ℝ)..R, U' s * H s r)) volume 0 1 := by
      have h := hH0_int.add hint_sw
      convert h using 1
      ext r
      ring
    have hdiff_int := hsum_int.sub (hpsi_sq_int.const_mul 2)
    refine hdiff_int.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [uIoc_of_le (by norm_num)] at hr
    have hp := hpointwise r ⟨le_of_lt hr.1, hr.2⟩
    linear_combination 4 * r * hp
  refine ⟨?_, htail_int⟩
  rw [hUR_ftc, hPhi0, swap_U'_mul_H hR, ← intervalIntegral.integral_add hH0_int hint_sw,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hpsi_sq_int.const_mul 2) htail_int]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le (by norm_num)] at hr
  have hp := hpointwise r hr
  linear_combination 4 * r * hp

/-- Global exponential decay bound `|ψ_r(u) - r| ≤ 6 * 2^(-u)` for all `r ∈ [0, 1]` and `u ≥ 0`. -/
theorem abs_delta_le {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (_hu : 0 ≤ u) :
    |delta r u| ≤ 6 * (2 : ℝ) ^ (-u) := by
  by_cases hu1 : 1 ≤ u
  · have harg1 : 0 ≤ u - (1 - r) / 2 := by linarith
    have harg2 : 0 ≤ u - (1 + r) / 2 := by linarith
    have hU1 := abs_U_sub_linear_le harg1
    have hU2 := abs_U_sub_linear_le harg2
    have hrew : delta r u =
        ((U (u - (1 - r) / 2) - (2 * (u - (1 - r) / 2) + 2 / 3)) -
         (U (u - (1 + r) / 2) - (2 * (u - (1 + r) / 2) + 2 / 3))) / 2 := by
      unfold delta psi
      ring
    rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub
      (U (u - (1 - r) / 2) - (2 * (u - (1 - r) / 2) + 2 / 3))
      (U (u - (1 + r) / 2) - (2 * (u - (1 + r) / 2) + 2 / 3))
    have hpow1 : (2 : ℝ) ^ (-(u - (1 - r) / 2)) ≤ 2 * (2 : ℝ) ^ (-u) := by
      calc (2 : ℝ) ^ (-(u - (1 - r) / 2))
          ≤ (2 : ℝ) ^ (1 - u) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (2 : ℝ) ^ (1 + (-u)) := by ring_nf
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-u) := Real.rpow_add (by norm_num) 1 (-u)
        _ = 2 * (2 : ℝ) ^ (-u) := by rw [Real.rpow_one]
    have hpow2 : (2 : ℝ) ^ (-(u - (1 + r) / 2)) ≤ 2 * (2 : ℝ) ^ (-u) := by
      calc (2 : ℝ) ^ (-(u - (1 + r) / 2))
          ≤ (2 : ℝ) ^ (1 - u) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (2 : ℝ) ^ (1 + (-u)) := by ring_nf
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-u) := Real.rpow_add (by norm_num) 1 (-u)
        _ = 2 * (2 : ℝ) ^ (-u) := by rw [Real.rpow_one]
    linarith
  · push Not at hu1
    have hpsi_nn : 0 ≤ psi r u := by
      rw [psi]
      exact div_nonneg (sub_nonneg.mpr (monotone_U (by linarith))) (by norm_num)
    have hpsi_le : psi r u ≤ 3 / 2 := by
      have hU1 : U (u - (1 - r) / 2) ≤ U 1 := monotone_U (by linarith)
      have he3 : U 1 < 3 := by
        rw [U_one]
        exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [psi]
      linarith [U_nonneg (u - (1 + r) / 2)]
    have habs : |delta r u| ≤ 3 := by
      rw [delta, abs_le]
      constructor <;> linarith
    have hpow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-u) := by
      have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, one_div]
      rw [h12]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith

/-- **Lemma 4.** For every real `R ≥ 4`,
`2 * ∫_0^1 4r (∫_0^R ψ_r(u)^2 du) dr - (2R - 1) ≤ 2/3 + 61 * 2^(-R)`. -/
theorem boundary_L2_bound {R : ℝ} (hR : 4 ≤ R) :
    2 * (∫ r in (0 : ℝ)..1, 4 * r * (∫ u in (0 : ℝ)..R, psi r u ^ 2)) - (2 * R - 1) ≤
      2 / 3 + 61 * (2 : ℝ) ^ (-R) := by
  obtain ⟨hdecomp, hint_tail⟩ := U_eq_energy_add_tail (by linarith : 1 ≤ R)
  have h2R_pos : 0 < (2 : ℝ) ^ (-R) := Real.rpow_pos_of_pos (by norm_num) (-R)
  have h2R_le : (2 : ℝ) ^ (-R) ≤ 1 / 16 := by
    have h16 : (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h16]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have htail_r : ∀ r ∈ Icc (0 : ℝ) 1, |tailInner R r - r ^ 2| ≤ 29 * (2 : ℝ) ^ (-R) := by
    intro r hr
    set a : ℝ := (1 - r) / 2 with ha_def
    set b : ℝ := (1 + r) / 2 with hb_def
    have ha0 : 0 ≤ a := by linarith [ha_def, hr.2]
    have hab : a ≤ b := by linarith [ha_def, hb_def, hr.1]
    have hmain1 : ∫ _v in (0 : ℝ)..a, 2 * r ^ 2 = r ^ 2 * (1 - r) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, a]
      ring
    have hmain2 : ∫ v in a..b, 2 * r * (b - v) = r ^ 3 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun v : ℝ ↦ v).intervalIntegrable a b),
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      simp only [a, b]
      ring
    have hint_t1 : IntervalIntegrable (fun v ↦ 2 * psi r (R + v) ^ 2) volume 0 a := by
      have h := ((intervalIntegrable_psi_sq r (R + 0) (R + a)).const_mul 2).comp_add_left R
      simpa using h
    have hint_t2 : IntervalIntegrable
        (fun v ↦ psi r (R + v) * (U R - U (R + v - b))) volume a b := by
      have hm : Measurable (fun v ↦ psi r (R + v) * (U R - U (R + v - b))) :=
        ((measurable_psi r).comp (measurable_const.add measurable_id)).mul
          (measurable_const.sub (measurable_U.comp
            ((measurable_const.add measurable_id).sub measurable_const)))
      refine intervalIntegrable_of_measurable_bounded hm (C :=
        (U (R + b - (1 - r) / 2) + U (R + b - (1 + r) / 2)) * (U R + U (R + b - b))) fun v hv ↦ ?_
      rw [uIcc_of_le hab] at hv
      have h2 : |U (R + v - b)| ≤ U (R + b - b) := abs_U_le_of_le (by linarith [hv.2])
      have hUdiff : |U R - U (R + v - b)| ≤ U R + U (R + b - b) := by
        have htri := abs_sub (U R) (U (R + v - b))
        linarith [abs_of_nonneg (U_nonneg R)]
      rw [abs_mul]
      exact mul_le_mul (abs_psi_le_bound (by linarith [hv.2])) hUdiff (abs_nonneg _)
        (add_nonneg (U_nonneg _) (U_nonneg _))
    have hint_m2 : IntervalIntegrable (fun v : ℝ ↦ 2 * r * (b - v)) volume a b :=
      (by fun_prop : Continuous fun v : ℝ ↦ 2 * r * (b - v)).intervalIntegrable a b
    have hdiff_eq : tailInner R r - r ^ 2 =
        (∫ v in (0 : ℝ)..a, (2 * psi r (R + v) ^ 2 - 2 * r ^ 2)) +
        ∫ v in a..b, (psi r (R + v) * (U R - U (R + v - b)) - 2 * r * (b - v)) := by
      have hsub1 := intervalIntegral.integral_sub hint_t1
        (intervalIntegrable_const (c := 2 * r ^ 2))
      have hsub2 := intervalIntegral.integral_sub hint_t2 hint_m2
      rw [hsub1, hsub2, hmain1, hmain2, tailInner]
      ring
    have herr1 : |∫ v in (0 : ℝ)..a, (2 * psi r (R + v) ^ 2 - 2 * r ^ 2)| ≤
        a * (29 * (2 : ℝ) ^ (-R)) := by
      calc |∫ v in (0 : ℝ)..a, (2 * psi r (R + v) ^ 2 - 2 * r ^ 2)|
          ≤ ∫ v in (0 : ℝ)..a, |2 * psi r (R + v) ^ 2 - 2 * r ^ 2| :=
            intervalIntegral.abs_integral_le_integral_abs ha0
        _ ≤ ∫ _v in (0 : ℝ)..a, 29 * (2 : ℝ) ^ (-R) := by
            refine intervalIntegral.integral_mono_on ha0
              (hint_t1.sub intervalIntegrable_const).abs intervalIntegrable_const fun v hv ↦ ?_
            have hdel : |psi r (R + v) - r| ≤ 6 * (2 : ℝ) ^ (-R) := by
              have h1 := abs_delta_le hr.1 hr.2 (by linarith [hv.1] : 0 ≤ R + v)
              have hpow : (2 : ℝ) ^ (-(R + v)) ≤ (2 : ℝ) ^ (-R) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hv.1])
              rw [delta] at h1
              linarith
            have hsum_le : |psi r (R + v) + r| ≤ 19 / 8 := by
              have hrew : psi r (R + v) + r = (psi r (R + v) - r) + 2 * r := by ring
              rw [hrew]
              have htri := abs_add_le (psi r (R + v) - r) (2 * r)
              have h2r : |2 * r| = 2 * r := abs_of_nonneg (by linarith [hr.1])
              rw [h2r] at htri
              linarith [hr.2]
            have hfac : 2 * psi r (R + v) ^ 2 - 2 * r ^ 2 =
                2 * (psi r (R + v) - r) * (psi r (R + v) + r) := by ring
            rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hprod : |psi r (R + v) - r| * |psi r (R + v) + r| ≤
                (6 * (2 : ℝ) ^ (-R)) * (19 / 8) :=
              mul_le_mul hdel hsum_le (abs_nonneg _) (by positivity)
            linarith
        _ = a * (29 * (2 : ℝ) ^ (-R)) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have herr2 : |∫ v in a..b, (psi r (R + v) * (U R - U (R + v - b)) - 2 * r * (b - v))| ≤
        (b - a) * (29 * (2 : ℝ) ^ (-R)) := by
      calc |∫ v in a..b, (psi r (R + v) * (U R - U (R + v - b)) - 2 * r * (b - v))|
          ≤ ∫ v in a..b, |psi r (R + v) * (U R - U (R + v - b)) - 2 * r * (b - v)| :=
            intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ _v in a..b, 29 * (2 : ℝ) ^ (-R) := by
            refine intervalIntegral.integral_mono_on hab
              (hint_t2.sub hint_m2).abs intervalIntegrable_const fun v hv ↦ ?_
            have hdel : |psi r (R + v) - r| ≤ 6 * (2 : ℝ) ^ (-R) := by
              have h1 := abs_delta_le hr.1 hr.2 (by linarith [hv.1, ha0] : 0 ≤ R + v)
              have hpow : (2 : ℝ) ^ (-(R + v)) ≤ (2 : ℝ) ^ (-R) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hv.1, ha0])
              rw [delta] at h1
              linarith
            have hB : |(U R - U (R + v - b)) - 2 * (b - v)| ≤ 9 * (2 : ℝ) ^ (-R) := by
              have hUR := abs_U_sub_linear_le (x := R) (by linarith)
              have harg_nn : 0 ≤ R + v - b := by linarith [hv.1, ha_def, hb_def, hr.2]
              have hU2 := abs_U_sub_linear_le harg_nn
              have hpow2 : (2 : ℝ) ^ (-(R + v - b)) ≤ 2 * (2 : ℝ) ^ (-R) := by
                calc (2 : ℝ) ^ (-(R + v - b))
                    ≤ (2 : ℝ) ^ (1 - R) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num)
                        (by linarith [hv.1, ha_def, hb_def, hr.2])
                  _ = (2 : ℝ) ^ (1 + (-R)) := by ring_nf
                  _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-R) := Real.rpow_add (by norm_num) 1 (-R)
                  _ = 2 * (2 : ℝ) ^ (-R) := by rw [Real.rpow_one]
              have hrew : (U R - U (R + v - b)) - 2 * (b - v) =
                  (U R - (2 * R + 2 / 3)) - (U (R + v - b) - (2 * (R + v - b) + 2 / 3)) := by ring
              rw [hrew]
              have htri := abs_sub (U R - (2 * R + 2 / 3))
                (U (R + v - b) - (2 * (R + v - b) + 2 / 3))
              linarith
            have hrew : psi r (R + v) * (U R - U (R + v - b)) - 2 * r * (b - v) =
                (psi r (R + v) - r) * (2 * (b - v)) +
                r * ((U R - U (R + v - b)) - 2 * (b - v)) +
                (psi r (R + v) - r) * ((U R - U (R + v - b)) - 2 * (b - v)) := by ring
            rw [hrew]
            have htri1 := abs_add_le
              ((psi r (R + v) - r) * (2 * (b - v)) + r * ((U R - U (R + v - b)) - 2 * (b - v)))
              ((psi r (R + v) - r) * ((U R - U (R + v - b)) - 2 * (b - v)))
            have htri2 := abs_add_le
              ((psi r (R + v) - r) * (2 * (b - v)))
              (r * ((U R - U (R + v - b)) - 2 * (b - v)))
            have h2bv : |2 * (b - v)| = 2 * (b - v) := abs_of_nonneg (by linarith [hv.2])
            have hr_abs : |r| = r := abs_of_nonneg hr.1
            rw [abs_mul] at htri1
            have hmul1 : |(psi r (R + v) - r) * (2 * (b - v))| =
                |psi r (R + v) - r| * (2 * (b - v)) := by rw [abs_mul, h2bv]
            have hmul2 : |r * ((U R - U (R + v - b)) - 2 * (b - v))| =
                r * |(U R - U (R + v - b)) - 2 * (b - v)| := by rw [abs_mul, hr_abs]
            rw [hmul1, hmul2] at htri2
            have hb_v : 2 * (b - v) ≤ 2 := by linarith [hv.1, ha_def, hb_def, hr.2]
            have ht1 : |psi r (R + v) - r| * (2 * (b - v)) ≤ 6 * (2 : ℝ) ^ (-R) * 2 :=
              mul_le_mul hdel hb_v (by linarith [hv.2]) (by positivity)
            have ht2 : r * |(U R - U (R + v - b)) - 2 * (b - v)| ≤ 1 * (9 * (2 : ℝ) ^ (-R)) :=
              mul_le_mul hr.2 hB (abs_nonneg _) (by norm_num)
            have ht3 : |psi r (R + v) - r| * |(U R - U (R + v - b)) - 2 * (b - v)| ≤
                (6 * (2 : ℝ) ^ (-R)) * (9 * (2 : ℝ) ^ (-R)) :=
              mul_le_mul hdel hB (abs_nonneg _) (by positivity)
            have hsq : (6 * (2 : ℝ) ^ (-R)) * (9 * (2 : ℝ) ^ (-R)) ≤ (54 / 16) * (2 : ℝ) ^ (-R) := by
              nlinarith
            linarith
        _ = (b - a) * (29 * (2 : ℝ) ^ (-R)) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [hdiff_eq]
    have htri := abs_add_le
      (∫ v in (0 : ℝ)..a, (2 * psi r (R + v) ^ 2 - 2 * r ^ 2))
      (∫ v in a..b, (psi r (R + v) * (U R - U (R + v - b)) - 2 * r * (b - v)))
    have hb_le1 : b ≤ 1 := by linarith [hb_def, hr.2]
    have hsum_len : a * (29 * (2 : ℝ) ^ (-R)) + (b - a) * (29 * (2 : ℝ) ^ (-R)) ≤
        29 * (2 : ℝ) ^ (-R) := by
      have : a * (29 * (2 : ℝ) ^ (-R)) + (b - a) * (29 * (2 : ℝ) ^ (-R)) =
          b * (29 * (2 : ℝ) ^ (-R)) := by ring
      rw [this]
      nlinarith
    linarith
  have hTail_bound : |(∫ r in (0 : ℝ)..1, 4 * r * tailInner R r) - 1| ≤ 58 * (2 : ℝ) ^ (-R) := by
    have h4r3 : ∫ r in (0 : ℝ)..1, 4 * r * r ^ 2 = 1 := by
      have hcongr : ∫ r in (0 : ℝ)..1, 4 * r * r ^ 2 = ∫ r in (0 : ℝ)..1, 4 * r ^ 3 :=
        intervalIntegral.integral_congr fun r _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    have hint_r3 : IntervalIntegrable (fun r : ℝ ↦ 4 * r * r ^ 2) volume 0 1 :=
      (by fun_prop : Continuous fun r : ℝ ↦ 4 * r * r ^ 2).intervalIntegrable 0 1
    have hsub_eq : (∫ r in (0 : ℝ)..1, 4 * r * tailInner R r) - 1 =
        ∫ r in (0 : ℝ)..1, (4 * r * tailInner R r - 4 * r * r ^ 2) := by
      rw [intervalIntegral.integral_sub hint_tail hint_r3, h4r3]
    rw [hsub_eq]
    calc |∫ r in (0 : ℝ)..1, (4 * r * tailInner R r - 4 * r * r ^ 2)|
        ≤ ∫ r in (0 : ℝ)..1, |4 * r * tailInner R r - 4 * r * r ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ r in (0 : ℝ)..1, 4 * r * (29 * (2 : ℝ) ^ (-R)) := by
          refine intervalIntegral.integral_mono_on (by norm_num) (hint_tail.sub hint_r3).abs
            ((by fun_prop : Continuous fun r : ℝ ↦ 4 * r * (29 * (2 : ℝ) ^ (-R))).intervalIntegrable 0 1)
            fun r hr ↦ ?_
          have hfac : 4 * r * tailInner R r - 4 * r * r ^ 2 = 4 * r * (tailInner R r - r ^ 2) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (by linarith [hr.1])]
          exact mul_le_mul_of_nonneg_left (htail_r r hr) (by linarith [hr.1])
      _ = (∫ r in (0 : ℝ)..1, 4 * r) * (29 * (2 : ℝ) ^ (-R)) :=
          intervalIntegral.integral_mul_const _ _
      _ = 58 * (2 : ℝ) ^ (-R) := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          norm_num
          ring
  have hUR := abs_U_sub_linear_le (x := R) (by linarith)
  linarith [(abs_le.mp hTail_bound).1, (abs_le.mp hUR).2]

end SidonUpperBound
end

/-! ## Algebra (adapted from SidonUpperBound) -/

section
/-! ### Bounds for the scale and the exponentially small tail -/


open Set

namespace SidonUpperBound

/-- Exact numerical comparison `2 * √2 / 3 < 0.94349`. -/
theorem two_sqrt_two_div_three_lt : 2 * Real.sqrt 2 / 3 < (0.94349 : ℝ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

theorem sqrt_two_bounds : (1.414 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1.415 : ℝ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- Fourth-root identities for `q = N^(1/4)` when `0 < N`. -/
theorem fourth_root_pows {x : ℝ} (hx : 0 < x) :
    0 < x ^ (4⁻¹ : ℝ) ∧
    (x ^ (4⁻¹ : ℝ)) ^ 2 = Real.sqrt x ∧
    (x ^ (4⁻¹ : ℝ)) ^ 3 = x ^ (3 / 4 : ℝ) ∧
    (x ^ (4⁻¹ : ℝ)) ^ 4 = x := by
  refine ⟨Real.rpow_pos_of_pos hx _, ?_, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hx)]
    norm_num
  · rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (le_of_lt hx)]
    norm_num
  · rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (le_of_lt hx)]
    norm_num

theorem fourth_root_ge {N : ℕ} (hN : 10 ^ 7 ≤ N) : (56.2 : ℝ) ≤ (N : ℝ) ^ (4⁻¹ : ℝ) := by
  have hN_ge : (10 ^ 7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  obtain ⟨hq_pos, _, _, hq4⟩ := fourth_root_pows hN_pos
  by_contra hlt
  push Not at hlt
  have hpow : ((N : ℝ) ^ (4⁻¹ : ℝ)) ^ 4 < (56.2 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hlt (le_of_lt hq_pos) (by norm_num)
  rw [hq4] at hpow
  norm_num at hpow
  linarith

/-- Scale bounds for `M = ⌊√2 N^(3/4)⌋`, `T = N - 1 + M`, `R = T / M` when `N ≥ 10^7`. -/
theorem scale_bounds {N : ℕ} (hN : 10 ^ 7 ≤ N) :
    let q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
    let M : ℕ := Nat.floor (Real.sqrt 2 * (N : ℝ) ^ (3 / 4 : ℝ))
    let T : ℝ := (N : ℝ) - 1 + (M : ℝ)
    let R : ℝ := T / (M : ℝ)
    (1.4 : ℝ) * q ^ 3 < (M : ℝ) ∧
    (M : ℝ) ≤ Real.sqrt 2 * q ^ 3 ∧
    Real.sqrt 2 * q ^ 3 - 1 < (M : ℝ) ∧
    T < (1.03 : ℝ) * (N : ℝ) ∧
    q / Real.sqrt 2 + 1 / 2 < R ∧
    (4 : ℝ) ≤ R := by
  intro q M T R
  have hN_ge : (10 ^ 7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  obtain ⟨hq_pos, _, hq3, hq4⟩ := fourth_root_pows hN_pos
  change 0 < q at hq_pos
  change q ^ 3 = (N : ℝ) ^ (3 / 4 : ℝ) at hq3
  change q ^ 4 = (N : ℝ) at hq4
  have hq56 : (56.2 : ℝ) ≤ q := fourth_root_ge hN
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt_two_bounds
  have hs2_pos : 0 < Real.sqrt 2 := by linarith
  have harg_nn : 0 ≤ Real.sqrt 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hM_le : (M : ℝ) ≤ Real.sqrt 2 * q ^ 3 := by
    rw [hq3]
    exact Nat.floor_le harg_nn
  have hM_gt : Real.sqrt 2 * q ^ 3 - 1 < (M : ℝ) := by
    rw [hq3]
    linarith only [Nat.lt_floor_add_one (Real.sqrt 2 * (N : ℝ) ^ (3 / 4 : ℝ))]
  have hq3_ge : (56.2 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq56 3
  have hM_14 : (1.4 : ℝ) * q ^ 3 < (M : ℝ) := by
    have h1 : (1 : ℝ) < (0.014 : ℝ) * q ^ 3 := by nlinarith only [hq3_ge]
    nlinarith only [hM_gt, hs2_lo, h1, hq3_ge]
  have hq3_pos : 0 < q ^ 3 := pow_pos hq_pos 3
  have hM_pos : 0 < (M : ℝ) := by nlinarith only [hM_14, hq3_pos]
  have hT_lt : T < (1.03 : ℝ) * (N : ℝ) := by
    have h1 : T ≤ q ^ 4 - 1 + Real.sqrt 2 * q ^ 3 := by
      have : T = q ^ 4 - 1 + (M : ℝ) := by simp only [T, hq4]
      linarith only [this, hM_le]
    have h2 : Real.sqrt 2 * q ^ 3 < (0.03 : ℝ) * q ^ 4 := by
      have h3 : Real.sqrt 2 < (0.03 : ℝ) * q := by linarith only [hs2_hi, hq56]
      have h4 : Real.sqrt 2 * q ^ 3 < ((0.03 : ℝ) * q) * q ^ 3 :=
        mul_lt_mul_of_pos_right h3 hq3_pos
      linarith only [h4, show ((0.03 : ℝ) * q) * q ^ 3 = (0.03 : ℝ) * q ^ 4 by ring]
    linarith only [h1, h2, hq4]
  have hR_gt : q / Real.sqrt 2 + 1 / 2 < R := by
    have hR_eq : R = ((N : ℝ) - 1) / (M : ℝ) + 1 := by
      simp only [R, T]
      field_simp [ne_of_gt hM_pos]
    rw [hR_eq]
    have hs2q3_pos : 0 < Real.sqrt 2 * q ^ 3 := mul_pos hs2_pos hq3_pos
    have hdiv : ((N : ℝ) - 1) / (Real.sqrt 2 * q ^ 3) ≤ ((N : ℝ) - 1) / (M : ℝ) :=
      div_le_div_of_nonneg_left (by linarith only [hN_ge]) hM_pos hM_le
    have hsplit : ((N : ℝ) - 1) / (Real.sqrt 2 * q ^ 3) =
        q / Real.sqrt 2 - 1 / (Real.sqrt 2 * q ^ 3) := by
      rw [← hq4]
      field_simp [ne_of_gt hq_pos, ne_of_gt hs2_pos]
    have htiny : 1 / (Real.sqrt 2 * q ^ 3) < 1 / 2 := by
      rw [div_lt_div_iff₀ hs2q3_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hs2_lo, hq3_ge]
    linarith only [hdiv, hsplit, htiny]
  have hR4 : (4 : ℝ) ≤ R := by
    have hdiv39 : (39 : ℝ) < q / Real.sqrt 2 := by
      rw [lt_div_iff₀ hs2_pos]
      linarith only [hq56, hs2_hi]
    linarith only [hR_gt, hdiv39]
  exact ⟨hM_14, hM_le, hM_gt, hT_lt, hR_gt, hR4⟩

/-- The function `x ↦ x^4 * exp(-(log 2 / √2) * x)` is antitone on `[56.2, ∞)`. -/
theorem antitoneOn_quartic_exp :
    AntitoneOn (fun x : ℝ ↦ x ^ 4 * Real.exp (-(Real.log 2 / Real.sqrt 2) * x)) (Ici 56.2) := by
  let c : ℝ := Real.log 2 / Real.sqrt 2
  have hc_gt : (4 / 9 : ℝ) < c := by
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_gt : (2 / 3 : ℝ) < Real.log 2 := by
      have h := two_div_log_two_lt_three
      rw [div_lt_iff₀ hlog_pos] at h
      linarith
    have hs2_lt : Real.sqrt 2 < (3 / 2 : ℝ) := lt_trans sqrt_two_bounds.2 (by norm_num)
    have hs2_pos : 0 < Real.sqrt 2 := lt_trans (by norm_num) sqrt_two_bounds.1
    rw [show c = Real.log 2 / Real.sqrt 2 from rfl, div_lt_div_iff₀ (by norm_num) hs2_pos]
    nlinarith
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 4 * Real.exp (-c * t))
      (x ^ 3 * Real.exp (-c * x) * (4 - c * x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
      simpa using hasDerivAt_pow 4 x
    have h2 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have hd := h1.fun_mul h2.exp
    refine hd.congr_deriv ?_
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 56.2) ?_ ?_ ?_
  · exact ((continuous_id.pow 4).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  · exact fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hderiv x).deriv]
    have hx_pos : 0 < x := by linarith only [hx]
    have hexp_pos : 0 < Real.exp (-c * x) := Real.exp_pos _
    have hfac : 4 - c * x ≤ 0 := by nlinarith only [hc_gt, hx]
    have hpre : 0 ≤ x ^ 3 * Real.exp (-c * x) := by positivity
    nlinarith only [hpre, hfac]

/-- Exponential error bound `205 * T * 2^(-R) < 0.003` for all `N ≥ 10^7`. -/
theorem eps_lt {N : ℕ} (hN : 10 ^ 7 ≤ N) :
    let M : ℕ := Nat.floor (Real.sqrt 2 * (N : ℝ) ^ (3 / 4 : ℝ))
    let T : ℝ := (N : ℝ) - 1 + (M : ℝ)
    let R : ℝ := T / (M : ℝ)
    205 * T * (2 : ℝ) ^ (-R) < (0.003 : ℝ) := by
  intro M T R
  have hN_ge : (10 ^ 7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  set q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
  obtain ⟨hq_pos, _, _, hq4⟩ := fourth_root_pows hN_pos
  change 0 < q at hq_pos
  change q ^ 4 = (N : ℝ) at hq4
  have hq56 : (56.2 : ℝ) ≤ q := fourth_root_ge hN
  obtain ⟨_, _, _, hT_lt, hR_gt, _⟩ := scale_bounds hN
  change T < (1.03 : ℝ) * (N : ℝ) at hT_lt
  change q / Real.sqrt 2 + 1 / 2 < R at hR_gt
  have hrpow_exp : ∀ x : ℝ, (2 : ℝ) ^ (-(x / Real.sqrt 2)) =
      Real.exp (-(Real.log 2 / Real.sqrt 2) * x) := fun x ↦ by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hmono : q ^ 4 * (2 : ℝ) ^ (-(q / Real.sqrt 2)) ≤
      (56.2 : ℝ) ^ 4 * (2 : ℝ) ^ (-((56.2 : ℝ) / Real.sqrt 2)) := by
    rw [hrpow_exp q, hrpow_exp 56.2]
    exact antitoneOn_quartic_exp (by simp : (56.2 : ℝ) ∈ Ici 56.2) hq56 hq56
  have h2R : (2 : ℝ) ^ (-R) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2)) := by
    have hsplit : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2)) =
        (2 : ℝ) ^ (-(q / Real.sqrt 2 + 1 / 2)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    rw [hsplit]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hR_gt])
  have h40 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-((56.2 : ℝ) / Real.sqrt 2)) ≤
      (2 : ℝ) ^ (-(40 : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hs2_hi := sqrt_two_bounds.2
    have hs2_pos : 0 < Real.sqrt 2 := lt_trans (by norm_num) sqrt_two_bounds.1
    have hdiv : (39.5 : ℝ) < 56.2 / Real.sqrt 2 := by
      rw [lt_div_iff₀ hs2_pos]
      linarith only [hs2_hi]
    linarith only [hdiv]
  have h2_40 : (2 : ℝ) ^ (-(40 : ℝ)) = ((2 : ℝ) ^ (40 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast]
    norm_num
  have hT_nn : 0 ≤ T := by
    simp only [T]
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith only [hN_ge, this]
  have hstep1 : 205 * T * (2 : ℝ) ^ (-R) <
      205 * ((1.03 : ℝ) * q ^ 4) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2))) := by
    have h1 : 205 * T * (2 : ℝ) ^ (-R) ≤
        205 * T * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2))) :=
      mul_le_mul_of_nonneg_left h2R (by linarith only [hT_nn])
    have h2 : 205 * T * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2))) <
        205 * ((1.03 : ℝ) * q ^ 4) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2))) := by
      have hpos : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2)) := by positivity
      rw [hq4]
      exact mul_lt_mul_of_pos_right (by linarith only [hT_lt]) hpos
    linarith only [h1, h2]
  have hstep2 :
      205 * ((1.03 : ℝ) * q ^ 4) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2))) ≤
      205 * (1.03 : ℝ) * (56.2 : ℝ) ^ 4 * ((2 : ℝ) ^ (40 : ℕ))⁻¹ := by
    have hrew1 :
        205 * ((1.03 : ℝ) * q ^ 4) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(q / Real.sqrt 2))) =
        (205 * (1.03 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) * (q ^ 4 * (2 : ℝ) ^ (-(q / Real.sqrt 2))) := by
      ring
    have hrew2 :
        (205 * (1.03 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
          ((56.2 : ℝ) ^ 4 * (2 : ℝ) ^ (-((56.2 : ℝ) / Real.sqrt 2))) =
        (205 * (1.03 : ℝ) * (56.2 : ℝ) ^ 4) *
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-((56.2 : ℝ) / Real.sqrt 2))) := by
      ring
    rw [hrew1]
    calc (205 * (1.03 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) * (q ^ 4 * (2 : ℝ) ^ (-(q / Real.sqrt 2)))
        ≤ (205 * (1.03 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
            ((56.2 : ℝ) ^ 4 * (2 : ℝ) ^ (-((56.2 : ℝ) / Real.sqrt 2))) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = (205 * (1.03 : ℝ) * (56.2 : ℝ) ^ 4) *
            ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-((56.2 : ℝ) / Real.sqrt 2))) := hrew2
      _ ≤ (205 * (1.03 : ℝ) * (56.2 : ℝ) ^ 4) * (2 : ℝ) ^ (-(40 : ℝ)) :=
          mul_le_mul_of_nonneg_left h40 (by norm_num)
      _ = 205 * (1.03 : ℝ) * (56.2 : ℝ) ^ 4 * ((2 : ℝ) ^ (40 : ℕ))⁻¹ := by rw [h2_40]
  have hnum : 205 * (1.03 : ℝ) * (56.2 : ℝ) ^ 4 * ((2 : ℝ) ^ (40 : ℕ))⁻¹ < (0.003 : ℝ) := by
    norm_num
  linarith only [hstep1, hstep2, hnum]
end SidonUpperBound
end

/-! ## SidonL2 (adapted from SidonUpperBound) -/

section
/-!
# Sidon $L^2(\Omega, \nu)$ Bounds and Cauchy–Schwarz

This file establishes Steps 1–3 of the proof of Theorem 1 together with the
elementary Erdős–Turán bound:
- **Erdős–Turán bound**: $|A| - 1 \le \sqrt{2N}$ for any Sidon set $A \subseteq \{1, \dots, N\}$.
- **Discriminant Cauchy–Schwarz** on $\Omega = [0, 1] \times [0, T]$ with weight $4r\,dr\,dx$.
- **Step 1 (Exact inner product)**: $\langle w, S \rangle_\nu = |A| M$.
- **Step 2 (Exact $\|S\|^2$ upper bound)**: $\|S\|_\nu^2 \le M^2 + \frac{4}{3}(|A| - 1)M + \frac{1}{3}$.
- **Step 3 (Exact $\|w\|^2$ upper bound)**: $\|w\|_\nu^2 \le N - 1 + \frac{2}{3}M + 205\,T \cdot 2^{-R}$.
-/


open MeasureTheory Set Filter

namespace SidonUpperBound

/-! ### Finite-sum interval integral helpers -/

theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, g i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    convert h1.add h2 using 1
    ext x
    rw [Finset.sum_insert hi]

theorem integral_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in a..b, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := intervalIntegrable_finset_sum s g (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    have hcongr : (∫ x in a..b, ∑ j ∈ insert i s, g j x) =
        ∫ x in a..b, (g i x + ∑ j ∈ s, g j x) :=
      intervalIntegral.integral_congr fun x _ ↦ Finset.sum_insert hi
    rw [hcongr, intervalIntegral.integral_add h1 h2, Finset.sum_insert hi,
      ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))]

/-! ### Elementary Erdős–Turán Bound -/

/-- In a Sidon set `A ⊆ ℕ`, positive differences uniquely determine ordered pairs. -/
theorem isSidon_diff_injOn {A : Finset ℕ} (hS : IsSidon (A : Set ℕ)) :
    Set.InjOn (fun p : ℕ × ℕ ↦ p.2 - p.1)
      (((A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 < p.2) : Set (ℕ × ℕ)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  dsimp only at heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
  have hsum : p₁.2 + p₂.1 = p₂.2 + p₁.1 := by omega
  rcases hS p₁.2 hp₁.1.2 p₂.2 hp₂.1.2 p₂.1 hp₂.1.1 p₁.1 hp₁.1.1 hsum with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext h2.symm h1
  · omega

/-- Number of strictly ordered pairs in a finite set `A : Finset ℕ`. -/
theorem two_mul_card_lt_pairs (A : Finset ℕ) :
    2 * ((A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 < p.2).card = A.card * (A.card - 1) := by
  let P1 := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 < p.2
  let P2 := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.2 < p.1
  let P0 := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 = p.2
  have hcard_swap : P2.card = P1.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun p hp ↦ ?_)
    · simp only [P1, P2, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [P1, P2, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hcard_diag : P0.card = A.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun a ha ↦ ?_)
    · simp only [P0, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · simp only [P0, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      exact Prod.ext h (by omega)
    · refine ⟨(a, a), ?_, rfl⟩
      simp [P0, ha]
  have hunion : A ×ˢ A = P1 ∪ (P2 ∪ P0) := by
    ext ⟨a, b⟩
    simp only [P1, P2, P0, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr (Or.inr ⟨h, heq⟩)
      · exact Or.inr (Or.inl ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj1 : Disjoint P1 (P2 ∪ P0) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P1, P2, P0, Finset.mem_union, Finset.mem_filter] at hp1 hp2
    rcases hp2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hdisj2 : Disjoint P2 P0 := by
    rw [Finset.disjoint_left]
    intro p hp2 hp0
    simp only [P2, P0, Finset.mem_filter] at hp2 hp0
    omega
  have htot : A.card * A.card = P1.card + (P2.card + P0.card) := by
    rw [← Finset.card_product, hunion, Finset.card_union_of_disjoint hdisj1,
      Finset.card_union_of_disjoint hdisj2]
  rw [hcard_swap, hcard_diag] at htot
  have hmul : A.card * (A.card - 1) = A.card * A.card - A.card := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  change 2 * P1.card = A.card * (A.card - 1)
  omega

/-- Elementary Erdős–Turán bound: any Sidon subset `A ⊆ {1, ..., N}` satisfies
`|A| - 1 ≤ √(2N)`. -/
theorem erdos_turan_bound {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) - 1 ≤ Real.sqrt (2 * (N : ℝ)) := by
  let P := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 < p.2
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ ↦ p.2 - p.1) (P : Set (ℕ × ℕ))
      ((Finset.Icc 1 N : Finset ℕ) : Set ℕ) := by
    intro p hp
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    have hb := Finset.mem_Icc.mp (hA hp.1.2)
    omega
  have hP_le : P.card ≤ N := by
    have h1 := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.2 - p.1) hmaps
      (isSidon_diff_injOn hS)
    simpa [Nat.card_Icc] using h1
  have hquad : A.card * (A.card - 1) ≤ 2 * N := by
    have h2 : 2 * P.card = A.card * (A.card - 1) := two_mul_card_lt_pairs A
    omega
  by_cases h0 : A.card = 0
  · rw [h0]
    simp only [Nat.cast_zero, zero_sub]
    linarith [Real.sqrt_nonneg (2 * (N : ℝ))]
  have h1 : 1 ≤ A.card := Nat.pos_of_ne_zero h0
  have hsq_nat : (A.card - 1) * (A.card - 1) ≤ 2 * N :=
    le_trans (Nat.mul_le_mul_right (A.card - 1) (Nat.sub_le A.card 1)) hquad
  have hsq_real : ((A.card : ℝ) - 1) ^ 2 ≤ 2 * (N : ℝ) := by
    have hcast : ((A.card - 1 : ℕ) : ℝ) = (A.card : ℝ) - 1 := by
      rw [Nat.cast_sub h1]
      norm_num
    have hle : (((A.card - 1) * (A.card - 1) : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
      exact_mod_cast hsq_nat
    push_cast at hle
    rw [hcast] at hle
    nlinarith
  have hsqrt_sq : Real.sqrt (2 * (N : ℝ)) ^ 2 = 2 * (N : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_nonneg _
  nlinarith

/-! ### Inner product $\langle g, h \rangle_\nu$ and Discriminant Cauchy–Schwarz -/

/-- Weighted inner product `⟨g, h⟩_ν = ∫_0^1 4r (∫_0^T g(r, x) h(r, x) dx) dr`. -/
noncomputable def innerNu (T : ℝ) (g h : ℝ → ℝ → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, 4 * r * (∫ x in (0 : ℝ)..T, g r x * h r x)

/-- Elementary 5-line discriminant lemma: if `A + 2tB + t^2 C ≥ 0` for all `t`, then `B^2 ≤ A C`. -/
theorem quadratic_discriminant_le {A B C : ℝ}
    (h : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C) : B ^ 2 ≤ A * C := by
  by_cases hC : C = 0
  · subst hC
    by_cases hB : B = 0
    · simp [hB]
    · exfalso
      have hbad := h (-(A + 1) / (2 * B))
      have hne : 2 * B ≠ 0 := mul_ne_zero (by norm_num) hB
      have hcalc : A + 2 * (-(A + 1) / (2 * B)) * B + (-(A + 1) / (2 * B)) ^ 2 * 0 = -1 := by
        field_simp [hne]
        ring
      linarith
  · have hC_pos : 0 < C := by
      by_contra hle
      push Not at hle
      have hC_neg : C < 0 := lt_of_le_of_ne hle hC
      let t : ℝ := max 1 ((|A| + 2 * |B| + 1) / (-C))
      have ht1 : 1 ≤ t := le_max_left _ _
      have ht2 : (|A| + 2 * |B| + 1) / (-C) ≤ t := le_max_right _ _
      have h1 : |A| + 2 * |B| + 1 ≤ (-C) * t := by
        have := (div_le_iff₀ (by linarith : 0 < -C)).mp ht2
        linarith
      have h2 : (|A| + 2 * |B| + 1) * t ≤ (-C) * t ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ t)
        linarith [show (-C) * t * t = (-C) * t ^ 2 by ring]
      have h3 := h t
      have hA_le : A ≤ |A| * t := by
        have hA1 : A ≤ |A| := le_abs_self A
        have hA2 : |A| ≤ |A| * t := by nlinarith [abs_nonneg A, ht1]
        linarith
      have hB_le : 2 * t * B ≤ 2 * |B| * t := by
        have : B ≤ |B| := le_abs_self B
        nlinarith [ht1]
      linarith [hA_le, hB_le, h2, h3, ht1]
    have hmin := h (-B / C)
    have hcalc : (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
      field_simp [ne_of_gt hC_pos]
      ring
    have hmul : 0 ≤ (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C :=
      mul_nonneg hmin (le_of_lt hC_pos)
    linarith

/-- Cauchy–Schwarz for `innerNu`: `⟨g, h⟩_ν^2 ≤ ⟨g, g⟩_ν ⟨h, h⟩_ν`. -/
theorem innerNu_cauchy_schwarz {T : ℝ} (hT : 0 ≤ T) {g h : ℝ → ℝ → ℝ}
    (hgg_x : ∀ r ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun x ↦ g r x * g r x) volume 0 T)
    (hgh_x : ∀ r ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun x ↦ g r x * h r x) volume 0 T)
    (hhh_x : ∀ r ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun x ↦ h r x * h r x) volume 0 T)
    (hgg_r : IntervalIntegrable (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, g r x * g r x) volume 0 1)
    (hgh_r : IntervalIntegrable (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, g r x * h r x) volume 0 1)
    (hhh_r : IntervalIntegrable (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, h r x * h r x) volume 0 1) :
    innerNu T g h ^ 2 ≤ innerNu T g g * innerNu T h h := by
  refine quadratic_discriminant_le fun t ↦ ?_
  have hcomb : innerNu T g g + 2 * t * innerNu T g h + t ^ 2 * innerNu T h h =
      ∫ r in (0 : ℝ)..1,
        (4 * r * (∫ x in (0 : ℝ)..T, g r x * g r x) +
         2 * t * (4 * r * (∫ x in (0 : ℝ)..T, g r x * h r x)) +
         t ^ 2 * (4 * r * (∫ x in (0 : ℝ)..T, h r x * h r x))) := by
    unfold innerNu
    rw [intervalIntegral.integral_add (hgg_r.add (hgh_r.const_mul (2 * t))) (hhh_r.const_mul (t ^ 2)),
      intervalIntegral.integral_add hgg_r (hgh_r.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hcomb]
  refine intervalIntegral.integral_nonneg (by norm_num) fun r hr ↦ ?_
  have hinner :
      (∫ x in (0 : ℝ)..T, g r x * g r x) +
      2 * t * (∫ x in (0 : ℝ)..T, g r x * h r x) +
      t ^ 2 * (∫ x in (0 : ℝ)..T, h r x * h r x) =
      ∫ x in (0 : ℝ)..T, (g r x + t * h r x) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hgg_x r hr) ((hgh_x r hr).const_mul (2 * t)),
      ← intervalIntegral.integral_add ((hgg_x r hr).add ((hgh_x r hr).const_mul (2 * t)))
        ((hhh_x r hr).const_mul (t ^ 2))]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  have hsq_nn : 0 ≤ ∫ x in (0 : ℝ)..T, (g r x + t * h r x) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun x _ ↦ sq_nonneg _
  have hrew : 4 * r * (∫ x in (0 : ℝ)..T, g r x * g r x) +
      2 * t * (4 * r * (∫ x in (0 : ℝ)..T, g r x * h r x)) +
      t ^ 2 * (4 * r * (∫ x in (0 : ℝ)..T, h r x * h r x)) =
      4 * r * ((∫ x in (0 : ℝ)..T, g r x * g r x) +
        2 * t * (∫ x in (0 : ℝ)..T, g r x * h r x) +
        t ^ 2 * (∫ x in (0 : ℝ)..T, h r x * h r x)) := by ring
  rw [hrew, hinner]
  exact mul_nonneg (by linarith [hr.1]) hsq_nn

/-! ### Definitions of $S_r$, $w_r$, and $G$ -/

/-- Smoothed indicator sum `S_r(x) = ∑_{a ∈ A} f_r((x - (a - 1)) / M)`. -/
noncomputable def sidonS (A : Finset ℕ) (M : ℝ) (r x : ℝ) : ℝ :=
  ∑ a ∈ A, f r ((x - ((a : ℝ) - 1)) / M)

/-- Dual boundary weight `w_r(x) = ψ_r(x / M) + ψ_r((T - x) / M) - r`. -/
noncomputable def sidonW (M T : ℝ) (r x : ℝ) : ℝ :=
  psi r (x / M) + psi r ((T - x) / M) - r

/-- Autocorrelation kernel `G(u) = (2/3)(2 - 3|u| + |u|^3)` for `|u| ≤ 1`, else `0`. -/
noncomputable def kernelG (u : ℝ) : ℝ :=
  if |u| ≤ 1 then (2 / 3 : ℝ) * (2 - 3 * |u| + |u| ^ 3) else 0

theorem kernelG_nonneg (u : ℝ) : 0 ≤ kernelG u := by
  unfold kernelG
  split_ifs with h
  · have hfac : 2 - 3 * |u| + |u| ^ 3 = (1 - |u|) ^ 2 * (2 + |u|) := by ring
    rw [hfac]
    have h1 : 0 ≤ (1 - |u|) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 2 + |u| := by linarith [abs_nonneg u]
    positivity
  · exact le_rfl

theorem kernelG_even (u : ℝ) : kernelG (-u) = kernelG u := by
  simp [kernelG, abs_neg]

theorem kernelG_zero : kernelG 0 = 4 / 3 := by
  simp [kernelG]
  norm_num

/-! ### Integrability helpers for `sidonW` and `sidonS` -/

theorem measurable_sidonW (M T r : ℝ) : Measurable (sidonW M T r) :=
  (((measurable_psi r).comp (measurable_id.div_const M)).add
    ((measurable_psi r).comp ((measurable_const.sub measurable_id).div_const M))).sub
    measurable_const

theorem measurable_atomF (a : ℕ) (M r : ℝ) :
    Measurable (fun x : ℝ ↦ f r ((x - ((a : ℝ) - 1)) / M)) :=
  (measurable_f r).comp ((measurable_id.sub measurable_const).div_const M)

theorem abs_sidonW_le {M T r x hi lo : ℝ} (hM : 0 < M) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    |sidonW M T r x| ≤
      (U (hi / M - (1 - r) / 2) + U (hi / M - (1 + r) / 2)) +
      (U ((T - lo) / M - (1 - r) / 2) + U ((T - lo) / M - (1 + r) / 2)) + |r| := by
  have h1 : |psi r (x / M)| ≤ U (hi / M - (1 - r) / 2) + U (hi / M - (1 + r) / 2) :=
    abs_psi_le_bound (div_le_div_of_nonneg_right hhi (le_of_lt hM))
  have h2 : |psi r ((T - x) / M)| ≤
      U ((T - lo) / M - (1 - r) / 2) + U ((T - lo) / M - (1 + r) / 2) :=
    abs_psi_le_bound (div_le_div_of_nonneg_right (by linarith) (le_of_lt hM))
  unfold sidonW
  have ht1 := abs_sub (psi r (x / M) + psi r ((T - x) / M)) r
  have ht2 := abs_add_le (psi r (x / M)) (psi r ((T - x) / M))
  linarith

theorem intervalIntegrable_w_mul_atom {M T r p q : ℝ} (hM : 0 < M) (a : ℕ) :
    IntervalIntegrable (fun x ↦ sidonW M T r x * f r ((x - ((a : ℝ) - 1)) / M)) volume p q := by
  set hi := max p q
  set lo := min p q
  refine intervalIntegrable_of_measurable_bounded
    ((measurable_sidonW M T r).mul (measurable_atomF a M r))
    (C := (U (hi / M - (1 - r) / 2) + U (hi / M - (1 + r) / 2)) +
      (U ((T - lo) / M - (1 - r) / 2) + U ((T - lo) / M - (1 + r) / 2)) + |r|)
    fun x hx ↦ ?_
  have hx_le : x ≤ hi := (mem_uIcc.mp hx).elim (fun h ↦ le_trans h.2 (le_max_right p q))
    (fun h ↦ le_trans h.2 (le_max_left p q))
  have hx_ge : lo ≤ x := (mem_uIcc.mp hx).elim (fun h ↦ le_trans (min_le_left p q) h.1)
    (fun h ↦ le_trans (min_le_right p q) h.1)
  have hf_le : |f r ((x - ((a : ℝ) - 1)) / M)| ≤ 1 := by unfold f; split_ifs <;> norm_num
  rw [abs_mul]
  calc |sidonW M T r x| * |f r ((x - ((a : ℝ) - 1)) / M)| ≤ |sidonW M T r x| * 1 :=
        mul_le_mul_of_nonneg_left hf_le (abs_nonneg _)
    _ = |sidonW M T r x| := mul_one _
    _ ≤ _ := abs_sidonW_le hM hx_ge hx_le

theorem intervalIntegrable_atom_mul_atom (a b : ℕ) (M r p q : ℝ) :
    IntervalIntegrable
      (fun x ↦ f r ((x - ((a : ℝ) - 1)) / M) * f r ((x - ((b : ℝ) - 1)) / M)) volume p q := by
  refine intervalIntegrable_of_measurable_bounded
    ((measurable_atomF a M r).mul (measurable_atomF b M r)) (C := 1) fun x _ ↦ ?_
  have h1 : |f r ((x - ((a : ℝ) - 1)) / M)| ≤ 1 := by unfold f; split_ifs <;> norm_num
  have h2 : |f r ((x - ((b : ℝ) - 1)) / M)| ≤ 1 := by unfold f; split_ifs <;> norm_num
  rw [abs_mul]
  have := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  linarith

theorem intervalIntegrable_w_sq {M T r p q : ℝ} (hM : 0 < M) :
    IntervalIntegrable (fun x ↦ sidonW M T r x * sidonW M T r x) volume p q := by
  set hi := max p q
  set lo := min p q
  set C := (U (hi / M - (1 - r) / 2) + U (hi / M - (1 + r) / 2)) +
    (U ((T - lo) / M - (1 - r) / 2) + U ((T - lo) / M - (1 + r) / 2)) + |r|
  refine intervalIntegrable_of_measurable_bounded
    ((measurable_sidonW M T r).mul (measurable_sidonW M T r)) (C := C * C) fun x hx ↦ ?_
  have hx_le : x ≤ hi := (mem_uIcc.mp hx).elim (fun h ↦ le_trans h.2 (le_max_right p q))
    (fun h ↦ le_trans h.2 (le_max_left p q))
  have hx_ge : lo ≤ x := (mem_uIcc.mp hx).elim (fun h ↦ le_trans (min_le_left p q) h.1)
    (fun h ↦ le_trans (min_le_right p q) h.1)
  have hw := abs_sidonW_le (M := M) (T := T) (r := r) hM hx_ge hx_le
  rw [abs_mul]
  exact mul_le_mul hw hw (abs_nonneg _) (le_trans (abs_nonneg _) hw)

/-! ### Step 1: Exact Inner Product $\langle w, S \rangle_\nu = |A| M$ -/

theorem integral_f_eq_r {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ t in (0 : ℝ)..1, f r t = r := by
  set a : ℝ := (1 - r) / 2 with ha_def
  set b : ℝ := (1 + r) / 2 with hb_def
  have ha0 : 0 ≤ a := by linarith [ha_def]
  have hab : a ≤ b := by linarith [ha_def, hb_def]
  have hb1 : b ≤ 1 := by linarith [hb_def]
  have hint : ∀ p q : ℝ, IntervalIntegrable (f r) volume p q := fun p q ↦
    intervalIntegrable_of_measurable_bounded (measurable_f r) (C := 1) fun t _ ↦ by
      unfold f; split_ifs <;> norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b 1)]
  have h1 : ∫ t in (0 : ℝ)..a, f r t = 0 := by
    have hne : ∀ᵐ t ∂volume, t ≠ a := by rw [ae_iff]; simp
    have hc : ∫ t in (0 : ℝ)..a, f r t = ∫ _t in (0 : ℝ)..a, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with t hta ht
      rw [uIoc_of_le ha0] at ht
      exact f_of_lt (by linarith [lt_of_le_of_ne ht.2 hta, ha_def])
    rw [hc, intervalIntegral.integral_zero]
  have h3 : ∫ t in b..1, f r t = 0 := by
    have hc : ∫ t in b..1, f r t = ∫ _t in b..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [uIoc_of_le hb1] at ht
      exact f_of_gt (by linarith [ht.1, hb_def])
    rw [hc, intervalIntegral.integral_zero]
  have h2 : ∫ t in a..b, f r t = b - a := by
    have hc : ∫ t in a..b, f r t = ∫ _t in a..b, (1 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hab] at ht
        exact f_of_mem (by linarith [ht.1, ha_def]) (by linarith [ht.2, hb_def])
    rw [hc]
    simp
  rw [h1, h2, h3]
  linarith [ha_def, hb_def]

/-- Inner `x`-integral of `w_r(x) * f_r((x - (a - 1))/M)` for `r ∈ [0, 1]`. -/
theorem single_atom_inner_x {N : ℕ} {M r : ℝ} (hM : 0 < M)
    (hr : r ∈ Icc (0 : ℝ) 1) {a : ℕ} (ha : a ∈ Finset.Icc 1 N) :
    let T : ℝ := (N : ℝ) - 1 + M
    let a' : ℝ := (a : ℝ) - 1
    (∫ x in (0 : ℝ)..T, sidonW M T r x * f r ((x - a') / M)) =
      M * (H (a' / M) r + H (((N : ℝ) - 1 - a') / M) r - r ^ 2) := by
  intro T a'
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have haN : a ≤ N := (Finset.mem_Icc.mp ha).2
  have ha'_nn : 0 ≤ a' := by
    have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    linarith [show a' = (a : ℝ) - 1 from rfl]
  have ha'_le : a' ≤ (N : ℝ) - 1 := by
    have h1 : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast haN
    linarith [show a' = (a : ℝ) - 1 from rfl]
  have hT_ge : a' + M ≤ T := by simp only [T]; linarith
  have hint_wf : ∀ p q : ℝ,
      IntervalIntegrable (fun x ↦ sidonW M T r x * f r ((x - a') / M)) volume p q :=
    fun p q ↦ intervalIntegrable_w_mul_atom hM a
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_wf 0 a') (hint_wf a' T),
    ← intervalIntegral.integral_add_adjacent_intervals (hint_wf a' (a' + M)) (hint_wf (a' + M) T)]
  have hzero1 : ∫ x in (0 : ℝ)..a', sidonW M T r x * f r ((x - a') / M) = 0 := by
    have hne : ∀ᵐ x ∂volume, x ≠ a' := by rw [ae_iff]; simp
    have hc : ∫ x in (0 : ℝ)..a', sidonW M T r x * f r ((x - a') / M) =
        ∫ _x in (0 : ℝ)..a', (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with x hxa hx
      rw [uIoc_of_le ha'_nn] at hx
      have hlt : (x - a') / M < (1 - r) / 2 := by
        have hneg : (x - a') / M < 0 :=
          div_neg_of_neg_of_pos (by linarith [lt_of_le_of_ne hx.2 hxa]) hM
        linarith [hr.2]
      rw [f_of_lt hlt, mul_zero]
    rw [hc, intervalIntegral.integral_zero]
  have hzero2 : ∫ x in (a' + M)..T, sidonW M T r x * f r ((x - a') / M) = 0 := by
    have hc : ∫ x in (a' + M)..T, sidonW M T r x * f r ((x - a') / M) =
        ∫ _x in (a' + M)..T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [uIoc_of_le hT_ge] at hx
      have hgt : (1 + r) / 2 < (x - a') / M := by
        have h1 : 1 < (x - a') / M := (one_lt_div hM).mpr (by linarith [hx.1])
        linarith [hr.2]
      rw [f_of_gt hgt, mul_zero]
    rw [hc, intervalIntegral.integral_zero]
  have hmid : ∫ x in a'..(a' + M), sidonW M T r x * f r ((x - a') / M) =
      M * (H (a' / M) r + H (((N : ℝ) - 1 - a') / M) r - r ^ 2) := by
    have hchg : ∫ t in (0 : ℝ)..1, sidonW M T r (M * t + a') * f r ((M * t + a' - a') / M) =
        M⁻¹ * ∫ x in a'..(a' + M), sidonW M T r x * f r ((x - a') / M) := by
      have h1 := intervalIntegral.integral_comp_mul_add
        (fun x ↦ sidonW M T r x * f r ((x - a') / M)) (ne_of_gt hM) a' (a := (0 : ℝ)) (b := 1)
      have hb0 : M * 0 + a' = a' := by ring
      have hb1 : M * 1 + a' = a' + M := by ring
      rw [hb0, hb1, smul_eq_mul] at h1
      exact h1
    have hM_eq : ∫ x in a'..(a' + M), sidonW M T r x * f r ((x - a') / M) =
        M * ∫ t in (0 : ℝ)..1, sidonW M T r (M * t + a') * f r t := by
      have hsimp : ∫ t in (0 : ℝ)..1, sidonW M T r (M * t + a') * f r ((M * t + a' - a') / M) =
          ∫ t in (0 : ℝ)..1, sidonW M T r (M * t + a') * f r t := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        congr 2
        field_simp [ne_of_gt hM]
        ring
      rw [hsimp] at hchg
      have := congrArg (M * ·) hchg
      field_simp [ne_of_gt hM] at this
      linarith
    rw [hM_eq]
    congr 1
    have harg1 : ∀ t : ℝ, (M * t + a') / M = a' / M + t := fun t ↦ by
      field_simp [ne_of_gt hM]
      ring
    have harg2 : ∀ t : ℝ, (T - (M * t + a')) / M = ((N : ℝ) - 1 - a') / M + (1 - t) := fun t ↦ by
      simp only [T]
      field_simp [ne_of_gt hM]
      ring
    have hint1 : IntervalIntegrable (fun t ↦ psi r (a' / M + t) * f r t) volume 0 1 := by
      refine intervalIntegrable_of_measurable_bounded
        (((measurable_psi r).comp (measurable_const.add measurable_id)).mul (measurable_f r))
        (C := U (a' / M + 1 - (1 - r) / 2) + U (a' / M + 1 - (1 + r) / 2)) fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num)] at ht
      have hf1 : |f r t| ≤ 1 := by unfold f; split_ifs <;> norm_num
      rw [abs_mul]
      calc |psi r (a' / M + t)| * |f r t| ≤ |psi r (a' / M + t)| * 1 :=
            mul_le_mul_of_nonneg_left hf1 (abs_nonneg _)
        _ = |psi r (a' / M + t)| := mul_one _
        _ ≤ _ := abs_psi_le_bound (by linarith [ht.2])
    have hint2 : IntervalIntegrable
        (fun t ↦ psi r (((N : ℝ) - 1 - a') / M + (1 - t)) * f r t) volume 0 1 := by
      refine intervalIntegrable_of_measurable_bounded
        (((measurable_psi r).comp (measurable_const.add (measurable_const.sub measurable_id))).mul
          (measurable_f r))
        (C := U (((N : ℝ) - 1 - a') / M + 1 - (1 - r) / 2) +
          U (((N : ℝ) - 1 - a') / M + 1 - (1 + r) / 2)) fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num)] at ht
      have hf1 : |f r t| ≤ 1 := by unfold f; split_ifs <;> norm_num
      rw [abs_mul]
      calc |psi r (((N : ℝ) - 1 - a') / M + (1 - t))| * |f r t|
          ≤ |psi r (((N : ℝ) - 1 - a') / M + (1 - t))| * 1 :=
            mul_le_mul_of_nonneg_left hf1 (abs_nonneg _)
        _ = |psi r (((N : ℝ) - 1 - a') / M + (1 - t))| := mul_one _
        _ ≤ _ := abs_psi_le_bound (by linarith [ht.1])
    have hint3 : IntervalIntegrable (fun t ↦ r * f r t) volume 0 1 :=
      (intervalIntegrable_of_measurable_bounded (measurable_f r) (C := 1) fun t _ ↦ by
        unfold f; split_ifs <;> norm_num).const_mul r
    have hcongr : ∫ t in (0 : ℝ)..1, sidonW M T r (M * t + a') * f r t =
        ∫ t in (0 : ℝ)..1,
          ((psi r (a' / M + t) * f r t +
            psi r (((N : ℝ) - 1 - a') / M + (1 - t)) * f r t) - r * f r t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      unfold sidonW
      rw [harg1 t, harg2 t]
      ring
    rw [hcongr, intervalIntegral.integral_sub (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, integral_f_eq_r hr.1 hr.2,
      integral_psi_mul_f hr.1 hr.2 (a' / M)]
    have hsym : ∫ t in (0 : ℝ)..1, psi r (((N : ℝ) - 1 - a') / M + (1 - t)) * f r t =
        H (((N : ℝ) - 1 - a') / M) r := by
      have hc := intervalIntegral.integral_comp_sub_left
        (fun u ↦ psi r (((N : ℝ) - 1 - a') / M + u) * f r u) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      have h0 : (1 : ℝ) - 1 = 0 := by norm_num
      have h1 : (1 : ℝ) - 0 = 1 := by norm_num
      rw [h0, h1] at hc
      have hcon : ∫ t in (0 : ℝ)..1, psi r (((N : ℝ) - 1 - a') / M + (1 - t)) * f r t =
          ∫ t in (0 : ℝ)..1, psi r (((N : ℝ) - 1 - a') / M + (1 - t)) * f r (1 - t) :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [f_symm]
      rw [hcon, hc, integral_psi_mul_f hr.1 hr.2]
    rw [hsym]
    ring
  rw [hzero1, hzero2, hmid]
  ring

theorem single_atom_inner_r_integrable {N : ℕ} {M : ℝ} (hM : 0 < M)
    {a : ℕ} (ha : a ∈ Finset.Icc 1 N) :
    let T : ℝ := (N : ℝ) - 1 + M
    IntervalIntegrable
      (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonW M T r x * f r ((x - ((a : ℝ) - 1)) / M))
      volume 0 1 := by
  intro T
  set a' : ℝ := (a : ℝ) - 1
  have hcont : Continuous (fun r : ℝ ↦
      4 * r * (M * (H (a' / M) r + H (((N : ℝ) - 1 - a') / M) r - r ^ 2))) :=
    (continuous_const.mul continuous_id).mul (continuous_const.mul
      (((continuous_H.comp (continuous_const.prodMk continuous_id)).add
        (continuous_H.comp (continuous_const.prodMk continuous_id))).sub (continuous_id.pow 2)))
  refine (hcont.intervalIntegrable 0 1).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [uIoc_of_le (by norm_num)] at hr
  rw [single_atom_inner_x hM ⟨le_of_lt hr.1, hr.2⟩ ha]

theorem single_atom_inner {N : ℕ} {M : ℝ} (hM : 0 < M)
    {a : ℕ} (ha : a ∈ Finset.Icc 1 N) :
    let T : ℝ := (N : ℝ) - 1 + M
    (∫ r in (0 : ℝ)..1, 4 * r *
      ∫ x in (0 : ℝ)..T, sidonW M T r x * f r ((x - ((a : ℝ) - 1)) / M)) = M := by
  intro T
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have haN : a ≤ N := (Finset.mem_Icc.mp ha).2
  set a' : ℝ := (a : ℝ) - 1
  have ha'_nn : 0 ≤ a' := by
    have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    linarith [show a' = (a : ℝ) - 1 from rfl]
  have ha'_le : a' ≤ (N : ℝ) - 1 := by
    have h1 : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast haN
    linarith [show a' = (a : ℝ) - 1 from rfl]
  have hcongr_r : ∫ r in (0 : ℝ)..1, 4 * r *
      (∫ x in (0 : ℝ)..T, sidonW M T r x * f r ((x - a') / M)) =
      M * ∫ r in (0 : ℝ)..1, (4 * r * H (a' / M) r + 4 * r * H (((N : ℝ) - 1 - a') / M) r -
        4 * r ^ 3) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hr
    rw [single_atom_inner_x hM hr ha]
    ring
  have hint_H1 : IntervalIntegrable (fun r : ℝ ↦ 4 * r * H (a' / M) r) volume 0 1 :=
    ((continuous_const.mul continuous_id : Continuous fun r : ℝ ↦ 4 * r).mul
      (continuous_H.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
  have hint_H2 : IntervalIntegrable (fun r : ℝ ↦ 4 * r * H (((N : ℝ) - 1 - a') / M) r) volume 0 1 :=
    ((continuous_const.mul continuous_id : Continuous fun r : ℝ ↦ 4 * r).mul
      (continuous_H.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
  have hint_r3 : IntervalIntegrable (fun r : ℝ ↦ 4 * r ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun r : ℝ ↦ 4 * r ^ 3).intervalIntegrable 0 1
  have hPhi1 : ∫ r in (0 : ℝ)..1, 4 * r * H (a' / M) r = 1 := by
    calc (∫ r in (0 : ℝ)..1, 4 * r * H (a' / M) r)
        = Phi (a' / M) := by
          unfold Phi
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le (by norm_num)] at hr
          rw [integral_psi_mul_f hr.1 hr.2]
      _ = 1 := Phi_eq_one (div_nonneg ha'_nn (le_of_lt hM))
  have hPhi2 : ∫ r in (0 : ℝ)..1, 4 * r * H (((N : ℝ) - 1 - a') / M) r = 1 := by
    calc (∫ r in (0 : ℝ)..1, 4 * r * H (((N : ℝ) - 1 - a') / M) r)
        = Phi (((N : ℝ) - 1 - a') / M) := by
          unfold Phi
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le (by norm_num)] at hr
          rw [integral_psi_mul_f hr.1 hr.2]
      _ = 1 := Phi_eq_one (div_nonneg (by linarith) (le_of_lt hM))
  have h4r3 : ∫ r in (0 : ℝ)..1, 4 * r ^ 3 = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [hcongr_r, intervalIntegral.integral_sub (hint_H1.add hint_H2) hint_r3,
    intervalIntegral.integral_add hint_H1 hint_H2, hPhi1, hPhi2, h4r3]
  ring

/-- **Step 1.** Exact inner product `⟨w, S⟩_ν = |A| * M`. -/
theorem innerNu_w_S {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    {M : ℝ} (hM : 0 < M) :
    let T : ℝ := (N : ℝ) - 1 + M
    innerNu T (sidonW M T) (sidonS A M) = (A.card : ℝ) * M := by
  intro T
  unfold innerNu sidonS
  have hinner : ∀ r : ℝ,
      4 * r * (∫ x in (0 : ℝ)..T, sidonW M T r x * ∑ a ∈ A, f r ((x - ((a : ℝ) - 1)) / M)) =
      ∑ a ∈ A, 4 * r * (∫ x in (0 : ℝ)..T, sidonW M T r x * f r ((x - ((a : ℝ) - 1)) / M)) := by
    intro r
    have hmul : (fun x ↦ sidonW M T r x * ∑ a ∈ A, f r ((x - ((a : ℝ) - 1)) / M)) =
        fun x ↦ ∑ a ∈ A, sidonW M T r x * f r ((x - ((a : ℝ) - 1)) / M) := by
      ext x
      rw [Finset.mul_sum]
    rw [hmul, integral_finset_sum A _ (fun a _ ↦ intervalIntegrable_w_mul_atom hM a),
      Finset.mul_sum]
  simp_rw [hinner]
  rw [integral_finset_sum A _ (fun a ha ↦ single_atom_inner_r_integrable hM (hA ha))]
  have hsum : ∑ a ∈ A, (∫ r in (0 : ℝ)..1, 4 * r *
      ∫ x in (0 : ℝ)..T, sidonW M T r x * f r ((x - ((a : ℝ) - 1)) / M)) = ∑ _a ∈ A, M :=
    Finset.sum_congr rfl fun a ha ↦ single_atom_inner hM (hA ha)
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

/-! ### Step 2: Exact Upper Bound on $\|S\|_{L^2(\nu)}^2$ -/

/-- Overlap integral of two shifted boxcar indicators on `[0, T]`. -/
theorem overlap_integral_x {N : ℕ} {M r : ℝ} (hM : 0 < M) (hr : r ∈ Icc (0 : ℝ) 1)
    {a b : ℕ} (ha : a ∈ Finset.Icc 1 N) (hb : b ∈ Finset.Icc 1 N) :
    let T : ℝ := (N : ℝ) - 1 + M
    (∫ x in (0 : ℝ)..T, f r ((x - ((a : ℝ) - 1)) / M) * f r ((x - ((b : ℝ) - 1)) / M)) =
      M * max 0 (r - |((b : ℝ) - (a : ℝ)) / M|) := by
  intro T
  set a' : ℝ := (a : ℝ) - 1 with ha'_def
  set b' : ℝ := (b : ℝ) - 1 with hb'_def
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have haN : a ≤ N := (Finset.mem_Icc.mp ha).2
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
  have hbN : b ≤ N := (Finset.mem_Icc.mp hb).2
  have ha'_nn : 0 ≤ a' := by
    have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    linarith [ha'_def]
  have ha'_le : a' ≤ (N : ℝ) - 1 := by
    have h1 : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast haN
    linarith [ha'_def]
  have hb'_nn : 0 ≤ b' := by
    have h1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    linarith [hb'_def]
  have hb'_le : b' ≤ (N : ℝ) - 1 := by
    have h1 : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbN
    linarith [hb'_def]
  set lo : ℝ := max a' b' + (1 - r) / 2 * M with hlo_def
  set hi : ℝ := min a' b' + (1 + r) / 2 * M with hhi_def
  have hprod_iff : ∀ x : ℝ,
      f r ((x - a') / M) * f r ((x - b') / M) = if lo ≤ x ∧ x ≤ hi then 1 else 0 := by
    intro x
    have hiff_a : ((1 - r) / 2 ≤ (x - a') / M ∧ (x - a') / M ≤ (1 + r) / 2) ↔
        (a' + (1 - r) / 2 * M ≤ x ∧ x ≤ a' + (1 + r) / 2 * M) := by
      rw [le_div_iff₀ hM, div_le_iff₀ hM]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hiff_b : ((1 - r) / 2 ≤ (x - b') / M ∧ (x - b') / M ≤ (1 + r) / 2) ↔
        (b' + (1 - r) / 2 * M ≤ x ∧ x ≤ b' + (1 + r) / 2 * M) := by
      rw [le_div_iff₀ hM, div_le_iff₀ hM]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hlo_iff : lo ≤ x ↔ a' + (1 - r) / 2 * M ≤ x ∧ b' + (1 - r) / 2 * M ≤ x := by
      rw [hlo_def]
      constructor
      · intro h; exact ⟨by linarith [le_max_left a' b'], by linarith [le_max_right a' b']⟩
      · intro ⟨h1, h2⟩
        rcases max_choice a' b' with hm | hm <;> rw [hm] <;> linarith
    have hhi_iff : x ≤ hi ↔ x ≤ a' + (1 + r) / 2 * M ∧ x ≤ b' + (1 + r) / 2 * M := by
      rw [hhi_def]
      constructor
      · intro h; exact ⟨by linarith [min_le_left a' b'], by linarith [min_le_right a' b']⟩
      · intro ⟨h1, h2⟩
        rcases min_choice a' b' with hm | hm <;> rw [hm] <;> linarith
    by_cases h : lo ≤ x ∧ x ≤ hi
    · have ha' : (1 - r) / 2 ≤ (x - a') / M ∧ (x - a') / M ≤ (1 + r) / 2 :=
        hiff_a.mpr ⟨(hlo_iff.mp h.1).1, (hhi_iff.mp h.2).1⟩
      have hb' : (1 - r) / 2 ≤ (x - b') / M ∧ (x - b') / M ≤ (1 + r) / 2 :=
        hiff_b.mpr ⟨(hlo_iff.mp h.1).2, (hhi_iff.mp h.2).2⟩
      simp [f, ha', hb', h]
    · simp only [if_neg (fun h' ↦ absurd h' h)]
      by_cases ha' : (1 - r) / 2 ≤ (x - a') / M ∧ (x - a') / M ≤ (1 + r) / 2
      · have hb' : ¬((1 - r) / 2 ≤ (x - b') / M ∧ (x - b') / M ≤ (1 + r) / 2) := fun hb' ↦
          h ⟨hlo_iff.mpr ⟨(hiff_a.mp ha').1, (hiff_b.mp hb').1⟩,
             hhi_iff.mpr ⟨(hiff_a.mp ha').2, (hiff_b.mp hb').2⟩⟩
        simp [f, ha', hb']
      · simp [f, ha']
  have hdiff : hi - lo = M * (r - |((b : ℝ) - (a : ℝ)) / M|) := by
    have habs : max a' b' - min a' b' = |(b : ℝ) - (a : ℝ)| := by
      have hba : b' - a' = (b : ℝ) - (a : ℝ) := by linarith [ha'_def, hb'_def]
      rcases le_total a' b' with h | h
      · rw [max_eq_right h, min_eq_left h, hba, abs_of_nonneg (by linarith)]
      · rw [max_eq_left h, min_eq_right h, ← neg_sub b' a', hba, abs_of_nonpos (by linarith)]
    rw [abs_div, abs_of_pos hM]
    have hM_mul : M * (r - |(b : ℝ) - (a : ℝ)| / M) = r * M - |(b : ℝ) - (a : ℝ)| := by
      field_simp [ne_of_gt hM]
    rw [hM_mul, hhi_def, hlo_def]
    linarith [habs]
  have hlo0 : 0 ≤ lo := by
    rw [hlo_def]
    have h1 : 0 ≤ max a' b' := le_trans ha'_nn (le_max_left a' b')
    have h2 : 0 ≤ (1 - r) / 2 * M := by nlinarith [hr.2]
    linarith
  have hhiT : hi ≤ T := by
    rw [hhi_def]
    have h1 : min a' b' ≤ (N : ℝ) - 1 := le_trans (min_le_left a' b') ha'_le
    have h2 : (1 + r) / 2 * M ≤ M := by nlinarith [hr.2]
    simp only [T]
    linarith
  by_cases hle : lo ≤ hi
  · have hmax : M * max 0 (r - |((b : ℝ) - (a : ℝ)) / M|) = hi - lo := by
      have hnn : 0 ≤ r - |((b : ℝ) - (a : ℝ)) / M| := by
        have : 0 ≤ M * (r - |((b : ℝ) - (a : ℝ)) / M|) := by linarith [hdiff]
        exact nonneg_of_mul_nonneg_right this hM
      rw [max_eq_right hnn, hdiff]
    rw [hmax]
    have hint := fun p q ↦ intervalIntegrable_atom_mul_atom a b M r p q
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 lo) (hint lo T),
      ← intervalIntegral.integral_add_adjacent_intervals (hint lo hi) (hint hi T)]
    have hz1 : ∫ x in (0 : ℝ)..lo, f r ((x - a') / M) * f r ((x - b') / M) = 0 := by
      have hne : ∀ᵐ x ∂volume, x ≠ lo := by rw [ae_iff]; simp
      have hc : ∫ x in (0 : ℝ)..lo, f r ((x - a') / M) * f r ((x - b') / M) =
          ∫ _x in (0 : ℝ)..lo, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne] with x hxl hx
        rw [uIoc_of_le hlo0] at hx
        rw [hprod_iff x, if_neg (fun h ↦ by linarith [lt_of_le_of_ne hx.2 hxl, h.1])]
      rw [hc, intervalIntegral.integral_zero]
    have hz2 : ∫ x in hi..T, f r ((x - a') / M) * f r ((x - b') / M) = 0 := by
      have hc : ∫ x in hi..T, f r ((x - a') / M) * f r ((x - b') / M) =
          ∫ _x in hi..T, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with x hx
        rw [uIoc_of_le hhiT] at hx
        rw [hprod_iff x, if_neg (fun h ↦ by linarith [hx.1, h.2])]
      rw [hc, intervalIntegral.integral_zero]
    have hmid : ∫ x in lo..hi, f r ((x - a') / M) * f r ((x - b') / M) = hi - lo := by
      have hc : ∫ x in lo..hi, f r ((x - a') / M) * f r ((x - b') / M) =
          ∫ _x in lo..hi, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le hle] at hx
        rw [hprod_iff x]
        simp [hx.1, hx.2]
      rw [hc]
      simp
    rw [hz1, hz2, hmid]
    ring
  · push Not at hle
    have hneg : r - |((b : ℝ) - (a : ℝ)) / M| ≤ 0 := by
      have : M * (r - |((b : ℝ) - (a : ℝ)) / M|) < 0 := by linarith [hdiff]
      nlinarith
    rw [max_eq_left hneg, mul_zero]
    have hc : ∫ x in (0 : ℝ)..T, f r ((x - a') / M) * f r ((x - b') / M) =
        ∫ _x in (0 : ℝ)..T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [hprod_iff x, if_neg (fun h ↦ by linarith [h.1, h.2])]
    rw [hc, intervalIntegral.integral_zero]

/-- Integrating `4r * max(0, r - |u|)` over `r ∈ [0, 1]` yields `kernelG u`. -/
theorem integral_4r_max_eq_kernelG (u : ℝ) :
    ∫ r in (0 : ℝ)..1, 4 * r * max 0 (r - |u|) = kernelG u := by
  by_cases hu : |u| ≤ 1
  · unfold kernelG
    simp only [hu, ↓reduceIte]
    have hcont : Continuous (fun r : ℝ ↦ 4 * r * max 0 (r - |u|)) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 |u|)
      (hcont.intervalIntegrable (μ := volume) |u| 1)]
    have hz : ∫ r in (0 : ℝ)..|u|, 4 * r * max 0 (r - |u|) = 0 := by
      have hc : ∫ r in (0 : ℝ)..|u|, 4 * r * max 0 (r - |u|) = ∫ _r in (0 : ℝ)..|u|, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le (abs_nonneg u)] at hr
        rw [max_eq_left (by linarith [hr.2]), mul_zero]
      rw [hc, intervalIntegral.integral_zero]
    have hm : ∫ r in |u|..1, 4 * r * max 0 (r - |u|) =
        (2 / 3 : ℝ) * (2 - 3 * |u| + |u| ^ 3) := by
      have hc : ∫ r in |u|..1, 4 * r * max 0 (r - |u|) =
          ∫ r in |u|..1, (4 * r ^ 2 - (4 * |u|) * r) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hu] at hr
        rw [max_eq_right (by linarith [hr.1])]
        ring
      rw [hc, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun r : ℝ ↦ 4 * r ^ 2).intervalIntegrable |u| 1)
        ((by fun_prop : Continuous fun r : ℝ ↦ 4 * |u| * r).intervalIntegrable |u| 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_id]
      ring
    rw [hz, hm, zero_add]
  · unfold kernelG
    rw [if_neg (fun h ↦ absurd h hu)]
    push Not at hu
    have hc : ∫ r in (0 : ℝ)..1, 4 * r * max 0 (r - |u|) = ∫ _r in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hr
      rw [max_eq_left (by linarith [hr.2]), mul_zero]
    rw [hc, intervalIntegral.integral_zero]

theorem pair_overlap_r_integrable {N : ℕ} {M : ℝ} (hM : 0 < M)
    {a b : ℕ} (ha : a ∈ Finset.Icc 1 N) (hb : b ∈ Finset.Icc 1 N) :
    let T : ℝ := (N : ℝ) - 1 + M
    IntervalIntegrable
      (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T,
        f r ((x - ((a : ℝ) - 1)) / M) * f r ((x - ((b : ℝ) - 1)) / M)) volume 0 1 := by
  intro T
  have hcont : Continuous (fun r : ℝ ↦ 4 * r * (M * max 0 (r - |((b : ℝ) - (a : ℝ)) / M|))) := by
    fun_prop
  refine (hcont.intervalIntegrable 0 1).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [uIoc_of_le (by norm_num)] at hr
  rw [overlap_integral_x hM ⟨le_of_lt hr.1, hr.2⟩ ha hb]

theorem sum_nat_cast_Icc (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, (d : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    push_cast
    ring

theorem sum_nat_cast_cube_Icc (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, (d : ℝ) ^ 3 = ((M : ℝ) * ((M : ℝ) + 1) / 2) ^ 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    push_cast
    ring

/-- Exact evaluation `2 * ∑_{d=1}^M G(d / M) = M - 4/3 + 1/(3M)` for `M > 0`. -/
theorem two_mul_sum_kernelG_Icc {M : ℕ} (hM : 0 < M) :
    2 * ∑ d ∈ Finset.Icc 1 M, kernelG ((d : ℝ) / (M : ℝ)) =
      (M : ℝ) - 4 / 3 + 1 / (3 * (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hterm : ∑ d ∈ Finset.Icc 1 M, kernelG ((d : ℝ) / (M : ℝ)) =
      ∑ d ∈ Finset.Icc 1 M,
        ((4 / 3 : ℝ) - (2 / (M : ℝ)) * (d : ℝ) + (2 / (3 * (M : ℝ) ^ 3)) * (d : ℝ) ^ 3) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_le : (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).2
    have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have hle1 : |(d : ℝ) / (M : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hd_nn (le_of_lt hM_pos)), div_le_one hM_pos]
      exact hd_le
    unfold kernelG
    simp only [hle1, ↓reduceIte]
    rw [abs_of_nonneg (div_nonneg hd_nn (le_of_lt hM_pos))]
    ring
  rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_nat_cast_Icc, sum_nat_cast_cube_Icc]
  field_simp [ne_of_gt hM_pos]
  ring

/-- **Step 2.** Exact upper bound `‖S‖_ν^2 ≤ M^2 + (4/3)(|A| - 1) M + 1/3`. -/
theorem innerNu_S_S_le {N M : ℕ} (hM : 0 < M) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    let T : ℝ := (N : ℝ) - 1 + (M : ℝ)
    innerNu T (sidonS A (M : ℝ)) (sidonS A (M : ℝ)) ≤
      (M : ℝ) ^ 2 + (4 / 3 : ℝ) * ((A.card : ℝ) - 1) * (M : ℝ) + 1 / 3 := by
  intro T
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hexpand : innerNu T (sidonS A (M : ℝ)) (sidonS A (M : ℝ)) =
      (M : ℝ) * ∑ a ∈ A, ∑ b ∈ A, kernelG (((b : ℝ) - (a : ℝ)) / (M : ℝ)) := by
    unfold innerNu sidonS
    have hinner : ∀ r : ℝ,
        4 * r * (∫ x in (0 : ℝ)..T,
          (∑ a ∈ A, f r ((x - ((a : ℝ) - 1)) / (M : ℝ))) *
          (∑ b ∈ A, f r ((x - ((b : ℝ) - 1)) / (M : ℝ)))) =
        ∑ a ∈ A, ∑ b ∈ A, 4 * r * (∫ x in (0 : ℝ)..T,
          f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) * f r ((x - ((b : ℝ) - 1)) / (M : ℝ))) := by
      intro r
      have hprod : (fun x ↦ (∑ a ∈ A, f r ((x - ((a : ℝ) - 1)) / (M : ℝ))) *
          (∑ b ∈ A, f r ((x - ((b : ℝ) - 1)) / (M : ℝ)))) =
          fun x ↦ ∑ a ∈ A, ∑ b ∈ A,
            f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) * f r ((x - ((b : ℝ) - 1)) / (M : ℝ)) := by
        ext x
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
      rw [hprod, integral_finset_sum A _ (fun a _ ↦
            intervalIntegrable_finset_sum A _ fun b _ ↦
              intervalIntegrable_atom_mul_atom a b (M : ℝ) r 0 T),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finset_sum A _ (fun b _ ↦ intervalIntegrable_atom_mul_atom a b (M : ℝ) r 0 T),
        Finset.mul_sum]
    simp_rw [hinner]
    rw [integral_finset_sum A _ (fun a ha ↦
          intervalIntegrable_finset_sum A _ fun b hb ↦
            pair_overlap_r_integrable hM_pos (hA ha) (hA hb)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [integral_finset_sum A _ (fun b hb ↦ pair_overlap_r_integrable hM_pos (hA ha) (hA hb)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hcongr : ∫ r in (0 : ℝ)..1, 4 * r *
        (∫ x in (0 : ℝ)..T, f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) *
          f r ((x - ((b : ℝ) - 1)) / (M : ℝ))) =
        (M : ℝ) * ∫ r in (0 : ℝ)..1, 4 * r * max 0 (r - |((b : ℝ) - (a : ℝ)) / (M : ℝ)|) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hr
      rw [overlap_integral_x hM_pos hr (hA ha) (hA hb)]
      ring
    rw [hcongr, integral_4r_max_eq_kernelG]
  rw [hexpand]
  let P1 := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 < p.2
  let P2 := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.2 < p.1
  let P0 := (A ×ˢ A).filter fun p : ℕ × ℕ ↦ p.1 = p.2
  have hunion : A ×ˢ A = P1 ∪ (P2 ∪ P0) := by
    ext ⟨a, b⟩
    simp only [P1, P2, P0, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr (Or.inr ⟨h, heq⟩)
      · exact Or.inr (Or.inl ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj1 : Disjoint P1 (P2 ∪ P0) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P1, P2, P0, Finset.mem_union, Finset.mem_filter] at hp1 hp2
    rcases hp2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hdisj2 : Disjoint P2 P0 := by
    rw [Finset.disjoint_left]
    intro p hp2 hp0
    simp only [P2, P0, Finset.mem_filter] at hp2 hp0
    omega
  have hsum_split : ∑ a ∈ A, ∑ b ∈ A, kernelG (((b : ℝ) - (a : ℝ)) / (M : ℝ)) =
      (4 / 3 : ℝ) * (A.card : ℝ) +
      2 * ∑ p ∈ P1, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) := by
    rw [← Finset.sum_product', hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hdiag : ∑ p ∈ P0, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) =
        (4 / 3 : ℝ) * (A.card : ℝ) := by
      have hbij : ∑ p ∈ P0, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) =
          ∑ _a ∈ A, (4 / 3 : ℝ) := by
        refine Finset.sum_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
          (fun a ha ↦ ⟨(a, a), by simp [P0, ha], rfl⟩) (fun p hp ↦ ?_)
        · simp only [P0, Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
        · simp only [P0, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
          exact Prod.ext h (by omega)
        · simp only [P0, Finset.mem_filter] at hp
          rw [hp.2, sub_self, zero_div, kernelG_zero]
      rw [hbij, Finset.sum_const, nsmul_eq_mul]
      ring
    have hsym : ∑ p ∈ P2, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) =
        ∑ p ∈ P1, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        (fun p hp ↦ ⟨(p.2, p.1), ?_, rfl⟩) (fun p _ ↦ ?_)
      · simp only [P1, P2, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · simp only [P1, P2, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · have hneg : ((p.1 : ℝ) - (p.2 : ℝ)) / (M : ℝ) = -(((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) := by
          ring
        rw [hneg, kernelG_even]
    rw [hdiag, hsym]
    ring
  have hP1_le : ∑ p ∈ P1, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 M, kernelG ((d : ℝ) / (M : ℝ)) := by
    let P1_le := P1.filter fun p : ℕ × ℕ ↦ p.2 - p.1 ≤ M
    have hfilt : ∑ p ∈ P1, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) =
        ∑ p ∈ P1_le, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ P1) fun p hp hp_not ↦ ?_
      simp only [P1_le, Finset.mem_filter, not_and, not_le] at hp_not
      have hgt_nat : M < p.2 - p.1 := hp_not hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hgt_real : (M : ℝ) < (p.2 : ℝ) - (p.1 : ℝ) := by
        have h1 : (M : ℝ) < ((p.2 - p.1 : ℕ) : ℝ) := by exact_mod_cast hgt_nat
        rw [Nat.cast_sub (le_of_lt hlt)] at h1
        exact h1
      have hgt1 : 1 < |((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)| := by
        rw [abs_of_pos (div_pos (by linarith) hM_pos), one_lt_div hM_pos]
        exact hgt_real
      unfold kernelG
      exact if_neg (fun h ↦ absurd h (not_le.mpr hgt1))
    rw [hfilt]
    have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.2 - p.1) (P1_le : Set (ℕ × ℕ)) :=
      (isSidon_diff_injOn hS).mono (Finset.coe_subset.mpr (Finset.filter_subset _ P1))
    have himg : P1_le.image (fun p : ℕ × ℕ ↦ p.2 - p.1) ⊆ Finset.Icc 1 M := by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      simp only [P1_le, P1, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      omega
    have hsum_img : ∑ p ∈ P1_le, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) =
        ∑ d ∈ P1_le.image (fun p : ℕ × ℕ ↦ p.2 - p.1), kernelG ((d : ℝ) / (M : ℝ)) := by
      rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h ↦ hinj hp₁ hp₂ h)]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.filter_subset _ P1 hp)).2
      rw [Nat.cast_sub (le_of_lt hlt)]
    rw [hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun d _ _ ↦ kernelG_nonneg _
  rw [hsum_split]
  have hGsum := two_mul_sum_kernelG_Icc hM
  have hle_sum : (4 / 3 : ℝ) * (A.card : ℝ) +
      2 * ∑ p ∈ P1, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) ≤
      (4 / 3 : ℝ) * (A.card : ℝ) + ((M : ℝ) - 4 / 3 + 1 / (3 * (M : ℝ))) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle_sum (le_of_lt hM_pos)
  have hrew : (M : ℝ) * ((4 / 3 : ℝ) * (A.card : ℝ) + ((M : ℝ) - 4 / 3 + 1 / (3 * (M : ℝ)))) =
      (M : ℝ) ^ 2 + (4 / 3 : ℝ) * ((A.card : ℝ) - 1) * (M : ℝ) + 1 / 3 := by
    field_simp [ne_of_gt hM_pos]
    ring
  linarith

/-! ### Step 3: Exact Upper Bound on $\|w\|_{L^2(\nu)}^2$ -/

/-- **Step 3.** Exact upper bound `‖w‖_ν^2 ≤ N - 1 + (2/3) M + 205 T * 2^(-R)` for `R ≥ 4`. -/
theorem innerNu_w_w_le {N : ℕ} (hN : 1 ≤ N) {M : ℝ} (hM : 0 < M)
    (hR : 4 ≤ ((N : ℝ) - 1 + M) / M) :
    let T : ℝ := (N : ℝ) - 1 + M
    let R : ℝ := T / M
    innerNu T (sidonW M T) (sidonW M T) ≤
      (N : ℝ) - 1 + (2 / 3 : ℝ) * M + 205 * T * (2 : ℝ) ^ (-R) := by
  intro T R
  have hT_eq : T = M * R := by
    simp only [R]
    field_simp [ne_of_gt hM]
  have hT_nn : 0 ≤ T := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    simp only [T]
    linarith
  have hM_le_T : M ≤ T := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    simp only [T]
    linarith
  have hR_pos : 0 < R := by linarith
  have hw_sq_eq : ∀ r x : ℝ, sidonW M T r x * sidonW M T r x =
      psi r (x / M) ^ 2 + psi r ((T - x) / M) ^ 2 - r ^ 2 +
      2 * delta r (x / M) * delta r ((T - x) / M) := fun r x ↦ by
    unfold sidonW delta
    ring
  have hinner_x : ∀ r ∈ Icc (0 : ℝ) 1,
      (∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x) ≤
      2 * M * (∫ u in (0 : ℝ)..R, psi r u ^ 2) - T * r ^ 2 + 72 * T * (2 : ℝ) ^ (-R) := by
    intro r hr
    have hint1 : IntervalIntegrable (fun x ↦ psi r (x / M) ^ 2) volume 0 T := by
      refine intervalIntegrable_of_measurable_bounded
        (((measurable_psi r).comp (measurable_id.div_const M)).pow_const 2)
        (C := (U (T / M - (1 - r) / 2) + U (T / M - (1 + r) / 2)) ^ 2) fun x hx ↦ ?_
      rw [uIcc_of_le hT_nn] at hx
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_psi_le_bound (div_le_div_of_nonneg_right hx.2 (le_of_lt hM))) 2
    have hint2 : IntervalIntegrable (fun x ↦ psi r ((T - x) / M) ^ 2) volume 0 T := by
      have h := hint1.comp_sub_left T
      simpa using h.symm
    have hint_cross : IntervalIntegrable
        (fun x ↦ 2 * delta r (x / M) * delta r ((T - x) / M)) volume 0 T := by
      have hm : Measurable (fun x ↦ 2 * delta r (x / M) * delta r ((T - x) / M)) :=
        (measurable_const.mul (((measurable_psi r).comp (measurable_id.div_const M)).sub
          measurable_const)).mul
          (((measurable_psi r).comp ((measurable_const.sub measurable_id).div_const M)).sub
            measurable_const)
      refine intervalIntegrable_of_measurable_bounded hm (C := 72 * (2 : ℝ) ^ (-R)) fun x hx ↦ ?_
      rw [uIcc_of_le hT_nn] at hx
      have hd1 := abs_delta_le hr.1 hr.2 (div_nonneg hx.1 (le_of_lt hM))
      have hd2 := abs_delta_le hr.1 hr.2 (div_nonneg (sub_nonneg.mpr hx.2) (le_of_lt hM))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hprod : |delta r (x / M)| * |delta r ((T - x) / M)| ≤
          (6 * (2 : ℝ) ^ (-(x / M))) * (6 * (2 : ℝ) ^ (-((T - x) / M))) :=
        mul_le_mul hd1 hd2 (abs_nonneg _) (by positivity)
      have hexp : (2 : ℝ) ^ (-(x / M)) * (2 : ℝ) ^ (-((T - x) / M)) = (2 : ℝ) ^ (-R) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        simp only [R]
        field_simp [ne_of_gt hM]
        ring
      linarith [show (6 * (2 : ℝ) ^ (-(x / M))) * (6 * (2 : ℝ) ^ (-((T - x) / M))) =
        36 * (2 : ℝ) ^ (-R) by linear_combination 36 * hexp]
    have hsplit : ∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x =
        (∫ x in (0 : ℝ)..T, psi r (x / M) ^ 2) +
        (∫ x in (0 : ℝ)..T, psi r ((T - x) / M) ^ 2) -
        (∫ _x in (0 : ℝ)..T, r ^ 2) +
        (∫ x in (0 : ℝ)..T, 2 * delta r (x / M) * delta r ((T - x) / M)) := by
      have hc : ∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x =
          ∫ x in (0 : ℝ)..T,
            (((psi r (x / M) ^ 2 + psi r ((T - x) / M) ^ 2) - r ^ 2) +
             2 * delta r (x / M) * delta r ((T - x) / M)) :=
        intervalIntegral.integral_congr fun x _ ↦ hw_sq_eq r x
      rw [hc, intervalIntegral.integral_add ((hint1.add hint2).sub intervalIntegrable_const) hint_cross,
        intervalIntegral.integral_sub (hint1.add hint2) intervalIntegrable_const,
        intervalIntegral.integral_add hint1 hint2]
    have h1_val : ∫ x in (0 : ℝ)..T, psi r (x / M) ^ 2 = M * ∫ u in (0 : ℝ)..R, psi r u ^ 2 := by
      have hc := intervalIntegral.integral_comp_div (fun u ↦ psi r u ^ 2) (ne_of_gt hM)
        (a := (0 : ℝ)) (b := T)
      rw [zero_div, smul_eq_mul] at hc
      exact hc
    have h2_val : ∫ x in (0 : ℝ)..T, psi r ((T - x) / M) ^ 2 =
        M * ∫ u in (0 : ℝ)..R, psi r u ^ 2 := by
      have hsym := intervalIntegral.integral_comp_sub_left (fun y ↦ psi r (y / M) ^ 2) T
        (a := (0 : ℝ)) (b := T)
      rw [sub_self, sub_zero] at hsym
      rw [hsym, h1_val]
    have h3_val : ∫ _x in (0 : ℝ)..T, r ^ 2 = T * r ^ 2 := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hcross_le : ∫ x in (0 : ℝ)..T, 2 * delta r (x / M) * delta r ((T - x) / M) ≤
        72 * T * (2 : ℝ) ^ (-R) := by
      calc ∫ x in (0 : ℝ)..T, 2 * delta r (x / M) * delta r ((T - x) / M)
          ≤ ∫ _x in (0 : ℝ)..T, 72 * (2 : ℝ) ^ (-R) := by
            refine intervalIntegral.integral_mono_on hT_nn hint_cross intervalIntegrable_const
              fun x hx ↦ ?_
            have hd1 := abs_delta_le hr.1 hr.2 (div_nonneg hx.1 (le_of_lt hM))
            have hd2 := abs_delta_le hr.1 hr.2 (div_nonneg (sub_nonneg.mpr hx.2) (le_of_lt hM))
            have habs : |2 * delta r (x / M) * delta r ((T - x) / M)| ≤ 72 * (2 : ℝ) ^ (-R) := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have hprod : |delta r (x / M)| * |delta r ((T - x) / M)| ≤
                  (6 * (2 : ℝ) ^ (-(x / M))) * (6 * (2 : ℝ) ^ (-((T - x) / M))) :=
                mul_le_mul hd1 hd2 (abs_nonneg _) (by positivity)
              have hexp : (2 : ℝ) ^ (-(x / M)) * (2 : ℝ) ^ (-((T - x) / M)) = (2 : ℝ) ^ (-R) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 1
                simp only [R]
                field_simp [ne_of_gt hM]
                ring
              linarith [show (6 * (2 : ℝ) ^ (-(x / M))) * (6 * (2 : ℝ) ^ (-((T - x) / M))) =
                36 * (2 : ℝ) ^ (-R) by linear_combination 36 * hexp]
            exact le_trans (le_abs_self _) habs
        _ = 72 * T * (2 : ℝ) ^ (-R) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
            ring
    rw [hsplit, h1_val, h2_val, h3_val]
    linarith
  have hint_w_r : IntervalIntegrable
      (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x) volume 0 1 := by
    have hm_joint : Measurable (fun p : ℝ × ℝ ↦ sidonW M T p.1 p.2 * sidonW M T p.1 p.2) := by
      have hm_w : Measurable (fun p : ℝ × ℝ ↦ sidonW M T p.1 p.2) := by
        unfold sidonW psi
        have h1 : Measurable (fun p : ℝ × ℝ ↦ U (p.2 / M - (1 - p.1) / 2)) :=
          measurable_U.comp ((measurable_snd.div_const M).sub
            ((measurable_const.sub measurable_fst).div_const 2))
        have h2 : Measurable (fun p : ℝ × ℝ ↦ U (p.2 / M - (1 + p.1) / 2)) :=
          measurable_U.comp ((measurable_snd.div_const M).sub
            ((measurable_const.add measurable_fst).div_const 2))
        have h3 : Measurable (fun p : ℝ × ℝ ↦ U ((T - p.2) / M - (1 - p.1) / 2)) :=
          measurable_U.comp (((measurable_const.sub measurable_snd).div_const M).sub
            ((measurable_const.sub measurable_fst).div_const 2))
        have h4 : Measurable (fun p : ℝ × ℝ ↦ U ((T - p.2) / M - (1 + p.1) / 2)) :=
          measurable_U.comp (((measurable_const.sub measurable_snd).div_const M).sub
            ((measurable_const.add measurable_fst).div_const 2))
        exact (((h1.sub h2).div_const 2).add ((h3.sub h4).div_const 2)).sub measurable_fst
      exact hm_w.mul hm_w
    have hm_int : Measurable (fun r : ℝ ↦ ∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x) := by
      simp_rw [intervalIntegral.integral_of_le hT_nn]
      exact hm_joint.stronglyMeasurable.integral_prod_right'.measurable
    refine intervalIntegrable_of_measurable_bounded
      ((measurable_const.mul measurable_id).mul hm_int)
      (C := 4 * (T * (4 * U (R + 1) + 1) ^ 2)) fun r hr ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hr
    have hbx : |∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x| ≤
        T * (4 * U (R + 1) + 1) ^ 2 := by
      calc |∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x|
          ≤ ∫ x in (0 : ℝ)..T, |sidonW M T r x * sidonW M T r x| :=
            intervalIntegral.abs_integral_le_integral_abs hT_nn
        _ ≤ ∫ _x in (0 : ℝ)..T, (4 * U (R + 1) + 1) ^ 2 := by
            refine intervalIntegral.integral_mono_on hT_nn
              (intervalIntegrable_w_sq hM).abs intervalIntegrable_const fun x hx ↦ ?_
            have hw := abs_sidonW_le (M := M) (T := T) (r := r) hM hx.1 hx.2
            have hu1 : U (T / M - (1 - r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R]; linarith [hr.1, hr.2])
            have hu2 : U (T / M - (1 + r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R]; linarith [hr.1, hr.2])
            have hu3 : U ((T - 0) / M - (1 - r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R, sub_zero]; linarith [hr.1, hr.2])
            have hu4 : U ((T - 0) / M - (1 + r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R, sub_zero]; linarith [hr.1, hr.2])
            have hr_abs : |r| ≤ 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
            have hw' : |sidonW M T r x| ≤ 4 * U (R + 1) + 1 := by linarith
            rw [abs_mul]
            have hmul := mul_le_mul hw' hw' (abs_nonneg _) (by linarith [U_nonneg (R + 1)])
            linarith
        _ = T * (4 * U (R + 1) + 1) ^ 2 := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg hr.1]
    exact mul_le_mul (by linarith [hr.2]) hbx (abs_nonneg _) (by norm_num)
  have hint_psi_r : IntervalIntegrable
      (fun r ↦ 4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) volume 0 1 := by
    have hm_joint : Measurable (fun p : ℝ × ℝ ↦ psi p.1 p.2 ^ 2) := by
      unfold psi
      exact (((measurable_U.comp (measurable_snd.sub
        ((measurable_const.sub measurable_fst).div_const 2))).sub
        (measurable_U.comp (measurable_snd.sub
          ((measurable_const.add measurable_fst).div_const 2)))).div_const 2).pow_const 2
    have hm_int : Measurable (fun r : ℝ ↦ ∫ u in (0 : ℝ)..R, psi r u ^ 2) := by
      simp_rw [intervalIntegral.integral_of_le (le_of_lt hR_pos)]
      exact hm_joint.stronglyMeasurable.integral_prod_right'.measurable
    refine intervalIntegrable_of_measurable_bounded
      ((measurable_const.mul measurable_id).mul hm_int)
      (C := 4 * (R * (2 * U (R + 1)) ^ 2)) fun r hr ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hr
    have hbu : |∫ u in (0 : ℝ)..R, psi r u ^ 2| ≤ R * (2 * U (R + 1)) ^ 2 := by
      calc |∫ u in (0 : ℝ)..R, psi r u ^ 2|
          ≤ ∫ u in (0 : ℝ)..R, |psi r u ^ 2| :=
            intervalIntegral.abs_integral_le_integral_abs (le_of_lt hR_pos)
        _ ≤ ∫ _u in (0 : ℝ)..R, (2 * U (R + 1)) ^ 2 := by
            refine intervalIntegral.integral_mono_on (le_of_lt hR_pos)
              (intervalIntegrable_psi_sq r 0 R).abs intervalIntegrable_const fun u hu ↦ ?_
            have h1 : U (R - (1 - r) / 2) ≤ U (R + 1) := monotone_U (by linarith [hr.1, hr.2])
            have h2 : U (R - (1 + r) / 2) ≤ U (R + 1) := monotone_U (by linarith [hr.1, hr.2])
            have hp : |psi r u| ≤ 2 * U (R + 1) := by
              have hb := abs_psi_le_bound (r := r) hu.2; linarith
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) hp 2
        _ = R * (2 * U (R + 1)) ^ 2 := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg hr.1]
    exact mul_le_mul (by linarith [hr.2]) hbu (abs_nonneg _) (by norm_num)
  have hint_rhs : IntervalIntegrable
      (fun r ↦ 4 * r * (2 * M * (∫ u in (0 : ℝ)..R, psi r u ^ 2) - T * r ^ 2 +
        72 * T * (2 : ℝ) ^ (-R))) volume 0 1 := by
    have h1 := ((hint_psi_r.const_mul (2 * M)).sub
      ((by fun_prop : Continuous fun r : ℝ ↦ 4 * T * r ^ 3).intervalIntegrable 0 1)).add
      ((by fun_prop : Continuous fun r : ℝ ↦ 4 * (72 * T * (2 : ℝ) ^ (-R)) * r).intervalIntegrable 0 1)
    convert h1 using 1
    ext r
    ring
  have hmain_le : innerNu T (sidonW M T) (sidonW M T) ≤
      2 * M * (∫ r in (0 : ℝ)..1, 4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) -
      T + 144 * T * (2 : ℝ) ^ (-R) := by
    unfold innerNu
    have hmono : (∫ r in (0 : ℝ)..1, 4 * r * ∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x) ≤
        ∫ r in (0 : ℝ)..1, 4 * r * (2 * M * (∫ u in (0 : ℝ)..R, psi r u ^ 2) - T * r ^ 2 +
          72 * T * (2 : ℝ) ^ (-R)) := by
      refine intervalIntegral.integral_mono_on (by norm_num) hint_w_r hint_rhs fun r hr ↦ ?_
      exact mul_le_mul_of_nonneg_left (hinner_x r hr) (by linarith [hr.1])
    have heval : ∫ r in (0 : ℝ)..1, 4 * r * (2 * M * (∫ u in (0 : ℝ)..R, psi r u ^ 2) - T * r ^ 2 +
          72 * T * (2 : ℝ) ^ (-R)) =
        2 * M * (∫ r in (0 : ℝ)..1, 4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) -
        T + 144 * T * (2 : ℝ) ^ (-R) := by
      have hc : ∫ r in (0 : ℝ)..1, 4 * r * (2 * M * (∫ u in (0 : ℝ)..R, psi r u ^ 2) - T * r ^ 2 +
            72 * T * (2 : ℝ) ^ (-R)) =
          ∫ r in (0 : ℝ)..1,
            ((2 * M * (4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) - 4 * T * r ^ 3) +
             (288 * T * (2 : ℝ) ^ (-R)) * r) :=
        intervalIntegral.integral_congr fun r _ ↦ by ring
      have hr3_int : IntervalIntegrable (fun r : ℝ ↦ 4 * T * r ^ 3) volume 0 1 :=
        (by fun_prop : Continuous fun r : ℝ ↦ 4 * T * r ^ 3).intervalIntegrable 0 1
      have hr1_int : IntervalIntegrable (fun r : ℝ ↦ (288 * T * (2 : ℝ) ^ (-R)) * r) volume 0 1 :=
        (by fun_prop : Continuous fun r : ℝ ↦ (288 * T * (2 : ℝ) ^ (-R)) * r).intervalIntegrable 0 1
      rw [hc, intervalIntegral.integral_add ((hint_psi_r.const_mul (2 * M)).sub hr3_int) hr1_int,
        intervalIntegral.integral_sub (hint_psi_r.const_mul (2 * M)) hr3_int,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_id]
      norm_num
      ring
    linarith
  have hL4 := boundary_L2_bound hR
  have hM_L4 : M * (2 * (∫ r in (0 : ℝ)..1, 4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) -
      (2 * R - 1)) ≤ M * (2 / 3 + 61 * (2 : ℝ) ^ (-R)) :=
    mul_le_mul_of_nonneg_left hL4 (le_of_lt hM)
  have hM_61 : M * (61 * (2 : ℝ) ^ (-R)) ≤ T * (61 * (2 : ℝ) ^ (-R)) :=
    mul_le_mul_of_nonneg_right hM_le_T (by positivity)
  have hident : 2 * M * (∫ r in (0 : ℝ)..1, 4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) - T =
      M * (2 * (∫ r in (0 : ℝ)..1, 4 * r * ∫ u in (0 : ℝ)..R, psi r u ^ 2) - (2 * R - 1)) +
      ((N : ℝ) - 1) := by
    have hT_def : T = (N : ℝ) - 1 + M := rfl
    linarith [hT_eq, hT_def]
  linarith

end SidonUpperBound
end

/-! ## Shift -/

section
open Set MeasureTheory
noncomputable section
namespace SidonUpperBound

open Filter
/-- Two samples a half-step apart cannot both be close to integers. -/
theorem half_gap {u v : ℝ} {a b : ℕ}
    (h : |v - u - 1/2| ≤ 1/500) :
    0.124 ≤ (u-a)^2 + (v-b)^2 := by
  have hd : 0.498 ≤ |(v-b)-(u-a)| := by
    rcases le_or_gt b a with hba|hba
    · have hh : (b:ℝ) ≤ a := by exact_mod_cast hba
      linarith [abs_le.mp h |>.1, le_abs_self ((v-b)-(u-a))]
    · have hh : (a:ℝ)+1 ≤ b := by exact_mod_cast hba
      linarith [abs_le.mp h |>.2, neg_le_abs ((v-b)-(u-a))]
  have hp := pow_le_pow_left₀ (by norm_num) hd 2
  rw [sq_abs] at hp
  nlinarith [sq_nonneg ((u-a)+(v-b))]

theorem small_tail {q u : ℝ} (hq : 10^4 ≤ q) (hu : q/200 ≤ u) :
    2*q*(6*(2:ℝ)^(-u)) ≤ 1/2000 := by
  have hu0 : 0 ≤ u := by linarith
  have h : q/2000 ≤ Real.exp (Real.log 2 * (u-40)) := by
    nlinarith [Real.add_one_le_exp (Real.log 2 * (u-40)),
      mul_le_mul_of_nonneg_right (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (show 0 ≤ u-40 by linarith)]
  have h2 : (2:ℝ)^40*(q/2000) ≤ (2:ℝ)^u := by
    rw [show u = 40+(u-40) by ring, Real.rpow_add (by norm_num : (0:ℝ)<2),
      show (2:ℝ)^(40:ℝ) = (2:ℝ)^(40:ℕ) by norm_num,
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) (u-40)]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have he := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) u
  field_simp
  linarith

theorem pair_integral {T : ℝ} (ht : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x)
    (hp : ∀ x ∈ Icc (T/100) (99*T/100), 0.124 ≤ f x + g x) :
    0.121*T ≤ (∫ x in (0:ℝ)..T, f x) + ∫ x in (0:ℝ)..T, g x := by
  have hl : T/100 ≤ 99*T/100 := by linarith
  have hs : uIcc (T/100) (99*T/100) ⊆ uIcc 0 T := by
    rw [uIcc_of_le hl, uIcc_of_le ht]
    exact Icc_subset_Icc (by linarith) (by linarith)
  have h := intervalIntegral.integral_mono_on hl
    (intervalIntegrable_const (c := (0.124:ℝ))) ((hf.add hg).mono_set hs) hp
  have h' := intervalIntegral.integral_mono_interval (by linarith : 0 ≤ T/100) hl
    (by linarith : 99*T/100 ≤ T)
    (Filter.Eventually.of_forall (fun x => add_nonneg (hn x) (hm x)) :
      0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) T)] (fun x => f x + g x)) (hf.add hg)
  rw [intervalIntegral.integral_add hf hg] at h'
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

theorem weighted_shift {T h : ℝ} (hT : 0 ≤ T) (h0 : 0 ≤ h) (h1 : h ≤ 1/100)
    {E : ℝ → ℝ} (hi : IntervalIntegrable E volume 0 1)
    (hn : ∀ r ∈ Icc (0:ℝ) 1, 0 ≤ E r)
    (hp : ∀ r ∈ Icc (0:ℝ) 0.99, (4*0.121*T)*r ≤ E r + E (r+h)) :
    0.118*T ≤ ∫ r in (0:ℝ)..1, E r := by
  have hl : (0:ℝ) ≤ 0.99 := by norm_num
  have he : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] E :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hn x ⟨hx.1.le,hx.2⟩
  have hi1 : IntervalIntegrable E volume 0 0.99 :=
    hi.mono_set (by rw [uIcc_of_le hl,uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
                    exact Icc_subset_Icc le_rfl (by norm_num))
  have hi2 : IntervalIntegrable (fun r => E (r+h)) volume 0 0.99 :=
    (hi.comp_add_right h).mono_set (by
      rw [uIcc_of_le hl,uIcc_of_le (by linarith : 0-h ≤ 1-h)]
      exact Icc_subset_Icc (by linarith) (by linarith))
  have hlow := intervalIntegral.integral_mono_on hl
    ((continuous_id.const_mul (4*0.121*T)).intervalIntegrable _ _) (hi1.add hi2) hp
  change (∫ r in (0:ℝ)..0.99, (4*0.121*T)*r) ≤
    ∫ r in (0:ℝ)..0.99, E r + E (r+h) at hlow
  rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_comp_add_right] at hlow
  have e1 := intervalIntegral.integral_mono_interval le_rfl hl (by norm_num : (0.99:ℝ) ≤ 1) he hi
  have e2 := intervalIntegral.integral_mono_interval (by linarith : 0 ≤ 0+h)
    (by linarith : 0+h ≤ 0.99+h) (by linarith : 0.99+h ≤ 1) he hi
  linarith

end SidonUpperBound
end
end

/-! ## Gap -/

section
open MeasureTheory Set Filter
noncomputable section
namespace SidonUpperBound
set_option maxHeartbeats 1200000

theorem window_integer (A : Finset ℕ) (M r x : ℝ) : ∃ a : ℕ, sidonS A M r x = a := by
  refine ⟨(A.filter (fun (a : ℕ) => (1-r)/2 ≤ (x-((a:ℝ)-1))/M ∧
    (x-((a:ℝ)-1))/M ≤ (1+r)/2)).card, ?_⟩
  simp only [sidonS, f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem middle_error {M T q l r x : ℝ}
    (hq : 10^4 ≤ q) (hl : 0 < l) (hl' : l ≤ 2*q)
    (hM : 0 < M) (hR : q/2 ≤ T/M) (hr : r ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (T/100) (99*T/100)) :
    |l * sidonW M T r x - l*r| ≤ 1/1000 := by
  have he : ∀ y : ℝ, T/100 ≤ y → |l*delta r (y/M)| ≤ 1/2000 := by
    intro y hy
    have hu : q/200 ≤ y/M := by
      rw [le_div_iff₀ hM] at hR ⊢
      linarith
    rw [abs_mul, abs_of_pos hl]
    exact (mul_le_mul hl' (abs_delta_le hr.1 hr.2 (by linarith : 0 ≤ y/M))
      (abs_nonneg _) (by linarith)).trans (small_tail hq hu)
  rw [show l * sidonW M T r x - l*r = l*delta r (x/M) + l*delta r ((T-x)/M) by
    unfold sidonW delta; ring]
  exact (abs_add_le _ _).trans (by linarith [he x hx.1, he (T-x) (by linarith [hx.2])])

def deviation (A : Finset ℕ) (M T l r x : ℝ) :=
  (l*sidonW M T r x - sidonS A M r x)^2

theorem simultaneous_gap {M T q l r x h : ℝ} (A : Finset ℕ)
    (hq : 10^4 ≤ q) (hl : 0 < l) (hl' : l ≤ 2*q)
    (hM : 0 < M) (hR : q/2 ≤ T/M) (hr : r ∈ Icc (0:ℝ) 0.99)
    (hh : h ∈ Icc (0:ℝ) (1/100)) (he : l*h=1/2)
    (hx : x ∈ Icc (T/100) (99*T/100)) :
    0.124 ≤ deviation A M T l r x + deviation A M T l (r+h) x := by
  have hr' : r+h ∈ Icc (0:ℝ) 1 := ⟨by linarith [hr.1,hh.1],by linarith [hr.2,hh.2]⟩
  obtain ⟨a,ha⟩ := window_integer A M r x
  obtain ⟨b,hb⟩ := window_integer A M (r+h) x
  unfold deviation
  rw [ha,hb]
  apply half_gap
  have h1 := abs_le.mp (middle_error hq hl hl' hM hR
    (show r ∈ Icc (0:ℝ) 1 from ⟨hr.1,by linarith [hr.2]⟩) hx)
  have h2 := abs_le.mp (middle_error hq hl hl' hM hR hr' hx)
  rw [abs_le]
  constructor <;> linarith

end SidonUpperBound
end
end

/-! ## Deviation -/

section
open MeasureTheory Set Filter
noncomputable section
namespace SidonUpperBound
set_option maxHeartbeats 1200000

theorem deviation_bound {A : Finset ℕ} {T M l q : ℝ} (ht : 0 ≤ T)
    (hq : 10^4 ≤ q) (hl : 100 ≤ l) (hl' : l ≤ 2*q)
    (hM : 0 < M) (hR : q/2 ≤ T/M)
    (hgg_x : ∀ r ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun x ↦ sidonW M T r x * sidonW M T r x) volume 0 T)
    (hgh_x : ∀ r ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun x ↦ sidonW M T r x * sidonS A M r x) volume 0 T)
    (hhh_x : ∀ r ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun x ↦ sidonS A M r x * sidonS A M r x) volume 0 T)
    (hgg_r : IntervalIntegrable (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonW M T r x * sidonW M T r x) volume 0 1)
    (hgh_r : IntervalIntegrable (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonW M T r x * sidonS A M r x) volume 0 1)
    (hhh_r : IntervalIntegrable (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonS A M r x * sidonS A M r x) volume 0 1) :
    0.118*T ≤ l^2*innerNu T (sidonW M T) (sidonW M T) -
      2*l*innerNu T (sidonW M T) (sidonS A M) + innerNu T (sidonS A M) (sidonS A M) := by
  let w := sidonW M T
  let s := sidonS A M
  let E := fun r => l^2*(4*r*∫ x in (0:ℝ)..T, w r x * w r x) -
    2*l*(4*r*∫ x in (0:ℝ)..T, w r x * s r x) + (4*r*∫ x in (0:ℝ)..T, s r x * s r x)
  have hi : IntervalIntegrable E volume 0 1 :=
    ((hgg_r.const_mul (l^2)).sub (hgh_r.const_mul (2*l))).add hhh_r
  have hid (r x : ℝ) : deviation A M T l r x =
      l^2 * (w r x * w r x) - 2*l*(w r x*s r x) + s r x*s r x := by
    unfold deviation w s
    ring
  have hd (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable (deviation A M T l r) volume 0 T := by
    simp only [show deviation A M T l r = _ from funext (hid r)]
    exact (((hgg_x r hr).const_mul (l^2)).sub ((hgh_x r hr).const_mul (2*l))).add (hhh_x r hr)
  have he (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      E r = 4*r*∫ x in (0:ℝ)..T, deviation A M T l r x := by
    simp only [hid, E, w, s]
    rw [intervalIntegral.integral_add (((hgg_x r hr).const_mul (l^2)).sub
      ((hgh_x r hr).const_mul (2*l))) (hhh_x r hr),
      intervalIntegral.integral_sub ((hgg_x r hr).const_mul (l^2))
      ((hgh_x r hr).const_mul (2*l)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have hn (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : 0 ≤ E r := by
    rw [he r hr]
    exact mul_nonneg (by linarith [hr.1]) (intervalIntegral.integral_nonneg ht fun x _ => sq_nonneg _)
  have H : ∫ r in (0:ℝ)..1, E r = l^2*innerNu T w w - 2*l*innerNu T w s + innerNu T s s := by
    unfold E w s innerNu
    rw [intervalIntegral.integral_add ((hgg_r.const_mul (l^2)).sub (hgh_r.const_mul (2*l))) hhh_r,
      intervalIntegral.integral_sub (hgg_r.const_mul (l^2)) (hgh_r.const_mul (2*l)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change 0.118*T ≤ l^2*innerNu T w w - 2*l*innerNu T w s + innerNu T s s
  rw [← H]
  let h := 1/(2*l)
  have hl0 : 0 < l := by linarith
  have hh : h ∈ Icc (0:ℝ) (1/100) := by
    unfold h
    exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 2*l)).mpr (by linarith)⟩
  have hprod : l*h=1/2 := by unfold h; field_simp
  refine weighted_shift ht hh.1 hh.2 hi hn ?_
  intro r hr
  have hr0 : r ∈ Icc (0:ℝ) 1 := ⟨hr.1,by linarith [hr.2]⟩
  have hr1 : r+h ∈ Icc (0:ℝ) 1 := ⟨by linarith [hr.1,hh.1],by linarith [hr.2,hh.2]⟩
  rw [he r hr0, he (r+h) hr1]
  have hp := pair_integral ht (hd r hr0) (hd (r+h) hr1)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun _ hx => simultaneous_gap A hq hl0 hl' hM hR hr hh hprod hx)
  have he' := intervalIntegral.integral_nonneg (μ := volume) (f := deviation A M T l (r+h)) ht
    (fun _ _ => sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hp hr.1, mul_nonneg hh.1 he']

end SidonUpperBound
end
end

/-! ## Refined -/

section
open MeasureTheory Set Filter
noncomputable section
namespace SidonUpperBound
set_option maxHeartbeats 1200000

/-- The integrability part below is adapted from the SidonUpperBound Authors'
    sidon_L2_inequality. We keep the residual in place of Cauchy--Schwarz. -/
theorem refined_energy {N M : ℕ} (hN : 1 ≤ N) (hM : 0 < M)
    (hR : 4 ≤ ((N : ℝ) - 1 + (M : ℝ)) / (M : ℝ))
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ))
    {q l : ℝ} (hq : 10^4 ≤ q) (hl : 100 ≤ l) (hl' : l ≤ 2*q)
    (hR' : q/2 ≤ ((N : ℝ) - 1 + (M : ℝ)) / (M : ℝ)) :
    let T : ℝ := (N : ℝ) - 1 + (M : ℝ)
    let R : ℝ := T / (M : ℝ)
    0.118*T ≤ l^2*((N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + 205 * T * (2 : ℝ) ^ (-R)) -
      2*l*((A.card : ℝ) * (M : ℝ)) +
      ((M : ℝ) ^ 2 + (4 / 3 : ℝ) * ((A.card : ℝ) - 1) * (M : ℝ) + 1 / 3) := by
  intro T R
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hT_nn : 0 ≤ T := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    simp only [T]
    linarith
  have hww_x : ∀ r ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun x ↦ sidonW (M : ℝ) T r x * sidonW (M : ℝ) T r x) volume 0 T :=
    fun _ _ ↦ intervalIntegrable_w_sq hM_pos
  have hwS_x : ∀ r ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun x ↦ sidonW (M : ℝ) T r x * sidonS A (M : ℝ) r x) volume 0 T := by
    intro r _
    have hmul : (fun x ↦ sidonW (M : ℝ) T r x * sidonS A (M : ℝ) r x) =
        fun x ↦ ∑ a ∈ A, sidonW (M : ℝ) T r x * f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) := by
      ext x; unfold sidonS; rw [Finset.mul_sum]
    rw [hmul]
    exact intervalIntegrable_finset_sum A _ fun a _ ↦ intervalIntegrable_w_mul_atom hM_pos a
  have hSS_x : ∀ r ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun x ↦ sidonS A (M : ℝ) r x * sidonS A (M : ℝ) r x) volume 0 T := by
    intro r _
    have hmul : (fun x ↦ sidonS A (M : ℝ) r x * sidonS A (M : ℝ) r x) =
        fun x ↦ ∑ a ∈ A, ∑ b ∈ A,
          f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) * f r ((x - ((b : ℝ) - 1)) / (M : ℝ)) := by
      ext x; unfold sidonS; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    rw [hmul]
    exact intervalIntegrable_finset_sum A _ fun a _ ↦
      intervalIntegrable_finset_sum A _ fun b _ ↦ intervalIntegrable_atom_mul_atom a b (M : ℝ) r 0 T
  have hwS_r : IntervalIntegrable
      (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonW (M : ℝ) T r x * sidonS A (M : ℝ) r x)
      volume 0 1 := by
    have hrew : (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonW (M : ℝ) T r x * sidonS A (M : ℝ) r x) =
        fun r ↦ ∑ a ∈ A, 4 * r *
          ∫ x in (0 : ℝ)..T, sidonW (M : ℝ) T r x * f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) := by
      ext r
      have hmul : (fun x ↦ sidonW (M : ℝ) T r x * sidonS A (M : ℝ) r x) =
          fun x ↦ ∑ a ∈ A, sidonW (M : ℝ) T r x * f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) := by
        ext x; unfold sidonS; rw [Finset.mul_sum]
      rw [hmul, integral_finset_sum A _ (fun a _ ↦ intervalIntegrable_w_mul_atom hM_pos a),
        Finset.mul_sum]
    rw [hrew]
    exact intervalIntegrable_finset_sum A _ fun a ha ↦ single_atom_inner_r_integrable hM_pos (hA ha)
  have hSS_r : IntervalIntegrable
      (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonS A (M : ℝ) r x * sidonS A (M : ℝ) r x)
      volume 0 1 := by
    have hrew : (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonS A (M : ℝ) r x * sidonS A (M : ℝ) r x) =
        fun r ↦ ∑ a ∈ A, ∑ b ∈ A, 4 * r *
          ∫ x in (0 : ℝ)..T, f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) *
            f r ((x - ((b : ℝ) - 1)) / (M : ℝ)) := by
      ext r
      have hmul : (fun x ↦ sidonS A (M : ℝ) r x * sidonS A (M : ℝ) r x) =
          fun x ↦ ∑ a ∈ A, ∑ b ∈ A,
            f r ((x - ((a : ℝ) - 1)) / (M : ℝ)) * f r ((x - ((b : ℝ) - 1)) / (M : ℝ)) := by
        ext x; unfold sidonS; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
      rw [hmul, integral_finset_sum A _ (fun a _ ↦
            intervalIntegrable_finset_sum A _ fun b _ ↦
              intervalIntegrable_atom_mul_atom a b (M : ℝ) r 0 T),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [integral_finset_sum A _ (fun b _ ↦ intervalIntegrable_atom_mul_atom a b (M : ℝ) r 0 T),
          Finset.mul_sum]
    rw [hrew]
    exact intervalIntegrable_finset_sum A _ fun a ha ↦
      intervalIntegrable_finset_sum A _ fun b hb ↦ pair_overlap_r_integrable hM_pos (hA ha) (hA hb)
  have hww_r : IntervalIntegrable
      (fun r ↦ 4 * r * ∫ x in (0 : ℝ)..T, sidonW (M : ℝ) T r x * sidonW (M : ℝ) T r x)
      volume 0 1 := by
    have hm_joint : Measurable (fun p : ℝ × ℝ ↦
        sidonW (M : ℝ) T p.1 p.2 * sidonW (M : ℝ) T p.1 p.2) := by
      have hm_w : Measurable (fun p : ℝ × ℝ ↦ sidonW (M : ℝ) T p.1 p.2) := by
        unfold sidonW psi
        have h1 : Measurable (fun p : ℝ × ℝ ↦ U (p.2 / (M : ℝ) - (1 - p.1) / 2)) :=
          measurable_U.comp ((measurable_snd.div_const (M : ℝ)).sub
            ((measurable_const.sub measurable_fst).div_const 2))
        have h2 : Measurable (fun p : ℝ × ℝ ↦ U (p.2 / (M : ℝ) - (1 + p.1) / 2)) :=
          measurable_U.comp ((measurable_snd.div_const (M : ℝ)).sub
            ((measurable_const.add measurable_fst).div_const 2))
        have h3 : Measurable (fun p : ℝ × ℝ ↦ U ((T - p.2) / (M : ℝ) - (1 - p.1) / 2)) :=
          measurable_U.comp (((measurable_const.sub measurable_snd).div_const (M : ℝ)).sub
            ((measurable_const.sub measurable_fst).div_const 2))
        have h4 : Measurable (fun p : ℝ × ℝ ↦ U ((T - p.2) / (M : ℝ) - (1 + p.1) / 2)) :=
          measurable_U.comp (((measurable_const.sub measurable_snd).div_const (M : ℝ)).sub
            ((measurable_const.add measurable_fst).div_const 2))
        exact (((h1.sub h2).div_const 2).add ((h3.sub h4).div_const 2)).sub measurable_fst
      exact hm_w.mul hm_w
    have hm_int : Measurable
        (fun r : ℝ ↦ ∫ x in (0 : ℝ)..T, sidonW (M : ℝ) T r x * sidonW (M : ℝ) T r x) := by
      simp_rw [intervalIntegral.integral_of_le hT_nn]
      exact hm_joint.stronglyMeasurable.integral_prod_right'.measurable
    refine intervalIntegrable_of_measurable_bounded
      ((measurable_const.mul measurable_id).mul hm_int)
      (C := 4 * (T * (4 * U (R + 1) + 1) ^ 2)) fun r hr ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hr
    have hbx : |∫ x in (0 : ℝ)..T, sidonW (M : ℝ) T r x * sidonW (M : ℝ) T r x| ≤
        T * (4 * U (R + 1) + 1) ^ 2 := by
      calc |∫ x in (0 : ℝ)..T, sidonW (M : ℝ) T r x * sidonW (M : ℝ) T r x|
          ≤ ∫ x in (0 : ℝ)..T, |sidonW (M : ℝ) T r x * sidonW (M : ℝ) T r x| :=
            intervalIntegral.abs_integral_le_integral_abs hT_nn
        _ ≤ ∫ _x in (0 : ℝ)..T, (4 * U (R + 1) + 1) ^ 2 := by
            refine intervalIntegral.integral_mono_on hT_nn
              (intervalIntegrable_w_sq hM_pos).abs intervalIntegrable_const fun x hx ↦ ?_
            have hw := abs_sidonW_le (M := (M : ℝ)) (T := T) (r := r) hM_pos hx.1 hx.2
            have hu1 : U (T / (M : ℝ) - (1 - r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R]; linarith [hr.1, hr.2])
            have hu2 : U (T / (M : ℝ) - (1 + r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R]; linarith [hr.1, hr.2])
            have hu3 : U ((T - 0) / (M : ℝ) - (1 - r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R, sub_zero]; linarith [hr.1, hr.2])
            have hu4 : U ((T - 0) / (M : ℝ) - (1 + r) / 2) ≤ U (R + 1) :=
              monotone_U (by simp only [R, sub_zero]; linarith [hr.1, hr.2])
            have hr_abs : |r| ≤ 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
            have hw' : |sidonW (M : ℝ) T r x| ≤ 4 * U (R + 1) + 1 := by linarith
            rw [abs_mul]
            have hmul := mul_le_mul hw' hw' (abs_nonneg _) (by linarith [U_nonneg (R + 1)])
            linarith
        _ = T * (4 * U (R + 1) + 1) ^ 2 := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg hr.1]
    exact mul_le_mul (by linarith [hr.2]) hbx (abs_nonneg _) (by norm_num)
  have ha := deviation_bound hT_nn hq hl hl' hM_pos hR' hww_x hwS_x hSS_x hww_r hwS_r hSS_r
  have h1 := innerNu_w_S hA hM_pos
  have h2 := innerNu_S_S_le hM hA hS
  have h3 := innerNu_w_w_le hN hM_pos hR
  rw [h1] at ha
  exact ha.trans (add_le_add (sub_le_sub (mul_le_mul_of_nonneg_left h3 (sq_nonneg l)) le_rfl) h2)
end SidonUpperBound
end
end

/-! ## Close -/

section
open MeasureTheory Set Filter
noncomputable section
namespace SidonUpperBound
set_option maxHeartbeats 1200000

theorem finish_estimate {q l m k : ℝ} (hq : 10^4 ≤ q) (hl : 100 ≤ l)
    (hl2 : l^2=2*q^2) (hm : 1 ≤ m) (hm' : m ≤ l*q^2) (hd : l*q^2-1 ≤ m)
    (ha : 0.118*q^4 ≤ l^2*(q^4 + 2/3*m) - 2*l*(k*m) +
       (m^2 + 4/3*(k-1)*m + 1/3)) :
    k ≤ q^2 + 2/3*l + 5/12 := by
  let z := q^2 + 2/3*l + 5/12
  by_contra! hn
  have hfac : 0 ≤ (2*l-4/3)*m := mul_nonneg (by linarith) (by linarith)
  have hbad := mul_le_mul_of_nonneg_left (show z ≤ k from hn.le) hfac
  have hsq : (m-l*q^2)^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hd)]
  have hprod : m*l ≤ 2*q^4 := by
    calc m*l ≤ l*q^2*l := mul_le_mul_of_nonneg_right hm' (by linarith)
         _ = l^2*q^2 := by ring
         _ = 2*q^4 := by rw [hl2]; ring
  have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^4) hq 4
  unfold z at hbad
  linarith only [ha,hbad,hsq,hprod,hm,h4,congrArg (fun a : ℝ => a*m) hl2]

end SidonUpperBound
end
end

/-! ## Final -/

section
open SidonUpperBound

set_option maxHeartbeats 1200000

theorem interval_sidon_improved {N : ℕ} (hN : 10 ^ 16 ≤ N)
    {A : Finset ℕ} (ha : A ⊆ Finset.Icc 1 N) (hs : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ Real.sqrt (N : ℝ) +
      (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (4⁻¹ : ℝ) + 5 / 12 := by
  let q := (N:ℝ) ^ (4⁻¹:ℝ)
  let l := Real.sqrt 2 * q
  let M : ℕ := Nat.floor (Real.sqrt 2 * (N : ℝ) ^ (3/4:ℝ))
  let T := (N:ℝ)-1+M
  have hN' : 10^7 ≤ N := le_trans (by norm_num) hN
  have hn : (10:ℝ)^16 ≤ N := by exact_mod_cast hN
  obtain ⟨hq0,hq2,_,hq4⟩ := fourth_root_pows (show (0:ℝ)<N by linarith)
  change q^4 = (N:ℝ) at hq4
  change 0 < q at hq0
  have hq : 10^4 ≤ q := by
    by_contra! h
    have := pow_lt_pow_left₀ h hq0.le (by norm_num : (4:ℕ) ≠ 0)
    linarith
  have hl : 100 ≤ l := by
    unfold l
    nlinarith [mul_le_mul_of_nonneg_right sqrt_two_bounds.1.le hq0.le]
  have hl' : l ≤ 2*q := mul_le_mul_of_nonneg_right (by linarith [sqrt_two_bounds.2]) hq0.le
  have hl2 : l^2=2*q^2 := by unfold l; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨hm0,hmu,hmd,_,hr0,hr⟩ := scale_bounds hN'
  have hmp : (0:ℝ)<M := by
    exact lt_trans (by positivity) hm0
  have hmn : 0 < M := Nat.cast_pos.mp hmp
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hmn
  have hR : q/2 ≤ T/M := by
    have hs2 : q/2 ≤ q/Real.sqrt 2 :=
      div_le_div_of_nonneg_left hq0.le (by positivity) (by linarith [sqrt_two_bounds.2])
    exact le_trans hs2 (le_trans (le_add_of_nonneg_right (by norm_num)) hr0.le)
  have hb := refined_energy (le_trans (by norm_num) hN) hmn hr ha hs hq hl hl' hR
  have he := eps_lt hN'
  let e := 205*T*(2:ℝ)^(-(T/M))
  change e < 0.003 at he
  change 0.118*T ≤ l^2*((N:ℝ)-1+2/3*M+e) - 2*l*((A.card:ℝ)*M) +
      ((M:ℝ)^2+4/3*((A.card:ℝ)-1)*M+1/3) at hb
  have hT : (N:ℝ) ≤ T := by unfold T; linarith
  have he' := mul_le_mul_of_nonneg_left (show e ≤ 1 by linarith) (sq_nonneg l)
  have hq3 : l*q^2 = Real.sqrt 2*q^3 := by unfold l; ring
  have hu : (M:ℝ) ≤ l*q^2 := hq3.symm ▸ hmu
  have hd : l*q^2-1 ≤ (M:ℝ) := by rw [hq3]; exact hmd.le
  have hmain := finish_estimate (k := A.card) hq hl hl2 hm hu hd (by
    rw [hq4]
    linarith only [hb,he',hT])
  rw [show Real.sqrt (N:ℝ)=q^2 from hq2.symm]
  change (A.card:ℝ) ≤ q^2+(2*Real.sqrt 2/3)*q+5/12
  unfold l at hmain
  linarith only [hmain]

/-- The extremal cardinality, with the same convention as the source project. -/
theorem maximum_sidon_improved (N : ℕ) (hN : 10 ^ 16 ≤ N) :
    Green31.F N ≤ Real.sqrt (N : ℝ) + (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (4⁻¹ : ℝ) + 5 / 12 := by
  unfold Green31.F Finset.maxSidonSubsetCard
  let S := (Finset.Icc 1 N).powerset.filter fun B : Finset ℕ ↦ IsSidon (B : Set ℕ)
  have hne : S.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro i₁ hi₁
    simp at hi₁
  obtain ⟨A, hA_mem, hA_eq⟩ := Finset.exists_mem_eq_sup S hne Finset.card
  rw [show S.sup Finset.card = A.card from hA_eq]
  obtain ⟨hA_pow, hA_sidon⟩ := Finset.mem_filter.mp hA_mem
  have hA_sub : A ⊆ Finset.Icc 1 N := Finset.mem_powerset.mp hA_pow
  exact interval_sidon_improved hN hA_sub hA_sidon
end

/-! ## Strict -/

section
namespace SidonRefinement
open SidonUpperBound

def length (j : ℕ) := (72*j^2)^2 + 81*j^2
def threshold (j : ℕ) := 72*j^2 + 8*j + 1

theorem sequence_bounds (j : ℕ) (hj : 10000 ≤ j) :
    let N := length j
    let v := Real.sqrt (N:ℝ) + (2 * Real.sqrt 2 / 3) * (N:ℝ) ^ (4⁻¹:ℝ)
    10^16 ≤ N ∧ (threshold j:ℝ) ≤ v + 4/9 ∧ v + 5/12 < threshold j := by
  intro N v
  have hj' : (10000:ℝ) ≤ j := by exact_mod_cast hj
  have hj2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000) hj' 2
  have hlen : (N:ℝ) = (72*(j:ℝ)^2)^2 + 81*(j:ℝ)^2 := by
    unfold N length
    push_cast
    rfl
  have hsize : 10^16 ≤ N := by
    have h : (10:ℝ)^16 ≤ N := by
      nlinarith only [hlen,hj2,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000^2) hj2 2]
    exact_mod_cast h
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let u := Real.sqrt (N:ℝ)
  let w := (2 * Real.sqrt 2 / 3) * (N:ℝ) ^ (4⁻¹:ℝ)
  have hu : u^2 = (N:ℝ) := Real.sq_sqrt hn.le
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hw : w^2 = 8/9*u := by
    unfold w u
    rw [mul_pow, (fourth_root_pows hn).2.1, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hw0 : 0 ≤ w := by unfold w; positivity
  have lo : 72*(j:ℝ)^2 + 0.56 ≤ u := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h hu0 (by norm_num : (2:ℕ) ≠ 0)
    linarith only [hu,hlen,hp,hj2]
  have hi : u < 72*(j:ℝ)^2 + 0.563 := by
    by_contra! h
    have hp := pow_le_pow_left₀ (by positivity) h 2
    linarith only [hu,hlen,hp,hj2]
  have wl : 8*(j:ℝ) ≤ w := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h hw0 (by norm_num : (2:ℕ) ≠ 0)
    linarith only [lo,hw,hp]
  have wh : w < 8*(j:ℝ)+0.01 := by
    by_contra! h
    have hp := pow_le_pow_left₀ (by positivity) h 2
    linarith only [hi,hw,hp,hj']
  have ht : (threshold j:ℝ) = 72*(j:ℝ)^2 + 8*j + 1 := by
    unfold threshold
    push_cast
    rfl
  change 10^16 ≤ N ∧ (threshold j:ℝ) ≤ u+w+4/9 ∧ u+w+5/12 < threshold j
  exact ⟨hsize,by linarith only [ht,lo,wl],by linarith only [ht,hi,wh]⟩

theorem strict_sequence (j : ℕ) (hj : 10000 ≤ j) :
    let N := length j
    Green31.F N < threshold j ∧
    (threshold j:ℝ) ≤ Real.sqrt (N:ℝ) + (2 * Real.sqrt 2 / 3) * (N:ℝ) ^ (4⁻¹:ℝ) + 4/9 := by
  obtain ⟨hn,hl,hu⟩ := sequence_bounds j hj
  exact ⟨lt_of_le_of_lt (maximum_sidon_improved _ hn) hu,hl⟩

theorem arbitrarily_large (B : ℕ) :
    ∃ N k : ℕ, B < N ∧ Green31.F N < k ∧
      (k:ℝ) ≤ Real.sqrt (N:ℝ) + (2 * Real.sqrt 2 / 3) * (N:ℝ) ^ (4⁻¹:ℝ) + 4/9 := by
  let j := B+10000
  refine ⟨length j, threshold j, ?_, strict_sequence j (by unfold j; omega)⟩
  unfold length
  have hj : B < j := by unfold j; omega
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) j
  omega

end SidonRefinement
end

/-! # Dependency reports -/
#print axioms IsSidon
#print axioms Finset.maxSidonSubsetCard
#print axioms Green31.F
#print axioms SidonUpperBound.integral_eq_sub_of_hasDerivAt_except
#print axioms SidonUpperBound.integral_eq_sub_of_hasDerivAt_except₂
#print axioms SidonUpperBound.eq_of_hasDerivAt_zero_except₂
#print axioms SidonUpperBound.uTerm
#print axioms SidonUpperBound.U
#print axioms SidonUpperBound.U'
#print axioms SidonUpperBound.uTerm_of_lt
#print axioms SidonUpperBound.uTerm_of_le
#print axioms SidonUpperBound.uTerm_zero_of_nonneg
#print axioms SidonUpperBound.uTerm_self_of_pos
#print axioms SidonUpperBound.U_of_neg
#print axioms SidonUpperBound.U_eq_sum_uTerm
#print axioms SidonUpperBound.U_of_mem_Icc_zero_one
#print axioms SidonUpperBound.U_zero
#print axioms SidonUpperBound.U_one
#print axioms SidonUpperBound.U_of_mem_Icc_one_two
#print axioms SidonUpperBound.continuous_uTerm_of_pos
#print axioms SidonUpperBound.continuousOn_U_Ici
#print axioms SidonUpperBound.continuousAt_U
#print axioms SidonUpperBound.measurable_U
#print axioms SidonUpperBound.measurable_U'
#print axioms SidonUpperBound.continuousOn_U'_Ici
#print axioms SidonUpperBound.U'_of_mem_Ico_zero_one
#print axioms SidonUpperBound.continuousAt_U'
#print axioms SidonUpperBound.uPoly
#print axioms SidonUpperBound.hasDerivAt_uPoly_succ
#print axioms SidonUpperBound.hasDerivAt_uTerm_zero
#print axioms SidonUpperBound.hasDerivAt_uTerm_one
#print axioms SidonUpperBound.hasDerivAt_uTerm_ge_two
#print axioms SidonUpperBound.hasDerivAt_U
#print axioms SidonUpperBound.intervalIntegrable_U
#print axioms SidonUpperBound.intervalIntegrable_U'
#print axioms SidonUpperBound.integral_U'_eq_sub
#print axioms SidonUpperBound.renewal_F1
#print axioms SidonUpperBound.renewal_F2
#print axioms SidonUpperBound.integral_mul_U'_eq_one
#print axioms SidonUpperBound.U'_sub_two_eq_integral
#print axioms SidonUpperBound.integral_abs_one_sub_two_mul
#print axioms SidonUpperBound.abs_U'_sub_two_le_zpow
#print axioms SidonUpperBound.abs_U'_sub_two_le
#print axioms SidonUpperBound.U'_pos
#print axioms SidonUpperBound.monotone_U
#print axioms SidonUpperBound.U_nonneg
#print axioms SidonUpperBound.two_div_log_two_lt_three
#print axioms SidonUpperBound.abs_E_sub_le
#print axioms SidonUpperBound.abs_U_sub_linear_le
#print axioms SidonUpperBound.intervalIntegrable_of_measurable_bounded
#print axioms SidonUpperBound.intervalIntegral_swap_continuousOn
#print axioms SidonUpperBound.f
#print axioms SidonUpperBound.psi
#print axioms SidonUpperBound.delta
#print axioms SidonUpperBound.Phi
#print axioms SidonUpperBound.f_symm
#print axioms SidonUpperBound.f_of_mem
#print axioms SidonUpperBound.f_of_lt
#print axioms SidonUpperBound.f_of_gt
#print axioms SidonUpperBound.measurable_f
#print axioms SidonUpperBound.measurable_psi
#print axioms SidonUpperBound.abs_U_le_of_le
#print axioms SidonUpperBound.abs_psi_le_bound
#print axioms SidonUpperBound.intervalIntegrable_psi
#print axioms SidonUpperBound.intervalIntegrable_psi_sq
#print axioms SidonUpperBound.continuousAt_psi
#print axioms SidonUpperBound.H
#print axioms SidonUpperBound.integral_psi_mul_f
#print axioms SidonUpperBound.H_eq_sub_integrals
#print axioms SidonUpperBound.continuous_H
#print axioms SidonUpperBound.Phi_eq_one
#print axioms SidonUpperBound.fixed_r_energy_identity
#print axioms SidonUpperBound.swap_U'_mul_H
#print axioms SidonUpperBound.tailInner
#print axioms SidonUpperBound.U_eq_energy_add_tail
#print axioms SidonUpperBound.abs_delta_le
#print axioms SidonUpperBound.boundary_L2_bound
#print axioms SidonUpperBound.two_sqrt_two_div_three_lt
#print axioms SidonUpperBound.sqrt_two_bounds
#print axioms SidonUpperBound.fourth_root_pows
#print axioms SidonUpperBound.fourth_root_ge
#print axioms SidonUpperBound.scale_bounds
#print axioms SidonUpperBound.antitoneOn_quartic_exp
#print axioms SidonUpperBound.eps_lt
#print axioms SidonUpperBound.intervalIntegrable_finset_sum
#print axioms SidonUpperBound.integral_finset_sum
#print axioms SidonUpperBound.isSidon_diff_injOn
#print axioms SidonUpperBound.two_mul_card_lt_pairs
#print axioms SidonUpperBound.erdos_turan_bound
#print axioms SidonUpperBound.innerNu
#print axioms SidonUpperBound.quadratic_discriminant_le
#print axioms SidonUpperBound.innerNu_cauchy_schwarz
#print axioms SidonUpperBound.sidonS
#print axioms SidonUpperBound.sidonW
#print axioms SidonUpperBound.kernelG
#print axioms SidonUpperBound.kernelG_nonneg
#print axioms SidonUpperBound.kernelG_even
#print axioms SidonUpperBound.kernelG_zero
#print axioms SidonUpperBound.measurable_sidonW
#print axioms SidonUpperBound.measurable_atomF
#print axioms SidonUpperBound.abs_sidonW_le
#print axioms SidonUpperBound.intervalIntegrable_w_mul_atom
#print axioms SidonUpperBound.intervalIntegrable_atom_mul_atom
#print axioms SidonUpperBound.intervalIntegrable_w_sq
#print axioms SidonUpperBound.integral_f_eq_r
#print axioms SidonUpperBound.single_atom_inner_x
#print axioms SidonUpperBound.single_atom_inner_r_integrable
#print axioms SidonUpperBound.single_atom_inner
#print axioms SidonUpperBound.innerNu_w_S
#print axioms SidonUpperBound.overlap_integral_x
#print axioms SidonUpperBound.integral_4r_max_eq_kernelG
#print axioms SidonUpperBound.pair_overlap_r_integrable
#print axioms SidonUpperBound.sum_nat_cast_Icc
#print axioms SidonUpperBound.sum_nat_cast_cube_Icc
#print axioms SidonUpperBound.two_mul_sum_kernelG_Icc
#print axioms SidonUpperBound.innerNu_S_S_le
#print axioms SidonUpperBound.innerNu_w_w_le
#print axioms SidonUpperBound.half_gap
#print axioms SidonUpperBound.small_tail
#print axioms SidonUpperBound.pair_integral
#print axioms SidonUpperBound.weighted_shift
#print axioms SidonUpperBound.window_integer
#print axioms SidonUpperBound.middle_error
#print axioms SidonUpperBound.deviation
#print axioms SidonUpperBound.simultaneous_gap
#print axioms SidonUpperBound.deviation_bound
#print axioms SidonUpperBound.refined_energy
#print axioms SidonUpperBound.finish_estimate
#print axioms interval_sidon_improved
#print axioms maximum_sidon_improved
#print axioms SidonRefinement.length
#print axioms SidonRefinement.threshold
#print axioms SidonRefinement.sequence_bounds
#print axioms SidonRefinement.strict_sequence
#print axioms SidonRefinement.arbitrarily_large
