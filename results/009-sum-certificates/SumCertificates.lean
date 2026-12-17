import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Finite telescoping with checked endpoints
Mounir Sy. The checker operates on exact rational values at any finite size.
The recurrence proofs establish acceptance symbolically at every allowed size.
-/

namespace SumCertificates
open Finset

def accept (N : ℕ) (F G : ℕ → ℚ) : Bool :=
  decide (G N = G 0) &&
    (List.range N).all fun k => decide (F k = G (k+1) - G k)

theorem accept_iff (N : ℕ) (F G : ℕ → ℚ) :
    accept N F G = true ↔ G N = G 0 ∧ ∀ k < N, F k = G (k+1) - G k := by
  simp [accept, List.all_eq_true]

theorem sound (N : ℕ) (F G : ℕ → ℚ) (h : accept N F G = true) :
    (∑ k ∈ range N, F k) = 0 := by
  obtain ⟨he,hk⟩ := (accept_iff N F G).mp h
  rw [sum_congr (s₂ := range N) (g := fun k => G (k+1) - G k) rfl
        (fun k h => hk k (mem_range.mp h)), sum_range_sub, he, sub_self]

theorem complete (N : ℕ) (F : ℕ → ℚ) :
    (∃ G, accept N F G = true) ↔ (∑ k ∈ range N, F k) = 0 := by
  constructor
  · rintro ⟨G,h⟩
    exact sound N F G h
  · intro h
    refine ⟨fun j => ∑ k ∈ range j, F k, (accept_iff _ _ _).mpr ⟨by simp [h], ?_⟩⟩
    intro k _
    simp [sum_range_succ]

theorem close (N : ℕ) (F G : ℕ → ℚ) (s : ℚ)
    (hs : s = ∑ k ∈ range N, F k) (he : G N = G 0)
    (hd : ∀ k < N, F k = G (k+1) - G k) : s = 0 :=
  hs.trans (sound N F G ((accept_iff N F G).mpr ⟨he,hd⟩))

/-- Factor the normalized row combination and verify a polynomial identity.
Only the overall scale must be nonzero. Neither local factor is divided out. -/
theorem factored (N : ℕ) (F T L R Q : ℕ → ℚ) (s c : ℚ) (hc : c ≠ 0)
    (hs : c * s = ∑ k ∈ range N, F k)
    (he : T N * L N * Q N = T 0 * L 0 * Q 0)
    (step : ∀ k < N, T (k+1) * L (k+1) = T k * R k)
    (cert : ∀ k < N, F k = T k * (R k * Q (k+1) - L k * Q k)) : s = 0 := by
  apply (mul_eq_zero.mp (show c * s = 0 from ?_)).resolve_left hc
  apply close N F (fun k => T k * L k * Q k) _ hs he
  intro k hk
  rw [step k hk, cert k hk]
  ring

end SumCertificates

/-!
# A binomial recurrence for OEIS A137644
Mounir Sy

The proof uses rational arithmetic, finite sums and an explicit telescoping
identity. The upper limits and both endpoint terms are part of the proof.
-/

namespace HannaDiagonal
open Finset

/-- The defining sum of Paul D. Hanna, embedded in the rationals. -/
def a (n : ℕ) : ℚ :=
  ∑ k ∈ range (n+1), (Nat.choose (n+k) k : ℚ) * Nat.choose (n+k) (n-k)

/-- Out-of-range binomial coefficients vanish with this choice of lower index. -/
def f (n k : ℕ) : ℚ := (Nat.choose (n+k) k : ℚ) * Nat.choose (n+k) (2*k)

theorem outside (n k : ℕ) (h : n < k) : f n k = 0 := by
  unfold f
  rw [Nat.choose_eq_zero_of_lt (show n+k < 2*k by omega)]
  simp

theorem pad (n N : ℕ) (h : n ≤ N) : a n = ∑ k ∈ range (N+1), f n k := by
  calc
    a n = ∑ k ∈ range (n+1), f n k := by
      apply sum_congr rfl
      intro k hk
      have := mem_range.mp hk
      unfold f
      rw [Nat.choose_symm_of_eq_add (show n+k = (n-k) + 2*k by omega)]
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro k _ hk
      apply outside
      simp only [mem_range] at hk
      omega

theorem up (n k : ℕ) :
    (Nat.choose (n+1) k : ℚ) * ((n:ℚ)+1-k) = (Nat.choose n k : ℚ) * (n+1) := by
  by_cases h : k ≤ n+1
  · have h₀ := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq n k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h] at h₀
    push_cast at h₀
    exact h₀.symm
  · rw [Nat.choose_eq_zero_of_lt (by omega : n+1 < k),
        Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp

theorem diag (n k : ℕ) :
    (Nat.choose (n+1) (k+1) : ℚ) * ((k:ℚ)+1) = (Nat.choose n k : ℚ) * (n+1) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq n k)
  push_cast at h
  rw [← h, mul_comm]

theorem right (n k : ℕ) :
    (Nat.choose n (k+1) : ℚ) * ((k:ℚ)+1) = (Nat.choose n k : ℚ) * (n-k : ℚ) := by
  by_cases h : k ≤ n
  · have h₀ := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq n k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h] at h₀
    push_cast at h₀
    exact h₀
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1),
        Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp

def b (k : ℚ) : ℚ := 2*k^2*(2*k-1)

theorem shift_n (n k : ℕ) :
    f (n+1) k * ((n:ℚ)+1) * (n+1-k : ℚ) = f n k * ((n:ℚ)+k+1)^2 := by
  have h₁ := up (n+k) k
  have h₂ := up (n+k) (2*k)
  push_cast at h₁ h₂
  unfold f
  rw [show n+1+k = n+k+1 by omega]
  linear_combination
    (Nat.choose (n+k+1) (2*k) : ℚ) * ((n:ℚ)+1-k) * h₁ +
    (Nat.choose (n+k) k : ℚ) * ((n:ℚ)+k+1) * h₂

theorem shift_k (n k : ℕ) :
    f n (k+1) * b (k+1) = f n k * ((n:ℚ)+k+1)^2 * (n-k : ℚ) := by
  have h₁ := diag (n+k) k
  have h₂ := diag (n+k) (2*k+1)
  have h₃ := right (n+k) (2*k)
  push_cast at h₁ h₂ h₃
  unfold f b
  rw [show n+(k+1) = n+k+1 by omega, show 2*(k+1) = 2*k+1+1 by omega]
  linear_combination
    (Nat.choose (n+k+1) (2*k+1+1) : ℚ) * (2*(k:ℚ)+2) * (2*(k:ℚ)+1) * h₁ +
    (Nat.choose (n+k) k : ℚ) * ((n:ℚ)+k+1) * (2*(k:ℚ)+1) * h₂ +
    (Nat.choose (n+k) k : ℚ) * ((n:ℚ)+k+1)^2 * h₃


def u (n k : ℚ) := (n+k)^2
def v (n k : ℚ) := n*(n-k)

def w0 (n k : ℚ) := u n k * u (n-1) k * u (n-2) k * u (n-3) k
def w1 (n k : ℚ) := v n k * u (n-1) k * u (n-2) k * u (n-3) k
def w2 (n k : ℚ) := v n k * v (n-1) k * u (n-2) k * u (n-3) k
def w3 (n k : ℚ) := v n k * v (n-1) k * v (n-2) k * u (n-3) k
def w4 (n k : ℚ) := v n k * v (n-1) k * v (n-2) k * v (n-3) k

def t (m k : ℕ) : ℚ := f (m+4) k / w0 (m+4) k

theorem w0_pos (m k : ℕ) : 0 < w0 (m+4) k := by
  unfold w0 u
  have h₁ : (m:ℚ)+4-1 = m+3 := by ring
  have h₂ : (m:ℚ)+4-2 = m+2 := by ring
  have h₃ : (m:ℚ)+4-3 = m+1 := by ring
  rw [h₁,h₂,h₃]
  positivity

theorem normalize0 (m k : ℕ) : f (m+4) k = w0 (m+4) k * t m k := by
  rw [t, mul_div_cancel₀ _ (w0_pos m k).ne']

theorem down (n k : ℕ) (z : ℚ) (h : f (n+1) k = u (n+1) k * z) :
    f n k = v (n+1) k * z := by
  apply mul_right_cancel₀ (show ((n:ℚ)+k+1)^2 ≠ 0 by positivity)
  rw [← shift_n, h]
  unfold u v
  ring

theorem normalize1 (m k : ℕ) : f (m+3) k = w1 (m+4) k * t m k := by
  let z := u ((m:ℚ)+4-1) k * u ((m:ℚ)+4-2) k * u ((m:ℚ)+4-3) k * t m k
  have h := down (m+3) k z (by
    rw [normalize0]
    push_cast
    unfold z w0 u
    ring)
  rw [h]
  push_cast
  unfold z w1 v
  ring

theorem normalize2 (m k : ℕ) : f (m+2) k = w2 (m+4) k * t m k := by
  let z := v (m+4) k * u ((m:ℚ)+4-2) k * u ((m:ℚ)+4-3) k * t m k
  have h := down (m+2) k z (by
    rw [normalize1]
    push_cast
    unfold z w1 u
    ring)
  rw [h]
  push_cast
  unfold z w2 v
  ring

theorem normalize3 (m k : ℕ) : f (m+1) k = w3 (m+4) k * t m k := by
  let z := v (m+4) k * v ((m:ℚ)+4-1) k * u ((m:ℚ)+4-3) k * t m k
  have h := down (m+1) k z (by
    rw [normalize2]
    push_cast
    unfold z w2 u
    ring)
  rw [h]
  push_cast
  unfold z w3 v
  ring

theorem normalize4 (m k : ℕ) : f m k = w4 (m+4) k * t m k := by
  let z := v (m+4) k * v ((m:ℚ)+4-1) k * v ((m:ℚ)+4-2) k * t m k
  have h := down m k z (by
    rw [normalize3]
    unfold z w3 u
    ring)
  rw [h]
  unfold z w4 v
  ring

set_option maxHeartbeats 800000 in
theorem t_move (m k : ℕ) :
    t m (k+1) * b (k+1) = t m k * u ((m:ℚ)+4-3) k * ((m:ℚ)+4-k) := by
  have h := shift_k (m+4) k
  rw [normalize0, normalize0] at h
  push_cast at h
  apply mul_left_cancel₀ (w0_pos m (k+1)).ne'
  push_cast
  rw [← mul_assoc, h]
  unfold w0 u
  ring


def c0 (n : ℚ) := 45*n*(n-1)
def c1 (n : ℚ) := -2*(157*n-66)*(n-1)
def c2 (n : ℚ) := 12*(-3*n^2+21*n-26)
def c3 (n : ℚ) := -2*(14*n+3)*(n-2)
def c4 (n : ℚ) := -4*(2*n-5)*(n-3)

/-- The polynomial part of a first-difference certificate. -/
def q (n k : ℚ) : ℚ := -n*(n-1) * (
  9*k^5 + (133*n-129)*k^4 + (534*n^2-1468*n+693)*k^3 +
  (982*n^3-4682*n^2+6215*n-1791)*k^2 +
  (881*n^4-6228*n^3+14731*n^2-12746*n+2490)*k +
  (n-3)*(n-2)*(341*n^3-1628*n^2+2015*n-540))

set_option maxHeartbeats 4000000 in
theorem certificate (n k : ℚ) :
    c0 n*w0 n k + c1 n*w1 n k + c2 n*w2 n k + c3 n*w3 n k + c4 n*w4 n k =
    u (n-3) k*(n-k)*q n (k+1) - b k*q n k := by
  unfold c0 c1 c2 c3 c4 w0 w1 w2 w3 w4 u v q b
  ring

def g (m k : ℕ) := t m k * b k * q (m+4) k

theorem difference (m k : ℕ) :
    c0 (m+4)*f (m+4) k + c1 (m+4)*f (m+3) k + c2 (m+4)*f (m+2) k +
    c3 (m+4)*f (m+1) k + c4 (m+4)*f m k = g m (k+1) - g m k := by
  rw [normalize0, normalize1, normalize2, normalize3, normalize4]
  unfold g
  push_cast
  rw [t_move]
  linear_combination t m k * certificate (m+4) k

theorem boundary (m : ℕ) : g m 0 = 0 ∧ g m (m+5) = 0 := by
  constructor
  · simp [g, b]
  · simp [g, t, outside (m+4) (m+5) (by omega)]

/-- The recurrence holds from its first complete window, n = m+4. -/
theorem recurrence (m : ℕ) :
    c0 (m+4)*a (m+4) + c1 (m+4)*a (m+3) + c2 (m+4)*a (m+2) +
    c3 (m+4)*a (m+1) + c4 (m+4)*a m = 0 := by
  rw [pad (m+4) (m+4) le_rfl, pad (m+3) (m+4) (by omega),
      pad (m+2) (m+4) (by omega), pad (m+1) (m+4) (by omega), pad m (m+4) (by omega)]
  simp only [mul_sum, ← sum_add_distrib]
  exact SumCertificates.close (m+5) _ (g m) _ rfl
    ((boundary m).2.trans (boundary m).1.symm) (fun k _ => difference m k)

end HannaDiagonal

/-!
# Uniform recurrences for Hanna's array (A137634) and the row A137637
Mounir Sy

Binomial coefficients use integer lower indices and vanish outside the
ordinary range. Every sum and certificate is interpreted over the rationals.
-/

namespace HannaRows
open Finset

def a (r n : ℕ) : ℚ := ∑ k ∈ range (n+1),
  (Nat.choose (2*k+r) k : ℚ) * Nat.choose (2*k+r) (n-k)

def z (N : ℕ) (l : ℤ) : ℚ :=
  if l < 0 then 0 else Nat.choose N l.toNat

theorem z_out (N : ℕ) (l : ℤ) (h : (N:ℤ) < l) : z N l = 0 := by
  rw [z, if_neg (by omega), Nat.choose_eq_zero_of_lt (show N < l.toNat by omega)]
  simp

theorem z_up (N : ℕ) (l : ℤ) :
    z (N+1) l * ((N:ℚ)+1-l) = z N l * ((N:ℚ)+1) := by
  by_cases hn : l < 0
  · simp [z, hn]
  by_cases h : l ≤ N+1
  · have ht : l.toNat ≤ N+1 := by omega
    have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq N l.toNat)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ht] at e
    have hl : (l.toNat : ℚ) = l := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ l)
    push_cast at e
    rw [hl] at e
    simpa only [z, if_neg hn] using e.symm
  · rw [z_out _ _ (by omega), z_out _ _ (by omega), zero_mul, zero_mul]

theorem z_diag (N : ℕ) (l : ℤ) :
    z (N+1) l * (l:ℚ) = z N (l-1) * ((N:ℚ)+1) := by
  by_cases hn : l ≤ 0
  · rcases lt_or_eq_of_le hn with h | h
    · simp [z, h, show l-1 < 0 by omega]
    · subst l
      norm_num [z]
  have hl : ((l-1).toNat : ℚ) + 1 = l := by
    exact_mod_cast (show (((l-1).toNat : ℤ)+1) = l by omega)
  have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq N (l-1).toNat)
  push_cast at e
  rw [hl, show (l-1).toNat + 1 = l.toNat by omega, mul_comm] at e
  simpa only [z, if_neg (by omega : ¬ l < 0), if_neg (by omega : ¬ l-1 < 0)] using e.symm

/-- Product of the next j positive factors. -/
def rise (N : ℕ) : ℕ → ℚ
  | 0 => 1
  | j+1 => rise N j * ((N:ℚ)+j+1)

theorem rise_pos (N j : ℕ) : 0 < rise N j := by
  induction j with
  | zero => rw [rise]; norm_num
  | succ j ih => rw [rise]; positivity

def e (N j : ℕ) (l : ℤ) := z (N+j) l / rise N j

theorem e_zero (N : ℕ) (l : ℤ) : e N 0 l = z N l := by simp [e, rise]

theorem e_down (N j : ℕ) (l : ℤ) :
    e N (j+1) l * ((N:ℚ)+j+1-l) = e N j l := by
  rw [e, e, rise, div_mul_eq_mul_div]
  have h := z_up (N+j) l
  push_cast at h
  rw [show N+(j+1) = N+j+1 by omega, h]
  exact mul_div_mul_right _ _ (by positivity)

theorem e_left (N j : ℕ) (l : ℤ) :
    e N (j+1) l * (l:ℚ) = e N j (l-1) := by
  rw [e, e, rise, div_mul_eq_mul_div]
  have h := z_diag (N+j) l
  push_cast at h
  rw [show N+(j+1) = N+j+1 by omega, h]
  exact mul_div_mul_right _ _ (by positivity)

theorem e_shift (N : ℕ) (l : ℤ) :
    e (N+2) 5 l = e N 7 l * ((N:ℚ)+1) * (N+2 : ℚ) := by
  have h : rise N 7 = rise (N+2) 5 * (((N:ℚ)+1)*(N+2)) := by
    simp only [rise]
    push_cast
    ring
  rw [e, e, h, mul_assoc, div_mul_eq_mul_div,
      mul_div_mul_right _ _ (show ((N:ℚ)+1)*(N+2) ≠ 0 by positivity)]


def fall (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => x * fall (x-1) j

theorem lower (N d h : ℕ) (l : ℤ) :
    e N (d+h) l * fall ((N:ℚ)+d+h-l) h = e N d l := by
  induction h with
  | zero => simp [fall]
  | succ h ih =>
    rw [fall, ← mul_assoc, Nat.add_succ]
    push_cast
    rw [show (N:ℚ)+d+(h+1)-l = N+↑(d+h)+1-l by push_cast; ring, e_down]
    rw [show (N:ℚ)+↑(d+h)+1-l-1 = N+d+h-l by push_cast; ring, ih]

theorem shift (N d : ℕ) (l : ℤ) :
    e N d l * fall l d = z N (l-d) := by
  induction d generalizing l with
  | zero => simp [fall, e_zero]
  | succ d ih =>
    rw [fall, ← mul_assoc, e_left, ← Int.cast_one (R := ℚ), ← Int.cast_sub, ih]
    congr 1
    omega

def w (j : ℕ) (r n k : ℚ) := fall (3*k+r+5-n) (5-j) * fall (n-k) j

def t (r n k : ℕ) := (Nat.choose (2*k+r) k : ℚ) * e (2*k+r) 5 ((n:ℤ)-k)

theorem weighted (r n k j : ℕ) (hj : j ≤ 5) :
    w j r n k * t r n k =
    (Nat.choose (2*k+r) k : ℚ) * z (2*k+r) ((n:ℤ)-k-j) := by
  have h := lower (2*k+r) j (5-j) ((n:ℤ)-k)
  rw [Nat.add_sub_of_le hj] at h
  have hv : ((2*k+r:ℕ):ℚ)+j+↑(5-j:ℕ)-↑((n:ℤ)-k) = 3*(k:ℚ)+r+5-n := by
    rw [Nat.cast_sub hj]
    push_cast
    ring
  rw [hv] at h
  have hs := shift (2*k+r) j ((n:ℤ)-k)
  rw [← h] at hs
  push_cast at hs
  rw [← hs]
  unfold w t
  ring

theorem padded (r n j : ℕ) (hj : j ≤ 5) (hn : j ≤ n) :
    a r (n-j) = ∑ k ∈ range (n+1), w j r n k * t r n k := by
  calc
    a r (n-j) = ∑ k ∈ range (n-j+1), w j r n k * t r n k := by
      apply sum_congr rfl
      intro k hk
      have := mem_range.mp hk
      rw [weighted r n k j hj, z, if_neg (by omega),
          show ((n:ℤ)-k-j).toNat = n-j-k by omega]
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro k _ hk
      simp only [mem_range] at hk
      rw [weighted r n k j hj, z, if_pos (by omega), mul_zero]

theorem ends (r n : ℕ) : t r n (n+1) = 0 := by
  unfold t e z
  rw [if_pos (by omega), zero_div, mul_zero]


theorem e_step (N : ℕ) (l : ℤ) :
    e (N+2) 5 (l-1) * fall ((N:ℚ)+8-l) 3 =
    e N 5 l * l * ((N:ℚ)+1) * ((N:ℚ)+2) := by
  have h := lower N 4 3 (l-1)
  rw [show 4+3=7 by rfl] at h
  have he : (N:ℚ)+↑(4:ℕ)+↑(3:ℕ)-↑(l-1) = N+8-l := by push_cast; ring
  rw [he] at h
  rw [e_shift, e_left, ← h]
  ring

theorem binomial_step (r k : ℕ) :
    (Nat.choose (2*(k+1)+r) (k+1) : ℚ) * (k+1 : ℚ) * ((k:ℚ)+1+r) =
    (Nat.choose (2*k+r) k : ℚ) * (2*(k:ℚ)+r+1) * (2*(k:ℚ)+r+2) := by
  have h := z_up (2*k+r) k
  have h' := z_diag (2*k+r+1) ((k:ℤ)+1)
  rw [add_sub_cancel_right] at h'
  simp [z, show ¬(k:ℤ) < 0 by omega, show ¬(k:ℤ)+1 < 0 by omega] at h h'
  rw [show 2*(k+1)+r = 2*k+r+1+1 by omega]
  linear_combination ((k:ℚ)+1+r) * h' + (2*(k:ℚ)+r+2) * h

def leftFactor (r n k : ℚ) := k*(k+r)*fall (3*k+r+5-n) 3
def rightFactor (r n k : ℚ) := (2*k+r+1)^2*(2*k+r+2)^2*(n-k)

theorem step (r n k : ℕ) :
    t r n (k+1) * leftFactor r n (k+1) = t r n k * rightFactor r n k := by
  have he := e_step (2*k+r) ((n:ℤ)-k)
  rw [show (2*k+r:ℕ)+2 = 2*(k+1)+r by omega,
      show (n:ℤ)-k-1 = n-↑(k+1) by omega] at he
  have hl : ((2*k+r:ℕ):ℚ)+8-↑((n:ℤ)-k) = 3*((k:ℚ)+1)+r+5-n := by
    push_cast
    ring
  rw [hl] at he
  unfold t leftFactor rightFactor
  calc
    _ = ((Nat.choose (2*(k+1)+r) (k+1) : ℚ) * (k+1 : ℚ) * ((k:ℚ)+1+r)) *
        (e (2*(k+1)+r) 5 ((n:ℤ)-↑(k+1)) * fall (3*((k:ℚ)+1)+r+5-n) 3) := by ring
    _ = _ := by
      rw [binomial_step, he]
      push_cast
      ring

def combine (r n : ℕ) (p q u v y z : ℚ) :=
  p*a r n + q*a r (n-1) + u*a r (n-2) + v*a r (n-3) + y*a r (n-4) + z*a r (n-5)

def kernel (r n k p q u v y z : ℚ) :=
  p*w 0 r n k + q*w 1 r n k + u*w 2 r n k + v*w 3 r n k + y*w 4 r n k + z*w 5 r n k

theorem telescope (r n : ℕ) (hn : 5 ≤ n) (p q u v y z : ℚ) (G : ℕ → ℚ)
    (hl : G 0 = 0) (hr : G (n+1) = 0)
    (h : ∀ k : ℕ, kernel r n k p q u v y z * t r n k = G (k+1) - G k) :
    combine r n p q u v y z = 0 := by
  unfold combine
  have start := padded r n 0 (by decide) (by omega)
  rw [Nat.sub_zero] at start
  rw [start, padded r n 1 (by decide) (by omega),
      padded r n 2 (by decide) (by omega), padded r n 3 (by decide) (by omega),
      padded r n 4 (by decide) (by omega), padded r n 5 (by decide) (by omega)]
  simp only [mul_sum, ← sum_add_distrib]
  apply SumCertificates.close (n+1) (fun k => kernel r n k p q u v y z * t r n k)
    G _ _ (hr.trans hl.symm) (fun k _ => h k)
  apply sum_congr rfl
  intro k _
  unfold kernel
  ring


/- h = 2n+r and z = n(n+r). These six coefficients work for every row. -/
def d0 (h z : ℚ) := -z*(h-1)
def d1 (h z : ℚ) := 2*(h^3-3*z*h-1)
def d2 (h z : ℚ) := 6*h^3-9*z*h-12*h^2-9*z+10*h+8
def d3 (h : ℚ) := 2*(3*h^3-18*h^2+19*h+26)
def d4 (h : ℚ) := 4*(h^3-8*h^2+11*h+17)
def d5 (h : ℚ) := (h-7)*(h-4)*(h+1)
def multiplier (h : ℚ) := (h-1)*(h+1)*(h+2)

set_option maxHeartbeats 5000000 in
theorem uniform_identity (r n k : ℚ) :
    let h := 2*n+r
    let z := n*(n+r)
    kernel r n k (d0 h z) (d1 h z) (d2 h z) (d3 h) (d4 h) (d5 h) =
    multiplier h * (rightFactor r n k - leftFactor r n k) := by
  simp only [kernel, d0, d1, d2, d3, d4, d5, w, Nat.reduceSub, fall,
             leftFactor, rightFactor, multiplier]
  ring

def G (r n k : ℕ) :=
  multiplier (2*(n:ℚ)+r) * (t r n k * leftFactor r n k)

/-- A single five-lag recurrence for all rows A137634(r,n). -/
theorem all_rows (r n : ℕ) (hn : 5 ≤ n) :
    let h : ℚ := 2*(n:ℚ)+r
    let z : ℚ := (n:ℚ)*(n+r)
    combine r n (d0 h z) (d1 h z) (d2 h z) (d3 h) (d4 h) (d5 h) = 0 := by
  dsimp only
  apply telescope r n hn _ _ _ _ _ _ (G r n)
  · simp [G, leftFactor]
  · simp [G, ends]
  · intro k
    rw [uniform_identity]
    unfold G
    push_cast
    rw [step]
    ring


/- The lower-degree coefficients specifically conjectured for row 2. -/
def c0 (n : ℚ) := -(n+2)*(73*n-24)
def c1 (n : ℚ) := 2*(70*n^2+184*n+211)
def c2 (n : ℚ) := 1113*n^2+126*n+604
def c3 (n : ℚ) := 4*(456*n^2-525*n+122)
def c4 (n : ℚ) := 4*(310*n^2-696*n+291)
def c5 (n : ℚ) := 2*(79*n-63)*(2*n-5)

def Q (n k : ℚ) := 2*((140*n^2+517*n+90)*k^2 +
  (6*n^3+86*n^2+697*n-30)*k + 6*(n-2)*(n-3)*(n-4))

def L (n k : ℚ) := (k+2)*fall (3*k+7-n) 3
def R (n k : ℚ) := 4*(2*k+3)^2*(k+2)*(n-k)

def U (n k : ℕ) := t 2 n k / ((k:ℚ)+1)

theorem recover (n k : ℕ) : t 2 n k = ((k:ℚ)+1) * U n k := by
  rw [U, mul_div_cancel₀ _ (by positivity)]

theorem row_step (n k : ℕ) : U n (k+1) * L n (k+1) = U n k * R n k := by
  have h := step 2 n k
  rw [recover, recover] at h
  push_cast at h
  unfold leftFactor rightFactor at h
  rw [show 3*((k:ℚ)+1)+2+5-n = 3*((k:ℚ)+1)+7-n by ring] at h
  apply mul_left_cancel₀ (show ((k:ℚ)+1)*((k:ℚ)+2) ≠ 0 by positivity)
  unfold L R
  linear_combination h

set_option maxHeartbeats 3000000 in
theorem special_identity (n k : ℚ) :
    (k+1)*kernel 2 n k (c0 n) (c1 n) (c2 n) (c3 n) (c4 n) (c5 n) =
    R n k * Q n (k+1) - L n k * Q n k := by
  simp only [kernel, c0, c1, c2, c3, c4, c5, w, Nat.reduceSub, fall, R, L, Q]
  ring

def H (n k : ℕ) := U n k * L n k * Q n k

theorem start_two (n : ℕ) (hn : 5 ≤ n) : H n 0 = 0 := by
  have h := lower 2 2 3 n
  have h0 : e 2 2 n = 0 := by
    rw [e, z_out _ _ (by omega), zero_div]
  rw [h0] at h
  norm_num at h
  have hz : t 2 n 0 * fall (7-(n:ℚ)) 3 = 0 := by
    simpa [t] using h
  unfold H U L
  norm_num
  exact Or.inl (mul_eq_zero.mp hz)

theorem row_two (n : ℕ) (hn : 5 ≤ n) :
    combine 2 n (c0 n) (c1 n) (c2 n) (c3 n) (c4 n) (c5 n) = 0 := by
  apply telescope 2 n hn _ _ _ _ _ _ (H n) (start_two n hn)
  · simp [H, U, ends]
  · intro k
    unfold H
    push_cast
    rw [row_step, recover]
    linear_combination U n k * special_identity n k

end HannaRows


namespace SumCertificates
open Finset

def term (p : ℕ) (x : ℚ) (n k : ℕ) : ℚ := (Nat.choose n k : ℚ)^p * x^k

def moment (p : ℕ) (x : ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range (n+1), term p x n k

theorem zero_above (p : ℕ) (hp : p ≠ 0) (x : ℚ) (n k : ℕ) (h : n < k) :
    term p x n k = 0 := by
  simp [term, Nat.choose_eq_zero_of_lt h, zero_pow hp]

theorem expand (p : ℕ) (hp : p ≠ 0) (x : ℚ) (n N : ℕ) (h : n ≤ N) :
    moment p x n = ∑ k ∈ range (N+1), term p x n k := by
  apply sum_subset (range_mono (by omega : n+1 ≤ N+1))
  intro k _ hk
  simp only [mem_range] at hk
  exact zero_above p hp x n k (by omega)

theorem shift (p : ℕ) (x : ℚ) (n k : ℕ) :
    term p x n (k+1) * ((↑(k+1) : ℚ)^p) =
    term p x n k * (x * ((n:ℚ)-k)^p) := by
  have h := congrArg (fun y : ℚ => y^p) (HannaDiagonal.right n k)
  simp only [mul_pow] at h
  unfold term
  push_cast
  rw [pow_succ x]
  linear_combination x^k*x * h

theorem lower (p : ℕ) (x : ℚ) (n k : ℕ) :
    ((n:ℚ)+1)^p * term p x n k =
      ((n:ℚ)+1-k)^p * term p x (n+1) k := by
  have h := congrArg (fun y : ℚ => y^p) (HannaDiagonal.up n k)
  simp only [mul_pow] at h
  unfold term
  linear_combination -x^k * h

theorem check_moment (p : ℕ) (hp : p ≠ 0) (x : ℚ) (n : ℕ) (F : ℕ → ℚ)
    (Q : ℚ → ℚ) (s c : ℚ) (hc : c ≠ 0)
    (hs : c*s = ∑ k ∈ range (n+1), F k)
    (hid : ∀ k : ℕ, F k = term p x n k *
      (x*((n:ℚ)-k)^p * Q (k+1) - (k:ℚ)^p * Q k)) : s = 0 := by
  refine factored (n+1) F (term p x n) (fun k => (k:ℚ)^p)
    (fun k => x*((n:ℚ)-k)^p) (fun k => Q k) s c hc hs ?_
    (fun k _ => shift p x n k) ?_
  · simp [zero_above p hp x n (n+1) (by omega), zero_pow hp]
  · intro k _
    push_cast
    exact hid k

theorem weighted (x : ℚ) (m : ℕ) :
    moment 1 x (m+1) - (1+x)*moment 1 x m = 0 := by
  apply check_moment 1 (by decide) x (m+1)
    (fun k => ((m:ℚ)+1)*(term 1 x (m+1) k - (1+x)*term 1 x m k))
    (fun _ => -1) _ (m+1) (by positivity)
  · rw [expand 1 (by decide) x m (m+1) (by omega), moment]
    simp only [mul_sum, ← sum_sub_distrib]
  · intro k
    push_cast
    linear_combination -(1+x) * lower 1 x m k

theorem squares (m : ℕ) :
    ((m:ℚ)+1)*moment 2 1 (m+1) - 2*(2*(m:ℚ)+1)*moment 2 1 m = 0 := by
  apply check_moment 2 (by decide) 1 (m+1)
    (fun k => ((m:ℚ)+1)^2 * (((m:ℚ)+1)*term 2 1 (m+1) k -
        2*(2*(m:ℚ)+1)*term 2 1 m k))
    (fun k => 2*k - 3*(m+1)) _ ((m+1)^2) (by positivity)
  · rw [expand 2 (by decide) 1 m (m+1) (by omega), moment]
    simp only [mul_sum, ← sum_sub_distrib]
  · intro k
    push_cast
    linear_combination -2*(2*(m:ℚ)+1) * lower 2 1 m k

def cubic (n k : ℚ) := 4*k^3+(6-18*n)*k^2+(27*n^2-15*n)*k-14*n^3+10*n^2

set_option maxHeartbeats 1500000 in
theorem franel (m : ℕ) :
    ((m:ℚ)+2)^2*moment 3 1 (m+2) - (7*(m+2)*(m+1)+2)*moment 3 1 (m+1)
      - 8*(m+1)^2*moment 3 1 m = 0 := by
  apply check_moment 3 (by decide) 1 (m+2)
    (fun k => ((m:ℚ)+2)^3*(m+1)*(((m:ℚ)+2)^2*term 3 1 (m+2) k -
      (7*(m+2)*(m+1)+2)*term 3 1 (m+1) k - 8*(m+1)^2*term 3 1 m k))
    (cubic (m+2)) _ ((m+2)^3*(m+1)) (by positivity)
  · rw [expand 3 (by decide) 1 m (m+2) (by omega),
        expand 3 (by decide) 1 (m+1) (m+2) (by omega), moment]
    simp only [mul_sum, ← sum_sub_distrib]
  · intro k
    have h := lower 3 1 (m+1) k
    unfold cubic
    push_cast at h ⊢
    linear_combination
      -8*((m:ℚ)+2)^3 * lower 3 1 m k -
      ((7*((m:ℚ)+2)*(m+1)+2)*(m+1)+8*((m:ℚ)+1-k)^3) * h

end SumCertificates

/- Axiom audit. -/
#print axioms SumCertificates.accept
#print axioms SumCertificates.accept_iff
#print axioms SumCertificates.sound
#print axioms SumCertificates.complete
#print axioms SumCertificates.close
#print axioms SumCertificates.factored
#print axioms HannaDiagonal.a
#print axioms HannaDiagonal.f
#print axioms HannaDiagonal.outside
#print axioms HannaDiagonal.pad
#print axioms HannaDiagonal.up
#print axioms HannaDiagonal.diag
#print axioms HannaDiagonal.right
#print axioms HannaDiagonal.b
#print axioms HannaDiagonal.shift_n
#print axioms HannaDiagonal.shift_k
#print axioms HannaDiagonal.u
#print axioms HannaDiagonal.v
#print axioms HannaDiagonal.w0
#print axioms HannaDiagonal.w1
#print axioms HannaDiagonal.w2
#print axioms HannaDiagonal.w3
#print axioms HannaDiagonal.w4
#print axioms HannaDiagonal.t
#print axioms HannaDiagonal.w0_pos
#print axioms HannaDiagonal.normalize0
#print axioms HannaDiagonal.down
#print axioms HannaDiagonal.normalize1
#print axioms HannaDiagonal.normalize2
#print axioms HannaDiagonal.normalize3
#print axioms HannaDiagonal.normalize4
#print axioms HannaDiagonal.t_move
#print axioms HannaDiagonal.c0
#print axioms HannaDiagonal.c1
#print axioms HannaDiagonal.c2
#print axioms HannaDiagonal.c3
#print axioms HannaDiagonal.c4
#print axioms HannaDiagonal.q
#print axioms HannaDiagonal.certificate
#print axioms HannaDiagonal.g
#print axioms HannaDiagonal.difference
#print axioms HannaDiagonal.boundary
#print axioms HannaDiagonal.recurrence
#print axioms HannaRows.a
#print axioms HannaRows.z
#print axioms HannaRows.z_out
#print axioms HannaRows.z_up
#print axioms HannaRows.z_diag
#print axioms HannaRows.rise
#print axioms HannaRows.rise_pos
#print axioms HannaRows.e
#print axioms HannaRows.e_zero
#print axioms HannaRows.e_down
#print axioms HannaRows.e_left
#print axioms HannaRows.e_shift
#print axioms HannaRows.fall
#print axioms HannaRows.lower
#print axioms HannaRows.shift
#print axioms HannaRows.w
#print axioms HannaRows.t
#print axioms HannaRows.weighted
#print axioms HannaRows.padded
#print axioms HannaRows.ends
#print axioms HannaRows.e_step
#print axioms HannaRows.binomial_step
#print axioms HannaRows.leftFactor
#print axioms HannaRows.rightFactor
#print axioms HannaRows.step
#print axioms HannaRows.combine
#print axioms HannaRows.kernel
#print axioms HannaRows.telescope
#print axioms HannaRows.d0
#print axioms HannaRows.d1
#print axioms HannaRows.d2
#print axioms HannaRows.d3
#print axioms HannaRows.d4
#print axioms HannaRows.d5
#print axioms HannaRows.multiplier
#print axioms HannaRows.uniform_identity
#print axioms HannaRows.G
#print axioms HannaRows.all_rows
#print axioms HannaRows.c0
#print axioms HannaRows.c1
#print axioms HannaRows.c2
#print axioms HannaRows.c3
#print axioms HannaRows.c4
#print axioms HannaRows.c5
#print axioms HannaRows.Q
#print axioms HannaRows.L
#print axioms HannaRows.R
#print axioms HannaRows.U
#print axioms HannaRows.recover
#print axioms HannaRows.row_step
#print axioms HannaRows.special_identity
#print axioms HannaRows.H
#print axioms HannaRows.start_two
#print axioms HannaRows.row_two
#print axioms SumCertificates.term
#print axioms SumCertificates.moment
#print axioms SumCertificates.zero_above
#print axioms SumCertificates.expand
#print axioms SumCertificates.shift
#print axioms SumCertificates.lower
#print axioms SumCertificates.check_moment
#print axioms SumCertificates.weighted
#print axioms SumCertificates.squares
#print axioms SumCertificates.cubic
#print axioms SumCertificates.franel
