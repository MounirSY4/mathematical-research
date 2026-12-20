/-
Perfect difference sets and unique sums with exponent 2.99
Mounir Sy
Mounir Sy directed this work with OpenAI Codex.
20 December 2026. Lean 4.33.0 with Mathlib v4.33.0.

The overlapping tests and replacement strategy build on the written result at
https://itsdavis.com/solved-conjectures/results/erdos-1194-perfect-differences/proof/
Here we interleave three columns and use two linear congruences to align signs.
A signed schedule handles sums and differences simultaneously. The probabilistic estimates use only finite sample spaces.
The last two theorems include the two-sided counting and exceptional-set bounds.

The formulation of the integer bijection follows the Formal Conjectures project,
FormalConjectures/ErdosProblems/1194.lean and its definition of IsPerfectDifferenceSet.
Copyright 2026 The Formal Conjectures Authors. Licensed under Apache License 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ByContra
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Pairwise.Basic

set_option maxHeartbeats 1500000

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Arithmetic for signed endpoints and the three projections. -/

lemma divAbs {p : ℕ} {x : ℤ} : (p:ℤ) ∣ x ↔ p ∣ x.natAbs := by
  simpa using (Int.natAbs_dvd_natAbs (a:=(p:ℤ)) (b:=x)).symm

lemma dvd_small {p : ℕ} {x : ℤ} (h : (p:ℤ) ∣ x) (l : -(p:ℤ) < x) (u : x < p) : x = 0 := by
  by_contra ne
  have := Nat.le_of_dvd (show 0 < x.natAbs by omega) (divAbs.mp h)
  omega

lemma small_congr {p : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (p:ℤ)])
    (l : -(p:ℤ) < y-x) (u : y-x < p) : x = y := by
  have := dvd_small h.dvd l u
  omega

lemma dbl_congr {p : ℕ} (odd : p%2=1) {x y : ℤ} (h : x ≡ y [ZMOD (p:ℤ)])
    (par : x % 2 = y % 2) (l : -2*(p:ℤ) < y-x) (u : y-x < 2*p) : x = y := by
  have hp : (2:ℕ).Coprime p := by
    rw [Nat.coprime_two_left, Nat.odd_iff]
    exact odd
  have h2 : (2:ℤ) ∣ y-x := Int.dvd_of_emod_eq_zero (by omega)
  have h' : ((↑(2*p:ℕ)):ℤ) ∣ y-x :=
    divAbs.mpr (hp.mul_dvd_of_dvd_of_dvd (divAbs.mp h2) (divAbs.mp h.dvd))
  have := dvd_small h' (by omega) (by omega)
  omega

lemma coprime_sep {p q : ℕ} (cop : p.Coprime q) {x : ℤ}
    (hp : (p:ℤ) ∣ x) (hq : (q:ℤ) ∣ x) (hs : x.natAbs < p*q) : x = 0 := by
  by_contra hn
  exact hs.not_ge <| Nat.le_of_dvd (show 0 < x.natAbs by omega)
    (cop.mul_dvd_of_dvd_of_dvd (divAbs.mp hp) (divAbs.mp hq))

lemma prime_split {p : ℕ} (pp : p.Prime) {x y : ℤ}
    (d : (p:ℤ) ∣ x*y) : (p:ℤ) ∣ x ∨ (p:ℤ) ∣ y := by
  rw [divAbs, Int.natAbs_mul, pp.dvd_mul, ← divAbs, ← divAbs] at d
  exact d

lemma sq_diff {p : ℕ} (pp : p.Prime) {a b c d : ℤ} (hab : a-b=c-d)
    (hsq : a^2-b^2 ≡ c^2-d^2 [ZMOD (p:ℤ)])
    (l : -(p:ℤ)<a-b) (u : a-b<p)
    (l' : -(p:ℤ)<c+d-(a+b)) (u' : c+d-(a+b)<p) : a=b ∨ a=c := by
  have h : (p:ℤ) ∣ (a-b)*(c+d-(a+b)) := by
    rw [show (a-b)*(c+d-(a+b)) = c^2-d^2-(a^2-b^2) by linear_combination (c+d)*hab]
    exact hsq.dvd
  rcases prime_split pp h with H|H
  · left; have := dvd_small H l u; omega
  · right; have := dvd_small H l' u'; omega

def ori (s : Bool) (x : ℤ) := if s then x else -x

structure Mark where
  label : ℕ
  side : Bool
deriving DecidableEq

def Mark.z (x : Mark) : ℤ := ori x.side x.label
def Mark.low (x : Mark) : ℤ := x.z + ↑(x.label % 2)
def Mark.Valid (x : Mark) (N : ℕ) := 0 < x.label ∧ x.label < N

lemma Mark.bound {x : Mark} {N : ℕ} (h : x.Valid N) : -(N:ℤ) < x.z ∧ x.z < N := by
  unfold Valid at h
  simp only [z, ori]
  split <;> omega

lemma Mark.ext_z {x y : Mark} (hx : 0 < x.label) (hy : 0 < y.label) (h : x.z = y.z) :
    x = y := by
  rcases x with ⟨n,s⟩
  rcases y with ⟨m,t⟩
  cases s <;> cases t <;> simp [z, ori] at * <;> omega

lemma Mark.low_even (x : Mark) : x.low % 2 = 0 := by
  simp only [low,z,ori]
  split <;> omega

def digit (p n : ℕ) : ℤ := ↑(n % p)

lemma digit_lt {p n : ℕ} (hp : 0 < p) : 0 ≤ digit p n ∧ digit p n < p := by
  have h := Nat.mod_lt n hp
  unfold digit
  omega

lemma digit_congr (p n : ℕ) : digit p n ≡ n [ZMOD (p:ℤ)] := by
  rw [digit, Int.natCast_mod]
  exact Int.mod_modEq _ _

def Mark.view (x : Mark) (p : ℕ) := ori x.side (digit p x.label)

lemma Mark.view_congr (x : Mark) (p : ℕ) : x.view p ≡ x.z [ZMOD (p:ℤ)] := by
  simp only [view,z,ori]
  split
  · exact digit_congr p x.label
  · exact (digit_congr p x.label).neg

lemma Mark.view_dvd {x y : Mark} {p : ℕ} (eq : x.view p = y.view p) :
    (p:ℤ) ∣ x.z-y.z := by
  exact ((y.view_congr p).symm.trans (eq ▸ x.view_congr p)).dvd

end PerfectRulers
end


noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Integer slots. Two parity bits and a residue accompany each square. -/

lemma split_guard {r a b c d A B C D : ℕ}
    (ha : 2*a < r) (hb : 2*b < r) (hc : 2*c < r) (hd : 2*d < r)
    (eq : (↑(a+r*A):ℤ)-↑(b+r*B) = ↑(c+r*C)-↑(d+r*D)) :
    (a:ℤ)-b = (c:ℤ)-d ∧ (A:ℤ)-B = (C:ℤ)-D := by
  push_cast at eq
  have h : (r:ℤ) ∣ (a:ℤ)-b-(c-d) := by
    refine ⟨(C:ℤ)-D-(A-B),?_⟩
    linear_combination eq
  have l := dvd_small h (by omega) (by omega)
  have e : (r:ℤ)*((A:ℤ)-B-((C:ℤ)-D))=0 := by linear_combination eq-l
  rcases mul_eq_zero.mp e with H|H <;> omega

structure Test where
  u : ℕ
  p : ℕ
  q : ℕ
  t : ℕ
  hp : 0 < p
  odd : p%2=1
  hq : 0 < q
  pt : t.Prime
  big : 8*((4*u+6)*p) < t

namespace Test
variable (f : Test)

def code (n : ℕ) := n%2 + 4*((n%f.p)%2) + 16*(n%f.q)
def base (i s : ℕ) := (4*i+2)*f.p + s
def val (i s n : ℕ) := n % f.p + f.base i s
def sq (i s n : ℕ) := (f.val i s n)^2 % f.t
def slot (i s n : ℕ) := f.sq i s n + 4*f.t * f.code n

variable {f} {i j n m a b c d s r : ℕ}

lemma code_lt : f.code n < 16*f.q := by
  have := Nat.mod_lt n f.hq
  unfold code
  omega

lemma code_equal (eq : (f.code a:ℤ)-f.code b=(f.code c:ℤ)-f.code d) :
    (↑(a%2):ℤ)-↑(b%2)=(↑(c%2):ℤ)-↑(d%2) ∧
    (↑((a%f.p)%2):ℤ)-↑((b%f.p)%2)=(↑((c%f.p)%2):ℤ)-↑((d%f.p)%2) ∧
    (↑a:ℤ)-b ≡ (↑c:ℤ)-d [ZMOD (f.q:ℤ)] := by
  unfold code at eq
  have mod (x : ℕ) : (x:ℤ) ≡ ↑(x%f.q) [ZMOD (f.q:ℤ)] := by
    rw [Int.natCast_mod]
    exact (Int.mod_modEq _ _).symm
  have w : (↑(a%f.q):ℤ)-↑(b%f.q)=(↑(c%f.q):ℤ)-↑(d%f.q) := by omega
  refine ⟨by omega,by omega,?_⟩
  have h := (mod a).sub (mod b)
  rw [w] at h
  exact h.trans ((mod c).sub (mod d)).symm

lemma val_bound (hi : i ≤ f.u) (hs : s < f.p) : 0 < f.val i s n ∧ 8*f.val i s n < f.t := by
  have hm := Nat.mod_lt n f.hp
  have hn := f.big
  have hi' := Nat.mul_le_mul_right f.p (show 4*i+2 ≤ 4*f.u+2 by omega)
  have hp := Nat.mul_le_mul_right f.p (show 2 ≤ 4*i+2 by omega)
  unfold val base
  rw [show (4*f.u+6)*f.p=(4*f.u+2)*f.p+4*f.p by ring] at hn
  omega

lemma val_level (hs : s < f.p) (hr : r < f.p)
    (eq : f.val i s n = f.val j r m) : i=j := by
  have hm := Nat.mod_lt n f.hp
  have hn := Nat.mod_lt m f.hp
  unfold val base at eq
  rcases lt_trichotomy i j with l|e|l
  · have h := Nat.mul_le_mul_right f.p (show 4*i+2+4 ≤ 4*j+2 by omega)
    rw [Nat.add_mul] at h
    omega
  · exact e
  · have h := Nat.mul_le_mul_right f.p (show 4*j+2+4 ≤ 4*i+2 by omega)
    rw [Nat.add_mul] at h
    omega

lemma split_slot (_hi : i ≤ f.u) (_hj : j ≤ f.u)
    (eq : (f.slot i s a:ℤ)-f.slot i s b = (f.slot j r c:ℤ)-f.slot j r d) :
    (f.sq i s a:ℤ)-f.sq i s b = (f.sq j r c:ℤ)-f.sq j r d ∧
    (f.code a:ℤ)-f.code b=(f.code c:ℤ)-f.code d := by
  have bd : ∀ i s n, 2*f.sq i s n < 4*f.t := by
    intro i s n
    have h := Nat.mod_lt ((f.val i s n)^2) f.pt.pos
    unfold sq
    omega
  exact split_guard (bd i s a) (bd i s b) (bd j r c) (bd j r d) eq

lemma slot_lt (i s n : ℕ) : f.slot i s n < 65*f.t*f.q := by
  have h := Nat.mod_lt ((f.val i s n)^2) f.pt.pos
  have a := Nat.mul_le_mul_left (4*f.t) (code_lt (f:=f) (n:=n)).le
  have b : f.t ≤ f.t * f.q := Nat.le_mul_of_pos_right _ f.hq
  unfold slot sq
  nlinarith only [a,b,h]

end Test

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

def OrderedIfAligned (x y z w : Mark) : Prop :=
  x.side≠y.side → x.side=z.side → y.side=w.side → z.label<x.label ∧ w.label<y.label

namespace Test
variable {f : Test} {i j s r n m : ℕ} {x y z w : Mark}

lemma mismatch {Q : ℕ} (oz : ¬(Q:ℤ) ∣ 2*(z.label:ℤ)) (ow : ¬(Q:ℤ) ∣ 2*(w.label:ℤ))
    (k : (Q:ℤ) ∣ (x.label:ℤ)-y.label-(z.label-w.label : ℤ))
    (e : x.z-y.z=z.z-w.z) (same : x.side=y.side) : z.side=w.side := by
  by_contra h
  have f : ((x.label:ℤ)-y.label-(z.label-w.label : ℤ))=2*w.label ∨
      ((x.label:ℤ)-y.label-(z.label-w.label : ℤ))= -(2*(z.label:ℤ)) := by
    cases X : x.side <;> cases Y : y.side <;> cases Z : z.side <;> cases W : w.side <;>
      simp [Mark.z,ori,X,Y,Z,W] at same h e ⊢ <;> omega
  rcases f with r|r
  · rw [r] at k; exact ow k
  · rw [r,dvd_neg] at k; exact oz k

lemma signs {g : Test} {Q : ℕ} (mul : f.q*g.q=Q) (cop : f.q.Coprime g.q)
    (ox : ¬(Q:ℤ) ∣ 2*(x.label:ℤ)) (oy : ¬(Q:ℤ) ∣ 2*(y.label:ℤ))
    (oz : ¬(Q:ℤ) ∣ 2*(z.label:ℤ)) (ow : ¬(Q:ℤ) ∣ 2*(w.label:ℤ))
    (kf : (f.code x.label:ℤ)-f.code y.label=(f.code z.label:ℤ)-f.code w.label)
    (kg : (g.code x.label:ℤ)-g.code y.label=(g.code z.label:ℤ)-g.code w.label)
    (e : x.z-y.z=z.z-w.z) :
    x.side=y.side ↔ z.side=w.side := by
  have a := divAbs.mp (code_equal kf).2.2.symm.dvd
  have b := divAbs.mp (code_equal kg).2.2.symm.dvd
  have v := cop.mul_dvd_of_dvd_of_dvd a b
  rw [mul] at v
  have r := divAbs.mpr v
  refine ⟨mismatch oz ow r e,mismatch ox oy ?_ e.symm⟩
  simpa only [neg_sub] using (dvd_neg.mpr r)

def input (f : Test) (i s : ℕ) (x : Mark) : ℤ := ori x.side (f.val i s x.label)

lemma sq_input (f : Test) (i s : ℕ) (x : Mark) :
    (↑(f.sq i s x.label):ℤ) ≡ (f.input i s x)^2 [ZMOD (f.t:ℤ)] := by
  unfold sq input ori
  rw [Int.natCast_mod, Int.natCast_pow]
  split
  · exact Int.mod_modEq _ _
  · rw [neg_sq]
    exact Int.mod_modEq _ _

lemma input_bd (hi : i ≤ f.u) (hs : s < f.p) :
    -(f.t:ℤ)<8*f.input i s x ∧ 8*f.input i s x<f.t := by
  have h := val_bound (n:=x.label) hi hs
  unfold input ori
  split <;> omega

lemma input_eq (hi : i ≤ f.u) (hj : j ≤ f.u) (hs : s < f.p) (hr : r < f.p)
    (shift : i=j → s=r) (eq : f.input i s x=f.input j r y) :
    i=j ∧ (f.p:ℤ) ∣ x.z-y.z := by
  have hx := (val_bound (n:=x.label) hi hs).1
  have hy := (val_bound (n:=y.label) hj hr).1
  have hxy : f.val i s x.label=f.val j r y.label := by
    unfold input ori at eq
    split_ifs at eq <;> omega
  have he := val_level hs hr hxy
  have hsr := shift he
  subst j r
  refine ⟨rfl,Mark.view_dvd ?_⟩
  unfold input ori at eq
  unfold Mark.view ori digit
  unfold val at eq hx hy
  split_ifs at eq ⊢ <;> omega

lemma inputs_diff
    (shift : i=j → s=r) (sep : i=j ∨ OrderedIfAligned x y z w)
    (hx : 0 < x.label) (hy : 0 < y.label) (hz : 0 < z.label) (hw : 0 < w.label)
    (same : x.side=y.side ↔ z.side=w.side)
    (kx : (f.code x.label:ℤ)-f.code y.label=(f.code z.label:ℤ)-f.code w.label)
    (e : x.z-y.z=z.z-w.z) :
    f.input i s x - f.input i s y=f.input j r z-f.input j r w := by
  have mod : x.view f.p-y.view f.p ≡ z.view f.p-w.view f.p [ZMOD (f.p:ℤ)] := by
    have h := (x.view_congr f.p).sub (y.view_congr f.p)
    rw [e] at h
    exact h.trans ((z.view_congr f.p).sub (w.view_congr f.p)).symm
  have ka := (code_equal kx).2.1
  have vp := fun n => Nat.mod_lt n f.hp
  have ax := vp x.label
  have ay := vp y.label
  have az := vp z.label
  have aw := vp w.label
  have hv : x.view f.p-y.view f.p=z.view f.p-w.view f.p := by
    apply dbl_congr f.odd mod
    · simp only [Mark.view, ori, digit]
      split_ifs <;> omega
    all_goals
      simp only [Mark.view, ori, digit]
      simp only [Mark.z, ori] at e
      cases X : x.side <;> cases Y : y.side <;> cases Z : z.side <;> cases W : w.side <;>
        simp [X,Y,Z,W] at same e ⊢ <;> omega
  have common : x.side=y.side ∨ (i=j ∧ s=r ∧ x.side=z.side ∧ y.side=w.side) := by
    by_cases h : x.side=y.side
    · exact Or.inl h
    have h' := mt same.mpr h
    simp only [Mark.z, ori] at e
    have hh : x.side=z.side ∧ y.side=w.side ∧ x.label+y.label=z.label+w.label := by
      cases X : x.side <;> cases Y : y.side <;> cases Z : z.side <;> cases W : w.side <;>
        simp [X,Y,Z,W] at h h' e ⊢ <;> omega
    have ij := sep.resolve_right fun u => by have := u h hh.1 hh.2.1; omega
    exact Or.inr ⟨ij,shift ij,hh.1,hh.2.1⟩
  unfold Mark.view ori digit at hv
  unfold input ori val
  rcases common with h|⟨rfl,rfl,h,h'⟩
  · rw [h,same.mp h] at hv ⊢
    split_ifs at hv ⊢ <;> omega
  · rw [h,h'] at hv ⊢
    split_ifs at hv ⊢ <;> omega

end Test

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

namespace Test
variable {f : Test} {i j s r n m : ℕ} {x y z w : Mark}

def Alternative (f : Test) (i j : ℕ) (x y z : Mark) : Prop :=
  (f.p:ℤ) ∣ x.z-y.z ∨ (i=j ∧ (f.p:ℤ) ∣ x.z-z.z)

lemma alternative (hi : i ≤ f.u) (hj : j ≤ f.u) (hs : s < f.p) (hr : r < f.p)
    (shift : i=j → s=r) (sep : i=j ∨ OrderedIfAligned x y z w)
    (hx : 0 < x.label) (hy : 0 < y.label) (hz : 0 < z.label) (hw : 0 < w.label)
    (same : x.side=y.side ↔ z.side=w.side)
    (d : x.z-y.z=z.z-w.z)
    (q : (f.slot i s x.label:ℤ)-f.slot i s y.label=(f.slot j r z.label:ℤ)-f.slot j r w.label) :
    f.Alternative i j x y z ∧ x.z-y.z=z.z-w.z := by
  obtain ⟨eq,k⟩ := split_slot hi hj q
  have hd := inputs_diff shift sep hx hy hz hw same k d
  have hsq : f.input i s x ^ 2 - f.input i s y ^ 2 ≡
      f.input j r z ^ 2 - f.input j r w ^ 2 [ZMOD (f.t:ℤ)] := by
    have a := (sq_input f i s x).sub (sq_input f i s y)
    rw [eq] at a
    exact a.symm.trans ((sq_input f j r z).sub (sq_input f j r w))
  have A := input_bd (x:=x) hi hs
  have B := input_bd (x:=y) hi hs
  have C := input_bd (x:=z) hj hr
  have D := input_bd (x:=w) hj hr
  rcases sq_diff f.pt hd hsq (by omega) (by omega) (by omega) (by omega) with E|E
  · exact ⟨Or.inl (input_eq hi hi hs hs (fun _ => rfl) E).2,d⟩
  · exact ⟨Or.inr (input_eq hi hj hs hr shift E),d⟩

lemma sq_injective (hi : i ≤ f.u) (hs : s < f.p) (hr : r < f.p)
    (diff : ¬ (f.p:ℤ) ∣ (n:ℤ)-m)
    (eq : (f.slot i s n:ℤ)-f.slot i s m=(f.slot i r n:ℤ)-f.slot i r m) :
    s=r := by
  have sq := (split_slot hi hi eq).1
  let x : Mark := ⟨n,true⟩
  let y : Mark := ⟨m,true⟩
  have hsq : f.input i s x ^ 2 - f.input i s y ^ 2 ≡
      f.input i r x ^ 2 - f.input i r y ^ 2 [ZMOD (f.t:ℤ)] := by
    have a := (sq_input f i s x).sub (sq_input f i s y)
    change (f.sq i s n:ℤ)-f.sq i s m ≡ _ [ZMOD (f.t:ℤ)] at a
    rw [sq] at a
    exact a.symm.trans ((sq_input f i r x).sub (sq_input f i r y))
  have hd : f.input i s x-f.input i s y = f.input i r x-f.input i r y := by
    simp only [input,ori,x,y,if_true,val]
    omega
  have A := input_bd (x:=x) hi hs
  have B := input_bd (x:=y) hi hs
  have C := input_bd (x:=x) hi hr
  have D := input_bd (x:=y) hi hr
  rcases sq_diff f.pt hd hsq (by omega) (by omega) (by omega) (by omega) with e|e
  · exact (diff (input_eq hi hi hs hs (fun _ => rfl) e).2).elim
  · simp only [input,ori,x,if_true,val,base] at e
    omega

lemma single (hi : i ≤ f.u) (hs : s < f.p) (eq : f.slot i s n = f.slot i s m) :
    (f.p:ℤ) ∣ (n:ℤ)-m := by
  let x : Mark := ⟨n,true⟩
  let y : Mark := ⟨m,true⟩
  have sq := (split_slot (s:=s) (r:=s) (a:=n) (b:=m) (c:=m) (d:=n) hi hi (by rw [eq])).1
  have hsq : f.input i s x ^ 2 - f.input i s y ^ 2 ≡
      f.input i s y ^ 2 - f.input i s x ^ 2 [ZMOD (f.t:ℤ)] := by
    have a := (sq_input f i s x).sub (sq_input f i s y)
    change (f.sq i s n:ℤ)-f.sq i s m ≡ _ [ZMOD (f.t:ℤ)] at a
    rw [sq] at a
    exact a.symm.trans ((sq_input f i s y).sub (sq_input f i s x))
  have h : (f.t:ℤ) ∣ (f.input i s y-f.input i s x)*(2*(f.input i s y+f.input i s x)) := by
    convert hsq.dvd using 1
    ring
  have A := val_bound (n:=n) hi hs
  have B := val_bound (n:=m) hi hs
  simp only [input,ori,x,y,if_true] at h
  have e : f.input i s x = f.input i s y := by
    simp only [input,ori,x,y,if_true]
    rcases prime_split f.pt h with H|H <;> have := dvd_small H (by omega) (by omega) <;> omega
  exact (input_eq hi hi hs hs (fun _ => rfl) e).2

end Test

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Parameters. An index step corresponds to 30000 digits. -/

def Large (D : ℕ) := 10^15 ≤ D
def N (D i : ℕ) := D^(30000*i)
def lo (i : ℕ) := 31365*i
def floorRow (i : ℕ) := 10455*i
def roof (i : ℕ) := 29899*i
def top (i : ℕ) := 89697*i
def B (D : ℕ) := 128*D
def X (D i : ℕ) := B D ^ top i
def Near (i j : ℕ) := 28697*i ≤ 30000*j
def LongEnough (i u : ℕ) := i ≤ u ∧ 1000*u ≤ 1143*i

variable {D i j u v r s m n a b : ℕ}

lemma Large.ge (h : Large D) : 10^15 ≤ D := h
lemma Large.two (h : Large D) : 2 ≤ D := by have := h.ge; omega
lemma Large.one (h : Large D) : 1 < D := h.two
lemma Large.pos (h : Large D) : 0 < D := by have := h.two; omega
lemma Large.base_ge (h : Large D) : 128 ≤ B D := by have := h.two; unfold B; omega

lemma dpos (h : Large D) (n : ℕ) : 0 < D^n := pow_pos h.pos _
lemma dmono (h : Large D) (e : m ≤ n) : D^m ≤ D^n := Nat.pow_le_pow_right h.pos e
lemma dlt (h : Large D) (e : m < n) : D^m < D^n := Nat.pow_lt_pow_right h.one e

lemma absorb (h : Large D) (c : a ≤ 10^15) (e : m < n) :
    a * D^m ≤ D^n := by
  calc
    a * D^m ≤ D * D^m := Nat.mul_le_mul_right _ (c.trans h.ge)
    _ = D^(m+1) := (pow_succ' D m).symm
    _ ≤ D^n := dmono h e

lemma absorb' (h : Large D) (c : a < 10^15) (e : m < n) :
    a * D^m < D^n := by
  have h1 := absorb (D:=D) (a:=a+1) h c e
  rw [Nat.add_mul,one_mul] at h1
  have := dpos h m
  omega

lemma index_small (h : Large D) (i : ℕ) : i+1 ≤ D^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have a := Nat.mul_le_mul ih h.two
    rw [pow_succ]
    omega

lemma N_pos (h : Large D) (i : ℕ) : 0 < N D i := dpos h _
lemma N_mono (h : Large D) (e : i ≤ j) : N D i ≤ N D j := dmono h (by omega)
lemma N_lt (h : Large D) (e : i < j) : N D i < N D j := dlt h (by omega)

lemma primePowerChoice (r M : ℕ) (hr : 2 ≤ r) (hm : 0 < M) :
    ∃ t : ℕ, M ≤ r^t ∧ r^t ≤ r*M := by
  have h : ∃ t : ℕ, M ≤ r^t := ⟨M,(index_small_aux r hr M).trans' (by omega)⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  generalize ht : Nat.find h = t
  cases t with
  | zero => rw [pow_zero]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | succ t =>
    have e : r^t < M := Nat.lt_of_not_ge (Nat.find_min h (show t < Nat.find h by omega))
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ e.le
where
  index_small_aux (r : ℕ) (hr : 2 ≤ r) (i : ℕ) : i+1 ≤ r^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := Nat.mul_le_mul ih hr
      rw [pow_succ]
      omega

structure Pane (D : ℕ) where
  f : Test
  large : 16*D^(15000*f.u) ≤ f.p
  small : f.p ≤ D^(15001*f.u)
  idsize : D^(154*f.u) ≤ f.q
  age : 100 ≤ f.u
  width : 2*(65*f.t*f.q) < D^(15158*f.u)

def Pane.pos (P : Pane D) := 10456*P.f.u
def Pane.len (P : Pane D) := 15158*P.f.u
def Pane.stop (P : Pane D) := P.pos + P.len

lemma Pane.bound {P : Pane D} (i s n : ℕ) :
    2*(P.f.slot i s n) < D^P.len := by
  have := P.width
  have := Test.slot_lt (f:=P.f) i s n
  unfold len
  omega

lemma pane_area (h : Large D) (hu : 100 ≤ u) (p q t : ℕ)
    (hP : p ≤ 112*D^(15000*u)) (hQ : q ≤ 7*D^(154*u))
    (hT : t ≤ 16*((4*u+6)*p)) :
    2*(65*t*q) < D^(15158*u) := by
  have h1 : t ≤ D^(15002*u) := by
    have w : 4*u+6 ≤ 6*D^u := by have := index_small h u; omega
    calc
      t ≤ 16*((4*u+6)*p) := hT
      _ ≤ 16*((6*D^u)*(112*D^(15000*u))) := by gcongr
      _ = (16*6*112)*D^(u+15000*u) := by rw [pow_add]; ring
      _ ≤ D^(15002*u) := absorb h (by decide) (by omega)
  calc
    _ ≤ 2*(65*D^(15002*u)*(7*D^(154*u))) := by gcongr
    _ = 910*D^(15002*u+154*u) := by rw [pow_add]; ring
    _ < _ := absorb' h (by decide) (by omega)

lemma paneChoice (h : Large D) (hu : 100 ≤ u) (r : ℕ) (hr : 2 ≤ r)
    (hr' : r ≤ 7) (hodd : r%2=1) :
    ∃ P : Pane D, P.f.u=u ∧ ∃ t l : ℕ, P.f.p=r^t ∧ P.f.q=r^l := by
  obtain ⟨k,hk,hk'⟩ := primePowerChoice r (16*D^(15000*u)) hr
    (by have := dpos h (15000*u); omega)
  have hP : r^k ≤ 112*D^(15000*u) := by
    have := Nat.mul_le_mul_right (16*D^(15000*u)) hr'
    omega
  have hodd' : (r^k)%2=1 := by
    have hr0 : Odd r := Nat.odd_iff.mpr hodd
    exact Nat.odd_iff.mp (hr0.pow)
  have hpos : 0 < r^k := by positivity
  obtain ⟨t,pt,big,small⟩ := Nat.exists_prime_lt_and_le_two_mul (8*((4*u+6)*r^k)) (by positivity)
  obtain ⟨l,hl,hl'⟩ := primePowerChoice r (D^(154*u)) hr (dpos h _)
  have ql : r^l ≤ 7*D^(154*u) := hl'.trans (Nat.mul_le_mul_right _ hr')
  have w := pane_area h hu (r^k) (r^l) t hP ql (by omega)
  let f : Test := ⟨u,r^k,r^l,t,hpos,hodd',by positivity,pt,big⟩
  exact ⟨⟨f,hk,hP.trans (absorb (n:=15001*u) h (by decide) (by omega)),hl,hu,w⟩,
    rfl,k,l,rfl,rfl⟩

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! One of the three tests changes at each boundary. -/

def start : ℕ := 30000
def epoch : ℕ → ℕ
  | 0 => start
  | t+1 => epoch t + epoch t/22

lemma epoch_low (t : ℕ) : start+t ≤ epoch t := by
  induction t with
  | zero => simp [epoch]
  | succ t ih => rw [epoch]; unfold start at *; omega

lemma epoch_mono : Monotone epoch := by
  apply monotone_nat_of_le_succ
  intro n
  change epoch n ≤ epoch n + epoch n/22
  omega

lemma reaches (i : ℕ) : ∃ t, i ≤ epoch t := ⟨i,by have := epoch_low i; omega⟩
def tick (i : ℕ) := Nat.find (reaches i)
lemma tick_le (i : ℕ) : i ≤ epoch (tick i) := Nat.find_spec (reaches i)
lemma tick_min {i t : ℕ} (h : i ≤ epoch t) : tick i ≤ t := Nat.find_min' _ h

lemma tick_close {i j : ℕ} (ji : j ≤ i) (near : Near i j) :
    tick i=tick j ∨ tick i=tick j+1 := by
  have a := tick_min (ji.trans (tick_le i))
  have b : i ≤ epoch (tick j+1) := by
    rw [epoch]
    have := tick_le j
    unfold Near at near
    omega
  have := tick_min b
  omega

lemma epoch_upper {i : ℕ} (hi : start ≤ i) : 22 * epoch (tick i) ≤ 23*i := by
  generalize h : tick i = t
  cases t with
  | zero => rw [epoch]; omega
  | succ t =>
    have p : epoch t < i := by_contra fun h' => by
      have := tick_min (le_of_not_gt h')
      omega
    rw [epoch]
    omega

def levelA (i : ℕ) := epoch (((tick i+2)/3)*3)
def levelB (i : ℕ) := epoch (((tick i+1)/3)*3+1)
def levelC (i : ℕ) := epoch ((tick i/3)*3+2)

lemma lifetime {i t : ℕ} (hi : start ≤ i) (l : tick i ≤ t) (r : t ≤ tick i+2) :
    LongEnough i (epoch t) := by
  refine ⟨(tick_le i).trans (epoch_mono l),?_⟩
  have hu := epoch_upper hi
  have h := epoch_mono r
  change epoch t ≤ (epoch (tick i) + epoch (tick i)/22) + (epoch (tick i) + epoch (tick i)/22)/22 at h
  omega

lemma adjacent {i j : ℕ} (ji : j ≤ i) (near : Near i j) :
    (levelA i=levelA j ∧ levelB i=levelB j) ∨
    (levelA i=levelA j ∧ levelC i=levelC j) ∨
    (levelB i=levelB j ∧ levelC i=levelC j) := by
  have h := tick_close ji near
  have d : (((tick i+2)/3)*3=((tick j+2)/3)*3 ∧ ((tick i+1)/3)*3+1=((tick j+1)/3)*3+1) ∨
      (((tick i+2)/3)*3=((tick j+2)/3)*3 ∧ (tick i/3)*3+2=(tick j/3)*3+2) ∨
      (((tick i+1)/3)*3+1=((tick j+1)/3)*3+1 ∧ (tick i/3)*3+2=(tick j/3)*3+2) := by omega
  rcases d with ⟨a,b⟩|⟨a,c⟩|⟨b,c⟩
  · exact .inl ⟨congrArg epoch a,congrArg epoch b⟩
  · exact .inr (.inl ⟨congrArg epoch a,congrArg epoch c⟩)
  · exact .inr (.inr ⟨congrArg epoch b,congrArg epoch c⟩)

structure Frame (D i : ℕ) where
  A : Pane D
  H : Pane D
  C : Pane D
  ha : LongEnough i A.f.u
  hh : LongEnough i H.f.u
  hc : LongEnough i C.f.u
  ah : A.f.p.Coprime H.f.p
  ac : A.f.p.Coprime C.f.p
  hc' : H.f.p.Coprime C.f.p
  qa : A.f.q.Coprime H.f.q
  qb : A.f.q.Coprime C.f.q
  qc : H.f.q.Coprime C.f.q

lemma Pane.spaces {D i : ℕ} {P : Pane D} (hi : start ≤ i) (hu : LongEnough i P.f.u) :
    floorRow i+2 ≤ P.pos ∧ P.stop+622*i ≤ roof i := by
  unfold start at hi
  unfold LongEnough at hu
  unfold Pane.stop Pane.pos Pane.len floorRow roof
  omega

def Sharing {D i j : ℕ} (F : Frame D i) (G : Frame D j) :=
    (F.A=G.A ∧ F.H=G.H) ∨ (F.A=G.A ∧ F.C=G.C) ∨ (F.H=G.H ∧ F.C=G.C)

structure Calendar (D : ℕ) where
  frame : ∀ i, start ≤ i → Frame D i
  share : ∀ i j hi hj, j ≤ i → Near i j → Sharing (frame i hi) (frame j hj)

lemma calendar_exists {D : ℕ} (h : Large D) : Nonempty (Calendar D) := by
  choose A a using fun t => paneChoice h (le_max_left 100 t) 3 (by decide) (by decide) (by decide)
  choose H b using fun t => paneChoice h (le_max_left 100 t) 5 (by decide) (by decide) (by decide)
  choose C c using fun t => paneChoice h (le_max_left 100 t) 7 (by decide) (by decide) (by decide)
  have build : ∀ i, start ≤ i → ∃ F : Frame D i,
      F.A=A (levelA i) ∧ F.H=H (levelB i) ∧ F.C=C (levelC i) := by
    intro i hi
    have ha : LongEnough i (levelA i) := lifetime hi (by omega) (by omega)
    have hb : LongEnough i (levelB i) := lifetime hi (by omega) (by omega)
    have hc : LongEnough i (levelC i) := lifetime hi (by omega) (by omega)
    obtain ⟨ua,k,ka,pa,qa⟩ := a (levelA i)
    obtain ⟨ub,l,lb,pb,qb⟩ := b (levelB i)
    obtain ⟨uc,m,mc,pc,qc⟩ := c (levelC i)
    refine ⟨⟨A (levelA i),H (levelB i),C (levelC i),by rw [ua,max_eq_right (show 100 ≤ levelA i by have := ha.1; unfold start at hi; omega)]; exact ha,by rw [ub,max_eq_right (show 100 ≤ levelB i by have := hb.1; unfold start at hi; omega)]; exact hb,by rw [uc,max_eq_right (show 100 ≤ levelC i by have := hc.1; unfold start at hi; omega)]; exact hc,
      ?_,?_,?_,?_,?_,?_⟩,rfl,rfl,rfl⟩
    · rw [pa,pb]; exact Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 5)
    · rw [pa,pc]; exact Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 7)
    · rw [pb,pc]; exact Nat.Coprime.pow _ _ (by decide : Nat.Coprime 5 7)
    · rw [qa,qb]; exact Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 5)
    · rw [qa,qc]; exact Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 7)
    · rw [qb,qc]; exact Nat.Coprime.pow _ _ (by decide : Nat.Coprime 5 7)
  choose F g using build
  refine ⟨⟨F,?_⟩⟩
  intro i j hi hj ji near
  obtain ⟨ai,bi,ci⟩ := g i hi
  obtain ⟨aj,bj,cj⟩ := g j hj
  unfold Sharing
  rw [ai,bi,ci,aj,bj,cj]
  rcases adjacent ji near with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩ <;> simp [e,f]

lemma pane_pair {D i : ℕ} (h : Large D) {P Q : Pane D}
    (hp : i ≤ P.f.u) (hq : i ≤ Q.f.u) : 4*N D i < P.f.p*Q.f.p := by
  have l := Nat.mul_le_mul P.large Q.large
  have r : N D i ≤ D^(15000*P.f.u+15000*Q.f.u) := dmono h (by omega)
  rw [pow_add] at r
  have := N_pos h i
  nlinarith only [l,r,this]

lemma pane_up {D i : ℕ} (h : Large D) {P : Pane D} (hp : LongEnough i P.f.u) :
    P.f.p ≤ D^(17150*i) := by
  unfold LongEnough at hp
  exact P.small.trans (dmono h (by omega))

end PerfectRulers
end


noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Separating block scales by expanding the radix. -/

variable {D i j a b c d n : ℕ}

def spread (D : ℕ) (n : ℕ) : ℕ :=
  if _h : 1 < D ∧ 0 < n then n % D + B D * spread D (n/D) else 0
termination_by n
decreasing_by exact Nat.div_lt_self _h.2 _h.1

lemma spread_zero (D : ℕ) : spread D 0 = 0 := by rw [spread]; simp

lemma spread_step (h : Large D) (n : ℕ) :
    spread D n = n % D + B D * spread D (n/D) := by
  by_cases hn : n = 0
  · simp [hn, spread_zero]
  · rw [spread, dif_pos ⟨h.one,by omega⟩]

lemma spread_scale (h : Large D) (n i : ℕ) :
    spread D (D^i*n) = B D^i * spread D n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc,spread_step h,Nat.mul_mod_right,Nat.mul_div_cancel_left _ h.pos,
      ih,zero_add,pow_succ',mul_assoc]

lemma spread_dvd (h : Large D) (d : D^i ∣ n) : B D^i ∣ spread D n := by
  obtain ⟨m,rfl⟩ := d
  exact ⟨_,spread_scale h m i⟩

lemma spread_bound (h : Large D) (hn : n < D^i) :
    32 * spread D n + 1 ≤ B D^i := by
  induction i generalizing n with
  | zero => rw [pow_zero] at hn; rw [show n=0 by omega,spread_zero,pow_zero]; decide
  | succ i ih =>
    have hn' : n/D < D^i := by
      rw [Nat.div_lt_iff_lt_mul h.pos]
      exact (pow_succ D i) ▸ hn
    have b := Nat.mul_le_mul_left (B D) (ih hn')
    have r := Nat.mod_lt n h.pos
    rw [spread_step h, pow_succ']
    unfold B at *
    nlinarith only [b,r,h.pos]

lemma spread_dif {a b c d : ℕ} (h : Large D)
    (e : (spread D a:ℤ)-spread D b = (spread D c:ℤ)-spread D d) :
    (a:ℤ)-b=(c:ℤ)-d := by
  by_cases H : a+b+c+d=0
  · omega
  have ha := Nat.mod_lt a h.pos
  have hb := Nat.mod_lt b h.pos
  have hc := Nat.mod_lt c h.pos
  have hd := Nat.mod_lt d h.pos
  rw [spread_step h a,spread_step h b,spread_step h c,spread_step h d] at e
  obtain ⟨low,high⟩ := split_guard (by unfold B; omega) (by unfold B; omega)
    (by unfold B; omega) (by unfold B; omega) e
  have r := spread_dif h high
  have f (x : ℕ) : (x:ℤ) = ↑(x%D) + (D:ℤ)*↑(x/D) := by
    exact_mod_cast (Nat.mod_add_div x D).symm
  linear_combination (f a)-(f b)-(f c)+(f d)+low+(D:ℤ)*r
termination_by a+b+c+d
decreasing_by
  have p (x : ℕ) : x/D < x ∨ x=0 := by
    by_cases e : x=0
    · exact .inr e
    · exact .inl (Nat.div_lt_self (by omega) h.one)
  have ha' := p a
  have hb' := p b
  have hc' := p c
  have hd' := p d
  have q (x : ℕ) : x/D ≤ x := Nat.div_le_self _ _
  have := q a
  have := q b
  have := q c
  have := q d
  omega

lemma spread_inj (h : Large D) : Function.Injective (spread D) := by
  intro a b eq
  have := spread_dif (a:=a) (b:=b) (c:=0) (d:=0) h (by rw [eq,sub_self,sub_self])
  omega

lemma spread_gap {a b : ℕ} (h : Large D) (ne : a ≠ b) :
    ∃ t, a / D^(t+1) = b / D^(t+1) ∧
      8*B D^t+1 ≤ 9*((spread D a:ℤ)-spread D b).natAbs ∧
      32*((spread D a:ℤ)-spread D b).natAbs + 1 ≤ B D^(t+1) := by
  have ha := Nat.mod_lt a h.pos
  have hb := Nat.mod_lt b h.pos
  have ea := Nat.mod_add_div a D
  have eb := Nat.mod_add_div b D
  rw [spread_step h a, spread_step h b]
  by_cases eq : a/D=b/D
  · refine ⟨0,by simpa using eq,?_⟩
    rw [eq] at ea ⊢
    simp only [zero_add,pow_zero,pow_one,B]
    omega
  obtain ⟨t,r,u,v⟩ := spread_gap h eq
  refine ⟨t+1,?_,?_⟩
  · rw [pow_succ' D (t+1),←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
    exact r
  have U := Nat.mul_le_mul_left (B D) u
  have V := Nat.mul_le_mul_left (B D) v
  rw [pow_succ' (B D) (t+1)]
  have ht := pow_succ' (B D) t
  rw [Nat.mul_add, mul_one,mul_left_comm,mul_left_comm (B D) 9] at U
  rw [Nat.mul_add, mul_one,mul_left_comm] at V
  have Z (P x y : ℕ) : P*((x:ℤ)-y).natAbs = ((↑(P*x):ℤ)-↑(P*y)).natAbs := by
    rw [Int.natCast_mul,Int.natCast_mul,← mul_sub,Int.natAbs_mul,Int.natAbs_natCast]
  rw [Z] at U V
  have bg : B D = 128*D := rfl
  omega
termination_by a+b
decreasing_by
  have a' := Nat.div_le_self a D
  have b' := Nat.div_le_self b D
  by_cases ap : 0 < a
  · have := Nat.div_lt_self ap h.one; omega
  · have := Nat.div_lt_self (show 0 < b by omega) h.one; omega

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Interleaving three columns. Each turn consumes a digit from the first
column and moves the remainder of that column to the back of the queue. -/

def braid (D a b c : ℕ) : ℕ :=
  if _e : 1<D ∧ 0<a+b+c then a%D + D*braid D b c (a/D) else 0
termination_by 3*(a+b+c) + if a=0 then (if b=0 then 2 else 1) else 0
decreasing_by
  by_cases p : 0<a
  · have := Nat.div_lt_self p _e.1; split_ifs <;> omega
  · rw [show a=0 by omega,Nat.zero_div]; split_ifs <;> omega

variable {D a b c t n m : ℕ}

lemma braid_zero (D : ℕ) : braid D 0 0 0=0 := by rw [braid]; simp

lemma braid_step (h : Large D) (a b c : ℕ) :
    braid D a b c = a%D + D*braid D b c (a/D) := by
  by_cases e : 0<a+b+c
  · rw [braid,dif_pos ⟨h.one,e⟩]
  simp [show a=0 by omega,show b=0 by omega,show c=0 by omega,braid_zero]

lemma braid_mod (h : Large D) (a b c : ℕ) : braid D a b c % D = a%D := by
  rw [braid_step h,Nat.add_mul_mod_self_left,Nat.mod_mod]

lemma braid_div (h : Large D) (a b c : ℕ) : braid D a b c / D=braid D b c (a/D) := by
  rw [braid_step h,Nat.add_mul_div_left _ _ h.pos,Nat.div_eq_of_lt (Nat.mod_lt a h.pos),zero_add]

lemma braid_drop (h : Large D) (a b c t : ℕ) :
    braid D a b c / D^(3*t) = braid D (a/D^t) (b/D^t) (c/D^t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 3*(t+1)=3*t+1+1+1 by omega,pow_succ,pow_succ D (3*t+1),pow_succ D (3*t),
      ←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,
      ih,braid_div h,braid_div h,braid_div h,pow_succ]
    simp only [Nat.div_div_eq_div_mul]

lemma braid_bound (h : Large D) (ha : a<D^t) (hb : b<D^t) (hc : c<D^t) :
    braid D a b c < D^(3*t) := by
  have u := braid_drop h a b c t
  rw [Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,Nat.div_eq_of_lt hc,braid_zero] at u
  exact (Nat.div_lt_iff_lt_mul (dpos h _)).mp (show braid D a b c / D^(3*t)<1 by omega)
    |>.trans_eq (one_mul _)

lemma braid_dvd (h : Large D) (ha : D^t ∣ a) (hb : D^t ∣ b) (hc : D^t ∣ c) :
    D^(3*t) ∣ braid D a b c := by
  induction t generalizing a b c with
  | zero => simp
  | succ t ih =>
    have one (v : ℕ) (u : D^(t+1) ∣ v) : v%D=0 ∧ D^t ∣ v/D := by
      obtain ⟨k,rfl⟩ := u
      rw [pow_succ',mul_assoc,Nat.mul_mod_right,Nat.mul_div_cancel_left _ h.pos]
      exact ⟨rfl,dvd_mul_right _ _⟩
    obtain ⟨A,A'⟩ := one _ ha
    obtain ⟨B',B''⟩ := one _ hb
    obtain ⟨C,C'⟩ := one _ hc
    obtain ⟨k,e⟩ := ih A' B'' C'
    rw [braid_step h,braid_step h b,braid_step h c,A,B',C,e]
    refine ⟨k,?_⟩
    rw [show 3*(t+1)=3*t+3 by omega,pow_add]
    ring

lemma shrink (h : Large D) (ha : a < D^(t+1)) : a/D<D^t := by
  rw [Nat.div_lt_iff_lt_mul h.pos,←pow_succ]
  exact ha

end PerfectRulers
end



noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

variable {D a b c d t n m : ℕ}

def stripe (D n : ℕ) : ℕ :=
  if _e : 1<D ∧ 0<n then n%D + D*stripe D (n/D/D/D) else 0
termination_by n
decreasing_by
  exact lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))
    (Nat.div_lt_self _e.2 _e.1)

lemma stripe_zero (D : ℕ) : stripe D 0=0 := by rw [stripe]; simp

lemma stripe_step (h : Large D) (n : ℕ) :
    stripe D n = n%D + D*stripe D (n/D/D/D) := by
  by_cases hn : n=0
  · simp [hn,stripe_zero]
  rw [stripe,dif_pos ⟨h.one,by omega⟩]

lemma stripe_braid (h : Large D) (a b c : ℕ) : stripe D (braid D a b c)=a := by
  have claim (t a b c : ℕ) (A : a<D^t) (B' : b<D^t) (C : c<D^t) :
      stripe D (braid D a b c)=a := by
    induction t generalizing a b c with
    | zero =>
      simp only [pow_zero] at A B' C
      simp [show a=0 by omega,show b=0 by omega,show c=0 by omega,braid_zero,stripe_zero]
    | succ t ih =>
      rw [stripe_step h,braid_mod h,braid_div h,braid_div h,braid_div h,
        ih _ _ _ (shrink h A) (shrink h B') (shrink h C),Nat.mod_add_div]
  have := index_small h (a+b+c)
  exact claim (a+b+c) a b c (by omega) (by omega) (by omega)

lemma peel (h : Large D)
    (e : (spread D a:ℤ)-spread D b=(spread D c:ℤ)-spread D d) :
    ((a%D:ℕ):ℤ)-↑(b%D)=↑(c%D)-↑(d%D) ∧
    (spread D (a/D):ℤ)-spread D (b/D)=(spread D (c/D):ℤ)-spread D (d/D) := by
  rw [spread_step h a,spread_step h b,spread_step h c,spread_step h d] at e
  have ma := Nat.mod_lt a h.pos
  have mb := Nat.mod_lt b h.pos
  have mc := Nat.mod_lt c h.pos
  have md := Nat.mod_lt d h.pos
  exact split_guard (by unfold B; omega) (by unfold B; omega)
    (by unfold B; omega) (by unfold B; omega) e

lemma stripe_diff (h : Large D)
    (e : (spread D a:ℤ)-spread D b=(spread D c:ℤ)-spread D d) :
    (stripe D a:ℤ)-stripe D b=(stripe D c:ℤ)-stripe D d := by
  have claim (t a b c d : ℕ) (A : a≤t) (B' : b≤t) (C : c≤t) (E : d≤t)
      (eq : (spread D a:ℤ)-spread D b=(spread D c:ℤ)-spread D d) :
      (stripe D a:ℤ)-stripe D b=(stripe D c:ℤ)-stripe D d := by
    induction t generalizing a b c d with
    | zero =>
      simp [show a=0 by omega,show b=0 by omega,show c=0 by omega,show d=0 by omega]
    | succ t ih =>
      have f (x : ℕ) (u : x≤t+1) : x/D/D/D≤t := by
        apply (Nat.div_le_self _ _).trans
        apply (Nat.div_le_self _ _).trans
        by_cases hx : x=0
        · simp [hx]
        have := Nat.div_lt_self (show 0<x by omega) h.one
        omega
      obtain ⟨l,r⟩ := peel h eq
      have p := ih _ _ _ _ (f _ A) (f _ B') (f _ C) (f _ E) (peel h (peel h r).2).2
      rw [stripe_step h a,stripe_step h b,stripe_step h c,stripe_step h d]
      push_cast at l ⊢
      linear_combination l + (D:ℤ)*p
  exact claim (a+b+c+d) _ _ _ _ (by omega) (by omega) (by omega) (by omega) e

abbrev Columns := ℕ × ℕ × ℕ

def Columns.join (D : ℕ) (x : Columns) := braid D x.1 x.2.1 x.2.2
def Columns.delta (x y : Columns) : ℤ × ℤ × ℤ :=
  ((x.1:ℤ)-y.1,(x.2.1:ℤ)-y.2.1,(x.2.2:ℤ)-y.2.2)

lemma braid_equal (h : Large D) {x y z w : Columns}
    (e : (spread D (Columns.join D x):ℤ)-spread D (Columns.join D y)=
          (spread D (Columns.join D z):ℤ)-spread D (Columns.join D w)) :
    Columns.delta x y=Columns.delta z w := by
  have a' := stripe_diff h e
  have b' := stripe_diff h (peel h e).2
  have c' := stripe_diff h (peel h (peel h e).2).2
  simp only [Columns.join,braid_div h,stripe_braid h] at a' b' c'
  exact Prod.ext a' (Prod.ext b' c')

lemma braid_inj (h : Large D) : Function.Injective (Columns.join D) := by
  intro x y e
  have r := braid_equal (x:=x) (y:=y) (z:=x) (w:=x) h (by rw [e])
  simp only [Columns.delta,Prod.mk.injEq] at r
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Disjoint intervals of digits. -/

def Entry (D w a b x : ℕ) := ∃ l r : ℕ, 2*l < D^a ∧ 2*x < D^(b-a) ∧ w=l+D^a*x+D^b*r

variable {D w x y z v a b c t l m n r : ℕ}

lemma entry_new (hl : 2*l < D^a) (hx : 2*x < D^(b-a)) : Entry D (l+D^a*x) a b x :=
  ⟨l,0,hl,hx,by simp⟩

lemma entry_push (e : Entry D w a b x) (le : b ≤ c) (y : ℕ) :
    Entry D (w+D^c*y) a b x := by
  obtain ⟨l,r,hl,hx,rfl⟩ := e
  refine ⟨l,r+D^(c-b)*y,hl,hx,?_⟩
  have h : D^b*D^(c-b) = D^c := by rw [← pow_add,Nat.add_sub_of_le le]
  rw [Nat.mul_add,← mul_assoc (D^b) (D^(c-b)),h,add_assoc]

lemma pack_bound (le : a ≤ b) (hl : 2*l < D^a) (hx : 2*x < D^(b-a)) :
    2*(l+D^a*x) < D^b := by
  have := Nat.mul_le_mul_left (D^a) (show 2*x+1 ≤ D^(b-a) from hx)
  rw [mul_add,mul_one,mul_left_comm,← pow_add,Nat.add_sub_of_le le] at this
  rw [mul_add]
  omega

lemma entry_dif (ha : Entry D w a b l) (hb : Entry D x a b m)
    (hc : Entry D y a b n) (hd : Entry D z a b r) (le : a ≤ b)
    (he : (w:ℤ)-x=(y:ℤ)-z) : (l:ℤ)-m=(n:ℤ)-r := by
  have f : ∀ u j, Entry D u a b j →
      ∃ g k, 2*g < D^a ∧ 2*j < D^(b-a) ∧ u = g+D^a*(j+D^(b-a)*k) := by
    rintro u j ⟨g,k,hg,hj,rfl⟩
    exact ⟨g,k,hg,hj,by rw [mul_add,←mul_assoc,←pow_add,Nat.add_sub_of_le le,add_assoc]⟩
  obtain ⟨_,_,a1,a2,rfl⟩ := f _ _ ha
  obtain ⟨_,_,b1,b2,rfl⟩ := f _ _ hb
  obtain ⟨_,_,c1,c2,rfl⟩ := f _ _ hc
  obtain ⟨_,_,d1,d2,rfl⟩ := f _ _ hd
  exact (split_guard a2 b2 c2 d2 (split_guard a1 b1 c1 d1 he).2).1

lemma entry_single (ha : Entry D w a b l) (hb : Entry D x a b m) (le : a ≤ b)
    (e : w=x) : l=m := by
  have := entry_dif ha hb hb ha le (by rw [e])
  omega

lemma free_bound (h : Large D) (le : a+1 ≤ b) {f : ℕ} (hf : f < D^(b-a-1)) :
    2*f < D^(b-a) := by
  have u : D^(b-a)=D^(b-a-1)*D := by rw [←pow_succ, Nat.sub_add_cancel (by omega)]
  have v := Nat.mul_le_mul_left (D^(b-a-1)) h.two
  rw [u]
  omega

namespace Pane
variable {i : ℕ} (P : Pane D)

def front (i : ℕ) := P.pos - floorRow i - 1
def tail (i : ℕ) := roof i - P.stop - 1
def pack (i g a b : ℕ) := D^(floorRow i)*g + D^P.pos*a + D^P.stop*b

structure Fits (i w g a b : ℕ) : Prop where
  lim : w < D^(roof i)
  low : D^(floorRow i) ∣ w
  left : Entry D w (floorRow i) P.pos g
  slot : Entry D w P.pos P.stop a
  right : Entry D w P.stop (roof i) b
  pre : ∃ l, 2*l < D^P.stop ∧ w=l+D^P.stop*b

lemma fit (h : Large D) (hi : start ≤ i) (hu : LongEnough i P.f.u)
    (g : Fin (D^(P.front i))) (b : Fin (D^(P.tail i))) (s n : ℕ) :
    P.Fits i (P.pack i g (P.f.slot i s n) b) g (P.f.slot i s n) b := by
  obtain ⟨l,r⟩ := P.spaces hi hu
  have ii : 2 ≤ i := by unfold start at hi; omega
  have ra : P.pos ≤ P.stop := Nat.le_add_right _ _
  have v0 := free_bound (a:=floorRow i) (b:=P.pos) h (by omega) g.isLt
  have v1 := free_bound (a:=P.stop) (b:=roof i) h (by omega) b.isLt
  have va : 2*P.f.slot i s n < D^(P.stop-P.pos) := by
    simpa [Pane.stop] using Pane.bound (P:=P) i s n
  have z : 2*0 < D^(floorRow i) := by simpa using dpos h (floorRow i)
  have p0 := pack_bound (by omega : floorRow i ≤ P.pos) z v0
  rw [zero_add] at p0
  have pa := pack_bound ra p0 va
  have p1 := pack_bound (by omega : P.stop ≤ roof i) pa v1
  have e0 := entry_new z v0
  rw [zero_add] at e0
  refine ⟨by unfold pack; omega,?_,?_,?_,entry_new pa v1,_,pa,rfl⟩
  · unfold pack
    repeat' first | apply dvd_add | apply dvd_mul_of_dvd_left; exact pow_dvd_pow _ (by omega)
  · exact entry_push (entry_push e0 le_rfl _) (by omega) _
  · exact entry_push (entry_new p0 va) le_rfl _

variable {P}

lemma recover (_h : Large D) (hi : start ≤ i) (hu : LongEnough i P.f.u)
    {s t g₁ g₂ g₃ f₁ f₂ f₃ n m : ℕ} (hs : s<P.f.p) (ht : t<P.f.p)
    (a₁ : P.Fits i w g₁ (P.f.slot i s n) f₁) (a₂ : P.Fits i x g₂ (P.f.slot i s m) f₂)
    (a₃ : P.Fits i y g₃ (P.f.slot i t n) f₃) (a₄ : P.Fits i z g₂ (P.f.slot i t m) f₂)
    (e : (w:ℤ)-x=(y:ℤ)-z) :
    g₁=g₃ ∧ f₁=f₃ ∧ (¬ (P.f.p:ℤ) ∣ (n:ℤ)-m → s=t) := by
  obtain ⟨l,r⟩ := P.spaces hi hu
  have u := entry_dif a₁.left a₂.left a₃.left a₄.left (by omega) e
  have v := entry_dif a₁.right a₂.right a₃.right a₄.right (by omega) e
  have g := entry_dif a₁.slot a₂.slot a₃.slot a₄.slot (Nat.le_add_right _ _) e
  exact ⟨by omega,by omega,fun q => Test.sq_injective hu.1 hs ht q g⟩

lemma high_noise (_h : Large D) {g₁ g₂ s₁ s₂ f₁ f₂ j : ℕ}
    (a : P.Fits i w g₁ s₁ f₁) (b : P.Fits i x g₂ s₂ f₂)
    (le : P.stop ≤ j) (small : ((w:ℤ)-x).natAbs < D^j) :
    ((f₁:ℤ)-f₂).natAbs ≤ D^(j-P.stop) := by
  obtain ⟨l,hl,rfl⟩ := a.pre
  obtain ⟨m,hm,rfl⟩ := b.pre
  have e : D^j = D^P.stop * D^(j-P.stop) := by rw [←pow_add,Nat.add_sub_of_le le]
  rw [e] at small
  by_contra hnot
  have hh := Nat.mul_le_mul_left (D^P.stop) (Nat.succ_le_iff.mpr (lt_of_not_ge hnot))
  rw [Nat.mul_succ] at hh
  have Z (p x y : ℕ) : p*((x:ℤ)-y).natAbs = ((↑(p*x):ℤ)-↑(p*y)).natAbs := by
    rw [Int.natCast_mul,Int.natCast_mul,← mul_sub,Int.natAbs_mul,Int.natAbs_natCast]
  rw [Z] at hh
  omega
end Pane

end PerfectRulers
end


noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

namespace Frame
variable {D i j : ℕ} (F : Frame D i)

abbrev Front := Fin (D^(F.A.front i)) × Fin (D^(F.H.front i)) × Fin (D^(F.C.front i))
abbrev Back := Fin (D^(F.A.tail i)) × Fin (D^(F.H.tail i)) × Fin (D^(F.C.tail i))
abbrev Noise := F.Front × F.Back
abbrev Shift := Fin F.A.f.p × Fin F.H.f.p × Fin F.C.f.p
abbrev Idx (D i : ℕ) := Fin (N D i + 1)
abbrev Sample := F.Shift × (Idx D i → F.Noise)
def idx (D i n : ℕ) : Idx D i := Fin.ofNat (N D i + 1) n

lemma idx_ne {n m : ℕ} (hn : n < N D i) (hm : m < N D i) (h : n ≠ m) :
    idx D i n ≠ idx D i m := by
  intro he
  have hv := congrArg Fin.val he
  change n % (N D i + 1) = m % (N D i + 1) at hv
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hv
  exact h hv

lemma sample_exists (h : Large D) : Nonempty F.Sample := by
  refine ⟨⟨⟨⟨0,F.A.f.hp⟩,⟨0,F.H.f.hp⟩,⟨0,F.C.f.hp⟩⟩,fun _ =>
    ⟨⟨⟨0,dpos h _⟩,⟨0,dpos h _⟩,⟨0,dpos h _⟩⟩,⟨⟨0,dpos h _⟩,⟨0,dpos h _⟩,⟨0,dpos h _⟩⟩⟩⟩⟩

def noise (s : F.Sample) (n : ℕ) := s.2 (idx D i n)

def columns (s : F.Sample) (n : ℕ) : Columns :=
  let g := F.noise s n
  (F.A.pack i g.1.1 (F.A.f.slot i s.1.1 n) g.2.1,
   F.H.pack i g.1.2.1 (F.H.f.slot i s.1.2.1 n) g.2.2.1,
   F.C.pack i g.1.2.2 (F.C.f.slot i s.1.2.2 n) g.2.2.2)

def word (s : F.Sample) (n : ℕ) : ℕ := Columns.join D (F.columns s n)

def passes (P Q : Pane D) (n : ℕ) := ¬ (↑(P.f.q*Q.f.q):ℤ) ∣ 2*(n:ℤ)

def ok (n : ℕ) := passes F.A F.H n ∧ passes F.A F.C n ∧ passes F.H F.C n

structure Fits (s : F.Sample) (n : ℕ) : Prop where
  ha : F.A.Fits i (F.columns s n).1 (F.noise s n).1.1 (F.A.f.slot i s.1.1 n)
    (F.noise s n).2.1
  hh : F.H.Fits i (F.columns s n).2.1 (F.noise s n).1.2.1 (F.H.f.slot i s.1.2.1 n)
    (F.noise s n).2.2.1
  hc : F.C.Fits i (F.columns s n).2.2 (F.noise s n).1.2.2 (F.C.f.slot i s.1.2.2 n)
    (F.noise s n).2.2.2
  lim : F.word s n < D^(top i)
  low : D^(lo i) ∣ F.word s n

variable {F} {G : Frame D j} {s t : F.Sample} {n m : ℕ}

lemma fit (h : Large D) (hi : start ≤ i) (s : F.Sample) (n : ℕ) : F.Fits s n := by
  have a := F.A.fit h hi F.ha (F.noise s n).1.1 (F.noise s n).2.1 s.1.1 n
  have b := F.H.fit h hi F.hh (F.noise s n).1.2.1 (F.noise s n).2.2.1 s.1.2.1 n
  have c := F.C.fit h hi F.hc (F.noise s n).1.2.2 (F.noise s n).2.2.2 s.1.2.2 n
  refine ⟨a,b,c,?_,?_⟩
  · rw [show top i=3*roof i by unfold top roof; omega]
    exact braid_bound h a.lim b.lim c.lim
  · rw [show lo i=3*floorRow i by unfold lo floorRow; omega]
    exact braid_dvd h a.low b.low c.low

lemma word_inj (h : Large D) (hi : start ≤ i) (hn : n < N D i) (hm : m < N D i)
    (e : F.word s n=F.word s m) : n=m := by
  have v := braid_inj h e
  have q := fit h hi s n
  have r := fit h hi s m
  have A := Test.single F.ha.1 s.1.1.isLt
    (entry_single q.ha.slot r.ha.slot (Nat.le_add_right _ _) (congrArg Prod.fst v))
  have H := Test.single F.hh.1 s.1.2.1.isLt
    (entry_single q.hh.slot r.hh.slot (Nat.le_add_right _ _) (congrArg Prod.fst (congrArg Prod.snd v)))
  have p := pane_pair h F.ha.1 F.hh.1
  have := coprime_sep F.ah A H (by omega)
  omega

lemma recover (h : Large D) (hi : start ≤ i)
    (e : Columns.delta (F.columns s n) (F.columns s m)=Columns.delta (F.columns t n) (F.columns t m))
    (g : F.noise s m=F.noise t m) :
    F.noise s n=F.noise t n ∧
    (¬ (F.A.f.p:ℤ) ∣ (n:ℤ)-m → s.1.1=t.1.1) ∧
    (¬ (F.H.f.p:ℤ) ∣ (n:ℤ)-m → s.1.2.1=t.1.2.1) ∧
    (¬ (F.C.f.p:ℤ) ∣ (n:ℤ)-m → s.1.2.2=t.1.2.2) := by
  have a := fit h hi s n
  have b := fit h hi s m
  have c := fit h hi t n
  have d := fit h hi t m
  simp only [Columns.delta,Prod.mk.injEq] at e
  have uA := b.ha
  rw [g] at uA
  obtain ⟨fA,bA,sA⟩ := Pane.recover h hi F.ha s.1.1.isLt t.1.1.isLt
    a.ha uA c.ha d.ha e.1
  have uH := b.hh
  rw [g] at uH
  obtain ⟨fH,bH,sH⟩ := Pane.recover h hi F.hh s.1.2.1.isLt t.1.2.1.isLt
    a.hh uH c.hh d.hh e.2.1
  have uC := b.hc
  rw [g] at uC
  obtain ⟨fC,bC,sC⟩ := Pane.recover h hi F.hc s.1.2.2.isLt t.1.2.2.isLt
    a.hc uC c.hc d.hc e.2.2
  exact ⟨Prod.ext (Prod.ext (Fin.ext fA) (Prod.ext (Fin.ext fH) (Fin.ext fC)))
    (Prod.ext (Fin.ext bA) (Prod.ext (Fin.ext bH) (Fin.ext bC))),
    fun v => Fin.ext (sA v),fun v => Fin.ext (sH v),fun v => Fin.ext (sC v)⟩

end Frame

end PerfectRulers
end


noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Separation of two rows from one level or from nearby levels. -/

variable {D i j : ℕ} {F : Frame D i} {G : Frame D j}
variable {x y z w : Mark}

def diffWord (F : Frame D i) (s : F.Sample) (x y : Mark) :=
  Columns.delta (F.columns s x.label) (F.columns s y.label)

lemma connect {P Q : Pane D} {v u r t m n : ℕ}
    (pq : P=Q) (pi : i ≤ P.f.u) (qj : j ≤ Q.f.u)
    (hr : r<P.f.p) (ht : t<Q.f.p) (shift : i=j → r=t)
    (hx : 0<x.label) (hy : 0<y.label) (hz : 0<z.label) (hw : 0<w.label)
    (sep : i=j ∨ OrderedIfAligned x y z w)
    (a : Entry D v P.pos P.stop (P.f.slot i r x.label))
    (b : Entry D u P.pos P.stop (P.f.slot i r y.label))
    (c : Entry D m Q.pos Q.stop (Q.f.slot j t z.label))
    (d : Entry D n Q.pos Q.stop (Q.f.slot j t w.label))
    (e : (v:ℤ)-u=(m:ℤ)-n) :
    ((P.f.code x.label:ℤ)-P.f.code y.label=(P.f.code z.label:ℤ)-P.f.code w.label) ∧
    ((x.side=y.side ↔ z.side=w.side) → x.z-y.z=z.z-w.z → P.f.Alternative i j x y z) := by
  subst Q
  have eq := entry_dif a b c d (Nat.le_add_right _ _) e
  exact ⟨(Test.split_slot pi qj eq).2,fun sign dz =>
    (Test.alternative pi qj hr ht shift sep hx hy hz hw sign dz eq).1⟩

lemma sign_lock {P Q R S : Pane D} (pr : P=R) (qs : Q=S) (cop : P.f.q.Coprime Q.f.q)
    (ox : Frame.passes P Q x.label) (oy : Frame.passes P Q y.label)
    (oz : Frame.passes R S z.label) (ow : Frame.passes R S w.label)
    (a : (P.f.code x.label:ℤ)-P.f.code y.label=(P.f.code z.label:ℤ)-P.f.code w.label)
    (b : (Q.f.code x.label:ℤ)-Q.f.code y.label=(Q.f.code z.label:ℤ)-Q.f.code w.label)
    (e : x.low-y.low=z.low-w.low) :
    (x.side=y.side ↔ z.side=w.side) ∧ x.z-y.z=z.z-w.z := by
  subst R S
  have p := (Test.code_equal a).1
  have dz : x.z-y.z=z.z-w.z := by unfold Mark.low at e; omega
  exact ⟨Test.signs rfl cop ox oy oz ow a b dz,dz⟩

lemma coprime_label {f g : Pane D} (h : Large D) (hf : i ≤ f.f.u)
    (hg : i ≤ g.f.u) (cop : f.f.p.Coprime g.f.p)
    (hx : x.Valid (N D i)) (hy : y.Valid (N D i))
    (d : (f.f.p:ℤ) ∣ x.z-y.z) (e : (g.f.p:ℤ) ∣ x.z-y.z) : x=y := by
  have a := Mark.bound hx
  have b := Mark.bound hy
  have := pane_pair h hf hg
  have := coprime_sep cop d e (by omega)
  exact Mark.ext_z hx.1 hy.1 (by omega)

lemma same_rows (h : Large D) (hi : start ≤ i) {s : F.Sample}
    (hx : x.Valid (N D i)) (hy : y.Valid (N D i)) (hz : z.Valid (N D i)) (hw : w.Valid (N D i))
    (ne : x.label≠y.label)
    (ox : F.ok x.label) (oy : F.ok y.label) (oz : F.ok z.label) (ow : F.ok w.label)
    (e : x.low-y.low=z.low-w.low) (q : diffWord F s x y=diffWord F s z w) :
    x=z ∧ y=w := by
  have a := Frame.fit h hi s x.label
  have b := Frame.fit h hi s y.label
  have c := Frame.fit h hi s z.label
  have d := Frame.fit h hi s w.label
  simp only [diffWord,Columns.delta,Prod.mk.injEq] at q
  have Apair := connect rfl F.ha.1 F.ha.1 s.1.1.isLt s.1.1.isLt
    (fun _ => rfl) hx.1 hy.1 hz.1 hw.1 (.inl rfl) a.ha.slot b.ha.slot c.ha.slot d.ha.slot q.1
  have Hpair := connect rfl F.hh.1 F.hh.1 s.1.2.1.isLt s.1.2.1.isLt
    (fun _ => rfl) hx.1 hy.1 hz.1 hw.1 (.inl rfl) a.hh.slot b.hh.slot c.hh.slot d.hh.slot q.2.1
  have Cpair := connect rfl F.hc.1 F.hc.1 s.1.2.2.isLt s.1.2.2.isLt
    (fun _ => rfl) hx.1 hy.1 hz.1 hw.1 (.inl rfl) a.hc.slot b.hc.slot c.hc.slot d.hc.slot q.2.2
  obtain ⟨sign,dz⟩ := sign_lock rfl rfl F.qa ox.1 oy.1 oz.1 ow.1 Apair.1 Hpair.1 e
  have A := Apair.2 sign dz
  have H := Hpair.2 sign dz
  have C := Cpair.2 sign dz
  have bad : x≠y := fun r => ne (congrArg Mark.label r)
  have xz : x=z := by
    rcases A with a0|⟨_,a0⟩
    · rcases H with b0|⟨_,b0⟩
      · exact (bad (coprime_label h F.ha.1 F.hh.1 F.ah hx hy a0 b0)).elim
      rcases C with c0|⟨_,c0⟩
      · exact (bad (coprime_label h F.ha.1 F.hc.1 F.ac hx hy a0 c0)).elim
      · exact coprime_label h F.hh.1 F.hc.1 F.hc' hx hz b0 c0
    rcases H with b0|⟨_,b0⟩
    · rcases C with c0|⟨_,c0⟩
      · exact (bad (coprime_label h F.hh.1 F.hc.1 F.hc' hx hy b0 c0)).elim
      · exact coprime_label h F.ha.1 F.hc.1 F.ac hx hz a0 c0
    · exact coprime_label h F.ha.1 F.hh.1 F.ah hx hz a0 b0
  subst z
  exact ⟨rfl,Mark.ext_z hy.1 hw.1 (by omega)⟩

lemma close_rows (h : Large D) (hi : start ≤ i) (hj : start ≤ j) (ji : j < i)
    (share : Sharing F G) {s : F.Sample} {t : G.Sample}
    (hx : x.Valid (N D i)) (hy : y.Valid (N D i)) (hz : z.Valid (N D j)) (hw : w.Valid (N D j))
    (sep : OrderedIfAligned x y z w)
    (ne : x.label ≠ y.label)
    (ox : F.ok x.label) (oy : F.ok y.label) (oz : G.ok z.label) (ow : G.ok w.label)
    (e : x.low-y.low=z.low-w.low) (q : diffWord F s x y=diffWord G t z w) :
    False := by
  have a := Frame.fit h hi s x.label
  have b := Frame.fit h hi s y.label
  have c := Frame.fit h hj t z.label
  have d := Frame.fit h hj t w.label
  simp only [diffWord,Columns.delta,Prod.mk.injEq] at q
  have TA (eq : F.A=G.A) := connect eq F.ha.1 G.ha.1 s.1.1.isLt t.1.1.isLt
    (by omega) hx.1 hy.1 hz.1 hw.1 (.inr sep) a.ha.slot b.ha.slot c.ha.slot d.ha.slot q.1
  have TH (eq : F.H=G.H) := connect eq F.hh.1 G.hh.1 s.1.2.1.isLt t.1.2.1.isLt
    (by omega) hx.1 hy.1 hz.1 hw.1 (.inr sep) a.hh.slot b.hh.slot c.hh.slot d.hh.slot q.2.1
  have TC (eq : F.C=G.C) := connect eq F.hc.1 G.hc.1 s.1.2.2.isLt t.1.2.2.isLt
    (by omega) hx.1 hy.1 hz.1 hw.1 (.inr sep) a.hc.slot b.hc.slot c.hc.slot d.hc.slot q.2.2
  apply ne
  apply congrArg Mark.label
  rcases share with ⟨s₁,s₂⟩|⟨s₁,s₂⟩|⟨s₁,s₂⟩
  · obtain ⟨sg,dz⟩ := sign_lock s₁ s₂ F.qa ox.1 oy.1 oz.1 ow.1
      (TA s₁).1 (TH s₂).1 e
    exact coprime_label h F.ha.1 F.hh.1 F.ah hx hy
      (((TA s₁).2 sg dz).resolve_right fun g => ji.ne' g.1)
      (((TH s₂).2 sg dz).resolve_right fun g => ji.ne' g.1)
  · obtain ⟨sg,dz⟩ := sign_lock s₁ s₂ F.qb ox.2.1 oy.2.1 oz.2.1 ow.2.1
      (TA s₁).1 (TC s₂).1 e
    exact coprime_label h F.ha.1 F.hc.1 F.ac hx hy
      (((TA s₁).2 sg dz).resolve_right fun g => ji.ne' g.1)
      (((TC s₂).2 sg dz).resolve_right fun g => ji.ne' g.1)
  · obtain ⟨sg,dz⟩ := sign_lock s₁ s₂ F.qc ox.2.2 oy.2.2 oz.2.2 ow.2.2
      (TH s₁).1 (TC s₂).1 e
    exact coprime_label h F.hh.1 F.hc.1 F.hc' hx hy
      (((TH s₁).2 sg dz).resolve_right fun g => ji.ne' g.1)
      (((TC s₂).2 sg dz).resolve_right fun g => ji.ne' g.1)

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! The physical endpoints and their separation from distances between blocks. -/

def pos (F : Frame D i) (s : F.Sample) (x : Mark) : ℤ :=
  (X D i:ℤ)/4 + spread D (F.word s x.label) + x.low/2

def distance (F : Frame D i) (s : F.Sample) (x y : Mark) : ℤ :=
  pos F s x - pos F s y

def InBand (D j : ℕ) (d : ℤ) :=
  (X D j:ℤ) ≤ 8*d ∧ 4*d ≤ 3*(X D j:ℤ)

variable {D i j k n : ℕ} {x y z w : Mark}
variable {F : Frame D i} {G : Frame D j} {s t : F.Sample} {r : G.Sample}

lemma bmono (h : Large D) {u v : ℕ} (e : u ≤ v) : B D^u ≤ B D^v :=
  Nat.pow_le_pow_right (by have := h.base_ge; omega) e

lemma room (h : Large D) {u v : ℕ} (e : u < v) :
    100000*D^u < B D^v :=
  lt_of_lt_of_le (absorb' h (by decide) e) (Nat.pow_le_pow_left (by unfold B; omega) _)

lemma room_lo (h : Large D) (hi : start ≤ i) : 100000*N D i < B D^(lo i) :=
  room h (by unfold start at hi; unfold lo; omega)

lemma room_near (h : Large D) (hi : start ≤ i) (near : Near i j) :
    100000*N D i < B D^(lo j) :=
  room h (by unfold start at hi; unfold Near at near; unfold lo; omega)

lemma room_top (h : Large D) (hi : start ≤ i) : 100000*N D i < X D i :=
  room h (by unfold start at hi; unfold top; omega)

lemma room_level (h : Large D) (ji : j < i) : 128*X D j ≤ X D i := by
  have hd := h.base_ge
  have r : top j+1 ≤ top i := by unfold top; omega
  unfold X
  exact (Nat.mul_le_mul_right _ hd).trans ((pow_succ' (B D) (top j)) ▸ bmono h r)

lemma Mark.low_bd (hx : x.Valid n) : -(n:ℤ) ≤ x.low ∧ x.low ≤ n := by
  have := Mark.bound hx
  unfold Mark.low
  omega

lemma twice_dist (F : Frame D i) (s : F.Sample) (x y : Mark) :
    2*distance F s x y = 2*((spread D (F.word s x.label):ℤ)-spread D (F.word s y.label)) +
    (x.low-y.low) := by
  have := Mark.low_even x
  have := Mark.low_even y
  unfold distance pos
  omega

lemma low_mod (h : Large D) (hi : start ≤ i) (s : F.Sample) (x y : Mark) :
    x.low-y.low ≡ 2*distance F s x y [ZMOD ((B D^(lo i):ℕ):ℤ)] := by
  rw [twice_dist,Int.modEq_iff_dvd,add_sub_cancel_right]
  apply dvd_mul_of_dvd_right
  exact dvd_sub (Int.natCast_dvd_natCast.mpr (spread_dvd h (Frame.fit h hi s x.label).low))
    (Int.natCast_dvd_natCast.mpr (spread_dvd h (Frame.fit h hi s y.label).low))

lemma low_unique (h : Large D) (hi : start ≤ i)
    (hx : x.Valid (N D i)) (hy : y.Valid (N D i))
    (hz : z.Valid (N D i)) (hw : w.Valid (N D i))
    (e : distance F s x y=distance F t z w) : x.low-y.low=z.low-w.low := by
  have hc := low_mod h hi s x y
  rw [e] at hc
  have a := Mark.low_bd hx
  have b := Mark.low_bd hy
  have c := Mark.low_bd hz
  have d := Mark.low_bd hw
  have := room_lo h hi
  exact small_congr (hc.trans (low_mod h hi t z w).symm) (by omega) (by omega)

lemma dense_eq (h : Large D) (e : distance F s x y=distance G r z w) (l : x.low-y.low=z.low-w.low) :
    diffWord F s x y=diffWord G r z w := by
  have h1 := twice_dist F s x y
  have h2 := twice_dist G r z w
  have v : (spread D (F.word s x.label):ℤ)-spread D (F.word s y.label) =
      (spread D (G.word r z.label):ℤ)-spread D (G.word r w.label) := by omega
  exact braid_equal h v

lemma same_exact (h : Large D) (hi : start ≤ i)
    (hx : x.Valid (N D i)) (hy : y.Valid (N D i))
    (hz : z.Valid (N D i)) (hw : w.Valid (N D i))
    (ne : x.label ≠ y.label)
    (ox : F.ok x.label) (oy : F.ok y.label) (oz : F.ok z.label) (ow : F.ok w.label)
    (e : distance F s x y=distance F s z w) :
    x=z ∧ y=w := by
  have l := low_unique h hi hx hy hz hw e
  exact same_rows h hi hx hy hz hw ne ox oy oz ow l (dense_eq h e l)

lemma close_exact (h : Large D) (hi : start ≤ i) (hj : start ≤ j) (ji : j < i)
    (near : Near i j) (share : Sharing F G)
    (hx : x.Valid (N D i)) (hy : y.Valid (N D i)) (hz : z.Valid (N D j)) (hw : w.Valid (N D j))
    (sep : OrderedIfAligned x y z w)
    (ne : x.label ≠ y.label)
    (ox : F.ok x.label) (oy : F.ok y.label) (oz : G.ok z.label) (ow : G.ok w.label)
    (e : distance F s x y=distance G r z w) : False := by
  have hc := low_mod h hi s x y
  rw [e] at hc
  have p : ((B D^(lo j):ℕ):ℤ) ∣ ((B D^(lo i):ℕ):ℤ) :=
    Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ (by unfold lo; omega))
  have a := Mark.low_bd hx
  have b := Mark.low_bd hy
  have c := Mark.low_bd hz
  have d := Mark.low_bd hw
  have := N_lt h ji
  have := room_near h hi near
  have l := small_congr ((hc.of_dvd p).trans (low_mod h hj r z w).symm) (by omega) (by omega)
  exact close_rows h hi hj ji share hx hy hz hw sep ne ox oy oz ow l (dense_eq h e l)

lemma pos_bd (h : Large D) (hi : start ≤ i) (hx : x.Valid (N D i)) (s : F.Sample) :
    (X D i:ℤ) ≤ 5*pos F s x ∧ 3*pos F s x ≤ X D i := by
  have a := (Frame.fit h hi s x.label).lim
  have b : 32*spread D (F.word s x.label)+1 ≤ X D i := spread_bound h a
  have c := Mark.low_bd hx
  have := room_top h hi
  have := N_pos h i
  unfold pos
  omega

lemma partners (F : Frame D i) (s : F.Sample) (n : ℕ) :
    pos F s ⟨n,true⟩ = pos F s ⟨n,false⟩ + ↑n := by
  simp only [pos,Mark.low,Mark.z,ori,if_true,Bool.false_eq_true,if_false]
  omega

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

variable {D i j k n : ℕ} {x y : Mark} {F : Frame D i} {s : F.Sample}

lemma pow_jump (h : Large D) {i j : ℕ} (le : i < j) : 128*B D^i ≤ B D^j :=
  (Nat.mul_le_mul_right _ h.base_ge).trans ((pow_succ' (B D) i) ▸ bmono h le)

lemma word_gap (h : Large D) (hi : start ≤ i) (s : F.Sample)
    (hx : x.Valid (N D i)) (hy : y.Valid (N D i)) (ne : x.label ≠ y.label) :
    ∃ t, lo i ≤ t ∧ F.word s x.label / D^(t+1) = F.word s y.label / D^(t+1) ∧
    4*B D^t < 5*(distance F s x y).natAbs ∧ 16*(distance F s x y).natAbs < B D^(t+1) := by
  have w : F.word s x.label ≠ F.word s y.label := mt (Frame.word_inj h hi hx.2 hy.2) ne
  have v := (spread_inj h).ne w
  obtain ⟨t,l,u,v'⟩ := spread_gap h w
  have dv : B D^(lo i) ∣ ((spread D (F.word s x.label):ℤ)-spread D (F.word s y.label)).natAbs :=
    divAbs.mp (dvd_sub (Int.natCast_dvd_natCast.mpr (spread_dvd h (Frame.fit h hi s x.label).low))
      (Int.natCast_dvd_natCast.mpr (spread_dvd h (Frame.fit h hi s y.label).low)))
  have lower := Nat.le_of_dvd (by omega) dv
  have le : lo i ≤ t := le_of_not_gt fun ht => by have := bmono (u:=t+1) h ht; omega
  have e := twice_dist F s x y
  have a := Mark.low_bd hx
  have b := Mark.low_bd hy
  have r := room_lo h hi
  exact ⟨t,le,l,by omega,by omega⟩

lemma off_large (h : Large D) (hi : start ≤ i) (s : F.Sample)
    (hx : x.Valid (N D i)) (hy : y.Valid (N D i)) (ne : x.label ≠ y.label) :
    N D i < (distance F s x y).natAbs := by
  obtain ⟨t,l,_,u,_⟩ := word_gap h hi s hx hy ne
  have := bmono h l
  have := room_lo h hi
  omega

lemma off_guard (h : Large D) (hi : start ≤ i) (s : F.Sample)
    (hx : x.Valid (N D i)) (hy : y.Valid (N D i)) (ne : x.label ≠ y.label) (k : ℕ) :
    ¬ ((B D^k) ≤ 8*(distance F s x y).natAbs ∧ 4*(distance F s x y).natAbs ≤ 3*(B D^k)) := by
  obtain ⟨t,_,_,u,v⟩ := word_gap h hi s hx hy ne
  intro band
  by_cases e : t < k
  · have := bmono (u:=t+1) h e
    omega
  have := bmono h (le_of_not_gt e)
  omega

lemma small_word (h : Large D) (hi : start ≤ i) (s : F.Sample)
    (hx : x.Valid (N D i)) (hy : y.Valid (N D i)) (ne : x.label ≠ y.label)
    (small : (distance F s x y).natAbs ≤ X D k) :
    lo i ≤ top k ∧
      ((↑(F.columns s x.label).1:ℤ)-(F.columns s y.label).1).natAbs < D^(roof k+1) ∧
      ((↑(F.columns s x.label).2.1:ℤ)-(F.columns s y.label).2.1).natAbs < D^(roof k+1) ∧
      ((↑(F.columns s x.label).2.2:ℤ)-(F.columns s y.label).2.2).natAbs < D^(roof k+1) := by
  obtain ⟨t,le,w,l,_⟩ := word_gap h hi s hx hy ne
  have t_le : t ≤ top k := by
    by_contra! ht
    have := pow_jump h ht
    unfold X at small
    omega
  have cut := congrArg (fun n => n / D^(3*(roof k+1)-(t+1))) w
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←pow_add,
    Nat.add_sub_of_le (show t+1 ≤ 3*(roof k+1) by unfold top at t_le; unfold roof; omega)] at cut
  unfold Frame.word Columns.join at cut
  rw [braid_drop h,braid_drop h] at cut
  have d := braid_inj h (a₁:=((F.columns s x.label).1/D^(roof k+1),
      (F.columns s x.label).2.1/D^(roof k+1),(F.columns s x.label).2.2/D^(roof k+1)))
    (a₂:=((F.columns s y.label).1/D^(roof k+1),
      (F.columns s y.label).2.1/D^(roof k+1),(F.columns s y.label).2.2/D^(roof k+1))) cut
  simp only [Prod.mk.injEq] at d
  have bd {a b : ℕ} (g : a/D^(roof k+1)=b/D^(roof k+1)) :
      ((a:ℤ)-b).natAbs < D^(roof k+1) := by
    have hp := dpos h (roof k+1)
    generalize D^(roof k+1)=p at g hp ⊢
    have u := Nat.mod_add_div a p
    rw [g] at u
    have v := Nat.mod_add_div b p
    have na := Nat.mod_lt a hp
    have nb := Nat.mod_lt b hp
    omega
  exact ⟨le.trans t_le,bd d.1,bd d.2.1,bd d.2.2⟩

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Finite counting conventions. -/

def hits {α : Type*} (A : Finset α) (P : α → Prop) : ℕ :=
  (A.filter P).card

section Counts
variable {α β γ : Type*} {S : Finset α} {T : Finset β} {U : Finset γ}
  {P Q : α → Prop} {k m : ℕ}

lemma hits_all_le (S : Finset α) (P : α → Prop) : hits S P ≤ S.card :=
  card_filter_le _ _

lemma hits_mono (h : ∀ x ∈ S, P x → Q x) : hits S P ≤ hits S Q :=
  card_le_card (fun x e => by
    obtain ⟨a,b⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨a,h x a b⟩)

lemma hits_zero (h : ∀ x ∈ S, ¬P x) : hits S P = 0 := by
  apply card_eq_zero.mpr
  ext x
  simp
  exact h x

lemma hits_sum (S : Finset α) (P : α → Prop) :
    hits S P = ∑ x ∈ S, if P x then 1 else 0 := by
  classical
  simp [hits,sum_boole]

lemma hits_swap (S : Finset α) (T : Finset β) (p : α → β → Prop) :
    ∑ x ∈ S, hits T (p x) = ∑ y ∈ T, hits S (fun x => p x y) := by
  simp only [hits_sum]
  exact sum_comm

lemma hits_or (S : Finset α) (P Q : α → Prop) :
    hits S (fun x => P x ∨ Q x) ≤ hits S P + hits S Q := by
  simp only [hits_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  split_ifs <;> simp_all

lemma hits_bound {p : β → α → Prop}
    (h : ∀ x ∈ S, P x → ∃ y ∈ T, p y x) :
    hits S P ≤ ∑ y ∈ T, hits S (p y) := by
  classical
  unfold hits
  refine (card_le_card (t:=T.biUnion (fun y => S.filter (p y))) ?_).trans card_biUnion_le
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  obtain ⟨y,u,v⟩ := h x a b
  exact mem_biUnion.mpr ⟨y,u,mem_filter.mpr ⟨a,v⟩⟩

lemma hits_inj (f : α → β) (mem : ∀ x ∈ S, P x → f x ∈ T)
    (inj : ∀ x ∈ S, P x → ∀ y ∈ S, P y → f x = f y → x=y) :
    hits S P ≤ T.card := by
  apply card_le_card_of_injOn f
  · intro x hx
    exact mem _ (mem_filter.mp hx).1 (mem_filter.mp hx).2
  · intro x hx y hy
    exact inj _ (mem_filter.mp hx).1 (mem_filter.mp hx).2 _
      (mem_filter.mp hy).1 (mem_filter.mp hy).2

lemma hits_at_most_one (h : ∀ x ∈ S, P x → ∀ y ∈ S, P y → x=y) :
    hits S P ≤ 1 := by
  simpa using (hits_inj (S:=S) (P:=P) (T:={0}) (fun _ => (0:ℕ)) (by simp)
    (fun x hx a y hy b _ => h x hx a y hy b))

lemma sum_bound {f : α → ℕ} (h : ∀ x ∈ S, f x ≤ k) :
    ∑ x ∈ S, f x ≤ S.card * k := by
  simpa using sum_le_card_nsmul S f k h

lemma hits_product (S : Finset α) (T : Finset β) (P : α × β → Prop) :
    hits (S ×ˢ T) P = ∑ x ∈ S, hits T (fun y => P (x,y)) := by
  simp only [hits_sum,sum_product]

lemma hits_fibers (f : α → β) (mem : ∀ x ∈ S, P x → f x ∈ T)
    (bound : ∀ y ∈ T, hits S (fun x => P x ∧ f x=y) ≤ k) :
    hits S P ≤ T.card * k :=
  (hits_bound (p:=fun y x => P x ∧ f x=y) (T:=T) fun x hx e => ⟨_,mem x hx e,e,rfl⟩).trans
    (sum_bound bound)

lemma sum_if_card (S : Finset α) (p : α → Prop) (k : ℕ) :
    ∑ x ∈ S, (if p x then k else 0) = hits S p * k := by
  rw [hits_sum,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : p x <;> simp [e]

lemma hits_filter (S : Finset α) (P Q : α → Prop) [DecidablePred P] :
    hits (S.filter P) Q = hits S (fun x => P x ∧ Q x) := by
  unfold hits
  congr 1
  ext
  simp [and_assoc]

lemma hits_sum_r (S : Finset α) (P : α → Prop) (k : ℕ) :
    k * hits S P = ∑ x ∈ S, if P x then k else 0 := by
  rw [sum_if_card,mul_comm]

lemma bad_fraction {f : α → ℕ} {C B : ℕ}
    (h : (∑ x ∈ S, f x)*C ≤ S.card*B) (b : 0 < B) :
    hits S (fun x => B < f x) * C ≤ S.card := by
  have u := card_nsmul_le_sum (S.filter (fun x => B < f x)) f B
    (fun x hx => (mem_filter.mp hx).2.le)
  simp only [smul_eq_mul] at u
  have v : hits S (fun x => B < f x)*B ≤ ∑ x ∈ S, f x := by
    have he : hits S (fun x => B < f x) = (S.filter (fun x => B < f x)).card := by
      unfold hits; congr 1; ext; simp
    rw [he]
    exact u.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega))
  apply Nat.le_of_mul_le_mul_right _ b
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right C v).trans h

end Counts

end PerfectRulers
end


noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Count shift and free-digit assignments by an explicit injection. -/

lemma hit_injection {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {P : α → Prop} (f : α → β → γ)
    (inj : ∀ a b, P a → P b → ∀ u v, f a u=f b v → a=b ∧ u=v) :
    hits univ P * Fintype.card β ≤ Fintype.card γ := by
  let T := univ.filter P
  have u : Function.Injective (fun z : (↥T × β) => f z.1.val z.2) := by
    rintro ⟨⟨a,ha⟩,x⟩ ⟨⟨b,hb⟩,y⟩ e
    obtain ⟨rfl,rfl⟩ := inj a b (mem_filter.mp ha).2 (mem_filter.mp hb).2 x y e
    rfl
  have := Fintype.card_le_of_injective _ u
  rw [Fintype.card_prod,Fintype.card_coe] at this
  exact this

def keep (p n m : ℕ) : ℕ := if (p:ℤ) ∣ (n:ℤ)-m then p else 1
def penalty (p n m : ℕ) : ℕ := if (p:ℤ) ∣ (n:ℤ)-m then p else 0
def record (n m : ℕ) {p : ℕ} (r : Fin p) : Fin (keep p n m) :=
  ⟨if (p:ℤ) ∣ (n:ℤ)-m then r.val else 0,by unfold keep; split <;> simp⟩

lemma recorded {p n m : ℕ} {x y : Fin p} (q : record n m x=record n m y)
    (free : ¬ (p:ℤ) ∣ (n:ℤ)-m → x=y) : x=y := by
  by_cases e : (p:ℤ) ∣ (n:ℤ)-m
  · apply Fin.ext
    simpa [record,e] using congrArg Fin.val q
  exact free e

namespace Frame
variable {D i : ℕ} (F : Frame D i)

def samples := (univ : Finset F.Sample)
def size := F.samples.card
def weight (n m : ℕ) := 1+penalty F.A.f.p n m + penalty F.H.f.p n m + penalty F.C.f.p n m
abbrev LogType (n m : ℕ) := Fin (keep F.A.f.p n m) × Fin (keep F.H.f.p n m) × Fin (keep F.C.f.p n m)
def logShift (n m : ℕ) (s : F.Sample) : F.LogType n m :=
  (record n m s.1.1,record n m s.1.2.1,record n m s.1.2.2)
def overwrite (n m : ℕ) (s : F.Sample) (v : F.Shift × F.Noise) : F.Sample × F.LogType n m :=
  ((v.1,Function.update s.2 (idx D i n) v.2),F.logShift n m s)

lemma size_pos (h : Large D) : 0 < F.size := by
  obtain ⟨s⟩ := F.sample_exists h
  exact card_pos.mpr ⟨s,mem_univ _⟩

lemma free_size (h : Large D) (_hi : start ≤ i) :
    D^(57789*i) ≤ Fintype.card (F.Shift × F.Noise) := by
  simp only [Shift,Noise,Front,Back,Fintype.card_prod,Fintype.card_fin]
  have hA : D^(15000*F.A.f.u) ≤ F.A.f.p := by have := F.A.large; omega
  have hB : D^(15000*F.H.f.u) ≤ F.H.f.p := by have := F.H.large; omega
  have hC : D^(15000*F.C.f.u) ≤ F.C.f.p := by have := F.C.large; omega
  have ga := F.A.spaces _hi F.ha
  have gb := F.H.spaces _hi F.hh
  have gc := F.C.spaces _hi F.hc
  have a := F.ha.2
  have b := F.hh.2
  have c := F.hc.2
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hA (Nat.mul_le_mul hB hC)))
  simp only [← pow_add]
  apply dmono h
  unfold Pane.front Pane.tail
  unfold start at _hi
  unfold floorRow roof Pane.stop Pane.len at *
  omega

variable {F} {n m : ℕ}

lemma only_one (h : Large D) {p q : Pane D} (hp : i ≤ p.f.u) (hq : i ≤ q.f.u)
    (cop : p.f.p.Coprime q.f.p)
    (hn : n < N D i) (hm : m < N D i) (ne : n ≠ m) :
    ¬ ((p.f.p:ℤ) ∣ (n:ℤ)-m ∧ (q.f.p:ℤ) ∣ (n:ℤ)-m) := by
  rintro ⟨a,b⟩
  have := pane_pair h hp hq
  have := coprime_sep cop a b (by omega)
  omega

lemma log_card (h : Large D) (F : Frame D i)
    (hn : n < N D i) (hm : m < N D i) (ne : n ≠ m) :
    Fintype.card (F.LogType n m) ≤ F.weight n m := by
  have a := only_one h F.ha.1 F.hh.1 F.ah hn hm ne
  have b := only_one h F.ha.1 F.hc.1 F.ac hn hm ne
  have c := only_one h F.hh.1 F.hc.1 F.hc' hn hm ne
  unfold LogType
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  unfold weight penalty keep
  by_cases e : (F.A.f.p:ℤ) ∣ (n:ℤ)-m
  · rw [if_pos e,if_neg (fun x => a ⟨e,x⟩),if_neg (fun x => b ⟨e,x⟩)]
    simp [e]
    omega
  by_cases v : (F.H.f.p:ℤ) ∣ (n:ℤ)-m
  · simp [e,v,show ¬(F.C.f.p:ℤ) ∣ (n:ℤ)-m from fun x => c ⟨v,x⟩]
  by_cases z : (F.C.f.p:ℤ) ∣ (n:ℤ)-m <;> simp [e,v,z]

lemma overwrite_inj (h : Large D) (hi : start ≤ i) {s t : F.Sample}
    (hn : n < N D i) (hm : m < N D i) (ne : n ≠ m)
    (e : Columns.delta (F.columns s n) (F.columns s m)=
        Columns.delta (F.columns t n) (F.columns t m))
    {u v : F.Shift × F.Noise} (eq : F.overwrite n m s u=F.overwrite n m t v) :
    s=t ∧ u=v := by
  simp only [overwrite,logShift,Prod.mk.injEq] at eq
  obtain ⟨⟨sh,upd⟩,ra,rb,rc⟩ := eq
  have aux (x : Idx D i) (hx : x ≠ idx D i n) : s.2 x=t.2 x := by
    have g := congrFun upd x
    rwa [Function.update_of_ne hx,Function.update_of_ne hx] at g
  have mm := aux (idx D i m) (idx_ne hm hn ne.symm)
  obtain ⟨a,b,c,d⟩ := recover h hi e mm
  have st : s.2=t.2 := by
    funext x
    by_cases hx : x = idx D i n
    · subst x; exact a
    exact aux x hx
  have uv := congrFun upd (idx D i n)
  simp only [Function.update_self] at uv
  exact ⟨Prod.ext (Prod.ext (recorded ra b) (Prod.ext (recorded rb c) (recorded rc d))) st,
    Prod.ext sh uv⟩

lemma fixed_cost (h : Large D) (hi : start ≤ i)
    (hn : n < N D i) (hm : m < N D i) (ne : n ≠ m)
    {P : F.Sample → Prop}
    (det : ∀ s t, P s → P t → Columns.delta (F.columns s n) (F.columns s m)=
        Columns.delta (F.columns t n) (F.columns t m)) :
    hits F.samples P * D^(57789*i) ≤ F.size * F.weight n m := by
  have v := hit_injection (P:=P) (F.overwrite n m)
    (fun _ _ a b _ _ e => overwrite_inj h hi hn hm ne (det _ _ a b) e)
  rw [Fintype.card_prod F.Sample] at v
  refine (Nat.mul_le_mul_left _ (F.free_size h hi)).trans (v.trans ?_)
  have eq : Fintype.card F.Sample = F.size := (card_univ).symm
  rw [eq]
  exact Nat.mul_le_mul_left _ (log_card h F hn hm ne)

end Frame

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

namespace Frame
variable {D i j : ℕ} {F : Frame D i} {s t : F.Sample} {x y : Mark} {n m : ℕ}

lemma dist_cost (h : Large D) (hi : start ≤ i)
    (hx : x.Valid (N D i)) (hy : y.Valid (N D i)) (ne : x.label ≠ y.label) (d : ℤ) :
    hits F.samples (fun s => distance F s x y=d) * D^(57789*i) ≤
      F.size * F.weight x.label y.label := by
  apply fixed_cost h hi hx.2 hy.2 ne
  intro s t a b
  exact dense_eq (x:=x) (y:=y) (z:=x) (w:=y) (s:=s) (r:=t) h (a.trans b.symm) rfl

abbrev TripleZ := ℤ × ℤ × ℤ
def endLen (F : Frame D i) := F.A.tail i + (F.H.tail i + F.C.tail i)
def above (F : Frame D i) (j : ℕ) :=
  (roof j+1-F.A.stop)+((roof j+1-F.H.stop)+(roof j+1-F.C.stop))

def backCols (F : Frame D i) (s : F.Sample) (n : ℕ) : Columns :=
  let f := (F.noise s n).2
  (f.1.val,f.2.1.val,f.2.2.val)
def tailDiff (F : Frame D i) (s : F.Sample) (n m : ℕ) : TripleZ :=
  Columns.delta (F.backCols s n) (F.backCols s m)

def retail (F : Frame D i) (n : ℕ) (s : F.Sample) (v : F.Back) : F.Sample :=
  (s.1, Function.update s.2 (idx D i n) ((F.noise s n).1,v))

lemma retail_inj (hn : n < N D i) (hm : m < N D i) (ne : n ≠ m)
    (e : F.tailDiff s n m=F.tailDiff t n m) {u v : F.Back}
    (eq : F.retail n s u=F.retail n t v) : s=t ∧ u=v := by
  simp only [retail,Prod.mk.injEq] at eq
  have aux (x : Idx D i) (hx : x ≠ idx D i n) : s.2 x=t.2 x := by
    have g := congrFun eq.2 x
    rwa [Function.update_of_ne hx,Function.update_of_ne hx] at g
  have mm : F.noise s m=F.noise t m := aux _ (idx_ne hm hn ne.symm)
  have a := congrFun eq.2 (idx D i n)
  simp only [Function.update_self,Prod.mk.injEq] at a
  unfold tailDiff backCols at e
  rw [mm] at e
  simp only [Columns.delta,Prod.mk.injEq] at e
  refine ⟨Prod.ext eq.1 ?_,a.2⟩
  funext z
  by_cases hz : z=idx D i n
  · subst z
    change F.noise s n=F.noise t n
    exact Prod.ext a.1 (Prod.ext (Fin.ext (by omega))
      (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  exact aux z hz

lemma tail_fixed (hn : n < N D i) (hm : m < N D i) (ne : n ≠ m) (v : TripleZ) :
    hits F.samples (fun s => F.tailDiff s n m=v) * D^F.endLen ≤ F.size := by
  have u := hit_injection (P:=fun s => F.tailDiff s n m=v) (F.retail n)
    (fun _ _ a b _ _ e => retail_inj hn hm ne (a.trans b.symm) e)
  rw [show Fintype.card F.Sample=F.size from (card_univ).symm] at u
  simp only [Back,Fintype.card_prod,Fintype.card_fin,←pow_add] at u
  exact u

def box (k : ℕ) : Finset ℤ := Icc (-(k:ℤ)) (k:ℤ)

lemma count_box {α : Type*} (S : Finset α) {P : α → Prop} {A R u v w : ℕ} (h : Large D)
    (f : α → TripleZ) (hf : ∀ s ∈ S, P s → (f s).1.natAbs ≤ D^u ∧
      (f s).2.1.natAbs ≤ D^v ∧ (f s).2.2.natAbs ≤ D^w)
    (bound : ∀ d, hits S (fun s => f s=d)*A ≤ R) :
    hits S P*A ≤ 27*D^(u+(v+w))*R := by
  let T := box (D^u) ×ˢ box (D^v) ×ˢ box (D^w)
  have t : T.card ≤ 27*D^(u+(v+w)) := by
    have c (i : ℕ) : (box (D^i)).card ≤ 3*D^i := by
      have := dpos h i
      rw [box,Int.card_Icc]
      omega
    unfold T
    rw [card_product,card_product]
    exact (Nat.mul_le_mul (c u) (Nat.mul_le_mul (c v) (c w))).trans_eq (by rw [pow_add,pow_add]; ring)
  have m : hits S P ≤ ∑ d ∈ T, hits S (fun s => f s=d) := by
    apply hits_bound
    intro s hs ps
    have := hf s hs ps
    refine ⟨f s,?_,rfl⟩
    simp only [T,box,mem_product,mem_Icc]
    omega
  apply (Nat.mul_le_mul_right A m).trans
  rw [sum_mul]
  exact (sum_bound (fun d _ => bound d)).trans (Nat.mul_le_mul_right _ t)

lemma tail_short (h : Large D) (hi : start ≤ i) (hx : x.Valid (N D i))
    (hy : y.Valid (N D i)) (ne : x.label ≠ y.label)
    (le : roof i ≤ roof j+1+622*i) :
    hits F.samples (fun s => (distance F s x y).natAbs ≤ X D j) * D^F.endLen ≤
      27*D^(F.above j)*F.size := by
  apply count_box _ h (fun s => F.tailDiff s x.label y.label)
  · intro s _ small
    obtain ⟨_,e,g,u⟩ := small_word h hi s hx hy ne small
    have a := fit h hi s x.label
    have b := fit h hi s y.label
    exact ⟨Pane.high_noise h a.ha b.ha (by have := F.A.spaces hi F.ha; omega) e,
      Pane.high_noise h a.hh b.hh (by have := F.H.spaces hi F.hh; omega) g,
      Pane.high_noise h a.hc b.hc (by have := F.C.spaces hi F.hc; omega) u⟩
  exact tail_fixed hx.2 hy.2 ne

def shrink3 (D i : ℕ) (t : TripleZ) : TripleZ :=
  (t.1/↑(D^floorRow i),t.2.1/↑(D^floorRow i),t.2.2/↑(D^floorRow i))

lemma dense_short (h : Large D) (hi : start ≤ i) (hx : x.Valid (N D i))
    (hy : y.Valid (N D i)) (ne : x.label ≠ y.label) (le : lo i ≤ top j) :
    hits F.samples (fun s => (distance F s x y).natAbs ≤ X D j) * D^(57789*i) ≤
      27*D^(3*(roof j+1-floorRow i))*(F.size * F.weight x.label y.label) := by
  let f := fun s => shrink3 D i (diffWord F s x y)
  have div (s : F.Sample) :
      (↑(D^floorRow i):ℤ) ∣ (diffWord F s x y).1 ∧
      (↑(D^floorRow i):ℤ) ∣ (diffWord F s x y).2.1 ∧
      (↑(D^floorRow i):ℤ) ∣ (diffWord F s x y).2.2 := by
    have a := fit h hi s x.label
    have b := fit h hi s y.label
    exact ⟨dvd_sub (Int.natCast_dvd_natCast.mpr a.ha.low) (Int.natCast_dvd_natCast.mpr b.ha.low),
      dvd_sub (Int.natCast_dvd_natCast.mpr a.hh.low) (Int.natCast_dvd_natCast.mpr b.hh.low),
      dvd_sub (Int.natCast_dvd_natCast.mpr a.hc.low) (Int.natCast_dvd_natCast.mpr b.hc.low)⟩
  have bd {d : ℤ} (dv : (↑(D^floorRow i):ℤ) ∣ d) (v : d.natAbs < D^(roof j+1)) :
      (d / ↑(D^floorRow i)).natAbs ≤ D^(roof j+1-floorRow i) := by
    apply Nat.le_of_mul_le_mul_left _ (dpos h (floorRow i))
    rw [←pow_add,Nat.add_sub_of_le (show floorRow i ≤ roof j+1 by unfold lo top at le; unfold floorRow roof; omega)]
    have eq := congrArg Int.natAbs (Int.mul_ediv_cancel' dv)
    rw [Int.natAbs_mul,Int.natAbs_natCast] at eq
    rw [eq]
    exact v.le
  generalize hR : roof j+1-floorRow i = r
  rw [show 3*r=r+(r+r) by omega,←hR]
  apply count_box _ h f
  · intro s _ small
    have u := (small_word h hi s hx hy ne small).2
    exact ⟨bd (div s).1 u.1,bd (div s).2.1 u.2.1,bd (div s).2.2 u.2.2⟩
  intro d
  apply fixed_cost h hi hx.2 hy.2 ne
  intro s t a b
  change diffWord F s x y=diffWord F t x y
  have eq := a.trans b.symm
  simp only [f,shrink3,Prod.mk.injEq] at eq
  have one {u v : ℤ} (p : (↑(D^floorRow i):ℤ) ∣ u) (q : (↑(D^floorRow i):ℤ) ∣ v)
      (e : u / ↑(D^floorRow i)=v / ↑(D^floorRow i)) : u=v := by
    exact (Int.mul_ediv_cancel' p).symm.trans ((congrArg _ e).trans (Int.mul_ediv_cancel' q))
  exact Prod.ext (one (div s).1 (div t).1 eq.1)
    (Prod.ext (one (div s).2.1 (div t).2.1 eq.2.1) (one (div s).2.2 (div t).2.2 eq.2.2))

end Frame

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! The finite label and pair spaces used for counting. -/

def marks (D i : ℕ) := ((Ico 1 (N D i)) ×ˢ (univ : Finset Bool)).image fun p => Mark.mk p.1 p.2
abbrev Pair := Mark × Mark
def pairs (D i : ℕ) : Finset Pair := ((marks D i) ×ˢ (marks D i)).filter fun p => p.1.label≠p.2.label
def Mark.kind (x : Mark) := (x.side,x.label%2)
def kinds := (univ : Finset Bool) ×ˢ range 2

variable {D i j p n m L K : ℕ} {x y z w : Mark} {u v : Pair}

lemma mem_marks : x ∈ marks D i ↔ x.Valid (N D i) := by
  rcases x with ⟨l,b⟩
  simp [marks,Mark.Valid,Nat.succ_le_iff]

lemma mark_count (D i : ℕ) : (marks D i).card ≤ 2*N D i := by
  apply card_image_le.trans
  rw [card_product,Nat.card_Ico,card_univ,Fintype.card_bool]
  omega

lemma mem_pairs : u ∈ pairs D i ↔
    u.1.Valid (N D i) ∧ u.2.Valid (N D i) ∧ u.1.label≠u.2.label := by
  simp only [pairs,mem_filter,mem_product,mem_marks,and_assoc]

lemma pair_count (D i : ℕ) : (pairs D i).card ≤ 4*(N D i)^2 := by
  apply (card_filter_le _ _).trans
  rw [card_product]
  exact (Nat.mul_le_mul (mark_count D i) (mark_count D i)).trans_eq (by ring)

lemma mem_kind (x : Mark) : x.kind ∈ kinds := by
  simp [kinds,Mark.kind,Nat.mod_lt _ (by decide : 0 < 2)]

lemma kind_count : kinds.card=4 := by simp [kinds]

lemma Mark.same_kind (hk : x.kind=y.kind) :
    (x.low-y.low=(x.label:ℤ)-y.label ∨ x.low-y.low=(y.label:ℤ)-x.label) ∧
    (x.label=y.label → x=y) := by
  rcases x with ⟨a,s⟩
  rcases y with ⟨b,t⟩
  simp only [kind,Prod.mk.injEq] at hk
  obtain ⟨rfl,h⟩ := hk
  cases s <;> simp [low,z,ori,h]
  omega

lemma Mark.kind_ext (hk : x.kind=y.kind) (e : x.low=y.low) : x=y := by
  obtain ⟨a,b⟩ := Mark.same_kind hk
  exact b (by omega)

lemma Mark.kind_dvd (hk : x.kind=y.kind) {p : ℕ} :
    ((p:ℤ) ∣ x.low-y.low) ↔ ((p:ℤ) ∣ (x.label:ℤ)-y.label) := by
  rcases (Mark.same_kind hk).1 with h|h
  · rw [h]
  · rw [h,← neg_sub (x.label:ℤ),dvd_neg]

lemma quotient_gap (hp : 0 < p) (he : n/p=m/p) :
    -(p:ℤ) < (n:ℤ)-m ∧ (n:ℤ)-m < p := by
  have a := Nat.mod_add_div n p
  have b := Nat.mod_add_div m p
  rw [he] at a
  have c := Nat.mod_lt n hp
  have d := Nat.mod_lt m hp
  omega

lemma quotient_ext (hp : 0 < p) (he : n/p=m/p) (hd : (p:ℤ) ∣ (n:ℤ)-m) : n=m := by
  have v := quotient_gap hp he
  have := dvd_small hd v.1 v.2
  omega

lemma quotient_lt (_hp : 0 < p) (hn : n < L) : n/p < L/p+1 :=
  Nat.lt_succ_of_le (Nat.div_le_div_right hn.le)

lemma quotient_pay (_hp : 0 < p) (L : ℕ) : (L/p+1)*p ≤ L+p := by
  have := Nat.div_mul_le_self L p
  rw [add_mul,one_mul]
  omega

lemma penalty_hits (hp : 0 < p) (D i n : ℕ) :
    hits (marks D i) (fun y => (p:ℤ) ∣ (n:ℤ)-y.label)*p ≤ 4*(N D i+p) := by
  have a : hits (marks D i) (fun y => (p:ℤ) ∣ (n:ℤ)-y.label) ≤
      (kinds ×ˢ range (N D i/p+1)).card := by
    apply hits_inj (fun y => (y.kind,y.label/p))
    · intro y hy _
      exact mem_product.mpr ⟨mem_kind y,mem_range.mpr (quotient_lt hp (mem_marks.mp hy).2)⟩
    intro y _ hd z _ hd' eq
    obtain ⟨e,q⟩ := Prod.mk.inj eq
    apply (Mark.same_kind e).2
    apply quotient_ext hp q
    rw [show (y.label:ℤ)-z.label = ((n:ℤ)-z.label)-(n-y.label) by omega]
    exact dvd_sub hd' hd
  rw [card_product,card_range,kind_count] at a
  exact (Nat.mul_le_mul_right p a).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (quotient_pay hp _))

lemma sum_ite_hits {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] (k : ℕ) :
    ∑ x ∈ S, (if p x then k else 0) = hits S p * k := by
  rw [hits_sum,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : p x <;> simp [e]

lemma sum_penalty (hp : 0 < p) (hle : p ≤ N D i) :
    (∑ u ∈ pairs D i, penalty p u.1.label u.2.label) ≤ 16*(N D i)^2 := by
  unfold pairs
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega))
  rw [sum_product]
  have f (x : Mark) : (∑ y ∈ marks D i, penalty p x.label y.label) ≤ 8*N D i := by
    unfold penalty
    rw [sum_ite_hits]
    exact (penalty_hits hp D i x.label).trans (by omega)
  exact (sum_bound (fun x _ => f x)).trans
    ((Nat.mul_le_mul_right _ (mark_count D i)).trans_eq (by ring))

lemma weight_sum (h : Large D) (F : Frame D i) :
    (∑ u ∈ pairs D i, F.weight u.1.label u.2.label) ≤ 52*(N D i)^2 := by
  have bound {P : Pane D} (le : LongEnough i P.f.u) : P.f.p ≤ N D i :=
    (pane_up h le).trans (dmono h (by omega))
  have a := sum_penalty F.A.f.hp (bound F.ha)
  have b := sum_penalty F.H.f.hp (bound F.hh)
  have c := sum_penalty F.C.f.hp (bound F.hc)
  have d := pair_count D i
  simp only [Frame.weight,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  omega

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Arithmetic of a potential collision. The older word may already be fixed. -/

abbrev Quad := Pair × Pair
def grid (D i j : ℕ) : Finset Quad := pairs D i ×ˢ pairs D j

def collide (F : Frame D i) (s : F.Sample) (G : Frame D j) (t : G.Sample) (q : Quad) :=
  distance F s q.1.1 q.1.2=distance G t q.2.1 q.2.2

def possible (F : Frame D i) (G : Frame D j) (t : G.Sample) (q : Quad) :=
  ∃ s : F.Sample, collide F s G t q

variable {D i j p : ℕ} {F : Frame D i} {G : Frame D j} {t : G.Sample}
  {x y u z w v : Mark}

lemma potential_mod (h : Large D) (hi : start ≤ i) (hj : start ≤ j) (ji : j < i)
    (e : possible F G t ((x,y),(z,w))) :
    x.low-y.low ≡ z.low-w.low [ZMOD ((B D^(lo j):ℕ):ℤ)] := by
  obtain ⟨s,a⟩ := e
  change distance F s x y=distance G t z w at a
  have b := low_mod h hi s x y
  have p : ((B D^(lo j):ℕ):ℤ) ∣ ((B D^(lo i):ℕ):ℤ) :=
    Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ (by unfold lo; omega))
  rw [a] at b
  exact (b.of_dvd p).trans (low_mod h hj t z w).symm

lemma possible_count (h : Large D) (hi : start ≤ i) (F : Frame D i) (t : G.Sample) :
    hits (grid D i j) (possible F G t) ≤ 32*N D i * (N D j)^2 := by
  let T := (marks D i ×ˢ kinds) ×ˢ pairs D j
  have bd : hits (grid D i j) (possible F G t) ≤ T.card := by
    apply hits_inj (fun q => ((q.1.1,q.1.2.kind),q.2))
    · intro q hq _
      obtain ⟨a,b⟩ := mem_product.mp hq
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_marks.mpr (mem_pairs.mp a).1,mem_kind _⟩,b⟩
    rintro ⟨⟨x,y⟩,a⟩ ha ⟨s,e⟩ ⟨⟨u,v⟩,b⟩ hb ⟨r,f⟩ eq
    obtain ⟨⟨rfl,k⟩,rfl⟩ := (show (x=u ∧ y.kind=v.kind) ∧ a=b by simpa only [Prod.mk.injEq] using eq)
    obtain ⟨hx,hy,_⟩ := mem_pairs.mp (mem_product.mp ha).1
    obtain ⟨hu,hv,_⟩ := mem_pairs.mp (mem_product.mp hb).1
    have l := low_unique h hi hx hy hu hv (e.trans f.symm)
    have := Mark.kind_ext k (by change x.low-y.low=x.low-v.low at l; omega)
    subst v
    rfl
  apply bd.trans
  unfold T
  rw [card_product,card_product,kind_count]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ (mark_count D i)) (pair_count D j)).trans_eq (by ring)

lemma matched_window (h : Large D) (hi : start ≤ i) (hj : start ≤ j) (ji : j < i)
    (hw : w.Valid (N D j)) (hv : v.Valid (N D j))
    (a : possible F G t ((x,y),(z,w))) (b : possible F G t ((x,u),(z,v)))
    (ky : y.kind=u.kind) (bucket : y.label/D^(lo j)=u.label/D^(lo j)) :
    y.low-u.low=w.low-v.low := by
  have hx := potential_mod h hi hj ji a
  have hy := potential_mod h hi hj ji b
  have m := hy.sub hx
  rw [show x.low-u.low-(x.low-y.low)=y.low-u.low by omega,
    show z.low-v.low-(z.low-w.low)=w.low-v.low by omega] at m
  have r := quotient_gap (dpos h _) bucket
  have q := (Mark.same_kind ky).1
  have l := Mark.low_bd hw
  have l' := Mark.low_bd hv
  have s := room_lo h hj
  have s' : 100000 * D^(lo j) < B D^(lo j) := by
    have hg : 4 ≤ lo j := by unfold start at hj; unfold lo; omega
    unfold B
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide : 100000 < 128^4)
      (Nat.pow_le_pow_right (by decide) hg)) (dpos h _)
  exact small_congr m (by omega) (by omega)

def buckets (D i j p : ℕ) :=
  ((marks D i ×ˢ marks D j) ×ˢ (kinds ×ˢ kinds)) ×ˢ
    (range (N D i/D^(lo j)+1) ×ˢ range (N D j/p+1))

def bucketKey (D j p : ℕ) (q : Quad) :=
  (((q.1.1,q.2.1),(q.1.2.kind,q.2.2.kind)),(q.1.2.label/D^(lo j),q.2.2.label/p))

def singular (F : Frame D i) (G : Frame D j) (t : G.Sample) (p : ℕ) (q : Quad) :=
  possible F G t q ∧ (p:ℤ) ∣ (q.1.1.label:ℤ)-q.1.2.label

lemma bucket_inj (h : Large D) (hi : start ≤ i) (hj : start ≤ j) (ji : j < i)
    (hp : 0 < p) (F : Frame D i) (t : G.Sample) :
    hits (grid D i j) (singular F G t p) ≤ (buckets D i j p).card := by
  apply hits_inj (bucketKey D j p)
  · intro q hq _
    obtain ⟨u,v⟩ := mem_product.mp hq
    obtain ⟨x,y,_⟩ := mem_pairs.mp u
    obtain ⟨z,w,_⟩ := mem_pairs.mp v
    refine mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_marks.mpr x,mem_marks.mpr z⟩,
      mem_product.mpr ⟨mem_kind _,mem_kind _⟩⟩,mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩⟩
    · exact quotient_lt (dpos h _) y.2
    · exact quotient_lt hp w.2
  rintro ⟨⟨x,y⟩,z,w⟩ ha ⟨a,da⟩ ⟨⟨x',u⟩,z',v⟩ hb ⟨b,db⟩ eq
  simp only [bucketKey,Prod.mk.injEq] at eq
  obtain ⟨⟨⟨rfl,rfl⟩,ky,kw⟩,qy,qw⟩ := eq
  have hw := (mem_pairs.mp (mem_product.mp ha).2).2.1
  have hv := (mem_pairs.mp (mem_product.mp hb).2).2.1
  have m := matched_window h hi hj ji hw hv a b ky qy
  have d : (p:ℤ) ∣ (y.label:ℤ)-u.label := by
    rw [show (y.label:ℤ)-u.label = ((x.label:ℤ)-u.label)-(x.label-y.label) by omega]
    exact dvd_sub db da
  have d' := (Mark.kind_dvd ky).mpr d
  rw [m] at d'
  have eqw := (Mark.same_kind kw).2 (quotient_ext hp qw ((Mark.kind_dvd kw).mp d'))
  change y.low-u.low=w.low-v.low at m
  subst v
  have equ := Mark.kind_ext ky (by omega)
  subst u
  rfl

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Quantitative cost for two distant levels. -/

variable {D i j p : ℕ} {F : Frame D i} {G : Frame D j} {t : G.Sample}

lemma buckets_count (h : Large D) (far : ¬Near i j)
    (hp : 0 < p) (size : p ≤ D^(17150*i)) :
    (buckets D i j p).card*p ≤ 256*D^(87394*i) := by
  let a := 30000*i-lo j
  let b := max (30000*j) (17150*i)
  have hpos := dpos h a
  have u : N D i/D^(lo j)+1 ≤ 2*D^a := by
    have v : N D i < (D^a+1)*D^(lo j) := by
      rw [Nat.add_mul,one_mul,←pow_add]
      have := show N D i ≤ D^(a+lo j) from dmono h (by unfold a; omega)
      have := dpos h (lo j)
      omega
    have := (Nat.div_lt_iff_lt_mul (dpos h _)).mpr v
    omega
  have v : (N D j/p+1)*p ≤ 2*D^b := by
    have l : N D j ≤ D^b := dmono h (le_max_left _ _)
    have r := size.trans (dmono h (le_max_right (30000*j) _))
    unfold b at *
    have := quotient_pay hp (N D j)
    omega
  have e : 30000*i+(30000*j+a+b) ≤ 87394*i := by
    unfold Near at far
    unfold b a lo
    omega
  unfold buckets
  simp only [card_product,card_range,kind_count]
  rw [mul_assoc, mul_assoc (N D i/D^(lo j)+1)]
  calc
    _ ≤ ((2*N D i*(2*N D j))*(4*4))*((2*D^a)*(2*D^b)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (mark_count D i) (mark_count D j)))
        (Nat.mul_le_mul u v)
    _ = 256*D^(30000*i+(30000*j+a+b)) := by simp only [N,pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (dmono h e)

def candidates (F : Frame D i) (G : Frame D j) (t : G.Sample) :=
  (grid D i j).filter (possible F G t)

lemma candidate_count (h : Large D) (hi : start ≤ i) (far : ¬Near i j)
    (F : Frame D i) (t : G.Sample) :
    (candidates F G t).card ≤ 32*D^(87394*i) := by
  change hits (grid D i j) (possible F G t) ≤ _
  apply (possible_count h hi F t).trans
  unfold N
  rw [mul_assoc,←pow_mul,←pow_add]
  exact Nat.mul_le_mul_left _ (dmono h (by unfold Near at far; omega))

lemma singular_sum (h : Large D) (hi : start ≤ i) (hj : start ≤ j) (ji : j < i)
    (far : ¬Near i j) (hp : 0 < p) (size : p ≤ D^(17150*i)) (F : Frame D i) (t : G.Sample) :
    (∑ q ∈ candidates F G t, penalty p q.1.1.label q.1.2.label) ≤ 256*D^(87394*i) := by
  unfold penalty candidates
  rw [sum_ite_hits,hits_filter]
  exact (Nat.mul_le_mul_right _ (bucket_inj h hi hj ji hp F t)).trans (buckets_count h far hp size)

lemma weights_far (h : Large D) (hi : start ≤ i) (hj : start ≤ j) (ji : j < i)
    (far : ¬Near i j) (F : Frame D i) (t : G.Sample) :
    (∑ q ∈ candidates F G t, F.weight q.1.1.label q.1.2.label) ≤ 800*D^(87394*i) := by
  have a := singular_sum h hi hj ji far F.A.f.hp (pane_up h F.ha) F t
  have b := singular_sum h hi hj ji far F.H.f.hp (pane_up h F.hh) F t
  have c := singular_sum h hi hj ji far F.C.f.hp (pane_up h F.hc) F t
  have d := candidate_count h hi far F t
  simp only [Frame.weight,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  omega

def conflictCount (F : Frame D i) (s : F.Sample) (G : Frame D j) (t : G.Sample) :=
  hits (grid D i j) (collide F s G t)

lemma far_sum (h : Large D) (hi : start ≤ i) (hj : start ≤ j) (ji : j < i)
    (far : ¬Near i j) (F : Frame D i) (t : G.Sample) :
    (∑ s ∈ F.samples, conflictCount F s G t) ≤ F.size*(800*D^(29605*i)) := by
  have he : ∀ s, conflictCount F s G t = hits (candidates F G t) (collide F s G t) := by
    intro s
    unfold candidates conflictCount
    rw [hits_filter]
    unfold hits
    congr 1
    ext q
    simp only [mem_filter]
    exact ⟨fun ⟨a,b⟩ => ⟨a,⟨s,b⟩,b⟩,fun ⟨a,_,b⟩ => ⟨a,b⟩⟩
  simp only [he]
  rw [hits_swap F.samples (candidates F G t) (fun s q => collide F s G t q)]
  apply Nat.le_of_mul_le_mul_right _ (dpos h (57789*i))
  rw [sum_mul]
  calc
    _ ≤ ∑ q ∈ candidates F G t, F.size * F.weight q.1.1.label q.1.2.label := by
      apply sum_le_sum
      intro q hq
      obtain ⟨a,b,c⟩ := mem_pairs.mp (mem_product.mp (mem_filter.mp hq).1).1
      exact Frame.dist_cost (F:=F) h hi a b c (distance G t q.2.1 q.2.2)
    _ = F.size * ∑ q ∈ candidates F G t, F.weight q.1.1.label q.1.2.label := (mul_sum _ _ _).symm
    _ ≤ F.size*(800*D^(87394*i)) := Nat.mul_le_mul_left _ (weights_far h hi hj ji far F t)
    _ = _ := by rw [mul_assoc F.size, mul_assoc (800:ℕ),←pow_add,show 29605*i+57789*i=87394*i by omega]

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Count future raw differences that could interfere with a repair. -/

def shortPair (F : Frame D i) (s : F.Sample) (j : ℕ) (u : Pair) :=
  (distance F s u.1 u.2).natAbs ≤ X D j

def shortCount (F : Frame D i) (s : F.Sample) (j : ℕ) := hits (pairs D i) (shortPair F s j)

variable {D i j : ℕ} {F : Frame D i}

lemma short_empty (h : Large D) (hi : start ≤ i) (le : top j < lo i) (s : F.Sample) :
    shortCount F s j=0 := by
  apply hits_zero
  intro u hu e
  obtain ⟨a,b,c⟩ := mem_pairs.mp hu
  exact le.not_ge (small_word h hi s a b c e).1

lemma tail_sum (h : Large D) (hi : start ≤ i) (ji : j < i) (le : roof i ≤ roof j+1+622*i) :
    (∑ s ∈ F.samples, shortCount F s j) ≤ F.size*(1404*D^((60000*j-4*(i-j)))) := by
  unfold shortCount
  rw [hits_swap F.samples (pairs D i) (shortPair F · j)]
  apply Nat.le_of_mul_le_mul_right _ (dpos h F.endLen)
  rw [sum_mul]
  have a := F.A.spaces hi F.ha
  have b := F.H.spaces hi F.hh
  have c := F.C.spaces hi F.hc
  have bd : 60000*i+(F.above j) ≤ (60000*j-4*(i-j))+F.endLen := by
    unfold Frame.above Frame.endLen Pane.tail roof at *
    omega
  calc
    _ ≤ (pairs D i).card * (27*D^(F.above j)*F.size) := by
      apply sum_bound
      intro u hu
      obtain ⟨a,b,c⟩ := mem_pairs.mp hu
      exact Frame.tail_short h hi a b c le
    _ ≤ 4*(N D i)^2 * (27*D^(F.above j)*F.size) :=
      Nat.mul_le_mul_right _ (pair_count D i)
    _ = 108*F.size*D^(60000*i+(F.above j)) := by
      rw [pow_add, show 60000*i=30000*i*2 by omega,pow_mul]
      unfold N
      ring
    _ ≤ 1404*F.size*D^((60000*j-4*(i-j))+F.endLen) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (dmono h bd)
    _ = _ := by rw [pow_add]; ring

lemma full_sum (h : Large D) (hi : start ≤ i)
    (lole : lo i ≤ top j) (le : roof j+1+622*i < roof i) :
    (∑ s ∈ F.samples, shortCount F s j) ≤ F.size*(1404*D^((60000*j-4*(i-j)))) := by
  unfold shortCount
  rw [hits_swap F.samples (pairs D i) (shortPair F · j)]
  apply Nat.le_of_mul_le_mul_right _ (dpos h (57789*i))
  rw [sum_mul]
  have bd : 60000*i+(3*(roof j+1-floorRow i)) ≤ (60000*j-4*(i-j))+57789*i := by
    unfold top lo roof floorRow at *
    omega
  calc
    _ ≤ ∑ u ∈ pairs D i, 27*D^(3*(roof j+1-floorRow i))*(F.size * F.weight u.1.label u.2.label) := by
      apply sum_le_sum
      intro u hu
      obtain ⟨a,b,c⟩ := mem_pairs.mp hu
      exact Frame.dense_short h hi a b c lole
    _ = 27*D^(3*(roof j+1-floorRow i))*(F.size * ∑ u ∈ pairs D i, F.weight u.1.label u.2.label) := by
      rw [mul_sum,mul_sum]
    _ ≤ 27*D^(3*(roof j+1-floorRow i))*(F.size * (52*(N D i)^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (weight_sum h F))
    _ = 1404*F.size*D^(60000*i+(3*(roof j+1-floorRow i))) := by
      rw [pow_add, show 60000*i=30000*i*2 by omega,pow_mul]
      unfold N
      ring
    _ ≤ 1404*F.size*D^((60000*j-4*(i-j))+57789*i) := Nat.mul_le_mul_left _ (dmono h bd)
    _ = _ := by rw [pow_add]; ring

lemma short_sum (h : Large D) (hi : start ≤ i) (ji : j < i) (F : Frame D i) :
    (∑ s ∈ F.samples, shortCount F s j) ≤ F.size*(1404*D^((60000*j-4*(i-j)))) := by
  by_cases e : lo i ≤ top j
  · by_cases a : roof i ≤ roof j+1+622*i
    · exact tail_sum h hi ji a
    · exact full_sum h hi e (lt_of_not_ge a)
  · simp [short_empty h hi (lt_of_not_ge e)]

end PerfectRulers
end


noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Select the whole infinite family before doing any repairs. -/

variable {D i j : ℕ} {F : Frame D i} {G : Frame D j}

lemma geom (h : Large D) (k : ℕ) : 2*(∑ t ∈ range k, D^t) < D^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ]
    have : 3*D^k ≤ D^k*D := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (by have := h.ge; omega)
    omega

lemma sum_exponents {α : Type*} (h : Large D) {k : ℕ} (I : Finset α) (u : α → ℕ)
    (le : ∀ a ∈ I, u a < k) (inj : ∀ a ∈ I, ∀ b ∈ I, u a=u b → a=b) :
    2*(∑ a ∈ I, D^(u a)) < D^k := by
  have p : I.image u ⊆ range k := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (le _ ha)
  have b := sum_le_sum_of_subset_of_nonneg (f:=fun t => D^t) p (by intros; omega)
  rw [sum_image (show Set.InjOn u I from inj)] at b
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ b) (geom h _)

lemma avoid_many {α β : Type*} {S : Finset α} {I : Finset β} (h : Large D)
    (hs : 0 < S.card) (u : β → ℕ) (le : ∀ a ∈ I, u a < i)
    (inj : ∀ a ∈ I, ∀ b ∈ I, u a=u b → a=b)
    (P Q : β → α → Prop)
    (p : ∀ j ∈ I, hits S (P j)*D^(i-u j) ≤ S.card)
    (q : ∀ j ∈ I, hits S (Q j)*D^(i-u j) ≤ S.card) :
    ∃ s ∈ S, ∀ j ∈ I, ¬P j s ∧ ¬Q j s := by
  by_contra! no
  have v : hits S (fun _ => True) ≤ ∑ j ∈ I, hits S (fun s => P j s ∨ Q j s) := by
    apply hits_bound
    intro s h' _
    obtain ⟨j,hj,e⟩ := no s h'
    exact ⟨j,hj,or_iff_not_imp_left.mpr e⟩
  have e : hits S (fun _ => True)=S.card := by simp [hits]
  rw [e] at v
  apply (Nat.mul_lt_mul_of_pos_left (sum_exponents h I u le inj) hs).not_ge
  apply (Nat.mul_le_mul_right _ v).trans
  rw [sum_mul,←mul_assoc,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [show i=(i-u j)+u j from (Nat.sub_add_cancel (le _ hj).le).symm,pow_add,←mul_assoc]
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul_right _ (hits_or S (P j) (Q j))).trans
  rw [add_mul,mul_two]
  exact Nat.add_le_add (p j hj) (q j hj)

lemma short_risk (h : Large D) (hi : start ≤ i) (_hj : start ≤ j) (ji : j < i) (F : Frame D i) :
    hits F.samples (fun s => D^(60000*j-(i-j)) < shortCount F s j) * D^(i-j) ≤ F.size := by
  by_cases le : i ≤ 3*j
  · apply bad_fraction _ (dpos h _)
    apply (Nat.mul_le_mul_right _ (short_sum h hi ji F)).trans
    rw [mul_assoc,mul_assoc (1404:ℕ),←pow_add]
    exact Nat.mul_le_mul_left _ (absorb h (by decide) (by omega))
  have a : top j < lo i := by unfold top lo; omega
  rw [hits_zero (S:=F.samples) (P:=fun s => D^(60000*j-(i-j)) < shortCount F s j)
    (fun s _ => by rw [short_empty h hi a]; omega)]
  simp

lemma far_risk (h : Large D) (hi : start ≤ i) (hj : start ≤ j) (ji : j < i)
    (F : Frame D i) (t : G.Sample) :
    hits F.samples (fun s => ¬ Near i j ∧ D^(29606*i) < conflictCount F s G t) *
      D^(i-j) ≤ F.size := by
  by_cases near : Near i j
  · rw [hits_zero (S:=F.samples)
      (P:=fun s => ¬Near i j ∧ D^(29606*i) < conflictCount F s G t) (fun _ _ e => e.1 near)]
    simp
  apply le_trans (Nat.mul_le_mul_right _ (hits_mono (Q:=fun s => D^(29606*i) < conflictCount F s G t)
    (fun _ _ a => a.2)))
  apply bad_fraction _ (dpos h _)
  apply (Nat.mul_le_mul_right _ (far_sum h hi hj ji near F t)).trans
  rw [mul_assoc,mul_assoc (800:ℕ),←pow_add]
  exact Nat.mul_le_mul_left _ (absorb h (by decide) (by unfold start at hj; omega))

namespace Calendar

variable (c : Calendar D)

abbrev Draw (i : ℕ) := ∀ hi : start ≤ i, (c.frame i hi).Sample
abbrev History (i : ℕ) := ∀ j, j < i → c.Draw j

def Ready (i : ℕ) (hi : start ≤ i) (past : c.History i) (s : (c.frame i hi).Sample) :=
  ∀ j (hj : start ≤ j) (ji : j < i),
    shortCount (c.frame i hi) s j ≤ D^(60000*j-(i-j)) ∧
    (¬Near i j → conflictCount (c.frame i hi) s (c.frame j hj) (past j ji hj) ≤ D^(29606*i))

lemma choose_one (h : Large D) (i : ℕ) (hi : start ≤ i) (past : c.History i) :
    ∃ s, c.Ready i hi past s := by
  let J := Ico start i
  let F := c.frame i hi
  let P := fun (j : ↥J) (s : F.Sample) => D^(60000*j.val-(i-j.val)) < shortCount F s j
  let Q := fun (j : ↥J) (s : F.Sample) => ¬Near i j ∧ D^(29606*i) <
    conflictCount F s (c.frame j (mem_Ico.mp j.property).1)
      (past j (mem_Ico.mp j.property).2 (mem_Ico.mp j.property).1)
  obtain ⟨s,_,hs⟩ := avoid_many (I:=J.attach) (i:=i) h (F.size_pos h) Subtype.val
    (fun j _ => (mem_Ico.mp j.property).2) (fun _ _ _ _ e => Subtype.ext e) P Q
    (fun j _ => short_risk h hi (mem_Ico.mp j.property).1 (mem_Ico.mp j.property).2 _)
    (fun j _ => far_risk h hi (mem_Ico.mp j.property).1 (mem_Ico.mp j.property).2 _ _)
  refine ⟨s,?_⟩
  intro j hj ji
  obtain ⟨b,d⟩ := hs ⟨j,mem_Ico.mpr ⟨hj,ji⟩⟩ (mem_attach _ _)
  exact ⟨le_of_not_gt b,fun e => le_of_not_gt fun g => d ⟨e,g⟩⟩

def run (h : Large D) : ∀ i, c.Draw i :=
  Nat.strongRec (motive:=c.Draw) fun i past hi => (c.choose_one h i hi past).choose

lemma run_ready (h : Large D) (i : ℕ) (hi : start ≤ i) :
    c.Ready i hi (fun j _ => c.run h j) (c.run h i hi) := by
  have e : c.run h i hi = (c.choose_one h i hi (fun j _ => c.run h j)).choose := by
    unfold run
    rw [Nat.strongRec_eq]
  rw [e]
  exact (c.choose_one h i hi _).choose_spec

end Calendar

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Interface between the arithmetic choice of rows and the ruler construction. -/

def Target (D i n : ℕ) := 0 < n ∧ n < N D i ∧ (i < start+3 ∨ N D (i-3) ≤ n)

structure Supply (D : ℕ) where
  site : ℕ → Mark → ℤ
  bad : ℕ → Finset ℕ
  reserve : ℕ → Finset ℤ
  few : ∀ i, start ≤ i → (bad i).card ≤ D^(29693*i)
  room : ∀ i, start ≤ i → (reserve i).card ≤ D^(60000*i)
  partner : ∀ i, start ≤ i → ∀ n, site i ⟨n,true⟩=site i ⟨n,false⟩+↑n
  zone : ∀ i, start ≤ i → ∀ x : Mark, Target D i x.label →
    (X D i:ℤ) ≤ 5*site i x ∧ 3*site i x ≤ X D i
  large : ∀ i, start ≤ i → ∀ x y : Mark, Target D i x.label → Target D i y.label →
    x.label≠y.label → N D i < (site i x-site i y).natAbs
  guard : ∀ i, start ≤ i → ∀ x y : Mark, Target D i x.label → Target D i y.label →
    x.label≠y.label → ∀ k, ¬ (B D^k ≤ 8*(site i x-site i y).natAbs ∧
      4*(site i x-site i y).natAbs ≤ 3*(B D^k))
  unique : ∀ i, start ≤ i → ∀ x y z w : Mark,
    Target D i x.label → Target D i y.label → Target D i z.label → Target D i w.label →
    x.label∉bad i → y.label∉bad i → z.label∉bad i → w.label∉bad i →
    x.label≠y.label → site i x-site i y=site i z-site i w → x=z ∧ y=w
  separate : ∀ i j, start ≤ j → j < i → ∀ x y z w : Mark,
    Target D i x.label → Target D i y.label → Target D j z.label → Target D j w.label →
    x.label∉bad i → y.label∉bad i → z.label∉bad j → w.label∉bad j →
    x.label≠y.label → z.label≠w.label → OrderedIfAligned x y z w →
    site i x-site i y≠site j z-site j w
  shelter : ∀ i j, start ≤ j → j < i → ∀ x y : Mark,
    Target D i x.label → Target D i y.label → x.label≠y.label →
    (site i x-site i y).natAbs ≤ X D j → site i x-site i y ∈ reserve j

variable {D i j n m : ℕ} {F : Frame D i} {P : Pane D}

lemma Target.valid {x : Mark} (h : Target D i x.label) : x.Valid (N D i) := ⟨h.1,h.2.1⟩

lemma Target.earlier (h : Large D) (hj : start ≤ j) (ji : j+3 ≤ i)
    (hn : Target D i n) (hm : Target D j m) : m < n := by
  have v : N D j ≤ N D (i-3) := N_mono h (by omega)
  exact hm.2.1.trans_le (v.trans (hn.2.2.resolve_left (by omega)))

lemma small_exclusion {Q : Pane D} (h : Large D) (hh : i ≤ P.f.u) (gg : i ≤ Q.f.u) :
    hits (range (N D i)) (fun n => ¬ Frame.passes P Q n) ≤ 2*D^(29692*i)+1 := by
  let M := 2*D^(29692*i)+1
  have hl : N D i ≤ D^(29692*i)*(P.f.q*Q.f.q) := by
    have e := Nat.mul_le_mul P.idsize Q.idsize
    apply le_trans _ (Nat.mul_le_mul_left _ e)
    rw [←pow_add,←pow_add]
    exact dmono h (by omega)
  have e : hits (range (N D i)) (fun n => ¬ Frame.passes P Q n) ≤ (range M).card := by
    apply hits_inj (fun n => (2*n)/(P.f.q*Q.f.q))
    · intro n hn _
      have a := mem_range.mp hn
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos P.f.hq Q.f.hq)]
      unfold M
      rw [add_mul,one_mul,mul_assoc]
      omega
    intro a _ ha b _ hb eq
    have d : ∀ n, ¬Frame.passes P Q n → (P.f.q*Q.f.q) ∣ 2*n := by
      intro m hm
      have u : ((P.f.q*Q.f.q):ℤ) ∣ 2*(m:ℤ) := not_not.mp hm
      exact_mod_cast u
    have e1 := Nat.div_mul_cancel (d a ha)
    have e2 := Nat.div_mul_cancel (d b hb)
    rw [eq] at e1
    omega
  rwa [card_range] at e

lemma not_ok_count (h : Large D) (F : Frame D i) :
    hits (range (N D i)) (fun n => ¬ F.ok n) ≤ 6*D^(29692*i)+3 := by
  let S := range (N D i)
  have e : hits S (fun n => ¬F.ok n) ≤ hits S (fun n => ¬Frame.passes F.A F.H n ∨ ¬Frame.passes F.A F.C n ∨ ¬Frame.passes F.H F.C n) :=
    hits_mono fun n _ l => by unfold Frame.ok at l; tauto
  have v := hits_or S (fun n => ¬Frame.passes F.A F.H n) (fun n => ¬Frame.passes F.A F.C n ∨ ¬Frame.passes F.H F.C n)
  have w := hits_or S (fun n => ¬Frame.passes F.A F.C n) (fun n => ¬Frame.passes F.H F.C n)
  have a := small_exclusion h F.ha.1 F.hh.1
  have b := small_exclusion h F.ha.1 F.hc.1
  have c := small_exclusion h F.hh.1 F.hc.1
  unfold S at *
  omega

namespace Calendar
variable (c : Calendar D) (h : Large D)

def point (i : ℕ) (x : Mark) : ℤ :=
  if hi : start ≤ i then pos (c.frame i hi) (c.run h i hi) x else 0

lemma point_eq (hi : start ≤ i) (x : Mark) : c.point h i x=pos (c.frame i hi) (c.run h i hi) x :=
  dif_pos hi

def wrong (i : ℕ) : Finset ℕ :=
  if hi : start ≤ i then (range (N D i)).filter (fun n => ¬(c.frame i hi).ok n) else ∅

def erased (i j : ℕ) : Finset ℕ :=
  if hi : start ≤ i then if hj : start ≤ j then if Near i j then ∅ else
    ((grid D i j).filter (collide (c.frame i hi) (c.run h i hi)
      (c.frame j hj) (c.run h j hj))).image (fun q => q.1.1.label)
  else ∅ else ∅

def bad (i : ℕ) := c.wrong i ∪ (range i).biUnion (c.erased h i)

lemma erased_bound (hi : start ≤ i) (ji : j < i) : (c.erased h i j).card ≤ D^(29606*i) := by
  unfold erased
  rw [dif_pos hi]
  split
  · rename_i hj
    split
    · simp
    · rename_i far
      exact card_image_le.trans ((c.run_ready h i hi j hj ji).2 far)
  · simp

lemma few (hi : start ≤ i) : (c.bad h i).card ≤ D^(29693*i) := by
  apply (card_union_le _ _).trans
  have u : ((range i).biUnion (c.erased h i)).card ≤ i * D^(29606*i) := by
    apply card_biUnion_le.trans
    exact (sum_bound (fun j hj => c.erased_bound h hi (mem_range.mp hj))).trans_eq (by rw [card_range])
  have w : (c.wrong i).card ≤ 6*D^(29692*i)+3 := by
    rw [wrong,dif_pos hi]
    have wc := not_ok_count h (c.frame i hi)
    unfold hits at wc
    convert wc using 2
    congr 1
  have cap : i * D^(29606*i) ≤ D^(29692*i) := by
    have := index_small h i
    apply (Nat.mul_le_mul_right _ (show i ≤ D^i by omega)).trans
    rw [←pow_add]
    exact dmono h (by omega)
  unfold start at hi
  have := absorb (m:=29692*i) (n:=29693*i) (a:=10) h (by decide) (by omega)
  have := dpos h (29692*i)
  omega

lemma keep_ok (hi : start ≤ i) (n : ℕ) (hn : n < N D i)
    (keep : n ∉ c.bad h i) : (c.frame i hi).ok n := by
  by_contra e
  apply keep
  apply mem_union_left
  rw [wrong,dif_pos hi]
  exact mem_filter.mpr ⟨mem_range.mpr hn,e⟩

end Calendar

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

namespace Calendar

variable {D i j : ℕ} (c : Calendar D) (h : Large D)

def shortSet (j i : ℕ) : Finset ℤ :=
  if hi : start ≤ i then
    ((pairs D i).filter (shortPair (c.frame i hi) (c.run h i hi) j)).image
      (fun u => distance (c.frame i hi) (c.run h i hi) u.1 u.2)
  else ∅

def reserve (j : ℕ) := (Ioc j (3*j)).biUnion (c.shortSet h j)

lemma reserve_small (hj : start ≤ j) : (c.reserve h j).card ≤ D^(60000*j) := by
  apply card_biUnion_le.trans
  have d (i : ℕ) (e : i ∈ Ioc j (3*j)) : (c.shortSet h j i).card ≤ D^(60000*j-(i-j)) := by
    have ji := (mem_Ioc.mp e).1
    have hi := hj.trans ji.le
    rw [shortSet,dif_pos hi]
    exact card_image_le.trans (c.run_ready h i hi j hj ji).1
  apply (sum_le_sum d).trans
  have v := sum_exponents h (k:=60000*j) (Ioc j (3*j)) (fun i => 60000*j-(i-j))
    (by intro i hi; have := mem_Ioc.mp hi; omega)
    (by intro i hi k hk eq; have := mem_Ioc.mp hi; have := mem_Ioc.mp hk; omega)
  omega

lemma earlier_safe (hj : start ≤ j) (ji : j < i) (x y : Mark)
    (hx : Target D i x.label) (hy : Target D i y.label) (ne : x.label≠y.label)
    (sm : (c.point h i x-c.point h i y).natAbs ≤ X D j) :
    c.point h i x-c.point h i y ∈ c.reserve h j := by
  have hi := hj.trans ji.le
  rw [point_eq c h hi x,point_eq c h hi y] at sm ⊢
  have hsm : shortPair (c.frame i hi) (c.run h i hi) j (x,y) := sm
  have l := (small_word (k:=j) h hi (c.run h i hi) hx.valid hy.valid ne sm).1
  have ub : i ≤ 3*j := by unfold lo top at l; omega
  apply mem_biUnion.mpr
  refine ⟨i,mem_Ioc.mpr ⟨ji,ub⟩,?_⟩
  rw [shortSet,dif_pos hi]
  exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_pairs.mpr ⟨hx.valid,hy.valid,ne⟩,hsm⟩,rfl⟩

lemma separated (hj : start ≤ j) (ji : j < i) (x y z w : Mark)
    (hx : Target D i x.label) (hy : Target D i y.label)
    (hz : Target D j z.label) (hw : Target D j w.label)
    (kx : x.label ∉ c.bad h i) (ky : y.label ∉ c.bad h i) (kz : z.label ∉ c.bad h j) (kw : w.label ∉ c.bad h j)
    (ne : x.label≠y.label) (ne' : z.label≠w.label) (sep : OrderedIfAligned x y z w) :
    c.point h i x-c.point h i y ≠ c.point h j z-c.point h j w := by
  have hi := hj.trans ji.le
  rw [point_eq c h hi x,point_eq c h hi y,point_eq c h hj z,point_eq c h hj w]
  intro e
  by_cases near : Near i j
  · exact close_exact h hi hj ji near (c.share i j hi hj ji.le near)
      hx.valid hy.valid hz.valid hw.valid sep ne (c.keep_ok h hi _ hx.2.1 kx) (c.keep_ok h hi _ hy.2.1 ky)
      (c.keep_ok h hj _ hz.2.1 kz) (c.keep_ok h hj _ hw.2.1 kw) e
  apply kx
  apply mem_union_right
  apply mem_biUnion.mpr
  refine ⟨j,mem_range.mpr ji,?_⟩
  rw [erased,dif_pos hi,dif_pos hj,if_neg near]
  refine mem_image.mpr ⟨((x,y),(z,w)),mem_filter.mpr ⟨?_,e⟩,rfl⟩
  exact mem_product.mpr ⟨mem_pairs.mpr ⟨hx.valid,hy.valid,ne⟩,
    mem_pairs.mpr ⟨hz.valid,hw.valid,ne'⟩⟩

def supply : Supply D where
  site := c.point h
  bad := c.bad h
  reserve := c.reserve h
  few := fun _ => c.few h
  room := fun _ => c.reserve_small h
  partner := by
    intro i hi n
    simp only [point_eq c h hi]
    exact partners _ _ _
  zone := by
    intro i hi x hx
    rw [point_eq c h hi]
    exact pos_bd h hi hx.valid _
  large := by
    intro i hi x y hx hy e
    rw [point_eq c h hi,point_eq c h hi]
    exact off_large h hi _ hx.valid hy.valid e
  guard := by
    intro i hi x y hx hy e k
    rw [point_eq c h hi,point_eq c h hi]
    exact off_guard h hi _ hx.valid hy.valid e k
  unique := by
    intro i hi x y z w hx hy hz hw a b c' d e eq
    simp only [point_eq c h hi] at eq
    exact same_exact h hi hx.valid hy.valid hz.valid hw.valid e
      (c.keep_ok h hi _ hx.2.1 a) (c.keep_ok h hi _ hy.2.1 b) (c.keep_ok h hi _ hz.2.1 c')
      (c.keep_ok h hi _ hw.2.1 d) eq
  separate := fun _ _ => c.separated h
  shelter := fun _ _ => c.earlier_safe h

end Calendar

theorem supply_exists {D : ℕ} (h : Large D) : Nonempty (Supply D) := by
  obtain ⟨c⟩ := calendar_exists h
  exact ⟨c.supply h⟩

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Joining two finite ordered blocks. -/

def Has (S : Finset ℤ) (d : ℤ) : Prop := ∃ a ∈ S, ∃ b ∈ S, a-b=d
def Ruler (S : Finset ℤ) : Prop := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
  b<a → a-b=c-d → a=c
def DisjointGaps (S T : Finset ℤ) : Prop := ∀ d : ℤ, 0 < d → Has S d → Has T d → False
def diffs (S : Finset ℤ) := (S ×ˢ S).image fun p => p.1-p.2

variable {D i j n : ℕ} {S T U : Finset ℤ} {a b c d : ℤ}

lemma mem_diffs : d ∈ diffs S ↔ Has S d := by
  simp only [diffs,mem_image,Prod.exists,mem_product,Has]
  constructor
  · rintro ⟨x,y,⟨hx,hy⟩,e⟩
    exact ⟨x,hx,y,hy,e⟩
  · rintro ⟨x,hx,y,hy,e⟩
    exact ⟨x,y,⟨hx,hy⟩,e⟩

lemma diffs_bound (S : Finset ℤ) : (diffs S).card ≤ S.card^2 :=
  card_image_le.trans_eq (by rw [card_product,sq])

lemma Has.mono (e : S ⊆ T) (h : Has S d) : Has T d := by
  obtain ⟨x,a,y,b,rfl⟩ := h
  exact ⟨x,e a,y,e b,rfl⟩

lemma Has.flip (h : Has S d) : Has S (-d) := by
  obtain ⟨x,a,y,b,rfl⟩ := h
  exact ⟨y,b,x,a,by omega⟩

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! A pair inserted inside a block may lie on either side of an old mark. -/

def Apart (S T : Finset ℤ) := ∀ a ∈ S, ∀ b ∈ T,
  ¬Has S (b-a) ∧ ¬Has T (b-a)

def NoFlip (S T : Finset ℤ) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ T, ∀ d ∈ T, c+d≠a+b

variable {S T U : Finset ℤ} {a b c d n : ℤ}

lemma loose_ruler (s : Ruler S) (t : Ruler T) (e : DisjointGaps S T) (h : Apart S T)
    (r : NoFlip S T) : Ruler (S∪T) := by
  have cross {a b c d : ℤ} (ha : a ∈ T) (hb : b ∈ S) (hc : c ∈ T) (hd : d ∈ S)
      (eq : a-b=c-d) : a=c := by
    rcases lt_trichotomy a c with l|l|l
    · exact (e (c-a) (by omega) ⟨d,hd,b,hb,by omega⟩ ⟨c,hc,a,ha,rfl⟩).elim
    · exact l
    · exact (e (a-c) (by omega) ⟨b,hb,d,hd,by omega⟩ ⟨a,ha,c,hc,rfl⟩).elim
  intro a ha b hb c hc d hd pos eq
  rcases mem_union.mp ha with a₁|a₂ <;> rcases mem_union.mp hb with b₁|b₂ <;>
    rcases mem_union.mp hc with c₁|c₂ <;> rcases mem_union.mp hd with d₁|d₂
  · exact s a a₁ b b₁ c c₁ d d₁ pos eq
  · exact ((h c c₁ d d₂).1 ⟨b,b₁,a,a₁,by omega⟩).elim
  · exact ((h d d₁ c c₂).1 ⟨a,a₁,b,b₁,eq⟩).elim
  · exact (e _ (sub_pos.mpr pos) ⟨a,a₁,b,b₁,rfl⟩ ⟨c,c₂,d,d₂,eq.symm⟩).elim
  · exact ((h a a₁ b b₂).1 ⟨d,d₁,c,c₁,by omega⟩).elim
  · have := cross b₂ a₁ d₂ c₁ (by omega)
    omega
  · exact (r a a₁ d d₁ b b₂ c c₂ (by omega)).elim
  · exact ((h a a₁ b b₂).2 ⟨d,d₂,c,c₂,by omega⟩).elim
  · exact ((h b b₁ a a₂).1 ⟨c,c₁,d,d₁,eq.symm⟩).elim
  · exact (r b b₁ c c₁ a a₂ d d₂ (by omega)).elim
  · exact cross a₂ b₁ c₂ d₁ eq
  · exact ((h b b₁ a a₂).2 ⟨c,c₂,d,d₂,eq.symm⟩).elim
  · exact (e _ (sub_pos.mpr pos) ⟨c,c₁,d,d₁,eq.symm⟩ ⟨a,a₂,b,b₂,rfl⟩).elim
  · exact ((h c c₁ d d₂).2 ⟨b,b₂,a,a₂,by omega⟩).elim
  · exact ((h d d₁ c c₂).2 ⟨a,a₂,b,b₂,eq⟩).elim
  · exact t a a₂ b b₂ c c₂ d d₂ pos eq

def two (b n : ℤ) : Finset ℤ := {b,b+n}

lemma mem_two : a ∈ two b n ↔ a=b ∨ a=b+n := by simp [two]

lemma two_has (p : 0 < n) (a₀ : a ∈ two b n) (c₀ : c ∈ two b n) (l : c<a) :
    a=b+n ∧ c=b ∧ a-c=n := by
  rw [mem_two] at a₀ c₀
  omega

lemma two_ruler (b : ℤ) (p : 0 < n) : Ruler (two b n) := by
  intro x hx y hy z hz w hw q e
  have a₁ := two_has p hx hy q
  have a₂ := two_has p hz hw (by omega)
  omega

def Blocked (T U : Finset ℤ) (n : ℤ) :=
  let J := two 0 n
  let V := U ∪ diffs T ∪ diffs J
  ((T ×ˢ J) ×ˢ V).image (fun p => p.1.1-p.1.2+p.2) ∪
  ((T ×ˢ J) ×ˢ V).image (fun p => p.1.1-p.1.2-p.2) ∪
  ((T ×ˢ T) ×ˢ (J ×ˢ J)).image (fun p => (p.1.1+p.1.2-p.2.1-p.2.2)/2)

lemma two_card (a n : ℤ) : (two a n).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

lemma blocked_card (T U : Finset ℤ) (n : ℤ) :
    (Blocked T U n).card ≤ 4*T.card*(U.card+T.card^2+4)+4*T.card^2 := by
  let J := two 0 n
  let V := U ∪ diffs T ∪ diffs J
  have j : J.card ≤ 2 := two_card _ _
  have v : V.card ≤ U.card+T.card^2+4 := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left (diffs_bound T) _))
    exact (diffs_bound J).trans (by nlinarith)
  unfold Blocked
  dsimp only
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    card_image_le).trans
  change ((T ×ˢ J) ×ˢ V).card+((T ×ˢ J) ×ˢ V).card+((T ×ˢ T) ×ˢ (J ×ˢ J)).card ≤ _
  simp only [card_product]
  calc
    _ ≤ T.card*2*(U.card+T.card^2+4)+T.card*2*(U.card+T.card^2+4)+T.card*T.card*(2*2) := by
      gcongr
    _ = _ := by ring

lemma unblock (e : b ∉ Blocked T U n) (ha : a ∈ T) (hc : c ∈ two b n) :
    c-a ∉ U ∪ diffs T ∪ diffs (two 0 n) ∧ a-c ∉ U ∪ diffs T ∪ diffs (two 0 n) := by
  have h : c-b ∈ two 0 n := mem_two.mpr (by rw [mem_two] at hc; omega)
  constructor
  · intro m
    apply e
    exact mem_union_left _ (mem_union_left _
      (mem_image.mpr ⟨((a,c-b),c-a),mem_product.mpr ⟨mem_product.mpr ⟨ha,h⟩,m⟩,by dsimp; omega⟩))
  · intro m
    apply e
    exact mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨((a,c-b),a-c),mem_product.mpr ⟨mem_product.mpr ⟨ha,h⟩,m⟩,by dsimp; omega⟩))

lemma unblock_apart (e : b ∉ Blocked T U n) : Apart T (two b n) := by
  intro a ha c hc
  have p := (unblock e ha hc).1
  constructor
  · intro u
    exact p (mem_union_left _ (mem_union_right _ (mem_diffs.mpr u)))
  · rintro ⟨x,hx,y,hy,u⟩
    apply p
    apply mem_union_right
    apply mem_diffs.mpr
    rw [mem_two] at hx hy
    exact ⟨x-b,mem_two.mpr (by omega),y-b,mem_two.mpr (by omega),by omega⟩

lemma unblock_flip (e : b ∉ Blocked T U n) : NoFlip T (two b n) := by
  intro a ha d hd x hx y hy eq
  apply e
  apply mem_union_right
  rw [mem_two] at hx hy
  exact mem_image.mpr ⟨((a,d),(x-b,y-b)),mem_product.mpr ⟨mem_product.mpr ⟨ha,hd⟩,
    mem_product.mpr ⟨mem_two.mpr (by dsimp; omega),mem_two.mpr (by dsimp; omega)⟩⟩,by dsimp; omega⟩

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Each raw coordinate carries one sign. We work with unordered sums by
using the equivalent uniqueness of ordered nonzero differences. -/

abbrev Sheet := Finset (ℤ × Bool)
def raw (T : Sheet) := T.image Prod.fst
def send (T : Sheet) := T.image fun x => ori x.2 x.1
def coherent (T : Sheet) :=
  ∀ a p q, (a,p) ∈ T → (a,q) ∈ T → p=q
def formAt (S : Finset ℤ) (p q : Bool) (d : ℤ) :=
  ∃ a ∈ S, ∃ b ∈ S, ori p a - ori q b = d
def avoids (S : Finset ℤ) (T : Sheet) :=
  ∀ a p, (a,p) ∈ T → ∀ b q, (b,q) ∈ T → b<a → ¬ formAt S p q (a-b)
def small (R : ℕ) (S : Finset ℤ) :=
  ∀ a ∈ S, 128*a.natAbs ≤ R
def wide (R : ℕ) (T : Sheet) :=
  ∀ a ∈ raw T, (R:ℤ) ≤ 5*a ∧ 3*a ≤ R
def distant (R : ℕ) (S : Finset ℤ) :=
  ∀ a ∈ S, R ≤ 5*a.natAbs ∧ 3*a.natAbs ≤ R

variable {R : ℕ} {S V : Finset ℤ} {T U : Sheet} {a b c d : ℤ} {p q r s : Bool}

lemma raw_mem : a ∈ raw T ↔ ∃ p, (a,p) ∈ T := by
  simp [raw]

lemma signed_mem : a ∈ send T ↔ ∃ x p, (x,p) ∈ T ∧ ori p x=a := by
  simp [send]

lemma formAt.mono (sub : S ⊆ V) (h : formAt S p q a) : formAt V p q a := by
  obtain ⟨x,hx,y,hy,g⟩ := h
  exact ⟨x,sub hx,y,sub hy,g⟩

lemma formAt.flip (h : formAt S p q (a-b)) : formAt S q p (b-a) := by
  obtain ⟨x,hx,y,hy,g⟩ := h
  exact ⟨y,hy,x,hx,by omega⟩

lemma ori_abs (p : Bool) (a : ℤ) : (ori p a).natAbs=a.natAbs := by
  cases p <;> simp [ori]

lemma ori_cancel (p : Bool) (a : ℤ) : ori p (ori p a)=a := by
  cases p <;> simp [ori]

lemma wide.send (h : wide R T) : distant R (PerfectRulers.send T) := by
  intro a ha
  obtain ⟨x,p,hx,rfl⟩ := signed_mem.mp ha
  rw [ori_abs]
  have := h _ (raw_mem.mpr ⟨p,hx⟩)
  omega

lemma avoids.either (h : avoids S T) (ha : (a,p)∈T) (hb : (b,q)∈T)
    (ne : a≠b) : ¬ formAt S p q (a-b) := by
  intro v
  rcases lt_or_gt_of_ne ne with l|l
  · exact h b q hb a p ha l v.flip
  · exact h a p ha b q hb l v

lemma Ruler.delta (h : Ruler S) (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
    (e : a-b=c-d) : (a=c ∧ b=d) ∨ (a=b ∧ c=d) := by
  rcases lt_trichotomy a b with l|l|l
  · have := h _ hb _ ha _ hd _ hc l (by omega)
    omega
  · omega
  · have := h _ ha _ hb _ hc _ hd l e
    omega

lemma oriented_quad
    (ha : (R:ℤ) ≤ 5*a ∧ 3*a ≤ R)
    (hb : (R:ℤ) ≤ 5*b ∧ 3*b ≤ R)
    (hc : (R:ℤ) ≤ 5*c ∧ 3*c ≤ R)
    (hd : (R:ℤ) ≤ 5*d ∧ 3*d ≤ R)
    (ab : a=b → p=q) (ac : a=c → p=r) (ad : a=d → p=s)
    (bc : b=c → q=r) (bd : b=d → q=s) (cd : c=d → r=s)
    (one : a-b=c-d → (a=c ∧ b=d) ∨ (a=b ∧ c=d))
    (two' : a-b=d-c → (a=d ∧ b=c) ∨ (a=b ∧ d=c))
    (three : a-c=d-b → (a=d ∧ c=b) ∨ (a=c ∧ d=b))
    (pos : ori q b < ori p a) (e : ori p a-ori q b=ori r c-ori s d) :
    ori p a=ori r c := by
  cases p <;> cases q <;> cases r <;> cases s <;>
    simp [ori] at ab ac ad bc bd cd pos e ⊢ <;> omega

lemma signed_ruler (h : wide R T) (sign : coherent T) (ru : Ruler (raw T)) :
    Ruler (send T) := by
  intro a ha b hb c hc d hd pos eq
  obtain ⟨x,p,hx,rfl⟩ := signed_mem.mp ha
  obtain ⟨y,q,hy,rfl⟩ := signed_mem.mp hb
  obtain ⟨z,r,hz,rfl⟩ := signed_mem.mp hc
  obtain ⟨w,s,hw,rfl⟩ := signed_mem.mp hd
  have A := raw_mem.mpr ⟨p,hx⟩
  have B' := raw_mem.mpr ⟨q,hy⟩
  have C := raw_mem.mpr ⟨r,hz⟩
  have D := raw_mem.mpr ⟨s,hw⟩
  exact oriented_quad (h x A) (h y B') (h z C) (h w D)
    (by rintro rfl; exact sign _ _ _ hx hy) (by rintro rfl; exact sign _ _ _ hx hz)
    (by rintro rfl; exact sign _ _ _ hx hw) (by rintro rfl; exact sign _ _ _ hy hz)
    (by rintro rfl; exact sign _ _ _ hy hw) (by rintro rfl; exact sign _ _ _ hz hw)
    (ru.delta A B' C D) (ru.delta A B' D C) (ru.delta A C D B') pos eq

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

variable {R D i j n : ℕ} {S V : Finset ℤ} {T : Sheet} {a b c d : ℤ} {p q : Bool}

lemma apart_sizes (s : small R S) (t : distant R V) (hr : 0 < R) : Apart S V := by
  intro a ha b hb
  have := s _ ha
  have := t _ hb
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    have := s _ hx; have := s _ hy; omega
  · rintro ⟨x,hx,y,hy,e⟩
    have := t _ hx; have := t _ hy; omega

lemma avoid_delta (s : small R S) (w : wide R T) (f : avoids S T)
    (sign : coherent T) : DisjointGaps S (send T) := by
  rintro v hv ⟨a,ha,b,hb,eq⟩ ⟨x,hx,y,hy,e⟩
  obtain ⟨c,p,hc,rfl⟩ := signed_mem.mp hx
  obtain ⟨d,q,hd,rfl⟩ := signed_mem.mp hy
  have ne : c≠d := by
    rintro rfl
    rw [sign _ _ _ hc hd] at e
    omega
  apply f.either hc hd ne
  refine ⟨a,ha,b,hb,?_⟩
  have := s a ha; have := s b hb
  have := w c (raw_mem.mpr ⟨p,hc⟩)
  have := w d (raw_mem.mpr ⟨q,hd⟩)
  cases p <;> cases q <;> simp [ori] at e ⊢ <;> omega

lemma avoid_sum (s : small R S) (w : wide R T) (f : avoids S T)
    (sign : coherent T) (hr : 0 < R) : NoFlip S (send T) := by
  intro a ha b hb x hx y hy e
  obtain ⟨c,p,hc,rfl⟩ := signed_mem.mp hx
  obtain ⟨d,q,hd,rfl⟩ := signed_mem.mp hy
  have := s a ha; have := s b hb
  have := w c (raw_mem.mpr ⟨p,hc⟩)
  have := w d (raw_mem.mpr ⟨q,hd⟩)
  have ne : c≠d := by
    rintro rfl
    rw [sign _ _ _ hc hd] at e
    cases q <;> simp [ori] at e <;> omega
  apply f.either hc hd ne
  refine ⟨a,ha,b,hb,?_⟩
  cases p <;> cases q <;> simp [ori] at e ⊢ <;> omega

lemma join_sheet (s : small R S) (w : wide R T) (f : avoids S T)
    (sign : coherent T) (hr : 0 < R) (ru : Ruler S) (rawRu : Ruler (raw T)) :
    Ruler (S∪send T) :=
  loose_ruler ru (signed_ruler w sign rawRu) (avoid_delta s w f sign)
    (apart_sizes s w.send hr) (avoid_sum s w f sign hr)

/-! Stage 0 modulo 3 requests a difference, stage 1 a positive sum, and
stage 2 a negative sum. On the positive ray we can omit stages 1 and 2. -/

def paint (i : ℕ) (p : Bool) :=
  if i%3=0 then true else if i%3=1 then p else !p

def task (i : ℕ) (S : Finset ℤ) (n : ℕ) :=
  formAt S (paint i true) (paint i false) n

lemma task.mono (sub : S ⊆ V) (h : task i S n) : task i V n := formAt.mono sub h

lemma aligned_pass (ji : j < i) (opp : p≠q)
    (ep : paint i p=paint j p) (eq : paint i q=paint j q) : j+3 ≤ i := by
  have a : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
  have b : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases a with a|a|a <;> rcases b with b|b|b <;> first | omega |
    (cases p <;> cases q <;> simp [paint,a,b] at opp ep eq)

lemma crossed_pass (ji : j < i) (opp : p≠q)
    (ep : paint i p≠paint j q) (eq : paint i q≠paint j p) : j+3 ≤ i := by
  have a : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
  have b : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases a with a|a|a <;> rcases b with b|b|b <;> first | omega |
    (cases p <;> cases q <;> simp [paint,a,b] at opp ep eq)

namespace Supply
variable (L : Supply D)

def allowed (i : ℕ) (x : Mark) := Target D i x.label ∧ x.label∉L.bad i

def clean (i : ℕ) (S : Finset ℤ) := ∀ j, i ≤ j → ∀ x y : Mark,
  L.allowed j x → L.allowed j y → x.label≠y.label →
  ¬formAt S (paint j x.side) (paint j y.side) (L.site j x-L.site j y)

lemma clean_mono (s : L.clean i S) (ji : i ≤ j) : L.clean j S :=
  fun k h => s k (ji.trans h)

lemma clean_union (hi : start ≤ i) (s : L.clean i S) (t : L.clean i V)
    (sm : small (B D^n) S) (ws : distant (B D^n) V) : L.clean i (S∪V) := by
  rintro j ij x y hx hy ne ⟨a,ha,b,hb,eq⟩
  have g := L.guard j (by omega) x y hx.1 hy.1 ne n
  have := ori_abs (paint j x.side) a
  have := ori_abs (paint j y.side) b
  rcases mem_union.mp ha with a₁|a₂ <;> rcases mem_union.mp hb with b₁|b₂
  · exact s j ij x y hx hy ne ⟨a,a₁,b,b₁,eq⟩
  · have := sm _ a₁; have := ws _ b₂; omega
  · have := ws _ a₂; have := sm _ b₁; omega
  · exact t j ij x y hx hy ne ⟨a,a₂,b,b₂,eq⟩
end Supply

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

variable {D i j n : ℕ} {S : Finset ℤ} {a b : ℤ}
namespace Supply
variable (L : Supply D)

def primary (i : ℕ) (S : Finset ℤ) :=
  ((marks D i).filter fun x => L.allowed i x ∧ ¬task i S x.label).image
    fun x => (L.site i x, paint i x.side)

lemma primary_mem {p : Bool} : (a,p) ∈ L.primary i S ↔ ∃ x : Mark,
    L.allowed i x ∧ ¬task i S x.label ∧ L.site i x=a ∧ paint i x.side=p := by
  simp only [primary,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,e⟩
    exact ⟨x,(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2,e⟩
  · rintro ⟨x,u,v,e⟩
    exact ⟨x,mem_filter.mpr ⟨mem_marks.mpr u.1.valid,u,v⟩,e⟩

lemma raw_primary : a ∈ raw (L.primary i S) ↔ ∃ x : Mark,
    L.allowed i x ∧ ¬task i S x.label ∧ L.site i x=a := by
  rw [raw_mem]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨x,k,hx,e,_⟩ := L.primary_mem.mp hp
    exact ⟨x,k,hx,e⟩
  · rintro ⟨x,u,v,e⟩
    exact ⟨_,L.primary_mem.mpr ⟨x,u,v,e,rfl⟩⟩

lemma count_primary (i : ℕ) (S : Finset ℤ) :
    (L.primary i S).card ≤ 2*N D i :=
  card_image_le.trans ((card_filter_le _ _).trans (mark_count D i))

lemma primary_side (hi : start ≤ i) (S : Finset ℤ) :
    wide (X D i) (L.primary i S) := by
  intro a ha
  obtain ⟨x,hx,_,rfl⟩ := (L.raw_primary).mp ha
  exact L.zone i hi x hx.1

lemma label_diff (hi : start ≤ i) {x y : Mark}
    (same : x.label=y.label) (lt : L.site i y<L.site i x) :
    L.site i x-L.site i y=x.label ∧ x.side=true ∧ y.side=false := by
  rcases x with ⟨n,s⟩
  rcases y with ⟨m,t⟩
  change n=m at same
  subst m
  have := L.partner i hi n
  cases s <;> cases t <;> simp_all
  omega

lemma ruler_primary (hi : start ≤ i) : Ruler (raw (L.primary i S)) := by
  intro a ha b hb c hc d hd p e
  obtain ⟨x,hx,_,rfl⟩ := L.raw_primary.mp ha
  obtain ⟨y,hy,_,rfl⟩ := L.raw_primary.mp hb
  obtain ⟨z,hz,_,rfl⟩ := L.raw_primary.mp hc
  obtain ⟨w,hw,_,rfl⟩ := L.raw_primary.mp hd
  by_cases ne : x.label=y.label
  · obtain ⟨g,xs,_⟩ := L.label_diff hi ne p
    have zw : z.label=w.label := by
      by_contra h
      have := L.large i hi z w hz.1 hw.1 h
      have := hx.1.2.1
      omega
    obtain ⟨g',zs,_⟩ := L.label_diff hi zw (by omega)
    have eq : x=z := by
      have b : x.label=z.label := by omega
      cases x; cases z
      simp only at b xs zs
      simp [b,xs,zs]
    rw [eq]
  · exact congrArg _ (L.unique i hi x y z w hx.1 hy.1 hz.1 hw.1 hx.2 hy.2 hz.2 hw.2 ne e).1

lemma coherent_primary (hi : start ≤ i) : coherent (L.primary i S) := by
  intro a p q u v
  obtain ⟨x,hx,_,ex,rfl⟩ := L.primary_mem.mp u
  obtain ⟨y,hy,_,ey,rfl⟩ := L.primary_mem.mp v
  have ne : x.label=y.label := by
    by_contra r
    have := L.large i hi _ _ hx.1 hy.1 r
    omega
  have pos := hx.1.1
  rcases x with ⟨n,r⟩; rcases y with ⟨m,t⟩
  change n=m at ne
  subst m
  change 0 < n at pos
  have := L.partner i hi n
  cases r <;> cases t <;> first | rfl | omega

lemma avoids_primary (hi : start ≤ i) (s : L.clean i S) :
    avoids S (L.primary i S) := by
  rintro a p ha b q hb lt f
  obtain ⟨x,hx,kx,rfl,rfl⟩ := L.primary_mem.mp ha
  obtain ⟨y,hy,_,rfl,rfl⟩ := L.primary_mem.mp hb
  by_cases ne : x.label=y.label
  · obtain ⟨l,r,t⟩ := L.label_diff hi ne lt
    rw [l,r,t] at f
    exact kx f
  exact s i le_rfl x y hx hy ne f

lemma primary_cover (hn : Target D i n) (good : n∉L.bad i)
    (hi : start ≤ i) (S : Finset ℤ) : task i (S∪send (L.primary i S)) n := by
  by_cases e : task i S n
  · exact e.mono subset_union_left
  have f (r : Bool) : ori (paint i r) (L.site i ⟨n,r⟩) ∈ S∪send (L.primary i S) :=
    mem_union_right _ (signed_mem.mpr ⟨_,_,L.primary_mem.mpr ⟨⟨n,r⟩,⟨hn,good⟩,e,rfl,rfl⟩,rfl⟩)
  refine ⟨_,f true,_,f false,?_⟩
  rw [ori_cancel,ori_cancel,L.partner i hi n]
  omega

lemma primary_positive (hi : start ≤ i) (h : Large D) (m : i%3=0)
    {a : ℤ} (ha : a ∈ send (L.primary i S)) : 0 < a := by
  obtain ⟨x,p,t,rfl⟩ := signed_mem.mp ha
  obtain ⟨z,hz,_,rfl,rfl⟩ := L.primary_mem.mp t
  have := L.zone _ hi z hz.1
  have := room_top h hi
  simp only [paint,m,if_true,ori]
  omega

end Supply

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! To see a short number from two signed marks of the same level, one
must see a raw difference. In the case of equal sign patterns the schedule
forces label separation. -/
variable {D i j R n : ℕ} {S : Finset ℤ} {a b d : ℤ} {p q r s : Bool}

lemma sign_split (ha : (R:ℤ) ≤ 5*a ∧ 3*a ≤ R) (hb : (R:ℤ) ≤ 5*b ∧ 3*b ≤ R)
    (outside : ¬ (R ≤ 8*d.natAbs ∧ 4*d.natAbs ≤ 3*R))
    (e : ori p (ori r a) - ori q (ori s b)=d) :
    (p=r ∧ q=s ∧ d=a-b) ∨ (p≠r ∧ q≠s ∧ d=b-a) := by
  cases p <;> cases q <;> cases r <;> cases s <;> simp [ori] at e ⊢ <;> omega

namespace Supply
variable (L : Supply D)

lemma separate_signed (h : Large D) (hi : start ≤ i) (ij : i < j)
    {x y z w : Mark} (hx : L.allowed j x) (hy : L.allowed j y)
    (hz : L.allowed i z) (hw : L.allowed i w)
    (ne : x.label≠y.label) (pass : x.side≠y.side → x.side=z.side → y.side=w.side → i+3≤j)
    (e : L.site j x-L.site j y=L.site i z-L.site i w) : False := by
  by_cases eq : z.label=w.label
  · have g := L.large j (by omega) x y hx.1 hy.1 ne
    have n := N_lt h ij
    have a₁ := hz.1.2.1
    have a₂ := hw.1.2.1
    rcases lt_trichotomy (L.site i z) (L.site i w) with l|l|l
    · have := (L.label_diff hi eq.symm l).1; omega
    · omega
    · have := (L.label_diff hi eq l).1; omega
  apply L.separate j i hi ij x y z w hx.1 hy.1 hz.1 hw.1 hx.2 hy.2 hz.2 hw.2 ne eq _ e
  intro opp r t
  have g := pass opp r t
  exact ⟨Target.earlier h hi g hx.1 hz.1,Target.earlier h hi g hy.1 hw.1⟩

lemma clean_primary (h : Large D) (hi : start ≤ i) :
    L.clean (i+1) (send (L.primary i S)) := by
  rintro j ji x y hx hy ne ⟨a,ha,b,hb,e⟩
  obtain ⟨a,p,ta,rfl⟩ := signed_mem.mp ha
  obtain ⟨b,q,tb,rfl⟩ := signed_mem.mp hb
  obtain ⟨z,hz,_,rfl,rfl⟩ := L.primary_mem.mp ta
  obtain ⟨w,hw,_,rfl,rfl⟩ := L.primary_mem.mp tb
  have g := L.guard j (by omega) x y hx.1 hy.1 ne (top i)
  rcases sign_split (L.zone _ hi _ hz.1) (L.zone _ hi _ hw.1) g e with
    ⟨p,q,v⟩|⟨p,q,v⟩
  · apply L.separate_signed h hi ji hx hy hz hw ne _ v
    intro opp r t
    rw [←r] at p
    rw [←t] at q
    exact aligned_pass ji opp p q
  · apply L.separate_signed h hi ji hx hy hw hz ne _ v
    intro opp r t
    rw [←r] at q
    rw [←t] at p
    exact crossed_pass ji opp p q

end Supply

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Exceptional labels are treated at a second height, in a strip of
width at most X. Only displacements inside this strip need a reservation. -/

variable {D i j n : ℕ} {S T U : Finset ℤ} {a b d : ℤ} {p q : Bool}

def mirror (S : Finset ℤ) := S ∪ S.image Neg.neg
def H (D i : ℕ) := B D^(top i + 1)

lemma mirror_mem (ha : a∈S) (p : Bool) : ori p a ∈ mirror S := by
  cases p
  · exact mem_union_right _ (mem_image.mpr ⟨a,ha,rfl⟩)
  · exact mem_union_left _ ha

lemma height (h : Large D) (i : ℕ) : 128*X D i ≤ H D i :=
  pow_jump h (Nat.lt_succ_self _)

lemma height_next (h : Large D) (i : ℕ) : 128*H D i ≤ X D (i+1) :=
  pow_jump h (by unfold top; omega)

def strip (D i : ℕ) (a : ℤ) :=
  (H D i:ℤ)/4 ≤ a ∧ a ≤ (H D i:ℤ)/4 + X D i

lemma strip_bound (h : Large D) (hi : start ≤ i) (ha : strip D i a) :
    (H D i:ℤ) ≤ 5*a ∧ 3*a ≤ H D i := by
  have := height h i
  have := room_top h hi
  have := N_pos h i
  unfold strip at ha
  omega

namespace Supply
variable (L : Supply D)

def prior (i : ℕ) (S : Finset ℤ) :=
  diffs (mirror S) ∪ L.reserve i ∪ Icc 0 (↑(D^(60000*i)):ℤ)

lemma prior_short (u : 0 ≤ a) (v : a ≤ (↑(D^(60000*i)):ℤ)) : a ∈ L.prior i S :=
  mem_union_right _ (mem_Icc.mpr ⟨u,v⟩)

lemma prior_small (u : 0 ≤ a) (v : a ≤ N D i) : a ∈ L.prior i S := by
  apply L.prior_short u
  have e : D^(60000*i) = N D i ^ 2 := by
    unfold N
    rw [←pow_mul,show 30000*i*2=60000*i by omega]
  rw [e]
  apply v.trans
  exact_mod_cast (show N D i ≤ N D i ^ 2 by nlinarith [Nat.le_mul_self (N D i)])

lemma prior_form (f : formAt S p q a) : a ∈ L.prior i S := by
  obtain ⟨x,hx,y,hy,rfl⟩ := f
  exact mem_union_left _ (mem_union_left _ (mem_diffs.mpr
    ⟨_,mirror_mem hx p,_,mirror_mem hy q,rfl⟩))

lemma prior_bound (h : Large D) (hi : start ≤ i) (s : S.card ≤ 3*N D i) :
    (L.prior i S).card ≤ 40*D^(60000*i) := by
  have ms : (mirror S).card ≤ 6*N D i := by
    have := (card_union_le S (S.image Neg.neg)).trans (Nat.add_le_add_left card_image_le _)
    unfold mirror
    omega
  have a : (mirror S).card^2 ≤ 36*D^(60000*i) := by
    apply (Nat.pow_le_pow_left ms 2).trans
    unfold N
    rw [mul_pow,←pow_mul]
    exact Nat.mul_le_mul_left _ (dmono h (by omega))
  have e := (card_union_le (diffs (mirror S)) (L.reserve i)).trans
    (Nat.add_le_add ((diffs_bound _).trans a) (L.room i hi))
  have f := card_union_le (diffs (mirror S) ∪ L.reserve i) (Icc 0 (↑(D^(60000*i)):ℤ))
  rw [Int.card_Icc] at f
  have := dpos h (60000*i)
  unfold prior
  omega

lemma repair_cost (h : Large D) (hi : start ≤ i) (s : S.card ≤ 3*N D i)
    (t : T.card ≤ 2*D^(29693*i)) (n : ℕ) :
    (Blocked T (L.prior i S) n).card ≤ 400*D^(89693*i) := by
  have a := L.prior_bound h hi s
  have b : T.card^2 ≤ 4*D^(60000*i) := by
    apply (Nat.pow_le_pow_left t 2).trans
    rw [mul_pow,←pow_mul]
    exact Nat.mul_le_mul_left _ (dmono h (by omega))
  have b' := dmono (m:=60000*i) (n:=89693*i) h (by omega)
  have d := dpos h (60000*i)
  have v : (L.prior i S).card+T.card^2+4 ≤ 48*D^(60000*i) := by omega
  apply (blocked_card _ _ _).trans
  have u : 4*T.card*((L.prior i S).card+T.card^2+4) ≤ 384*D^(89693*i) := by
    calc
      _ ≤ 4*(2*D^(29693*i))*(48*D^(60000*i)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ t) v
      _ = _ := by rw [show 89693*i=29693*i+60000*i by omega,pow_add]; ring
  omega

lemma free_place (h : Large D) (hi : start ≤ i) (s : S.card ≤ 3*N D i)
    (t : T.card ≤ 2*D^(29693*i)) (hn : Target D i n) :
    ∃ b : ℤ, b ∉ Blocked T (L.prior i S) n ∧ ∀ a ∈ two b n, strip D i a := by
  let W := Icc ((H D i:ℤ)/4) ((H D i:ℤ)/4 + X D i - n)
  have cost := L.repair_cost h hi s t n
  have room1 : 100000*D^(89693*i) < X D i := PerfectRulers.room (u:=89693*i) (v:=top i) h
    (by unfold top; unfold start at hi; omega)
  have room2 := room_top h hi
  have := hn.2.1
  have st : ¬ W ⊆ Blocked T (L.prior i S) n := by
    intro e
    have w := (card_le_card e).trans cost
    unfold W at w
    rw [Int.card_Icc] at w
    omega
  obtain ⟨b,hb,e⟩ := not_subset.mp st
  obtain ⟨l,r⟩ := mem_Icc.mp hb
  refine ⟨b,e,?_⟩
  intro a ha
  rw [mem_two] at ha
  unfold strip
  omega

end Supply

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

variable {D i j n : ℕ} {S : Finset ℤ} {T U : Sheet} {a b c d : ℤ} {p q : Bool}

def repair (i : ℕ) (b : ℤ) (n : ℕ) : Sheet :=
  {(b,paint i false),(b+n,paint i true)}

lemma raw_repair (i : ℕ) (b : ℤ) (n : ℕ) : raw (repair i b n) = two b n := by
  simp [raw,repair,two]

lemma send_union (U T : Sheet) : send (U∪T) = send U ∪ send T := image_union _ _

lemma raw_union (U T : Sheet) : raw (U∪T) = raw U ∪ raw T := image_union _ _

lemma sides_task (ha : (a,paint i true) ∈ T) (hb : (b,paint i false) ∈ T)
    (eq : a-b=n) : task i (send T) n := by
  refine ⟨_,signed_mem.mpr ⟨_,_,ha,rfl⟩,_,signed_mem.mpr ⟨_,_,hb,rfl⟩,?_⟩
  rwa [ori_cancel,ori_cancel]

lemma repair_task (i : ℕ) (b : ℤ) (n : ℕ) : task i (send (repair i b n)) n :=
  sides_task (a:=b+n) (b:=b) (by simp [repair]) (by simp [repair]) (by omega)

namespace Supply
variable (L : Supply D)

structure Patched (i : ℕ) (S : Finset ℤ) (T : Sheet) : Prop where
  side : ∀ a ∈ raw T, strip D i a
  ruler : Ruler (raw T)
  label : coherent T
  ray : i%3=0 → ∀ a p, (a,p)∈T → p=true
  pair : ∀ a p, (a,p)∈T → ∀ b q, (b,q)∈T → b<a → a-b ∈ L.prior i S →
    ∃ n : ℕ, Target D i n ∧ ¬task i S n ∧ a-b=n ∧ p=paint i true ∧ q=paint i false

  tint : ∃ f : ℤ → Bool, ∀ x ∈ raw T, ∀ y ∈ raw T, y < x → f x=f y →
    D^(60000*i) < (x-y).natAbs

lemma patched_small (v : L.Patched i S T) (hn : Target D i n)
    (gap : Has (raw T) n) : task i (send T) n := by
  obtain ⟨a,ha,b,hb,e⟩ := gap
  obtain ⟨p,hp⟩ := raw_mem.mp ha
  obtain ⟨q,hq⟩ := raw_mem.mp hb
  have u := hn.1; have w := hn.2.1
  obtain ⟨m,_,_,e',rfl,rfl⟩ := v.pair a p hp b q hq (by omega)
    (L.prior_small (by omega) (by omega))
  exact sides_task hp hq e

lemma patch_step (v : L.Patched i S T) (hn : Target D i n) (absent : ¬task i (S∪send T) n)
    (e : b ∉ Blocked (raw T) (L.prior i S) n) (side : ∀ a∈two b n, strip D i a) :
    L.Patched i S (T∪repair i b n) := by
  have pos : 0 < (n:ℤ) := by have := hn.1; omega
  have noS : ¬task i S n := fun g => absent (g.mono subset_union_left)
  have noT : ¬Has (raw T) n :=
    fun g => absent ((L.patched_small v hn g).mono subset_union_right)
  have dj : DisjointGaps (raw T) (two b n) := by
    rintro a pd old ⟨x,hx,y,hy,rfl⟩
    rw [(two_has pos hx hy (by omega)).2.2] at old
    exact noT old
  have cross {x y : ℤ} {r s : Bool} (ha : (x,r)∈T) (hb : (y,s)∈repair i b n) :
      y-x ∉ L.prior i S ∧ x-y ∉ L.prior i S := by
    have hy : y ∈ two b n := by rw [←raw_repair i]; exact raw_mem.mpr ⟨s,hb⟩
    have f := unblock e (raw_mem.mpr ⟨r,ha⟩) hy
    exact ⟨fun g => f.1 (mem_union_left _ (mem_union_left _ g)),
      fun g => f.2 (mem_union_left _ (mem_union_left _ g))⟩
  constructor
  · rw [raw_union,raw_repair]
    intro x hx
    exact (mem_union.mp hx).elim (v.side x) (side x)
  · rw [raw_union,raw_repair]
    exact loose_ruler v.ruler (two_ruler b pos) dj (unblock_apart e) (unblock_flip e)
  · intro a p q u w
    rcases mem_union.mp u with u|u <;> rcases mem_union.mp w with w|w
    · exact v.label a p q u w
    · exact ((cross u w).1 (L.prior_small (by omega) (by omega))).elim
    · exact ((cross w u).1 (L.prior_small (by omega) (by omega))).elim
    · simp only [repair,mem_insert,mem_singleton,Prod.mk.injEq] at u w
      rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases w with ⟨h,rfl⟩|⟨h,rfl⟩ <;> first | rfl | omega
  · intro m a p hp
    rcases mem_union.mp hp with u|u
    · exact v.ray m a p u
    simp only [repair,mem_insert,mem_singleton,Prod.mk.injEq,paint,m,if_true] at u
    exact u.elim And.right And.right
  · intro a p ha c q hc l t
    rcases mem_union.mp ha with u|u <;> rcases mem_union.mp hc with w|w
    · exact v.pair _ _ u _ _ w l t
    · exact ((cross u w).2 t).elim
    · exact ((cross w u).1 t).elim
    simp only [repair,mem_insert,mem_singleton,Prod.mk.injEq] at u w
    refine ⟨n,hn,noS,?_⟩
    rcases u with ⟨a',rfl⟩|⟨a',rfl⟩ <;> rcases w with ⟨c',rfl⟩|⟨c',rfl⟩ <;>
      first | omega | exact ⟨by omega,rfl,rfl⟩

  · obtain ⟨f,hf⟩ := v.tint
    refine ⟨fun x => if x ∈ raw T then f x else decide (x=b),?_⟩
    rw [raw_union,raw_repair]
    intro x hx y hy lt col
    dsimp only at col
    have gap {z t : ℤ} (hz : z∈raw T) (ht : t∈two b n) :
        t-z ∉ L.prior i S ∧ z-t ∉ L.prior i S := by
      obtain ⟨p,hp⟩ := raw_mem.mp hz
      rw [←raw_repair i] at ht
      obtain ⟨q,hq⟩ := raw_mem.mp ht
      exact cross hp hq
    by_cases a : x∈raw T <;> by_cases d : y∈raw T
    · rw [if_pos a,if_pos d] at col
      exact hf x a y d lt col
    · by_contra! le
      exact (gap a ((mem_union.mp hy).resolve_left d)).2 (L.prior_short (by omega) (by omega))
    · by_contra! le
      exact (gap d ((mem_union.mp hx).resolve_left a)).1 (L.prior_short (by omega) (by omega))
    · rw [if_neg a,if_neg d] at col
      have ex := mem_two.mp ((mem_union.mp hx).resolve_left a)
      have ey := mem_two.mp ((mem_union.mp hy).resolve_left d)
      have xne : x≠b := by omega
      have ye : y=b := by omega
      simp [xne,ye] at col

end Supply

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

variable {D i j n : ℕ} {S : Finset ℤ} {T : Sheet} {a b : ℤ} {p q : Bool}

namespace Supply
variable (L : Supply D)

lemma patched_avoids (v : L.Patched i S T) : avoids S T := by
  intro x r hx y s hy lt f
  obtain ⟨m,_,no,e,rfl,rfl⟩ := v.pair x r hx y s hy lt (L.prior_form f)
  rw [e] at f
  exact no f

lemma patched_wide (h : Large D) (hi : start ≤ i) (v : L.Patched i S T) :
    wide (H D i) T := fun a ha => strip_bound h hi (v.side a ha)

lemma patched_positive (h : Large D) (hi : start ≤ i) (v : L.Patched i S T)
    (m : i%3=0) (ha : a∈send T) : 0<a := by
  obtain ⟨x,r,hx,rfl⟩ := signed_mem.mp ha
  rw [v.ray m _ _ hx]
  have := L.patched_wide h hi v _ (raw_mem.mpr ⟨r,hx⟩)
  have := height h i
  have := room_top h hi
  simp only [ori,if_true]
  omega

lemma patched_far (h : Large D) (hi : start ≤ i) (ij : i < j) (v : L.Patched i S T)
    {x y : Mark} (hx : L.allowed j x) (hy : L.allowed j y) (ne : x.label≠y.label)
    (ha : (a,p) ∈ T) (hb : (b,q) ∈ T) (e : L.site j x-L.site j y=a-b) : False := by
  have sa := v.side a (raw_mem.mpr ⟨p,ha⟩)
  have sb := v.side b (raw_mem.mpr ⟨q,hb⟩)
  unfold strip at sa sb
  have u := L.large j (by omega) x y hx.1 hy.1 ne
  have := N_lt h ij
  by_cases l : b<a
  · have s := L.shelter j i hi ij x y hx.1 hy.1 ne (by omega)
    rw [e] at s
    obtain ⟨m,t,_,eq,_⟩ := v.pair _ _ ha _ _ hb l (mem_union_left _ (mem_union_right _ s))
    have := t.2.1
    omega
  · have s := L.shelter j i hi ij y x hy.1 hx.1 ne.symm (by omega)
    rw [show L.site j y-L.site j x=b-a by omega] at s
    obtain ⟨m,t,_,eq,_⟩ := v.pair _ _ hb _ _ ha (by omega) (mem_union_left _ (mem_union_right _ s))
    have := t.2.1
    omega

lemma clean_patch (h : Large D) (hi : start ≤ i) (v : L.Patched i S T) :
    L.clean (i+1) (send T) := by
  rintro j ji x y hx hy ne ⟨a,ha,b,hb,e⟩
  obtain ⟨a,p,ta,rfl⟩ := signed_mem.mp ha
  obtain ⟨b,q,tb,rfl⟩ := signed_mem.mp hb
  have g := L.guard j (by omega) x y hx.1 hy.1 ne (top i+1)
  have w := L.patched_wide h hi v
  rcases sign_split (w a (raw_mem.mpr ⟨p,ta⟩)) (w b (raw_mem.mpr ⟨q,tb⟩)) g e with
    ⟨_,_,eq⟩|⟨_,_,eq⟩
  · exact L.patched_far h hi ji v hx hy ne ta tb eq
  · exact L.patched_far h hi ji v hx hy ne tb ta eq

lemma patch (h : Large D) (hi : start ≤ i) (s : S.card ≤ 3*N D i)
    (J : Finset ℕ) (sub : J ⊆ L.bad i) :
    ∃ T, L.Patched i S T ∧ T.card ≤ 2*J.card ∧
      ∀ n ∈ J, Target D i n → task i (S∪send T) n := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨∅,⟨?_,?_,?_,?_,?_,⟨fun _ => false,?_⟩⟩,by simp,by simp⟩ <;> simp [raw,Ruler,coherent]
  | @insert n J hn ih =>
    have a : J ⊆ L.bad i := (subset_insert _ _).trans sub
    obtain ⟨T,p,ht,b⟩ := ih a
    rw [card_insert_of_notMem hn]
    by_cases e : Target D i n ∧ ¬task i (S∪send T) n
    · have bound := (card_le_card a).trans (L.few i hi)
      have tc : (raw T).card ≤ T.card := card_image_le
      obtain ⟨x,free,side⟩ := L.free_place h hi s (T:=raw T) (by omega) e.1
      refine ⟨T∪repair i x n,L.patch_step p e.1 e.2 free side,?_,?_⟩
      · have tr : (repair i x n).card ≤ 2 := (card_insert_le _ _).trans (by simp)
        have := card_union_le T (repair i x n)
        omega
      intro m hm z
      rw [send_union]
      rcases mem_insert.mp hm with rfl|r
      · exact (repair_task i x m).mono (subset_union_right.trans subset_union_right)
      · exact (b m r z).mono (union_subset_union (Subset.refl _) subset_union_left)
    · refine ⟨T,p,by omega,?_⟩
      intro m hm z
      rcases mem_insert.mp hm with rfl|r
      · exact by_contra fun v => e ⟨z,v⟩
      · exact b m r z

end Supply

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Passing one stage, with an optional restriction to positive marks. -/
namespace Supply
variable {D i j n : ℕ} {S T : Finset ℤ} {mix : Bool}
variable (L : Supply D)

structure State (mix : Bool) (i : ℕ) (S : Finset ℤ) : Prop where
  ruler : Ruler S
  size : S.card ≤ N D i
  low : small (X D i) S
  safe : L.clean i S
  ray : mix=false → ∀ x ∈ S, 0<x

def seed (mix : Bool) : Finset ℤ := if mix then {0} else ∅

lemma initial (h : Large D) (mix : Bool) : L.State mix start (seed mix) := by
  constructor
  · cases mix <;> simp [seed,Ruler]
  · have := N_pos h start; cases mix <;> simp [seed]; omega
  · cases mix <;> simp [seed,small]
  · rintro j hj x y hx hy ne ⟨a,ha,b,hb,e⟩
    have z (c : ℤ) (hc : c ∈ seed mix) : c=0 := by cases mix <;> simp [seed] at hc; assumption
    rw [z a ha,z b hb] at e
    have v (p : Bool) : ori p 0 = 0 := by simp [ori]
    rw [v,v] at e
    have := L.large j hj x y hx.1 hy.1 ne
    omega
  · rintro rfl; simp [seed]

structure Grows (mix : Bool) (i : ℕ) (S T : Finset ℤ) : Prop where
  next : L.State mix (i+1) T
  extendsOld : S ⊆ T
  endpt : ∀ x ∈ T, x.natAbs ≤ H D i
  covers : mix=true ∨ i%3=0 → ∀ n, Target D i n → task i T n
  sparse : T.card ≤ 5*N D i
  late : ∀ x ∈ T, x ∉ S → X D i ≤ 5*x.natAbs

  layout : T=S ∨ ∃ R, T=(S∪send (L.primary i S)) ∪ send R ∧
    L.Patched i (S∪send (L.primary i S)) R ∧ R.card ≤ 2*D^(29693*i)
  main : mix=true ∨ i%3=0 → send (L.primary i S) ⊆ T

lemma advance (h : Large D) (hi : start ≤ i) (s : L.State mix i S) :
    ∃ T, L.Grows mix i S T := by
  have g := height h i
  have j := height_next h i
  have ru := s.ruler
  have low := s.low
  have safe := L.clean_mono s.safe (Nat.le_succ _)
  by_cases act : mix=true ∨ i%3=0
  case neg =>
    refine ⟨S,⟨⟨ru,s.size.trans (N_mono h (by omega)),?_,safe,s.ray⟩,Subset.refl _,?_,
      fun v => (act v).elim,by have := s.size; omega,fun _ u v => (v u).elim,
      Or.inl rfl,fun v => (act v).elim⟩⟩
    · intro a ha; have := low a ha; omega
    · intro a ha; have := low a ha; omega
  let M := L.primary i S
  let U := S ∪ send M
  have main : wide (X D i) M := L.primary_side hi S
  have xPos := room_top h hi
  have ru' : Ruler U := join_sheet low main (L.avoids_primary hi s.safe)
    (L.coherent_primary hi) (by omega) ru (L.ruler_primary hi)
  have count : U.card ≤ 3*N D i := by
    have mc : (send M).card ≤ 2*N D i := card_image_le.trans (L.count_primary i S)
    have := (card_union_le S (send M)).trans (Nat.add_le_add s.size mc)
    unfold U
    omega
  have mid : small (H D i) U := by
    intro a ha
    rcases mem_union.mp ha with x|x
    · have := low a x; omega
    · have := main.send a x; omega
  have cu : L.clean (i+1) U :=
    L.clean_union (by omega) safe (L.clean_primary h hi) (n:=top i) low main.send
  obtain ⟨R,p,sz,found⟩ := L.patch h hi count (L.bad i) (Subset.refl _)
  have w := L.patched_wide h hi p
  have total : (U∪send R).card ≤ 5*N D i := by
    have a : D^(29693*i) ≤ N D i := dmono h (by omega)
    have := L.few i hi
    have := card_union_le U (send R)
    have sc : (send R).card ≤ R.card := card_image_le
    omega
  have endpt : ∀ a ∈ U∪send R, a.natAbs ≤ H D i := by
    intro a ha
    rcases mem_union.mp ha with b|b
    · have := mid a b; omega
    · have := w.send a b; omega
  have finalRu := join_sheet mid w (L.patched_avoids p) p.label (by omega) ru' p.ruler
  have finalC := L.clean_union (by omega) cu (L.clean_patch h hi p) (n:=top i+1) mid w.send
  refine ⟨U∪send R,⟨⟨finalRu,?_,?_,finalC,?_⟩,subset_union_left.trans subset_union_left,
    endpt,?_,total,?_,Or.inr ⟨R,rfl,p,sz.trans (Nat.mul_le_mul_left _ (L.few i hi))⟩,
    fun _ => subset_union_right.trans subset_union_left⟩⟩
  · exact total.trans (absorb (m:=30000*i) (n:=30000*(i+1)) h (by decide) (by omega))
  · intro a ha
    have := endpt a ha
    omega
  · intro ray a ha
    have ph := act.resolve_left (by simp [ray])
    rcases mem_union.mp ha with u|u
    · rcases mem_union.mp u with v|v
      · exact s.ray ray _ v
      · exact L.primary_positive hi h ph v
    · exact L.patched_positive h hi p ph u
  · intro _ n hn
    by_cases e : n ∈ L.bad i
    · exact found n e hn
    exact (L.primary_cover hn e hi S).mono subset_union_left
  · intro a ha old
    rcases mem_union.mp ha with b|b
    · exact (main.send a ((mem_union.mp b).resolve_left old)).1
    · have := w.send a b; omega

end Supply

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! The monotone union retains the ordered-difference and unordered-sum laws. -/
variable {D i j n r : ℕ} {a b c d z : ℤ}

lemma target_exists (h : Large D) (hn : 0 < n) (hr : r<3) :
    ∃ i, start ≤ i ∧ i%3=r ∧ Target D i n := by
  have p : ∃ i, start ≤ i ∧ i%3=r ∧ n < N D i := by
    refine ⟨r+3*(start+n),by omega,by omega,?_⟩
    have a := index_small h (30000*(r+3*(start+n)))
    unfold N
    omega
  let i := Nat.find p
  obtain ⟨a,b,c⟩ := Nat.find_spec p
  refine ⟨i,a,b,hn,c,?_⟩
  change start ≤ i at a
  change i%3=r at b
  by_cases e : i<start+3
  · exact .inl e
  right
  apply le_of_not_gt
  intro t
  have g := Nat.find_min' p (show start ≤ i-3 ∧ (i-3)%3=r ∧ n < N D (i-3) from
    ⟨by omega,by omega,t⟩)
  change i ≤ i-3 at g
  omega

namespace Supply
variable (L : Supply D) (h : Large D) (mix : Bool)

def stages : ∀ k : ℕ, {S : Finset ℤ // L.State mix (start+k) S}
  | 0 => ⟨seed mix,L.initial h mix⟩
  | k+1 =>
    let old := stages k
    let ex := L.advance h (Nat.le_add_right _ _) old.property
    ⟨ex.choose,ex.choose_spec.next⟩

def block (k : ℕ) := (L.stages h mix k).val

lemma block_grows (k : ℕ) :
    L.Grows mix (start+k) (L.block h mix k) (L.block h mix (k+1)) := by
  unfold block
  rw [stages]
  exact (L.advance h (Nat.le_add_right _ _) (L.stages h mix k).property).choose_spec

lemma block_mono : Monotone (L.block h mix) := by
  apply monotone_nat_of_le_succ
  exact fun k => (L.block_grows h mix k).extendsOld

def result : Set ℤ := {z | ∃ k, z ∈ L.block h mix k}

lemma zero : 0 ∈ L.result h true := by
  refine ⟨0,?_⟩
  change (0:ℤ) ∈ seed true
  simp [seed]

lemma positive (ha : a ∈ L.result h false) : 0<a := by
  obtain ⟨k,hk⟩ := ha
  exact (L.stages h false k).property.ray rfl _ hk

lemma exact_cover (hi : start ≤ i) (hn : Target D i n) (v : mix=true ∨ i%3=0) :
    ∃ a ∈ L.result h mix, ∃ b ∈ L.result h mix,
      ori (paint i true) a - ori (paint i false) b = n ∧
      a.natAbs ≤ H D i ∧ b.natAbs ≤ H D i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  have g := L.block_grows h mix k
  obtain ⟨a,ha,b,hb,e⟩ := g.covers v n hn
  exact ⟨a,⟨k+1,ha⟩,b,⟨k+1,hb⟩,e,g.endpt a ha,g.endpt b hb⟩

lemma delta (ha : a ∈ L.result h mix) (hb : b ∈ L.result h mix)
    (hc : c ∈ L.result h mix) (hd : d ∈ L.result h mix)
    (e : a-b=c-d) : (a=c ∧ b=d) ∨ (a=b ∧ c=d) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  obtain ⟨u,hu⟩ := hc
  obtain ⟨v,hv⟩ := hd
  let x := k+l+u+v
  have incl (w : ℕ) {t : ℤ} (a : t ∈ L.block h mix w) (le : w ≤ x) :
      t ∈ L.block h mix x := L.block_mono h mix le a
  have R := (L.stages h mix x).property.ruler
  exact R.delta (incl k hk (by unfold x; omega)) (incl l hl (by unfold x; omega))
    (incl u hu (by unfold x; omega)) (incl v hv (by unfold x; omega)) e

lemma sigma (ha : a ∈ L.result h mix) (hb : b ∈ L.result h mix)
    (hc : c ∈ L.result h mix) (hd : d ∈ L.result h mix)
    (e : a+b=c+d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have := L.delta h mix ha hc hd hb (by omega)
  omega

lemma diff_cover (hz : z≠0) :
    ∃ i, start ≤ i ∧ Target D i z.natAbs ∧ ∃ a ∈ L.result h mix, ∃ b ∈ L.result h mix,
      a-b=z ∧ a.natAbs ≤ H D i ∧ b.natAbs ≤ H D i := by
  obtain ⟨i,hi,ph,hn⟩ := target_exists h (n:=z.natAbs) (by omega) (by decide : 0<3)
  obtain ⟨a,ha,b,hb,e,x,y⟩ := L.exact_cover h mix hi hn (.inr ph)
  simp only [paint,ph,if_true,ori] at e
  refine ⟨i,hi,hn,?_⟩
  rcases lt_or_gt_of_ne hz with l|l
  · exact ⟨b,hb,a,ha,by omega,y,x⟩
  · exact ⟨a,ha,b,hb,by omega,x,y⟩

lemma sum_cover (hz : z≠0) :
    ∃ i, start ≤ i ∧ Target D i z.natAbs ∧ ∃ a ∈ L.result h true, ∃ b ∈ L.result h true,
      a+b=z ∧ a.natAbs ≤ H D i ∧ b.natAbs ≤ H D i := by
  rcases lt_or_gt_of_ne hz with l|l
  · obtain ⟨i,hi,ph,hn⟩ := target_exists h (n:=z.natAbs) (by omega) (by decide : 2<3)
    obtain ⟨a,ha,b,hb,e,x,y⟩ := L.exact_cover h true hi hn (.inl rfl)
    simp [paint,ph,ori,abs_of_neg l] at e
    exact ⟨i,hi,hn,a,ha,b,hb,by omega,x,y⟩
  · obtain ⟨i,hi,ph,hn⟩ := target_exists h (n:=z.natAbs) (by omega) (by decide : 1<3)
    obtain ⟨a,ha,b,hb,e,x,y⟩ := L.exact_cover h true hi hn (.inl rfl)
    simp [paint,ph,ori,abs_of_pos l] at e
    exact ⟨i,hi,hn,a,ha,b,hb,by omega,x,y⟩

theorem perfect_diffs (z : ℤ) (hz : z≠0) :
    ∃! p : ℤ×ℤ, p.1 ∈ L.result h mix ∧ p.2 ∈ L.result h mix ∧ p.1-p.2=z := by
  obtain ⟨_,_,_,a,ha,b,hb,e,_⟩ := L.diff_cover h mix hz
  refine ⟨(a,b),⟨ha,hb,e⟩,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy,t⟩
  change x-y=z at t
  obtain ⟨rfl,rfl⟩ := (L.delta h mix hx hy ha hb (t.trans e.symm)).resolve_right (by omega)
  rfl

theorem perfect_sums (z : ℤ) :
    ∃! p : ℤ×ℤ, p.1 ∈ L.result h true ∧ p.2 ∈ L.result h true ∧ p.1≤p.2 ∧ p.1+p.2=z := by
  have ex : ∃ a ∈ L.result h true, ∃ b ∈ L.result h true, a≤b ∧ a+b=z := by
    by_cases e : z=0
    · exact ⟨_,L.zero h,_,L.zero h,by omega,by omega⟩
    obtain ⟨_,_,_,a,ha,b,hb,t,_⟩ := L.sum_cover h e
    rcases le_total a b with l|l
    · exact ⟨a,ha,b,hb,l,t⟩
    · exact ⟨b,hb,a,ha,l,by omega⟩
  obtain ⟨a,ha,b,hb,l,e⟩ := ex
  refine ⟨(a,b),⟨ha,hb,l,e⟩,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy,le,t⟩
  change x≤y at le
  change x+y=z at t
  have := L.sigma h true hx hy ha hb (t.trans e.symm)
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

end Supply

end PerfectRulers
end

set_option exponentiation.threshold 100000
noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Exact endpoint exponent. The calibration is done symbolically. -/

def Calibrated (D : ℕ) := D=128^29899

lemma calibration : ∃ D : ℕ, Large D ∧ Calibrated D := by
  refine ⟨128^29899,?_,rfl⟩
  unfold Large
  exact le_trans (by norm_num : 10^15 ≤ 128^8)
    (Nat.pow_le_pow_right (by decide) (by decide))

lemma scale_eq {D : ℕ} (e : Calibrated D) (i : ℕ) : X D i=D^(89700*i) := by
  unfold X B top
  rw [mul_pow,show 89700*i=3*i+89697*i by omega,pow_add]
  have v : 128^(89697*i)=D^(3*i) := by
    rw [e,←pow_mul,show 29899*(3*i)=89697*i by omega]
  rw [v]

lemma scale_eq_pow {D : ℕ} (e : Calibrated D) (i : ℕ) : (X D i)^100=(N D i)^299 := by
  rw [scale_eq e,N,←pow_mul,←pow_mul]
  rw [show 89700*i*100=30000*i*299 by omega]

lemma target_floor {D i n : ℕ} (h : Large D) (_hi : start ≤ i) (hn : Target D i n) :
    N D i ≤ N D (start+3) * n := by
  rcases hn.2.2 with v|a
  · have r : N D i ≤ N D (start+3) := N_mono h (by omega)
    exact r.trans (Nat.le_mul_of_pos_right _ hn.1)
  apply le_trans _ (Nat.mul_le_mul_left (N D (start+3)) a)
  unfold N
  rw [←pow_add]
  apply dmono h
  unfold start
  omega

def constant (D : ℕ) := B D^100 * N D (start+3)^299

lemma constant_pos {D : ℕ} (h : Large D) : 0 < constant D := by
  have := h.base_ge
  exact Nat.mul_pos (pow_pos (by omega) _) (pow_pos (N_pos h _) _)

lemma height_power {D i n : ℕ} (h : Large D) (cal : Calibrated D)
    (hi : start ≤ i) (hn : Target D i n) :
    H D i ^ 100 ≤ constant D * n^299 := by
  rw [H,pow_succ' (B D) (top i),mul_pow]
  change B D^100 * (X D i)^100 ≤ _
  rw [scale_eq_pow cal,constant,mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (target_floor h hi hn) _)

namespace Supply
variable {D : ℕ} (L : Supply D) (h : Large D) (cal : Calibrated D)
  {a b : ℤ} {mix : Bool}

include cal in
lemma diff_power (ha : a ∈ L.result h mix) (hb : b ∈ L.result h mix) (ne : a≠b) :
    (max a.natAbs b.natAbs)^100 ≤ constant D * (a-b).natAbs^299 := by
  obtain ⟨i,hi,t,c,hc,d,hd,g,x,y⟩ := L.diff_cover h mix (z:=a-b) (by omega)
  have := L.delta h mix ha hb hc hd g.symm
  exact (Nat.pow_le_pow_left (show max a.natAbs b.natAbs ≤ H D i by omega) 100).trans
    (height_power h cal hi t)

include cal in
lemma sum_power (ha : a ∈ L.result h true) (hb : b ∈ L.result h true) :
    (max a.natAbs b.natAbs)^100 ≤ constant D * (a+b).natAbs^299 := by
  by_cases e : a+b=0
  · have := L.sigma h true ha hb (L.zero h) (L.zero h) (by omega)
    have u : a=0 := by omega
    have v : b=0 := by omega
    rw [u,v]
    simp
  obtain ⟨i,hi,t,c,hc,d,hd,g,x,y⟩ := L.sum_cover h e
  have := L.sigma h true ha hb hc hd g.symm
  exact (Nat.pow_le_pow_left (show max a.natAbs b.natAbs ≤ H D i by omega) 100).trans
    (height_power h cal hi t)

end Supply

/-- A single set with one unordered representation of every sum and one ordered
representation of every nonzero difference, with uniform endpoint bounds. -/
theorem simultaneous :
    ∃ (A : Set ℤ) (C : ℕ), 0 < C ∧ 0 ∈ A ∧
      (∀ z : ℤ, ∃! p : ℤ×ℤ, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1≤p.2 ∧ p.1+p.2=z) ∧
      (∀ z : ℤ, z≠0 → ∃! p : ℤ×ℤ, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1-p.2=z) ∧
      ∀ a ∈ A, ∀ b ∈ A,
        (max a.natAbs b.natAbs)^100 ≤ C * (a+b).natAbs^299 ∧
        (a≠b → (max a.natAbs b.natAbs)^100 ≤ C * (a-b).natAbs^299) := by
  obtain ⟨D,h,cal⟩ := calibration
  obtain ⟨L⟩ := supply_exists h
  exact ⟨L.result h true,_,constant_pos h,L.zero h,L.perfect_sums h,L.perfect_diffs h true,
    fun _ ha _ hb => ⟨L.sum_power h cal ha hb,L.diff_power h cal ha hb⟩⟩

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

variable {D i j n : ℕ}

def PositivePerfect (A : Set ℕ) :=
  0 ∉ A ∧ ∀ n : ℕ, 0 < n → ∃! b : ℕ, b ∈ A ∧ b+n ∈ A

def Endpoint (A : Set ℕ) (n a : ℕ) :=
  a ∈ A ∧ ∃ b ∈ A, a=b+n

def IntegerPerfect (A : Set ℕ) :=
  0 ∉ A ∧ A.offDiag.BijOn (fun (a,b) => (a-b : ZMod 0)) {x : ZMod 0 | x ≠ 0}

lemma PositivePerfect.uniq {A : Set ℕ} (h : PositivePerfect A) {a b c d : ℕ}
    (ha : a∈A) (hb : b∈A) (hc : c∈A) (hd : d∈A)
    (lt : b < a) (e : (a:ℤ)-b=(c:ℤ)-d) : a=c ∧ b=d := by
  have eq : b=d := (h.2 (a-b) (by omega)).unique
    ⟨hb,by rwa [show b+(a-b)=a by omega]⟩ ⟨hd,by rwa [show d+(a-b)=c by omega]⟩
  omega

lemma PositivePerfect.integer {A : Set ℕ} (h : PositivePerfect A) : IntegerPerfect A := by
  refine ⟨h.1,?_,?_,?_⟩
  · rintro ⟨a,b⟩ hab
    obtain ⟨_,_,ne⟩ := Set.mem_offDiag.mp hab
    change (a:ℤ)-b ≠ 0
    omega
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd e
    obtain ⟨ha,hb,ne⟩ := Set.mem_offDiag.mp hab
    obtain ⟨hc,hd,_⟩ := Set.mem_offDiag.mp hcd
    change (a:ℤ)-b=(c:ℤ)-d at e
    change a≠b at ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · obtain ⟨u,v⟩ := h.uniq hb ha hd hc lt (by omega)
      exact Prod.ext v u
    · obtain ⟨u,v⟩ := h.uniq ha hb hc hd lt e
      exact Prod.ext u v
  · intro z hz
    change z ≠ 0 at hz
    change ℤ at z
    change z ≠ (0:ℤ) at hz
    obtain ⟨b,⟨hb,hb'⟩,_⟩ := h.2 z.natAbs (by omega)
    rcases lt_or_gt_of_ne hz with l|l
    · refine ⟨(b,b+z.natAbs),Set.mem_offDiag.mpr ⟨hb,hb',?_⟩,?_⟩
      · change b≠b+z.natAbs; omega
      · change (b:ℤ)-↑(b+z.natAbs)=z; omega
    · refine ⟨(b+z.natAbs,b),Set.mem_offDiag.mpr ⟨hb',hb,?_⟩,?_⟩
      · change b+z.natAbs≠b; omega
      · change (↑(b+z.natAbs):ℤ)-b=z; omega

namespace Supply
variable (L : Supply D) (h : Large D)

def ray : Set ℕ := {x | (x:ℤ) ∈ L.result h false}

lemma perfect : PositivePerfect (L.ray h) := by
  constructor
  · intro ha
    have v : (0:ℤ)<↑(0:ℕ) := L.positive h ha
    omega
  intro n hn
  obtain ⟨⟨a,b⟩,g,x⟩ := L.perfect_diffs h false n (by omega)
  obtain ⟨u,v,t⟩ := g
  change a-b=n at t
  have pos := L.positive h v
  refine ⟨b.toNat,⟨?_,?_⟩,?_⟩
  · change (↑b.toNat:ℤ) ∈ L.result h false
    rwa [show (↑b.toNat:ℤ)=b by omega]
  · change (↑(b.toNat+n):ℤ) ∈ L.result h false
    rwa [show (↑(b.toNat+n):ℤ)=a by omega]
  · rintro d ⟨hd,hd'⟩
    have q := x (↑(d+n),↑d) ⟨hd',hd,by dsimp; omega⟩
    have := congrArg Prod.snd q
    dsimp at this
    omega

lemma endpoint_power (cal : Calibrated D) {a : ℕ}
    (hn : 0 < n) (e : Endpoint (L.ray h) n a) :
    a^100 ≤ constant D * n^299 := by
  obtain ⟨u,b,v,l⟩ := e
  have q := L.diff_power h cal (a:=a) (b:=b) (mix:=false) u v (by omega)
  rw [show (↑a-(b:ℤ)).natAbs=n by omega,show max (a:ℤ).natAbs (b:ℤ).natAbs=a by omega] at q
  exact q

end Supply

/-- A single positive perfect difference set has the uniform power bound 2.99.
The statement uses the literal bijection of ordered pairs onto the nonzero integers. -/
theorem power_saving :
    ∃ (A : Set ℕ) (C : ℕ), 0 < C ∧
      (0 ∉ A ∧ A.offDiag.BijOn (fun (a,b) => (a-b : ZMod 0)) {x : ZMod 0 | x ≠ 0}) ∧
      (∀ n : ℕ, 0 < n → ∃! b : ℕ, b ∈ A ∧ b+n ∈ A) ∧
      ∀ n a : ℕ, 0 < n → a∈A → (∃ b∈A,a=b+n) → a^100 ≤ C*n^299 := by
  obtain ⟨D,h,cal⟩ := calibration
  obtain ⟨L⟩ := supply_exists h
  exact ⟨L.ray h,_,constant_pos h,(L.perfect h).integer,(L.perfect h).2,
    fun _ _ hn ha hb => L.endpoint_power h cal hn ⟨ha,hb⟩⟩

end PerfectRulers
end

noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Packing of the repaired pairs. Between different repairs the spacing is
larger than the square of the label scale. -/

variable {D i j M n : ℕ} {S : Finset ℤ} {T : Sheet}

def apartAt (D i M : ℕ) (p : ℤ × ℤ) :=
  p.2 < p.1 ∧ D^(60000*i) < (p.1-p.2).natAbs ∧ (p.1-p.2).natAbs ≤ M

def extras (D i M : ℕ) (T : Sheet) :=
  (((raw T) ×ˢ (raw T)).filter (apartAt D i M)).image fun p => (p.1-p.2).natAbs

namespace Supply
variable (L : Supply D) (h : Large D) (cal : Calibrated D)

include h in
lemma count_extras (v : L.Patched i S T) (M : ℕ) :
    (extras D i M T).card ≤ (raw T).card * ((M / D^(60000*i) + 1) * 2) := by
  obtain ⟨f,hf⟩ := v.tint
  let R := D^(60000*i)
  let W := (raw T) ×ˢ (range (M / R + 1) ×ˢ (univ : Finset Bool))
  have c : W.card = (raw T).card * ((M / R + 1) * 2) := by
    rw [card_product,card_product,card_range,card_univ,Fintype.card_bool]
  rw [←c]
  apply card_image_le.trans
  apply hits_inj (fun p => (p.1,(p.1-p.2).natAbs / R,f p.2))
  · intro p hp e
    exact mem_product.mpr ⟨(mem_product.mp hp).1,mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right e.2.2)),mem_univ _⟩⟩
  rintro ⟨x,y⟩ hp ep ⟨u,w⟩ hq eq t
  obtain ⟨hy,hw⟩ := And.intro (mem_product.mp hp).2 (mem_product.mp hq).2
  simp only [Prod.mk.injEq] at t
  obtain ⟨rfl,e1,e2⟩ := t
  have := quotient_gap (dpos h _) e1
  have a : y<x := ep.1
  have b : w<x := eq.1
  rcases lt_trichotomy y w with l|rfl|l
  · have := hf w hw y hy l e2.symm
    omega
  · rfl
  · have := hf y hy w hw l e2
    omega

include h cal in
lemma thin_extras (v : L.Patched i S T) (t : T.card ≤ 2*D^(29693*i)) (ji : j < i) :
    (extras D i (X D j) T).card ≤ D^(59400*j) := by
  rw [scale_eq cal]
  by_cases le : 60000*i ≤ 89700*j
  · have c : D^(89700*j) / D^(60000*i) = D^(89700*j-60000*i) := by
      rw [←Nat.mul_div_cancel_left (D^(89700*j-60000*i)) (dpos h (60000*i)),
        ←pow_add,Nat.add_sub_of_le le]
    have m := L.count_extras h v (D^(89700*j))
    rw [c] at m
    have g := dpos h (89700*j-60000*i)
    have r : (raw T).card ≤ T.card := card_image_le
    calc
      _ ≤ _ := m
      _ ≤ (2*D^(29693*i))*(4*D^(89700*j-60000*i)) :=
        Nat.mul_le_mul (r.trans t) (by omega)
      _ = 8*D^(29693*i+(89700*j-60000*i)) := by rw [pow_add]; ring
      _ ≤ _ := absorb h (by decide) (by omega)
  have p := dmono (m:=89700*j) (n:=60000*i) h (by omega)
  apply card_image_le.trans
  change hits _ (apartAt D i (D^(89700*j))) ≤ _
  rw [hits_zero (by intro x _ u; exact (not_lt_of_ge p) (u.2.1.trans_le u.2.2))]
  omega

end Supply

end PerfectRulers
end

set_option exponentiation.threshold 1000
noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! A small value obtained with a new endpoint must be an internal gap.
If the endpoint is small compared with the 299/100 power of the value,
the gap cannot be the one for which the pair was inserted. -/

def Early (A : Set ℤ) (n : ℕ) :=
  ∃ a ∈ A, ∃ b ∈ A, ((a-b).natAbs=n ∨ (a+b).natAbs=n) ∧
    (5 * max a.natAbs b.natAbs)^100 < n^299

def earlyCount (A : Set ℤ) (M : ℕ) := hits (range (M+1)) (Early A)

variable {D i j n R : ℕ} {S : Finset ℤ} {T : Sheet}

lemma Early.pos {A : Set ℤ} (e : Early A n) : 0<n := by
  obtain ⟨_,_,_,_,_,v⟩ := e
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at v

lemma Early.level {a b : ℤ} (cal : Calibrated D)
    (g : X D i ≤ 5 * max a.natAbs b.natAbs)
    (u : (5 * max a.natAbs b.natAbs)^100 < n^299) : N D i < n := by
  by_contra! e
  have p := Nat.pow_le_pow_left g 100
  rw [scale_eq_pow cal] at p
  exact (Nat.pow_le_pow_left e 299).not_gt (p.trans_lt u)

lemma gap_inside (cal : Calibrated D) (sm : small R S) (w : wide R T)
    (a : X D i ≤ R) (m : 128*n ≤ R)
    (e : Early ↑(S ∪ send T : Finset ℤ) n) :
    Early S n ∨ (N D i < n ∧ ∃ x ∈ raw T, ∃ y ∈ raw T, y < x ∧ x-y=n) := by
  have pos := e.pos
  obtain ⟨x,hx,y,hy,u,v⟩ := e
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact .inl ⟨x,hx,y,hy,u,v⟩
  · have := sm x hx; have := w.send y hy; omega
  · have := w.send x hx; have := sm y hy; omega
  have := w.send x hx
  right
  refine ⟨Early.level cal (by omega) v,?_⟩
  obtain ⟨x',p,hp,rfl⟩ := signed_mem.mp hx
  obtain ⟨y',q,hq,rfl⟩ := signed_mem.mp hy
  have b := raw_mem.mpr ⟨p,hp⟩
  have c := raw_mem.mpr ⟨q,hq⟩
  have := w _ b; have := w _ c
  have d : x'-y'=n ∨ y'-x'=n := by
    cases p <;> cases q <;> simp only [ori,if_true,Bool.false_eq_true,if_false] at u <;> omega
  rcases d with d|d
  · exact ⟨_,b,_,c,by omega,d⟩
  · exact ⟨_,c,_,b,by omega,d⟩

namespace Supply
variable (L : Supply D) (h : Large D) (cal : Calibrated D)

include h cal in
lemma old_or_extra (hj : start ≤ j) (ji : j < i)
    (sm : small (X D i) S) (t : L.Patched i (S∪send (L.primary i S)) T)
    (mn : n ≤ X D j) (e : Early ↑((S∪send (L.primary i S))∪send T : Finset ℤ) n) :
    Early S n ∨ n ∈ (L.reserve j).image Int.natAbs ∨ n ∈ extras D i (X D j) T := by
  have hi := hj.trans ji.le
  have g : 128*X D j ≤ X D i := pow_jump h (by unfold top; omega)
  have gr := height h i
  have w := L.primary_side hi S
  have all : small (H D i) (S∪send (L.primary i S)) := by
    intro a ha
    rcases mem_union.mp ha with u|u
    · have := sm a u; omega
    · have := w.send a u; omega
  rcases gap_inside (i:=i) cal all (L.patched_wide h hi t) (by omega) (by omega) e with
    m|⟨gt,x,hx,y,hy,lt,eq⟩
  · rcases gap_inside (i:=i) cal sm w le_rfl (by omega) m with old|⟨gt,x,hx,y,hy,lt,eq⟩
    · exact .inl old
    obtain ⟨u,hu,_,rfl⟩ := L.raw_primary.mp hx
    obtain ⟨v,hv,_,rfl⟩ := L.raw_primary.mp hy
    have ne : u.label≠v.label := by
      intro d
      have := L.label_diff hi d lt
      have := hu.1.2.1
      omega
    have a := L.shelter i j hj ji u v hu.1 hv.1 ne (by omega)
    exact .inr (.inl (mem_image.mpr ⟨_,a,by omega⟩))
  refine .inr (.inr (mem_image.mpr ⟨(x,y),mem_filter.mpr
    ⟨mem_product.mpr ⟨hx,hy⟩,lt,?_,?_⟩,?_⟩))
  · change D^(60000*i) < (x-y).natAbs
    by_contra! q
    obtain ⟨p,hp⟩ := raw_mem.mp hx
    obtain ⟨r,hr⟩ := raw_mem.mp hy
    obtain ⟨k,hk,_,eq',_⟩ := t.pair _ _ hp _ _ hr lt (L.prior_short (by omega) (by omega))
    have := hk.2.1
    omega
  · dsimp; omega
  · dsimp; omega

end Supply

end PerfectRulers
end


noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

variable {D i j k n M : ℕ} {S : Finset ℤ}

lemma Early.records (e : Early S n) : n ∈ (diffs (mirror S)).image Int.natAbs := by
  obtain ⟨a,ha,b,hb,l|l,_⟩ := e
  · exact mem_image.mpr ⟨_,mem_diffs.mpr ⟨_,mirror_mem ha true,_,mirror_mem hb true,rfl⟩,l⟩
  · exact mem_image.mpr ⟨_,mem_diffs.mpr ⟨_,mirror_mem ha true,_,mirror_mem hb false,rfl⟩,
      by simpa [ori] using l⟩

namespace Supply

variable (L : Supply D) (h : Large D) (cal : Calibrated D) (mix : Bool)

lemma in_block {x : ℤ} (u : x ∈ L.result h mix)
    (b : 5*x.natAbs < X D (start+k)) : x ∈ L.block h mix k := by
  obtain ⟨l,hl⟩ := u
  induction l with
  | zero => exact L.block_mono h mix (Nat.zero_le _) hl
  | succ l ih =>
    by_cases e : l<k
    · exact L.block_mono h mix e hl
    apply ih
    by_contra t
    have a := (L.block_grows h mix l).late x hl t
    have : X D (start+k) ≤ X D (start+l) :=
      Nat.pow_le_pow_right (by have := h.base_ge; omega) (by unfold top; omega)
    omega

include cal in
lemma early_block (e : Early (L.result h mix) n) (le : n ≤ N D (start+k)) :
    Early (L.block h mix k) n := by
  obtain ⟨a,ha,b,hb,w,v⟩ := e
  have lt : 5 * max a.natAbs b.natAbs < X D (start+k) := by
    by_contra! t
    exact le.not_gt (Early.level cal t v)
  exact ⟨a,L.in_block h mix ha (by omega),b,L.in_block h mix hb (by omega),w,v⟩

include cal in
lemma reached (k r : ℕ) :
    let j := start+k
    ∃ W : Finset ℕ, W.card ≤ 101*D^(60000*j)+r*D^(59400*j) ∧
      (L.reserve j).image Int.natAbs ⊆ W ∧
      ∀ n ≤ X D j, Early (L.block h mix (k+1+r)) n → n ∈ W := by
  let j := start+k
  have hj : start ≤ j := Nat.le_add_right _ _
  induction r with
  | zero =>
    let S := L.block h mix (k+1)
    refine ⟨(diffs (mirror S)).image Int.natAbs ∪ (L.reserve j).image Int.natAbs,?_,
      subset_union_right,fun _ _ e => mem_union_left _ e.records⟩
    have s : S.card ≤ 5*N D j := (L.block_grows h mix k).sparse
    have g : (mirror S).card ≤ 10*N D j := by
      apply (card_union_le _ _).trans
      have a : (S.image Neg.neg).card ≤ S.card := card_image_le
      omega
    have w : (mirror S).card^2 ≤ 100*D^(60000*j) := by
      apply (Nat.pow_le_pow_left g 2).trans_eq
      rw [mul_pow,N,←pow_mul,show 30000*j*2=60000*j by omega]; rfl
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (card_image_le.trans ((diffs_bound _).trans w))
      (card_image_le.trans (L.room _ hj))).trans
    dsimp only [j]
    omega
  | succ r ih =>
    obtain ⟨W,b,sub,c⟩ := ih
    let m := k+1+r
    have ji : j < start+m := by unfold j m; omega
    have u := L.block_grows h mix m
    rcases u.layout with old|⟨T,eq,t,sz⟩
    · refine ⟨W,b.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ r)) _),sub,?_⟩
      intro n hn e
      apply c n hn
      change Early (L.block h mix (m+1)) n at e
      rwa [old] at e
    refine ⟨W ∪ extras D (start+m) (X D j) T,?_,sub.trans subset_union_left,?_⟩
    · apply (card_union_le _ _).trans
      rw [Nat.succ_mul r]
      have u := L.thin_extras h cal t sz ji
      unfold j at u ⊢
      omega
    intro n hn e
    change Early (L.block h mix (m+1)) n at e
    rw [eq] at e
    rcases L.old_or_extra h cal hj ji (L.stages h mix m).property.low t hn e with a|a|a
    · exact mem_union_left _ (c _ hn a)
    · exact mem_union_left _ (sub a)
    · exact mem_union_right _ a

include cal in
theorem early_scale (hj : start ≤ j) : earlyCount (L.result h mix) (X D j) ≤ 102*D^(60000*j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  let j := start+k
  obtain ⟨W,b,_,c⟩ := L.reached h cal mix k (2*j)
  apply le_trans (b:=W.card)
  · unfold earlyCount hits
    apply card_le_card
    intro n hn
    obtain ⟨r,e⟩ := mem_filter.mp hn
    have m : n ≤ X D j := Nat.le_of_lt_succ (mem_range.mp r)
    apply c _ m
    apply L.early_block h cal mix e
    apply m.trans
    rw [scale_eq cal,N]
    exact dmono h (by unfold j; omega)
  have l : 2*j ≤ D^(2*j) := by have := index_small h (2*j); omega
  have p : 2*j*D^(59400*j) ≤ D^(60000*j) := by
    apply (Nat.mul_le_mul_right _ l).trans
    rw [←pow_add]
    exact dmono h (by omega)
  exact b.trans (show 101*D^(60000*j)+2*j*D^(59400*j) ≤ 102*D^(60000*j) by omega)

end Supply

end PerfectRulers
end




noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! Almost all large labels in a difference stage need their own fresh pair. -/

set_option exponentiation.threshold 1000

variable {D i j n k M : ℕ} {S : Finset ℤ}

lemma stage_small (cal : Calibrated D) (s : small (X D i) S)
    (hn : N D i < 2*n) (t : task i S n) :
    Early S n := by
  obtain ⟨a,ha,b,hb,f⟩ := t
  refine ⟨a,ha,b,hb,?_,?_⟩
  · cases h : paint i true <;> cases g : paint i false <;> simp [h,g,ori] at f <;> omega
  have u : 8*(5*max a.natAbs b.natAbs) ≤ X D i := by
    have := s a ha; have := s b hb; omega
  have v := Nat.pow_le_pow_left u 100
  rw [scale_eq_pow cal,mul_pow] at v
  have w := Nat.pow_lt_pow_left hn (by decide : 299≠0)
  rw [mul_pow] at w
  by_contra! le
  have c : 2^299 ≤ (8:ℕ)^100 := by
    rw [show (8:ℕ)=2^3 by decide,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  exact (Nat.mul_le_mul c le).not_gt (v.trans_lt w)

lemma Early.mono {A B : Set ℤ} (le : A⊆B) (e : Early A n) : Early B n := by
  obtain ⟨a,ha,b,hb,t⟩ := e
  exact ⟨a,le ha,b,le hb,t⟩


def face (A : Set ℤ) (p : Bool) (M : ℕ) :=
  (Icc 1 (M:ℤ)).filter fun x => ori p x ∈ A

namespace Supply
variable (L : Supply D) (h : Large D) (cal : Calibrated D) (mix : Bool)

include cal in
lemma lower_face (k : ℕ) (hi : 3*start ≤ start+k) (act : mix=true ∨ (start+k)%3=0) :
    N D (start+k) ≤ 4*(face (L.result h mix) (paint (start+k) true) (H D (start+k))).card := by
  let i := start+k
  let j := (2*i)/5
  change 3*start ≤ i at hi
  have h0 : start ≤ i := by omega
  have hj : start ≤ j := by unfold j; omega
  have ij : N D i ≤ X D j := by
    rw [scale_eq cal,N]
    exact dmono h (by unfold j; unfold start at hi; omega)
  let S := L.block h mix k
  let V := face (L.result h mix) (paint (start+k) true) (H D i)
  let E := (range (X D j+1)).filter (Early (L.result h mix))
  let J := Ico (N D i / 2 + 1) (N D i)
  let W := J \ (L.bad i ∪ E)
  have left : 2*N D (i-3) ≤ N D i := absorb h (by decide)
    (by unfold start at hi; omega)
  have valid (n : ℕ) (hn : n∈W) : Target D i n ∧ n∉L.bad i ∧ ¬task i S n := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hn
    obtain ⟨l,r⟩ := mem_Ico.mp a
    refine ⟨⟨by omega,r,.inr (by omega)⟩,fun v => b (mem_union_left _ v),?_⟩
    intro t
    apply b
    apply mem_union_right
    have e := stage_small cal (L.stages h mix k).property.low (by change N D i < _; omega) t
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),e.mono (fun _ u => ⟨k,u⟩)⟩
  have inj : W.card ≤ V.card := by
    apply card_le_card_of_injOn (fun n => L.site i ⟨n,true⟩)
    · intro n hn
      obtain ⟨a,b,c⟩ := valid n hn
      have z := L.zone i h0 ⟨n,true⟩ a
      have := room_top h h0
      have := height h i
      apply mem_filter.mpr
      dsimp only
      refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,k+1,?_⟩
      apply (L.block_grows h mix k).main act
      apply signed_mem.mpr
      exact ⟨_,_,L.primary_mem.mpr ⟨⟨n,true⟩,⟨a,b⟩,c,rfl,rfl⟩,rfl⟩
    · intro n hn m hm e
      by_contra ne
      have p := L.large i h0 ⟨n,true⟩ ⟨m,true⟩ (valid n hn).1 (valid m hm).1 ne
      dsimp only at e
      rw [e] at p
      simp at p
  have ec : E.card ≤ 102*D^(60000*j) := L.early_scale h cal mix hj
  have bc := L.few i h0
  have a : 16*E.card ≤ N D i := by
    apply (Nat.mul_le_mul_left _ ec).trans
    rw [←mul_assoc]
    exact absorb h (by decide) (by unfold j; unfold start at hi; omega)
  have b : 16*(L.bad i).card ≤ N D i :=
    (Nat.mul_le_mul_left _ bc).trans (absorb h (by decide) (by unfold start at hi; omega))
  have c : J ⊆ W ∪ (L.bad i ∪ E) := by
    intro n hn
    by_cases d : n∈L.bad i ∪ E
    · exact mem_union_right _ d
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hn,d⟩)
  have g := (card_le_card c).trans ((card_union_le _ _).trans (Nat.add_le_add inj (card_union_le _ _)))
  unfold J at g
  rw [Nat.card_Ico] at g
  have l : 16 ≤ N D i := by have := index_small h (30000*i); unfold N; unfold start at hi; omega
  change N D i ≤ 4*V.card
  omega

end Supply

end PerfectRulers
end



set_option exponentiation.threshold 1000
noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

/-! From a lower bound for the size of one side of the set to a lower
bound for early sums or differences of a specified sign. -/

def EarlyAt (A : Set ℤ) (p d : Bool) (n : ℕ) :=
  ∃ a ∈ A, ∃ b ∈ A, (if d then a-b else a+b) = ori p n ∧
    (5*max a.natAbs b.natAbs)^100 < n^299

def countAt (A : Set ℤ) (p d : Bool) (M : ℕ) := hits (range (M+1)) (EarlyAt A p d)

def value (d : Bool) (x y : ℤ) := if d then x-y else x+y

def pairsLt (S : Finset ℤ) := (S ×ˢ S).filter (fun p => p.2 < p.1)

variable {D i j k M n : ℕ} {S : Finset ℤ} {A : Set ℤ} {x y a b : ℤ} {p d : Bool}

lemma EarlyAt.early (e : EarlyAt A p d n) : Early A n := by
  obtain ⟨a,ha,b,hb,g,h⟩ := e
  refine ⟨a,ha,b,hb,?_,h⟩
  cases p <;> cases d <;> simp [ori] at g <;> omega

lemma count_le {m : ℕ} (le : M ≤ m) : countAt A p d M ≤ earlyCount A m := by
  unfold countAt earlyCount hits
  apply card_le_card
  intro n hn
  obtain ⟨r,e⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp r).trans_le (by omega)),e.early⟩

lemma tri_bound (S : Finset ℤ) : S.card^2 ≤ S.card+2*(pairsLt S).card := by
  let T := pairsLt S
  have sub : S ×ˢ S ⊆ S.image (fun x => (x,x)) ∪ (T ∪ T.image Prod.swap) := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    rcases lt_trichotomy a b with l|rfl|l
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨(b,a),mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,l⟩,rfl⟩))
    · exact mem_union_left _ (mem_image.mpr ⟨a,ha,rfl⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,l⟩))
  rw [sq,←card_product,two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))))

lemma value_pos (g : 1 ≤ y) (l : y < x) (d : Bool) : 0 < value d x y := by
  cases d <;> simp [value] <;> omega

lemma value_ori (p d : Bool) (x y : ℤ) :
    value d (ori p x) (ori p y) = ori p (value d x y) := by
  cases p <;> cases d <;> simp [value,ori] <;> omega

lemma ori_inj (p : Bool) (g : ori p a=ori p b) : a=b := by
  simpa only [ori_cancel] using congrArg (ori p) g

namespace Supply

variable (L : Supply D) (h : Large D) (mix : Bool)

lemma value_uniq (p d : Bool)
    (hx : ori p x ∈ L.result h mix) (hy : ori p y ∈ L.result h mix)
    (ha : ori p a ∈ L.result h mix) (hb : ori p b ∈ L.result h mix)
    (l : y < x) (r : b < a) (e : value d x y=value d a b) : x=a ∧ y=b := by
  have eq : value d (ori p x) (ori p y)=value d (ori p a) (ori p b) := by
    rw [value_ori,value_ori,e]
  cases d
  · rcases L.sigma h mix hx hy ha hb eq with g|g
    · exact ⟨ori_inj p g.1,ori_inj p g.2⟩
    · have := ori_inj p g.1; have := ori_inj p g.2; omega
  · rcases L.delta h mix hx hy ha hb eq with g|g
    · exact ⟨ori_inj p g.1,ori_inj p g.2⟩
    · have := ori_inj p g.1; omega

lemma face_tri (cal : Calibrated D) (p d : Bool) (m : 2*H D i ≤ M) :
    (pairsLt (face (L.result h mix) p (H D i))).card ≤
      N D (i+1)+1+countAt (L.result h mix) p d M := by
  let T := (range (M+1)).filter (EarlyAt (L.result h mix) p d)
  have e : N D (i+1)+1+countAt (L.result h mix) p d M =
      (range (N D (i+1)+1)).card + T.card := by rw [card_range]; rfl
  rw [e]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card_of_injOn (fun t => (value d t.1 t.2).toNat)
  · rintro ⟨x,y⟩ ht
    obtain ⟨w,l⟩ := mem_filter.mp ht
    change y < x at l
    obtain ⟨hx,hy⟩ := mem_product.mp w
    obtain ⟨rx,ax⟩ := mem_filter.mp hx
    obtain ⟨ry,ay⟩ := mem_filter.mp hy
    obtain ⟨ux,vx⟩ := mem_Icc.mp rx
    obtain ⟨uy,vy⟩ := mem_Icc.mp ry
    have t := value_pos uy l d
    dsimp only
    by_cases a : (value d x y).toNat ≤ N D (i+1)
    · exact mem_union_left _ (mem_range.mpr (by omega))
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,_,ax,_,ay,?_,?_⟩
    · cases d <;> simp only [value,if_true,Bool.false_eq_true,if_false] <;> omega
    · change value d (ori p x) (ori p y) = _
      rw [value_ori,Int.toNat_of_nonneg t.le]
    · have v := height_next h i
      rw [ori_abs,ori_abs]
      have u : 5*max x.natAbs y.natAbs ≤ X D (i+1) := by omega
      apply (Nat.pow_le_pow_left u 100).trans_lt
      rw [scale_eq_pow cal]
      exact Nat.pow_lt_pow_left (lt_of_not_ge a) (by decide)
  · rintro ⟨x,y⟩ ht ⟨a,b⟩ hs eq
    obtain ⟨w,l⟩ := mem_filter.mp ht
    obtain ⟨w',l'⟩ := mem_filter.mp hs
    obtain ⟨hx,hy⟩ := mem_product.mp w
    obtain ⟨ha,hb⟩ := mem_product.mp w'
    have xy := value_pos (mem_Icc.mp (mem_filter.mp hy).1).1 l d
    have ab := value_pos (mem_Icc.mp (mem_filter.mp hb).1).1 l' d
    dsimp only at eq xy ab
    have g := L.value_uniq h mix p d (mem_filter.mp hx).2 (mem_filter.mp hy).2
      (mem_filter.mp ha).2 (mem_filter.mp hb).2 l l' (by dsimp; omega)
    exact Prod.ext g.1 g.2

end Supply

end PerfectRulers
end


noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

variable {D i j k M n : ℕ} {A : Set ℤ} {p d : Bool}

def cutoff (D : ℕ) := 2*H D (3*start+2)

lemma H_mono (h : Large D) (le : i ≤ j) : H D i ≤ H D j :=
  Nat.pow_le_pow_right (by have := h.base_ge; omega) (by unfold top; omega)

lemma window (h : Large D) (p : Bool) (m : cutoff D ≤ M) :
    ∃ k : ℕ, 3*start ≤ start+k ∧ paint (start+k) true=p ∧ (p=true → (start+k)%3=0) ∧
      2*H D (start+k) ≤ M ∧ 5*M < X D (start+k+4) := by
  let r : ℕ := if p then 0 else 2
  let f := fun j : ℕ => 3*start + r + 3*j
  have e : ∃ j, M < 2*H D (f j) := by
    refine ⟨M,?_⟩
    have a := height h (f M)
    have b := room_top h (i:=f M) (by unfold f; omega)
    have c := index_small h (30000*f M)
    unfold N at b
    unfold f at *
    omega
  have lo : 2*H D (f 0) ≤ M := by
    apply le_trans _ m
    apply Nat.mul_le_mul_left
    apply H_mono h
    unfold f r
    split <;> omega
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find e ≠ 0 by intro z; have g := Nat.find_spec e; rw [z] at g; omega)
  have v := Nat.find_min e (m:=j) (by omega)
  have w := Nat.find_spec e
  rw [eq,Nat.succ_eq_add_one] at w
  have y := height_next h (f (j+1))
  have a : f (j+1) + 1 = f j + 4 := by unfold f; omega
  rw [a] at y
  have l : start ≤ f j := by unfold f; omega
  obtain ⟨k,z⟩ := Nat.exists_eq_add_of_le l
  refine ⟨k,?_⟩
  rw [←z]
  refine ⟨by unfold f; omega,?_,?_,by omega,by omega⟩
  · cases p <;> simp [paint,f,r]
  · intro u; simp [f,r,u]

lemma face_mono (p : Bool) (m : n ≤ M) : face A p n ⊆ face A p M := by
  intro x hx
  obtain ⟨r,s⟩ := mem_filter.mp hx
  obtain ⟨l,w⟩ := mem_Icc.mp r
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,by omega⟩,s⟩

lemma square_cost (h : Large D) (hi : 3*start ≤ i)
    {a b : ℕ} (u : N D i ≤ 4*a)
    (v : a^2 ≤ a+2*(N D (i+1)+1+b)) : N D i ^ 2 ≤ 128*b := by
  have w : 256*(N D (i+1)) ≤ N D i ^2 := by
    unfold N
    rw [←pow_mul]
    exact absorb h (by decide) (by unfold start at hi; omega)
  have z : 2 ≤ N D (i+1) := by
    unfold N; have := index_small h (30000*(i+1)); omega
  have c := Nat.pow_le_pow_left u 2
  rw [mul_pow] at c
  have q : 2*a ≤ a^2+1 := by cases a <;> nlinarith
  omega

namespace Supply
variable (L : Supply D) (h : Large D) (cal : Calibrated D) (mix : Bool)

lemma face_cap (k : ℕ) (p : Bool) (up : 5*M < X D (start+k+4)) :
    (face (L.result h mix) p M).card ≤ 5*N D (start+k+4) := by
  have a := (L.block_grows h mix (k+3)).sparse
  apply le_trans _ (a.trans (Nat.mul_le_mul_left _ (N_mono h (show start+(k+3) ≤ start+k+4 by omega))))
  apply card_le_card_of_injOn (ori p)
  · intro x hx
    obtain ⟨r,c⟩ := mem_filter.mp hx
    obtain ⟨l,v⟩ := mem_Icc.mp r
    apply L.in_block h mix c
    rw [ori_abs,show start+(k+3+1)=start+k+4 by omega]
    omega
  · intro x _ y _ e
    exact ori_inj p e

include cal in
lemma sample (p d : Bool) (act : mix=true ∨ p=true) (m : cutoff D ≤ M) :
    ∃ i : ℕ, X D i ≤ M ∧ M ≤ X D (i+4) ∧
      (N D i ≤ 4*(face (L.result h mix) p M).card) ∧
      (face (L.result h mix) p M).card ≤ 5*N D (i+4) ∧
      N D i ^ 2 ≤ 128*countAt (L.result h mix) p d M ∧
      countAt (L.result h mix) p d M ≤ 102*N D (i+4)^2 := by
  obtain ⟨k,hi,ph,w,lo,up⟩ := window h p m
  have e := L.lower_face h cal mix k hi (act.imp_right w)
  rw [ph] at e
  have a := height h (start+k)
  refine ⟨start+k,by omega,by omega,e.trans (Nat.mul_le_mul_left _
    (card_le_card (face_mono p (by omega)))),L.face_cap h mix k p up,?_,?_⟩
  · apply square_cost h hi e
    exact (tri_bound _).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (L.face_tri h mix cal p d lo)) _)
  · apply (count_le (m:=X D (start+k+4)) (by omega)).trans
    apply (L.early_scale h cal mix (by omega)).trans_eq
    rw [N,←pow_mul,show 30000*(start+k+4)*2=60000*(start+k+4) by omega]

end Supply

end PerfectRulers
end



noncomputable section
namespace PerfectRulers
open Finset
open scoped Classical

set_option exponentiation.threshold 1000

/-- An integer-valued function has order X^(r/299), using integer inequalities. -/
def HasOrder (r : ℕ) (f : ℕ → ℕ) :=
  ∃ C M₀ : ℕ, 0 < C ∧ ∀ M ≥ M₀, M^r ≤ C*(f M)^299 ∧ (f M)^299 ≤ C*M^r

variable {D M i a b c r s u : ℕ}

lemma squeeze (lo : a^299 ≤ M^r) (up : M^r ≤ (u*a)^299)
    (l : a ≤ s*b) (v : b ≤ c*(u*a)) (sc : c ≤ s) :
    M^r ≤ (s*u)^299*b^299 ∧ b^299 ≤ (s*u)^299*M^r := by
  constructor
  · rw [←mul_pow]
    apply up.trans
    apply Nat.pow_le_pow_left
    exact (Nat.mul_le_mul_left u l).trans_eq (by ring)
  · apply le_trans _ (Nat.mul_le_mul_left ((s*u)^299) lo)
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (v.trans ((Nat.mul_le_mul_right _ sc).trans_eq (by ring))) _

lemma scale_four (D i : ℕ) : N D (i+4)=D^120000 * N D i := by
  unfold N
  rw [←pow_add,show 30000*(i+4)=120000+30000*i by omega]

namespace Supply
variable (L : Supply D) (h : Large D) (cal : Calibrated D) (mix p : Bool)

include cal in
theorem face_order (act : mix=true ∨ p=true) :
    HasOrder 100 (fun M => (face (L.result h mix) p M).card) := by
  refine ⟨(5*D^120000)^299,cutoff D,pow_pos (Nat.mul_pos (by decide) (dpos h _)) _,?_⟩
  intro M m
  obtain ⟨i,a,b,l,v,_,_⟩ := L.sample h cal mix p true act m
  have lo := Nat.pow_le_pow_left a 100
  have up := Nat.pow_le_pow_left b 100
  rw [scale_eq_pow cal] at lo
  rw [scale_eq_pow cal,scale_four] at up
  rw [scale_four] at v
  exact squeeze lo up (l.trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ 5))) v le_rfl

include cal in
theorem count_order (act : mix=true ∨ p=true) (d : Bool) :
    HasOrder 200 (countAt (L.result h mix) p d) := by
  refine ⟨(128*(D^120000)^2)^299,cutoff D,pow_pos (Nat.mul_pos (by decide)
    (pow_pos (dpos h _) _)) _,?_⟩
  intro M m
  obtain ⟨i,a,b,_,_,l,v⟩ := L.sample h cal mix p d act m
  have e1 : (N D i ^ 2)^299 ≤ M^200 := by
    rw [←pow_mul,show 2*299=299*2 by decide,pow_mul,←scale_eq_pow cal,←pow_mul]
    exact Nat.pow_le_pow_left a _
  have e2 : M^200 ≤ ((D^120000)^2 * N D i ^ 2)^299 := by
    rw [←mul_pow,←scale_four,←pow_mul,show 2*299=299*2 by decide,pow_mul,←scale_eq_pow cal,←pow_mul]
    exact Nat.pow_le_pow_left b _
  rw [scale_four,mul_pow] at v
  exact squeeze e1 e2 l v (by decide)

end Supply

/-- The simultaneous basis has the stated growth on both sides of zero,
and sharp two-sided bounds on the number of early representations for
each sign and each of the two operations separately. -/
theorem signed_profile :
    ∃ (A : Set ℤ) (C : ℕ), 0<C ∧ 0 ∈ A ∧
      (∀ z : ℤ, ∃! t : ℤ×ℤ, t.1∈A ∧ t.2∈A ∧ t.1≤t.2 ∧ t.1+t.2=z) ∧
      (∀ z : ℤ, z≠0 → ∃! t : ℤ×ℤ, t.1∈A ∧ t.2∈A ∧ t.1-t.2=z) ∧
      (∀ a∈A, ∀ b∈A, (max a.natAbs b.natAbs)^100 ≤ C*(a+b).natAbs^299 ∧
        (a≠b → (max a.natAbs b.natAbs)^100 ≤ C*(a-b).natAbs^299)) ∧
      ∀ p : Bool, HasOrder 100 (fun M => (face A p M).card) ∧
        ∀ d : Bool, HasOrder 200 (countAt A p d) := by
  obtain ⟨D,h,cal⟩ := calibration
  obtain ⟨L⟩ := supply_exists h
  exact ⟨L.result h true,_,constant_pos h,L.zero h,L.perfect_sums h,L.perfect_diffs h true,
    fun _ ha _ hb => ⟨L.sum_power h cal ha hb,L.diff_power h cal ha hb⟩,
    fun p => ⟨L.face_order h cal true p (.inl rfl),L.count_order h cal true p (.inl rfl)⟩⟩

/-- The positive set has the same order of growth and the same order
of exceptional count for positive differences. -/
theorem positive_profile :
    ∃ (A : Set ℤ) (C : ℕ), 0<C ∧ (∀ a ∈ A, 0<a) ∧
      (∀ z : ℤ, z≠0 → ∃! t : ℤ×ℤ, t.1∈A ∧ t.2∈A ∧ t.1-t.2=z) ∧
      (∀ a∈A, ∀ b∈A, a≠b → (max a.natAbs b.natAbs)^100 ≤ C*(a-b).natAbs^299) ∧
      HasOrder 100 (fun M => (face A true M).card) ∧ HasOrder 200 (countAt A true true) := by
  obtain ⟨D,h,cal⟩ := calibration
  obtain ⟨L⟩ := supply_exists h
  exact ⟨L.result h false,_,constant_pos h,fun _ => L.positive h,L.perfect_diffs h false,
    fun _ ha _ hb => L.diff_power h cal ha hb,
    L.face_order h cal false true (.inr rfl),L.count_order h cal false true (.inr rfl) true⟩

end PerfectRulers
end
#print axioms PerfectRulers.divAbs
#print axioms PerfectRulers.dvd_small
#print axioms PerfectRulers.small_congr
#print axioms PerfectRulers.dbl_congr
#print axioms PerfectRulers.coprime_sep
#print axioms PerfectRulers.prime_split
#print axioms PerfectRulers.sq_diff
#print axioms PerfectRulers.Mark.bound
#print axioms PerfectRulers.Mark.ext_z
#print axioms PerfectRulers.Mark.low_even
#print axioms PerfectRulers.digit_lt
#print axioms PerfectRulers.digit_congr
#print axioms PerfectRulers.Mark.view_congr
#print axioms PerfectRulers.Mark.view_dvd
#print axioms PerfectRulers.split_guard
#print axioms PerfectRulers.Test.code_lt
#print axioms PerfectRulers.Test.code_equal
#print axioms PerfectRulers.Test.val_bound
#print axioms PerfectRulers.Test.val_level
#print axioms PerfectRulers.Test.split_slot
#print axioms PerfectRulers.Test.slot_lt
#print axioms PerfectRulers.Test.mismatch
#print axioms PerfectRulers.Test.signs
#print axioms PerfectRulers.Test.sq_input
#print axioms PerfectRulers.Test.input_bd
#print axioms PerfectRulers.Test.input_eq
#print axioms PerfectRulers.Test.inputs_diff
#print axioms PerfectRulers.Test.alternative
#print axioms PerfectRulers.Test.sq_injective
#print axioms PerfectRulers.Test.single
#print axioms PerfectRulers.Large.ge
#print axioms PerfectRulers.Large.two
#print axioms PerfectRulers.Large.one
#print axioms PerfectRulers.Large.pos
#print axioms PerfectRulers.Large.base_ge
#print axioms PerfectRulers.dpos
#print axioms PerfectRulers.dmono
#print axioms PerfectRulers.dlt
#print axioms PerfectRulers.absorb
#print axioms PerfectRulers.absorb'
#print axioms PerfectRulers.index_small
#print axioms PerfectRulers.N_pos
#print axioms PerfectRulers.N_mono
#print axioms PerfectRulers.N_lt
#print axioms PerfectRulers.primePowerChoice
#print axioms PerfectRulers.Pane.bound
#print axioms PerfectRulers.pane_area
#print axioms PerfectRulers.paneChoice
#print axioms PerfectRulers.epoch_low
#print axioms PerfectRulers.epoch_mono
#print axioms PerfectRulers.reaches
#print axioms PerfectRulers.tick_le
#print axioms PerfectRulers.tick_min
#print axioms PerfectRulers.tick_close
#print axioms PerfectRulers.epoch_upper
#print axioms PerfectRulers.lifetime
#print axioms PerfectRulers.adjacent
#print axioms PerfectRulers.Pane.spaces
#print axioms PerfectRulers.calendar_exists
#print axioms PerfectRulers.pane_pair
#print axioms PerfectRulers.pane_up
#print axioms PerfectRulers.spread_zero
#print axioms PerfectRulers.spread_step
#print axioms PerfectRulers.spread_scale
#print axioms PerfectRulers.spread_dvd
#print axioms PerfectRulers.spread_bound
#print axioms PerfectRulers.spread_dif
#print axioms PerfectRulers.spread_inj
#print axioms PerfectRulers.spread_gap
#print axioms PerfectRulers.braid_zero
#print axioms PerfectRulers.braid_step
#print axioms PerfectRulers.braid_mod
#print axioms PerfectRulers.braid_div
#print axioms PerfectRulers.braid_drop
#print axioms PerfectRulers.braid_bound
#print axioms PerfectRulers.braid_dvd
#print axioms PerfectRulers.shrink
#print axioms PerfectRulers.stripe_zero
#print axioms PerfectRulers.stripe_step
#print axioms PerfectRulers.stripe_braid
#print axioms PerfectRulers.peel
#print axioms PerfectRulers.stripe_diff
#print axioms PerfectRulers.braid_equal
#print axioms PerfectRulers.braid_inj
#print axioms PerfectRulers.entry_new
#print axioms PerfectRulers.entry_push
#print axioms PerfectRulers.pack_bound
#print axioms PerfectRulers.entry_dif
#print axioms PerfectRulers.entry_single
#print axioms PerfectRulers.free_bound
#print axioms PerfectRulers.Pane.fit
#print axioms PerfectRulers.Pane.recover
#print axioms PerfectRulers.Pane.high_noise
#print axioms PerfectRulers.Frame.idx_ne
#print axioms PerfectRulers.Frame.sample_exists
#print axioms PerfectRulers.Frame.fit
#print axioms PerfectRulers.Frame.word_inj
#print axioms PerfectRulers.Frame.recover
#print axioms PerfectRulers.connect
#print axioms PerfectRulers.sign_lock
#print axioms PerfectRulers.coprime_label
#print axioms PerfectRulers.same_rows
#print axioms PerfectRulers.close_rows
#print axioms PerfectRulers.bmono
#print axioms PerfectRulers.room
#print axioms PerfectRulers.room_lo
#print axioms PerfectRulers.room_near
#print axioms PerfectRulers.room_top
#print axioms PerfectRulers.room_level
#print axioms PerfectRulers.Mark.low_bd
#print axioms PerfectRulers.twice_dist
#print axioms PerfectRulers.low_mod
#print axioms PerfectRulers.low_unique
#print axioms PerfectRulers.dense_eq
#print axioms PerfectRulers.same_exact
#print axioms PerfectRulers.close_exact
#print axioms PerfectRulers.pos_bd
#print axioms PerfectRulers.partners
#print axioms PerfectRulers.pow_jump
#print axioms PerfectRulers.word_gap
#print axioms PerfectRulers.off_large
#print axioms PerfectRulers.off_guard
#print axioms PerfectRulers.small_word
#print axioms PerfectRulers.hits_all_le
#print axioms PerfectRulers.hits_mono
#print axioms PerfectRulers.hits_zero
#print axioms PerfectRulers.hits_sum
#print axioms PerfectRulers.hits_swap
#print axioms PerfectRulers.hits_or
#print axioms PerfectRulers.hits_bound
#print axioms PerfectRulers.hits_inj
#print axioms PerfectRulers.hits_at_most_one
#print axioms PerfectRulers.sum_bound
#print axioms PerfectRulers.hits_product
#print axioms PerfectRulers.hits_fibers
#print axioms PerfectRulers.sum_if_card
#print axioms PerfectRulers.hits_filter
#print axioms PerfectRulers.hits_sum_r
#print axioms PerfectRulers.bad_fraction
#print axioms PerfectRulers.hit_injection
#print axioms PerfectRulers.recorded
#print axioms PerfectRulers.Frame.size_pos
#print axioms PerfectRulers.Frame.free_size
#print axioms PerfectRulers.Frame.only_one
#print axioms PerfectRulers.Frame.log_card
#print axioms PerfectRulers.Frame.overwrite_inj
#print axioms PerfectRulers.Frame.fixed_cost
#print axioms PerfectRulers.Frame.dist_cost
#print axioms PerfectRulers.Frame.retail_inj
#print axioms PerfectRulers.Frame.tail_fixed
#print axioms PerfectRulers.Frame.count_box
#print axioms PerfectRulers.Frame.tail_short
#print axioms PerfectRulers.Frame.dense_short
#print axioms PerfectRulers.mem_marks
#print axioms PerfectRulers.mark_count
#print axioms PerfectRulers.mem_pairs
#print axioms PerfectRulers.pair_count
#print axioms PerfectRulers.mem_kind
#print axioms PerfectRulers.kind_count
#print axioms PerfectRulers.Mark.same_kind
#print axioms PerfectRulers.Mark.kind_ext
#print axioms PerfectRulers.Mark.kind_dvd
#print axioms PerfectRulers.quotient_gap
#print axioms PerfectRulers.quotient_ext
#print axioms PerfectRulers.quotient_lt
#print axioms PerfectRulers.quotient_pay
#print axioms PerfectRulers.penalty_hits
#print axioms PerfectRulers.sum_ite_hits
#print axioms PerfectRulers.sum_penalty
#print axioms PerfectRulers.weight_sum
#print axioms PerfectRulers.potential_mod
#print axioms PerfectRulers.possible_count
#print axioms PerfectRulers.matched_window
#print axioms PerfectRulers.bucket_inj
#print axioms PerfectRulers.buckets_count
#print axioms PerfectRulers.candidate_count
#print axioms PerfectRulers.singular_sum
#print axioms PerfectRulers.weights_far
#print axioms PerfectRulers.far_sum
#print axioms PerfectRulers.short_empty
#print axioms PerfectRulers.tail_sum
#print axioms PerfectRulers.full_sum
#print axioms PerfectRulers.short_sum
#print axioms PerfectRulers.geom
#print axioms PerfectRulers.sum_exponents
#print axioms PerfectRulers.avoid_many
#print axioms PerfectRulers.short_risk
#print axioms PerfectRulers.far_risk
#print axioms PerfectRulers.Calendar.choose_one
#print axioms PerfectRulers.Calendar.run_ready
#print axioms PerfectRulers.Target.valid
#print axioms PerfectRulers.Target.earlier
#print axioms PerfectRulers.small_exclusion
#print axioms PerfectRulers.not_ok_count
#print axioms PerfectRulers.Calendar.point_eq
#print axioms PerfectRulers.Calendar.erased_bound
#print axioms PerfectRulers.Calendar.few
#print axioms PerfectRulers.Calendar.keep_ok
#print axioms PerfectRulers.Calendar.reserve_small
#print axioms PerfectRulers.Calendar.earlier_safe
#print axioms PerfectRulers.Calendar.separated
#print axioms PerfectRulers.supply_exists
#print axioms PerfectRulers.mem_diffs
#print axioms PerfectRulers.diffs_bound
#print axioms PerfectRulers.Has.mono
#print axioms PerfectRulers.Has.flip
#print axioms PerfectRulers.loose_ruler
#print axioms PerfectRulers.mem_two
#print axioms PerfectRulers.two_has
#print axioms PerfectRulers.two_ruler
#print axioms PerfectRulers.two_card
#print axioms PerfectRulers.blocked_card
#print axioms PerfectRulers.unblock
#print axioms PerfectRulers.unblock_apart
#print axioms PerfectRulers.unblock_flip
#print axioms PerfectRulers.raw_mem
#print axioms PerfectRulers.signed_mem
#print axioms PerfectRulers.formAt.mono
#print axioms PerfectRulers.formAt.flip
#print axioms PerfectRulers.ori_abs
#print axioms PerfectRulers.ori_cancel
#print axioms PerfectRulers.wide.send
#print axioms PerfectRulers.avoids.either
#print axioms PerfectRulers.Ruler.delta
#print axioms PerfectRulers.oriented_quad
#print axioms PerfectRulers.signed_ruler
#print axioms PerfectRulers.apart_sizes
#print axioms PerfectRulers.avoid_delta
#print axioms PerfectRulers.avoid_sum
#print axioms PerfectRulers.join_sheet
#print axioms PerfectRulers.task.mono
#print axioms PerfectRulers.aligned_pass
#print axioms PerfectRulers.crossed_pass
#print axioms PerfectRulers.Supply.clean_mono
#print axioms PerfectRulers.Supply.clean_union
#print axioms PerfectRulers.Supply.primary_mem
#print axioms PerfectRulers.Supply.raw_primary
#print axioms PerfectRulers.Supply.count_primary
#print axioms PerfectRulers.Supply.primary_side
#print axioms PerfectRulers.Supply.label_diff
#print axioms PerfectRulers.Supply.ruler_primary
#print axioms PerfectRulers.Supply.coherent_primary
#print axioms PerfectRulers.Supply.avoids_primary
#print axioms PerfectRulers.Supply.primary_cover
#print axioms PerfectRulers.Supply.primary_positive
#print axioms PerfectRulers.sign_split
#print axioms PerfectRulers.Supply.separate_signed
#print axioms PerfectRulers.Supply.clean_primary
#print axioms PerfectRulers.mirror_mem
#print axioms PerfectRulers.height
#print axioms PerfectRulers.height_next
#print axioms PerfectRulers.strip_bound
#print axioms PerfectRulers.Supply.prior_short
#print axioms PerfectRulers.Supply.prior_small
#print axioms PerfectRulers.Supply.prior_form
#print axioms PerfectRulers.Supply.prior_bound
#print axioms PerfectRulers.Supply.repair_cost
#print axioms PerfectRulers.Supply.free_place
#print axioms PerfectRulers.raw_repair
#print axioms PerfectRulers.send_union
#print axioms PerfectRulers.raw_union
#print axioms PerfectRulers.sides_task
#print axioms PerfectRulers.repair_task
#print axioms PerfectRulers.Supply.patched_small
#print axioms PerfectRulers.Supply.patch_step
#print axioms PerfectRulers.Supply.patched_avoids
#print axioms PerfectRulers.Supply.patched_wide
#print axioms PerfectRulers.Supply.patched_positive
#print axioms PerfectRulers.Supply.patched_far
#print axioms PerfectRulers.Supply.clean_patch
#print axioms PerfectRulers.Supply.patch
#print axioms PerfectRulers.Supply.initial
#print axioms PerfectRulers.Supply.advance
#print axioms PerfectRulers.target_exists
#print axioms PerfectRulers.Supply.block_grows
#print axioms PerfectRulers.Supply.block_mono
#print axioms PerfectRulers.Supply.zero
#print axioms PerfectRulers.Supply.positive
#print axioms PerfectRulers.Supply.exact_cover
#print axioms PerfectRulers.Supply.delta
#print axioms PerfectRulers.Supply.sigma
#print axioms PerfectRulers.Supply.diff_cover
#print axioms PerfectRulers.Supply.sum_cover
#print axioms PerfectRulers.Supply.perfect_diffs
#print axioms PerfectRulers.Supply.perfect_sums
#print axioms PerfectRulers.calibration
#print axioms PerfectRulers.scale_eq
#print axioms PerfectRulers.scale_eq_pow
#print axioms PerfectRulers.target_floor
#print axioms PerfectRulers.constant_pos
#print axioms PerfectRulers.height_power
#print axioms PerfectRulers.Supply.diff_power
#print axioms PerfectRulers.Supply.sum_power
#print axioms PerfectRulers.simultaneous
#print axioms PerfectRulers.PositivePerfect.uniq
#print axioms PerfectRulers.PositivePerfect.integer
#print axioms PerfectRulers.Supply.perfect
#print axioms PerfectRulers.Supply.endpoint_power
#print axioms PerfectRulers.power_saving
#print axioms PerfectRulers.Supply.count_extras
#print axioms PerfectRulers.Supply.thin_extras
#print axioms PerfectRulers.Early.pos
#print axioms PerfectRulers.Early.level
#print axioms PerfectRulers.gap_inside
#print axioms PerfectRulers.Supply.old_or_extra
#print axioms PerfectRulers.Early.records
#print axioms PerfectRulers.Supply.in_block
#print axioms PerfectRulers.Supply.early_block
#print axioms PerfectRulers.Supply.reached
#print axioms PerfectRulers.Supply.early_scale
#print axioms PerfectRulers.stage_small
#print axioms PerfectRulers.Early.mono
#print axioms PerfectRulers.Supply.lower_face
#print axioms PerfectRulers.EarlyAt.early
#print axioms PerfectRulers.count_le
#print axioms PerfectRulers.tri_bound
#print axioms PerfectRulers.value_pos
#print axioms PerfectRulers.value_ori
#print axioms PerfectRulers.ori_inj
#print axioms PerfectRulers.Supply.value_uniq
#print axioms PerfectRulers.Supply.face_tri
#print axioms PerfectRulers.H_mono
#print axioms PerfectRulers.window
#print axioms PerfectRulers.face_mono
#print axioms PerfectRulers.square_cost
#print axioms PerfectRulers.Supply.face_cap
#print axioms PerfectRulers.Supply.sample
#print axioms PerfectRulers.squeeze
#print axioms PerfectRulers.scale_four
#print axioms PerfectRulers.Supply.face_order
#print axioms PerfectRulers.Supply.count_order
#print axioms PerfectRulers.signed_profile
#print axioms PerfectRulers.positive_profile
