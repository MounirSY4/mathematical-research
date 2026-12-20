/-
Dense integer bases with prescribed representation functions
Mounir Sy
Mounir Sy directed this work with OpenAI Codex.
20 December 2026. Lean 4.33.0 with Mathlib v4.33.0.

Context: Cilleruelo and Nathanson, arXiv:0708.2853, after Theorem 3.
The finite block uses the logarithmic graph of Gómez Ruiz and Trujillo Solarte,
as used by Wang and Yang, arXiv:2611.01871v2. Here the shifted lift separates
sums of different lengths, including for blocks spanning zero. The quadratic
fold is from Ding and Wang, arXiv:2602.07743. The exact cutoffs for maximality
use a counting argument on signed sums of lower order.

All main results are in the namespace SignedBases. The statements use
multisets, allowing repetitions. The statements include
integer inequalities for the general windows, and Filter.limsup and
Filter.liminf for the exact constants in symmetric and positive intervals.
-/
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section
namespace SignedBases
open Finset
open scoped Classical

/-! The finite logarithmic graph. We use separate generators for the
extension and the multiplicative group. -/

open Polynomial

def splitPoly {F : Type*} [Field F] (s : Multiset F) : F[X] :=
  (s.map (fun x => X - C x)).prod

lemma topCoeff {F : Type*} [Field F] (s : Multiset F) :
    (splitPoly s).coeff s.card = 1 := by
  have mo : (splitPoly s).Monic :=
    monic_multiset_prod_of_monic _ _ (fun i _ => monic_X_sub_C i)
  simpa only [splitPoly, natDegree_multiset_prod_X_sub_C_eq_card] using mo.coeff_natDegree

lemma poly_rigidity {F K : Type*} [Field F] [Field K] [Algebra F K]
    {d : ℕ} {θ : K} (deg : (minpoly F θ).natDegree = d)
    {s t : Multiset F} (sz : s.card = t.card) (bd : s.card ≤ d + 1)
    (top : s.card = d + 1 → s.sum = t.sum)
    (val : aeval θ (splitPoly s) = aeval θ (splitPoly t)) : s = t := by
  have coeffs (i : ℕ) (hi : d ≤ i) :
      (splitPoly s).coeff i = (splitPoly t).coeff i := by
    rcases lt_trichotomy s.card i with h | h | h
    · have a : (splitPoly s).natDegree < i := by
        rwa [splitPoly, natDegree_multiset_prod_X_sub_C_eq_card]
      have b : (splitPoly t).natDegree < i := by
        rwa [splitPoly, natDegree_multiset_prod_X_sub_C_eq_card, ← sz]
      rw [coeff_eq_zero_of_natDegree_lt a, coeff_eq_zero_of_natDegree_lt b]
    · rw [← h, topCoeff, sz, topCoeff]
    · have h1 := multiset_prod_X_sub_C_coeff_card_pred s (by omega)
      have h2 := multiset_prod_X_sub_C_coeff_card_pred t (by omega)
      rw [show s.card-1=i by omega, top (by omega)] at h1
      rw [show t.card-1=i by omega] at h2
      exact h1.trans h2.symm
  have he : splitPoly s = splitPoly t := by
    by_contra e
    have hn := sub_ne_zero.mpr e
    have dd : minpoly F θ ∣ splitPoly s - splitPoly t :=
      minpoly.dvd _ _ (by rw [map_sub, val, sub_self])
    have hi := natDegree_le_of_dvd dd hn
    rw [deg] at hi
    have hf := leadingCoeff_ne_zero.mpr hn
    rw [leadingCoeff, coeff_sub, coeffs _ hi, sub_self] at hf
    exact hf rfl
  simpa only [splitPoly, roots_multiset_prod_X_sub_C] using congrArg roots he

lemma polyPower {F K : Type*} [Field F] [Field K] [Algebra F K]
    (θ g : K) (b : F → ℕ) (hb : ∀ a, g ^ b a = θ - algebraMap F K a)
    (s : Multiset F) : aeval θ (splitPoly s) = g ^ (s.map b).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [splitPoly]
  | cons a s ih =>
    simp only [splitPoly, Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X,
      aeval_C, Multiset.sum_cons, pow_add, hb]
    rw [← ih]
    rfl

/-- Logarithm sums alone distinguish shorter parameter multisets.
At full length they suffice together with the parameter sum in the field. -/
def Decodes {q : ℕ} (d : ℕ) (b : ZMod q → ℕ) : Prop :=
  ∀ s t : Multiset (ZMod q), s.card = t.card → s.card ≤ d+1 →
    (s.card = d+1 → s.sum = t.sum) → (s.map b).sum = (t.map b).sum → s = t

def ModDecodes {q : ℕ} (d : ℕ) (b : ZMod q → ℕ) : Prop :=
  ∀ s t : Multiset (ZMod q), s.card = t.card → s.card ≤ d+1 →
    (s.card = d+1 → s.sum = t.sum) →
      (s.map b).sum ≡ (t.map b).sum [MOD q^d-1] → s = t

lemma logs_modular (q d : ℕ) [Fact q.Prime] (hd : 2 ≤ d) :
    ∃ b : ZMod q → ℕ, (∀ a, b a < q^d-1) ∧ ModDecodes d b := by
  let K := GaloisField q d
  have hd0 : d ≠ 0 := by omega
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element_of_finite_top (ZMod q) K
  have deg : (minpoly (ZMod q) θ).natDegree = d :=
    ((Field.primitive_element_iff_minpoly_natDegree_eq (ZMod q) θ).mp hθ).trans
      (GaloisField.finrank q hd0)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have power (a : ZMod q) : ∃ n : ℕ, n < q^d-1 ∧ (g:K)^n = θ - algebraMap (ZMod q) K a := by
    have hn : θ - algebraMap (ZMod q) K a ≠ 0 := by
      intro e
      rw [sub_eq_zero.mp e, minpoly.eq_X_sub_C, natDegree_X_sub_C] at deg
      omega
    let u := Units.mk0 _ hn
    obtain ⟨n, en⟩ := (Submonoid.mem_powers_iff u g).mp
      (mem_powers_iff_mem_zpowers.mpr (hg u))
    refine ⟨n % orderOf g, ?_, ?_⟩
    · have v := (Nat.mod_lt n (orderOf_pos g)).trans_le orderOf_le_card
      rw [Nat.card_units] at v
      change n % orderOf g < Nat.card (GaloisField q d) - 1 at v
      rw [GaloisField.card q d hd0] at v
      omega
    · rw [← Units.val_pow_eq_pow_val, pow_mod_orderOf, en]
      rfl
  choose b bb hb using power
  refine ⟨b,bb,?_⟩
  intro s t e l v h
  apply poly_rigidity deg e l v
  rw [polyPower θ g b hb s, polyPower θ g b hb t]
  have cp : Nat.card Kˣ = q^d-1 := by
    rw [Nat.card_units]
    exact congrArg (fun x : ℕ => x-1) (GaloisField.card q d hd0)
  have per : g^(q^d-1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (cp ▸ orderOf_dvd_natCard g)
  rw [← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,pow_eq_pow_of_modEq h per]

lemma logs_exist (q d : ℕ) [Fact q.Prime] (hd : 2 ≤ d) :
    ∃ b : ZMod q → ℕ, (∀ a, b a < q^d) ∧ Decodes d b := by
  obtain ⟨b,bb,dec⟩ := logs_modular q d hd
  exact ⟨b,fun a => (bb a).trans_le (Nat.sub_le _ _),
    fun s t e l v eq => dec s t e l v (eq ▸ Nat.ModEq.refl _)⟩

end SignedBases
end



noncomputable section
namespace SignedBases
open Finset
open scoped Classical

/-! A cyclic separation lemma. The useful vectors are (the difference of
lengths, the difference of upper digits). We keep them outside an open
hexagon. -/

def wheel (a b : ℕ) : ℕ := a*a + a*b + b*b

structure Wheel (h c : ℕ) where
  pos : 0 < c
  shift : ℤ
  lo : 0 ≤ shift
  hi : shift < c
  clear : ∀ i j e : ℤ, j = shift*i + (c:ℤ)*e →
    -(h:ℤ) < i → i < h → -(h:ℤ) < j → j < h →
    -(h:ℤ) < i+j → i+j < h → i = 0 ∧ j = 0

lemma hexagon {a b x y : ℤ} (ha : 0 < a) (hb : 0 < b)
    (i j : ℤ) (ei : i = a*x + b*y) (ej : j = -(a+b)*x+a*y)
    (im : -(a+b) < i) (ip : i < a+b) (jm : -(a+b) < j) (jp : j < a+b)
    (km : -(a+b) < i+j) (kp : i+j < a+b) : i=0 ∧ j=0 := by
  have pairs (u : ℤ) : (u ≤ -1 ∧ a*u ≤ -a ∧ b*u ≤ -b) ∨
      (u = 0 ∧ a*u=0 ∧ b*u=0) ∨ (1 ≤ u ∧ a ≤ a*u ∧ b ≤ b*u) := by
    rcases lt_trichotomy u 0 with l|l|l
    · have o : u ≤ -1 := by omega
      exact Or.inl ⟨o,by nlinarith,by nlinarith⟩
    · exact Or.inr (Or.inl ⟨l,by rw [l,mul_zero],by rw [l,mul_zero]⟩)
    · have o : 1 ≤ u := by omega
      exact Or.inr (Or.inr ⟨o,by nlinarith,by nlinarith⟩)
  rw [neg_mul,add_mul] at ej
  rcases pairs x with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
    rcases pairs y with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega

lemma wheel_pos {a b : ℕ} (ha : 0 < a) : 0 < wheel a b := by
  unfold wheel
  positivity

lemma wheel_exists {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (co : Nat.Coprime a b) :
    Nonempty (Wheel (a+b) (wheel a b)) := by
  obtain ⟨u,v,hu⟩ := co.isCoprime
  let L := -((a:ℤ)+b)*u + a*v
  let c : ℤ := wheel a b
  have cp : 0 < c := by unfold c; exact_mod_cast (wheel_pos (b:=b) ha)
  refine ⟨⟨wheel_pos ha,L % c,Int.emod_nonneg _ cp.ne',Int.emod_lt_of_pos _ cp,?_⟩⟩
  intro i j e je im ip jm jp km kp
  push_cast at im ip jm jp km kp
  let t := e - (L / c)*i
  refine hexagon (x:=u*i-b*t) (y:=v*i+a*t) (by exact_mod_cast ha : 0 < (a:ℤ))
    (by exact_mod_cast hb : 0 < (b:ℤ)) i j ?_ ?_ im ip jm jp km kp
  · linear_combination -i * hu
  · have rep : j = L*i+c*t := by
      change j=L%c*i+c*e at je
      rw [je,Int.emod_def]
      unfold t
      ring
    rw [rep]
    unfold L c wheel
    push_cast
    ring

end SignedBases
end



noncomputable section
namespace SignedBases
open Finset
open scoped Classical

/-! Unordered representations, with repetitions allowed. -/

abbrev Bag := Multiset ℤ

def Uses (A : Set ℤ) (u : Bag) : Prop := ∀ x ∈ u, x ∈ A

variable {A B : Set ℤ} {u v s t : Bag} {x z : ℤ} {h r : ℕ}

@[simp] lemma uses_add : Uses A (u+v) ↔ Uses A u ∧ Uses A v := by
  simp [Uses,or_imp,forall_and]

@[simp] lemma uses_cons : Uses A (x ::ₘ u) ↔ x ∈ A ∧ Uses A u := by
  simp [Uses,or_imp,forall_and]

@[simp] lemma uses_empty : Uses A 0 := by simp [Uses]

lemma Uses.mono (au : Uses A u) (ab : A ⊆ B) : Uses B u :=
  fun x hx => ab (au x hx)

lemma Uses.down (au : Uses A u) (le : v ≤ u) : Uses A v :=
  fun x hx => au x (Multiset.mem_of_le le hx)

lemma Uses.zero (au : Uses ∅ u) : u=0 := by
  by_contra n
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero n
  exact au x hx

lemma Uses.common (au : Uses A u) (bu : Uses B u) (d : Disjoint A B) : u=0 := by
  apply Uses.zero
  exact fun x hx => (Set.disjoint_left.mp d (au x hx) (bu x hx)).elim

lemma Uses.split (e : Uses (A ∪ B) u) :
    ∃ s t : Bag, Uses A s ∧ Uses B t ∧ u = s+t := by
  induction u using Multiset.induction_on with
  | empty => exact ⟨0,0,uses_empty,uses_empty,by simp⟩
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := uses_cons.mp e
    obtain ⟨s,t,p,q,rfl⟩ := ih hu
    rcases ha with ha|ha
    · exact ⟨a ::ₘ s,t,uses_cons.mpr ⟨ha,p⟩,q,by simp⟩
    · exact ⟨s,a ::ₘ t,p,uses_cons.mpr ⟨ha,q⟩,by simp⟩

lemma Uses.pull {ι : Type*} {f : ι → ℤ} (e : Uses (Set.range f) u) :
    ∃ m : Multiset ι, m.map f = u := by
  induction u using Multiset.induction_on with
  | empty => exact ⟨0,rfl⟩
  | cons a u ih =>
    obtain ⟨⟨x,rfl⟩,hu⟩ := uses_cons.mp e
    obtain ⟨m,rfl⟩ := ih hu
    exact ⟨x ::ₘ m,by simp⟩

def Limited (A : Set ℤ) (R : ℕ) : Prop := ∀ z ∈ A, -(R:ℤ) ≤ z ∧ z ≤ R

lemma finite_limited (hf : A.Finite) : ∃ R : ℕ, Limited A R := by
  refine ⟨hf.toFinset.sup Int.natAbs, ?_⟩
  intro x hx
  have v : x.natAbs ≤ hf.toFinset.sup Int.natAbs :=
    Finset.le_sup (f:=Int.natAbs) (hf.mem_toFinset.mpr hx)
  omega

lemma Uses.size {R : ℕ} (e : Uses A u) (bd : Limited A R) :
    -(u.card:ℤ)*R ≤ u.sum ∧ u.sum ≤ (u.card:ℤ)*R := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := uses_cons.mp e
    obtain ⟨l,k⟩ := bd a ha
    obtain ⟨s,t⟩ := ih hu
    rw [Multiset.card_cons, Multiset.sum_cons]
    push_cast
    constructor <;> linarith

def reps (A : Set ℤ) (h : ℕ) (z : ℤ) : Set Bag :=
  {u | Uses A u ∧ u.card = h ∧ u.sum = z}

lemma reps_mono (ab : A ⊆ B) : reps A h z ⊆ reps B h z :=
  fun _ e => ⟨e.1.mono ab,e.2⟩

/-- Every h-term additive relation that uses an element outside A is trivial. -/
def Clean (h : ℕ) (A B : Set ℤ) : Prop :=
  ∀ ⦃u v : Bag⦄, Uses B u → Uses B v → u.card = v.card → u.card ≤ h →
    u.sum = v.sum → u ≠ v → Uses A u ∧ Uses A v

def Bh (h : ℕ) (A : Set ℤ) : Prop :=
  ∀ ⦃u v : Bag⦄, Uses A u → Uses A v → u.card = v.card → u.card ≤ h →
    u.sum = v.sum → u = v

end SignedBases
end

noncomputable section
namespace SignedBases
open Finset
open scoped Classical

/-! A shifted logarithmic block. The parameter t moves a whole block
from a one-sided interval to an interval centred on zero. -/

variable {q h c R : ℕ} [Fact q.Prime]

def pack (W : Wheel h c) (b : ZMod q → ℕ) (R : ℕ) (t : ℤ) (a : ZMod q) : ℤ :=
  R * ((c:ℤ)*(b a - t) + W.shift) + a.val

def bottom (s : Multiset (ZMod q)) : ℕ := (s.map ZMod.val).sum

def indexSum (b : ZMod q → ℕ) (t : ℤ) (s : Multiset (ZMod q)) : ℤ :=
  ((s.map b).sum : ℤ) - t*s.card

omit [Fact q.Prime] in
lemma pack_sum (W : Wheel h c) (b : ZMod q → ℕ) (t : ℤ) (s : Multiset (ZMod q)) :
    (s.map (pack W b R t)).sum =
      R * ((c:ℤ)*indexSum b t s + W.shift*s.card) + bottom s := by
  induction s using Multiset.induction_on with
  | empty => simp [indexSum,bottom]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    simp only [indexSum,pack,bottom,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons]
    push_cast
    ring

lemma bottom_cast (s : Multiset (ZMod q)) : (bottom s : ZMod q) = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [bottom]
  | cons a s ih =>
    simp [bottom] at ih ⊢

lemma bottom_le (s : Multiset (ZMod q)) : bottom s ≤ s.card*(q-1) := by
  induction s using Multiset.induction_on with
  | empty => simp [bottom]
  | cons a s ih =>
    have v := a.val_lt
    unfold bottom at *
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, add_mul,one_mul]
    omega

lemma bottom_lt (s : Multiset (ZMod q)) (hs : 0 < s.card) : bottom s < s.card*q := by
  have hq := (Fact.out : q.Prime).pos
  exact (bottom_le s).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hs)

lemma separate_aux {n q r R m : ℕ} {j : ℤ} (lm : m ≤ n*r)
    (rs : r+q < R) (y : (R:ℤ)*j ≤ m + (q:ℤ)) :
    j ≤ n ∧ (0 < n → j < n) := by
  have y' : (R:ℤ)*j ≤ (n:ℤ)*r + q := by exact y.trans (by exact_mod_cast Nat.add_le_add_right lm q)
  by_cases hn : n=0
  · subst n
    have : j ≤ 0 := by
      by_contra! h
      have le := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ j by omega) (show 0 ≤ (R:ℤ) by omega)
      omega
    simp [this]
  · have neg : j < n := by
      by_contra! je
      have z := mul_le_mul_of_nonneg_left je (show 0 ≤ (R:ℤ) by omega)
      have rr : (r:ℤ)+q+1 ≤ R := by omega
      have w := mul_le_mul_of_nonneg_right rr (show (0:ℤ) ≤ n by omega)
      have w' : (q:ℤ) ≤ (q:ℤ)*n := by
        simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ n by omega)
          (show (0:ℤ) ≤ q by omega)
      have nn : (0:ℤ) < n := by omega
      linarith
    exact ⟨neg.le,fun _ => neg⟩

lemma separate {s t : Multiset (ZMod q)} (W : Wheel h c) (b : ZMod q → ℕ)
    (k : ℤ) {M : ℕ} (wide : q + M ≤ R)
    (hs : s.card ≤ h) (ht : t.card ≤ h) (ls : s.card < t.card+h)
    (lt : t.card < s.card+h)
    (small : |(s.map (pack W b R k)).sum - (t.map (pack W b R k)).sum| ≤ (M:ℤ)) :
    s.card = t.card ∧ (s.map b).sum = (t.map b).sum := by
  let i := (s.card:ℤ)-t.card
  let e := indexSum b k s-indexSum b k t
  let j := W.shift*i + (c:ℤ)*e
  have difference : (s.map (pack W b R k)).sum - (t.map (pack W b R k)).sum =
      (R:ℤ)*j + bottom s - bottom t := by
    rw [pack_sum,pack_sum]
    unfold j e i
    ring
  rw [difference, abs_le] at small
  have gap : (q-1)+M < R := by have := (Fact.out : q.Prime).pos; omega
  have le := separate_aux (j:=j) (bottom_le t) gap (by omega)
  have ge := separate_aux (j:=-j) (bottom_le s) gap (by rw [mul_neg]; omega)
  have ji : i = 0 ∧ j = 0 := by
    apply W.clear i j e rfl <;> (try unfold i) <;> omega
  obtain ⟨ii,jj⟩ := ji
  have len : s.card = t.card := by unfold i at ii; omega
  have ce : (c:ℤ)*e = 0 := by simpa only [j,ii,mul_zero,zero_add] using jj
  have eqe : e = 0 := (mul_eq_zero.mp ce).resolve_left (by have := W.pos; omega)
  unfold e indexSum at eqe
  rw [len] at eqe
  exact ⟨len, by omega⟩

end SignedBases
end


noncomputable section
namespace SignedBases
open Finset
open scoped Classical

/-! The length exception in WeakGap only concerns a full sum against
the empty sum. We remove one point per forbidden target to handle it. -/

variable {A B : Set ℤ} {h c M : ℕ} {u v : Bag}

def WeakGap (h M : ℕ) (A : Set ℤ) : Prop :=
  ∀ ⦃u v : Bag⦄, Uses A u → Uses A v → u.card ≤ h → v.card ≤ h →
    u.card < v.card + h → v.card < u.card + h →
    |u.sum - v.sum| ≤ (M:ℤ) →
    u.card = v.card ∧ (u.card < h ∨ u.sum = v.sum → u = v)

def Gap (h M : ℕ) (A : Set ℤ) : Prop :=
  ∀ ⦃u v : Bag⦄, Uses A u → Uses A v → u.card ≤ h → v.card ≤ h →
    |u.sum - v.sum| ≤ (M:ℤ) →
    u.card = v.card ∧ (u.card < h ∨ u.sum = v.sum → u = v)

lemma WeakGap.mono (d : WeakGap h M B) (s : A ⊆ B) : WeakGap h M A :=
  fun _ _ p q => d (p.mono s) (q.mono s)

lemma WeakGap.unique (hh : 0 < h) (d : WeakGap h M A) : Bh h A := by
  intro u v a b e l w
  exact (d a b l (by omega) (by omega) (by omega) (by simp [w])).2 (.inr w)

lemma WeakGap.finish (d : WeakGap h M A)
    (away : ∀ u : Bag, Uses A u → u.card = h → (M:ℤ) < |u.sum|) : Gap h M A := by
  intro u v a b l k w
  have x : u.card < v.card+h := by
    by_contra! ne
    have v0 : v = 0 := Multiset.card_eq_zero.mp (by omega)
    have p := away u a (by omega)
    simp [v0] at w
    omega
  have y : v.card < u.card+h := by
    by_contra! ne
    have u0 : u = 0 := Multiset.card_eq_zero.mp (by omega)
    have p := away v b (by omega)
    simp [u0] at w
    omega
  exact d a b l k x y w

lemma prune (hh : 0 < h) (T : Finset ℤ) (bh : Bh h T) (I : Finset ℤ) :
    ∃ S ⊆ T, T.card ≤ S.card + I.card ∧
      ∀ u : Bag, Uses S u → u.card = h → u.sum ∉ I := by
  induction I using Finset.induction_on with
  | empty => exact ⟨T,Subset.rfl,by simp,by simp⟩
  | @insert z I nz ih =>
    obtain ⟨S,sub,le,f⟩ := ih
    by_cases e : ∃ u : Bag, Uses S u ∧ u.card=h ∧ u.sum=z
    · obtain ⟨u,p,uc,rfl⟩ := e
      have ne : u ≠ 0 := by intro q; simp [q] at uc; omega
      obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero ne
      refine ⟨S.erase a,(Finset.erase_subset a S).trans sub,?_,?_⟩
      · rw [Finset.card_insert_of_notMem nz]
        have e := Finset.card_erase_add_one (show a ∈ S from p _ ha)
        omega
      · intro v q vc w
        have qs : Uses S v := q.mono (show (↑(S.erase a) : Set ℤ) ⊆ S from
          fun _ hv => Finset.mem_of_mem_erase hv)
        rcases Finset.mem_insert.mp w with w|w
        · have eq := bh (qs.mono sub) (p.mono sub) (by omega) vc.le w
          subst v
          exact Finset.notMem_erase a S (q _ ha)
        · exact f v qs vc w
    · refine ⟨S,sub,le.trans (Nat.add_le_add_left (card_le_card (subset_insert _ _)) _),?_⟩
      intro v q vc w
      rcases mem_insert.mp w with w|w
      · exact e ⟨v,q,vc,w⟩
      · exact f v q vc w

lemma prune_gap (hh : 0 < h) (T : Finset ℤ) (d : WeakGap h M T) :
    ∃ S ⊆ T, T.card ≤ S.card + (2*M+1) ∧ Gap h M S := by
  obtain ⟨S,s,l,k⟩ := prune hh T (d.unique hh) (Finset.Icc (-(M:ℤ)) M)
  refine ⟨S,s,?_,(d.mono s).finish ?_⟩
  · rw [Int.card_Icc] at l
    omega
  · intro u a e
    have q := k u a e
    rw [Finset.mem_Icc, ← abs_le] at q
    exact lt_of_not_ge q

variable {q R : ℕ} [Fact q.Prime]
lemma pack_gap (W : Wheel h c) (b : ZMod q → ℕ) (hb : Decodes (h-1) b)
    (t : ℤ) (hh : 1 ≤ h) (wide : q + M ≤ R) :
    WeakGap h M (Set.range (pack W b R t)) := by
  intro u v a l p k e g z
  obtain ⟨m,rfl⟩ := a.pull
  obtain ⟨n,rfl⟩ := l.pull
  simp only [Multiset.card_map] at p k e g ⊢
  obtain ⟨len,idx⟩ := separate W b t wide p k e g z
  refine ⟨len,?_⟩
  intro y
  apply congrArg (Multiset.map (pack W b R t))
  refine hb m n len (by omega) ?_ idx
  intro hc
  have zz := y.resolve_left (by omega)
  rw [pack_sum,pack_sum] at zz
  unfold indexSum at zz
  rw [len,idx] at zz
  have bm : bottom m = bottom n := by omega
  rw [← bottom_cast m, ← bottom_cast n,bm]

lemma pack_inj (W : Wheel h c) (b : ZMod q → ℕ) (t : ℤ)
    (wide : q ≤ R) : Function.Injective (pack W b R t) := by
  intro x y e
  have dv : (R:ℤ) ∣ (x.val:ℤ)-y.val := by
    unfold pack at e
    exact ⟨((c:ℤ)*(b y - t)+W.shift)-((c:ℤ)*(b x - t)+W.shift),by linarith⟩
  have m : R ∣ ((x.val:ℤ)-y.val).natAbs := Int.natCast_dvd.mp dv
  have lx := x.val_lt
  have ly := y.val_lt
  apply ZMod.val_injective
  by_contra ne
  have le := Nat.le_of_dvd (by omega) m
  omega

end SignedBases
end


noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {h j k : ℕ} {A B : Set ℤ} {z : ℤ} {u v w : Bag}

/-- We allow repetitions. Two signed expressions are equivalent when they
give the same formal integer combination, before evaluating. -/
structure Expression (A : Set ℤ) (j k : ℕ) (z : ℤ) (P : Bag × Bag) : Prop where
  pos : Uses A P.1
  neg : Uses A P.2
  pc : P.1.card = j
  nc : P.2.card = k
  value : P.1.sum - P.2.sum = z

def Same (P Q : Bag × Bag) : Prop := P.1 + Q.2 = Q.1 + P.2

def Mixed (A : Set ℤ) (h : ℕ) : Prop :=
  ∀ ⦃j k : ℕ⦄, 0 < j → 0 < k → j+k=h → ∀ ⦃z : ℤ⦄ ⦃P Q T : Bag × Bag⦄,
    Expression A j k z P → Expression A j k z Q → Expression A j k z T →
    Same P Q ∨ Same Q T ∨ Same T P

def Covers (A : Set ℤ) (j k : ℕ) (z : ℤ) : Prop :=
  ∃ P, Expression A j k z P

def Single (A : Set ℤ) (j k : ℕ) (z : ℤ) : Prop :=
  ∀ ⦃P Q⦄, Expression A j k z P → Expression A j k z Q → Same P Q

variable {P Q T : Bag × Bag}

lemma Expression.mono (e : Expression A j k z P) (sub : A ⊆ B) : Expression B j k z P :=
  ⟨e.pos.mono sub,e.neg.mono sub,e.pc,e.nc,e.value⟩

lemma Expression.down (e : Expression B j k z P) (p : Uses A P.1) (n : Uses A P.2) :
    Expression A j k z P := ⟨p,n,e.pc,e.nc,e.value⟩

lemma Expression.eq (p : Expression A j k z P) (q : Expression A j k z Q) :
    (P.1+Q.2).sum = (Q.1+P.2).sum := by
  rw [Multiset.sum_add,Multiset.sum_add]
  have := p.value
  have := q.value
  omega

lemma Bh.single (bh : Bh h A) (e : j+k=h) : Single A j k z := by
  intro P Q p q
  apply bh (uses_add.mpr ⟨p.pos,q.neg⟩) (uses_add.mpr ⟨q.pos,p.neg⟩)
  · rw [Multiset.card_add,Multiset.card_add,p.pc,q.nc,q.pc,p.nc]
  · rw [Multiset.card_add,p.pc,q.nc,e]
  exact p.eq q

lemma Covers.mono (e : Covers A j k z) (sub : A ⊆ B) : Covers B j k z :=
  e.imp fun _ p => p.mono sub

/-- New nontrivial equalities can only equate a full sum of new terms
to a full sum of old terms. -/
def Boundary (h : ℕ) (A B : Set ℤ) : Prop :=
  ∀ ⦃u v : Bag⦄, Uses B u → Uses B v → u.card = v.card → u.card ≤ h →
    u.sum = v.sum → u ≠ v →
    (Uses A u ∧ Uses A v) ∨ (u.card=h ∧
      ((Uses Aᶜ u ∧ Uses A v) ∨ (Uses A u ∧ Uses Aᶜ v)))

lemma Clean.boundary (cl : Clean h A B) : Boundary h A B :=
  fun _ _ p q e l v n => Or.inl (cl p q e l v n)

lemma Boundary.short (bd : Boundary h A B) (hh : 0 < h)
    (bh : Bh (h-1) A) : Bh (h-1) B := by
  intro u v a b l k e
  by_contra n
  rcases bd a b l (by omega) e n with old|⟨w,_⟩
  · exact n (bh old.1 old.2 l k e)
  · omega

lemma Uses.fresh (a : Uses Aᶜ u) (n : 0 < u.card) : ¬ Uses A u := by
  intro b
  have z := b.common a disjoint_compl_right
  simp [z] at n

lemma Boundary.pair (bd : Boundary h A B) (jp : 0<j) (kp : 0<k) (e : j+k=h)
    (p : Expression B j k z P) (q : Expression B j k z Q) (n : ¬Same P Q) :
    (Uses A P.1 ∧ Uses A P.2 ∧ Uses A Q.1 ∧ Uses A Q.2) ∨
    (¬Uses A P.1 ∧ Uses A P.2 ∧ Uses A Q.1 ∧ ¬Uses A Q.2) ∨
    (Uses A P.1 ∧ ¬Uses A P.2 ∧ ¬Uses A Q.1 ∧ Uses A Q.2) := by
  have l : (P.1+Q.2).card = h := by rw [Multiset.card_add,p.pc,q.nc,e]
  have k' : (Q.1+P.2).card = h := by rw [Multiset.card_add,q.pc,p.nc,e]
  have r := bd (uses_add.mpr ⟨p.pos,q.neg⟩) (uses_add.mpr ⟨q.pos,p.neg⟩)
    (l.trans k'.symm) l.le (p.eq q) n
  simp only [uses_add] at r
  rcases r with ⟨⟨a,d⟩,c,b⟩ | ⟨_,⟨⟨a,d⟩,c,b⟩ | ⟨⟨a,d⟩,c,b⟩⟩
  · exact .inl ⟨a,b,c,d⟩
  · exact .inr (.inl ⟨a.fresh (p.pc.symm ▸ jp),b,c,d.fresh (q.nc.symm ▸ kp)⟩)
  · exact .inr (.inr ⟨a,b.fresh (p.nc.symm ▸ kp),c.fresh (q.pc.symm ▸ jp),d⟩)

lemma Boundary.mixed (bd : Boundary h A B) (mix : Mixed A h) : Mixed B h := by
  intro j k jp kp e z P Q T p q t
  by_contra! f
  obtain ⟨n,m,r⟩ := f
  have a := bd.pair jp kp e p q n
  have b := bd.pair jp kp e q t m
  have c := bd.pair jp kp e t p r
  have allOld : Uses A P.1 ∧ Uses A P.2 ∧ Uses A Q.1 ∧ Uses A Q.2 ∧ Uses A T.1 ∧ Uses A T.2 := by
    tauto
  obtain ⟨p1,p2,q1,q2,t1,t2⟩ := allOld
  exact (not_or.mpr ⟨n,not_or.mpr ⟨m,r⟩⟩)
    (mix jp kp e (p.down p1 p2) (q.down q1 q2) (t.down t1 t2))

end SignedBases
end

noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {h R M : ℕ} {A B D : Set ℤ} {z : ℤ} {u v : Bag} {f : ℤ → ℕ∞}

def Allowed (f : ℤ → ℕ∞) : Prop := ∃ R, Limited {z | f z = 0} R

structure Valid (h : ℕ) (f : ℤ → ℕ∞) (A : Set ℤ) : Prop where
  finite : A.Finite
  short : Bh (h-1) A
  mixed : Mixed A h
  le : ∀ z : ℤ, (reps A h z).encard ≤ f z

lemma Valid.empty (hh : 0<h) : Valid h f ∅ where
  finite := Set.finite_empty
  short := fun _ _ p q _ _ _ => p.zero.trans q.zero.symm
  mixed := by
    intro j k jp _ _ z P Q T p _ _
    have q := p.pc
    simp [p.pos.zero] at q
    omega
  le := by
    intro z
    have e : reps ∅ h z = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro u ⟨hu,a,_⟩
      simp [hu.zero] at a
      omega
    simp [e]

lemma Valid.clean (v : Valid h f A) (hh : 0<h) (fin : B.Finite)
    (cl : Clean h A B)
    (zero : ∀ z, f z = 0 → reps B h z ⊆ reps A h z) : Valid h f B where
  finite := fin
  short := cl.boundary.short hh v.short
  mixed := cl.boundary.mixed v.mixed
  le := by
    intro z
    by_cases ez : f z = 0
    · exact (Set.encard_mono (zero z ez)).trans (v.le z)
    by_cases sub : reps B h z ⊆ reps A h z
    · exact (Set.encard_mono sub).trans (v.le z)
    obtain ⟨u,p,q⟩ := Set.not_subset.mp sub
    have s : reps B h z ⊆ {u} := by
      intro t ht
      show t = u
      by_contra n
      have := (cl ht.1 p.1 (ht.2.1.trans p.2.1.symm) ht.2.1.le
        (ht.2.2.trans p.2.2.symm) n).2
      exact q ⟨this,p.2⟩
    have m := Set.encard_mono s
    rw [Set.encard_singleton] at m
    exact m.trans (Order.one_le_iff_ne_zero.mpr ez)

lemma Limited.mono (a : Limited A R) (r : R ≤ M) : Limited A M := by
  intro x hx
  have := a x hx
  omega

lemma Uses.bound (e : Uses A u) (l : u.card ≤ h) (a : Limited A R) :
    -((h:ℤ)*R) ≤ u.sum ∧ u.sum ≤ (h:ℤ)*R := by
  have w := e.size a
  rw [neg_mul] at w
  have p := Nat.mul_le_mul_right R l
  have q : (u.card:ℤ)*R ≤ (h:ℤ)*R := by exact_mod_cast p
  omega

lemma Gap.clean (d : Gap h (2*h*R) D) (a : Limited A R)
    (bh : Bh (h-1) A) : Clean h A (A ∪ D) := by
  intro u v b c l k w n
  obtain ⟨p,s,ap,ds,rfl⟩ := b.split
  obtain ⟨q,t,aq,dt,rfl⟩ := c.split
  rw [Multiset.card_add,Multiset.card_add] at l
  rw [Multiset.card_add] at k
  rw [Multiset.sum_add,Multiset.sum_add] at w
  have hp := ap.bound (h:=h) (by omega) a
  have hq := aq.bound (h:=h) (by omega) a
  have sm : |s.sum-t.sum| ≤ ((2*h*R:ℕ):ℤ) := by
    rw [abs_le]
    push_cast
    constructor <;> linarith
  obtain ⟨eq,red⟩ := d ds dt (by omega) (by omega) sm
  have st : s=t := by
    apply red
    by_cases c : s.card<h
    · exact .inl c
    · have zp := Multiset.card_eq_zero.mp (show p.card = 0 by omega)
      have zq := Multiset.card_eq_zero.mp (show q.card = 0 by omega)
      exact .inr (by simpa [zp,zq] using w)
  subst t
  by_cases pos : 0<s.card
  · have pq : p = q := bh ap aq (by omega) (by omega) (add_right_cancel w)
    exact (n (by rw [pq])).elim
  have e := Multiset.card_eq_zero.mp (show s.card=0 by omega)
  simpa [e] using And.intro ap aq

lemma Gap.near (d : Gap h (2*h*R) D) (hh : 1 ≤ h) (a : Limited A R)
    (l : -(R:ℤ) ≤ z) (g : z ≤ R) : reps (A ∪ D) h z ⊆ reps A h z := by
  rintro u ⟨q,t,e⟩
  obtain ⟨p,s,ap,ds,rfl⟩ := q.split
  rw [Multiset.card_add] at t
  rw [Multiset.sum_add] at e
  have hp := ap.bound (h:=h) (by omega) a
  have sm : |s.sum-(0:Bag).sum| ≤ ((2*h*R:ℕ):ℤ) := by
    rw [Multiset.sum_zero, abs_le]
    push_cast
    have le : (R:ℤ) ≤ (h:ℤ)*R := by
      simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ h by omega)
        (show (0:ℤ) ≤ R by omega)
    constructor <;> linarith
  have v := (d ds uses_empty (by omega) (by simp) sm).1
  rw [Multiset.card_zero] at v
  have k := Multiset.card_eq_zero.mp v
  simp [k] at t e ⊢
  exact ⟨ap,t,e⟩

lemma Valid.attach (v : Valid h f A) (hh : 0<h) (db : D.Finite)
    (a : Limited A R) (g : Limited {z | f z = 0} R) (d : Gap h (2*h*R) D) :
    Valid h f (A ∪ D) := by
  apply v.clean hh (v.finite.union db) (d.clean a v.short)
  intro z hz
  exact d.near hh a (g z hz).1 (g z hz).2

end SignedBases
end

noncomputable section
namespace SignedBases
open Finset
open scoped Classical

/-! A representation can be inserted using three new integers. We
compare equal sums by reading the coefficients of two widely separated
places and the unscaled remainder. -/

structure Row where
  u : Bag
  a : ℕ
  b : ℕ
  c : ℕ

namespace Row

variable {A : Set ℤ} {h p k R : ℕ} {x y z m : ℤ} {s t : Row}

def len (s : Row) := s.u.card + s.a + s.b + s.c

def out (x y m : ℤ) (s : Row) :=
  s.u + Multiset.replicate s.a x + Multiset.replicate s.b y + Multiset.replicate s.c m

def first (p : ℕ) (s : Row) : ℤ := (s.a:ℤ) - (p:ℤ)*s.c

def second (k : ℕ) (s : Row) : ℤ := (s.b:ℤ) + (k:ℤ)*s.c

def rem (z : ℤ) (s : Row) := s.u.sum + z*s.c

lemma out_card (s : Row) : (s.out x y m).card = s.len := by
  simp [out,len]

lemma out_sum (s : Row) :
    (s.out x y (z-p*x+k*y)).sum = s.rem z + s.first p * x + s.second k * y := by
  simp only [out, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, first,second,rem]
  ring

lemma pieces {u : Bag} (e : Uses (A ∪ {x,y,m}) u) :
    ∃ s : Row, Uses A s.u ∧ u = s.out x y m := by
  induction u using Multiset.induction_on with
  | empty => exact ⟨⟨0,0,0,0⟩,uses_empty,by simp [out]⟩
  | cons i u ih =>
    obtain ⟨w,e⟩ := uses_cons.mp e
    obtain ⟨s,t,rfl⟩ := ih e
    simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff] at w
    rcases w with w|rfl|rfl|rfl
    · exact ⟨{s with u:=i ::ₘ s.u},uses_cons.mpr ⟨w,t⟩,by simp [out]⟩
    · exact ⟨{s with a:=s.a+1},t,by simp [out, Multiset.replicate_succ]⟩
    · exact ⟨{s with b:=s.b+1},t,by simp [out, Multiset.replicate_succ]⟩
    · exact ⟨{s with c:=s.c+1},t,by simp [out, Multiset.replicate_succ]⟩

lemma rem_bound (l : s.len ≤ h) (a : Uses A s.u) (bd : Limited A R)
    (z1 : -(R:ℤ) ≤ z) (z2 : z ≤ R) :
    -((h:ℤ)*R) ≤ s.rem z ∧ s.rem z ≤ (h:ℤ)*R := by
  have su := a.size bd
  unfold len at l
  have le := Nat.mul_le_mul_right R (show s.u.card+s.c ≤ h by omega)
  have he : ((s.u.card:ℤ)+s.c)*R ≤ (h:ℤ)*R := by exact_mod_cast le
  have low := mul_le_mul_of_nonneg_right z1 (Int.natCast_nonneg s.c)
  have high := mul_le_mul_of_nonneg_right z2 (Int.natCast_nonneg s.c)
  unfold rem
  constructor <;> linarith

lemma first_bound (s : Row) (l : s.len ≤ h) (eq : h=p+1+k) :
    -((h:ℤ)*h) ≤ s.first p ∧ s.first p ≤ (h:ℤ)*h := by
  unfold len at l
  have l1 : (p:ℤ)*s.c ≤ (h:ℤ)*h := by
    exact_mod_cast Nat.mul_le_mul (show p ≤ h by omega) (show s.c ≤ h by omega)
  have l2 : (h:ℤ) ≤ (h:ℤ)*h := by
    simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ h by omega) (Int.natCast_nonneg h)
  have pos : 0 ≤ (p:ℤ)*s.c := by positivity
  unfold first
  omega

lemma read_digit {a b x u v : ℤ}
    (e : a+u*x=b+v*x) (l : -x < a-b) (r : a-b < x) :
    a=b ∧ u=v := by
  have hx : 0<x := by omega
  have uv : u=v := by
    rcases lt_trichotomy u v with h|h|h
    · have le := mul_le_mul_of_nonneg_right (show u+1 ≤ v by omega) hx.le
      linarith
    · exact h
    · have le := mul_le_mul_of_nonneg_right (show v+1 ≤ u by omega) hx.le
      linarith
  exact ⟨by rw [uv] at e; omega,uv⟩

def factor (h : ℕ) : ℤ := 2*((h:ℤ)*h)+1
def base (h R : ℕ) : ℤ := 2*((h:ℤ)*R)+R+1

lemma read (eq : h=p+1+k) (l : s.len ≤ h) (l' : t.len ≤ h)
    (a : Uses A s.u) (b : Uses A t.u) (bd : Limited A R)
    (z1 : -(R:ℤ) ≤ z) (z2 : z ≤ R)
    (ex : x=base h R) (ey : y=factor h*x) (em : m=z-p*x+k*y)
    (e : (s.out x y m).sum = (t.out x y m).sum) :
    s.rem z=t.rem z ∧ s.first p=t.first p ∧ s.second k=t.second k := by
  rw [em,out_sum,out_sum,ey] at e
  have f (u : Row) :
      u.rem z + u.first p*x + u.second k*(factor h*x) =
        u.rem z + (u.first p+u.second k*factor h)*x := by ring
  rw [f s,f t] at e
  have sb := rem_bound l a bd z1 z2
  have tb := rem_bound l' b bd z1 z2
  have ss := first_bound s l eq
  have tt := first_bound t l' eq
  unfold base at ex
  obtain ⟨w,q⟩ := read_digit e (by omega) (by omega)
  exact ⟨w,read_digit q (by unfold factor; omega) (by unfold factor; omega)⟩

end Row

end SignedBases
end

noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {A : Set ℤ} {p k h j n : ℕ} {z x y m : ℤ}

lemma uses_replicate (n : ℕ) (hx : x ∈ A) : Uses A (Multiset.replicate n x) := by
  intro v hv
  exact (Multiset.eq_of_mem_replicate hv).symm ▸ hx

lemma cover_pad (a : A.Nonempty) {s t : Bag} (ps : Uses A s) (pt : Uses A t)
    (l : s.card ≤ j) (e : s.card+k=t.card+j) (w : s.sum - t.sum = z) :
    Covers A j k z := by
  obtain ⟨u,hu⟩ := a
  let v := Multiset.replicate (j-s.card) u
  have av : Uses A v := uses_replicate _ hu
  have vc : v.card = j-s.card := by simp [v]
  refine ⟨(s+v,t+v),uses_add.mpr ⟨ps,av⟩,uses_add.mpr ⟨pt,av⟩,?_,?_,?_⟩
  · change (s+v).card = j
    rw [Multiset.card_add]
    omega
  · change (t+v).card = k
    rw [Multiset.card_add]
    omega
  · simpa using w

namespace Row

variable {s t : Row}

structure Aligned (h p k : ℕ) (z : ℤ) (A : Set ℤ) (s t : Row) : Prop where
  order : h = p+1+k
  old : Uses A s.u
  old' : Uses A t.u
  size : s.len = t.len
  le : s.len ≤ h
  rem : s.rem z = t.rem z
  first : s.first p = t.first p
  second : s.second k = t.second k

lemma Aligned.flip (d : Aligned h p k z A s t) : Aligned h p k z A t s :=
  ⟨d.order,d.old',d.old,d.size.symm,d.size ▸ d.le,d.rem.symm,d.first.symm,d.second.symm⟩

lemma Aligned.same (d : Aligned h p k z A s t) (bh : Bh (h-1) A)
    (e : s.c = t.c) (ne : s.out x y m ≠ t.out x y m) :
    Uses A (s.out x y m) ∧ Uses A (t.out x y m) := by
  obtain ⟨eq,as',at',c,l,r,f,g⟩ := d
  unfold Row.rem at r
  unfold Row.first at f
  unfold Row.second at g
  rw [e] at r f g
  have a : s.a=t.a := by omega
  have b : s.b=t.b := by omega
  unfold len at c l
  unfold out at ne ⊢
  rw [a,b,e] at ne
  by_cases lt : s.u.card < h
  · have w := bh as' at' (by omega) (by omega) (by omega)
    exact (ne (by rw [w])).elim
  · have a0 : t.a=0 := by omega
    have b0 : t.b=0 := by omega
    have c0 : t.c=0 := by omega
    simpa only [a,b,e,a0,b0,c0,Multiset.replicate_zero,add_zero] using And.intro as' at'

lemma Aligned.unit (d : Aligned h p k z A s t) (one : s.c = t.c+1) :
    s.a=t.a+p ∧ t.b=s.b+k ∧ s.u.card+(p+1)=t.u.card+k ∧
    t.u.card≤p+1 ∧ t.u.sum-s.u.sum = z := by
  obtain ⟨eq,_,_,c,l,r,f,g⟩ := d
  unfold len at c l
  unfold Row.rem at r
  unfold Row.first at f
  unfold Row.second at g
  rw [one] at r f g
  push_cast at r f g
  have a : s.a=t.a+p := by
    have t : (s.a:ℤ)=t.a+p := by linarith only [f]
    omega
  have b : t.b=s.b+k := by
    have v : (t.b:ℤ)=s.b+k := by linarith only [g]
    omega
  exact ⟨a,b,by omega,by omega,by linarith only [r]⟩

lemma Aligned.twice (d : Aligned h p k z A s t) (two : t.c+2 ≤ s.c) :
    k=p+1 ∧ z=0 := by
  obtain ⟨eq,_,_,c,l,r,f,g⟩ := d
  unfold len at c l
  unfold Row.rem at r
  unfold Row.first at f
  unfold Row.second at g
  have q : (t.c:ℤ)+2 ≤ s.c := by omega
  have la : (t.a:ℤ)+2*p ≤ s.a := by
    linarith only [f,mul_le_mul_of_nonneg_left q (Int.natCast_nonneg p)]
  have lb : (s.b:ℤ)+2*k ≤ t.b := by
    linarith only [g,mul_le_mul_of_nonneg_left q (Int.natCast_nonneg k)]
  have so : s.u=0 := Multiset.card_eq_zero.mp (by omega)
  have to' : t.u=0 := Multiset.card_eq_zero.mp (by omega)
  simp only [so,to',Multiset.sum_zero,zero_add] at r
  have zero : z*((s.c:ℤ)-t.c) = 0 := by linarith only [r]
  exact ⟨by omega,(mul_eq_zero.mp zero).resolve_right (by omega)⟩

lemma Aligned.covered (d : Aligned h p k z A s t) (a : A.Nonempty) (more : t.c < s.c) :
    Covers A (p+1) k z := by
  by_cases one : s.c = t.c+1
  · obtain ⟨_,_,u,v,w⟩ := d.unit one
    exact cover_pad a d.old' d.old v u.symm w
  · obtain ⟨rfl,rfl⟩ := d.twice (by omega)
    exact cover_pad (s:=0) (t:=0) a uses_empty uses_empty (by simp) rfl (by simp)

lemma Aligned.pure (d : Aligned h p 0 z A s t) (more : t.c < s.c) (x y m : ℤ) :
    (s.out x y m) = Multiset.replicate p x + {m} ∧ Uses A (t.out x y m) ∧ s.len=h := by
  have one : s.c = t.c+1 := by
    by_contra n
    have := (d.twice (by omega)).1
    omega
  obtain ⟨u,v,w,_,_⟩ := d.unit one
  have e := d.order
  have l := d.le
  have q := d.size
  unfold len at l q ⊢
  have ts : s.u = 0 := Multiset.card_eq_zero.mp (by omega)
  refine ⟨?_,?_,by omega⟩
  · simp [out,ts,show s.a=p by omega,show s.b=0 by omega,show s.c=1 by omega]
  · simpa [out,show t.a=0 by omega,show t.b=0 by omega,show t.c=0 by omega] using d.old'

end Row

end SignedBases
end


noncomputable section
namespace SignedBases
open Finset
open scoped Classical

/-! The extension that fills one missing value. -/

structure InsertData (h p k : ℕ) (z : ℤ) (A : Set ℤ) where
  R : ℕ
  order : h = p+1+k
  old : Limited A R
  low : -(R:ℤ) ≤ z
  high : z ≤ R

variable {h p k j : ℕ} {z w : ℤ} {A B : Set ℤ} {u v : Bag} {f : ℤ → ℕ∞}

namespace InsertData
open Row

variable (D : InsertData h p k z A)

def x := base h D.R
def y := factor h * D.x
def m := z - p*D.x + k*D.y
def grow : Set ℤ := A ∪ {D.x,D.y,D.m}
def left : Bag := Multiset.replicate p D.x + {D.m}
def right : Bag := Multiset.replicate k D.y

lemma exists_data (hf : A.Finite) (ff : Allowed f) (eq : h=p+1+k) (z : ℤ) :
    ∃ D : InsertData h p k z A, Limited {v | f v=0} D.R := by
  obtain ⟨R,r⟩ := finite_limited hf
  obtain ⟨S,s⟩ := ff
  exact ⟨⟨R+S+z.natAbs,eq,r.mono (by omega),by omega,by omega⟩,s.mono (M:=R+S+z.natAbs) (by omega)⟩

lemma sub : A ⊆ D.grow := Set.subset_union_left

lemma fin (a : A.Finite) : D.grow.Finite :=
  a.union ((Set.finite_singleton _).insert _ |>.insert _)

lemma expr : Expression D.grow (p+1) k z (D.left,D.right) := by
  have dx : D.x ∈ D.grow := by simp [grow]
  have dy : D.y ∈ D.grow := by simp [grow]
  have dm : D.m ∈ D.grow := by simp [grow]
  constructor
  · exact uses_add.mpr ⟨uses_replicate _ dx,by simpa [Uses] using dm⟩
  · exact uses_replicate _ dy
  · simp [left]
  · simp [right]
  · simp [left,right,m]
    ring

lemma align (a : Uses D.grow u) (b : Uses D.grow v)
    (l : u.card=v.card) (r : u.card≤h) (e : u.sum=v.sum) :
    ∃ s t : Row, u=s.out D.x D.y D.m ∧ v=t.out D.x D.y D.m ∧ Aligned h p k z A s t := by
  obtain ⟨s,g,rfl⟩ := Row.pieces a
  obtain ⟨t,j,rfl⟩ := Row.pieces b
  simp only [out_card] at l r
  obtain ⟨v1,v2,v3⟩ := Row.read D.order r (by omega) g j D.old D.low D.high rfl rfl rfl e
  exact ⟨s,t,rfl,rfl,D.order,g,j,l,r,v1,v2,v3⟩

lemma clean (n : ¬Covers A (p+1) k z) (a : A.Nonempty)
    (bh : Bh (h-1) A) : Clean h A D.grow := by
  intro u v x y l r e ne
  obtain ⟨s,t,rfl,rfl,d⟩ := D.align x y l r e
  rcases lt_trichotomy s.c t.c with q|q|q
  · exact (n (d.flip.covered a q)).elim
  · exact d.same bh q ne
  · exact (n (d.covered a q)).elim

lemma small (a : Uses D.grow u) (l : u.card=h)
    (zl : -(D.R:ℤ) ≤ u.sum) (zh : u.sum ≤ D.R) :
    Uses A u ∨ (k=0 ∧ u=D.left) := by
  obtain ⟨s,as',rfl⟩ := Row.pieces a
  rw [out_card] at l
  have eq := D.order
  have rembd := Row.rem_bound l.le as' D.old D.low D.high
  have fstbd := first_bound s l.le eq
  have e : s.rem z + (s.first p+s.second k*factor h)*D.x =
      (s.out D.x D.y D.m).sum + 0*D.x := by
    rw [m,out_sum,y]
    ring
  have ex : D.x=2*((h:ℤ)*D.R)+D.R+1 := rfl
  have aq := read_digit e (by omega) (by omega)
  have v : s.first p+s.second k*factor h = 0 + 0*factor h := by simpa using aq.2
  obtain ⟨c1,c2⟩ := read_digit v (by unfold factor; omega) (by unfold factor; omega)
  unfold Row.first at c1
  unfold Row.second at c2
  unfold Row.len at l
  by_cases sc : s.c=0
  · rw [sc] at c1 c2
    simp only [Nat.cast_zero,mul_zero] at c1 c2
    left
    simpa [out,show s.a=0 by omega,show s.b=0 by omega,sc] using as'
  · have kk : k=0 := by
      have b : (k:ℤ)*s.c=0 := by
        have v : 0 ≤ (k:ℤ)*s.c := by positivity
        omega
      have a := (mul_eq_zero.mp b).resolve_right (by omega)
      omega
    have ge : (p:ℤ) ≤ (p:ℤ)*s.c := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ s.c by omega) (Int.natCast_nonneg p)
    have su : s.u = 0 := Multiset.card_eq_zero.mp (by omega)
    right
    refine ⟨kk,?_⟩
    simp [out,left,su,show s.a=p by omega,show s.b=0 by omega,show s.c=1 by omega]

lemma mixed_step (hh : 2≤h) (a : A.Nonempty) (v : Valid h f A)
    (g : Limited {w | f w=0} D.R) (kp : 0<k) (n : ¬Covers A (p+1) k z) :
    Valid h f D.grow := by
  apply v.clean (by omega) (D.fin v.finite) (D.clean n a v.short)
  intro w fw u r
  have lim := g w fw
  have d := D.small r.1 r.2.1 (by rw [r.2.2]; exact lim.1) (by rw [r.2.2]; exact lim.2)
  exact ⟨d.resolve_right (by omega), r.2⟩

end InsertData

end SignedBases
end


noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {h p k j : ℕ} {z w : ℤ} {A B : Set ℤ} {u v : Bag} {f : ℤ → ℕ∞}

namespace InsertData
variable (D : InsertData h p 0 z A)

lemma witness : D.left ∈ reps D.grow h z := by
  have l : D.left.card = p+1 := D.expr.pc
  have r : D.left.sum-D.right.sum=z := D.expr.value
  exact ⟨D.expr.pos, l.trans (by simpa using D.order.symm),by simpa [right] using r⟩

lemma outside (hh : 2 ≤ h) : Uses Aᶜ D.left := by
  have xp : (D.R:ℤ) < D.x := by
    have p : 0 ≤ (h:ℤ)*D.R := by positivity
    unfold x Row.base
    omega
  have nx : D.x ∈ Aᶜ := fun hx => (not_lt.mpr (D.old _ hx).2) xp
  have nm : D.m ∈ Aᶜ := by
    intro h'
    have r := (D.old _ h').1
    have e := D.order
    have l := D.high
    have xx : (1:ℤ) ≤ p := by omega
    have le := mul_le_mul_of_nonneg_right xx (show 0 ≤ D.x by omega)
    have s := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ h by omega) (Int.natCast_nonneg D.R)
    have ge : 2*(D.R:ℤ)<D.x := by unfold x Row.base; omega
    simp only [m,Nat.cast_zero,zero_mul,add_zero] at r
    linarith
  exact uses_add.mpr ⟨uses_replicate _ nx,by simpa [Uses] using nm⟩

lemma pure_collision (bh : Bh (h-1) A) (a : Uses D.grow u) (b : Uses D.grow v)
    (l : u.card=v.card) (r : u.card≤h) (e : u.sum=v.sum) (ne : u≠v) :
    (Uses A u ∧ Uses A v) ∨ (u=D.left ∧ Uses A v) ∨ (Uses A u ∧ v=D.left) := by
  obtain ⟨s,t,rfl,rfl,d⟩ := D.align a b l r e
  rcases lt_trichotomy s.c t.c with q|q|q
  · obtain ⟨eq,old,_⟩ := d.flip.pure q D.x D.y D.m
    exact .inr (.inr ⟨old,eq⟩)
  · exact .inl (d.same bh q ne)
  · obtain ⟨eq,old,_⟩ := d.pure q D.x D.y D.m
    exact .inr (.inl ⟨eq,old⟩)

lemma boundary (hh : 2≤h) (bh : Bh (h-1) A) : Boundary h A D.grow := by
  intro u v a b l r e ne
  have card := D.witness.2.1
  rcases D.pure_collision bh a b l r e ne with old|⟨rfl,b'⟩|⟨a',rfl⟩
  · exact .inl old
  · exact .inr ⟨card,.inl ⟨D.outside hh,b'⟩⟩
  · exact .inr ⟨l.trans card,.inr ⟨a',D.outside hh⟩⟩

lemma more (hh : 2 ≤ h) :
    (reps A h z).encard + 1 ≤ (reps D.grow h z).encard := by
  have p : D.left ∉ reps A h z := by
    have c := D.witness.2.1
    exact fun r => (D.outside hh).fresh (by omega) r.1
  rw [← Set.encard_insert_of_notMem p]
  exact Set.encard_mono (Set.insert_subset D.witness (reps_mono D.sub))

lemma pure_valid (hh : 2 ≤ h) (v : Valid h f A) (g : Limited {w | f w=0} D.R)
    (free : (reps A h z).encard < f z) : Valid h f D.grow where
  finite := D.fin v.finite
  short := (D.boundary hh v.short).short (by omega) v.short
  mixed := (D.boundary hh v.short).mixed v.mixed
  le := by
    intro w
    by_cases lim : -(D.R:ℤ) ≤ w ∧ w ≤ D.R
    · have incl (u : Bag) (r : u ∈ reps D.grow h w) :
          u ∈ reps A h w ∨ (u = D.left ∧ w=z) := by
        rcases D.small r.1 r.2.1 (r.2.2 ▸ lim.1) (r.2.2 ▸ lim.2) with a | ⟨_,e⟩
        · exact .inl ⟨a,r.2⟩
        · exact .inr ⟨e,r.2.2.symm.trans ((congrArg Multiset.sum e).trans D.witness.2.2)⟩
      by_cases e : w=z
      · subst w
        have sub : reps D.grow h z ⊆ insert D.left (reps A h z) := by
          intro u r
          exact (incl u r).elim Or.inr (fun a => Or.inl a.1)
        exact (Set.encard_mono sub).trans ((Set.encard_insert_le _ _).trans
          ((ENat.add_one_le_iff (ne_top_of_lt free)).mpr free))
      · exact (Set.encard_mono (fun u r => (incl u r).resolve_right
          (fun p => e p.2))).trans (v.le w)
    · have ne : f w ≠ 0 := fun p => lim (g w p)
      have wz : w ≠ z := by rintro rfl; exact lim ⟨D.low,D.high⟩
      by_cases sub : reps D.grow h w ⊆ reps A h w
      · exact (Set.encard_mono sub).trans (v.le w)
      obtain ⟨u,r,n⟩ := Set.not_subset.mp sub
      have ss : reps D.grow h w ⊆ {u} := by
        intro t q
        show t=u
        by_contra e
        rcases D.pure_collision v.short q.1 r.1 (q.2.1.trans r.2.1.symm)
            q.2.1.le (q.2.2.trans r.2.2.symm) e with ⟨_,a⟩|⟨_,a⟩|⟨_,rfl⟩
        · exact n ⟨a,r.2⟩
        · exact n ⟨a,r.2⟩
        · exact wz (r.2.2.symm.trans D.witness.2.2)
      have le := Set.encard_mono ss
      rw [Set.encard_singleton] at le
      exact le.trans (Order.one_le_iff_ne_zero.mpr ne)

end InsertData

end SignedBases
end

noncomputable section
namespace SignedBases
open Finset
open scoped Classical

/-! Scale comparisons entirely in natural numbers. We allow a fixed
number of deletions and an additive overhead in the size of a digit. -/

lemma inflate (n : ℕ) (hn : 0<n) (h : ℕ) :
    (n+1)^h * n ≤ n^h * (n-1+2^h) := by
  induction h with
  | zero => simp; omega
  | succ h ih =>
    rw [pow_succ, pow_succ n, pow_succ 2, mul_right_comm]
    refine (Nat.mul_le_mul_right (n+1) ih).trans ?_
    rw [mul_assoc, mul_assoc (n^h)]
    apply Nat.mul_le_mul_left
    have en : n-1+1=n := by omega
    have gt : 1 ≤ 2^h := by exact Nat.one_le_pow _ _ (by decide)
    nlinarith

lemma inflate_cost (K h : ℕ) : ∃ m : ℕ, 0<m ∧ K*(m+1)^h ≤ (K+1)*m^h := by
  let m := K*2^h + 1
  have pos : 0 < m := by unfold m; omega
  refine ⟨m,pos, Nat.le_of_mul_le_mul_right ?_ pos⟩
  calc
    K*(m+1)^h*m = K*((m+1)^h*m) := by ring
    _ ≤ K*(m^h*(m+2^h)) := Nat.mul_le_mul_left _ ((inflate m pos h).trans
      (Nat.mul_le_mul_left _ (by omega)))
    _ = m^h*(K*m+K*2^h) := by ring
    _ ≤ m^h*(K*m+m) := Nat.mul_le_mul_left _ (by unfold m; omega)
    _ = (K+1)*m^h*m := by ring

lemma overhead (K h x L : ℕ) : ∃ N : ℕ, ∀ q S : ℕ, N ≤ q → q ≤ S+L →
    K*(q+x)^h ≤ (K+1)*S^h := by
  obtain ⟨m,hm,inc⟩ := inflate_cost K h
  refine ⟨m*(L+x)+L,?_⟩
  intro q S size rem
  have e : m*(q+x) ≤ (m+1)*S := by
    have l := Nat.mul_le_mul_left m rem
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hm h)
  calc
    K*(q+x)^h*m^h = K*(m*(q+x))^h := by rw [mul_pow]; ring
    _ ≤ K*((m+1)*S)^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)
    _ = K*(m+1)^h*S^h := by rw [mul_pow,mul_assoc]
    _ ≤ (K+1)*m^h*S^h := Nat.mul_le_mul_right _ inc
    _ = (K+1)*S^h*m^h := by ring

lemma spare (n w d : ℕ) (hd : 0<d) : n^d+w ≤ (n+w)^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases z : d=0
    · simp [z]
    by_cases u : w=0
    · simp [u]
    have lo : 1 ≤ (n+w)^d := Nat.one_le_pow _ _ (by omega)
    have ge : n^d ≤ (n+w)^d := Nat.pow_le_pow_left (by omega) _
    rw [pow_succ,pow_succ, mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ge) (by simpa using Nat.mul_le_mul_right w lo)

def slab (c q d M w : ℕ) := (q+M)*c*(q^d/w+1)

lemma slab_le (E c q d M w : ℕ) (hd : 0<d) :
    E*w*slab c q d M w ≤ E*c*(q+(M+w))^(d+1) := by
  have extra : w*(q^d/w+1) ≤ (q+(M+w))^d := by
    rw [mul_add,mul_one]
    exact (Nat.add_le_add (Nat.mul_div_le _ _) (show w ≤ M+w by omega)).trans
      (spare q (M+w) d hd)
  rw [pow_succ]
  calc
    _ = (E*c)*(w*(q^d/w+1))*(q+M) := by unfold slab; ring
    _ ≤ (E*c)*(q+(M+w))^d*(q+(M+w)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ extra) (by omega)
    _ = _ := by ring

end SignedBases
end


noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {h q c R M : ℕ} [Fact q.Prime]

lemma pack_width (W : Wheel h c) (b : ZMod q → ℕ) (t : ℤ) (u : ZMod q) (l : q ≤ R) :
    (R:ℤ)*c*(b u-t) ≤ pack W b R t u ∧
      pack W b R t u < (R:ℤ)*c*(b u-t+1) := by
  have rp : (0:ℤ) < R := by have := (Fact.out : q.Prime).pos; omega
  have wl := mul_nonneg rp.le W.lo
  have wh := mul_le_mul_of_nonneg_left (show W.shift + 1 ≤ (c:ℤ) by have := W.hi; omega) rp.le
  have uv : (u.val:ℤ) < R := by have := u.val_lt; omega
  have hp : (0:ℤ) ≤ u.val := by omega
  unfold pack
  constructor <;> linarith

lemma pack_window (W : Wheel h c) (b : ZMod q → ℕ) (hb : ∀ u, b u < q^(h-1))
    (w : ℕ) (wp : 0<w) (a : ℤ) (M : ℕ) (u : ZMod q) :
    let N := slab c q (h-1) M w
    let m := q^(h-1)/w+1
    let y := pack W b (q+M) (-a*m) u
    a*N ≤ y ∧ y < (a+w)*N := by
  let m := q^(h-1)/w+1
  have btm := hb u
  have top : q^(h-1) ≤ w*m := by
    unfold m
    have l := Nat.mod_lt (q^(h-1)) wp
    have e := Nat.mod_add_div (q^(h-1)) w
    rw [mul_add,mul_one]
    omega
  have b1 : (b u:ℤ)+1 ≤ (w:ℤ)*m := by exact_mod_cast (show b u + 1 ≤ w*m by omega)
  have b0 : (0:ℤ) ≤ b u := by omega
  have cp : (0:ℤ) ≤ (↑(q+M:ℕ):ℤ)*c := by positivity
  obtain ⟨l,k⟩ := pack_width W b (-a*m) u (show q ≤ q+M by omega)
  change a*(↑((q+M)*c*m:ℕ):ℤ) ≤ pack W b (q+M) (-a*m) u ∧
    pack W b (q+M) (-a*m) u < (a+w)*(↑((q+M)*c*m:ℕ):ℤ)
  simp only [Nat.cast_mul]
  exact ⟨le_trans (by linarith only [mul_nonneg cp b0]) l,
    lt_of_lt_of_le k (by linarith only [mul_le_mul_of_nonneg_left b1 cp])⟩

/-- Density at prescribed scales. The loss of 2M+1 points is independent
of the prime and of the chosen location of the interval. -/
lemma dense_block (hh : 3≤h) (W : Wheel h c)
    (M E L : ℕ) (a : ℤ) {w : ℕ} (wp : 0<w) :
    ∃ N : ℕ, L ≤ N ∧ ∃ S : Finset ℤ, S.Nonempty ∧ Gap h M S ∧
      (∀ y ∈ S, a*N ≤ y ∧ y < (a+w)*N) ∧
      E*w*N ≤ (E*c+1)*S.card^h := by
  obtain ⟨Q,cost⟩ := overhead (E*c) h (M+w) (2*M+1)
  obtain ⟨q,bq,prime⟩ := Nat.exists_infinite_primes (Q+L+2*M+2)
  have : Fact q.Prime := ⟨prime⟩
  obtain ⟨b,hb,dec⟩ := logs_exist q (h-1) (by omega)
  let t := -a*((q^(h-1)/w+1:ℕ):ℤ)
  let y := pack W b (q+M) t
  let T := (Finset.univ : Finset (ZMod q)).image y
  have card : T.card = q := by
    rw [show T = univ.image y by rfl,card_image_of_injective]
    · rw [card_univ,ZMod.card]
    · exact pack_inj W b t (by omega)
  have d : WeakGap h M T := by
    have s : (↑T:Set ℤ) = Set.range y := by simp [T]
    rw [s]
    exact pack_gap W b dec t (by omega) le_rfl
  obtain ⟨S,sub,bd,k⟩ := prune_gap (by omega) T d
  refine ⟨slab c q (h-1) M w,?_,S,card_pos.mp (by omega),k,?_,?_⟩
  · have p := W.pos
    unfold slab
    exact le_trans (by omega : L ≤ q+M) ((Nat.le_mul_of_pos_right _ p).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  · intro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp (show v ∈ univ.image y from sub hv)
    exact pack_window W b hb w wp a M u
  · have v := slab_le E c q (h-1) M w (by omega)
    rw [show h-1+1=h by omega] at v
    exact v.trans (cost q S.card (by omega) (by omega))

end SignedBases
end


noncomputable section
namespace SignedBases
open Finset
open scoped Classical

/-! Three kinds of finite requests. Any finite stage can meet the next one.
The parameter c is allowed to vary with the request. -/

variable {h c E L w j k : ℕ} {a z : ℤ} {A B : Set ℤ} {f : ℤ → ℕ∞}

def window (A : Set ℤ) (a : ℤ) (w N : ℕ) : Finset ℤ :=
  (Finset.Ico (a*N) ((a+w)*N)).filter (· ∈ A)

lemma mem_window {y : ℤ} {N : ℕ} :
    y ∈ window A a w N ↔ (a*N ≤ y ∧ y < (a+w)*N) ∧ y ∈ A := by
  simp [window]

lemma window_mono {N : ℕ} (ab : A ⊆ B) :
    window A a w N ⊆ window B a w N := by
  intro y hy
  have e := mem_window.mp hy
  exact mem_window.mpr ⟨e.1,ab e.2⟩

def Big (h c : ℕ) (A : Set ℤ) (a : ℤ) (w E L : ℕ) : Prop :=
  ∃ N : ℕ, L ≤ N ∧ E*w*N ≤ (E*c+1)*(window A a w N).card^h

lemma Big.mono (p : Big h c A a w E L) (ab : A ⊆ B) : Big h c B a w E L := by
  obtain ⟨n,l,g⟩ := p
  exact ⟨n,l,g.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card (window_mono ab)) _))⟩

def Dense (h c : ℕ) (A : Set ℤ) : Prop :=
  ∀ (a : ℤ) (w E L : ℕ), 0<w → Big h c A a w E L

lemma Valid.dense (hh : 3≤h) (ff : Allowed f) (v : Valid h f A) (W : Wheel h c)
    (a : ℤ) (wp : 0<w) (E L : ℕ) :
    ∃ B, A ⊆ B ∧ B.Nonempty ∧ Valid h f B ∧ Big h c B a w E L := by
  obtain ⟨s,u⟩ := ff
  obtain ⟨r,t⟩ := finite_limited v.finite
  let R := r+s
  obtain ⟨N,n,S,ne,d,loc,e⟩ := dense_block hh W (2*h*R) E L a wp
  have aR : Limited A R := t.mono (by unfold R; omega)
  have bR : Limited {z | f z=0} R := u.mono (by unfold R; omega)
  have sub : S ⊆ window (A ∪ S) a w N := by
    intro x hx
    exact mem_window.mpr ⟨loc x hx, .inr hx⟩
  obtain ⟨x,hx⟩ := ne
  exact ⟨A ∪ S,Set.subset_union_left,⟨x,.inr hx⟩,v.attach (by omega) S.finite_toSet aR bR d,
    N,n,e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card sub) _))⟩

lemma Valid.fill (hh : 2≤h) (ff : Allowed f) (v : Valid h f A) {n : ℕ} (need : n ≤ f z) :
    ∃ B, A ⊆ B ∧ Valid h f B ∧ (n:ℕ∞) ≤ (reps B h z).encard := by
  induction n with
  | zero => exact ⟨A,Set.Subset.rfl,v,by simp⟩
  | succ n ih =>
    rw [Nat.cast_succ] at need ⊢
    obtain ⟨B,s,w,l⟩ := ih (le_trans le_self_add need)
    by_cases met : (n:ℕ∞)+1 ≤ (reps B h z).encard
    · exact ⟨B,s,w,met⟩
    have free := lt_of_not_ge met |>.trans_le need
    obtain ⟨D,hs⟩ := InsertData.exists_data (h:=h) (p:=h-1) (k:=0) w.finite ff (by omega) z
    exact ⟨D.grow,s.trans D.sub,D.pure_valid hh w hs free,(add_le_add_left l 1).trans (D.more hh)⟩

lemma Valid.cover (hh : 2≤h) (ff : Allowed f) (v : Valid h f A) (ne : A.Nonempty)
    (jp : 0<j) (kp : 0<k) (e : j+k=h) (z : ℤ) :
    ∃ B, A ⊆ B ∧ Valid h f B ∧ Covers B j k z := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
  by_cases met : Covers A (p+1) k z
  · exact ⟨A,Set.Subset.rfl,v,met⟩
  obtain ⟨D,g⟩ := InsertData.exists_data v.finite ff e.symm z
  exact ⟨D.grow,D.sub,D.mixed_step hh ne v g kp met,_,D.expr⟩

abbrev Goal := (ℤ × ℕ) ⊕ (ℤ × ℕ × ℕ) ⊕ (ℤ × ℕ × ℕ × ℕ × ℕ)

def Demand (h : ℕ) (f : ℤ → ℕ∞) (A : Set ℤ) : Goal → Prop
  | .inl (z,n) => (n:ℕ∞) ≤ f z → (n:ℕ∞) ≤ (reps A h z).encard
  | .inr (.inl (z,j,k)) => 0<j ∧ 0<k ∧ j+k=h → Covers A j k z
  | .inr (.inr (a,w,E,L,c)) => 0<w ∧ Nonempty (Wheel h c) → Big h c A a w E L

lemma Demand.mono {g : Goal} (e : Demand h f A g) (sub : A ⊆ B) : Demand h f B g := by
  rcases g with ⟨z,n⟩|⟨z,j,k⟩|⟨a,w,E,L,c⟩
  · exact fun w => (e w).trans (Set.encard_mono (reps_mono sub))
  · exact fun w => (e w).mono sub
  · exact fun w => (e w).mono sub

lemma Valid.next (hh : 3≤h) (ff : Allowed f) (v : Valid h f A) (ne : A.Nonempty)
    (g : Goal) : ∃ B, A ⊆ B ∧ Valid h f B ∧ Demand h f B g := by
  rcases g with ⟨z,n⟩|⟨z,j,k⟩|⟨a,w,E,L,c⟩
  · by_cases e : (n:ℕ∞) ≤ f z
    · obtain ⟨B,s,p,q⟩ := v.fill (by omega) ff e
      exact ⟨B,s,p,fun _ => q⟩
    · exact ⟨A,Set.Subset.rfl,v,fun q => (e q).elim⟩
  · by_cases e : 0<j ∧ 0<k ∧ j+k=h
    · obtain ⟨B,s,p,q⟩ := v.cover (by omega) ff ne e.1 e.2.1 e.2.2 z
      exact ⟨B,s,p,fun _ => q⟩
    · exact ⟨A,Set.Subset.rfl,v,fun q => (e q).elim⟩
  · by_cases e : 0<w ∧ Nonempty (Wheel h c)
    · obtain ⟨B,s,_,p,q⟩ := v.dense hh ff e.2.some a e.1 E L
      exact ⟨B,s,p,fun _ => q⟩
    · exact ⟨A,Set.Subset.rfl,v,fun q => (e q).elim⟩

end SignedBases
end


noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {h c : ℕ} {A : Set ℤ} {f : ℤ → ℕ∞} {z : ℤ}

lemma basic_wheel (hh : 2≤h) : Nonempty (Wheel h (wheel 1 (h-1))) := by
  have e := wheel_exists (a:=1) (b:=h-1) (by omega) (by omega) (by simp)
  rwa [show 1+(h-1) = h by omega] at e

lemma Valid.chain (v : Valid h f A) (hh : 3≤h) (ff : Allowed f) :
    ∃ F : ℕ → Set ℤ, A ⊆ F 0 ∧ Monotone F ∧ (∀ n, Valid h f (F n)) ∧
      ∀ g : Goal, ∃ n, Demand h f (F n) g := by
  obtain ⟨W⟩ := basic_wheel (h:=h) (by omega)
  obtain ⟨X,ax,ne,vx,_⟩ := v.dense hh ff W 0 (by decide : 0<1) 1 1
  obtain ⟨g,sur⟩ := exists_surjective_nat Goal
  let Stage := {Y : Set ℤ // Valid h f Y ∧ Y.Nonempty}
  let initial : Stage := ⟨X,vx,ne⟩
  have pick (n : ℕ) (s : Stage) : ∃ t : Stage, s.val ⊆ t.val ∧ Demand h f t.val (g n) := by
    obtain ⟨Y,e,u,w⟩ := s.property.1.next hh ff s.property.2 (g n)
    exact ⟨⟨Y,u,s.property.2.mono e⟩,e,w⟩
  choose step info using pick
  let stages : ℕ → Stage := Nat.rec initial step
  let F : ℕ → Set ℤ := fun n => (stages n).val
  refine ⟨F,ax,monotone_nat_of_le_succ (fun n => (info n (stages n)).1),
    fun n => (stages n).property.1,?_⟩
  intro i
  obtain ⟨n,rfl⟩ := sur i
  exact ⟨n+1,(info n (stages n)).2⟩

variable {F : ℕ → Set ℤ}

lemma Uses.stage {u : Bag} (s : Uses (⋃ i, F i) u) (mon : Monotone F) :
    ∃ i, Uses (F i) u := by
  induction u using Multiset.induction_on with
  | empty => exact ⟨0,uses_empty⟩
  | cons a u ih =>
    obtain ⟨hu,r⟩ := uses_cons.mp s
    obtain ⟨i,p⟩ := Set.mem_iUnion.mp hu
    obtain ⟨j,q⟩ := ih r
    exact ⟨max i j,uses_cons.mpr ⟨mon (le_max_left i j) p,q.mono (mon (le_max_right i j))⟩⟩

lemma finite_stage {U : Set Bag} (u : U.Finite) (mon : Monotone F)
    (e : U ⊆ reps (⋃ i, F i) h z) : ∃ n, U ⊆ reps (F n) h z := by
  induction U,u using Set.Finite.induction_on with
  | empty => exact ⟨0,Set.empty_subset _⟩
  | @insert a s ne fin ih =>
    have g := e (Set.mem_insert a s)
    obtain ⟨i,p⟩ := g.1.stage mon
    obtain ⟨j,q⟩ := ih ((Set.subset_insert _ _).trans e)
    have r : a ∈ reps (F (max i j)) h z := ⟨p.mono (mon (le_max_left _ _)),g.2⟩
    exact ⟨max i j,Set.insert_subset r (q.trans (reps_mono (mon (le_max_right _ _))))⟩

lemma upper_union (mon : Monotone F) (v : ∀ n, Valid h f (F n)) :
    (reps (⋃ i, F i) h z).encard ≤ f z := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro n ne
  obtain ⟨U,s,e⟩ := Set.exists_subset_encard_eq ne
  have fin := Set.finite_of_encard_le_coe e.le
  obtain ⟨j,q⟩ := finite_stage fin mon s
  exact e.ge.trans ((Set.encard_mono q).trans ((v j).le z))

lemma short_union (mon : Monotone F) (v : ∀ n, Valid h f (F n)) :
    Bh (h-1) (⋃ i, F i) := by
  intro u w a b e l r
  obtain ⟨j,jp⟩ := (uses_add.mpr ⟨a,b⟩).stage mon
  obtain ⟨p,q⟩ := uses_add.mp jp
  exact (v j).short p q e l r

lemma mixed_union (mon : Monotone F) (v : ∀ n, Valid h f (F n)) :
    Mixed (⋃ i, F i) h := by
  intro j k jp kp e z P Q T p q t
  have pe := uses_add.mpr ⟨p.pos,p.neg⟩
  have qe := uses_add.mpr ⟨q.pos,q.neg⟩
  have te := uses_add.mpr ⟨t.pos,t.neg⟩
  obtain ⟨i,g⟩ := (uses_add.mpr ⟨pe,uses_add.mpr ⟨qe,te⟩⟩).stage mon
  simp only [uses_add] at g
  obtain ⟨⟨px,py⟩,⟨qx,qy⟩,tx,ty⟩ := g
  exact (v i).mixed jp kp e (p.down px py) (q.down qx qy) (t.down tx ty)

def AllSplits (A : Set ℤ) (h : ℕ) : Prop :=
  ∀ ⦃j k : ℕ⦄, 0 < j → 0 < k → j+k=h → ∀ z : ℤ, Covers A j k z

def AllWindows (A : Set ℤ) (h : ℕ) : Prop :=
  ∀ c : ℕ, Nonempty (Wheel h c) → Dense h c A

theorem extend (hh : 3≤h) (ff : Allowed f) (v : Valid h f A) :
    ∃ B, A ⊆ B ∧ (∀ z, (reps B h z).encard = f z) ∧ Bh (h-1) B ∧
      AllSplits B h ∧ Mixed B h ∧ AllWindows B h := by
  obtain ⟨F,s,m,u,r⟩ := v.chain hh ff
  let B := ⋃ i, F i
  have met (g : Goal) : Demand h f B g := by
    obtain ⟨n,e⟩ := r g
    exact e.mono (Set.subset_iUnion F n)
  refine ⟨B,s.trans (Set.subset_iUnion F 0),?_,short_union m u,?_,mixed_union m u,?_⟩
  · intro z
    exact le_antisymm (upper_union m u)
      (ENat.forall_natCast_le_iff_le.mp fun n => met (.inl (z,n)))
  · intro j k p q e z
    exact met (.inr (.inl (z,j,k))) ⟨p,q,e⟩
  · intro c d a w E L wp
    exact met (.inr (.inr (a,w,E,L,c))) ⟨wp,d⟩

/-- Arbitrary prescribed h-fold counts, with finitely many zero targets.
Every mixed split covers all integers using at most two formal expressions. -/
theorem prescribed (hh : 3≤h) (ff : {z | f z = 0}.Finite) :
    ∃ B : Set ℤ, (∀ z, (reps B h z).encard = f z) ∧ Bh (h-1) B ∧
      AllSplits B h ∧ Mixed B h ∧ AllWindows B h := by
  obtain ⟨B,_,rest⟩ := extend hh (finite_limited ff) (Valid.empty (by omega))
  exact ⟨B,rest⟩

end SignedBases
end

noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {h j k a b : ℕ} {A : Set ℤ} {f : ℤ → ℕ∞}

lemma Bh.valid (e : Bh h A) (fin : A.Finite) : Valid h (fun _ => 1) A where
  finite := fin
  short := fun _ _ u v m l => e u v m (by omega)
  mixed := fun _ _ _ _ s _ _ _ _ p q _ => Or.inl (e.single s p q)
  le := fun _ => Set.encard_le_one_iff.mpr fun _ _ r s =>
    e r.1 s.1 (r.2.1.trans s.2.1.symm) r.2.1.le (r.2.2.trans s.2.2.symm)

lemma Bh.of_one (s : Bh (h-1) A) (e : ∀ z, (reps A h z).encard = 1) : Bh h A := by
  intro u v p q t l r
  by_cases m : u.card=h
  · exact Set.encard_le_one_iff.mp (e u.sum).le u v ⟨p,m,rfl⟩ ⟨q,t.symm.trans m,r.symm⟩
  exact s p q t (by omega) r

lemma AllWindows.coprime (w : AllWindows A h) (ap : 0 < a) (bp : 0 < b)
    (e : a+b=h) (co : Nat.Coprime a b) : Dense h (wheel a b) A := by
  apply w
  rw [← e]
  exact wheel_exists ap bp co

def UniqueSums (A : Set ℤ) (h : ℕ) : Prop :=
  ∀ z : ℤ, ∃! u : Multiset ℤ, (∀ x ∈ u, x ∈ A) ∧ u.card=h ∧ u.sum=z

def UniqueSigns (A : Set ℤ) (h : ℕ) : Prop :=
  ∀ ⦃j k : ℕ⦄, 0 < j → 0 < k → j+k=h → ∀ z : ℤ, Covers A j k z ∧ Single A j k z

/-- Every finite B_h set extends to a unique basis on the integers. The same
set works for every fixed split, with uniqueness after formal cancellation. -/
theorem unique_extension (hh : 3 ≤ h) (fin : A.Finite) (e : Bh h A) :
    ∃ B : Set ℤ, A ⊆ B ∧ UniqueSums B h ∧ Bh h B ∧ UniqueSigns B h ∧ AllWindows B h := by
  have ff : Allowed (fun _ => 1) := ⟨0,by simp [Limited]⟩
  obtain ⟨B,sub,one,short,spl,_,dense⟩ := extend hh ff (e.valid fin)
  have bh := Bh.of_one short one
  refine ⟨B,sub,?_,bh,?_,dense⟩
  · intro z
    obtain ⟨u,r⟩ := Set.encard_eq_one.mp (one z)
    have p : u ∈ reps B h z := by rw [r]; exact Set.mem_singleton _
    exact ⟨u,p,fun v q => Set.encard_le_one_iff.mp (one z).le v u q p⟩
  · exact fun _ _ jp kp r z => ⟨spl jp kp r z,bh.single r⟩

def symCount (A : Set ℤ) (N : ℕ) : ℕ :=
  ((Icc (-(N:ℤ)) N).filter (· ∈ A)).card

lemma AllWindows.symmetric (w : AllWindows A h) (ap : 0 < a) (bp : 0 < b)
    (e : a+b=h) (co : Nat.Coprime a b) (E L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ E*2*N ≤ (E*wheel a b+1)*(symCount A N)^h := by
  obtain ⟨N,l,c⟩ := w.coprime ap bp e co (-1) 2 E L (by decide)
  have d : (window A (-1) 2 N).card ≤ symCount A N := by
    apply card_le_card
    intro x hx
    obtain ⟨⟨r,s⟩,p⟩ := mem_window.mp hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by simpa using r,by norm_num at s; omega⟩,p⟩
  exact ⟨N,l,c.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d _))⟩

/-- Positive upper limit in the unique representation problem, expressed
by integers alone. The quantifier on L requires arbitrarily large radii. -/
theorem dense_unique (hh : 3 ≤ h) :
    ∃ A : Set ℤ, (∀ z : ℤ, ∃! u : Multiset ℤ, (∀ x ∈ u, x ∈ A) ∧ u.card=h ∧ u.sum=z) ∧
      Bh h A ∧ UniqueSigns A h ∧
      ∀ a b : ℕ, 0<a → 0<b → a+b=h → Nat.Coprime a b → ∀ E L : ℕ,
        ∃ N : ℕ, L ≤ N ∧ E*2*N ≤ (E*(a*a+a*b+b*b)+1)*(symCount A N)^h := by
  have bh : Bh h ∅ := fun _ _ p q _ _ _ => p.zero.trans q.zero.symm
  obtain ⟨A,_,u,v,s,w⟩ := unique_extension hh Set.finite_empty bh
  exact ⟨A,u,v,s,fun _ _ ap bp e co => w.symmetric ap bp e co⟩

end SignedBases
end

noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {h j k : ℕ} {A : Set ℤ} {z : ℤ} {u : Bag}

lemma split_bag (g : u.card = j+k) :
    ∃ p q : Bag, u = p+q ∧ p.card=j ∧ q.card=k := by
  have cp : 0 < (u.powersetCard j).card := by
    rw [Multiset.card_powersetCard]
    exact Nat.choose_pos (by omega)
  obtain ⟨p,r⟩ := Multiset.card_pos_iff_exists_mem.mp cp
  obtain ⟨le,eq⟩ := Multiset.mem_powersetCard.mp r
  obtain ⟨q,d⟩ := exists_add_of_le le
  rw [d,Multiset.card_add] at g
  exact ⟨p,q,d,eq,by omega⟩

/-- The mixed bound two cannot be lowered for any split if an ordinary
h-term sum has two distinct representations. This does not assume density. -/
theorem double_forces_double (e : j+k=h) (many : 1 < (reps A h z).encard) :
    ∃ t : ℤ, ∃ P Q, Expression A j k t P ∧ Expression A j k t Q ∧ ¬Same P Q := by
  obtain ⟨u,v,⟨a,c,r⟩,⟨b,d,s⟩,ne⟩ := Set.one_lt_encard_iff.mp many
  obtain ⟨p,q,rfl,pc,qc⟩ := split_bag (c.trans e.symm)
  obtain ⟨x,y,rfl,xc,yc⟩ := split_bag (d.trans e.symm)
  obtain ⟨ap,aq⟩ := uses_add.mp a
  obtain ⟨bx,by'⟩ := uses_add.mp b
  rw [Multiset.sum_add] at r s
  exact ⟨p.sum-y.sum,(p,y),(x,q),⟨ap,by',pc,yc,rfl⟩,⟨bx,aq,xc,qc,by dsimp;omega⟩,ne⟩

theorem prescribed_sharp (hh : 3≤h) {f : ℤ → ℕ∞} (ff : {t | f t = 0}.Finite)
    (many : 1 < f z) :
    ∃ A : Set ℤ, (∀ t, (reps A h t).encard = f t) ∧ Bh (h-1) A ∧ AllWindows A h ∧
      AllSplits A h ∧ Mixed A h ∧ ∀ j k : ℕ, 0<j → 0<k → j+k=h →
        ∃ t : ℤ, ∃ P Q, Expression A j k t P ∧ Expression A j k t Q ∧ ¬Same P Q := by
  obtain ⟨A,g,s,c,m,w⟩ := prescribed hh ff
  exact ⟨A,g,s,w,c,m,fun _ _ _ _ e =>
    double_forces_double (A:=A) (z:=z) e (by rw [g]; exact many)⟩

end SignedBases
end

noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {h g : ℕ} {A : Set ℤ}

/-- Counting bound. In particular a positive upper limit is the correct
order of magnitude whenever the prescribed function is bounded. -/
theorem counting (bd : ∀ z : ℤ, (reps A h z).encard ≤ (g : ℕ∞)) (N : ℕ) :
    (symCount A N)^h ≤ h.factorial * (g * (2*h*N+1)) := by
  let S := (Icc (-(N:ℤ)) N).filter (· ∈ A)
  let T := Icc (-((h:ℤ)*N)) ((h:ℤ)*N)
  let U := (univ : Finset (Sym (↥S) h))
  let val : Sym (↥S) h → Bag := fun s => (s : Multiset (↥S)).map (fun x : ↥S => (x:ℤ))
  have inj : Function.Injective val :=
    (Multiset.map_injective (Subtype.val_injective (p:=fun x => x ∈ S))).comp Sym.coe_injective
  have supp (s) : Uses (↑S) (val s) := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp hx
    exact v.property
  have len (s) : (val s).card = h := by simp [val]
  have lim : Limited (↑S) N := fun _ hx => mem_Icc.mp (mem_filter.mp hx).1
  have sub : (↑S : Set ℤ) ⊆ A := fun _ hx => (mem_filter.mp hx).2
  have main : U.card ≤ g*T.card := by
    apply card_le_mul_card_image_of_maps_to (f:=fun s => (val s).sum)
    · intro s _
      have b := (supp s).size lim
      rw [len,neg_mul] at b
      exact mem_Icc.mpr b
    intro b _
    let V := U.filter (fun s => (val s).sum = b)
    have i : val '' (↑V : Set _) ⊆ reps A h b := by
      rintro _ ⟨s,hs,rfl⟩
      exact ⟨(supp s).mono sub,len s,(mem_filter.mp hs).2⟩
    have eq := (Set.encard_mono i).trans (bd b)
    rw [inj.encard_image,Set.encard_coe_eq_coe_finsetCard] at eq
    exact_mod_cast eq
  have cT : T.card = 2*h*N+1 := by
    dsimp [T]
    rw [Int.card_Icc]
    rw [show (h:ℤ)*↑N+1 - -((h:ℤ)*↑N) = ((2*h*N+1:ℕ):ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  have cU : U.card = (S.card+h-1).choose h := by
    simp only [U,card_univ,Sym.card_sym_eq_choose,Fintype.card_coe]
  rw [cT,cU] at main
  have low := Nat.pow_succ_le_ascFactorial S.card h
  rw [Nat.ascFactorial_eq_factorial_mul_choose'] at low
  exact low.trans (Nat.mul_le_mul_left _ main)

theorem Bh.upper (bh : Bh h A) (N : ℕ) :
    (symCount A N)^h ≤ h.factorial * (2*h*N+1) := by
  have bd (z : ℤ) : (reps A h z).encard ≤ ((1:ℕ):ℕ∞) := by
    rw [Nat.cast_one]
    exact Set.encard_le_one_iff.mpr fun _ _ r s =>
      bh r.1 s.1 (r.2.1.trans s.2.1.symm) r.2.1.le (r.2.2.trans s.2.2.symm)
  simpa only [one_mul] using counting bd N

end SignedBases
end



noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {h c : ℕ} {A B : Set ℤ}

def positiveCount (A : Set ℤ) (N : ℕ) : ℕ :=
  ((Icc 1 (N:ℤ)).filter (· ∈ A)).card

def Often (A : Set ℤ) (h c : ℕ) : Prop :=
  ∀ E L : ℕ, ∃ N : ℕ, L ≤ N ∧ E*N ≤ (E*c+1)*(positiveCount A N)^h

lemma Often.infinite (e : Often A h c) : A.Infinite := by
  intro fin
  obtain ⟨N,l,p⟩ := e 1 ((1*c+1)*fin.toFinset.card^h+1)
  have r : positiveCount A N ≤ fin.toFinset.card :=
    card_le_card (fun _ hx => fin.mem_toFinset.mpr (mem_filter.mp hx).2)
  have := p.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r _))
  omega

lemma Dense.tail (d : Dense h c A) {R : ℕ} (sub : ∀ x ∈ A, (R:ℤ)<x → x ∈ B) :
    Often B h c := by
  intro E L
  by_cases ep : E = 0
  · exact ⟨L,le_rfl,by simp [ep]⟩
  let w := 2*E*c+1
  obtain ⟨N,l,r⟩ := d 1 w (2*E) (L+R+1) (by unfold w;omega)
  let K := (1+w)*N
  have under : N ≤ K := Nat.le_mul_of_pos_left _ (by omega)
  have card : (window A 1 w N).card ≤ positiveCount B K := by
    apply card_le_card
    intro y hy
    obtain ⟨⟨g,k⟩,e⟩ := mem_window.mp hy
    have m : (K:ℤ) = (1+(w:ℤ))*N := by unfold K; push_cast; rfl
    rw [one_mul] at g
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,sub y e (by omega)⟩
  have q : 2*E*w*N ≤ w*(positiveCount B K)^h :=
    r.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card _))
  refine ⟨K,by omega,Nat.le_of_mul_le_mul_left ?_ (show 0<w by unfold w; omega)⟩
  calc
    w*(E*K) = (E*c+1)*(2*E*w*N) := by unfold K w; ring
    _ ≤ (E*c+1)*(w*(positiveCount B K)^h) := Nat.mul_le_mul_left _ q
    _ = _ := by ring

lemma Bh.subset (bh : Bh h A) (sub : B ⊆ A) : Bh h B :=
  fun _ _ a b => bh (a.mono sub) (b.mono sub)

/-- One infinite positive extension of any given finite B_h set, with any
finite set of exclusions. It attains all the stated lower bounds. -/
theorem positive_extension (hh : 3 ≤ h) (fin : A.Finite) (pos : ∀ x ∈ A, 0<x)
    (bh : Bh h A) {D : Set ℤ} (df : D.Finite) (dj : Disjoint A D) :
    ∃ B : Set ℤ, A ⊆ B ∧ (∀ x ∈ B, 0 < x) ∧ Disjoint B D ∧ Bh h B ∧ B.Infinite ∧
      ∀ a b : ℕ, 0<a → 0<b → a+b=h → Nat.Coprime a b → Often B h (wheel a b) := by
  obtain ⟨S,sub,_,e,_,d⟩ := unique_extension hh fin bh
  let B := {x ∈ S | 0 < x ∧ x ∉ D}
  obtain ⟨R,r⟩ := finite_limited df
  have tail (c : ℕ) (w : Nonempty (Wheel h c)) : Often B h c := by
    apply (d c w).tail (R:=R)
    intro x hx l
    exact ⟨hx,by omega,fun xd => (not_le.mpr l) (r x xd).2⟩
  refine ⟨B,fun x hx => ⟨sub hx,pos x hx,Set.disjoint_left.mp dj hx⟩,fun _ q => q.2.1,
    Set.disjoint_left.mpr (fun _ q => q.2.2),e.subset (fun _ q => q.1),
    (tail _ (basic_wheel (by omega))).infinite,?_⟩
  intro a b ap bp g co
  apply tail
  rw [←g]
  exact wheel_exists ap bp co

lemma strict_improvement {a b : ℕ} (ap : 0<a) (bp : 0<b) :
    wheel a b < (a+b)^2 := by
  unfold wheel
  nlinarith [Nat.mul_pos ap bp]

end SignedBases
end

noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {q M n : ℕ}

lemma sum_congr {b : ZMod q → ℕ} {y : ZMod q → ℤ}
    (modular : ∀ a, y a ≡ (b a:ℤ) [ZMOD n]) (s : Multiset (ZMod q)) :
    (s.map y).sum ≡ ((s.map b).sum:ℤ) [ZMOD n] := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,Nat.cast_add]
    exact (modular a).add ih

lemma Bose_lift {b : ZMod q → ℕ} {y : ZMod q → ℤ}
    (dec : ModDecodes 2 b) (md : ∀ a, y a ≡ (b a:ℤ) [ZMOD ↑(q^2-1:ℕ)]) :
    Function.Injective y ∧ Bh 2 (Set.range y) := by
  have decode (s t : Multiset (ZMod q)) (e : s.card = t.card) (l : s.card ≤ 2)
      (v : (s.map y).sum = (t.map y).sum) : s=t := by
    apply dec s t e (by omega) (by omega)
    apply Int.natCast_modEq_iff.mp
    have r := sum_congr md s
    rw [v] at r
    exact r.symm.trans (sum_congr md t)
  constructor
  · intro x z e
    have s := decode {x} {z} (by simp) (by simp) (by simp [e])
    simpa using s
  · intro u v a b e l r
    obtain ⟨s,rfl⟩ := a.pull
    obtain ⟨t,rfl⟩ := b.pull
    simp only [Multiset.card_map] at e l
    exact congrArg (Multiset.map y) (decode s t e l r)

def shell (positive : Bool) (n z : ℕ) : ℤ :=
  if positive then (z:ℤ)+n else if 2*z < n then (z:ℤ)-n else z

def width (positive : Bool) : ℕ := if positive then 2 else 1

lemma shell_mod (pos : Bool) (n z : ℕ) : shell pos n z ≡ (z:ℤ) [ZMOD n] := by
  unfold shell
  split
  · rw [Int.add_modulus_modEq_iff]
  split
  · rw [Int.sub_modulus_modEq_iff]
  exact Int.ModEq.refl _

lemma shell_size (pos : Bool) (z : ℕ) (l : z<n) :
    (width pos*n:ℕ) ≤ 2*|shell pos n z| ∧ |shell pos n z| ≤ (width pos*n:ℕ) ∧
    (pos = true → 0 < shell pos n z) := by
  cases pos <;> simp [width,shell] <;> (try split_ifs) <;> simp only [abs_eq_max_neg] <;> omega

/-- Fold the lower half of a modular Sidon set to the left. For a
positive block use the next full period instead. -/
lemma bose_shell (q : ℕ) [Fact q.Prime] (pos : Bool) :
    ∃ S : Finset ℤ, S.card=q ∧ Bh 2 S ∧
      ∀ x ∈ S, (width pos*(q^2-1):ℕ) ≤ 2*|x| ∧ |x| ≤ (width pos*(q^2-1):ℕ) ∧
        (pos=true → 0<x) := by
  obtain ⟨b,l,d⟩ := logs_modular q 2 le_rfl
  let y := fun a => shell pos (q^2-1) (b a)
  obtain ⟨inj,e⟩ := Bose_lift (y:=y) d (fun a => shell_mod pos _ _)
  refine ⟨univ.image y,?_,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_univ,ZMod.card]
  · simpa only [coe_image,coe_univ,Set.image_univ] using e
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact shell_size pos _ (l a)

end SignedBases
end



noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {M n : ℕ} {A : Set ℤ}

lemma prune_diff (T : Finset ℤ) (bh : Bh 2 T) (I : Finset ℤ) :
    ∃ S ⊆ T, T.card ≤ S.card + I.card ∧ ∀ x ∈ S, ∀ y ∈ S, x-y ∈ I → x=y := by
  induction I using Finset.induction_on with
  | empty => exact ⟨T,Subset.rfl,by simp,by simp⟩
  | @insert z I nz ih =>
    obtain ⟨S,sub,le,f⟩ := ih
    by_cases hit : ∃ x ∈ S, ∃ y ∈ S, x-y=z ∧ x≠y
    · obtain ⟨x,hx,y,hy,rfl,ne⟩ := hit
      refine ⟨S.erase x,(erase_subset _ _).trans sub,?_,?_⟩
      · rw [card_insert_of_notMem nz]
        have := card_erase_add_one hx
        omega
      intro a ha b hb t
      have pa := mem_of_mem_erase ha
      have pb := mem_of_mem_erase hb
      rcases mem_insert.mp t with w|w
      · have eq : ({x,b} : Bag) = {a,y} := by
          apply bh
          · simp [Uses, sub hx,sub pb]
          · simp [Uses, sub pa,sub hy]
          · simp
          · simp
          simp
          omega
        have h : x ∈ ({a,y} : Bag) := eq ▸ (show x ∈ ({x,b} : Bag) by simp)
        have : x=a ∨ x=y := by simpa using h
        exact ((mem_erase.mp ha).1 (this.resolve_right ne).symm).elim
      · exact f a pa b pb w
    · refine ⟨S,sub,le.trans (Nat.add_le_add_left (card_le_card (subset_insert _ _)) _),?_⟩
      intro a ha b hb e
      rcases mem_insert.mp e with w|w
      · exact Classical.byContradiction fun r => hit ⟨a,ha,b,hb,w,r⟩
      · exact f a ha b hb w

lemma trim_shell (T : Finset ℤ)
    (loc : ∀ x ∈ T, (n:ℤ) ≤ 2*|x|) (M : ℕ) :
    ∃ S ⊆ T, T.card ≤ S.card + 2*(M+1) ∧ ∀ x ∈ S, (n:ℤ)+M < 2*|x| := by
  let I := Icc (n:ℤ) (n+M)
  let J := I ∪ I.image Neg.neg
  let D := T.filter (fun x => 2*x ∈ J)
  have le : D.card ≤ J.card := card_le_card_of_injOn (fun x => 2*x)
    (fun _ hx => (mem_filter.mp hx).2) (by intro x _ y _ e; change (2:ℤ)*x = 2*y at e; omega)
  have bound : J.card ≤ 2*(M+1) := by
    have w := card_union_le I (I.image Neg.neg)
    have z := card_image_le (s:=I) (f:=Neg.neg)
    have i : I.card = M+1 := by unfold I;rw [Int.card_Icc];omega
    unfold J
    omega
  refine ⟨T \ D,sdiff_subset,?_,?_⟩
  · have a := card_le_card_sdiff_add_card (s:=T) (t:=D)
    omega
  intro x hx
  obtain ⟨xt,xd⟩ := mem_sdiff.mp hx
  have l := loc x xt
  by_contra! v
  apply xd
  refine mem_filter.mpr ⟨xt,?_⟩
  by_cases u : 0 ≤ x
  · rw [abs_of_nonneg u] at l v
    exact mem_union_left _ (mem_Icc.mpr ⟨l,v⟩)
  · rw [abs_of_neg (lt_of_not_ge u)] at l v
    exact mem_union_right _ (mem_image.mpr ⟨-(2*x),mem_Icc.mpr ⟨by omega,by omega⟩,by simp⟩)

lemma shell_triple (loc : ∀ x ∈ A, (n:ℤ)+M < 2*|x| ∧ |x| ≤ n)
    {x y z : ℤ} (ax : x ∈ A) (ay : y ∈ A) (az : z ∈ A) : (M:ℤ) < |x+y-z| := by
  have a := loc x ax
  have b := loc y ay
  have c := loc z az
  simp only [abs_eq_max_neg] at *
  omega

lemma shell_weak (bh : Bh 2 A)
    (loc : ∀ x ∈ A, (n:ℤ)+M < 2*|x| ∧ |x| ≤ n)
    (apart : ∀ x ∈ A, ∀ y ∈ A, |x-y| ≤ (M:ℤ) → x=y) : WeakGap 2 M A := by
  have none {s t : Bag} (a : Uses A s) (b : Uses A t) (l : s.card < t.card)
      (lt : t.card < s.card+2) (k : t.card ≤ 2) (sm : |s.sum-t.sum| ≤ (M:ℤ)) : False := by
    by_cases r : s.card=0
    · obtain rfl := Multiset.card_eq_zero.mp r
      obtain ⟨z,rfl⟩ := Multiset.card_eq_one.mp (show t.card=1 by simp at *;omega)
      have w := loc z (b z (by simp))
      simp at sm
      omega
    · obtain ⟨z,rfl⟩ := Multiset.card_eq_one.mp (show s.card=1 by omega)
      obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp (show t.card=2 by simp at *;omega)
      have w := shell_triple loc (b x (by simp)) (b y (by simp)) (a z (by simp))
      rw [abs_sub_comm] at sm
      simp at sm
      omega
  intro s t a b l k ls lt sm
  have e : s.card = t.card := by
    rcases lt_trichotomy s.card t.card with c|c|c
    · exact (none a b c lt k sm).elim
    · exact c
    rw [abs_sub_comm] at sm
    exact (none b a c ls l sm).elim
  refine ⟨e,?_⟩
  rintro (r|r)
  · by_cases m : s.card=0
    · rw [Multiset.card_eq_zero.mp m,Multiset.card_eq_zero.mp (e.symm.trans m)]
    have one : s.card=1 := by omega
    have two : t.card=1 := by omega
    obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp one
    obtain ⟨y,rfl⟩ := Multiset.card_eq_one.mp two
    simp only [Multiset.sum_singleton] at sm
    rw [apart x (a _ (by simp)) y (b _ (by simp)) sm]
  · exact bh a b e l r

end SignedBases
end


noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {M h c d : ℕ} {A : Set ℤ} {p : Bool}

def lens (p : Bool) (N : ℕ) : Finset ℤ :=
  Icc (if p then 1 else -(N:ℤ)) N

lemma mem_lens {x : ℤ} {N : ℕ} :
    x ∈ lens p N ↔ -(N:ℤ) ≤ x ∧ x ≤ N ∧ (p = true → 0 < x) := by
  cases p <;> simp [lens]
  omega

def Supply (h c d : ℕ) (p : Bool) : Prop :=
  ∀ M E L : ℕ, ∃ N : ℕ, L ≤ N ∧ ∃ S : Finset ℤ, S.Nonempty ∧ Gap h M S ∧
    S ⊆ lens p N ∧ E*d*N ≤ (E*c+1)*S.card^h

lemma Gap.outside (hh : 1≤h) (g : Gap h M A) (x : ℤ) (hx : x ∈ A) : (M:ℤ) < |x| := by
  by_contra! l
  have eq := (g (u:={x}) (by simpa [Uses] using hx) uses_empty
    (by simpa using hh) (by simp) (by simpa using l)).1
  simp at eq

def spanWidth (p : Bool) : ℕ := if p then 1 else 2

lemma high_supply (hh : 3≤h) (W : Wheel h c) (p : Bool) : Supply h c (spanWidth p) p := by
  intro M E L
  have wp : 0 < spanWidth p := by cases p <;> decide
  obtain ⟨N,l,S,ne,g,loc,b⟩ := dense_block hh W M E L (if p then 0 else -1) wp
  refine ⟨N,l,S,ne,g,?_,b⟩
  intro x hx
  have away := g.outside (by omega) x hx
  have z := loc x hx
  rw [mem_lens]
  cases p <;> norm_num [spanWidth,abs_eq_max_neg] at * <;> omega

lemma shell_gap (q : ℕ) [Fact q.Prime] (p : Bool) (M : ℕ) :
    ∃ D : Finset ℤ, q ≤ D.card + (6*M+4) ∧ Gap 2 M D ∧ D ⊆ lens p (width p*(q^2-1)) := by
  obtain ⟨T,card,bh,a⟩ := bose_shell q p
  obtain ⟨S,st,sc,b⟩ := trim_shell T (fun x hx => (a x hx).1) M
  obtain ⟨U,us,uc,e⟩ := prune_diff S (bh.subset st) (Icc (-(M:ℤ)) M)
  have ut := us.trans st
  have w : WeakGap 2 M U := by
    apply shell_weak (n:=width p*(q^2-1)) (bh.subset ut)
    · exact fun x hx => ⟨b x (us hx),(a x (ut hx)).2.1⟩
    exact fun x hx y hy sm => e x hx y hy (mem_Icc.mpr (abs_le.mp sm))
  obtain ⟨D,du,dc,g⟩ := prune_gap (by decide) U w
  refine ⟨D,?_,g,?_⟩
  · rw [Int.card_Icc] at uc
    omega
  intro x hx
  obtain ⟨_,u,v⟩ := a x (ut (du hx))
  exact mem_lens.mpr ⟨(abs_le.mp u).1,(abs_le.mp u).2,v⟩

lemma two_supply (p : Bool) : Supply 2 (width p) 1 p := by
  intro M E L
  obtain ⟨Q,r⟩ := overhead (E*width p) 2 0 (6*M+4)
  obtain ⟨q,g,prime⟩ := Nat.exists_infinite_primes (Q+L+6*M+5)
  have : Fact q.Prime := ⟨prime⟩
  obtain ⟨D,dc,gap,loc⟩ := shell_gap q p M
  refine ⟨width p*(q^2-1),?_,D,card_pos.mp (by omega),gap,loc,?_⟩
  · have wp : 0<width p := by cases p <;> decide
    have lo : q ≤ q^2 := by nlinarith
    exact le_trans (by omega) (Nat.le_mul_of_pos_left _ wp)
  · rw [mul_one,← mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (r q D.card (by omega) dc)

end SignedBases
end


noncomputable section
namespace SignedBases
open Finset
open scoped Classical

/-! Extend finite stages under an arbitrary pointwise bound. A later
stage may be required to preserve every point in a given finite interval. -/

def mass (p : Bool) (A : Set ℤ) (N : ℕ) :=
  ((lens p N).filter (· ∈ A)).card

def Rising (U : ℕ → ℕ) : Prop :=
  ∀ n, ∃ K, ∀ N, K ≤ N → n ≤ U N

def Capped (p : Bool) (U : ℕ → ℕ) (A : Set ℤ) : Prop :=
  ∀ N, mass p A N ≤ U N

structure Keeps (P : ℕ) (A B : Set ℤ) : Prop where
  sub : A ⊆ B
  fixed : ∀ x ∈ B, |x| ≤ (P:ℤ) → x ∈ A

variable {h r k P Q N : ℕ} {p : Bool} {z : ℤ} {U : ℕ → ℕ}
  {A B D : Set ℤ} {f : ℤ → ℕ∞}

lemma mass_mono (e : A ⊆ B) : mass p A N ≤ mass p B N :=
  card_le_card fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,e (mem_filter.mp hx).2⟩

lemma mass_add (x : ℤ) : mass p (insert x A) N ≤ mass p A N + 1 := by
  have s : (lens p N).filter (· ∈ insert x A) ⊆ insert x ((lens p N).filter (· ∈ A)) := by
    intro y hy
    obtain ⟨g,b⟩ := mem_filter.mp hy
    exact mem_insert.mpr (b.imp_right (fun l => mem_filter.mpr ⟨g,l⟩))
  have l := (card_le_card s).trans (card_insert_le _ _)
  convert! l using 1
  unfold mass
  apply congrArg Finset.card
  ext
  simp

lemma mass_le (fin : A.Finite) : mass p A N ≤ fin.toFinset.card :=
  card_le_card (fun _ hx => fin.mem_toFinset.mpr (mem_filter.mp hx).2)

lemma Keeps.refl (A : Set ℤ) (P : ℕ) : Keeps P A A := ⟨Set.Subset.rfl,fun _ hx _ => hx⟩

lemma Keeps.trans (e : Keeps P A B) (g : Keeps P B D) : Keeps P A D :=
  ⟨e.sub.trans g.sub,fun x hx l => e.fixed _ (g.fixed x hx l) l⟩

lemma Keeps.weaken (e : Keeps Q A B) (l : P≤Q) : Keeps P A B :=
  ⟨e.sub,fun x hx w => e.fixed x hx (by omega)⟩

lemma Keeps.eq (e : Keeps P A B) (l : N≤P) : mass p B N = mass p A N := by
  refine le_antisymm (card_le_card ?_) (mass_mono e.sub)
  intro x hx
  obtain ⟨g,b⟩ := mem_filter.mp hx
  have r := mem_lens.mp g
  exact mem_filter.mpr ⟨g,e.fixed x b (abs_le.mpr ⟨by omega,by omega⟩)⟩

lemma Capped.down (a : Capped p U A) (s : B ⊆ A) : Capped p U B :=
  fun _ => (mass_mono s).trans (a _)

lemma InsertData.keeps (D : InsertData h r k z A) (hh : 2≤h) : Keeps D.R A D.grow := by
  have hg : (h:ℤ) ≤ (h:ℤ)*h := by nlinarith
  have xr : 2*(D.R:ℤ) < D.x := by unfold x Row.base; nlinarith
  have fy : 1 ≤ Row.factor h := by unfold Row.factor;omega
  have xy : D.x ≤ D.y := by
    unfold y
    simpa only [one_mul] using mul_le_mul_of_nonneg_right fy (show 0 ≤ D.x by omega)
  refine ⟨D.sub,?_⟩
  intro v hv sm
  rw [abs_le] at sm
  rcases hv with a|e
  · exact a
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
  rcases e with rfl|rfl|rfl
  · omega
  · omega
  have u : z + (- (r:ℤ) + k*Row.factor h)*D.x = D.m + 0*D.x := by rw [m,y];ring
  have l := D.low
  have t := D.high
  have e := (Row.read_digit u (by omega) (by omega)).2
  have ord := D.order
  have j : -(r:ℤ) + k*Row.factor h = 0 + 0*Row.factor h := by simpa using e
  have f := Row.read_digit j (by unfold Row.factor;omega) (by unfold Row.factor;omega)
  omega

lemma Capped.new_data (cap : Capped p U A) (rise : Rising U) (hh : 2≤h)
    (hf : A.Finite) (ff : Allowed f) (ord : h=r+1+k) (z : ℤ) (P : ℕ) :
    ∃ D : InsertData h r k z A, Limited {t | f t=0} D.R ∧ Keeps P A D.grow ∧
      Capped p U D.grow := by
  obtain ⟨K,large⟩ := rise (hf.toFinset.card+3)
  obtain ⟨R,e⟩ := finite_limited hf
  obtain ⟨L,u⟩ := ff
  let Q := R+L+P+K+z.natAbs
  let D : InsertData h r k z A := ⟨Q,ord,e.mono (by unfold Q;omega),
    by unfold Q;omega,by unfold Q;omega⟩
  have kp : Keeps Q A D.grow := D.keeps hh
  refine ⟨D,u.mono (show L ≤ Q by unfold Q;omega),kp.weaken (by unfold Q;omega),?_⟩
  intro N
  by_cases b : N≤Q
  · rw [kp.eq b]
    exact cap N
  have sub : D.grow ⊆ insert D.x (insert D.y (insert D.m A)) := by
    intro x hx
    rcases hx with a|a
    · exact .inr (.inr (.inr a))
    rcases a with a|a
    · exact .inl a
    rcases a with a|a
    · exact .inr (.inl a)
    exact .inr (.inr (.inl a))
  refine (mass_mono sub).trans (le_trans ?_ (large N (by unfold Q at b;omega)))
  exact (mass_add _).trans (Nat.add_le_add_right ((mass_add _).trans
    (Nat.add_le_add_right ((mass_add _).trans (Nat.add_le_add_right (mass_le hf) _)) _)) _)

end SignedBases
end



noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {h j k c d P : ℕ} {p : Bool} {z : ℤ} {U : ℕ → ℕ}
  {A B : Set ℤ} {f : ℤ → ℕ∞}

lemma Capped.fill (cap : Capped p U A) (v : Valid h f A) (rise : Rising U) (hh : 2≤h)
    (ff : Allowed f) (P : ℕ) {n : ℕ} (need : n ≤ f z) :
    ∃ B, Keeps P A B ∧ Capped p U B ∧ Valid h f B ∧ (n:ℕ∞) ≤ (reps B h z).encard := by
  induction n with
  | zero => exact ⟨A,Keeps.refl _ _,cap,v,by simp⟩
  | succ n ih =>
    rw [Nat.cast_succ] at need ⊢
    obtain ⟨B,s,b,w,l⟩ := ih (le_trans le_self_add need)
    by_cases met : (n:ℕ∞)+1 ≤ (reps B h z).encard
    · exact ⟨B,s,b,w,met⟩
    have free := lt_of_not_ge met |>.trans_le need
    obtain ⟨D,hs,r,t⟩ := b.new_data (r:=h-1) (k:=0) rise hh w.finite ff (by omega) z P
    exact ⟨D.grow,s.trans r,t,D.pure_valid hh w hs free,(add_le_add_left l 1).trans (D.more hh)⟩

lemma InsertData.positive {r : ℕ} (D : InsertData h r k z A) (kp : 0<k)
    (u : ℤ) (hu : u ∈ D.grow) (na : u ∉ A) : 0<u := by
  have ord := D.order
  have fg : (r:ℤ)+1 ≤ Row.factor h := by unfold Row.factor; nlinarith
  have xg : (D.R:ℤ) < D.x := by unfold x Row.base; nlinarith
  have xp : 0 < D.x := by omega
  have g : ((r:ℤ)+1)*D.x ≤ D.y := mul_le_mul_of_nonneg_right fg xp.le
  have yp : 0<D.y := (mul_pos (by positivity : (0:ℤ)<r+1) xp).trans_le g
  have yl := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega) yp.le
  have zlow := D.low
  have a := hu.resolve_left na
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at a
  rcases a with rfl|rfl|rfl
  · exact xp
  · exact yp
  unfold m
  linarith

lemma Capped.cover (cap : Capped p U A) (v : Valid h f A) (rise : Rising U) (hh : 2≤h)
    (ff : Allowed f) (P : ℕ) (ne : A.Nonempty) (jp : 0<j) (kp : 0<k) (e : j+k=h)
    (z : ℤ) : ∃ B, Keeps P A B ∧ Capped p U B ∧ Valid h f B ∧ Covers B j k z ∧
      (∀ x ∈ B, x ∉ A → 0 < x) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
  by_cases met : Covers A (r+1) k z
  · exact ⟨A,Keeps.refl _ _,cap,v,met,fun _ a q => (q a).elim⟩
  obtain ⟨D,g,s,t⟩ := cap.new_data rise hh v.finite ff e.symm z P
  exact ⟨D.grow,s,t,D.mixed_step hh ne v g kp met,⟨_,D.expr⟩,D.positive kp⟩

/-- A full block fits, or a partial block already reaches the cap exactly.
Earlier radii are unchanged because all the offered elements lie far away. -/
lemma Capped.select (cap : Capped p U A) (S : Finset ℤ)
    (far : ∀ x ∈ S, (P:ℤ) < |x|) :
    ∃ T ⊆ S, Capped p U (A ∪ ↑T) ∧
      (T=S ∨ ∃ N : ℕ, P<N ∧ U N ≤ mass p (A ∪ ↑T) N) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,by simpa using cap,Or.inl rfl⟩
  | @insert x S nx ih =>
    have si := subset_insert x S
    obtain ⟨T,t,u,w⟩ := ih (fun _ hy => far _ (si hy))
    rcases w with rfl | hit
    · by_cases b : Capped p U (A ∪ ↑(insert x T : Finset ℤ))
      · exact ⟨_,Subset.rfl,b,.inl rfl⟩
      refine ⟨T,si,u,.inr ?_⟩
      simp only [coe_insert,Set.union_insert] at b
      unfold Capped at b
      push Not at b
      obtain ⟨N,r⟩ := b
      have f := far x (mem_insert_self _ _)
      have bound := u N
      have m := mass_add (p:=p) (A:=A ∪ ↑T) (N:=N) x
      refine ⟨N,?_,by omega⟩
      by_contra! e
      have eq : Keeps P (A ∪ ↑T) (insert x (A ∪ ↑T)) :=
        ⟨Set.subset_insert _ _, fun y hy sm => hy.resolve_left (by rintro rfl; omega)⟩
      rw [eq.eq e] at r
      omega
    exact ⟨T,t.trans si,u,.inr hit⟩

def Peak (p : Bool) (h c d : ℕ) (U : ℕ → ℕ) (A : Set ℤ) (E L : ℕ) : Prop :=
  ∃ N : ℕ, L≤N ∧ (U N ≤ mass p A N ∨ E*d*N ≤ (E*c+1)*(mass p A N)^h)

lemma Peak.mono {E L : ℕ} (a : Peak p h c d U A E L) (s : A ⊆ B) :
    Peak p h c d U B E L := by
  obtain ⟨N,l,e⟩ := a
  exact ⟨N,l,e.imp (fun y => y.trans (mass_mono s))
    (fun y => y.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mass_mono s) _)))⟩

lemma mass_lb {S : Finset ℤ} {N : ℕ} (loc : S ⊆ lens p N) (e : (↑S : Set ℤ) ⊆ A) :
    S.card ≤ mass p A N := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨loc hx,e hx⟩

lemma Capped.peak (cap : Capped p U A) (v : Valid h f A) (hh : 2≤h)
    (ff : Allowed f) (s : Supply h c d p) (P E L : ℕ) :
    ∃ B, Keeps P A B ∧ Capped p U B ∧ Valid h f B ∧ Peak p h c d U B E L ∧
      (p=true → ∀ x ∈ B, x ∉ A → 0 < x) := by
  obtain ⟨r,t⟩ := finite_limited v.finite
  obtain ⟨m,w⟩ := ff
  let R := r+m+P+L
  obtain ⟨N,n,S,_,g,loc,e⟩ := s (2*h*R) E L
  have far (x) (hx : x ∈ S) : (R:ℤ) < |x| := by
    have a : R ≤ 2*h*R := Nat.le_mul_of_pos_left _ (by omega)
    have b := g.outside (by omega) x hx
    omega
  obtain ⟨T,u,b,y⟩ := cap.select S far
  have gap : Gap h (2*h*R) T := fun _ _ a b => g (a.mono u) (b.mono u)
  have aR : Limited A R := t.mono (by unfold R;omega)
  have zR : Limited {x | f x=0} R := w.mono (by unfold R;omega)
  have fixed : Keeps P A (A ∪ ↑T) := by
    refine ⟨Set.subset_union_left,?_⟩
    intro x hx l
    exact hx.resolve_right fun q => by have := far x (u q);unfold R at this;omega
  refine ⟨_,fixed,b,v.attach (by omega) T.finite_toSet aR zR gap,?_,?_⟩
  swap
  · intro eq x hx na
    exact (mem_lens.mp (loc (u (hx.resolve_left na)))).2.2 eq
  rcases y with rfl|⟨k,rk,hit⟩
  · have ge : T.card ≤ mass p (A ∪ ↑T) N :=
      mass_lb loc Set.subset_union_right
    exact ⟨N,n,.inr (e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ge _)))⟩
  · exact ⟨k,by unfold R at rk;omega,.inl hit⟩

end SignedBases
end

noncomputable section
namespace SignedBases
open Finset
open scoped Classical

abbrev Request := (ℤ × ℕ) ⊕ (ℤ × ℕ × ℕ) ⊕ (ℕ × ℕ)

def Meets (h c d : ℕ) (p : Bool) (f : ℤ → ℕ∞) (U : ℕ → ℕ) (A : Set ℤ) : Request → Prop
  | .inl (z,n) => p=false ∧ (n:ℕ∞) ≤ f z → (n:ℕ∞) ≤ (reps A h z).encard
  | .inr (.inl (z,j,k)) => 0<j ∧ 0<k ∧ j+k=h → Covers A j k z
  | .inr (.inr (E,L)) => Peak p h c d U A E L

variable {h c d P : ℕ} {p : Bool} {U : ℕ → ℕ} {A B : Set ℤ} {f : ℤ → ℕ∞}

lemma Meets.mono {i : Request} (e : Meets h c d p f U A i) (s : A ⊆ B) :
    Meets h c d p f U B i := by
  rcases i with ⟨z,n⟩|⟨z,j,k⟩|⟨E,L⟩
  · exact fun u => (e u).trans (Set.encard_mono (reps_mono s))
  · exact fun w => (e w).mono s
  · exact Peak.mono e s

def OneSide (p : Bool) (A : Set ℤ) : Prop := p=true → ∀ x ∈ A, 0<x

lemma OneSide.push (side : OneSide p A) (new : p=true → ∀ x ∈ B, x ∉ A → 0<x) :
    OneSide p B := by
  intro ep x hx
  by_cases a : x ∈ A
  · exact side ep x a
  exact new ep x hx a

lemma Capped.next (cap : Capped p U A) (v : Valid h f A) (ne : A.Nonempty)
    (side : OneSide p A) (rise : Rising U) (hh : 2≤h) (ff : Allowed f)
    (s : Supply h c d p) (P : ℕ) (g : Request) :
    ∃ B, Keeps P A B ∧ Capped p U B ∧ Valid h f B ∧ OneSide p B ∧ Meets h c d p f U B g := by
  rcases g with ⟨z,n⟩|⟨z,j,k⟩|⟨E,L⟩
  · by_cases e : p=false ∧ (n:ℕ∞) ≤ f z
    · obtain ⟨B,t,b,w,l⟩ := cap.fill v rise hh ff P e.2
      exact ⟨B,t,b,w,by simp [OneSide,e.1],fun _ => l⟩
    · exact ⟨A,Keeps.refl _ _,cap,v,side,fun q => (e q).elim⟩
  · by_cases e : 0<j ∧ 0<k ∧ j+k=h
    · obtain ⟨B,t,b,w,l,y⟩ := cap.cover v rise hh ff P ne e.1 e.2.1 e.2.2 z
      exact ⟨B,t,b,w,side.push (fun _ => y),fun _ => l⟩
    · exact ⟨A,Keeps.refl _ _,cap,v,side,fun q => (e q).elim⟩
  · obtain ⟨B,t,b,w,l,y⟩ := cap.peak v hh ff s P E L
    exact ⟨B,t,b,w,side.push y,l⟩

lemma Capped.begin_chain (cap : Capped p U A) (v : Valid h f A)
    (side : OneSide p A) (rise : Rising U) (hh : 2≤h) (ff : Allowed f)
    (s : Supply h c d p) (dp : 0<d) (P : ℕ) :
    ∃ X, Keeps P A X ∧ Capped p U X ∧ Valid h f X ∧ OneSide p X ∧ X.Nonempty := by
  obtain ⟨K,k⟩ := rise 1
  obtain ⟨B,t,b,w,⟨N,n,u⟩,y⟩ := cap.peak v hh ff s P 1 (K+1)
  refine ⟨B,t,b,w,side.push y,?_⟩
  have a : 0 < mass p B N := by
    rcases u with l|l
    · exact (k N (by omega)).trans l
    by_contra! g
    have zero : mass p B N = 0 := by omega
    have pn : 0 < N := by omega
    have c : 0 < 1*d*N := by positivity
    rw [zero,zero_pow (by omega : h ≠ 0),mul_zero] at l
    omega
  obtain ⟨x,hx⟩ := card_pos.mp a
  exact ⟨x,(mem_filter.mp hx).2⟩

def barrier (h n : ℕ) (A : Set ℤ) : ℕ := n + n*A.ncard^h

lemma Capped.chain (cap : Capped p U A) (v : Valid h f A) (rise : Rising U) (hh : 2≤h)
    (ff : Allowed f) (s : Supply h c d p) (dp : 0<d) (side : OneSide p A) (P : ℕ) :
    ∃ F : ℕ → Set ℤ, Keeps P A (F 0) ∧ Monotone F ∧ (∀ n, Valid h f (F n)) ∧
      (∀ n, OneSide p (F n)) ∧ (∀ n, Capped p U (F n)) ∧ (∀ n, Keeps (P+barrier h n (F n)) (F n) (F (n+1))) ∧
      ∀ g : Request, ∃ n, Meets h c d p f U (F n) g := by
  obtain ⟨X,ax,bx,vx,px,ne⟩ := cap.begin_chain v side rise hh ff s dp P
  obtain ⟨g,sur⟩ := exists_surjective_nat Request
  let Stage := {Y : Set ℤ // Capped p U Y ∧ Valid h f Y ∧ OneSide p Y ∧ Y.Nonempty}
  let initial : Stage := ⟨X,bx,vx,px,ne⟩
  have pick (n : ℕ) (t : Stage) : ∃ u : Stage,
      Keeps (P+barrier h n t.val) t.val u.val ∧ Meets h c d p f U u.val (g n) := by
    obtain ⟨Y,e,a,b,y,w⟩ := t.property.1.next t.property.2.1 t.property.2.2.2 t.property.2.2.1
      rise hh ff s (P+barrier h n t.val) (g n)
    exact ⟨⟨Y,a,b,y,t.property.2.2.2.mono e.sub⟩,e,w⟩
  choose step info using pick
  let stages : ℕ → Stage := Nat.rec initial step
  let F : ℕ → Set ℤ := fun n => (stages n).val
  refine ⟨F,ax,monotone_nat_of_le_succ (fun n => (info n (stages n)).1.sub),
    fun n => (stages n).property.2.1,fun n => (stages n).property.2.2.1,
    fun n => (stages n).property.1,
    fun n => (info n (stages n)).1,?_⟩
  intro i
  obtain ⟨n,rfl⟩ := sur i
  exact ⟨n+1,(info n (stages n)).2⟩

lemma lock_union {F : ℕ → Set ℤ} (mon : Monotone F) (v : ∀ n, Valid h f (F n))
    (keep : ∀ n, Keeps (P+barrier h n (F n)) (F n) (F (n+1))) (i : ℕ) :
    Keeps (P+barrier h i (F i)) (F i) (⋃ n,F n) := by
  let R := P+barrier h i (F i)
  have fixed (j : ℕ) (ij : i ≤ j) : Keeps R (F i) (F j) := by
    induction j,ij using Nat.le_induction with
    | base => exact Keeps.refl _ _
    | succ j e ih =>
      apply ih.trans
      apply (keep j).weaken
      have z := Set.ncard_le_ncard (mon e) (v j).finite
      unfold R barrier
      exact Nat.add_le_add_left (Nat.add_le_add e (Nat.mul_le_mul e (Nat.pow_le_pow_left z _))) _
  refine ⟨Set.subset_iUnion F i,?_⟩
  intro x hx l
  obtain ⟨j,m⟩ := Set.mem_iUnion.mp hx
  exact (fixed (max i j) (le_max_left _ _)).fixed x (mon (le_max_right _ _) m) l

def Valleys (p : Bool) (h : ℕ) (A : Set ℤ) : Prop :=
  ∀ k L : ℕ, ∃ N : ℕ, L ≤ N ∧ k*(mass p A N)^h ≤ N

/-- Arbitrary upper caps, a sequence of low counts, and either contact
with the cap or the full block density at arbitrarily large radii. -/
theorem controlled (hh : 2≤h) (ff : {z | f z = 0}.Finite)
    (s : Supply h c d p) (dp : 0<d) (rise : Rising U) (v : Valid h f A) (side : OneSide p A)
    (cap : Capped p U A) (P : ℕ) :
    ∃ B, Keeps P A B ∧ OneSide p B ∧ (∀ z, (reps B h z).encard ≤ f z) ∧
      (p=false → ∀ z, (reps B h z).encard = f z) ∧ Bh (h-1) B ∧
      AllSplits B h ∧ Mixed B h ∧ Capped p U B ∧ Valleys p h B ∧
      ∀ E L, Peak p h c d U B E L := by
  obtain ⟨F,t,m,u,q,b,l,r⟩ := cap.chain v rise hh (finite_limited ff) s dp side P
  let B := ⋃ i, F i
  have met (g : Request) : Meets h c d p f U B g := by
    obtain ⟨n,e⟩ := r g
    exact e.mono (Set.subset_iUnion F n)
  have kept (i : ℕ) : Keeps (P+barrier h i (F i)) (F i) B := lock_union m u l i
  refine ⟨B,t.trans ((kept 0).weaken (by omega)),?_,fun _ => upper_union m u,?_,
    short_union m u,?_,mixed_union m u,?_,?_,?_⟩
  · intro eq x hx
    obtain ⟨i,t⟩ := Set.mem_iUnion.mp hx
    exact q i eq x t
  · intro ep z
    exact le_antisymm (upper_union m u)
      (ENat.forall_natCast_le_iff_le.mp fun n dn => met (.inl (z,n)) ⟨ep,dn⟩)
  · intro j k q k' e z
    exact met (.inr (.inl (z,j,k))) ⟨q,k',e⟩
  · intro N
    rw [(kept N).eq (show N ≤ P+barrier h N (F N) by unfold barrier;omega)]
    exact b N N
  · intro k L
    let i := k+L
    let Q := P+barrier h i (F i)
    refine ⟨Q,by unfold Q barrier i;omega,?_⟩
    rw [(kept i).eq (show Q ≤ P+barrier h i (F i) from le_rfl)]
    have ub : mass p (F i) Q ≤ (F i).ncard := by
      rw [Set.ncard_eq_toFinset_card _ (u i).finite]
      exact mass_le (u i).finite
    exact (Nat.mul_le_mul (show k ≤ i by unfold i; omega) (Nat.pow_le_pow_left ub h)).trans
      (by unfold Q barrier;omega)
  · exact fun E L => met (.inr (.inr (E,L)))

end SignedBases
end


noncomputable section
namespace SignedBases
open Finset
open scoped Classical

/-! The exact upper and lower limits. -/

open Filter

def scale (h N : ℕ) : ℝ := (N:ℝ) ^ ((h:ℝ)⁻¹)

def ratio (p : Bool) (h : ℕ) (A : Set ℤ) (N : ℕ) : ℝ := (mass p A N:ℝ) / scale h N

def budget (h m : ℕ) (r : ℝ) (N : ℕ) := m + ⌈r*scale h N⌉₊

variable {h c d E m N : ℕ} {p : Bool} {A : Set ℤ} {r b : ℝ}

lemma scale_nonneg (h N : ℕ) : 0 ≤ scale h N := Real.rpow_nonneg (by positivity) _

lemma scale_pos (h : ℕ) (hn : 0<N) : 0 < scale h N := Real.rpow_pos_of_pos (by positivity) _

lemma ratio_nonneg (p : Bool) (h : ℕ) (A : Set ℤ) (N : ℕ) : 0 ≤ ratio p h A N :=
  div_nonneg (Nat.cast_nonneg _) (scale_nonneg _ _)

lemma scale_pow (hh : 0<h) (N : ℕ) : (scale h N)^h = N :=
  Real.rpow_inv_natCast_pow (by positivity) hh.ne'

lemma scale_big (hh : 0<h) (x : ℝ) : ∃ K : ℕ, ∀ N ≥ K, x < scale h N := by
  obtain ⟨K,q⟩ := exists_nat_gt (x^h)
  refine ⟨K,fun N n => lt_of_pow_lt_pow_left₀ h (scale_nonneg _ _) ?_⟩
  rw [scale_pow hh]
  exact q.trans_le (Nat.cast_le.mpr n)

lemma budget_lo (h m N : ℕ) (r : ℝ) : r*scale h N ≤ budget h m r N := by
  unfold budget
  rw [Nat.cast_add]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

lemma budget_rises (hh : 0<h) (m : ℕ) (hr : 0<r) : Rising (budget h m r) := by
  intro n
  obtain ⟨K,k⟩ := scale_big hh ((n:ℝ)/r)
  refine ⟨K,fun N t => Nat.cast_le (α:=ℝ) |>.mp ?_⟩
  exact ((div_lt_iff₀' hr).mp (k N t)).le.trans (budget_lo _ _ _ _)

lemma Capped.eventual (cap : Capped p (budget h m r) A) (hh : 0<h) (hr : 0<r)
    (b : ℝ) (rb : r<b) : ∀ᶠ N in atTop, ratio p h A N ≤ b := by
  obtain ⟨K,k⟩ := scale_big hh (((m:ℝ)+1)/(b-r))
  refine eventually_atTop.mpr ⟨K+1,?_⟩
  intro N n
  apply (div_le_iff₀ (scale_pos h (show 0<N by omega))).mpr
  have l := (div_lt_iff₀' (sub_pos.mpr rb)).mp (k N (by omega))
  have a := Nat.ceil_lt_add_one (mul_nonneg hr.le (scale_nonneg h N))
  have d : (mass p A N:ℝ) ≤ budget h m r N := Nat.cast_le.mpr (cap N)
  unfold budget at d
  rw [Nat.cast_add] at d
  linarith

lemma block_margin (hh : 0<h) (cp : 0<c)
    (cost : (c:ℝ)*r^h ≤ d) (bb : 0≤b) (br : b<r) :
    ∃ E : ℕ, ((E:ℝ)*c+1)*b^h < E*d := by
  have v := pow_lt_pow_left₀ br bb hh.ne'
  have pos : 0 < (d:ℝ)-c*b^h := by
    have := mul_lt_mul_of_pos_left v (show (0:ℝ)<c by positivity)
    linarith
  obtain ⟨E,g⟩ := exists_nat_gt (b^h/((d:ℝ)-c*b^h))
  exact ⟨E,by linarith [(div_lt_iff₀ pos).mp g]⟩

lemma Peak.large (hh : 0<h) (br : b<r)
    (margin : ((E:ℝ)*c+1)*b^h < E*d)
    (L : ℕ) (peak : Peak p h c d (budget h m r) A E (L+1)) :
    ∃ N ≥ L, b ≤ ratio p h A N := by
  obtain ⟨N,n,e⟩ := peak
  have pos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have s := scale_pos h (show 0<N by omega)
  refine ⟨N,by omega,(le_div_iff₀ s).mpr ?_⟩
  rcases e with e|e
  · exact (mul_le_mul_of_nonneg_right br.le s.le).trans
      ((budget_lo h m N r).trans (Nat.cast_le.mpr e))
  have le : (E:ℝ)*d*N ≤ (E*c+1:ℝ)*(mass p A N:ℝ)^h := by exact_mod_cast e
  have g : ((E:ℝ)*c+1)*(b*scale h N)^h < (E*c+1:ℝ)*(mass p A N:ℝ)^h := by
    rw [mul_pow,scale_pow hh,← mul_assoc]
    exact (mul_lt_mul_of_pos_right margin pos).trans_le le
  exact (lt_of_pow_lt_pow_left₀ h (Nat.cast_nonneg _)
    (lt_of_mul_lt_mul_left g (by positivity))).le

end SignedBases
end


noncomputable section
namespace SignedBases
open Finset
open scoped Classical

open Filter

variable {h c d m : ℕ} {p : Bool} {A : Set ℤ} {r b : ℝ} {f : ℤ → ℕ∞}

lemma Valleys.low (v : Valleys p h A) (hh : 0<h) (u : 0<b) :
    ∃ᶠ N in atTop, ratio p h A N ≤ b := by
  obtain ⟨k,l⟩ := exists_nat_gt (1 / b^h)
  have kp : (0:ℝ)<k := lt_trans (by positivity) l
  have big := (div_lt_iff₀ (pow_pos u _)).mp l
  refine frequently_atTop.mpr fun L => ?_
  obtain ⟨N,g,a⟩ := v k (L+1)
  have e : (k:ℝ)*(mass p A N:ℝ)^h ≤ N := by exact_mod_cast a
  have np : 0<N := by omega
  have n : (0:ℝ)<N := by exact_mod_cast np
  have lt : (k:ℝ)*(mass p A N:ℝ)^h < k*(b*scale h N)^h := by
    rw [mul_pow,scale_pow hh,← mul_assoc]
    apply e.trans_lt
    simpa only [one_mul] using mul_lt_mul_of_pos_right big n
  have s := scale_pos h np
  exact ⟨N,by omega,(div_le_iff₀ s).mpr
    (lt_of_pow_lt_pow_left₀ h (by positivity) (lt_of_mul_lt_mul_left lt kp.le)).le⟩

lemma limits (hh : 0<h) (cp : 0<c) (hr : 0<r) (cost : (c:ℝ)*r^h ≤ d)
    (cap : Capped p (budget h m r) A) (v : Valleys p h A)
    (hit : ∀ E L, Peak p h c d (budget h m r) A E L) :
    limsup (ratio p h A) atTop = r ∧ liminf (ratio p h A) atTop = 0 := by
  have ub : IsBoundedUnder (· ≤ ·) atTop (ratio p h A) :=
    ⟨r+1,cap.eventual hh hr (r+1) (by linarith)⟩
  have lb : IsBoundedUnder (· ≥ ·) atTop (ratio p h A) :=
    ⟨0,show ∀ᶠ N in atTop, 0 ≤ ratio p h A N from Eventually.of_forall (ratio_nonneg p h A)⟩
  have a := lb.isCoboundedUnder_le
  have b := ub.isCoboundedUnder_ge
  refine ⟨le_antisymm ((limsup_le_iff' a ub).mpr (cap.eventual hh hr)) ?_,
    le_antisymm ((liminf_le_iff' b lb).mpr fun _ hb => v.low hh hb)
      (le_liminf_of_le b (Eventually.of_forall (ratio_nonneg _ _ _)))⟩
  apply (le_limsup_iff' a ub).mpr
  intro x xr
  have e : max 0 x < r := max_lt hr xr
  obtain ⟨E,g⟩ := block_margin hh cp cost (le_max_left _ _) e
  apply frequently_atTop.mpr
  intro L
  obtain ⟨N,t,l⟩ := Peak.large hh e g L (hit E (L+1))
  exact ⟨N,t,(le_max_right _ _).trans l⟩

/-- Exact upper limits for a fixed type of interval. Every preassigned
finite compatible beginning is preserved inside any prescribed radius. -/
theorem calibrated (hh : 2≤h) (ff : {z | f z = 0}.Finite)
    (s : Supply h c d p) (cp : 0<c) (hr : 0<r) (cost : (c:ℝ)*r^h ≤ d)
    (v : Valid h f A) (side : OneSide p A) (P : ℕ) :
    ∃ B, Keeps P A B ∧ OneSide p B ∧ (∀ z, (reps B h z).encard ≤ f z) ∧
      (p=false → ∀ z, (reps B h z).encard = f z) ∧ Bh (h-1) B ∧
      AllSplits B h ∧ Mixed B h ∧
      limsup (ratio p h B) atTop = r ∧ liminf (ratio p h B) atTop = 0 := by
  let m := v.finite.toFinset.card
  have cap : Capped p (budget h m r) A :=
    fun _ => (mass_le v.finite).trans (Nat.le_add_right _ _)
  have dp : 0 < d := by
    have l : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) cost
    exact_mod_cast l
  obtain ⟨B,t,u,l,e,j,a,b,w,k,g⟩ :=
    controlled hh ff s dp (budget_rises (by omega) m hr) v side cap P
  exact ⟨B,t,u,l,e,j,a,b,limits (by omega) cp hr cost w k g⟩

lemma supply_symmetric (hh : 2≤h) {a b : ℕ} (ap : 0<a) (bp : 0<b)
    (e : a+b=h) (co : Nat.Coprime a b) :
    Supply h (if h=2 then 1 else wheel a b) (if h=2 then 1 else 2) false := by
  by_cases l : h=2
  · rw [l]
    exact two_supply false
  simp only [if_neg l]
  obtain ⟨W⟩ := wheel_exists ap bp co
  rw [← e] at hh l ⊢
  exact high_supply (by omega) W false

/-- The limits are taken over integer radii. Here the coefficient c is
one for h=2, and a²+ab+b² for h=a+b at higher orders. -/
theorem spectrum (hh : 2≤h) (ff : {z | f z = 0}.Finite)
    {a b : ℕ} (ap : 0<a) (bp : 0<b) (e : a+b=h) (co : Nat.Coprime a b)
    (hr : 0<r) (cost : if h=2 then r ≤ 1 else (wheel a b:ℝ)*r^h ≤ 2)
    (v : Valid h f A) (P : ℕ) :
    ∃ B, Keeps P A B ∧ (∀ z, (reps B h z).encard = f z) ∧ Bh (h-1) B ∧
      AllSplits B h ∧ Mixed B h ∧
      limsup (fun N : ℕ => (symCount B N:ℝ) / (N:ℝ)^((h:ℝ)⁻¹)) atTop = r ∧
      liminf (fun N : ℕ => (symCount B N:ℝ) / (N:ℝ)^((h:ℝ)⁻¹)) atTop = 0 := by
  have cp : 0 < (if h=2 then 1 else wheel a b) := by
    split_ifs <;> first | exact wheel_pos ap | decide
  have val : ((if h=2 then 1 else wheel a b : ℕ):ℝ)*r^h ≤ ((if h=2 then 1 else 2:ℕ):ℝ) := by
    by_cases l : h=2
    · rw [l] at cost ⊢
      simp at cost ⊢
      rw [abs_of_pos hr]
      exact cost
    simpa [l] using cost
  obtain ⟨B,t,_,_,x,j,y,z,l⟩ := calibrated hh ff (supply_symmetric hh ap bp e co)
    cp hr val v (by simp [OneSide]) P
  exact ⟨B,t,x rfl,j,y,z,l⟩

end SignedBases
end




noncomputable section
namespace SignedBases
open Finset
open scoped Classical

open Filter

variable {h : ℕ} {A B : Set ℤ} {r : ℝ}

/-- Maximality among subsets of the entire group of integers. -/
def MaximalBh (m : ℕ) (A : Set ℤ) : Prop :=
  Bh m A ∧ ∀ B : Set ℤ, A ⊆ B → Bh m B → B ⊆ A

lemma AllSplits.nonempty (s : AllSplits A h) (hh : 2≤h) : A.Nonempty := by
  obtain ⟨⟨u,v⟩,e⟩ := s (j:=1) (k:=h-1) (by omega) (by omega) (by omega) 0
  have l : u.card=1 := e.pc
  obtain ⟨z,rfl⟩ := Multiset.card_eq_one.mp l
  exact ⟨z,e.pos z (by simp)⟩

lemma AllSplits.infinite (s : AllSplits A h) (hh : 2≤h) : A.Infinite := by
  intro fin
  obtain ⟨R,g⟩ := finite_limited fin
  obtain ⟨⟨u,v⟩,p,q,m,n,e⟩ := s (j:=1) (k:=h-1) (by omega) (by omega) (by omega)
    ((h:ℤ)*R+1)
  dsimp at *
  have a := p.size g
  have b := q.size g
  have t : (u.card:ℤ)+v.card=h := by exact_mod_cast (show u.card+v.card=h by omega)
  linarith [congrArg (fun i : ℤ => i*R) t]

/-- The central split obstructs adjoining any outsider, even at a smaller order. -/
theorem AllSplits.maximal (s : AllSplits A h) (hh : 2≤h) (bh : Bh h A)
    {m : ℕ} (lo : h/2+1 ≤ m) (hi : m ≤ h) : MaximalBh m A := by
  refine ⟨fun _ _ p q e l => bh p q e (l.trans hi),?_⟩
  intro B ab bm x bx
  let k := h/2
  by_cases e : h = k+k
  · obtain ⟨a,ha⟩ := s.nonempty hh
    obtain ⟨⟨u,v⟩,p,q,uc,vc,z⟩ := s (j:=k) (k:=k) (by omega) (by omega) e.symm (x-a)
    dsimp at p q uc vc z
    have a1 : Uses A (a ::ₘ u) := uses_cons.mpr ⟨ha,p⟩
    have eq : x ::ₘ v = a ::ₘ u := by
      apply bm (uses_cons.mpr ⟨bx,q.mono ab⟩) (a1.mono ab)
      · simp [uc,vc]
      · rw [Multiset.card_cons,vc]; exact lo
      · rw [Multiset.sum_cons,Multiset.sum_cons]
        omega
    exact a1 x (by rw [←eq];simp)
  · have d : k+1+k=h := by unfold k at *;omega
    obtain ⟨⟨u,v⟩,p,q,uc,vc,z⟩ := s (j:=k+1) (k:=k) (by omega) (by unfold k;omega) d x
    dsimp at p q uc vc z
    have eq : x ::ₘ v = u := by
      apply bm (uses_cons.mpr ⟨bx,q.mono ab⟩) (p.mono ab)
      · simp [uc,vc]
      · rw [Multiset.card_cons,vc]; exact lo
      · rw [Multiset.sum_cons]
        omega
    exact p x (by rw [←eq];simp)

lemma Bh.of_le (s : Bh (h-1) A) (e : ∀ z, (reps A h z).encard ≤ 1) : Bh h A := by
  intro u v p q t l r
  by_cases m : u.card=h
  · exact Set.encard_le_one_iff.mp (e u.sum) u v ⟨p,m,rfl⟩ ⟨q,t.symm.trans m,r.symm⟩
  exact s p q t (by omega) r

lemma supply_positive (hh : 2≤h) {a b : ℕ} (ap : 0<a) (bp : 0<b)
    (e : a+b=h) (co : Nat.Coprime a b) :
    Supply h (if h=2 then 2 else wheel a b) 1 true := by
  by_cases l : h=2
  · rw [l]
    exact two_supply true
  simp only [if_neg l]
  obtain ⟨W⟩ := wheel_exists ap bp co
  rw [← e] at hh l ⊢
  exact high_supply (by omega) W true

/-- The positive sequence has all the signed representations and is
maximal over the integers for every order from floor(h/2)+1 to h. -/
theorem positive_spectrum (hh : 2≤h) (fin : A.Finite) (pos : ∀ x ∈ A, 0<x) (bh : Bh h A)
    {a b : ℕ} (ap : 0<a) (bp : 0<b) (e : a+b=h) (co : Nat.Coprime a b)
    (hr : 0<r) (cost : ((if h=2 then 2 else wheel a b:ℕ):ℝ)*r^h ≤ 1) (P : ℕ) :
    ∃ B, Keeps P A B ∧ (∀ x ∈ B, 0 < x) ∧ B.Infinite ∧ Bh h B ∧ UniqueSigns B h ∧
      (∀ m, h/2+1 ≤ m → m ≤ h → MaximalBh m B) ∧
      limsup (fun N : ℕ => (positiveCount B N:ℝ) / (N:ℝ)^((h:ℝ)⁻¹)) atTop = r ∧
      liminf (fun N : ℕ => (positiveCount B N:ℝ) / (N:ℝ)^((h:ℝ)⁻¹)) atTop = 0 := by
  have cp : 0 < (if h=2 then 2 else wheel a b) := by
    split_ifs <;> first | exact wheel_pos ap | decide
  have ff : {z : ℤ | (1:ℕ∞) = 0}.Finite := by simp
  obtain ⟨B,t,g,u,_,j,y,_,l⟩ := calibrated (f:=fun _ => 1) hh ff
    (supply_positive hh ap bp e co) cp hr (by simpa using cost) (bh.valid fin) (fun _ => pos) P
  have b := Bh.of_le j u
  exact ⟨B,t,g rfl,y.infinite hh,b,fun _ _ q k v z => ⟨y q k v z,b.single v⟩,
    fun _ u v => y.maximal hh b u v,l⟩

end SignedBases
end

noncomputable section
namespace SignedBases
open Finset
open scoped Classical

/-! An obstruction below the critical order. -/

variable {h j k n R : ℕ} {A B : Set ℤ} {x y a : ℤ} {P Q : Bag × Bag}

def signs (A : Set ℤ) (j k : ℕ) : Set ℤ := {z | Covers A j k z}

def segment (t : ℤ) (n : ℕ) := Ico t (t+n)

def hits (A : Set ℤ) (t : ℤ) (n : ℕ) := (segment t n).filter (· ∈ A)

/-- Upper Banach density zero, uniformly in the starting point. -/
def UniformZero (A : Set ℤ) : Prop :=
  ∀ K : ℕ, ∃ L, ∀ n : ℕ, L ≤ n → ∀ t : ℤ, K*(hits A t n).card ≤ n

lemma seg_card (t : ℤ) (n : ℕ) : (segment t n).card = n := by
  rw [segment,Int.card_Ico]
  omega

lemma mem_hits : x ∈ hits A y n ↔ (y ≤ x ∧ x < y+n) ∧ x ∈ A := by
  simp [hits,segment]

lemma sign_choice (A : Set ℤ) (j k : ℕ) :
    ∃ f : ℤ → Bag × Bag, ∀ z ∈ signs A j k, Expression A j k z (f z) := by
  have pick (z : ℤ) : ∃ v : Bag × Bag, z ∈ signs A j k → Expression A j k z v := by
    by_cases e : z ∈ signs A j k
    · obtain ⟨v,w⟩ := (show Covers A j k z from e)
      exact ⟨v,fun _ => w⟩
    · exact ⟨(0,0),fun w => (e w).elim⟩
  choose f ok using pick
  exact ⟨f,ok⟩

lemma Expression.subtract (e : Expression A j k x P) (ha : a ∈ A) :
    Expression A j (k+1) (x-a) (P.1,a ::ₘ P.2) := by
  refine ⟨e.pos,uses_cons.mpr ⟨ha,e.neg⟩,e.pc,?_,?_⟩
  · simp [e.nc]
  · simp only [Multiset.sum_cons]
    have := e.value
    omega

lemma Bh.cancel (bh : Bh h A) (low : j+k<h) (e : Expression A j k x P) (ha : a ∈ A)
    (n : a ∉ P.1) (b : Expression A j (k+1) (x-a) Q) : a ∈ Q.2 := by
  have bh' : Bh (j+(k+1)) A := fun _ _ c d g l => bh c d g (by omega)
  have g : Q.1 + (a ::ₘ P.2) = P.1 + Q.2 := bh'.single rfl b (e.subtract ha)
  have u : a ∈ P.1 + Q.2 := by rw [←g];simp
  exact (Multiset.mem_add.mp u).resolve_left n

lemma bh_transfer (bh : Bh h A) (low : j+k<h)
    (S T : Finset ℤ) (sub : ↑S ⊆ A) (ok : ↑T ⊆ signs A j k)
    (D : Finset ℤ) (loc : ∀ x ∈ T, ∀ a ∈ S, x-a ∈ D) :
    T.card*(S.card-j) ≤ D.card*(k+1) := by
  obtain ⟨f,a⟩ := sign_choice A j k
  obtain ⟨g,b⟩ := sign_choice A j (k+1)
  let V := fun x => S \ (f x).1.toFinset
  let U := fun y => if y ∈ signs A j (k+1) then (g y).2.toFinset else ∅
  let F : (Σ _ : ℤ, ℤ) → (Σ _ : ℤ, ℤ) := fun v => ⟨v.1-v.2,v.2⟩
  have finj : Function.Injective F := by
    rintro ⟨x,u⟩ ⟨y,v⟩ w
    have h1 : x-u=y-v := congrArg Sigma.fst w
    have h2 : u=v := congrArg (fun m : Σ _ : ℤ, ℤ => m.2) w
    rw [h2,sub_left_inj.mp (h2 ▸ h1 : x-v=y-v)]
  have sends : Set.MapsTo F (↑(T.sigma V)) (↑(D.sigma U)) := by
    rintro ⟨x,u⟩ e
    obtain ⟨hx,hu⟩ := mem_sigma.mp e
    obtain ⟨s,w⟩ := mem_sdiff.mp (show u ∈ V x from hu)
    have ax := a x (ok hx)
    have ux : x-u ∈ signs A j (k+1) := ⟨_,ax.subtract (sub s)⟩
    apply mem_sigma.mpr
    refine ⟨loc x hx u s,?_⟩
    change u ∈ U (x-u)
    rw [show U (x-u) = (g (x-u)).2.toFinset by simp [U,ux]]
    exact Multiset.mem_toFinset.mpr (bh.cancel low ax (sub s)
      (fun r => w (Multiset.mem_toFinset.mpr r)) (b _ ux))
  have p := card_le_card_of_injOn F sends finj.injOn
  rw [card_sigma,card_sigma] at p
  calc
    T.card*(S.card-j) = ∑ _x ∈ T, (S.card-j) := by simp
    _ ≤ ∑ x ∈ T, (V x).card := by
      refine sum_le_sum fun x hx => ?_
      have l := (f x).1.toFinset_card_le.trans_eq (a x (ok hx)).pc
      exact (Nat.sub_le_sub_left l _).trans (le_card_sdiff _ _)
    _ ≤ ∑ y ∈ D, (U y).card := p
    _ ≤ ∑ _y ∈ D, (k+1) := by
      refine sum_le_sum fun y _ => ?_
      unfold U
      split
      · next e => exact (g y).2.toFinset_card_le.trans_eq (b y e).nc
      · simp
    _ = _ := by simp

theorem sparse_lower_forms (bh : Bh h A) (inf : A.Infinite) (low : j+k<h) :
    UniformZero (signs A j k) := by
  intro K
  obtain ⟨S,sub,l⟩ := inf.exists_subset_card_eq (j+K*(2*(k+1)))
  obtain ⟨R,e⟩ := finite_limited S.finite_toSet
  refine ⟨2*R,fun n nr t => ?_⟩
  let T := hits (signs A j k) t n
  let D := segment (t-R) (n+2*R)
  have mem : (T : Set ℤ) ⊆ signs A j k := fun _ u => (mem_hits.mp u).2
  have loc (x) (hx : x ∈ T) (a) (ha : a ∈ S) : x-a ∈ D := by
    have b := (mem_hits.mp hx).1
    have z := e a ha
    exact mem_Ico.mpr ⟨by omega,by push_cast;omega⟩
  have r := bh_transfer bh low S T sub mem D loc
  rw [l,Nat.add_sub_cancel_left,show D.card=n+2*R from seg_card _ _] at r
  apply Nat.le_of_mul_le_mul_right _ (show 0<2*(k+1) by positivity)
  calc
    K*T.card*(2*(k+1)) = T.card*(K*(2*(k+1))) := by ring
    _ ≤ _ := r
    _ ≤ (n+n)*(k+1) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end SignedBases
end

noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {A B : Set ℤ} {h j k r : ℕ}

lemma UniformZero.empty : UniformZero ∅ := by
  intro K
  exact ⟨0,fun n _ t => by simp [hits]⟩

lemma UniformZero.mono (a : UniformZero A) (s : B ⊆ A) : UniformZero B := by
  intro K
  obtain ⟨L,l⟩ := a K
  refine ⟨L,fun n e t => le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (l n e t)⟩
  intro x hx
  obtain ⟨m,u⟩ := mem_hits.mp hx
  exact mem_hits.mpr ⟨m,s u⟩

lemma UniformZero.union (a : UniformZero A) (b : UniformZero B) : UniformZero (A ∪ B) := by
  intro K
  obtain ⟨L,l⟩ := a (2*K)
  obtain ⟨M,m⟩ := b (2*K)
  refine ⟨L+M,fun n e t => ?_⟩
  have sub : hits (A ∪ B) t n ⊆ hits A t n ∪ hits B t n := by
    intro x hx
    obtain ⟨v,w⟩ := mem_hits.mp hx
    exact mem_union.mpr (w.imp (fun q => mem_hits.mpr ⟨v,q⟩) (fun q => mem_hits.mpr ⟨v,q⟩))
  have r := Nat.mul_le_mul_left K ((card_le_card sub).trans (card_union_le _ _))
  have la := l n (by omega) t
  have lb := m n (by omega) t
  rw [mul_add] at r
  rw [mul_assoc] at la lb
  omega

lemma UniformZero.finite_union {ι : Type*} (T : Set ι) (fin : T.Finite)
    (g : ι → Set ℤ) (e : ∀ i ∈ T, UniformZero (g i)) : UniformZero (⋃ i ∈ T, g i) := by
  induction T,fin using Set.Finite.induction_on with
  | empty => simpa using UniformZero.empty
  | @insert x U nx fu ih =>
    rw [Set.biUnion_insert]
    exact (e x (Set.mem_insert _ _)).union (ih (fun i hi => e _ (Set.mem_insert_of_mem _ hi)))

lemma UniformZero.affine (a : UniformZero A) (pos : 0 < r) (z : ℤ) :
    UniformZero {x : ℤ | (r:ℤ)*x+z ∈ A} := by
  intro K
  obtain ⟨L,l⟩ := a (r*K)
  refine ⟨L,fun n e t => ?_⟩
  let T := {x : ℤ | (r:ℤ)*x+z ∈ A}
  have s : (hits T t n).card ≤ (hits A (r*t+z) (r*n)).card := by
    apply card_le_card_of_injOn (fun x => (r:ℤ)*x+z)
    · intro x hx
      obtain ⟨⟨v,w⟩,u⟩ := mem_hits.mp hx
      have a := mul_le_mul_of_nonneg_left v (Int.natCast_nonneg r)
      have b := mul_lt_mul_of_pos_left w (show 0 < (r:ℤ) by positivity)
      rw [mul_add] at b
      exact mem_hits.mpr ⟨⟨by dsimp;omega,by dsimp;omega⟩,u⟩
    · intro x _ y _ h
      exact mul_left_cancel₀ (by positivity : (r:ℤ)≠0) (add_right_cancel h)
  have bound := (Nat.mul_le_mul_left _ s).trans
    (l (r*n) (e.trans (Nat.le_mul_of_pos_left _ pos)) (r*t+z))
  rw [mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_left bound pos

lemma UniformZero.misses (a : UniformZero A) (t : ℤ) :
    ∃ x : ℤ, t ≤ x ∧ x ∉ A := by
  obtain ⟨L,l⟩ := a 2
  by_contra! w
  have eq : hits A t (L+1) = segment t (L+1) :=
    filter_eq_self.mpr (fun x hx => w x (mem_Ico.mp hx).1)
  have q := l (L+1) (by omega) t
  rw [eq,seg_card] at q
  omega

lemma sparse_perturbed (bh : Bh h A) (inf : A.Infinite) (low : j+k<h)
    {F : Set ℤ} (fin : F.Finite) : UniformZero (signs (A ∪ F) j k) := by
  obtain ⟨R,bd⟩ := finite_limited fin
  let D := Icc (-((h:ℤ)*R)) ((h:ℤ)*R)
  let H (i l : ℕ) (v : ℤ) := {x : ℤ | (1:ℤ)*x+v ∈ signs A i l}
  let S := ⋃ i ∈ (↑(range (j+1)):Set ℕ), ⋃ l ∈ (↑(range (k+1)):Set ℕ),
    ⋃ v ∈ (↑D:Set ℤ), H i l v
  have small : UniformZero S := by
    apply UniformZero.finite_union _ (range (j+1)).finite_toSet
    intro i hi
    apply UniformZero.finite_union _ (range (k+1)).finite_toSet
    intro l hl
    apply UniformZero.finite_union _ D.finite_toSet
    intro v _
    have s := mem_range.mp hi
    have t := mem_range.mp hl
    simpa only [H,Nat.cast_one] using
      (sparse_lower_forms (j:=i) (k:=l) bh inf (by omega)).affine (r:=1) (by decide) v
  apply small.mono
  rintro x ⟨⟨u,v⟩,p,q,up,vq,z⟩
  dsimp at p q up vq z
  obtain ⟨a,b,aa,bb,rfl⟩ := p.split
  obtain ⟨s,t,ss,tt,rfl⟩ := q.split
  rw [Multiset.card_add] at up vq
  have w : t.sum-b.sum ∈ D := by
    have bw := bb.size bd
    have tw := tt.size bd
    have pr := mul_le_mul_of_nonneg_right
      (show (t.card:ℤ)+b.card ≤ h by omega) (Int.natCast_nonneg R)
    exact mem_Icc.mpr ⟨by linarith,by linarith⟩
  rw [Multiset.sum_add,Multiset.sum_add] at z
  exact Set.mem_biUnion (mem_range.mpr (by omega : a.card<j+1))
    (Set.mem_biUnion (mem_range.mpr (by omega : s.card<k+1))
      (Set.mem_biUnion w (show x ∈ H a.card s.card (t.sum-b.sum) from
        ⟨(a,s),aa,ss,rfl,rfl,by dsimp;omega⟩)))

end SignedBases
end



noncomputable section
namespace SignedBases
open Finset
open scoped Classical

variable {A F : Set ℤ} {m h : ℕ} {x : ℤ} {u v : Bag}

/-- Either x is already in A or it cannot be adjoined at order m. -/
def blocked (A : Set ℤ) (m : ℕ) : Set ℤ :=
  {x | x ∈ A ∨ ¬ Bh m (insert x A)}

def potential (A : Set ℤ) (m : ℕ) : Set ℤ :=
  ⋃ j ∈ (↑(range (m+1)) : Set ℕ), ⋃ k ∈ (↑(range j) : Set ℕ),
    {x : ℤ | ((j-k:ℕ):ℤ)*x+0 ∈ signs A j k}

lemma Uses.peel (e : Uses (insert x A) u) :
    ∃ a : Bag, ∃ i : ℕ, Uses A a ∧ u = a + Multiset.replicate i x := by
  have y : Uses (A ∪ {x}) u := by simpa only [Set.union_singleton] using e
  obtain ⟨a,b,p,q,rfl⟩ := y.split
  exact ⟨a,b.card,p,congrArg (a+·) (Multiset.eq_replicate_of_mem (fun _ hx => q _ hx))⟩

lemma detected (a : Uses A u) (b : Uses A v) (l : u.card ≤ m) (k : v.card < u.card)
    (e : u.sum-v.sum=((u.card-v.card:ℕ):ℤ)*x) : x ∈ potential A m :=
  Set.mem_biUnion (mem_range.mpr (show u.card<m+1 by omega))
    (Set.mem_biUnion (mem_range.mpr k)
      (show x ∈ {z : ℤ | ((u.card-v.card:ℕ):ℤ)*z+0 ∈ signs A u.card v.card} from
        ⟨(u,v),a,b,rfl,rfl,e.trans (add_zero _).symm⟩))

lemma blocked_subset (bh : Bh m A) (mp : 0<m) : blocked A m ⊆ potential A m := by
  intro x hx
  rcases hx with hx|hx
  · exact detected (u:={x}) (v:=0) (by simpa [Uses] using hx)
      uses_empty (by simp;omega) (by simp) (by simp)
  unfold Bh at hx
  push Not at hx
  obtain ⟨s,t,p,q,e,l,z,ne⟩ := hx
  obtain ⟨u,i,a,rfl⟩ := p.peel
  obtain ⟨v,j,b,rfl⟩ := q.peel
  simp only [Multiset.card_add,Multiset.card_replicate] at e l
  simp only [Multiset.sum_add,Multiset.sum_replicate,nsmul_eq_mul] at z
  rcases lt_trichotomy i j with lt|eq|gt
  · apply detected a b (by omega) (by omega)
    rw [show u.card-v.card=j-i by omega,Nat.cast_sub lt.le]
    linarith
  · rw [eq] at ne z
    have w := bh a b (by omega) (by omega) (add_right_cancel z)
    exact (ne (by rw [w])).elim
  · apply detected b a (by omega) (by omega)
    rw [show v.card-u.card=i-j by omega,Nat.cast_sub gt.le]
    linarith

/-- A finite perturbation of an infinite B_h set, if B_m and 2m≤h,
can be enlarged at order m by almost any single integer, uniformly
over the starting point of the counting interval. -/
theorem blocked_sparse (bh : Bh h A) (inf : A.Infinite) (fin : F.Finite)
    (mp : 0<m) (e : 2*m≤h) (bm : Bh m (A ∪ F)) :
    UniformZero (blocked (A ∪ F) m) := by
  suffices UniformZero (potential (A ∪ F) m) from this.mono (blocked_subset bm mp)
  apply UniformZero.finite_union _ (range _).finite_toSet
  intro j hj
  apply UniformZero.finite_union _ (range _).finite_toSet
  intro k hk
  have a := mem_range.mp hj
  have b := mem_range.mp hk
  exact (sparse_perturbed (j:=j) (k:=k) bh inf (by omega) fin).affine (by omega) 0

theorem lower_additions (bh : Bh h A) (inf : A.Infinite) (mp : 0<m) (e : 2*m≤h) :
    UniformZero (blocked A m) := by
  have bm : Bh m (A ∪ ∅) := by
    rw [Set.union_empty]
    exact fun _ _ p q w l => bh p q w (by omega)
  simpa using blocked_sparse bh inf Set.finite_empty mp e bm

theorem new_point (bh : Bh h A) (inf : A.Infinite) (fin : F.Finite)
    (mp : 0<m) (e : 2*m≤h) (bm : Bh m (A ∪ F)) (t : ℤ) :
    ∃ x, t ≤ x ∧ x ∉ A ∪ F ∧ Bh m (A ∪ insert x F) := by
  obtain ⟨x,l,n⟩ := (blocked_sparse bh inf fin mp e bm).misses t
  have v : x ∉ A ∪ F ∧ Bh m (insert x (A ∪ F)) := by
    simpa only [blocked,Set.mem_ofPred_eq,not_or,not_not] using n
  exact ⟨x,l,v.1,by simpa only [Set.union_insert] using v.2⟩

end SignedBases
end


noncomputable section
namespace SignedBases
open Finset
open scoped Classical

open Filter

variable {h m : ℕ} {A : Set ℤ} {r : ℝ}

/-- Maximality even with respect to positive extensions alone. -/
def MaximalPositive (m : ℕ) (A : Set ℤ) : Prop :=
  Bh m A ∧ ∀ B : Set ℤ, A ⊆ B → (∀ x ∈ B, 0 < x) → Bh m B → B ⊆ A

lemma MaximalBh.on_positive (e : MaximalBh m A) : MaximalPositive m A :=
  ⟨e.1,fun B u _ => e.2 B u⟩

theorem maximal_cutoff (bh : Bh h A) (inf : A.Infinite) (pos : ∀ x ∈ A, 0<x)
    (mp : 0<m) (mx : MaximalPositive m A) : h<2*m := by
  by_contra! lo
  obtain ⟨x,g,e⟩ := (lower_additions bh inf mp lo).misses 1
  have v : x ∉ A ∧ Bh m (insert x A) := by
    simpa only [blocked,Set.mem_ofPred_eq,not_or,not_not] using e
  have bp : ∀ y ∈ insert x A, 0 < y := by
    rintro y (rfl|q)
    · omega
    exact pos y q
  exact v.1 (mx.2 _ (Set.subset_insert _ _) bp v.2 (Set.mem_insert _ _))

lemma full_range_example (hh : 2≤h) (fin : A.Finite) (pos : ∀ x ∈ A, 0<x)
    (bh : Bh h A) (P : ℕ) :
    ∃ B, Keeps P A B ∧ (∀ x ∈ B, 0<x) ∧ B.Infinite ∧ Bh h B ∧ UniqueSigns B h ∧
      (∀ m, h/2+1 ≤ m → m ≤ h → MaximalBh m B) := by
  let c := if h=2 then 2 else wheel 1 (h-1)
  have cp : 0<c := by unfold c;split <;> first | exact wheel_pos (by decide) | decide
  let r := (1/(c:ℝ))^((h:ℝ)⁻¹)
  have rp : 0<r := Real.rpow_pos_of_pos (by positivity) _
  have e : (c:ℝ)*r^h ≤ 1 := by
    rw [show r^h = 1/(c:ℝ) from Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    exact (mul_one_div_cancel (by positivity : (c:ℝ) ≠ 0)).le
  obtain ⟨B,t,p,u,d,j,a,_⟩ := positive_spectrum (a:=1) (b:=h-1) hh fin pos bh
    (by omega) (by omega) (by omega) (by simp) rp e P
  exact ⟨B,t,p,u,d,j,a⟩

/-- Complete classification in the nontrivial range 2 ≤ m ≤ h.
The stronger maximality is taken among subsets of all integers. -/
theorem threshold (hm : 2≤m) (mh : m≤h) :
    (∃ A : Set ℤ, (∀ x ∈ A, 0<x) ∧ A.Infinite ∧ Bh h A ∧ MaximalPositive m A) ↔ h<2*m := by
  constructor
  · rintro ⟨A,p,u,b,a⟩
    exact maximal_cutoff b u p (by omega) a
  · intro t
    have e : Bh h ∅ := fun _ _ p q _ _ _ => p.zero.trans q.zero.symm
    obtain ⟨B,_,p,u,b,_,l⟩ := full_range_example (by omega) Set.finite_empty (by simp) e 0
    exact ⟨B,p,u,b,(l m (by omega) mh).on_positive⟩

theorem unique_spectrum (hh : 2≤h) (fin : A.Finite) (bh : Bh h A)
    {a b : ℕ} (ap : 0<a) (bp : 0<b) (e : a+b=h) (co : Nat.Coprime a b)
    (hr : 0<r) (cost : if h=2 then r ≤ 1 else (wheel a b:ℝ)*r^h ≤ 2) (P : ℕ) :
    ∃ B, Keeps P A B ∧ UniqueSums B h ∧ Bh h B ∧ UniqueSigns B h ∧
      (∀ m, h/2+1 ≤ m → m ≤ h → MaximalBh m B) ∧
      limsup (fun N : ℕ => (symCount B N:ℝ) / (N:ℝ)^((h:ℝ)⁻¹)) atTop = r ∧
      liminf (fun N : ℕ => (symCount B N:ℝ) / (N:ℝ)^((h:ℝ)⁻¹)) atTop = 0 := by
  have ff : {z : ℤ | (1:ℕ∞) = 0}.Finite := by simp
  obtain ⟨B,t,one,s,a,_,l⟩ := spectrum (f:=fun _ => 1) hh ff ap bp e co hr cost (bh.valid fin) P
  have bs := Bh.of_one s one
  refine ⟨B,t,?_,bs,fun _ _ jp kp u z => ⟨a jp kp u z,bs.single u⟩,
    fun _ c d => a.maximal hh bs c d,l⟩
  intro z
  obtain ⟨u,r⟩ := Set.encard_eq_one.mp (one z)
  have p : u ∈ reps B h z := by rw [r]; exact Set.mem_singleton _
  exact ⟨u,p,fun v q => Set.encard_le_one_iff.mp (one z).le v u q p⟩

end SignedBases
end

#print axioms SignedBases.topCoeff
#print axioms SignedBases.poly_rigidity
#print axioms SignedBases.polyPower
#print axioms SignedBases.logs_modular
#print axioms SignedBases.logs_exist
#print axioms SignedBases.hexagon
#print axioms SignedBases.wheel_pos
#print axioms SignedBases.wheel_exists
#print axioms SignedBases.uses_add
#print axioms SignedBases.uses_cons
#print axioms SignedBases.uses_empty
#print axioms SignedBases.Uses.mono
#print axioms SignedBases.Uses.down
#print axioms SignedBases.Uses.zero
#print axioms SignedBases.Uses.common
#print axioms SignedBases.Uses.split
#print axioms SignedBases.Uses.pull
#print axioms SignedBases.finite_limited
#print axioms SignedBases.Uses.size
#print axioms SignedBases.reps_mono
#print axioms SignedBases.pack_sum
#print axioms SignedBases.bottom_cast
#print axioms SignedBases.bottom_le
#print axioms SignedBases.bottom_lt
#print axioms SignedBases.separate_aux
#print axioms SignedBases.separate
#print axioms SignedBases.WeakGap.mono
#print axioms SignedBases.WeakGap.unique
#print axioms SignedBases.WeakGap.finish
#print axioms SignedBases.prune
#print axioms SignedBases.prune_gap
#print axioms SignedBases.pack_gap
#print axioms SignedBases.pack_inj
#print axioms SignedBases.Expression.mono
#print axioms SignedBases.Expression.down
#print axioms SignedBases.Expression.eq
#print axioms SignedBases.Bh.single
#print axioms SignedBases.Covers.mono
#print axioms SignedBases.Clean.boundary
#print axioms SignedBases.Boundary.short
#print axioms SignedBases.Uses.fresh
#print axioms SignedBases.Boundary.pair
#print axioms SignedBases.Boundary.mixed
#print axioms SignedBases.Valid.empty
#print axioms SignedBases.Valid.clean
#print axioms SignedBases.Limited.mono
#print axioms SignedBases.Uses.bound
#print axioms SignedBases.Gap.clean
#print axioms SignedBases.Gap.near
#print axioms SignedBases.Valid.attach
#print axioms SignedBases.Row.out_card
#print axioms SignedBases.Row.out_sum
#print axioms SignedBases.Row.pieces
#print axioms SignedBases.Row.rem_bound
#print axioms SignedBases.Row.first_bound
#print axioms SignedBases.Row.read_digit
#print axioms SignedBases.Row.read
#print axioms SignedBases.uses_replicate
#print axioms SignedBases.cover_pad
#print axioms SignedBases.Row.Aligned.flip
#print axioms SignedBases.Row.Aligned.same
#print axioms SignedBases.Row.Aligned.unit
#print axioms SignedBases.Row.Aligned.twice
#print axioms SignedBases.Row.Aligned.covered
#print axioms SignedBases.Row.Aligned.pure
#print axioms SignedBases.InsertData.exists_data
#print axioms SignedBases.InsertData.sub
#print axioms SignedBases.InsertData.fin
#print axioms SignedBases.InsertData.expr
#print axioms SignedBases.InsertData.align
#print axioms SignedBases.InsertData.clean
#print axioms SignedBases.InsertData.small
#print axioms SignedBases.InsertData.mixed_step
#print axioms SignedBases.InsertData.witness
#print axioms SignedBases.InsertData.outside
#print axioms SignedBases.InsertData.pure_collision
#print axioms SignedBases.InsertData.boundary
#print axioms SignedBases.InsertData.more
#print axioms SignedBases.InsertData.pure_valid
#print axioms SignedBases.inflate
#print axioms SignedBases.inflate_cost
#print axioms SignedBases.overhead
#print axioms SignedBases.spare
#print axioms SignedBases.slab_le
#print axioms SignedBases.pack_width
#print axioms SignedBases.pack_window
#print axioms SignedBases.dense_block
#print axioms SignedBases.mem_window
#print axioms SignedBases.window_mono
#print axioms SignedBases.Big.mono
#print axioms SignedBases.Valid.dense
#print axioms SignedBases.Valid.fill
#print axioms SignedBases.Valid.cover
#print axioms SignedBases.Demand.mono
#print axioms SignedBases.Valid.next
#print axioms SignedBases.basic_wheel
#print axioms SignedBases.Valid.chain
#print axioms SignedBases.Uses.stage
#print axioms SignedBases.finite_stage
#print axioms SignedBases.upper_union
#print axioms SignedBases.short_union
#print axioms SignedBases.mixed_union
#print axioms SignedBases.extend
#print axioms SignedBases.prescribed
#print axioms SignedBases.Bh.valid
#print axioms SignedBases.Bh.of_one
#print axioms SignedBases.AllWindows.coprime
#print axioms SignedBases.unique_extension
#print axioms SignedBases.AllWindows.symmetric
#print axioms SignedBases.dense_unique
#print axioms SignedBases.split_bag
#print axioms SignedBases.double_forces_double
#print axioms SignedBases.prescribed_sharp
#print axioms SignedBases.counting
#print axioms SignedBases.Bh.upper
#print axioms SignedBases.Often.infinite
#print axioms SignedBases.Dense.tail
#print axioms SignedBases.Bh.subset
#print axioms SignedBases.positive_extension
#print axioms SignedBases.strict_improvement
#print axioms SignedBases.sum_congr
#print axioms SignedBases.Bose_lift
#print axioms SignedBases.shell_mod
#print axioms SignedBases.shell_size
#print axioms SignedBases.bose_shell
#print axioms SignedBases.prune_diff
#print axioms SignedBases.trim_shell
#print axioms SignedBases.shell_triple
#print axioms SignedBases.shell_weak
#print axioms SignedBases.mem_lens
#print axioms SignedBases.Gap.outside
#print axioms SignedBases.high_supply
#print axioms SignedBases.shell_gap
#print axioms SignedBases.two_supply
#print axioms SignedBases.mass_mono
#print axioms SignedBases.mass_add
#print axioms SignedBases.mass_le
#print axioms SignedBases.Keeps.refl
#print axioms SignedBases.Keeps.trans
#print axioms SignedBases.Keeps.weaken
#print axioms SignedBases.Keeps.eq
#print axioms SignedBases.Capped.down
#print axioms SignedBases.InsertData.keeps
#print axioms SignedBases.Capped.new_data
#print axioms SignedBases.Capped.fill
#print axioms SignedBases.InsertData.positive
#print axioms SignedBases.Capped.cover
#print axioms SignedBases.Capped.select
#print axioms SignedBases.Peak.mono
#print axioms SignedBases.mass_lb
#print axioms SignedBases.Capped.peak
#print axioms SignedBases.Meets.mono
#print axioms SignedBases.OneSide.push
#print axioms SignedBases.Capped.next
#print axioms SignedBases.Capped.begin_chain
#print axioms SignedBases.Capped.chain
#print axioms SignedBases.lock_union
#print axioms SignedBases.controlled
#print axioms SignedBases.scale_nonneg
#print axioms SignedBases.scale_pos
#print axioms SignedBases.ratio_nonneg
#print axioms SignedBases.scale_pow
#print axioms SignedBases.scale_big
#print axioms SignedBases.budget_lo
#print axioms SignedBases.budget_rises
#print axioms SignedBases.Capped.eventual
#print axioms SignedBases.block_margin
#print axioms SignedBases.Peak.large
#print axioms SignedBases.Valleys.low
#print axioms SignedBases.limits
#print axioms SignedBases.calibrated
#print axioms SignedBases.supply_symmetric
#print axioms SignedBases.spectrum
#print axioms SignedBases.AllSplits.nonempty
#print axioms SignedBases.AllSplits.infinite
#print axioms SignedBases.AllSplits.maximal
#print axioms SignedBases.Bh.of_le
#print axioms SignedBases.supply_positive
#print axioms SignedBases.positive_spectrum
#print axioms SignedBases.seg_card
#print axioms SignedBases.mem_hits
#print axioms SignedBases.sign_choice
#print axioms SignedBases.Expression.subtract
#print axioms SignedBases.Bh.cancel
#print axioms SignedBases.bh_transfer
#print axioms SignedBases.sparse_lower_forms
#print axioms SignedBases.UniformZero.empty
#print axioms SignedBases.UniformZero.mono
#print axioms SignedBases.UniformZero.union
#print axioms SignedBases.UniformZero.finite_union
#print axioms SignedBases.UniformZero.affine
#print axioms SignedBases.UniformZero.misses
#print axioms SignedBases.sparse_perturbed
#print axioms SignedBases.Uses.peel
#print axioms SignedBases.detected
#print axioms SignedBases.blocked_subset
#print axioms SignedBases.blocked_sparse
#print axioms SignedBases.lower_additions
#print axioms SignedBases.new_point
#print axioms SignedBases.MaximalBh.on_positive
#print axioms SignedBases.maximal_cutoff
#print axioms SignedBases.full_range_example
#print axioms SignedBases.threshold
#print axioms SignedBases.unique_spectrum
