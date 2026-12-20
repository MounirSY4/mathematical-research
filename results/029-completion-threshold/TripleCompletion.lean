/-
The sharp threshold for completing a Sidon set
Mounir Sy
Mounir Sy directed this work with OpenAI Codex.
20 December 2026. Lean 4.33.0 with Mathlib v4.33.0.

Only Mathlib imports are needed. The proofs include the relevant ingredients
of the author's earlier work on signed bases and on Sidon completion.
References and a guide to the proof appear in the accompanying paper.

OrderCompletion.Bh uses multisets with repetition. It compares sums of
equal lengths at most h. Theorems complete_higher, critical_seed,
universal_signs_iff and universal_sums_iff establish the threshold for
every target order at least two. See perfect_threshold for differences.

SidonTrees.Extendible asks for a positive superset with a unique lower
endpoint for each positive integer distance. The space of input codes
is a product of discrete two-point spaces indexed by the integers.
SidonTrees.completion_dichotomy gives the complete classification.
The new B₃ construction starts at SidonTrees.Three. Its main intermediate
results are stages_ready, reduced_equiv, across_equiv and continuous_tripleMap.
The statements three_iff and automatic_iff link the two parts of the proof.
SidonTrees.local_three and local_no_test prescribe the initial segment and
control every positive Sidon extension. OrderCompletion.Plan.selector encodes
simultaneous completion as a pointwise limit of continuous approximations.
SidonTrees.sharp_selection gives the exact regularity of a choice of
perfect extensions on the subspace of extendible inputs at each order.
OrderCompletion.generic_orders, dense_lower_orders and category_transition
concern Baire category in the spaces of infinite inputs.
-/
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.GDelta.Basic

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section
namespace OrderCompletion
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

def Bh (h : ℕ) (A : Set ℤ) : Prop :=
  ∀ ⦃u v : Bag⦄, Uses A u → Uses A v → u.card = v.card → u.card ≤ h →
    u.sum = v.sum → u = v

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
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

def Covers (A : Set ℤ) (j k : ℕ) (z : ℤ) : Prop :=
  ∃ P, Expression A j k z P

def Single (A : Set ℤ) (j k : ℕ) (z : ℤ) : Prop :=
  ∀ ⦃P Q⦄, Expression A j k z P → Expression A j k z Q → Same P Q

variable {P Q T : Bag × Bag}

lemma Expression.mono (e : Expression A j k z P) (sub : A ⊆ B) : Expression B j k z P :=
  ⟨e.pos.mono sub,e.neg.mono sub,e.pc,e.nc,e.value⟩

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

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

/-! Encode three possible additions by the multiplicities in an equal sum. -/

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

end Row

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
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


end Row

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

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

def AllSplits (A : Set ℤ) (h : ℕ) : Prop :=
  ∀ ⦃j k : ℕ⦄, 0 < j → 0 < k → j+k=h → ∀ z : ℤ, Covers A j k z

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

def UniqueSums (A : Set ℤ) (h : ℕ) : Prop :=
  ∀ z : ℤ, ∃! u : Multiset ℤ, (∀ x ∈ u, x ∈ A) ∧ u.card=h ∧ u.sum=z

def UniqueSigns (A : Set ℤ) (h : ℕ) : Prop :=
  ∀ ⦃j k : ℕ⦄, 0 < j → 0 < k → j+k=h → ∀ z : ℤ, Covers A j k z ∧ Single A j k z

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

variable {h : ℕ} {A B : Set ℤ}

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

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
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

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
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

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

/-! Reading the same two coefficients in the presence of an infinite
set of old terms. A zero-density exceptional set replaces a size bound. -/

variable {A F : Set ℤ} {h p k : ℕ} {x z r : ℤ}

lemma UniformZero.reflect (a : UniformZero A) : UniformZero {x : ℤ | -x ∈ A} := by
  intro K
  obtain ⟨L,l⟩ := a K
  refine ⟨L,fun n e t => le_trans (Nat.mul_le_mul_left _ ?_) (l n e (-t-n+1))⟩
  apply card_le_card_of_injOn (fun x => -x)
  · intro x hx
    obtain ⟨⟨v,w⟩,u⟩ := mem_hits.mp hx
    exact mem_hits.mpr ⟨⟨by dsimp;omega,by dsimp;omega⟩,u⟩
  · exact neg_injective.injOn

lemma UniformZero.linear (a : UniformZero A) (ne : r≠0) (z : ℤ) :
    UniformZero {x : ℤ | r*x+z ∈ A} := by
  rcases lt_or_gt_of_ne ne with l|l
  · have e := (a.affine (r:=(-r).toNat) (by omega) z).reflect
    exact e.mono (fun x hx => by
      change (((-r).toNat:ℤ)*(-x)+z) ∈ A
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ -r),neg_mul_neg]
      exact hx)
  · simpa only [Int.toNat_of_nonneg l.le] using a.affine (r:=r.toNat) (by omega) z

def Rare (h : ℕ) (A : Set ℤ) : Prop :=
  ∀ j k : ℕ, j+k < 2*h → UniformZero (signs A j k)

def shortValues (h : ℕ) (A : Set ℤ) : Set ℤ :=
  ⋃ j ∈ (↑(range (2*h)) : Set ℕ), ⋃ k ∈ (↑(range (2*h-j)) : Set ℕ), signs A j k

lemma Rare.short (s : Rare h A) : UniformZero (shortValues h A) := by
  apply UniformZero.finite_union _ (range _).finite_toSet
  intro j _
  apply UniformZero.finite_union _ (range _).finite_toSet
  intro k hk
  have := mem_range.mp hk
  exact s j k (by omega)

lemma short_value {u v : Bag} (a : Uses A u) (b : Uses A v)
    (low : u.card+v.card < 2*h) : u.sum-v.sum ∈ shortValues h A :=
  Set.mem_biUnion (mem_range.mpr (show u.card<2*h by omega))
    (Set.mem_biUnion (mem_range.mpr (show v.card<2*h-u.card by omega))
      (show u.sum-v.sum ∈ signs A u.card v.card from ⟨(u,v),a,b,rfl,rfl,rfl⟩))

namespace Row

abbrev Shape (h : ℕ) := Fin (h+1) × Fin (h+1) × Fin (h+1)

def shape (s : Row) (l : s.len ≤ h) : Shape h :=
  (⟨s.a,by unfold len at l; omega⟩,⟨s.b,by unfold len at l;omega⟩,
    ⟨s.c,by unfold len at l;omega⟩)

def slope (p k : ℕ) (g : Shape h) : ℤ :=
  (g.1.val:ℤ)-p*g.2.2.val + ((g.2.1.val:ℤ)+k*g.2.2.val)*factor h

lemma slope_eq (p k : ℕ) (s : Row) (l : s.len ≤ h) :
    slope p k (s.shape l) = s.first p+s.second k*factor h := rfl

def Avoids (h p k : ℕ) (z : ℤ) (A : Set ℤ) (x : ℤ) : Prop :=
  ∀ g g' : Shape h, slope p k g ≠ slope p k g' →
    (slope p k g-slope p k g')*x + z*((g.2.2.val:ℤ)-g'.2.2.val) ∉ shortValues h A

lemma exceptions (p k : ℕ) (z : ℤ) (s : Rare h A) :
    UniformZero {x | ¬Avoids h p k z A x} := by
  let V (g t : Shape h) : Set ℤ :=
    if slope p k g=slope p k t then ∅ else
      {x | (slope p k g-slope p k t)*x + z*((g.2.2.val:ℤ)-t.2.2.val) ∈ shortValues h A}
  have e : UniformZero (⋃ g ∈ (Set.univ : Set (Shape h)),
      ⋃ t ∈ (Set.univ : Set (Shape h)), V g t) := by
    apply UniformZero.finite_union _ (Set.finite_univ)
    intro g _
    apply UniformZero.finite_union _ (Set.finite_univ)
    intro t _
    unfold V
    split
    · exact UniformZero.empty
    · next n => exact s.short.linear (sub_ne_zero.mpr n) _
  apply e.mono
  intro x hx
  change ¬Avoids h p k z A x at hx
  unfold Avoids at hx
  push Not at hx
  obtain ⟨g,t,n,m⟩ := hx
  exact Set.mem_biUnion (Set.mem_univ g) (Set.mem_biUnion (Set.mem_univ t)
    (show x ∈ V g t by unfold V; rw [if_neg n]; exact m))

end Row

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

variable {A : Set ℤ} {h p k : ℕ} {x y m z : ℤ}

namespace Row

variable {s t : Row}

lemma Avoids.align (w : Avoids h p k z A x) (eq : h=p+1+k)
    (l : s.len ≤ h) (ls : s.len=t.len) (a : Uses A s.u) (b : Uses A t.u)
    (ey : y=factor h*x) (em : m=z-p*x+k*y)
    (e : (s.out x y m).sum = (t.out x y m).sum) : Aligned h p k z A s t := by
  have lt : t.len≤h := ls ▸ l
  rw [em,out_sum,out_sum,ey] at e
  have f (u : Row) (r : u.len≤h) :
      u.rem z + u.first p*x + u.second k*(factor h*x) =
        u.rem z + slope p k (u.shape r)*x := by rw [slope_eq];ring
  rw [f s l,f t lt] at e
  have q : slope p k (s.shape l) = slope p k (t.shape lt) := by
    by_contra n
    apply w _ _ n
    have low : t.u.card+s.u.card < 2*h := by
      by_contra! u
      rw [slope_eq,slope_eq] at n
      unfold len at l lt
      simp [first,second,show t.a=0 by omega,show t.b=0 by omega,show t.c=0 by omega,
        show s.a=0 by omega,show s.b=0 by omega,show s.c=0 by omega] at n
    have val : (slope p k (s.shape l)-slope p k (t.shape lt))*x +
        z*((s.c:ℤ)-t.c) = t.u.sum - s.u.sum := by
      unfold rem at e
      linarith
    exact val.symm ▸ short_value b a low
  have r : s.rem z=t.rem z := by rw [q] at e; exact add_right_cancel e
  rw [slope_eq,slope_eq] at q
  have ss := first_bound s l eq
  have tt := first_bound t lt eq
  have d := read_digit q (by unfold factor;omega) (by unfold factor;omega)
  exact ⟨eq,a,b,ls,l,r,d.1,d.2⟩

lemma Avoids.preserve (w : Avoids h p k z A x) (eq : h=p+1+k)
    (na : A.Nonempty) (bh : Bh h A) (miss : ¬ Covers A (p+1) k z)
    (ey : y=factor h*x) (em : m=z-p*x+k*y) :
    Bh h (A ∪ {x,y,m}) := by
  intro u v i j e l r
  by_contra n
  obtain ⟨s,a,rfl⟩ := pieces i
  obtain ⟨t,b,rfl⟩ := pieces j
  have c := e
  have d := l
  rw [out_card,out_card] at c
  rw [out_card] at d
  have al := w.align eq d c a b ey em r
  rcases lt_trichotomy s.c t.c with q|q|q
  · exact miss (al.flip.covered na q)
  · have sh : Bh (h-1) A := fun _ _ p r e l => bh p r e (by omega)
    obtain ⟨pa,pb⟩ := al.same sh q n
    exact n (bh pa pb e l r)
  · exact miss (al.covered na q)

end Row

lemma new_cover (p k : ℕ) (x y m : ℤ) (em : m=z-p*x+k*y) (A : Set ℤ) :
    Covers (A ∪ {x,y,m}) (p+1) k z := by
  refine ⟨(Multiset.replicate p x + {m},Multiset.replicate k y),?_,?_,?_,?_,?_⟩
  · exact uses_add.mpr ⟨uses_replicate _ (by simp),by simp [Uses]⟩
  · exact uses_replicate _ (by simp)
  · simp
  · simp
  · simp [em]
    ring

lemma fresh_step (s : Rare h A) (bh : Bh h A) (ne : A.Nonempty) (hh : 2≤h)
    {E : Set ℤ} (avoid : UniformZero E) (ord : h=p+1+k) (z : ℤ)
    (miss : ¬Covers A (p+1) k z) (T : ℕ) :
    ∃ D : Set ℤ, D.Finite ∧ D.ncard ≤ 3 ∧ (∀ w ∈ D, w ∉ E ∧ (T:ℤ) < |w| ∧ (0<k → 0<w)) ∧
      Bh h (A ∪ D) ∧ Covers (A ∪ D) (p+1) k z := by
  let L := Row.factor h
  let J : ℤ := -(p:ℤ)+k*L
  have fg : (p:ℤ)+1 ≤ L := by unfold L Row.factor; nlinarith
  have fl : 0<L := by omega
  have jp (kp : 0<k) : 1 ≤ J := by
    have := mul_le_mul_of_nonneg_right (show 1≤(k:ℤ) by omega) fl.le
    unfold J
    linarith
  have non : J≠0 := by
    by_cases l : 0<k
    · have := jp l; omega
    simp [J,show k=0 by omega]
    omega
  have b := (((Row.exceptions p k z s).union avoid).union (avoid.linear fl.ne' 0)).union
    (avoid.linear non z)
  obtain ⟨x,lo,a⟩ := b.misses (T + |z| + 1)
  have bad : ¬(¬Row.Avoids h p k z A x ∨ x ∈ E) ∧ L*x+0 ∉ E ∧ J*x+z ∉ E := by
    simpa only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,and_assoc] using a
  let y := L*x
  let m := J*x+z
  have ey : y=Row.factor h*x := rfl
  have em : m=z-p*x+k*y := by unfold m J y; ring
  have go := not_not.mp (not_or.mp bad.1).1
  refine ⟨{x,y,m},by simp,?_,?_,go.preserve ord ne bh miss ey em,new_cover _ _ _ _ _ em A⟩
  · have r := Set.ncard_insert_le x ({y,m} : Set ℤ)
    have s := Set.ncard_insert_le y ({m} : Set ℤ)
    rw [Set.ncard_singleton] at s
    omega
  have xl : T < x := by have := abs_nonneg z; omega
  have xp : 0<x := by omega
  have xy : x≤y := by
    unfold y
    simpa using mul_le_mul_of_nonneg_right (show 1≤L by omega) xp.le
  intro w hw
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl|rfl
  · exact ⟨(not_or.mp bad.1).2,xl.trans_le (le_abs_self _),fun _ => xp⟩
  · exact ⟨by simpa [y] using bad.2.1,(xl.trans_le xy).trans_le (le_abs_self _),
      fun _ => xp.trans_le xy⟩
  · refine ⟨bad.2.2,?_⟩
    by_cases kp : 0<k
    · have gr := mul_le_mul_of_nonneg_right (jp kp) xp.le
      have l : (T:ℤ)<m := by unfold m;linarith [neg_le_abs z]
      exact ⟨l.trans_le (le_abs_self _),by intro;omega⟩
    · have g : J≤ -1 := by unfold J;rw [show k=0 by omega];simp;omega
      have gr := mul_le_mul_of_nonneg_right g xp.le
      have l : (T:ℤ) < -m := by unfold m;linarith [le_abs_self z]
      exact ⟨l.trans_le (neg_le_abs _),fun v => (kp v).elim⟩

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

variable {A B F : Set ℤ} {h j k : ℕ}

lemma UniformZero.of_finite (fin : A.Finite) : UniformZero A := by
  intro K
  refine ⟨K*fin.toFinset.card, fun n l t => le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) l⟩
  intro x hx
  exact fin.mem_toFinset.mpr (mem_hits.mp hx).2

lemma finite_forms (fin : A.Finite) (j k : ℕ) : UniformZero (signs A j k) := by
  obtain ⟨R,e⟩ := finite_limited fin
  let M := ((j:ℤ)+k)*R
  apply (UniformZero.of_finite (Icc (-M) M).finite_toSet).mono
  rintro z ⟨⟨u,v⟩,p,q,c,d,f⟩
  dsimp at *
  have a := p.size e
  have b := q.size e
  rw [c] at a
  rw [d] at b
  exact mem_Icc.mpr ⟨by unfold M;linarith,by unfold M;linarith⟩

lemma Rare.finite (fin : A.Finite) : Rare h A := fun j k _ => finite_forms fin j k

lemma Bh.prepares (bh : Bh (2*h) A) : Rare h A := by
  rcases Set.finite_or_infinite A with fin|inf
  · exact Rare.finite fin
  exact fun _ _ t => sparse_lower_forms bh inf t

lemma Rare.more_forms (s0 : Rare h A) (low : j+k<2*h)
    {F : Set ℤ} (fin : F.Finite) : UniformZero (signs (A ∪ F) j k) := by
  obtain ⟨R,bd⟩ := finite_limited fin
  let D := Icc (-(((2*h:ℕ):ℤ)*R)) (((2*h:ℕ):ℤ)*R)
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
      (s0 i l (by omega)).affine (r:=1) (by decide) v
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
      (show (t.card:ℤ)+b.card ≤ ((2*h:ℕ):ℤ) by omega) (Int.natCast_nonneg R)
    exact mem_Icc.mpr ⟨by linarith,by linarith⟩
  rw [Multiset.sum_add,Multiset.sum_add] at z
  exact Set.mem_biUnion (mem_range.mpr (by omega : a.card<j+1))
    (Set.mem_biUnion (mem_range.mpr (by omega : s.card<k+1))
      (Set.mem_biUnion w (show x ∈ H a.card s.card (t.sum-b.sum) from
        ⟨(a,s),aa,ss,rfl,rfl,by dsimp;omega⟩)))


lemma Rare.finite_add (s : Rare h A) (fin : F.Finite) : Rare h (A ∪ F) :=
  fun _ _ low => s.more_forms low fin

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

/-! A passage from finite augmentations to one sparse completion. -/

variable {A B E : Set ℤ} {h : ℕ} {pos : Bool}

def Permitted (pos : Bool) (E : Set ℤ) (x : ℤ) : Prop :=
  x ∉ E ∧ (pos=true → 0<x)

def Extras (A B : Set ℤ) (R : ℕ) : Set ℤ := {x | x ∈ B \ A ∧ |x| ≤ (R:ℤ)}

structure Growth (A B E : Set ℤ) (pos : Bool) (R : ℕ → ℕ) : Prop where
  sub : A ⊆ B
  permit : ∀ x ∈ B \ A, Permitted pos E x
  card : ∀ n : ℕ, (Extras A B (R n)).ncard ≤ 3*n

lemma Bh.increasing {F : ℕ → Set ℤ} (mon : Monotone F)
    (b : ∀ n, Bh h (F n)) : Bh h (⋃ n, F n) := by
  intro u v p q i j k
  obtain ⟨m,t⟩ := p.stage mon
  obtain ⟨n,s⟩ := q.stage mon
  exact b (max m n) (t.mono (mon (le_max_left _ _))) (s.mono (mon (le_max_right _ _))) i j k

lemma smaller {h m : ℕ} (b : Bh h A) (l : m ≤ h) : Bh m A :=
  fun _ _ p q w d => b p q w (d.trans l)

abbrev Ticket := ℤ × ℕ × ℕ

def Need (pos : Bool) (h : ℕ) (B : Set ℤ) (i : Ticket) : Prop :=
  h=i.2.1+1+i.2.2 → (pos=true → 0 < i.2.2) → Covers B (i.2.1+1) i.2.2 i.1

lemma Need.mono (s : A ⊆ B) (i : Ticket) (a : Need pos h A i) : Need pos h B i :=
  fun e p => (a e p).mono s

lemma cover_to_sum (c : ∀ z : ℤ, Covers A h 0 z) (bh : Bh h A) :
    UniqueSums A h := by
  intro z
  obtain ⟨⟨u,v⟩,p,_,m,n,t⟩ := c z
  dsimp at *
  have e : v=0 := Multiset.card_eq_zero.mp n
  rw [e, Multiset.sum_zero,sub_zero] at t
  refine ⟨u,⟨p,m,t⟩,?_⟩
  rintro w ⟨r,a,b⟩
  exact bh r p (a.trans m.symm) a.le (b.trans t.symm)

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

/-! Truth of a fixed finite request and of the uniqueness condition
stabilizes along increasing approximations. -/

open Filter Topology MeasureTheory

variable {h : ℕ} {pos : Bool} {F : ℕ → Set ℤ} {A B : Set ℤ}

lemma Bh.restrict (s : Bh h B) (ab : A ⊆ B) : Bh h A :=
  fun _ _ p q => s (p.mono ab) (q.mono ab)

lemma stable_order (h : ℕ) (a : Monotone F) :
    ∀ᶠ n in atTop, Bh h (F n) ↔ Bh h (⋃ i, F i) := by
  by_cases b : Bh h (⋃ i, F i)
  · exact Eventually.of_forall fun n => iff_of_true (b.restrict (Set.subset_iUnion _ n)) b
  have u : ¬∀ n, Bh h (F n) := fun t => b (Bh.increasing a t)
  obtain ⟨n,t⟩ := not_forall.mp u
  exact (eventually_ge_atTop n).mono fun _ e => iff_of_false (fun g => t (g.restrict (a e))) b

lemma stable_need (pos : Bool) (h : ℕ) (i : Ticket) (a : Monotone F) :
    ∀ᶠ n in atTop, Need pos h (F n) i ↔ Need pos h (⋃ j, F j) i := by
  by_cases b : Need pos h (⋃ j, F j) i
  · by_cases c : h=i.2.1+1+i.2.2 ∧ (pos=true → 0 < i.2.2)
    · obtain ⟨P,e⟩ := b c.1 c.2
      obtain ⟨n,p⟩ := e.pos.stage a
      obtain ⟨m,q⟩ := e.neg.stage a
      apply (eventually_ge_atTop (max n m)).mono
      intro k l
      exact iff_of_true (fun _ _ => ⟨P,p.mono (a (by omega)),q.mono (a (by omega)),
        e.pc,e.nc,e.value⟩) b
    exact Eventually.of_forall fun _ => iff_of_true (fun r s => (c ⟨r,s⟩).elim) b
  exact Eventually.of_forall fun n =>
    iff_of_false (fun g => b (Need.mono (Set.subset_iUnion _ n) _ g)) b

def leastIndex (P : ℕ → Prop) : ℕ := if h : ∃ k, P k then Nat.find h else 0

lemma leastIndex_good {P : ℕ → Prop} (p : ∃ j, P j) : P (leastIndex P) := by
  rw [leastIndex,dif_pos p]
  exact Nat.find_spec p

lemma leastIndex_le {P : ℕ → Prop} {j : ℕ} (p : P j) : leastIndex P ≤ j := by
  rw [leastIndex,dif_pos (show ∃ j, P j from ⟨_,p⟩)]
  exact Nat.find_min' _ p

lemma stable_least {P : ℕ → Prop} {Q : ℕ → ℕ → Prop}
    (ex : ∃ j, P j) (a : ∀ j, ∀ᶠ n in atTop, Q n j ↔ P j) :
    ∀ᶠ n in atTop, leastIndex (Q n)=leastIndex P := by
  have t : ∀ᶠ n in atTop, ∀ j ∈ range (leastIndex P+1), Q n j ↔ P j :=
    (eventually_all_finset _).mpr fun j _ => a j
  apply t.mono
  intro n u
  have g := (u _ (mem_range.mpr (Nat.lt_succ_self _))).mpr (leastIndex_good ex)
  have l := leastIndex_le g
  exact le_antisymm l (leastIndex_le ((u _ (mem_range.mpr (by omega))).mp
    (leastIndex_good ⟨_,g⟩)))

end OrderCompletion
end


noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

/-! Fix the same enumeration of finite choices for every input. -/

open Filter Topology MeasureTheory

def request : ℕ → Ticket := Classical.choose (exists_surjective_nat Ticket)

lemma request_onto : Function.Surjective request :=
  Classical.choose_spec (exists_surjective_nat Ticket)

def batch (k : ℕ) : Set ℤ :=
  ↑(Classical.choose (exists_surjective_nat (Finset ℤ)) k)

lemma batch_finite (k : ℕ) : (batch k).Finite := Finset.finite_toSet _

lemma batch_onto {D : Set ℤ} (f : D.Finite) : ∃ k, batch k=D := by
  obtain ⟨k,e⟩ := Classical.choose_spec (exists_surjective_nat (Finset ℤ)) f.toFinset
  exact ⟨k,by rw [batch,e,f.coe_toFinset]⟩

structure Plan where
  order : ℕ
  positive : Bool
  avoid : Set ℤ
  radii : ℕ → ℕ

namespace Plan

def limit (s : Plan) (n : ℕ) : ℕ := max n ((range (n+1)).sup s.radii)

def Accept (s : Plan) (n : ℕ) (B : Set ℤ) (k : ℕ) : Prop :=
  (batch k).ncard ≤ 3 ∧
  (∀ x ∈ batch k, Permitted s.positive s.avoid x ∧ (s.limit n:ℤ) < |x|) ∧
  Bh s.order (B ∪ batch k) ∧ Need s.positive s.order (B ∪ batch k) (request n)

def chooseBatch (s : Plan) (n : ℕ) (B : Set ℤ) : Set ℤ :=
  batch (leastIndex (s.Accept n B))

def segmentAt (s : Plan) (A : Set ℤ) : ℕ → Set ℤ
  | 0 => A
  | n+1 => s.segmentAt A n ∪ s.chooseBatch n (s.segmentAt A n)

def output (s : Plan) (A : Set ℤ) : Set ℤ := ⋃ n, s.segmentAt A n

structure Eligible (s : Plan) (A : Set ℤ) : Prop where
  order : 2≤s.order
  bh : Bh s.order A
  rare : Rare s.order A
  nonempty : A.Nonempty
  avoid : UniformZero s.avoid

variable {s : Plan} {A B : Set ℤ}

lemma Eligible.of_higher (h : 2≤s.order) (u : Bh (2*s.order) A)
    (a : A.Nonempty) (e : UniformZero s.avoid) : s.Eligible A :=
  ⟨h,smaller u (by omega),u.prepares,a,e⟩

lemma Eligible.available (a : s.Eligible B) (n : ℕ) : ∃ k, s.Accept n B k := by
  have supply (i : Ticket) :
      ∃ D : Set ℤ, D.Finite ∧ D.ncard ≤ 3 ∧
        (∀ x ∈ D, Permitted s.positive s.avoid x ∧ (s.limit n:ℤ)< |x|) ∧
        Bh s.order (B ∪ D) ∧ Need s.positive s.order (B ∪ D) i := by
    by_cases yes : Need s.positive s.order B i
    · exact ⟨∅,Set.finite_empty,by simp,by simp,by simpa using a.bh,by simpa⟩
    rcases i with ⟨z,p,k⟩
    unfold Need at yes
    dsimp only at yes
    push Not at yes
    obtain ⟨e,f,m⟩ := yes
    obtain ⟨D,r,l,t,y,w⟩ :=
      fresh_step a.rare a.bh a.nonempty a.order a.avoid e z m (s.limit n)
    exact ⟨D,r,l,fun x hx => ⟨⟨(t x hx).1,fun v => (t x hx).2.2 (f v)⟩,
      (t x hx).2.1⟩,y,fun _ _ => w⟩
  obtain ⟨D,f,g⟩ := supply (request n)
  obtain ⟨k,rfl⟩ := batch_onto f
  exact ⟨k,g⟩

lemma Eligible.spec (a : s.Eligible B) (n : ℕ) :
    (s.chooseBatch n B).ncard ≤ 3 ∧
      (∀ x ∈ s.chooseBatch n B, Permitted s.positive s.avoid x ∧
        (s.limit n:ℤ)< |x|) ∧
      Bh s.order (B ∪ s.chooseBatch n B) ∧
      Need s.positive s.order (B ∪ s.chooseBatch n B) (request n) :=
  leastIndex_good (a.available n)

lemma Eligible.segment (e : s.Eligible A) (n : ℕ) : s.Eligible (s.segmentAt A n) := by
  induction n with
  | zero => exact e
  | succ n ih =>
    rw [segmentAt]
    exact ⟨e.order,(ih.spec n).2.2.1,ih.rare.finite_add (batch_finite _),
      ih.nonempty.mono Set.subset_union_left,e.avoid⟩

lemma segment_mono (s : Plan) (A : Set ℤ) : Monotone (s.segmentAt A) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [segmentAt]
  exact Set.subset_union_left

lemma Eligible.fresh (e : s.Eligible A) (m : ℕ) (x : ℤ)
    (a : x ∈ s.segmentAt A (m+1)) (b : x ∉ s.segmentAt A m) :
    Permitted s.positive s.avoid x ∧ (s.limit m:ℤ)< |x| := by
  rw [segmentAt] at a
  exact ((e.segment m).spec m).2.1 _ (a.resolve_left b)

lemma Eligible.early (e : s.Eligible A) (n : ℕ) (x : ℤ)
    (b : ∀ m : ℕ, n≤m → |x| ≤ (s.limit m:ℤ)) :
    x ∈ s.output A ↔ x ∈ s.segmentAt A n := by
  refine ⟨?_,fun a => Set.mem_iUnion.mpr ⟨n,a⟩⟩
  intro a
  obtain ⟨m,h⟩ := Set.mem_iUnion.mp a
  induction m with
  | zero => exact s.segment_mono A (Nat.zero_le _) h
  | succ m ih =>
    by_cases l : m<n
    · exact s.segment_mono A l h
    apply ih
    by_contra f
    exact (e.fresh m _ h f).2.not_ge (b m (by omega))

end Plan

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

namespace Plan

variable {s : Plan} {A : Set ℤ}

lemma Eligible.count (a : s.Eligible A) (n : ℕ) :
    (s.segmentAt A n \ A).Finite ∧ (s.segmentAt A n \ A).ncard ≤ 3*n := by
  induction n with
  | zero => simp [segmentAt]
  | succ n ih =>
    have f : (s.chooseBatch n (s.segmentAt A n)).Finite := batch_finite _
    have sub : s.segmentAt A (n+1) \ A ⊆
        (s.segmentAt A n \ A) ∪ s.chooseBatch n (s.segmentAt A n) := by
      rw [segmentAt]
      rintro x ⟨u,v⟩
      exact u.imp (fun w => ⟨w,v⟩) id
    have fin := ih.1.union f
    refine ⟨fin.subset sub,(Set.ncard_le_ncard sub fin).trans ?_⟩
    rw [Nat.mul_succ]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add ih.2 ((a.segment n).spec n).1)

lemma Eligible.growth (a : s.Eligible A) :
    Growth A (s.output A) s.avoid s.positive s.radii := by
  refine ⟨Set.subset_iUnion (s.segmentAt A) 0,?_,?_⟩
  · rintro x ⟨h,u⟩
    obtain ⟨n,e⟩ := Set.mem_iUnion.mp h
    induction n with
    | zero => exact (u e).elim
    | succ n ih =>
      by_cases w : x ∈ s.segmentAt A n
      · exact ih w
      exact (a.fresh n _ e w).1
  intro n
  refine (Set.ncard_le_ncard ?_ (a.count n).1).trans (a.count n).2
  rintro x ⟨⟨t,w⟩,b⟩
  refine ⟨(a.early n x ?_).mp t,w⟩
  intro m l
  have r : s.radii n ≤ s.limit m :=
    le_trans (le_sup (f:=s.radii) (mem_range.mpr (by omega : n < m+1))) (le_max_right _ _)
  omega

theorem Eligible.correct (a : s.Eligible A) :
    Growth A (s.output A) s.avoid s.positive s.radii ∧ Bh s.order (s.output A) ∧
    UniqueSigns (s.output A) s.order ∧ (s.positive=false → UniqueSums (s.output A) s.order) := by
  have b := Bh.increasing (s.segment_mono A) (fun n => (a.segment n).bh)
  have w (i : Ticket) : Need s.positive s.order (s.output A) i := by
    obtain ⟨n,rfl⟩ := request_onto i
    exact Need.mono (Set.subset_iUnion (s.segmentAt A) (n+1)) _ ((a.segment n).spec n).2.2.2
  refine ⟨a.growth,b,?_,?_⟩
  · intro j k jp kp ord z
    refine ⟨?_,b.single ord⟩
    have t := w (z,j-1,k) (by dsimp;omega) (fun _ => kp)
    rwa [show j-1+1=j by omega] at t
  · intro ep
    apply cover_to_sum _ b
    intro z
    have t := w (z,s.order-1,0) (by dsimp;have := a.order;omega) (by simp [ep])
    rwa [show s.order-1+1=s.order by have := a.order;omega] at t

end Plan

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

/-! Supply all required sign types without displacing a single given term. -/

variable {A B E : Set ℤ} {h j k : ℕ} {pos : Bool}

theorem complete_rare (hh : 2 ≤ h) (bh : Bh h A) (small : Rare h A)
    (ne : A.Nonempty) (pos : Bool) (avoid : UniformZero E) (R : ℕ → ℕ) :
    ∃ B, Growth A B E pos R ∧ Bh h B ∧ UniqueSigns B h ∧
      (pos=false → UniqueSums B h) := by
  let s : Plan := ⟨h,pos,E,R⟩
  have a : s.Eligible A := ⟨hh,bh,small,ne,avoid⟩
  exact ⟨s.output A,a.correct⟩

theorem complete_higher (hh : 2 ≤ h) (bh : Bh (2*h) A)
    (ne : A.Nonempty) (pos : Bool) (avoid : UniformZero E) (R : ℕ → ℕ) :
    ∃ B, Growth A B E pos R ∧ Bh h B ∧ UniqueSigns B h ∧
      (pos=false → UniqueSums B h) :=
  complete_rare hh (fun _ _ p q k l => bh p q k (by omega)) bh.prepares ne pos avoid R

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

variable {A B E : Set ℤ} {h m : ℕ}

lemma singleton_bh (x : ℤ) (h : ℕ) : Bh h {x} := by
  intro u v p q c _ _
  rw [Multiset.eq_replicate_of_mem (a:=x) (s:=u) (fun y hy => p y hy),
      Multiset.eq_replicate_of_mem (a:=x) (s:=v) (fun y hy => q y hy), c]

def Positive (A : Set ℤ) : Prop := ∀ x ∈ A, 0<x

lemma Growth.pos {R : ℕ → ℕ} (g : Growth A B E true R) (a : Positive A) : Positive B := by
  intro x hx
  by_cases e : x ∈ A
  · exact a x e
  exact (g.permit x ⟨hx,e⟩).2 rfl

lemma UniqueSigns.full (s : UniqueSigns A h) : AllSplits A h :=
  fun _ _ jp kp v z => (s jp kp v z).1

/-- The obstruction already prohibits all extensions at the lower order.
Every lower-order sign type misses almost every integer. -/
theorem critical_seed (hm : 2≤m) :
    ∃ A : Set ℤ, Positive A ∧ A.Infinite ∧ Bh (2*m-1) A ∧ MaximalBh m A ∧
      (∀ j k : ℕ, j+k=m → UniformZero (signs A j k)) := by
  let h := 2*m-1
  have hh : 2≤h := by unfold h;omega
  obtain ⟨A,g,b,s,_⟩ := complete_rare hh (singleton_bh 1 h) (Rare.finite (Set.finite_singleton _))
    (Set.singleton_nonempty _) true UniformZero.empty (fun _ => 0)
  have inf := AllSplits.infinite s.full hh
  exact ⟨A,g.pos (by simp [Positive]),inf,b,
    AllSplits.maximal s.full hh b (by unfold h;omega) (by unfold h;omega),
    fun j k e => sparse_lower_forms b inf (by unfold h;omega)⟩

/-- A positive completion at order m requires all mixed types and uniqueness
of sums of length m. -/
def Completes (m : ℕ) (A B : Set ℤ) : Prop :=
  A ⊆ B ∧ Positive B ∧ Bh m B ∧ UniqueSigns B m

def UniversalSigns (h m : ℕ) : Prop :=
  ∀ A : Set ℤ, A.Infinite → Positive A → Bh h A → ∃ B, Completes m A B

def UniversalSums (h m : ℕ) : Prop :=
  ∀ A : Set ℤ, A.Infinite → Bh h A → ∃ B, A ⊆ B ∧ UniqueSums B m

lemma UniqueSums.bh (u : UniqueSums B m) (ne : B.Nonempty) : Bh m B := by
  intro v w p q c l e
  obtain ⟨x,t⟩ := ne
  let r := Multiset.replicate (m-v.card) x
  have pr : Uses B r := uses_replicate _ t
  have cr : r.card=m-v.card := by simp [r]
  apply add_right_cancel (b:=r)
  apply (u (v.sum+r.sum)).unique
  · exact ⟨uses_add.mpr ⟨p,pr⟩,by rw [Multiset.card_add,cr];omega,Multiset.sum_add _ _⟩
  exact ⟨uses_add.mpr ⟨q,pr⟩,by rw [Multiset.card_add,cr];omega,by rw [Multiset.sum_add,e]⟩

theorem universal_signs_iff (hm : 2≤m) : UniversalSigns h m ↔ 2*m ≤ h := by
  constructor
  · intro all
    by_contra! l
    obtain ⟨A,p,w,b,maxi,z⟩ := critical_seed hm
    obtain ⟨B,⟨ab,_,u,s⟩⟩ := all A w p (smaller b (by omega))
    have ba := maxi.2 B ab u
    obtain ⟨t,_,n⟩ := (z 1 (m-1) (by omega)).misses 1
    exact n ((s.full (j:=1) (k:=m-1) (by decide) (by omega) (by omega) t).mono ba)
  · intro l A inf pos b
    obtain ⟨B,g,p,s,_⟩ := complete_higher hm (smaller b l) inf.nonempty true UniformZero.empty
      (fun _ => 0)
    exact ⟨B,g.sub,g.pos pos,p,s⟩

theorem universal_sums_iff (hm : 2≤m) : UniversalSums h m ↔ 2*m ≤ h := by
  constructor
  · intro all
    by_contra! l
    obtain ⟨A,_,w,b,maxi,z⟩ := critical_seed hm
    obtain ⟨B,ab,s⟩ := all A w (smaller b (by omega))
    have ba := maxi.2 B ab (s.bh (w.nonempty.mono ab))
    obtain ⟨t,_,n⟩ := (z m 0 (by omega)).misses 1
    obtain ⟨u,⟨p,c,e⟩,_⟩ := s t
    exact n ⟨(u,0),Uses.mono p ba,uses_empty,c,rfl,by simp [e]⟩
  · intro l A inf b
    obtain ⟨B,g,_,_,u⟩ := complete_higher hm (smaller b l) inf.nonempty false UniformZero.empty
      (fun _ => 0)
    exact ⟨B,g.sub,u rfl⟩

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

/-! Translation to the literal definition of perfect differences. -/

variable {A B E : Set ℤ} {h : ℕ} {x y a b d : ℤ}

/-- This is the Sidon condition on integer sets, allowing equal summands. -/
def Sidon (A : Set ℤ) : Prop :=
  ∀ ⦃a b c d : ℤ⦄, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
    a+b=c+d → a=c ∨ a=d

def Difference (A : Set ℤ) (d : ℤ) : Prop := ∃ x : ℤ, x ∈ A ∧ x+d ∈ A

def Perfect (A : Set ℤ) : Prop :=
  Positive A ∧ ∀ d : ℤ, 0<d → ∃! x : ℤ, x ∈ A ∧ x+d ∈ A

lemma one_mem : Uses A {x} ↔ x ∈ A := by simp [Uses]

lemma two_mem : Uses A {x,y} ↔ x ∈ A ∧ y ∈ A := by simp [Uses]

lemma Bh.sidon (bh : Bh 2 A) : Sidon A := by
  intro a b c d p q r s e
  have w : ({a,b} : Bag) = {c,d} :=
    bh (two_mem.mpr ⟨p,q⟩) (two_mem.mpr ⟨r,s⟩) (by simp) (by simp) (by simpa)
  have ha : a ∈ ({c,d} : Bag) := by rw [←w];simp
  simpa using ha

lemma Sidon.bh (s : Sidon A) : Bh 2 A := by
  intro u v p q c l t
  interval_cases k : u.card
  · have a : v.card=0 := by omega
    rw [Multiset.card_eq_zero.mp k,Multiset.card_eq_zero.mp a]
  · obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp k
    obtain ⟨y,rfl⟩ := Multiset.card_eq_one.mp (by omega : v.card=1)
    simp at t
    rw [t]
  · have n : v.card=2 := by omega
    obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp k
    obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp n
    obtain ⟨pa,pb⟩ := two_mem.mp p
    obtain ⟨px,py⟩ := two_mem.mp q
    have eq : a+b=x+y := by simpa using t
    rcases s pa pb px py eq with i|i
    · rw [i,show b=y by omega]
    rw [i,show b=x by omega,Multiset.pair_comm]

lemma Sidon.unique (s : Sidon A) (pos : 0<d)
    (u : Difference A d) : ∃! x : ℤ, x ∈ A ∧ x+d ∈ A := by
  obtain ⟨x,a,b⟩ := u
  refine ⟨x,⟨a,b⟩,?_⟩
  rintro y ⟨c,e⟩
  have p := s c b a e (by omega)
  omega

lemma Perfect.sidon (p : Perfect A) : Sidon A := by
  intro a b c d x y z w t
  rcases lt_trichotomy a c with l|l|l
  · have e := (p.2 (c-a) (by omega)).unique ⟨x,show a+(c-a) ∈ A by rwa [show a+(c-a)=c by omega]⟩
      ⟨w,show d+(c-a) ∈ A by rwa [show d+(c-a)=b by omega]⟩
    exact Or.inr e
  · exact Or.inl l
  · have e := (p.2 (a-c) (by omega)).unique ⟨z,show c+(a-c) ∈ A by rwa [show c+(a-c)=a by omega]⟩
      ⟨y,show b+(a-c) ∈ A by rwa [show b+(a-c)=d by omega]⟩
    omega

lemma difference_iff : Difference A d ↔ Covers A 1 1 d := by
  constructor
  · rintro ⟨x,a,b⟩
    exact ⟨({x+d},{x}),one_mem.mpr b,one_mem.mpr a,by simp,by simp,by simp⟩
  · rintro ⟨⟨u,v⟩,p,q,c,n,e⟩
    dsimp at *
    obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp c
    obtain ⟨b,rfl⟩ := Multiset.card_eq_one.mp n
    simp at e
    exact ⟨b,one_mem.mp q,by rw [show b+d=a by omega];exact one_mem.mp p⟩

lemma perfect_iff : Perfect A ↔ Positive A ∧ Bh 2 A ∧ UniqueSigns A 2 := by
  constructor
  · intro p
    have bh := p.sidon.bh
    refine ⟨p.1,bh,?_⟩
    intro j k jp kp e z
    refine ⟨?_,bh.single e⟩
    rw [show j=1 by omega,show k=1 by omega,←difference_iff]
    rcases lt_trichotomy z 0 with l|rfl|l
    · obtain ⟨a,⟨b,c⟩,_⟩ := p.2 (-z) (by omega)
      exact ⟨a+ -z,c,by simpa⟩
    · obtain ⟨a,⟨b,_⟩,_⟩ := p.2 1 (by decide)
      exact ⟨a,b,by simpa⟩
    exact (p.2 z l).exists
  · rintro ⟨p,b,s⟩
    exact ⟨p,fun d l => b.sidon.unique l
      (difference_iff.mpr (s (j:=1) (k:=1) (by decide) (by decide) rfl d).1)⟩

/-- Every infinite set of positive integers of the indicated order can
be extended to a perfect difference set exactly at orders four and above. -/
theorem perfect_threshold :
    (∀ A : Set ℤ, A.Infinite → Positive A → Bh h A →
      ∃ B : Set ℤ, A ⊆ B ∧ Positive B ∧
        ∀ d : ℤ, 0<d → ∃! x : ℤ, x ∈ B ∧ x+d ∈ B) ↔ 4 ≤ h := by
  rw [show 4=2*2 by rfl,←universal_signs_iff (by decide : 2≤2)]
  change (∀ A : Set ℤ, A.Infinite → Positive A → Bh h A →
    ∃ B : Set ℤ, A ⊆ B ∧ Perfect B) ↔ _
  simp only [perfect_iff,UniversalSigns,Completes]

end OrderCompletion
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! Positive integer sets with unique differences. -/

def Positive (A : Set ℤ) : Prop := ∀ ⦃x : ℤ⦄, x ∈ A → 0 < x

def Sidon (A : Set ℤ) : Prop :=
  ∀ ⦃a b c d : ℤ⦄, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
    a+b=c+d → a=c ∨ a=d

def Gap (A : Set ℤ) (d : ℤ) : Prop := ∃ x : ℤ, x ∈ A ∧ x+d ∈ A

def Perfect (A : Set ℤ) : Prop :=
  Positive A ∧ ∀ d : ℤ, 0<d → ∃! x : ℤ, x ∈ A ∧ x+d ∈ A

def Extendible (A : Set ℤ) : Prop := ∃ B : Set ℤ, A ⊆ B ∧ Perfect B

variable {A B : Set ℤ} {u v z d R : ℤ}

lemma Gap.mono (a : Gap A d) (s : A ⊆ B) : Gap B d := by
  obtain ⟨x,u,v⟩ := a
  exact ⟨x,s u,s v⟩

lemma Sidon.down (a : Sidon A) (s : B ⊆ A) : Sidon B :=
  fun _ _ _ _ p q r t => a (s p) (s q) (s r) (s t)

lemma Sidon.unique (s : Sidon A) (pos : 0<d)
    (w : Gap A d) : ∃! x : ℤ, x ∈ A ∧ x+d ∈ A := by
  obtain ⟨x,a,b⟩ := w
  refine ⟨x,⟨a,b⟩,?_⟩
  rintro y ⟨c,e⟩
  have p := s c b a e (by omega)
  omega

lemma Perfect.sidon (p : Perfect A) : Sidon A := by
  intro a b c d x y z w t
  rcases lt_trichotomy a c with l|l|l
  · have e := (p.2 (c-a) (by omega)).unique ⟨x,show a+(c-a) ∈ A by rwa [show a+(c-a)=c by omega]⟩
      ⟨w,show d+(c-a) ∈ A by rwa [show d+(c-a)=b by omega]⟩
    exact Or.inr e
  · exact Or.inl l
  · have e := (p.2 (a-c) (by omega)).unique ⟨z,show c+(a-c) ∈ A by rwa [show c+(a-c)=a by omega]⟩
      ⟨y,show b+(a-c) ∈ A by rwa [show b+(a-c)=d by omega]⟩
    omega

lemma Sidon.add (s : Sidon A) (one : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, z+a≠b+c)
    (two : ∀ b ∈ A, ∀ c ∈ A, z+z≠b+c) : Sidon (insert z A) := by
  have hit {x y w : ℤ} (i : x ∈ insert z A) (j : y ∈ insert z A)
      (k : w ∈ insert z A) (e : z+x=y+w) : z=y ∨ z=w := by
    rcases j with rfl|j
    · exact Or.inl rfl
    rcases k with rfl|k
    · exact Or.inr rfl
    rcases i with rfl|i
    · exact (two _ j _ k e).elim
    exact (one _ i _ j _ k e).elim
  intro a b c d p q r t e
  by_cases i : a=z
  · subst a;exact hit q r t e
  by_cases j : b=z
  · have h := hit p r t (by omega)
    omega
  by_cases k : c=z
  · have h := hit t p q (by omega)
    omega
  by_cases l : d=z
  · have h := hit r p q (by omega)
    omega
  exact s ((Set.mem_insert_iff.mp p).resolve_left i) ((Set.mem_insert_iff.mp q).resolve_left j)
    ((Set.mem_insert_iff.mp r).resolve_left k) ((Set.mem_insert_iff.mp t).resolve_left l) e

def Within (A : Set ℤ) (R : ℤ) : Prop := ∀ x ∈ A, 0<x ∧ x≤R

def pair (R d : ℤ) : Set ℤ := {10*R,10*R+d}
def pins (R : ℤ) : Set ℤ := {10*R,30*R}
def tip (R z : ℤ) := 40*R-z
def lock (R z : ℤ) : Set ℤ := insert (tip R z) (pins R)

lemma Sidon.far (s : Sidon A) (a : Within A R) (b : 2*R<z) : Sidon (insert z A) := by
  apply s.add
  · intro i ip j jp k kp
    have := a _ ip
    have := a _ jp
    have := a _ kp
    omega
  intro i ip j jp
  have := a _ ip
  have := a _ jp
  omega

lemma pair_gap (R d : ℤ) : Gap (pair R d) d :=
  ⟨10*R,by simp [pair],by simp [pair]⟩

lemma Sidon.add_pair (s : Sidon A) (a : Within A R) (pd : 0<d) (le : d≤R)
    (no : ¬Gap A d) : Sidon (A ∪ pair R d) := by
  rw [pair,Set.union_insert,Set.union_singleton,Set.insert_comm]
  apply (s.far a (show 2*R<10*R by omega)).add
  · intro i hi j hj k hk
    simp only [Set.mem_insert_iff] at hi hj hk
    rcases hi with rfl|hi <;> rcases hj with rfl|hj <;> rcases hk with rfl|hk
    all_goals
      try have vi := a _ hi
      try have vj := a _ hj
      try have vk := a _ hk
      intro t
      first | omega | exact no ⟨i,hi,by rwa [show i+d=k by omega]⟩ |
        exact no ⟨i,hi,by rwa [show i+d=j by omega]⟩
  intro i hi j hj
  have f (x) (hx : x ∈ insert (10*R) A) : x ≤ 10*R := by
    rcases hx with rfl|hx
    · exact le_rfl
    have := a _ hx;omega
  have := f i hi
  have := f j hj
  omega


lemma Sidon.add_pins (s : Sidon A) (a : Within A R) (r : 0<R) :
    Sidon (A ∪ pins R) := by
  rw [pins,Set.union_insert,Set.union_singleton,Set.insert_comm]
  apply (s.far a (show 2*R<10*R by omega)).far (R:=10*R) _ (by omega)
  intro x hx
  rcases hx with rfl|hx
  · omega
  have := a _ hx;omega

lemma Sidon.add_lock (s : Sidon A) (a : Within A R) (p : 0<z) (q : z≤R)
    (miss : z ∉ A) : Sidon (A ∪ lock R z) := by
  rw [lock,Set.union_insert]
  apply (s.add_pins a (by omega)).add
  · intro i hi j hj k hk
    simp only [Set.mem_union,pins,Set.mem_insert_iff,Set.mem_singleton_iff,tip] at *
    rcases hi with hi|rfl|rfl <;> rcases hj with hj|rfl|rfl <;> rcases hk with hk|rfl|rfl
    all_goals
      try have vi := a _ hi
      try have vj := a _ hj
      try have vk := a _ hk
      first | omega | intro; exact miss (by rwa [show z=i by omega])
  intro i hi j hj
  have f (x) (hx : x ∈ A ∪ pins R) : x ≤ 30*R := by
    simp only [Set.mem_union,pins,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with hx|rfl|rfl
    · have := a _ hx;omega
    all_goals omega
  have := f i hi
  have := f j hj
  unfold tip
  omega

lemma Sidon.locked (s : Sidon A) (r : 0<R) (q : z≤R) (sub : lock R z ⊆ A) : z ∉ A := by
  intro hz
  have u : 10*R ∈ A := sub (by simp [lock,pins])
  have v : 30*R ∈ A := sub (by simp [lock,pins])
  have w : 40*R-z ∈ A := sub (by simp [lock,tip])
  have := s hz w u v (by omega)
  omega

end SidonTrees
end


noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! Four separated intervals per index. Their internal distances encode
a level, an exclusion, a missing integer, and an ordinary distance. -/

/-- The finite initial portion and all the later scales may be prescribed.
The bound on the initial points makes this set automatically finite. -/
class Layout where
  initial : Set ℤ
  radius : ℕ → ℤ
  sidon : Sidon initial
  bound : Within initial (radius 0)
  start : 0 < radius 0
  grow : ∀ n : ℕ, 100 * radius n ≤ radius (n+1)

abbrev standard : Layout where
  initial := ∅
  radius := fun k => 100^k
  sidon := fun _ _ _ _ p => p.elim
  bound := fun _ p => p.elim
  start := by decide
  grow := fun n => by rw [pow_succ,mul_comm]

variable [Layout]

def origin := Layout.initial
def scale (s : ℕ) : ℤ := Layout.radius s

lemma scale_bound (s : ℕ) : (s:ℤ)+1 ≤ scale s := by
  induction s with
  | zero => exact Layout.start
  | succ i ih =>
    have e : 100*scale i ≤ scale (i+1) := Layout.grow i
    omega

lemma scale_pos (s : ℕ) : 0 < scale s := by have := scale_bound s;omega

lemma scale_mono {s t : ℕ} (e : s≤t) : scale s ≤ scale t := by
  refine monotone_nat_of_le_succ (f:=scale) ?_ e
  intro i
  have f : 100*scale i ≤ scale (i+1) := Layout.grow i
  have := scale_pos i
  omega

lemma origin_small {x : ℤ} (u : x ∈ origin) (s : ℕ) : 0<x ∧ x≤scale s :=
  ⟨(Layout.bound x u).1,(Layout.bound x u).2.trans (scale_mono (Nat.zero_le s))⟩

lemma apart {s t : ℕ} (e : s<t) : 100*scale s ≤ scale t :=
  le_trans (Layout.grow s) (scale_mono e)

lemma scale_injective : Function.Injective scale := by
  intro s t e
  rcases lt_trichotomy s t with h|h|h
  · have := apart h;have := scale_pos s;omega
  · exact h
  · have := apart h;have := scale_pos t;omega

def Band (s : ℕ) (x : ℤ) : Prop := 9*scale s ≤ x ∧ x ≤ 50*scale s

variable {i j k n s t : ℕ} {x y d z R : ℤ}

lemma Band.earlier (h : Band s x) (e : s<t) : x ≤ scale t := by
  have := apart e;have := scale_pos s;unfold Band at h;omega

lemma Band.positive (h : Band s x) : 0 < x := by
  have := scale_pos s;unfold Band at h;omega

lemma Band.tag (a : Band s x) (b : Band t x) : s=t := by
  rcases lt_trichotomy s t with h|h|h
  · have := a.earlier h;have := scale_pos t;unfold Band at b;omega
  · exact h
  · have := b.earlier h;have := scale_pos s;unfold Band at a;omega

lemma Band.not_scale (a : Band s x) (t : ℕ) : x ≠ scale t := by
  have := scale_pos s
  rcases lt_or_ge s t with h|h
  · have := apart h;unfold Band at a;omega
  have := scale_mono h;unfold Band at a;omega

def level (n : ℕ) : ℕ := (Nat.unpair n).1
def label (n : ℕ) : ℤ := scale (4*n)
def key (n : ℕ) : ℤ := 10 * scale (4*n)
def mark (i : ℕ) : Set ℤ := pair (scale (4*i)) (label (level i))
def switch (i : ℕ) := tip (scale (4*i+1)) (key i)
def gates (i : ℕ) := lock (scale (4*i+1)) (key i)
def guardSet (i : ℕ) := lock (scale (4*i+2)) (i+1)
def offer (i : ℕ) := pair (scale (4*i+3)) (i+1)
def regular (d : ℤ) : Prop := ∀ n, d ≠ label n

lemma label_pos (n : ℕ) : 0<label n := scale_pos _
lemma label_le (i : ℕ) : label (level i) ≤ scale (4*i) :=
  scale_mono (Nat.mul_le_mul_left _ (Nat.unpair_left_le _))

lemma key_pos (n : ℕ) : 0<key n := by unfold key;have := scale_pos (4*n);omega
lemma key_le (n : ℕ) : key n ≤ scale (4*n+1) := by
  unfold key;have := apart (show 4*n<4*n+1 by omega);have := scale_pos (4*n);omega

lemma guard_le (n : ℕ) : (n:ℤ)+1 ≤ scale (4*n+2) := by
  have := scale_bound (4*n+2);omega

lemma offer_le (n : ℕ) : (n:ℤ)+1 ≤ scale (4*n+3) := by
  have := scale_bound (4*n+3);omega

lemma label_inj : Function.Injective label := by
  intro u v h
  have e : 4*u=4*v := scale_injective h
  omega

lemma key_band (i : ℕ) : Band (4*i) (key i) := by
  unfold Band key;have := scale_pos (4*i);omega

lemma clash_band (e : i<j) : Band (4*j) (key j-key i) := by
  have u := (key_band i).earlier (show 4*i<4*j by omega)
  have := key_pos i
  have := scale_pos (4*j)
  unfold Band
  unfold key at *
  omega

lemma mem_mark : x ∈ mark i ↔ x=key i ∨ x=key i+label (level i) := by
  simp [mark,pair,key]

lemma key_mark (i : ℕ) : key i ∈ mark i := mem_mark.mpr (.inl rfl)

lemma key_only (a : key i ∈ mark j) : i=j := by
  have v := mem_mark.mp a
  have := label_le j
  have := label_pos (level j)
  have := scale_pos (4*j)
  have q : Band (4*j) (key i) := by unfold Band key at *;omega
  have := (key_band i).tag q
  omega


omit [Layout] in
lemma pair_bound (p : 0<d) (l : d≤R) (a : x ∈ pair R d) : 10*R ≤ x ∧ x ≤ 50*R := by
  simp only [pair,Set.mem_insert_iff,Set.mem_singleton_iff] at a
  omega

omit [Layout] in
lemma lock_bound (p : 0<z) (l : z≤R) (a : x ∈ lock R z) : 10*R ≤ x ∧ x ≤ 50*R := by
  simp only [lock,tip,pins,Set.mem_insert_iff,Set.mem_singleton_iff] at a
  omega

omit [Layout] in
lemma pair_internal (p : 0<d) (a : x ∈ pair R d) (b : y ∈ pair R d) (xy : x<y) :
    x=10*R ∧ y-x=d := by
  simp only [pair,Set.mem_insert_iff,Set.mem_singleton_iff] at a b
  omega

lemma lock_internal (p : 0<z) (l : z≤scale s)
    (a : x ∈ lock (scale s) z) (b : y ∈ lock (scale s) z) (xy : x<y) : Band s (y-x) := by
  simp only [lock,tip,pins,Set.mem_insert_iff,Set.mem_singleton_iff] at a b
  unfold Band
  omega

end SidonTrees
end




noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! The possible positions of marks, before filling any distances. -/

variable [Layout]

def Place (S : Set ℕ) (k : ℕ) (x : ℤ) : Prop :=
  (∃ i : ℕ, k=4*i ∧ i ∈ S ∧ x ∈ mark i) ∨
  (∃ i : ℕ, k=4*i+1 ∧ x ∈ gates i) ∨
  (∃ i : ℕ, k=4*i+2 ∧ x ∈ guardSet i) ∨
  (∃ i : ℕ, k=4*i+3 ∧ regular (i+1) ∧ x ∈ offer i)

def Past (S : Set ℕ) (t : ℕ) : Set ℤ := origin ∪ {x | ∃ k<t, Place S k x}
def Located (S : Set ℕ) : Set ℤ := origin ∪ {x | ∃ k, Place S k x}
def World : Set ℤ := Located Set.univ

variable {S : Set ℕ} {i j n k s t : ℕ} {x y z : ℤ} {B : Set ℤ}

lemma Place.mark_iff : Place S (4*i) x ↔ i ∈ S ∧ x ∈ mark i := by
  constructor
  · rintro (⟨j,e,a⟩|⟨j,e,_⟩|⟨j,e,_⟩|⟨j,e,_⟩)
    · rwa [show i=j by omega]
    all_goals omega
  exact fun h => Or.inl ⟨i,rfl,h⟩

lemma Place.gates_iff : Place S (4*i+1) x ↔ x ∈ gates i := by
  constructor
  · rintro (⟨j,e,_⟩|⟨j,e,a⟩|⟨j,e,_⟩|⟨j,e,_⟩)
    · omega
    · rwa [show i=j by omega]
    all_goals omega
  exact fun h => Or.inr (Or.inl ⟨i,rfl,h⟩)

lemma Place.guard_iff : Place S (4*i+2) x ↔ x ∈ guardSet i := by
  constructor
  · rintro (⟨j,e,_⟩|⟨j,e,_⟩|⟨j,e,a⟩|⟨j,e,_⟩)
    · omega
    · omega
    · rwa [show i=j by omega]
    omega
  exact fun h => Or.inr (Or.inr (Or.inl ⟨i,rfl,h⟩))

lemma Place.offer_iff : Place S (4*i+3) x ↔ regular (i+1) ∧ x ∈ offer i := by
  constructor
  · rintro (⟨j,e,_⟩|⟨j,e,_⟩|⟨j,e,_⟩|⟨j,e,a⟩)
    · omega
    · omega
    · omega
    rwa [show i=j by omega]
  exact fun h => Or.inr (Or.inr (Or.inr ⟨i,rfl,h⟩))

lemma Place.bound (a : Place S k x) : 10*scale k ≤ x ∧ x ≤ 50*scale k := by
  rcases a with ⟨i,rfl,_,m⟩|⟨i,rfl,m⟩|⟨i,rfl,m⟩|⟨i,rfl,_,m⟩
  · exact pair_bound (label_pos _) (label_le i) m
  · exact lock_bound (key_pos i) (key_le i) m
  · exact lock_bound (by omega : 0<(i:ℤ)+1) (guard_le i) m
  exact pair_bound (by omega : 0<(i:ℤ)+1) (offer_le i) m

lemma Place.band (a : Place S k x) : Band k x := by
  have := a.bound;have := scale_pos k;unfold Band;omega

lemma Place.world (a : Place S k x) : x ∈ World := by
  refine Or.inr ⟨k,?_⟩
  rcases a with ⟨i,rfl,_,m⟩|m
  · exact Or.inl ⟨i,rfl,Set.mem_univ _,m⟩
  exact Or.inr m

lemma key_world (i : ℕ) : key i ∈ World :=
  Or.inr ⟨4*i,Place.mark_iff.mpr ⟨Set.mem_univ _,key_mark i⟩⟩

lemma world_pos : Positive World := by
  rintro x (u|⟨k,a⟩)
  · exact (origin_small u 0).1
  exact a.band.positive

lemma Past.small (S : Set ℕ) (t : ℕ) : Within (Past S t) (scale t) := by
  rintro x (u|⟨k,l,a⟩)
  · exact origin_small u t
  exact ⟨a.band.positive,a.band.earlier l⟩

lemma Past.skip : Past S t ⊆ Past S (t+1) := by
  rintro x (h|⟨k,l,a⟩)
  · exact Or.inl h
  exact Or.inr ⟨k,by omega,a⟩

lemma Past.located : Past S t ⊆ Located S := by
  rintro x (h|⟨k,_,a⟩)
  · exact Or.inl h
  exact Or.inr ⟨k,a⟩

lemma Located.world : Located S ⊆ World := by
  rintro x (h|⟨_,a⟩)
  · exact Or.inl h
  exact a.world

lemma Past.push (b : B ⊆ Past S t) {D : Set ℤ} (p : ∀ x ∈ D, Place S t x) :
    B ∪ D ⊆ Past S (t+1) := by
  rintro x (a|d)
  · exact Past.skip (b a)
  exact Or.inr ⟨t,by omega,p x d⟩

lemma Place.above (a : Place S s x) (u : y ∈ origin) : y < x := by
  have := origin_small u s
  have := a.bound
  omega

lemma Place.above_band (a : Place S s x) (u : y ∈ origin) : Band s (x-y) := by
  have := origin_small u s
  have := a.bound
  unfold Band
  omega

lemma Place.le (a : Place S s x) (b : Place S t y) (e : x<y) : s≤t := by
  by_contra! n
  have := b.band.earlier n;have := a.bound;have := scale_pos s
  omega

lemma Place.distinct (a : Place S s x) (b : Place S t y) (l : s<t) : Band t (y-x) := by
  have := a.band.earlier l;have := b.bound;have := a.band.positive
  unfold Band
  omega

lemma Place.internal (a : Place S t x) (b : Place S t y) (lt : x<y) :
    (∃ i, t=4*i ∧ i ∈ S ∧ x=key i ∧ y-x=label (level i)) ∨
    (∃ i : ℕ, t=4*i+3 ∧ regular (i+1) ∧ y-x=i+1) ∨
    (Band t (y-x) ∧ ∀ i, t≠4*i) := by
  rcases a with ⟨i,rfl,m,h⟩|⟨i,rfl,h⟩|⟨i,rfl,h⟩|⟨i,rfl,m,h⟩
  · exact Or.inl ⟨i,rfl,m,pair_internal (label_pos _) h (Place.mark_iff.mp b).2 lt⟩
  · exact Or.inr (Or.inr ⟨lock_internal (key_pos _) (key_le i) h (Place.gates_iff.mp b) lt,
      fun _ => by omega⟩)
  · exact Or.inr (Or.inr ⟨lock_internal (by omega : 0<(i:ℤ)+1) (guard_le i) h
      (Place.guard_iff.mp b) lt,fun _ => by omega⟩)
  exact Or.inr (Or.inl ⟨i,rfl,m,(pair_internal (by omega : 0<(i:ℤ)+1) h
    (Place.offer_iff.mp b).2 lt).2⟩)

end SidonTrees
end


noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! A level distance can only be supplied at that level. The difference
of the lower endpoints of two different levels has just one other
possible source, the pair offered at that distance. -/

abbrev Conflict := ℕ → ℕ → Prop

structure Compatible (C : Conflict) (S : Set ℕ) : Prop where
  unique : ∀ ⦃i j : ℕ⦄, i ∈ S → j ∈ S → level i = level j → i=j
  allow : ∀ ⦃i j : ℕ⦄, i ∈ S → j ∈ S → i<j → ¬ C i j

def CompleteChoice (C : Conflict) (T : Set ℕ) : Prop :=
  ∃ S ⊆ T, Compatible C S ∧ ∀ n : ℕ, ∃ i ∈ S, level i=n

variable [Layout]

def compulsory (C : Conflict) (d : ℤ) : Prop :=
  ∃ i j : ℕ, i<j ∧ level i ≠ level j ∧ C i j ∧ d=key j-key i

variable {S : Set ℕ} {i j n s t : ℕ} {x y d : ℤ} {C : Conflict} {B : Set ℤ}

lemma compulsory.regular (h : compulsory C d) : regular d := by
  obtain ⟨i,j,h,_,_,rfl⟩ := h
  exact fun _ => (clash_band h).not_scale _

lemma Place.level_gap (a : Place S s x) (b : Place S t y) (d : y-x=label n) :
    ∃ i, t=4*i ∧ i ∈ S ∧ x=key i ∧ level i=n := by
  have p := label_pos n
  have e : x<y := by omega
  rcases (a.le b e).eq_or_lt with rfl|l
  · rcases a.internal b e with ⟨i,r,h,u,v⟩|⟨i,_,r,v⟩|⟨g,_⟩
    · exact ⟨i,r,h,u,label_inj (v.symm.trans d)⟩
    · exact (r n (v.symm.trans d)).elim
    exact (g.not_scale _ d).elim
  exact ((a.distinct b l).not_scale _ d).elim

lemma Located.gap (a : x ∈ Located S) (b : x+label n ∈ Located S) :
    ∃ i, i ∈ S ∧ x=key i ∧ level i=n ∧ Place S (4*i) (x+label n) := by
  have p := (world_pos (Located.world a))
  rcases b with u|⟨t,w⟩
  · have e : x+label n ≤ label n := (origin_small u (4*n)).2
    omega
  rcases a with u|⟨s,v⟩
  · exact ((w.above_band u).not_scale (4*n) (by rw [add_sub_cancel_left];rfl)).elim
  obtain ⟨i,rfl,k,u,r⟩ := v.level_gap w (n:=n) (by omega)
  exact ⟨i,k,u,r,w⟩

lemma world_level (a : x ∈ World) (b : x+label n ∈ World) :
    ∃ i, x=key i ∧ level i=n := by
  obtain ⟨i,_,u,r,_⟩ := Located.gap a b
  exact ⟨i,u,r⟩

lemma Place.before (a : Place S s x) (p : x ∈ Past S t) : s<t := by
  rcases p with h|⟨k,l,u⟩
  · exact (lt_irrefl x (a.above h)).elim
  rwa [a.band.tag u.band]

lemma no_label_shift (e : level i ≠ level j) : key i+label (level j) ∉ World := by
  intro a
  obtain ⟨k,r,q⟩ := world_level (key_world i) a
  have hi : key i ∈ mark k := by rw [r];exact key_mark _
  exact e ((congrArg level (key_only hi)).trans q)

lemma Compatible.fresh (c : Compatible C S) (e : i ∈ S) (sub : B ⊆ Past S (4*i)) :
    ¬Gap B (label (level i)) := by
  rintro ⟨x,a,b⟩
  obtain ⟨j,m,_,w,t⟩ := Located.gap (Past.located (sub a)) (Past.located (sub b))
  have := t.before (sub b)
  have := c.unique m e w
  omega

lemma Place.chosen (u : Place S s (key i)) : i ∈ S := by
  have := u.band.tag (key_band i)
  subst s
  exact (Place.mark_iff.mp u).1

lemma Located.chosen (u : key i ∈ Located S) : i ∈ S := by
  rcases u with a|⟨_,r⟩
  · have := origin_small a (4*i)
    have := key_band i
    unfold Band at *
    omega
  exact r.chosen

lemma Compatible.available (c : Compatible C S)
    (d : compulsory C (n+1)) (sub : B ⊆ Past S (4*n+3)) : ¬Gap B (n+1) := by
  rintro ⟨x,a,b⟩
  obtain ⟨i,j,l,v,w,eq⟩ := d
  have z := Past.located (sub a)
  have h : x < x+((n:ℤ)+1) := by omega
  have band : Band (4*j) (x+((n:ℤ)+1)-x) := by
    rw [show x+((n:ℤ)+1)-x=key j-key i by omega]
    exact clash_band l
  rcases sub b with h'|⟨t,o,q⟩
  · have := origin_small h' (4*j)
    have := world_pos (Located.world z)
    unfold Band at band
    omega
  have tt : t=4*j := by
    rcases z with h'|⟨s,u⟩
    · exact (q.above_band h').tag band
    rcases (u.le q h).eq_or_lt with rfl|lt
    · rcases u.internal q h with ⟨k,_,_,_,m⟩|⟨k,tg,_,g⟩|⟨a,z'⟩
      · exact (band.not_scale _ m).elim
      · omega
      exact (z' _ (a.tag band)).elim
    exact (u.distinct q lt).tag band
  subst t
  obtain ⟨js,u'⟩ := Place.mark_iff.mp q
  rcases mem_mark.mp u' with y|y
  · have ex : x=key i := by omega
    subst x
    exact c.allow (Located.chosen z) js l w
  exact no_label_shift v (by rw [show key i+label (level j)=x by omega];exact Located.world z)

end SidonTrees
end


noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! Extension along a compatible selection. Every unreserved distance
is considered, whether or not it was used to impose a conflict. -/

variable [Layout]

def anchors (i : ℕ) := pins (scale (4*i+1))

def fixed (C : Conflict) (i : ℕ) (x : ℤ) : Prop :=
  x ∈ anchors i ∨ (((i:ℤ)+1 ∉ World) ∧ x ∈ guardSet i) ∨
    (compulsory C (i+1) ∧ x ∈ offer i)

def core (C : Conflict) : Set ℤ := origin ∪ {x | ∃ i, fixed C i x}

def seed (C : Conflict) (T : Set ℕ) : Set ℤ :=
  core C ∪ switch '' Tᶜ

def Done (C : Conflict) (S : Set ℕ) (i : ℕ) (B : Set ℤ) : Prop :=
  (i ∈ S → mark i ⊆ B) ∧
  (∀ x, fixed C i x → x ∈ B) ∧
  (i ∉ S → switch i ∈ B) ∧
  (regular (i+1) → Gap B (i+1))

variable {A B D : Set ℤ} {S T : Set ℕ} {C : Conflict} {i j t : ℕ} {x : ℤ}

lemma step_mark (c : Compatible C S) (b : Sidon B) (sub : B ⊆ Past S (4*i)) :
    ∃ D, B ⊆ D ∧ Sidon D ∧ D ⊆ Past S (4*i+1) ∧ (i ∈ S → mark i ⊆ D) := by
  by_cases h : i ∈ S
  · refine ⟨B ∪ mark i, Set.subset_union_left,?_,Past.push sub ?_,fun _ => Set.subset_union_right⟩
    · exact b.add_pair (fun _ h => Past.small S _ _ (sub h)) (label_pos _)
        (label_le i) (c.fresh h sub)
    exact fun _ r => Place.mark_iff.mpr ⟨h,r⟩
  exact ⟨B,Set.Subset.rfl,b,sub.trans Past.skip,fun e => (h e).elim⟩

lemma key_absent (h : i ∉ S) (sub : B ⊆ Past S t) : key i ∉ B := by
  intro hx
  exact h (Located.chosen (Past.located (sub hx)))

lemma step_switch (b : Sidon B) (sub : B ⊆ Past S (4*i+1)) :
    ∃ D, B ⊆ D ∧ Sidon D ∧ D ⊆ Past S (4*i+2) ∧
      anchors i ⊆ D ∧ (i ∉ S → switch i ∈ D) := by
  have w : Within B (scale (4*i+1)) := fun _ h => Past.small S _ _ (sub h)
  by_cases h : i ∈ S
  · refine ⟨B ∪ anchors i,Set.subset_union_left,b.add_pins w (scale_pos _),
      Past.push sub ?_,Set.subset_union_right,fun a => (a h).elim⟩
    exact fun _ p => Place.gates_iff.mpr (Set.mem_insert_of_mem _ p)
  refine ⟨B ∪ gates i,Set.subset_union_left,
    b.add_lock w (key_pos i) (key_le i) (key_absent h sub),
    Past.push sub (fun _ p => Place.gates_iff.mpr p),?_,?_⟩
  · exact fun _ p => Or.inr (Set.mem_insert_of_mem _ p)
  exact fun _ => Or.inr (Set.mem_insert _ _)

lemma step_guard (b : Sidon B) (sub : B ⊆ Past S (4*i+2)) :
    ∃ D, B ⊆ D ∧ Sidon D ∧ D ⊆ Past S (4*i+3) ∧
      ((i:ℤ)+1 ∉ World → guardSet i ⊆ D) := by
  by_cases h : (i:ℤ)+1 ∈ World
  · exact ⟨B,Set.Subset.rfl,b,sub.trans Past.skip,fun e => (e h).elim⟩
  have w : Within B (scale (4*i+2)) := fun _ q => Past.small S _ _ (sub q)
  have n : (i:ℤ)+1 ∉ B := by
    intro e
    exact h (Located.world (Past.located (sub e)))
  exact ⟨B ∪ guardSet i,Set.subset_union_left,b.add_lock w (by omega) (guard_le i) n,
    Past.push sub (fun _ q => Place.guard_iff.mpr q),fun _ => Set.subset_union_right⟩

lemma step_offer (c : Compatible C S) (b : Sidon B) (sub : B ⊆ Past S (4*i+3)) :
    ∃ D, B ⊆ D ∧ Sidon D ∧ D ⊆ Past S (4*(i+1)) ∧
      (compulsory C (i+1) → offer i ⊆ D) ∧ (regular (i+1) → Gap D (i+1)) := by
  rw [show 4*(i+1)=4*i+3+1 by omega]
  by_cases h : regular (i+1) ∧ ¬ Gap B (i+1)
  · have w : Within B (scale (4*i+3)) := fun _ q => Past.small S _ _ (sub q)
    exact ⟨B ∪ offer i,Set.subset_union_left,b.add_pair w (by omega) (offer_le i) h.2,
      Past.push sub (fun _ q => Place.offer_iff.mpr ⟨h.1,q⟩),
      fun _ => Set.subset_union_right,fun _ =>
        (pair_gap _ _).mono Set.subset_union_right⟩
  refine ⟨B,Set.Subset.rfl,b,?_,fun r => (h ⟨r.regular,c.available r sub⟩).elim,
    fun r => by by_contra e;exact h ⟨r,e⟩⟩
  exact sub.trans Past.skip

lemma round_step (c : Compatible C S) (b : Sidon B) (sub : B ⊆ Past S (4*i)) :
    ∃ D, B ⊆ D ∧ Sidon D ∧ D ⊆ Past S (4*(i+1)) ∧ Done C S i D := by
  obtain ⟨U,a1,b1,d1,e1⟩ := step_mark c b sub
  obtain ⟨V,a2,b2,d2,e2,e3⟩ := step_switch b1 d1
  obtain ⟨W,a3,b3,d3,e4⟩ := step_guard b2 d2
  obtain ⟨D,a4,b4,d4,e5,e6⟩ := step_offer c b3 d3
  have vd := a3.trans a4
  have ud := a2.trans vd
  refine ⟨D,a1.trans ud,b4,d4,fun p => (e1 p).trans ud,?_,fun p => vd (e3 p),e6⟩
  rintro x (p|⟨q,m⟩|⟨q,m⟩)
  · exact vd (e2 p)
  · exact a4 (e4 q m)
  exact e5 q m

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! The forward direction uses the successive finite choices. -/

variable {A B : Set ℤ} {S T : Set ℕ} {C : Conflict} {i j n : ℕ}

lemma Sidon.chain {F : ℕ → Set ℤ} (s : ∀ n, Sidon (F n)) (m : Monotone F) :
    Sidon (⋃ n, F n) := by
  intro a b c d p q r t
  obtain ⟨i,i'⟩ := Set.mem_iUnion.mp p
  obtain ⟨j,j'⟩ := Set.mem_iUnion.mp q
  obtain ⟨k,k'⟩ := Set.mem_iUnion.mp r
  obtain ⟨l,l'⟩ := Set.mem_iUnion.mp t
  exact s (i+j+k+l) (m (by omega) i') (m (by omega) j') (m (by omega) k') (m (by omega) l')

lemma Compatible.empty (C : Conflict) : Compatible C ∅ :=
  ⟨fun _ _ p => p.elim,fun _ _ p => p.elim⟩

variable [Layout]

lemma Compatible.supply_exact (c : Compatible C S) :
    ∃ B, Positive B ∧ Sidon B ∧ origin ⊆ B ∧ B ⊆ Located S ∧ ∀ n, Done C S n B := by
  let Obj (n : ℕ) := {A : Set ℤ // Sidon A ∧ A ⊆ Past S (4*n)}
  let start : Obj 0 := ⟨origin,Layout.sidon,Set.subset_union_left⟩
  have step (n : ℕ) (x : Obj n) :
      ∃ y : Obj (n+1), x.val ⊆ y.val ∧ Done C S n y.val := by
    obtain ⟨D,d,u,v,w⟩ := round_step c x.property.1 x.property.2
    exact ⟨⟨D,u,v⟩,d,w⟩
  choose next ok using step
  let f : ∀ n, Obj n := Nat.rec start next
  let F := fun n => (f n).val
  have m : Monotone F := monotone_nat_of_le_succ (fun n => (ok n (f n)).1)
  refine ⟨⋃ n, F n,?_,Sidon.chain (fun n => (f n).property.1) m,?_,?_,?_⟩
  · intro x hx
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp hx
    exact (Past.small S (4*n) x ((f n).property.2 h)).1
  · exact Set.subset_iUnion F 0
  · intro x hx
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp hx
    exact Past.located ((f n).property.2 h)
  intro n
  obtain ⟨a,b,d,e⟩ := (show Done C S n (F (n+1)) from (ok n (f n)).2)
  have inc := Set.subset_iUnion F (n+1)
  exact ⟨fun h => (a h).trans inc,fun _ h => inc (b _ h),fun h => inc (d h),
    fun h => (e h).mono inc⟩

lemma done_seed (d : origin ⊆ B) (w : ∀ n, Done C S n B) (s : S ⊆ T) : seed C T ⊆ B := by
  rintro x ((a|⟨n,p⟩)|⟨n,h,rfl⟩)
  · exact d a
  · exact (w n).2.1 _ p
  exact (w n).2.2.1 (fun q => h (s q))

theorem seed_valid (C : Conflict) (T : Set ℕ) :
    Positive (seed C T) ∧ Sidon (seed C T) := by
  obtain ⟨B,p,s,d,_,w⟩ := (Compatible.empty C).supply_exact
  have k := done_seed d w (Set.empty_subset T)
  exact ⟨fun _ e => p (k e),s.down k⟩

/-- Each compatible selection can be realised exactly on the reserved
distances, and all other positive distances can be filled in at once. -/
theorem Compatible.realise (c : Compatible C S) (sub : S ⊆ T) :
    ∃ B, seed C T ⊆ B ∧ Positive B ∧ Sidon B ∧
      (∀ d : ℤ, 0<d → regular d → Gap B d) ∧
      (∀ n : ℕ, Gap B (label n) ↔ ∃ i ∈ S, level i=n) := by
  obtain ⟨B,p,s,d,o,w⟩ := c.supply_exact
  refine ⟨B,done_seed d w sub,p,s,?_,?_⟩
  · intro d hd q
    let i := (d-1).toNat
    have r : d=(i:ℤ)+1 := by unfold i;omega
    rw [r] at q ⊢
    exact (w i).2.2.2 q
  intro n
  constructor
  · rintro ⟨x,h,k⟩
    obtain ⟨i,u,_,v,_⟩ := Located.gap (o h) (o k)
    exact ⟨i,u,v⟩
  rintro ⟨i,m,rfl⟩
  exact (pair_gap _ _).mono ((w i).1 m)

lemma CompleteChoice.extend (a : CompleteChoice C T) : Extendible (seed C T) := by
  obtain ⟨S,sub,c,v⟩ := a
  obtain ⟨B,h,p,s,r,u⟩ := c.realise sub
  refine ⟨B,h,p,?_⟩
  intro d hd
  apply s.unique hd
  by_cases q : regular d
  · exact r d hd q
  unfold regular at q
  push Not at q
  obtain ⟨n,rfl⟩ := q
  exact (u n).mpr (v n)

lemma core_lower (C : Conflict) (T : Set ℕ) : core C ⊆ seed C T := Set.subset_union_left

lemma anchor_mem (C : Conflict) (T : Set ℕ) (i : ℕ) : anchors i ⊆ seed C T :=
  fun _ p => Or.inl (Or.inr ⟨i,Or.inl p⟩)

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! No completion can evade the labels. -/

variable [Layout] {A B : Set ℤ} {S T : Set ℕ} {C : Conflict} {i j n : ℕ}

lemma guard_required (C : Conflict) (T : Set ℕ) (q : (n:ℤ)+1 ∉ World) :
    guardSet n ⊆ seed C T := fun _ p => Or.inl (Or.inr ⟨n,Or.inr (Or.inl ⟨q,p⟩)⟩)

lemma pair_required (T : Set ℕ) (q : compulsory C (n+1)) :
    offer n ⊆ seed C T := fun _ p => Or.inl (Or.inr ⟨n,Or.inr (Or.inr ⟨q,p⟩)⟩)

lemma Sidon.inside (s : Sidon B) (p : Positive B) (ab : seed C T ⊆ B) : B ⊆ World := by
  intro x hx
  have b := p hx
  let n := (x-1).toNat
  have r : x=(n:ℤ)+1 := by unfold n;omega
  by_contra h
  rw [r] at h hx
  exact s.locked (scale_pos _) (guard_le n) ((guard_required C T h).trans ab) hx

lemma key_enabled (b : Sidon B) (ab : seed C T ⊆ B) (k : key i ∈ B) : i ∈ T := by
  by_contra no
  have sub : gates i ⊆ B := by
    rintro x (rfl|a)
    · exact ab (Or.inr ⟨i,no,rfl⟩)
    exact ab (anchor_mem C T i a)
  exact b.locked (scale_pos _) (key_le i) sub k

lemma key_not_left (i n : ℕ) : key i ≠ 10*scale (4*n+3) := by
  intro h
  have e : 4*i=4*n+3 := scale_injective (by unfold key at h;omega)
  omega

lemma cannot_clash (s : Sidon B) (ab : seed C T ⊆ B)
    (x : key i ∈ B) (y : key j ∈ B) (l : i<j) (v : level i ≠ level j) : ¬ C i j := by
  intro w
  let n := (key j-key i-1).toNat
  have pos := (clash_band l).positive
  have e : (n:ℤ)+1 = key j-key i := by unfold n;omega
  have sub : offer n ⊆ B := (pair_required T ⟨i,j,l,v,w,e⟩).trans ab
  have g : key i+((n:ℤ)+1) ∈ B := by rw [show key i+((n:ℤ)+1)=key j by omega];exact y
  have a : 10*scale (4*n+3) ∈ B := sub (by simp [offer,pair])
  have b : 10*scale (4*n+3)+((n:ℤ)+1) ∈ B := sub (by simp [offer,pair])
  exact key_not_left i n ((s.unique (d:=(n:ℤ)+1) (by omega) ⟨_,x,g⟩).unique ⟨x,g⟩ ⟨a,b⟩)

/-- Conversely, the marked pairs of every positive Sidon extension give
a compatible selection. No assumption of completeness is needed. -/
theorem Sidon.recover (s : Sidon B) (p : Positive B) (ab : seed C T ⊆ B) :
    ∃ S ⊆ T, Compatible C S ∧
      ∀ n : ℕ, Gap B (label n) ↔ ∃ i ∈ S, level i=n := by
  let R := {i : ℕ | key i ∈ B ∧ key i+label (level i) ∈ B}
  have uni : ∀ ⦃i j⦄, i ∈ R → j ∈ R → level i=level j → i=j := by
    intro i j hi hj eq
    have v : key j+label (level i) ∈ B := by rw [eq];exact hj.2
    have d := s.unique (label_pos (level i)) ⟨_,hi⟩
    have e : key i=key j := d.unique hi ⟨hj.1,v⟩
    exact key_only (show key i ∈ mark j by rw [e];exact key_mark _)
  refine ⟨R,fun _ hi => key_enabled s ab hi.1,⟨uni,?_⟩,?_⟩
  · intro i j hi hj t
    exact cannot_clash s ab hi.1 hj.1 t (fun h => t.ne (uni hi hj h))
  intro n
  constructor
  · rintro ⟨x,u,v⟩
    have inside := s.inside p ab
    obtain ⟨i,rfl,m⟩ := world_level (inside u) (inside v)
    exact ⟨i,⟨u,by rw [m];exact v⟩,m⟩
  rintro ⟨i,u,rfl⟩
  exact ⟨_,u⟩

lemma recover_choice (p : Perfect B) (ab : seed C T ⊆ B) : CompleteChoice C T := by
  obtain ⟨S,sub,c,r⟩ := p.sidon.recover p.1 ab
  exact ⟨S,sub,c,fun n => (r n).mp (p.2 _ (label_pos n)).exists⟩

/-- A fixed Sidon set with one optional point for each possible choice. -/
theorem extension_equiv (C : Conflict) (T : Set ℕ) :
    Extendible (seed C T) ↔ CompleteChoice C T :=
  ⟨fun ⟨_,s,p⟩ => recover_choice p s,CompleteChoice.extend⟩

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! The set of all possible new points is sparse. This includes even
the points of extensions which need not follow the construction. -/

variable [Layout] {S : Set ℕ} {B : Set ℤ} {C : Conflict} {T : Set ℕ}

omit [Layout] in
lemma triple_count (a b c : ℤ) : ({a,b,c} : Finset ℤ).card ≤ 3 := by
  have := card_insert_le a ({b,c} : Finset ℤ)
  have := card_insert_le b ({c} : Finset ℤ)
  have := card_singleton c
  omega

lemma place_count (S : Set ℕ) (k : ℕ) : ∃ D : Finset ℤ,
    D.card ≤ 3 ∧ ∀ x, Place S k x → x ∈ D := by
  let i := k/4
  rcases show k=4*i ∨ k=4*i+1 ∨ k=4*i+2 ∨ k=4*i+3 by unfold i;omega with e|e|e|e
  · refine ⟨{key i,key i+label (level i),0},triple_count _ _ _,fun x p => ?_⟩
    rw [e] at p
    rcases mem_mark.mp (Place.mark_iff.mp p).2 with rfl|rfl <;> simp
  · let R := scale (4*i+1)
    refine ⟨{switch i,10*R,30*R},triple_count _ _ _,fun x p => ?_⟩
    rw [e] at p
    simpa [R,switch,gates,lock,pins] using Place.gates_iff.mp p
  · let R := scale (4*i+2)
    refine ⟨{tip R (i+1),10*R,30*R},triple_count _ _ _,fun x p => ?_⟩
    rw [e] at p
    simpa [R,guardSet,lock,pins] using Place.guard_iff.mp p
  let R := scale (4*i+3)
  refine ⟨{10*R,10*R+(i+1),0},triple_count _ _ _,fun x p => ?_⟩
  rw [e] at p
  have v := (Place.offer_iff.mp p).2
  simp only [offer,pair,Set.mem_insert_iff,Set.mem_singleton_iff] at v
  rcases v with rfl|rfl <;> simp [R]

lemma past_count (S : Set ℕ) (k : ℕ) : ∃ D : Finset ℤ,
    D.card ≤ 3*k ∧ ∀ x ∈ Past S k, x ∉ origin → x ∈ D := by
  induction k with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    rintro x (h|⟨i,l,_⟩) u
    · exact (u h).elim
    omega
  | succ k ih =>
    obtain ⟨D,d,f⟩ := ih
    obtain ⟨E,e,g⟩ := place_count S k
    refine ⟨D ∪ E,le_trans (card_union_le _ _) (by omega),?_⟩
    rintro x (h|⟨i,l,r⟩) u
    · exact (u h).elim
    rcases (show i≤k by omega).eq_or_lt with rfl|lt
    · exact mem_union.mpr (Or.inr (g x r))
    exact mem_union.mpr (Or.inl (f x (Or.inr ⟨_,lt,r⟩) u))

def countNew (F B : Set ℤ) (r : ℕ) : ℕ :=
  ((Icc (1:ℤ) r).filter fun x => x ∈ B ∧ x ∉ F).card

lemma world_bound (u : B ⊆ World) {r k : ℕ} (l : (r:ℤ) ≤ scale k) :
    countNew origin B r ≤ 3*k := by
  obtain ⟨D,d,f⟩ := past_count Set.univ k
  refine le_trans (card_le_card ?_) d
  intro x hx
  obtain ⟨i,h,a⟩ := mem_filter.mp hx
  apply f x _ a
  rcases u h with v|⟨s,b⟩
  · exact Or.inl v
  have t : s<k := by
    by_contra! e
    have := scale_mono e
    have := b.bound
    have := (mem_Icc.mp i).2
    have := scale_pos k
    omega
  exact Or.inr ⟨s,t,b⟩

theorem extension_bound (h : seed C T ⊆ B) (p : Positive B) (s : Sidon B)
    {r k : ℕ} (l : (r:ℤ) ≤ scale k) : countNew origin B r ≤ 3*k :=
  world_bound (s.inside p h) l

lemma origin_sub (C : Conflict) (T : Set ℕ) : origin ⊆ seed C T :=
  fun _ h => Or.inl (Or.inl h)

lemma world_initial (w : B ⊆ World) {r : ℕ} (l : (r:ℤ) ≤ scale 0)
    {x : ℤ} (h : x ∈ B) (b : x ≤ r) : x ∈ origin := by
  rcases w h with e|⟨k,v⟩
  · exact e
  have := scale_mono (Nat.zero_le k)
  have := v.bound
  have := scale_pos 0
  omega

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! A single conflict relation suffices for every tree on the natural
numbers. Vertex i carries a finite word of length level i. -/

abbrev Stream := ℕ → ℕ
abbrev WordN (n : ℕ) := Fin n → ℕ

def words (n : ℕ) : ℕ → WordN n := Classical.choose (exists_surjective_nat (WordN n))

lemma words_surj (n : ℕ) : Function.Surjective (words n) :=
  Classical.choose_spec (exists_surjective_nat (WordN n))

def row (i k : ℕ) : ℕ :=
  if h : k < level i then words (level i) (Nat.unpair i).2 ⟨k,h⟩ else 0

def Agree (n : ℕ) (x y : Stream) : Prop := ∀ k : ℕ, k<n → x k=y k

def conflict : Conflict :=
  fun i j => ¬Agree (min (level i) (level j)) (row i) (row j)

lemma row_covers (n : ℕ) (x : Stream) : ∃ i, level i=n ∧ Agree n x (row i) := by
  obtain ⟨j,r⟩ := words_surj n (fun k => x k)
  refine ⟨Nat.pair n j, by simp [level],?_⟩
  intro k l
  unfold row level
  rw [Nat.unpair_pair]
  dsimp only
  rw [dif_pos l]
  exact (congrFun r ⟨k,l⟩).symm

variable {i j n : ℕ} {S T : Set ℕ} {x y : Stream}

lemma Compatible.agree (a : Compatible conflict S) (u : i ∈ S) (v : j ∈ S) :
    Agree (min (level i) (level j)) (row i) (row j) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact not_not.mp (a.allow u v h)
  · exact fun _ _ => rfl
  have r : Agree (min (level j) (level i)) (row j) (row i) :=
    not_not.mp (a.allow v u h)
  exact fun k t => (r k (by rwa [min_comm])).symm

def Branch (T : Set ℕ) : Prop :=
  ∃ y : Stream, ∀ n : ℕ, ∃ i ∈ T, level i=n ∧ Agree n y (row i)

lemma choice_branch : CompleteChoice conflict T ↔ Branch T := by
  constructor
  · rintro ⟨S,sub,c,f⟩
    choose a spec using f
    let y : Stream := fun k => row (a (k+1)) k
    refine ⟨y,fun n => ⟨a n,sub (spec n).1,(spec n).2,?_⟩⟩
    intro k h
    exact c.agree (spec (k+1)).1 (spec n).1 k (by rw [(spec _).2,(spec _).2];omega)
  rintro ⟨y,f⟩
  choose a spec using f
  refine ⟨Set.range a,?_,⟨?_,?_⟩,fun n => ⟨a n,Set.mem_range_self _,(spec n).2.1⟩⟩
  · rintro _ ⟨n,rfl⟩
    exact (spec n).1
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ e
    rw [(spec i).2.1,(spec j).2.1] at e
    rw [e]
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ _ g
  apply g
  intro k h
  rw [(spec i).2.1,(spec j).2.1] at h
  exact ((spec i).2.2 k (by omega)).symm.trans ((spec j).2.2 k (by omega))

/-- One fixed Sidon set, with just one removable mark per vertex. -/
theorem branch_equiv [Layout] (T : Set ℕ) : Extendible (seed conflict T) ↔ Branch T :=
  (extension_equiv conflict T).trans choice_branch

def prefixOf (n : ℕ) (x : Stream) : WordN n := fun k => x k

abbrev Node := Σ n : ℕ, WordN n × WordN n

def indexNode : Node → ℕ := Classical.choose (exists_injective_nat Node)

lemma index_inj : Function.Injective indexNode :=
  Classical.choose_spec (exists_injective_nat Node)

def code (n : ℕ) (x y : Stream) : ℕ := indexNode ⟨n,prefixOf n x,prefixOf n y⟩

lemma same_code {m : ℕ} {u v : Stream} (h : code n x y = code m u v) :
    n=m ∧ Agree n x u ∧ Agree n y v := by
  have e := index_inj h
  obtain ⟨rfl,t⟩ := Sigma.mk.inj e
  have g : (prefixOf n x,prefixOf n y) = (prefixOf n u,prefixOf n v) := eq_of_heq t
  exact ⟨rfl,fun k l => congrFun (congrArg Prod.fst g) ⟨k,l⟩,
    fun k l => congrFun (congrArg Prod.snd g) ⟨k,l⟩⟩

lemma code_agree (x : Stream) (a : Agree n y (row i)) :
    code n x y=code n x (row i) := by
  have h : prefixOf n y=prefixOf n (row i) := funext (fun u => a u u.isLt)
  unfold code;rw [h]

def Accepts (p x : Stream) : Prop := ∃ y : Stream, ∀ n, p (code n x y) ≠ 0

def vertices (p x : Stream) := {i | p (code (level i) x (row i)) ≠ 0}

lemma encode_path [Layout] (p x : Stream) : Extendible (seed conflict (vertices p x)) ↔ Accepts p x := by
  rw [branch_equiv]
  constructor
  · rintro ⟨y,b⟩
    refine ⟨y,fun n => ?_⟩
    obtain ⟨i,h,e,a⟩ := b n
    change p (code (level i) x (row i)) ≠ 0 at h
    rw [e] at h
    rwa [code_agree x a]
  rintro ⟨y,b⟩
  refine ⟨y,fun n => ?_⟩
  obtain ⟨i,e,a⟩ := row_covers n y
  refine ⟨i,?_,e,a⟩
  change p (code (level i) x (row i)) ≠ 0
  rw [e,←code_agree x a]
  exact b n

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! Completeness for the analytic sets. The diagonal argument is
included to obtain non-Borelness without using a classification theorem. -/

open Filter Topology MeasureTheory

lemma tendsto_prefixes {a : ℕ → Stream} {x : Stream}
    (h : ∀ n, Agree n (a n) x) : Tendsto a atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro k
  rw [nhds_discrete ℕ,tendsto_pure]
  exact (eventually_gt_atTop k).mono (fun n e => h n k e)

/-- Code the finite restrictions of a continuous graph. -/
lemma code_range {f : Stream → Stream} (cf : Continuous f) :
    ∃ p, ∀ x : Stream, Accepts p x ↔ x ∈ Set.range f := by
  let p : Stream := fun k => if ∃ (n : ℕ) (y : Stream), code n (f y) y=k then 1 else 0
  refine ⟨p,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨y,h⟩
    have lift (n : ℕ) : ∃ z, Agree n (f z) x ∧ Agree n z y := by
      have g : ∃ (m : ℕ) (z : Stream), code m (f z) z=code n x y := by
        by_contra q
        exact h n (if_neg q)
      obtain ⟨m,z,e⟩ := g
      obtain ⟨rfl,u,v⟩ := same_code e
      exact ⟨z,u,v⟩
    choose a u v using lift
    have c : Tendsto a atTop (𝓝 y) := tendsto_prefixes v
    have d : Tendsto (f ∘ a) atTop (𝓝 x) := tendsto_prefixes u
    exact ⟨y,tendsto_nhds_unique ((cf.tendsto y).comp c) d⟩
  rintro ⟨z,rfl⟩
  refine ⟨z,fun n => ?_⟩
  have g : ∃ (m : ℕ) (w : Stream), code m (f w) w=code n (f z) z := ⟨n,z,rfl⟩
  change (if ∃ (m : ℕ) (w : Stream), code m (f w) w=code n (f z) z then 1 else 0 : ℕ) ≠ 0
  rw [if_pos g]
  decide

theorem universal_codes {A : Set Stream} (a : AnalyticSet A) :
    ∃ p : Stream, ∀ x, Accepts p x ↔ x ∈ A := by
  rw [AnalyticSet] at a
  rcases a with rfl|⟨f,c,rfl⟩
  · refine ⟨fun _ => 0,fun x => ⟨?_,fun h => h.elim⟩⟩
    rintro ⟨y,w⟩
    exact (w 0 rfl).elim
  exact code_range c

theorem diagonal_not_borel : ¬ MeasurableSet {x : Stream | Accepts x x} := by
  intro h
  obtain ⟨p,g⟩ := universal_codes h.compl.analyticSet
  exact not_iff_self ((g p).symm)

lemma continuous_code (n : ℕ) (y : Stream) : Continuous (fun x => code n x y) := by
  have c : Continuous (fun x => prefixOf n x) := continuous_pi (fun i => continuous_apply i.val)
  let g : WordN n → ℕ := fun z => indexNode ⟨n,z,prefixOf n y⟩
  exact (continuous_of_discreteTopology (f:=g)).comp c

lemma continuous_value (p : Stream → Stream) (hp : Continuous p) (i : Stream → ℕ)
    (hi : Continuous i) : Continuous (fun x => p x (i x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have a : ∀ᶠ y in 𝓝 x, i y=i x := by
    have e := hi.tendsto x
    rwa [nhds_discrete ℕ,tendsto_pure] at e
  have b : ∀ᶠ y in 𝓝 x, p y (i x)=p x (i x) := by
    have e : Tendsto (fun y => p y (i x)) (𝓝 x) (𝓝 (p x (i x))) :=
      ((continuous_apply (i x)).comp hp).tendsto x
    rwa [nhds_discrete ℕ,tendsto_pure] at e
  change Tendsto _ _ (𝓝 (p x (i x)))
  rw [nhds_discrete ℕ,tendsto_pure]
  exact (a.and b).mono (fun y h => by rw [h.1,h.2])

end SidonTrees
end


noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! A positive Sidon set is coded by its characteristic function.
The product topology and the product Borel structure are the standard ones. -/

open MeasureTheory

abbrev Bits := ℤ → Bool

def readSet (a : Bits) : Set ℤ := {z | a z=true}

def bits (A : Set ℤ) : Bits := fun z => decide (z ∈ A)

lemma read_bits (A : Set ℤ) : readSet (bits A)=A := by
  ext x
  simp [readSet,bits]

lemma measurable_witnesses :
    MeasurableSet {q : Bits × Bits | readSet q.1 ⊆ readSet q.2 ∧ Perfect (readSet q.2)} := by
  have first (x : ℤ) : Measurable (fun q : Bits × Bits => x ∈ readSet q.1) :=
    ((measurable_pi_apply x).comp measurable_fst).eq measurable_const
  have second (x : ℤ) : Measurable (fun q : Bits × Bits => x ∈ readSet q.2) :=
    ((measurable_pi_apply x).comp measurable_snd).eq measurable_const
  apply measurableSet_setOfPred.mpr
  apply Measurable.and
  · exact Measurable.forall fun x => (first x).imp (second x)
  apply Measurable.and
  · exact Measurable.forall fun x => (second x).imp measurable_const
  apply Measurable.forall
  intro d
  apply Measurable.imp measurable_const
  unfold ExistsUnique
  apply Measurable.exists
  intro x
  exact ((second x).and (second (x+d))).and
    (Measurable.forall fun y => ((second y).and (second (y+d))).imp measurable_const)

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! Triple sums and one-point extensions. -/

def Three (A : Set ℤ) : Prop :=
  ∀ ⦃a b c d e f : ℤ⦄, a ∈ A → b ∈ A → c ∈ A → d ∈ A → e ∈ A → f ∈ A →
    a+b+c=d+e+f → ({a,b,c} : Multiset ℤ) = {d,e,f}

def Blocked (A : Set ℤ) (z : ℤ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a+b=z+c

def DoubleGap (A : Set ℤ) (d : ℤ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ e ∈ A, a+b=c+e+d

variable {A B : Set ℤ} {u v w x y z a b c d e f R : ℤ}

lemma Blocked.ban (h : Blocked A z) (s : Sidon B) (ab : A ⊆ B) (abs : z ∉ A) : z ∉ B := by
  obtain ⟨a,i,b,j,c,k,m⟩ := h
  intro t
  rcases s t (ab k) (ab i) (ab j) m.symm with rfl|rfl
  · exact abs i
  exact abs j

lemma not_blocked (h : ¬Blocked A z) : z ∉ A :=
  fun p => h ⟨z,p,z,p,z,p,rfl⟩

lemma double_of_gap (g : Gap A d) : DoubleGap A d := by
  obtain ⟨a,p,q⟩ := g
  exact ⟨_,q,_,p,_,p,_,p,by omega⟩

lemma Sidon.two_eq (s : Sidon B) (x : a ∈ B) (y : b ∈ B) (u : c ∈ B) (v : d ∈ B)
    (h : a+b=c+d) : ({a,b} : Multiset ℤ)={c,d} := by
  rcases s x y u v h with e|e
  · rw [e,show b=d by omega]
  rw [e,show b=c by omega,Multiset.pair_comm]

lemma three_swap (a b c : ℤ) : ({a,b,c} : Multiset ℤ) = {b,a,c} :=
  Multiset.cons_swap _ _ _

lemma three_cycle (a b c : ℤ) : ({a,b,c} : Multiset ℤ) = {c,a,b} := by
  rw [show ({a,b,c} : Multiset ℤ)=a ::ₘ ({b,c} : Multiset ℤ) from rfl,
    Multiset.pair_comm]
  exact three_swap _ _ _

lemma Three.add (t : Three A) (s : Sidon (insert z A))
    (one : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ e ∈ A, z+a+b≠c+d+e)
    (two : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, z+z+a≠b+c+d)
    (three : ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, z+z+z≠b+c+d) : Three (insert z A) := by
  have go {a b c d e : ℤ} (u : a ∈ insert z A) (v : b ∈ insert z A)
      (i : c ∈ insert z A) (j : d ∈ insert z A) (k : e ∈ insert z A)
      (eq : z+a+b=c+d+e) : ({z,a,b} : Multiset ℤ)={c,d,e} := by
    rcases i with rfl|i
    · exact congrArg (Multiset.cons _) (s.two_eq u v j k (by omega))
    rcases j with rfl|j
    · rw [three_swap c]
      exact congrArg (Multiset.cons _) (s.two_eq u v (Set.mem_insert_of_mem _ i) k (by omega))
    rcases k with rfl|k
    · rw [three_cycle c]
      exact congrArg (Multiset.cons _) (s.two_eq u v (Set.mem_insert_of_mem _ i)
        (Set.mem_insert_of_mem _ j) (by omega))
    rcases u with rfl|u <;> rcases v with rfl|v
    · exact (three _ i _ j _ k eq).elim
    · exact (two _ v _ i _ j _ k eq).elim
    · exact (two _ u _ i _ j _ k (by omega)).elim
    exact (one _ u _ v _ i _ j _ k eq).elim
  intro a b c d e f ha hb hc hd he hf eq
  by_cases h : a=z
  · subst a;exact go hb hc hd he hf eq
  by_cases i : b=z
  · subst b;rw [three_swap a];exact go ha hc hd he hf (by omega)
  by_cases j : c=z
  · subst c;rw [three_cycle a];exact go ha hb hd he hf (by omega)
  by_cases k : d=z
  · subst d;exact (go he hf ha hb hc eq.symm).symm
  by_cases l : e=z
  · subst e;rw [three_swap d];exact (go hd hf ha hb hc (by omega)).symm
  by_cases m : f=z
  · subst f;rw [three_cycle d];exact (go hd he ha hb hc (by omega)).symm
  exact t ((Set.mem_insert_iff.mp ha).resolve_left h) ((Set.mem_insert_iff.mp hb).resolve_left i)
    ((Set.mem_insert_iff.mp hc).resolve_left j) ((Set.mem_insert_iff.mp hd).resolve_left k)
    ((Set.mem_insert_iff.mp he).resolve_left l) ((Set.mem_insert_iff.mp hf).resolve_left m) eq

lemma Three.far (t : Three A) (p : Within A R) (_r : 0<R) (l : 3*R≤z)
    (s : Sidon (insert z A)) : Three (insert z A) := by
  apply t.add s
  · intro a i b j c k d m e n
    have := p _ i;have := p _ j;have := p _ k;have := p _ m;have := p _ n;omega
  · intro a i b j c k d m
    have := p _ i;have := p _ j;have := p _ k;have := p _ m;omega
  intro b j c k d m
  have := p _ j;have := p _ k;have := p _ m;omega

lemma Three.pins (t : Three A) (p : Within A R) (r : 0<R)
    (s : Sidon (A ∪ SidonTrees.pins R)) : Three (A ∪ SidonTrees.pins R) := by
  rw [SidonTrees.pins,Set.union_insert,Set.union_singleton,Set.insert_comm] at s ⊢
  apply (t.far p r (by omega : 3*R≤10*R) (s.down (Set.subset_insert _ _))).far
    (R:=10*R) _ (by omega) (by omega) s
  rintro x (rfl|i)
  · omega
  have := p _ i;omega

lemma Three.chain {F : ℕ → Set ℤ} (s : ∀ n, Three (F n)) (m : Monotone F) :
    Three (⋃ n, F n) := by
  intro a b c d e f p q r t v w
  obtain ⟨i,i'⟩ := Set.mem_iUnion.mp p
  obtain ⟨j,j'⟩ := Set.mem_iUnion.mp q
  obtain ⟨k,k'⟩ := Set.mem_iUnion.mp r
  obtain ⟨l,l'⟩ := Set.mem_iUnion.mp t
  obtain ⟨u,u'⟩ := Set.mem_iUnion.mp v
  obtain ⟨n,n'⟩ := Set.mem_iUnion.mp w
  exact s (i+j+k+l+u+n) (m (by omega) i') (m (by omega) j') (m (by omega) k')
    (m (by omega) l') (m (by omega) u') (m (by omega) n')

end SidonTrees
end



noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! The three points excluding an outsider can preserve uniqueness of
triple sums. A point already excluded by two old summands needs no triple. -/

variable {A : Set ℤ} {x y a b c d z R : ℤ}

lemma pin_triple (p : Within A R) (r : 0<R)
    (u : a ∈ A ∪ pins R) (v : b ∈ A ∪ pins R) (w : c ∈ A ∪ pins R) :
    (∃ e ∈ A, a+b+c=40*R+e) ∨ (a+b+c≤37*R ∨ a+b+c=50*R ∨
      (60*R<a+b+c ∧ a+b+c≤61*R) ∨ a+b+c=70*R ∨ a+b+c=90*R) := by
  simp only [Set.mem_union,pins,Set.mem_insert_iff,Set.mem_singleton_iff] at u v w
  rcases u with u|rfl|rfl <;> rcases v with v|rfl|rfl <;> rcases w with w|rfl|rfl
  all_goals
    try have a0 := p _ u
    try have b0 := p _ v
    try have c0 := p _ w
    first | right;omega | left;exact ⟨_,u,by omega⟩ | left;exact ⟨_,v,by omega⟩ |
      left;exact ⟨_,w,by omega⟩

lemma pin_pair (_p : Within A R)
    (u : a ∈ A ∪ pins R) (v : b ∈ A ∪ pins R) :
    (a ∈ A ∧ b ∈ A) ∨
    (∃ x ∈ A, a+b=10*R+x ∨ a+b=30*R+x) ∨
    (a+b=20*R ∨ a+b=40*R ∨ a+b=60*R) := by
  simp only [Set.mem_union,pins,Set.mem_insert_iff,Set.mem_singleton_iff] at u v
  rcases u with u|rfl|rfl <;> rcases v with v|rfl|rfl
  all_goals
    first | exact Or.inl ⟨u,v⟩ | right;right;omega |
      right;left;exact ⟨_,u,by omega⟩ | right;left;exact ⟨_,v,by omega⟩

lemma Three.guard (t : Three A) (p : Within A R) (l : 0<z) (h : z≤R)
    (b : ¬Blocked A z) (s : Sidon (A ∪ lock R z)) : Three (A ∪ lock R z) := by
  have r : 0<R := by omega
  rw [lock,Set.union_insert,tip] at s ⊢
  apply (t.pins p r (s.down (Set.subset_insert _ _))).add s
  · intro a i y j u f v g w k e
    have x := pin_triple p r f g k
    rcases pin_pair p i j with ⟨aa,bb⟩|⟨c,ac,q⟩|q
    · have := p _ aa
      have := p _ bb
      rcases x with ⟨d,ad,r'⟩|r'
      · exact b ⟨_,aa,_,bb,_,ad,by omega⟩
      omega
    · have := p _ ac
      have : c≠z := fun w => not_blocked b (w ▸ ac)
      rcases x with ⟨d,ad,r'⟩|r'
      · have := p _ ad;omega
      omega
    rcases x with ⟨d,ad,r'⟩|r'
    · have := p _ ad;omega
    omega
  · intro a i u f v g w k e
    have x := pin_triple p r f g k
    have v : 0<a ∧ (a≤R ∨ a=10*R ∨ a=30*R) := by
      simp only [Set.mem_union,SidonTrees.pins,Set.mem_insert_iff,Set.mem_singleton_iff] at i
      rcases i with i|i|i
      · have := p _ i;omega
      all_goals omega
    rcases x with ⟨d,ad,r'⟩|r'
    · have := p _ ad;omega
    omega
  intro u f v g w k e
  rcases pin_triple p r f g k with ⟨d,ad,r'⟩|r'
  · have := p _ ad;omega
  omega

end SidonTrees
end


noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! Inserting a prescribed difference while retaining the three-term condition. -/

variable {A : Set ℤ} {x y a b c d z R : ℤ}

lemma Three.pair (t : Three A) (p : Within A R) (l : 0<d) (h : d≤R)
    (b : ¬DoubleGap A d) (w : ¬Gap A (2*d))
    (s : Sidon (A ∪ SidonTrees.pair R d)) : Three (A ∪ SidonTrees.pair R d) := by
  rw [SidonTrees.pair,Set.union_insert,Set.union_singleton,Set.insert_comm] at s ⊢
  have no {x y : ℤ} (u : x ∈ A) (v : y ∈ A) (e : y=x+d) : False :=
    b (double_of_gap ⟨x,u,e ▸ v⟩)
  have no2 {x y : ℤ} (u : x ∈ A) (v : y ∈ A) (e : y=x+2*d) : False :=
    w ⟨x,u,e ▸ v⟩
  apply (t.far p (by omega) (by omega : 3*R≤10*R) (s.down (Set.subset_insert _ _))).add s
  · intro a i y j u f v g x k e
    rcases i with rfl|i <;> rcases j with rfl|j <;> rcases f with rfl|f <;>
      rcases g with rfl|g <;> rcases k with rfl|k
    all_goals
      try have a0 := p _ i
      try have b0 := p _ j
      try have u0 := p _ f
      try have v0 := p _ g
      try have x0 := p _ k
      first | omega | exact no i f (by omega) | exact no i g (by omega) | exact no i k (by omega) |
        exact no j f (by omega) | exact no j g (by omega) | exact no j k (by omega) |
        exact b ⟨_,f,_,g,_,i,_,j,by omega⟩ | exact b ⟨_,f,_,k,_,i,_,j,by omega⟩ |
        exact b ⟨_,g,_,k,_,i,_,j,by omega⟩
  · intro a i u f v g x k e
    rcases i with rfl|i <;> rcases f with rfl|f <;> rcases g with rfl|g <;> rcases k with rfl|k
    all_goals
      try have a0 := p _ i
      try have u0 := p _ f
      try have v0 := p _ g
      try have x0 := p _ k
      first | omega | exact no2 i f (by omega) | exact no2 i g (by omega) |
        exact no2 i k (by omega)
  intro u f v g x k e
  have q (x : ℤ) (i : x ∈ insert (10*R) A) : x ≤ 10*R := by
    rcases i with rfl|i
    · omega
    have := p _ i;omega
  have := q _ f;have := q _ g;have := q _ k;omega

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! Two colours of levels. This choice of scale prevents any three
compulsory differences from forming an additive relation. -/

def shade (n : ℕ) : ℕ := n%2

class Palette extends Layout where
  triple : Three initial
  hue : ∀ i : ℕ, (10*radius (4*i))%4 = 2*shade (level i)

def control (F : Set ℤ) (M : ℕ) (R : ℕ → ℕ) (A : Set ℤ) : Prop :=
  F ⊆ A ∧ ∀ B, A ⊆ B → Positive B → Sidon B →
    (∀ x ∈ B, x ≤ M → x ∈ F) ∧ (∀ n, countNew F B (R n) ≤ n)

def request (M : ℕ) (R : ℕ → ℕ) (k : ℕ) : ℕ :=
  M+1+R (3*k)+R (3*k+1)+R (3*k+2)

def radii (M : ℕ) (R : ℕ → ℕ) : ℕ → ℕ
  | 0 => request M R 0
  | k+1 => 100*radii M R k + request M R (k+1)

lemma request_le (M : ℕ) (R : ℕ → ℕ) (k : ℕ) :
    request M R k ≤ radii M R k := by
  cases k with
  | zero => exact le_rfl
  | succ k => rw [radii];omega

lemma radii_large (M : ℕ) (R : ℕ → ℕ) (n : ℕ) : R n ≤ radii M R (n/3) := by
  apply le_trans _ (request_le M R (n/3))
  unfold request
  rcases show n=3*(n/3) ∨ n=3*(n/3)+1 ∨ n=3*(n/3)+2 by omega with e|e|e
  all_goals have := congrArg R e; omega

def tinted (M : ℕ) (R : ℕ → ℕ) (k : ℕ) : ℤ :=
  200*(radii M R k:ℤ) + shade (level (k/4))

abbrev coloured {F : Set ℤ} {M : ℕ} (s : Sidon F) (u : Three F) (b : Within F M)
    (R : ℕ → ℕ) : Palette where
  initial := F
  radius := tinted M R
  sidon := s
  bound := by
    intro x h
    have := b x h
    simp only [tinted,radii,request]
    omega
  start := by simp only [tinted,radii,request];omega
  grow := by
    intro n
    unfold tinted shade
    rw [radii]
    unfold request
    push_cast
    omega
  triple := u
  hue := by
    intro i
    unfold tinted
    rw [Nat.mul_div_cancel_left i (by decide : 0<4)]
    unfold shade
    omega

abbrev plain : Palette := coloured (M:=0) (F:=∅)
  (fun _ _ _ _ p => p.elim) (fun _ _ _ _ _ _ p => p.elim) (fun _ p => p.elim) (fun _ => 0)

variable [Palette]


def Bipartite (C : Conflict) : Prop :=
  ∀ ⦃i j : ℕ⦄, C i j → shade (level i) ≠ shade (level j)

variable {C : Conflict} {i j t m k l : ℕ} {d e x y : ℤ}

lemma key_mod (i : ℕ) : key i%4 = 2*shade (level i) := Palette.hue i

lemma compulsory.mod_four (b : Bipartite C) (h : compulsory C d) : d%4=2 := by
  obtain ⟨i,j,_,_,c,rfl⟩ := h
  have := key_mod i
  have := key_mod j
  have := b c
  unfold shade at *
  omega

def Special (d : ℤ) : Prop := ∃ j, Band (4*j) d

lemma compulsory.special (h : compulsory C d) : Special d := by
  obtain ⟨i,j,l,_,_,rfl⟩ := h
  exact ⟨j,clash_band l⟩

lemma key_early (e : i<j) : 10*key i ≤ scale (4*j) := by
  unfold key
  have := apart (by omega : 4*i<4*j)
  omega

lemma key_diff (x : i<j) : key i < key j := by
  have := (clash_band x).positive
  omega

lemma compulsory.interval (h : compulsory C d) (a : d ≤ x) (b : x ≤ 2*d) :
    Special x := by
  obtain ⟨i,j,u,_,_,rfl⟩ := h
  refine ⟨j,?_⟩
  have := clash_band u
  have := key_pos i
  unfold Band key at *
  omega

lemma compulsory.sum (a : compulsory C d) (b : compulsory C e) (w : e≤d) :
    Special (d+e) := by
  have f : 0<e := by obtain ⟨j,h⟩ := b.special;exact h.positive
  exact a.interval (by omega) (by omega)

lemma compulsory.sub (a : compulsory C d) (b : compulsory C e) (w : e<d) :
    Special (d-e) := by
  obtain ⟨i,j,p,_,_,rfl⟩ := a
  obtain ⟨k,l,q,_,_,rfl⟩ := b
  have := key_pos i;have := key_pos k
  have := key_early p;have := key_early q
  have := key_diff p;have := key_diff q
  rcases lt_trichotomy j l with h|rfl|h
  · have := key_early h
    unfold key at *
    omega
  · have lt : i<k := by
      by_contra! n
      rcases n.eq_or_lt with rfl|lt
      · omega
      have := key_diff lt
      omega
    exact ⟨k,by rw [show key j-key i-(key j-key k)=key k-key i by omega];exact clash_band lt⟩
  have := key_early h
  refine ⟨j,?_⟩
  unfold Band key at *
  omega

lemma Special.small (e : Special d) (q : ∀ i : ℕ, t ≠ 4*i) (l : d ≤ 100*scale t) :
    d ≤ scale t := by
  obtain ⟨j,r⟩ := e
  rcases lt_or_gt_of_ne (q j) with h|h
  · have := apart h
    have := scale_pos t
    unfold Band at r;omega
  exact r.earlier h

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

variable [Palette]

variable {C : Conflict} {A : Set ℤ} {d e x y R : ℤ} {i j t : ℕ}

lemma core_sidon (C : Conflict) : Sidon (core C) :=
  (seed_valid C ∅).2.down (core_lower _ _)

lemma core_positive (C : Conflict) : Positive (core C) :=
  fun _ h => (seed_valid C ∅).1 (core_lower _ _ h)

lemma core_row (u : x ∈ core C) :
    x ∈ origin ∨ ∃ t, Place ∅ t x ∧ ∀ n, t=4*n+3 → compulsory C (n+1) := by
  rcases u with h|⟨n,r|⟨_,r⟩|⟨c,r⟩⟩
  · exact Or.inl h
  all_goals right
  · exact ⟨_,Place.gates_iff.mpr (Set.mem_insert_of_mem _ r),fun _ e => by omega⟩
  · exact ⟨_,Place.guard_iff.mpr r,fun _ e => by omega⟩
  exact ⟨_,Place.offer_iff.mpr ⟨c.regular,r⟩,fun k e => by rwa [show k=n by omega]⟩

lemma core_inside (C : Conflict) : core C ⊆ World := by
  intro x hx
  obtain h|⟨_,a,_⟩ := core_row hx
  · exact Or.inl h
  exact a.world

lemma no_marker (p : Place ∅ t x) (i : ℕ) : t≠4*i := by
  rintro rfl
  exact (Place.mark_iff.mp p).1.elim

lemma core_outside (h : x ∈ core C) : ¬Special x := by
  rintro ⟨j,v⟩
  obtain e|⟨t,p,_⟩ := core_row h
  · have := (origin_small e (4*j)).2
    have := scale_pos (4*j)
    have := v.1
    omega
  exact no_marker p j (p.band.tag v)

lemma core_gap (h : Gap (core C) d) (k : Special d) : compulsory C d := by
  obtain ⟨x,a,b⟩ := h
  obtain ⟨j,w⟩ := k
  have l := w.positive
  have e : x<x+d := by omega
  have z : Band (4*j) (x+d-x) := by rwa [add_sub_cancel_left]
  obtain f|⟨t,q,c⟩ := core_row b
  · have := (origin_small f (4*j)).2
    have := core_positive C a
    have := w.1
    omega
  obtain f|⟨s,p,_⟩ := core_row a
  · exact (no_marker q j ((q.above_band f).tag z)).elim
  rcases (p.le q e).eq_or_lt with rfl|lt
  · rcases p.internal q e with ⟨n,_,h,_⟩|⟨n,u,_,m⟩|⟨m,v⟩
    · exact h.elim
    · rw [add_sub_cancel_left] at m
      rw [m]
      exact c n u
    exact (v j (m.tag z)).elim
  exact (no_marker q j ((p.distinct q lt).tag z)).elim

lemma core_gap_even (b : Bipartite C) (u : A ⊆ core C) (w : Special d) (h : d%4=0) :
    ¬Gap A d := by
  intro a
  have := (core_gap (a.mono u) w).mod_four b
  omega

lemma core_double (b : Bipartite C) (u : A ⊆ core C) (w : compulsory C d) :
    ¬Gap A (2*d) := by
  have m := w.mod_four b
  rw [two_mul]
  exact core_gap_even b u (w.sum w le_rfl) (by omega)

lemma incompatible_gaps (b : Bipartite C) (u : A ⊆ core C) (w : compulsory C d)
    (v : compulsory C e) (l : e<d) : ¬Gap A (d-e) ∧ ¬Gap A (d+e) := by
  have m := w.mod_four b
  have t := v.mod_four b
  exact ⟨core_gap_even b u (w.sub v l) (by omega),core_gap_even b u (w.sum v l.le) (by omega)⟩

omit [Palette] in
lemma DoubleGap.small (h : DoubleGap A d) (w : Within A R) :
    d ≤ 2*R := by
  obtain ⟨_,a,_,b,_,c,_,e,t⟩ := h
  have := w _ a;have := w _ b;have := w _ c;have := w _ e;omega

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical



variable {A B : Set ℤ} {C : Conflict} {z d e x y R : ℤ} {s : ℕ}

lemma no_delta (a : ¬DoubleGap A d) (u : x ∈ A) (v : y ∈ A) : x≠y+d := by
  intro h
  exact a ⟨_,u,_,v,_,v,_,v,by omega⟩

lemma no_gap_eq (a : ¬Gap A d) (u : x ∈ A) (v : y ∈ A) : x≠y+d := by
  intro h
  exact a ⟨y,v,h ▸ u⟩

lemma lock_sum (u : x ∈ A ∪ lock R z) (v : y ∈ A ∪ lock R z) :
    (x ∈ A ∧ y ∈ A) ∨
    (∃ a ∈ A, x+y=10*R+a ∨ x+y=30*R+a ∨ x+y=40*R-z+a) ∨
    (x+y=20*R ∨ x+y=40*R ∨ x+y=50*R-z ∨ x+y=60*R ∨ x+y=70*R-z ∨ x+y=80*R-2*z) := by
  simp only [Set.mem_union,lock,tip,pins,Set.mem_insert_iff,Set.mem_singleton_iff] at u v
  rcases u with u|rfl|rfl|rfl <;> rcases v with v|rfl|rfl|rfl
  all_goals
    first | exact Or.inl ⟨u,v⟩ | right;right;omega |
      right;left;exact ⟨_,u,by omega⟩ | right;left;exact ⟨_,v,by omega⟩

lemma lock_preserve (p : Within A R) (l : 0<z) (h : z≤d) (r : d≤R)
    (out : ∀ a ∈ A, ¬(d≤a ∧ a≤2*d)) (b : ¬DoubleGap A d) :
    ¬DoubleGap (A ∪ lock R z) d := by
  rintro ⟨a,i,f,j,g,k,u,m,w⟩
  rcases lock_sum i j with ⟨i',j'⟩|⟨x,hx,t⟩|t <;>
    rcases lock_sum k m with ⟨k',m'⟩|⟨y,hy,v⟩|v
  all_goals
    try have aa := p _ i'
    try have bb := p _ j'
    try have cc := p _ k'
    try have dd := p _ m'
    try have xx := p _ hx
    try have yy := p _ hy
    try have nx := out _ hx
    try have ny := out _ hy
    try have e := no_delta b hx hy
    first | exact b ⟨_,i',_,j',_,k',_,m',w⟩ | omega

lemma pair_sum (u : x ∈ A ∪ pair R e) (v : y ∈ A ∪ pair R e) :
    (x ∈ A ∧ y ∈ A) ∨ (∃ a ∈ A, x+y=10*R+a ∨ x+y=10*R+e+a) ∨
    (x+y=20*R ∨ x+y=20*R+e ∨ x+y=20*R+2*e) := by
  simp only [Set.mem_union,pair,Set.mem_insert_iff,Set.mem_singleton_iff] at u v
  rcases u with u|rfl|rfl <;> rcases v with v|rfl|rfl
  all_goals
    first | exact Or.inl ⟨u,v⟩ | right;right;omega |
      right;left;exact ⟨_,u,by omega⟩ | right;left;exact ⟨_,v,by omega⟩

lemma pair_preserve (p : Within A R) (l : 0<e) (h : e<d) (r : d≤R)
    (w : d ≠ 2*e) (f : ¬Gap A (d-e)) (g : ¬Gap A (d+e)) (b : ¬DoubleGap A d) :
    ¬DoubleGap (A ∪ pair R e) d := by
  rintro ⟨a,i,q,j,u,k,v,m,z⟩
  rcases pair_sum i j with ⟨i',j'⟩|⟨x,hx,t⟩|t <;>
    rcases pair_sum k m with ⟨k',m'⟩|⟨y,hy,o⟩|o
  all_goals
    try have aa := p _ i'
    try have bb := p _ j'
    try have cc := p _ k'
    try have dd := p _ m'
    try have xx := p _ hx
    try have yy := p _ hy
    try have nd := no_delta b hx hy
    try have ef := no_gap_eq f hx hy
    try have eg := no_gap_eq g hx hy
    first | exact b ⟨_,i',_,j',_,k',_,m',z⟩ | omega

variable [Palette] in
lemma far_bound (p : Within A (scale s)) (v : ∀ x ∈ B, Place ∅ s x)
    (q : ∀ i, s ≠ 4*i) (w : compulsory C d) (a : DoubleGap (A ∪ B) d) :
    d ≤ scale s := by
  apply w.special.small q
  have t : Within (A ∪ B) (50*scale s) := by
    rintro x (hx|hx)
    · have := p _ hx;omega
    exact ⟨(v x hx).band.positive,(v x hx).bound.2⟩
  have := a.small t;omega

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! Construct a subset of the old core. An exclusion triple is included
only if the point it excludes is not already blocked by a three-term
relation. Reserving future differences in the double sumset is crucial. -/

variable [Palette]

def protect (A : Set ℤ) (n : ℕ) :=
  if (n:ℤ)+1 ∉ World ∧ ¬Blocked A (n+1) then A ∪ guardSet n else A

def force (C : Conflict) (A : Set ℤ) (n : ℕ) :=
  if compulsory C (n+1) then A ∪ offer n else A

def stages (C : Conflict) : ℕ → Set ℤ
  | 0 => origin
  | n+1 => force C (protect (stages C n) n) n

def reduced (C : Conflict) : Set ℤ := ⋃ n, stages C n

structure Ready (C : Conflict) (A : Set ℤ) (n s : ℕ) : Prop where
  sub : A ⊆ core C
  small : Within A (scale s)
  triple : Three A
  reserve : ∀ d : ℤ, (n:ℤ)<d → compulsory C d → ¬DoubleGap A d

variable {A B : Set ℤ} {C : Conflict} {n s t : ℕ} {d x : ℤ}

lemma Ready.later (p : Ready C A n s) (l : s ≤ t) : Ready C A n t :=
  ⟨p.sub,fun _ h => ⟨(p.small _ h).1,(p.small _ h).2.trans (scale_mono l)⟩,p.triple,p.reserve⟩

lemma protect_incl (A : Set ℤ) (n : ℕ) : A ⊆ protect A n := by
  unfold protect
  split
  · exact Set.subset_union_left
  exact Set.Subset.rfl

lemma force_incl (C : Conflict) (A : Set ℤ) (n : ℕ) : A ⊆ force C A n := by
  unfold force
  split
  · exact Set.subset_union_left
  exact Set.Subset.rfl

lemma stages_mono (C : Conflict) : Monotone (stages C) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [stages]
  exact (protect_incl _ _).trans (force_incl _ _ _)

lemma later_bound (p : Within A (scale s)) (u : ∀ x ∈ B, Place ∅ s x) (l : s<t) :
    Within (A ∪ B) (scale t) := by
  rintro x (a|b)
  · exact ⟨(p _ a).1,(p _ a).2.trans (scale_mono l.le)⟩
  exact ⟨(u x b).band.positive,(u x b).band.earlier l⟩

lemma Ready.protect_step (p : Ready C A n (4*n+2)) :
    Ready C (protect A n) n (4*n+3) := by
  unfold protect
  split
  · next h =>
    have sub : A ∪ guardSet n ⊆ core C := by
      rintro x (a|a)
      · exact p.sub a
      exact Or.inr ⟨n,Or.inr (Or.inl ⟨h.1,a⟩)⟩
    have v : ∀ x ∈ guardSet n, Place ∅ (4*n+2) x := fun _ a => Place.guard_iff.mpr a
    refine ⟨sub,later_bound p.small v (by omega),
      p.triple.guard p.small (by omega) (guard_le n) h.2 ((core_sidon C).down sub),?_⟩
    intro d k w a
    have r := far_bound p.small v (fun _ e => by omega) w a
    exact lock_preserve p.small (by omega : 0<(n:ℤ)+1) (by omega) r
      (fun _ i g => core_outside (p.sub i) (w.interval g.1 g.2)) (p.reserve d k w) a
  exact p.later (by omega)

lemma Ready.force_step (p : Ready C A n (4*n+3)) (b : Bipartite C) :
    Ready C (force C A n) (n+1) (4*(n+1)+2) := by
  unfold force
  split
  · next h =>
    have sub : A ∪ offer n ⊆ core C := by
      rintro x (a|a)
      · exact p.sub a
      exact Or.inr ⟨n,Or.inr (Or.inr ⟨h,a⟩)⟩
    have v : ∀ x ∈ offer n, Place ∅ (4*n+3) x :=
      fun _ a => Place.offer_iff.mpr ⟨h.regular,a⟩
    refine ⟨sub,later_bound p.small v (by omega),
      p.triple.pair p.small (by omega) (offer_le n) (p.reserve _ (by omega) h)
        (core_double b p.sub h) ((core_sidon C).down sub),?_⟩
    intro d k w a
    have r := far_bound p.small v (fun _ e => by omega) w a
    have l : (n:ℤ)+1<d := by omega
    have m := w.mod_four b
    have t := h.mod_four b
    obtain ⟨u,j⟩ := incompatible_gaps b p.sub w h l
    exact pair_preserve p.small (by omega) l r (by omega) u j (p.reserve _ (by omega) w) a
  have f : Ready C A n (4*(n+1)+2) := p.later (by omega)
  exact ⟨f.sub,f.small,f.triple,fun _ h => f.reserve _ (by omega)⟩

lemma stages_ready (b : Bipartite C) (n : ℕ) : Ready C (stages C n) n (4*n+2) := by
  induction n with
  | zero =>
    rw [stages]
    refine ⟨fun _ p => Or.inl p,fun _ h => origin_small h _,Palette.triple,?_⟩
    intro d _ q a
    obtain ⟨j,t⟩ := q.special
    have r := a.small (R:=scale (4*j)) (fun _ u => origin_small u _)
    have := t.1
    have := scale_pos (4*j)
    omega
  | succ n ih => rw [stages];exact ih.protect_step.force_step b

lemma reduced_three (b : Bipartite C) : Three (reduced C) :=
  Three.chain (fun n => (stages_ready b n).triple) (stages_mono C)

lemma reduced_core (b : Bipartite C) : reduced C ⊆ core C :=
  Set.iUnion_subset fun n => (stages_ready b n).sub

lemma protect_sub (C : Conflict) (n : ℕ) : protect (stages C n) n ⊆ reduced C :=
  (force_incl C _ _).trans (Set.subset_iUnion (stages C) (n+1))

lemma reduced_offers (v : compulsory C (n+1)) : offer n ⊆ reduced C := by
  apply Set.Subset.trans _ (Set.subset_iUnion (stages C) (n+1))
  rw [stages,force,if_pos v]
  exact Set.subset_union_right

lemma outsider_blocked (_b : Bipartite C) (a : (n:ℤ)+1 ∉ World) :
    Blocked (reduced C) (n+1) := by
  by_cases q : Blocked (stages C n) (n+1)
  · obtain ⟨x,i,y,j,z,k,h⟩ := q
    have f := Set.subset_iUnion (stages C) n
    exact ⟨x,f i,y,f j,z,f k,h⟩
  have g : guardSet n ⊆ reduced C := by
    apply Set.Subset.trans _ (protect_sub C n)
    rw [protect,if_pos ⟨a,q⟩]
    exact Set.subset_union_right
  let R := scale (4*n+2)
  exact ⟨10*R,g (by simp [guardSet,lock,pins,R]),30*R,g (by simp [guardSet,lock,pins,R]),
    40*R-((n:ℤ)+1),g (by simp [guardSet,lock,tip,R]),by omega⟩

lemma reduced_inside (b : Bipartite C) (s : Sidon B) (p : Positive B)
    (ab : reduced C ⊆ B) : B ⊆ World := by
  intro x hx
  have v := p hx
  let n := (x-1).toNat
  have r : x=(n:ℤ)+1 := by unfold n;omega
  rw [r] at hx ⊢
  by_contra e
  exact (outsider_blocked b e).ban s ab
    (fun k => e (core_inside C (reduced_core b k))) hx

lemma reduced_infinite (b : Bipartite C) : (reduced C).Infinite := by
  intro fin
  have hf : (reduced C).Finite := fin
  obtain ⟨m,v⟩ := hf.bddAbove
  let n := 2*m.natAbs+1
  have r : scale n ∉ World := by
    rintro (h|⟨s,g⟩)
    · have := (origin_small h 0).2
      have := apart (show 0<n by unfold n;omega)
      have := scale_pos 0
      omega
    exact g.band.not_scale n rfl
  have h := scale_bound n
  let j := (scale n-1).toNat
  have e : scale n=(j:ℤ)+1 := by unfold j;omega
  rw [e] at r
  obtain ⟨_,a,_,c,_,f,u⟩ := outsider_blocked b r
  have := v a
  have := v c
  have := core_positive C (reduced_core b f)
  have hm : 2*m < (n:ℤ) := by unfold n;omega
  omega

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

variable [Palette]

variable {B : Set ℤ} {S T : Set ℕ} {C : Conflict} {i j : ℕ}

lemma clash_reduced (s : Sidon B) (ab : reduced C ⊆ B)
    (x : key i ∈ B) (y : key j ∈ B) (l : i<j) (v : level i ≠ level j) : ¬ C i j := by
  intro w
  let n := (key j-key i-1).toNat
  have pos := (clash_band l).positive
  have e : (n:ℤ)+1 = key j-key i := by unfold n;omega
  have sub : offer n ⊆ B := (reduced_offers ⟨i,j,l,v,w,e⟩).trans ab
  have g : key i+((n:ℤ)+1) ∈ B := by rw [show key i+((n:ℤ)+1)=key j by omega];exact y
  have a : 10*scale (4*n+3) ∈ B := sub (by simp [offer,pair])
  have b : 10*scale (4*n+3)+((n:ℤ)+1) ∈ B := sub (by simp [offer,pair])
  exact key_not_left i n ((s.unique (d:=(n:ℤ)+1) (by omega) ⟨_,x,g⟩).unique ⟨x,g⟩ ⟨a,b⟩)

/-- Conversely, the marked pairs of every positive Sidon extension give
a compatible selection. No assumption of completeness is needed. -/
theorem Sidon.recover_reduced (bip : Bipartite C) (s : Sidon B) (p : Positive B) (ab : reduced C ⊆ B) :
    ∃ S ⊆ Set.univ, Compatible C S ∧
      ∀ n : ℕ, Gap B (label n) ↔ ∃ i ∈ S, level i=n := by
  let R := {i : ℕ | key i ∈ B ∧ key i+label (level i) ∈ B}
  have uni : ∀ ⦃i j⦄, i ∈ R → j ∈ R → level i=level j → i=j := by
    intro i j hi hj eq
    have v : key j+label (level i) ∈ B := by rw [eq];exact hj.2
    have d := s.unique (label_pos (level i)) ⟨_,hi⟩
    have e : key i=key j := d.unique hi ⟨hj.1,v⟩
    exact key_only (show key i ∈ mark j by rw [e];exact key_mark _)
  refine ⟨R,Set.subset_univ R,⟨uni,?_⟩,?_⟩
  · intro i j hi hj t
    exact clash_reduced s ab hi.1 hj.1 t (fun h => t.ne (uni hi hj h))
  intro n
  constructor
  · rintro ⟨x,u,v⟩
    have inside := reduced_inside bip s p ab
    obtain ⟨i,rfl,m⟩ := world_level (inside u) (inside v)
    exact ⟨i,⟨u,by rw [m];exact v⟩,m⟩
  rintro ⟨i,u,rfl⟩
  exact ⟨_,u⟩

lemma recover_reduced_choice (bip : Bipartite C) (p : Perfect B) (ab : reduced C ⊆ B) : CompleteChoice C Set.univ := by
  obtain ⟨S,sub,c,r⟩ := p.sidon.recover_reduced bip p.1 ab
  exact ⟨S,sub,c,fun n => (r n).mp (p.2 _ (label_pos n)).exists⟩

theorem reduced_equiv (b : Bipartite C) :
    Extendible (reduced C) ↔ CompleteChoice C Set.univ := by
  constructor
  · exact fun ⟨_,s,p⟩ => recover_reduced_choice b p s
  intro choice
  obtain ⟨B,h,p⟩ := choice.extend
  exact ⟨B,(reduced_core b).trans ((core_lower _ _).trans h),p⟩

/-! A conflict is imposed only between levels of opposite parity.
A longer word on the other side compares any two words on the same side. -/

def across (T : Set ℕ) : Conflict :=
  fun i j => shade (level i) ≠ shade (level j) ∧ (i ∉ T ∨ j ∉ T ∨ conflict i j)

omit [Palette] in
lemma across_bip (T : Set ℕ) : Bipartite (across T) := fun _ _ c => c.1

omit [Palette] in
lemma Compatible.across_pair (c : Compatible (across T) S)
    (hi : i ∈ S) (hj : j ∈ S) (q : shade (level i) ≠ shade (level j)) :
    i ∈ T ∧ Agree (min (level i) (level j)) (row i) (row j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨Classical.byContradiction fun b => c.allow hi hj h ⟨q,Or.inl b⟩,
      Classical.byContradiction fun b => c.allow hi hj h ⟨q,Or.inr (Or.inr b)⟩⟩
  · exact (q rfl).elim
  have a : Agree (min (level j) (level i)) (row j) (row i) :=
    not_not.mp fun b => c.allow hj hi h ⟨Ne.symm q,Or.inr (Or.inr b)⟩
  exact ⟨Classical.byContradiction fun b => c.allow hj hi h ⟨Ne.symm q,Or.inr (Or.inl b)⟩,
    fun k t => (a k (by rwa [min_comm])).symm⟩

omit [Palette] in
theorem across_equiv (T : Set ℕ) :
    CompleteChoice (across T) Set.univ ↔ CompleteChoice conflict T := by
  constructor
  · rintro ⟨S,_,c,f⟩
    refine ⟨S,?_,⟨c.unique,?_⟩,f⟩
    · intro i hi
      obtain ⟨j,hj,e⟩ := f (level i+1)
      exact (c.across_pair hi hj (by unfold shade;omega)).1
    intro i j hi hj _ b
    by_cases q : shade (level i) ≠ shade (level j)
    · exact b (c.across_pair hi hj q).2
    obtain ⟨k,hk,e⟩ := f (max (level i) (level j)+1)
    have v : shade (level i) ≠ shade (level k) := by unfold shade at *;omega
    have w : shade (level j) ≠ shade (level k) := by unfold shade at *;omega
    apply b
    intro t h
    exact ((c.across_pair hi hk v).2 t (by omega)).trans
      ((c.across_pair hj hk w).2 t (by omega)).symm
  rintro ⟨S,sub,c,f⟩
  refine ⟨S,Set.subset_univ _,⟨c.unique,?_⟩,f⟩
  rintro i j hi hj h ⟨_,a|a|a⟩
  · exact a (sub hi)
  · exact a (sub hj)
  exact c.allow hi hj h a

lemma reduced_path (p x : Stream) :
    Extendible (reduced (across (vertices p x))) ↔ Accepts p x := by
  rw [reduced_equiv (across_bip _),across_equiv,←extension_equiv,encode_path]

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! The graph depends on the parameter. For a given gap there is
at most one relevant edge, and each output coordinate stabilizes
after an explicitly bounded number of construction stages. -/

variable [Palette]

open Filter Topology MeasureTheory

def signal (p : Stream → Stream) (x : Stream) : Conflict := across (vertices (p x) x)

def tripleMap (p : Stream → Stream) (x : Stream) : Bits := bits (reduced (signal p x))

variable {p : Stream → Stream} {i j k l : ℕ}

lemma edge_unique (a : i<j) (b : k<l) (e : key j-key i=key l-key k) :
    i=k ∧ j=l := by
  have v := clash_band a
  rw [e] at v
  have := v.tag (clash_band b)
  have h : j=l := by omega
  subst l
  have f : key i=key k := by omega
  exact ⟨key_only (by rw [f];exact key_mark _),rfl⟩

omit [Palette] in
lemma signal_local (hp : Continuous p) (x : Stream) (i j : ℕ) :
    ∀ᶠ y in 𝓝 x, signal p y i j ↔ signal p x i j := by
  have value (n : ℕ) : ∀ᶠ y in 𝓝 x,
      p y (code (level n) y (row n))=p x (code (level n) x (row n)) := by
    have e := (continuous_value p hp _ (continuous_code (level n) (row n))).tendsto x
    rwa [nhds_discrete ℕ,tendsto_pure] at e
  exact ((value i).and (value j)).mono fun y h => by
    simp only [signal,across,vertices,Set.mem_ofPred_eq,h.1,h.2]

lemma compulsory_local (hp : Continuous p) (x : Stream) (d : ℤ) :
    ∀ᶠ y in 𝓝 x, compulsory (signal p y) d ↔ compulsory (signal p x) d := by
  by_cases h : ∃ i j : ℕ, i<j ∧ d=key j-key i
  · obtain ⟨i,j,a,r⟩ := h
    have eq (C : Conflict) :
        compulsory C d ↔ level i ≠ level j ∧ C i j := by
      constructor
      · rintro ⟨k,l,b,u,w,t⟩
        obtain ⟨rfl,rfl⟩ := edge_unique a b (r.symm.trans t)
        exact ⟨u,w⟩
      exact fun g => ⟨i,j,a,g.1,g.2,r⟩
    exact (signal_local hp x i j).mono fun y g => by rw [eq,eq,g]
  have none (C : Conflict) : ¬compulsory C d := fun ⟨i,j,u,_,_,e⟩ => h ⟨i,j,u,e⟩
  exact Eventually.of_forall (fun _ => iff_of_false (none _) (none _))

lemma stages_local (hp : Continuous p) (x : Stream) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, stages (signal p y) n=stages (signal p x) n := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ n ih =>
    exact (ih.and (compulsory_local hp x (n+1))).mono fun y h => by
      simp only [stages,force,h.1,h.2]

lemma reduced_early (C : Conflict) (z : ℤ) (n : ℕ) (b : z≤n) :
    z ∈ reduced C ↔ z ∈ stages C n := by
  refine ⟨?_,fun a => Set.mem_iUnion.mpr ⟨n,a⟩⟩
  intro h
  obtain ⟨m,w⟩ := Set.mem_iUnion.mp h
  induction m with
  | zero => exact stages_mono C (Nat.zero_le n) w
  | succ m ih =>
    by_cases e : m<n
    · exact stages_mono C e w
    apply ih
    have u : z ∉ guardSet m := fun a => by
      have v := ((Place.guard_iff (S:=∅)).mpr a).band.1
      have := scale_bound (4*m+2)
      omega
    have t : z ∉ offer m := by
      have := scale_bound (4*m+3)
      simp only [offer,pair,Set.mem_insert_iff,Set.mem_singleton_iff]
      omega
    rw [stages] at w
    unfold force protect at w
    split_ifs at w <;> simp_all only [Set.mem_union,or_false]

theorem continuous_tripleMap (hp : Continuous p) : Continuous (tripleMap p) := by
  apply continuous_pi
  intro z
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto _ _ (𝓝 (tripleMap p x z))
  rw [nhds_discrete Bool,tendsto_pure]
  exact (stages_local hp x z.toNat).mono fun y h => by
    simp only [tripleMap,bits,reduced_early _ z z.toNat (by omega),h]

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! Complexity and order of the same completion problem. -/

open MeasureTheory
open OrderCompletion (Bh Uses Bag)

variable {A : Set ℤ} {h : ℕ}

lemma Three.isSidon (u : Three A) : Sidon A := by
  intro a b c d pa pb pc pd e
  have t := u pa pb pc pc pd pc (by omega)
  have ha : a ∈ ({c,d,c} : Multiset ℤ) := by rw [←t];simp
  simp at ha
  tauto

lemma three_iff : Three A ↔ Bh 3 A := by
  constructor
  · intro t u v p q c l w
    by_cases n : u.card ≤ 2
    · exact OrderCompletion.Sidon.bh t.isSidon p q c n w
    obtain ⟨a,b,x,rfl⟩ := Multiset.card_eq_three.mp (by omega : u.card=3)
    obtain ⟨d,e,y,rfl⟩ := Multiset.card_eq_three.mp (by omega : v.card=3)
    exact t (p a (by simp)) (p b (by simp)) (p x (by simp))
      (q d (by simp)) (q e (by simp)) (q y (by simp)) (by simpa [add_assoc] using w)
  intro t a b c d e f pa pb pc pd pe pf w
  exact t (u:={a,b,c}) (v:={d,e,f}) (by simp [Uses,pa,pb,pc])
    (by simp [Uses,pd,pe,pf]) (by simp) (by simp) (by simpa [add_assoc] using w)

def InputOrder (h : ℕ) (A : Set ℤ) : Prop := A.Infinite ∧ Positive A ∧ Bh h A

def atOrder (h : ℕ) : Set Bits :=
  {a | InputOrder h (readSet a) ∧ Extendible (readSet a)}

variable [Palette] in
lemma tripleMap_spec (l : h≤3) (p : Stream → Stream) (x : Stream) :
    InputOrder h (readSet (tripleMap p x)) ∧
    (Extendible (readSet (tripleMap p x)) ↔ Accepts (p x) x) := by
  unfold tripleMap signal
  rw [read_bits]
  have b := across_bip (vertices (p x) x)
  exact ⟨⟨reduced_infinite b,fun _ a => core_positive _ (reduced_core b a),
    OrderCompletion.smaller (three_iff.mp (reduced_three b)) l⟩,reduced_path _ _⟩

/-- Even with the promise of an infinite positive B₃ input, the problem
admits a continuous reduction from every analytic set in Baire space. -/
theorem hard_at_order (l : h≤3) {H : Set Stream} (a : AnalyticSet H) :
    ∃ f : Stream → Bits, Continuous f ∧ ∀ x,
      InputOrder h (readSet (f x)) ∧ (x ∈ H ↔ Extendible (readSet (f x))) := by
  let _ : Palette := plain
  obtain ⟨p,hp⟩ := universal_codes a
  refine ⟨tripleMap (fun _ => p),continuous_tripleMap continuous_const,fun x => ?_⟩
  have e := tripleMap_spec l (fun _ => p) x
  exact ⟨e.1,(hp x).symm.trans e.2.symm⟩

theorem no_test_at_order (l : h≤3) (D : Set Bits)
    (spec : ∀ a : Bits, InputOrder h (readSet a) → (a ∈ D ↔ Extendible (readSet a))) :
    ¬ MeasurableSet D := by
  let _ : Palette := plain
  intro m
  have e : {p : Stream | Accepts p p} = (tripleMap id) ⁻¹' D := by
    ext x
    have b := tripleMap_spec l id x
    exact b.2.symm.trans (spec _ b.1).symm
  exact diagonal_not_borel (e.symm ▸ m.preimage (continuous_tripleMap continuous_id).measurable)

theorem automatic_iff (h : ℕ) :
    (∀ A : Set ℤ, InputOrder h A → Extendible A) ↔ 4≤h := by
  rw [←OrderCompletion.perfect_threshold]
  exact ⟨fun f A i p b => f A ⟨i,p,b⟩,fun f A v => f A v.1 v.2.1 v.2.2⟩

lemma infinite_test (A : Set ℤ) :
    A.Infinite ↔ ∀ F : Finset ℤ, ∃ z ∈ A, z ∉ F := by
  refine ⟨fun a => a.exists_notMem_finset,?_⟩
  intro u fin
  have f : A.Finite := fin
  obtain ⟨z,h,k⟩ := u f.toFinset
  exact k (f.mem_toFinset.mpr h)

theorem borel_input (h : ℕ) : MeasurableSet {a : Bits | InputOrder h (readSet a)} := by
  have point (x : ℤ) : Measurable (fun a : Bits => x ∈ readSet a) :=
    (measurable_pi_apply x).eq measurable_const
  have uses (u : Bag) : Measurable (fun a : Bits => Uses (readSet a) u) :=
    Measurable.forall fun x => Measurable.imp measurable_const (point x)
  apply measurableSet_setOfPred.mpr
  apply Measurable.and
  · simp only [infinite_test]
    exact Measurable.forall fun F => Measurable.exists fun x => (point x).and measurable_const
  apply Measurable.and
  · exact Measurable.forall fun x => (point x).imp measurable_const
  exact Measurable.forall fun u => Measurable.forall fun v =>
    (uses u).imp ((uses v).imp measurable_const)

theorem analytic_at_order (h : ℕ) : AnalyticSet (atOrder h) := by
  let F := {q : Bits × Bits | InputOrder h (readSet q.1) ∧
    readSet q.1 ⊆ readSet q.2 ∧ Perfect (readSet q.2)}
  have m : MeasurableSet F := ((borel_input h).preimage measurable_fst).inter measurable_witnesses
  have e : atOrder h=Prod.fst '' F := by
    ext a
    constructor
    · rintro ⟨i,B,s,p⟩
      refine ⟨(a,bits B),?_,rfl⟩
      change InputOrder h (readSet a) ∧ readSet a ⊆ readSet (bits B) ∧ Perfect (readSet (bits B))
      rw [read_bits]
      exact ⟨i,s,p⟩
    rintro ⟨⟨a,b⟩,⟨i,s,p⟩,rfl⟩
    exact ⟨i,readSet b,s,p⟩
  rw [e]
  exact m.analyticSet_image measurable_fst

/-- The first order that admits a Borel test is exactly the first
order at which every infinite positive input can be completed. -/
theorem borel_iff_four (h : ℕ) : MeasurableSet (atOrder h) ↔ 4≤h := by
  constructor
  · intro m
    by_contra! lt
    exact no_test_at_order (h:=h) (by omega) (atOrder h)
      (fun _ i => ⟨fun r => r.2,fun p => ⟨i,p⟩⟩) m
  intro l
  have e : atOrder h={a : Bits | InputOrder h (readSet a)} := by
    ext a
    exact ⟨fun r => r.1,fun r => ⟨r,(automatic_iff h).mpr l _ r⟩⟩
  rw [e]
  exact borel_input h

theorem completion_dichotomy (h : ℕ) :
    AnalyticSet (atOrder h) ∧
    (MeasurableSet (atOrder h) ↔ 4≤h) ∧
    ((∀ A : Set ℤ, InputOrder h A → Extendible A) ↔ 4≤h) ∧
    (h≤3 → ∀ H : Set Stream, AnalyticSet H →
       ∃ f : Stream → Bits, Continuous f ∧ ∀ x,
         InputOrder h (readSet (f x)) ∧ (x ∈ H ↔ Extendible (readSet (f x)))) :=
  ⟨analytic_at_order h,borel_iff_four h,automatic_iff h,fun l _ a => hard_at_order l a⟩

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! The complexity persists in every finite cylinder of B₃ sets,
even with a bound on the growth of every positive Sidon superset. -/

open MeasureTheory

variable {F : Set ℤ} {M : ℕ}

lemma triple_control (u : Three F) (b : Within F M) (R : ℕ → ℕ) (C : Conflict)
    (v : Bipartite C) :
    let _ : Palette := coloured u.isSidon u b R
    control F M R (reduced C) := by
  let _ : Palette := coloured u.isSidon u b R
  refine ⟨Set.subset_iUnion (stages C) 0,?_⟩
  intro B h p s
  have y := reduced_inside v s p h
  have w : (M:ℤ) ≤ scale 0 := by
    change (M:ℤ) ≤ tinted M R 0
    simp only [tinted,radii,request]
    omega
  refine ⟨fun _ hx l => world_initial y w hx l,fun n => ?_⟩
  have d : (R n:ℤ) ≤ scale (n/3) := by
    change (R n:ℤ) ≤ tinted M R (n/3)
    have := radii_large M R n
    unfold tinted
    omega
  exact le_trans (world_bound y d) (by omega)

theorem local_three (u : Three F) (b : Within F M) (R : ℕ → ℕ)
    {H : Set Stream} (a : AnalyticSet H) :
    ∃ f : Stream → Bits, Continuous f ∧ ∀ x,
      InputOrder 3 (readSet (f x)) ∧ control F M R (readSet (f x)) ∧
      (x ∈ H ↔ Extendible (readSet (f x))) := by
  let _ : Palette := coloured u.isSidon u b R
  obtain ⟨p,hp⟩ := universal_codes a
  refine ⟨tripleMap (fun _ => p),continuous_tripleMap continuous_const,fun x => ?_⟩
  have e := tripleMap_spec (h:=3) le_rfl (fun _ => p) x
  refine ⟨e.1,?_,(hp x).symm.trans e.2.symm⟩
  unfold tripleMap
  rw [read_bits]
  exact triple_control u b R _ (across_bip _)

theorem local_no_test (u : Three F) (b : Within F M) (R : ℕ → ℕ) (D : Set Bits)
    (spec : ∀ a : Bits, InputOrder 3 (readSet a) → control F M R (readSet a) →
      (a ∈ D ↔ Extendible (readSet a))) : ¬MeasurableSet D := by
  let _ : Palette := coloured u.isSidon u b R
  intro m
  have e : {p : Stream | Accepts p p} = (tripleMap id) ⁻¹' D := by
    ext x
    have t := tripleMap_spec (h:=3) le_rfl id x
    have w : control F M R (readSet (tripleMap id x)) := by
      unfold tripleMap
      rw [read_bits]
      exact triple_control u b R _ (across_bip _)
    exact t.2.symm.trans (spec _ t.1 w).symm
  exact diagonal_not_borel (e.symm ▸ m.preimage (continuous_tripleMap continuous_id).measurable)

end SidonTrees
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

open Filter Topology MeasureTheory
open SidonTrees (Bits bits readSet read_bits)

namespace Plan

variable {s : Plan} {A : Set ℤ} {F : ℕ → Set ℤ}

lemma union_limit (F : ℕ → Set ℤ) (D : Set ℤ) :
    (⋃ n, F n ∪ D) = (⋃ n, F n) ∪ D := by
  ext x
  simp [Set.mem_iUnion,exists_or]

lemma accept_limit (s : Plan) (n k : ℕ) (a : Monotone F) :
    ∀ᶠ i in atTop, s.Accept n (F i) k ↔ s.Accept n (⋃ j, F j) k := by
  have w : Monotone (fun i => F i ∪ batch k) :=
    fun _ _ h => Set.union_subset_union_left _ (a h)
  have b := stable_order s.order w
  have c := stable_need s.positive s.order (request n) w
  simp only [union_limit] at b c
  exact (b.and c).mono fun i f => by simp only [Accept,f.1,f.2]

lemma Eligible.stable (a : s.Eligible (⋃ i, F i)) (n : ℕ) (m : Monotone F) :
    ∀ᶠ i in atTop, s.chooseBatch n (F i)=s.chooseBatch n (⋃ j, F j) :=
  (stable_least (Q:=fun i => s.Accept n (F i)) (a.available n)
    (fun j => s.accept_limit n j m)).mono fun _ e => congrArg batch e

/-- Every fixed number of steps makes the same choices eventually
along any increasing exhaustion, including the symmetric truncations. -/
lemma Eligible.limit_segment (a : s.Eligible (⋃ i, F i)) (m : Monotone F) (n : ℕ) :
    ∃ D : Set ℤ, s.segmentAt (⋃ j, F j) n=(⋃ j, F j) ∪ D ∧
      ∀ᶠ i in atTop, s.segmentAt (F i) n=F i ∪ D := by
  induction n with
  | zero => exact ⟨∅,by simp [segmentAt],Eventually.of_forall fun _ => by simp [segmentAt]⟩
  | succ n ih =>
    obtain ⟨D,d,h⟩ := ih
    have w : Monotone (fun i => F i ∪ D) :=
      fun _ _ e => Set.union_subset_union_left _ (m e)
    have t : s.Eligible (⋃ i, F i ∪ D) := by rw [union_limit,←d];exact a.segment n
    have v := t.stable n w
    rw [union_limit] at v
    refine ⟨D ∪ s.chooseBatch n ((⋃ j, F j) ∪ D),?_,?_⟩
    · rw [segmentAt,d,Set.union_assoc]
    exact (h.and v).mono fun i u => by rw [segmentAt,u.1,u.2,Set.union_assoc]

def truncation (A : Set ℤ) (n : ℕ) : Set ℤ := {z ∈ A | |z|≤(n:ℤ)}

lemma truncation_mono (A : Set ℤ) : Monotone (truncation A) := by
  intro i j l x hx
  exact ⟨hx.1,hx.2.trans (by omega)⟩

lemma truncation_all (A : Set ℤ) : ⋃ n, truncation A n=A := by
  ext x
  rw [Set.mem_iUnion]
  exact ⟨fun ⟨_,h⟩ => h.1,fun h => ⟨x.natAbs,h,abs_le.mpr (by omega)⟩⟩

lemma Eligible.truncated (a : s.Eligible A) :
    ∀ᶠ n in atTop, s.Eligible (truncation A n) := by
  obtain ⟨x,b⟩ := a.nonempty
  apply (eventually_ge_atTop x.natAbs).mono
  intro n l
  have f : (truncation A n).Finite :=
    (Set.finite_Icc (-(n:ℤ)) (n:ℤ)).subset (fun _ u => abs_le.mp u.2)
  exact ⟨a.order,a.bh.restrict (fun _ u => u.1),Rare.finite f,⟨x,b,abs_le.mpr (by omega)⟩,a.avoid⟩

def approx (s : Plan) (n : ℕ) (a : Bits) : Bits :=
  bits (s.segmentAt (truncation (readSet a) n) n)

def select (s : Plan) (a : Bits) : Bits := bits (s.output (readSet a))

theorem continuous_approx (s : Plan) (n : ℕ) : Continuous (s.approx n) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have r (x : ℤ) : ∀ᶠ b in 𝓝 a, b x=a x := by
    have u := (continuous_apply x (A:=fun _ : ℤ => Bool)).tendsto a
    rwa [nhds_discrete Bool,tendsto_pure] at u
  have e : ∀ᶠ b in 𝓝 a, ∀ x ∈ Icc (-(n:ℤ)) (n:ℤ), b x=a x :=
    (eventually_all_finset _).mpr fun x _ => r x
  have v : ∀ᶠ b in 𝓝 a, s.approx n b=s.approx n a := by
    apply e.mono
    intro b t
    have u : truncation (readSet b) n=truncation (readSet a) n := by
      ext z
      by_cases h : |z|≤(n:ℤ)
      · simp [truncation,readSet,h,t _ (mem_Icc.mpr (abs_le.mp h))]
      simp [truncation,h]
    rw [approx,approx,u]
  exact tendsto_const_nhds.congr' (v.mono fun _ h => h.symm)

end Plan

end OrderCompletion
end


noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

open Filter Topology MeasureTheory
open SidonTrees (Bits bits readSet read_bits)

namespace Plan

variable {s : Plan} {a : Bits}

lemma limit_bounds (s : Plan) (x : ℤ) (k : ℕ) (l : x.natAbs ≤ k) :
    ∀ m : ℕ, k≤m → |x| ≤ (s.limit m:ℤ) := by
  intro m h
  have f : m≤s.limit m := le_max_left _ _
  exact abs_le.mpr (by omega)

/-- On eligible inputs, the same continuous finite approximations converge
coordinatewise to a simultaneous completion of all required types. -/
theorem converge (e : s.Eligible (readSet a)) :
    Tendsto (fun n => s.approx n a) atTop (𝓝 (s.select a)) := by
  apply tendsto_pi_nhds.mpr
  intro x
  rw [nhds_discrete Bool,tendsto_pure]
  have a' : s.Eligible (⋃ i, truncation (readSet a) i) := by rwa [truncation_all]
  obtain ⟨D,p,q⟩ := a'.limit_segment (truncation_mono _) x.natAbs
  rw [truncation_all] at p
  have u := s.limit_bounds x _ le_rfl
  apply ((eventually_ge_atTop x.natAbs).and (e.truncated.and q)).mono
  intro n h
  simp only [approx,select,bits]
  apply decide_eq_decide.mpr
  rw [←h.2.1.early n x (s.limit_bounds _ _ h.1),h.2.1.early _ _ u,e.early _ _ u,p,h.2.2]
  have v : |x| ≤ (n:ℤ) := abs_le.mpr (by have := h.1;omega)
  simp [truncation,v]

def Succeeds (s : Plan) (a b : Bits) : Prop :=
  Growth (readSet a) (readSet b) s.avoid s.positive s.radii ∧ Bh s.order (readSet b) ∧
  UniqueSigns (readSet b) s.order ∧ (s.positive=false → UniqueSums (readSet b) s.order)

theorem selects (e : s.Eligible (readSet a)) : s.Succeeds a (s.select a) := by
  unfold Succeeds select
  rw [read_bits]
  exact e.correct

theorem selector (s : Plan) (h : 2≤s.order) (u : UniformZero s.avoid) :
    ∃ f : Bits → Bits, ∃ g : ℕ → Bits → Bits,
      (∀ n, Continuous (g n)) ∧
      ∀ a : Bits, (readSet a).Nonempty → Bh (2*s.order) (readSet a) →
        s.Succeeds a (f a) ∧ Tendsto (fun n => g n a) atTop (𝓝 (f a)) := by
  refine ⟨s.select,s.approx,s.continuous_approx,fun a b c => ?_⟩
  have e : s.Eligible (readSet a) := Eligible.of_higher h c b u
  exact ⟨selects e,converge e⟩

end Plan

end OrderCompletion
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! The selector is defined on the subspace of positive instances.
At low orders even a promise of extendibility does not allow a Borel rule. -/

open Filter Topology MeasureTheory

abbrev Solved (h : ℕ) := {a : Bits // a ∈ atOrder h}

def Selects {h : ℕ} (f : Solved h → Bits) : Prop :=
  ∀ a, readSet a.val ⊆ readSet (f a) ∧ Perfect (readSet (f a))

def FirstClass {X : Type} [TopologicalSpace X] (f : X → Bits) : Prop :=
  ∃ g : ℕ → X → Bits, (∀ n, Continuous (g n)) ∧
    ∀ a, Tendsto (fun n => g n a) atTop (𝓝 (f a))

variable {h : ℕ}

lemma firstClass_measurable {f : Solved h → Bits} (a : FirstClass f) : Measurable f := by
  obtain ⟨g,c,t⟩ := a
  exact measurable_of_tendsto_metrizable (fun n => (c n).measurable) (tendsto_pi_nhds.mpr t)

theorem no_borel_choice (l : h≤3) (f : Solved h → Bits) (m : Measurable f) : ¬Selects f := by
  intro b
  obtain ⟨g,u,e⟩ := Measurable.exists_eq_measurable_comp
    (f:=(Subtype.val : Solved h → Bits)) m
  let D := {a : Bits | readSet a ⊆ readSet (g a) ∧ Perfect (readSet (g a))}
  have d : MeasurableSet D := measurable_witnesses.preimage (measurable_id.prodMk u)
  apply no_test_at_order l D _ d
  intro a v
  constructor
  · exact fun w => ⟨readSet (g a),w⟩
  intro p
  rw [e] at b
  exact b ⟨a,v,p⟩

theorem first_class_choice (l : 4≤h) :
    ∃ f : Solved h → Bits, FirstClass f ∧ Selects f := by
  let s : OrderCompletion.Plan := ⟨2,true,∅,fun _ => 0⟩
  have valid (a : Solved h) : s.Eligible (readSet a.val) :=
    OrderCompletion.Plan.Eligible.of_higher (by show 2≤2;decide)
      (OrderCompletion.smaller a.property.1.2.2 l) a.property.1.1.nonempty
      OrderCompletion.UniformZero.empty
  refine ⟨fun a => s.select a.val,
    ⟨fun n a => s.approx n a.val,fun n => (s.continuous_approx n).comp continuous_subtype_val,
      fun a => OrderCompletion.Plan.converge (valid a)⟩,?_⟩
  intro a
  obtain ⟨g,b,u,_⟩ := OrderCompletion.Plan.selects (valid a)
  exact ⟨g.sub,OrderCompletion.perfect_iff.mpr ⟨g.pos a.property.1.2.1,b,u⟩⟩

theorem selector_threshold (h : ℕ) :
    ((∃ f : Solved h → Bits, Measurable f ∧ Selects f) ↔ 4≤h) ∧
    ((∃ f : Solved h → Bits, FirstClass f ∧ Selects f) ↔ 4≤h) := by
  have m : (∃ f : Solved h → Bits, Measurable f ∧ Selects f) → 4≤h := by
    rintro ⟨f,a,b⟩
    by_contra! e
    exact no_borel_choice (by omega) f a b
  have c : (∃ f : Solved h → Bits, FirstClass f ∧ Selects f) →
      ∃ f : Solved h → Bits, Measurable f ∧ Selects f :=
    fun ⟨f,a,b⟩ => ⟨f,firstClass_measurable a,b⟩
  exact ⟨⟨m,fun l => c (first_class_choice l)⟩,⟨fun t => m (c t),first_class_choice⟩⟩

end SidonTrees
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

/-! A finite prefix can be followed by a tail on a coarse lattice.
Duplicating one tail point at a fixed distance preserves the input order. -/

variable {F A B : Set ℤ} {h M : ℕ} {u v : Bag} {d x q : ℤ}

def pitch (h M : ℕ) : ℤ := 2*(h:ℤ)*M+M+1

def shiftMap (h : ℕ) (q y : ℤ) : ℤ := q*((h+1)*y+1)

lemma pitch_gt (h M : ℕ) : (M:ℤ) < pitch h M := by
  have : 0 ≤ 2*(h:ℤ)*M := by positivity
  unfold pitch
  omega

lemma shift_uses (e : Uses (shiftMap h q '' A) u) :
    ∃ v : Bag, Uses A v ∧ v.card=u.card ∧ u.sum=q*((h+1)*v.sum+v.card) ∧
      u=v.map (shiftMap h q) := by
  induction u using Multiset.induction_on with
  | empty => exact ⟨0,uses_empty,rfl,by simp,by simp⟩
  | cons a u ih =>
    obtain ⟨⟨y,p,rfl⟩,w⟩ := uses_cons.mp e
    obtain ⟨v,i,j,k,rfl⟩ := ih w
    refine ⟨y ::ₘ v,uses_cons.mpr ⟨p,i⟩,by simp,?_,by simp⟩
    rw [Multiset.sum_cons,Multiset.sum_cons,Multiset.card_cons,k]
    push_cast
    unfold shiftMap
    ring

lemma residue_step {s t a b : ℤ} (lo : -d < s-t) (hi : s-t < d)
    (e : s+d*a=t+d*b) : s=t ∧ a=b := by
  have div : d ∣ s-t := ⟨b-a,by linear_combination e⟩
  have z : s-t=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (by omega)
  have p : 0<d := by omega
  have f : d*a=d*b := by omega
  exact ⟨by omega,mul_left_cancel₀ p.ne' f⟩

lemma residue_card {i j : ℕ} {s t : ℤ} (a : i≤h) (b : j≤h)
    (e : (h+1:ℤ)*s+i=(h+1:ℤ)*t+j) : i=j ∧ s=t := by
  rw [add_comm _ (i:ℤ),add_comm _ (j:ℤ)] at e
  obtain ⟨m,n⟩ := residue_step (d:=(h:ℤ)+1) (by omega) (by omega) e
  exact ⟨by omega,n⟩

lemma old_bound (b : Limited F M) (a : Uses F u) (l : u.card ≤ h) :
    -((h:ℤ)*M) ≤ u.sum ∧ u.sum ≤ (h:ℤ)*M := by
  have z := a.size b
  have v := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr l) (Int.natCast_nonneg M)
  rw [neg_mul] at z
  omega

lemma separated_union (f : Bh h F) (b : Limited F M) (a : Bh h A) (l : pitch h M ≤ q) :
    Bh h (F ∪ (shiftMap h q '' A)) := by
  intro u v p r c m e
  obtain ⟨u₀,u₁,s,t,rfl⟩ := p.split
  obtain ⟨v₀,v₁,w,z,rfl⟩ := r.split
  rw [Multiset.card_add,Multiset.card_add] at c
  rw [Multiset.card_add] at m
  obtain ⟨i,g,h₁,e₁,j₁⟩ := shift_uses t
  obtain ⟨j,k,h₂,e₂,j₂⟩ := shift_uses z
  rw [Multiset.sum_add,Multiset.sum_add,e₁,e₂] at e
  have z₁ := old_bound b s (by omega : u₀.card≤h)
  have z₂ := old_bound b w (by omega : v₀.card≤h)
  have r : 2*((h:ℤ)*M)<q := by unfold pitch at l;rw [mul_assoc] at l;omega
  obtain ⟨x,y⟩ := residue_step (by omega) (by omega) e
  obtain ⟨l₁,l₂⟩ := residue_card (by omega : i.card≤h) (by omega : j.card≤h) y
  rw [f s w (by omega) (by omega) x,j₁,j₂,a g k l₁ (by omega) l₂]


def lattice (h M : ℕ) : ℤ := pitch h M * (h+1)

def tailSet (h M : ℕ) (A : Set ℤ) := shiftMap h (lattice h M) '' A

def withTail (h M : ℕ) (F A : Set ℤ) := F ∪ tailSet h M A

lemma lattice_gt (h M : ℕ) : pitch h M ≤ lattice h M := by
  have p : 0<pitch h M := by have := pitch_gt h M;omega
  unfold lattice
  exact le_mul_of_one_le_right p.le (by omega)

lemma bits_sum (b : Limited F M) (e : Uses (withTail h M F A) u) (l : u.card≤h) :
    ∃ r k : ℤ, (-((h:ℤ)*M) ≤ r ∧ r ≤ (h:ℤ)*M) ∧ u.sum=r+lattice h M*k := by
  obtain ⟨u,v,w,z,rfl⟩ := e.split
  rw [Multiset.card_add] at l
  obtain ⟨s,_,_,q,_⟩ := shift_uses z
  exact ⟨u.sum,_,old_bound b w (by omega : u.card≤h),by rw [Multiset.sum_add,q]⟩

lemma extra_form (b : Limited F M) (a : x ∈ tailSet h M A)
    (u : Bag) (p : Uses (withTail h M F A ∪ {x+pitch h M}) u) (l : u.card≤h) :
    ∃ v : Bag, ∃ n : ℕ, ∃ r k : ℤ,
      Uses (withTail h M F A) v ∧ u=v+Multiset.replicate n (x+pitch h M) ∧ n≤h ∧
      (-((h:ℤ)*M) ≤ r ∧ r ≤ (h:ℤ)*M) ∧
      u.sum=r+pitch h M*((h+1)*k+n) := by
  obtain ⟨v,t,e,z,rfl⟩ := p.split
  rw [Multiset.card_add] at l
  obtain ⟨r,k,c,g⟩ := bits_sum b e (by omega)
  have y := Multiset.eq_replicate_of_mem (a:=x+pitch h M) (s:=t) (fun i j => z i j)
  obtain ⟨w,_,m⟩ := a
  refine ⟨v,t.card,r,k+(t.card:ℤ)*((h+1)*w+1),e,congrArg (v+·) y,by omega,c,?_⟩
  have s : t.sum=(t.card:ℤ)*(x+pitch h M) := by
    nth_rw 1 [y]
    simp
  rw [Multiset.sum_add,g,s,←m]
  unfold shiftMap lattice
  ring

lemma withTail_order (f : Bh h F) (b : Limited F M) (a : Bh h A) :
    Bh h (withTail h M F A) := separated_union f b a (lattice_gt _ _)

lemma duplicate_order (f : Bh h F) (b : Limited F M) (a : Bh h A)
    (x₀ : x ∈ tailSet h M A) : Bh h (withTail h M F A ∪ {x+pitch h M}) := by
  intro u v p t c l e
  obtain ⟨u',i,r,k,g,j,u₁,m,z⟩ := extra_form b x₀ u p l
  obtain ⟨v',j',s,l',w,j₂,v₁,n,z'⟩ := extra_form b x₀ v t (by omega)
  rw [z,z'] at e
  have q : 2*((h:ℤ)*M)<pitch h M := by unfold pitch;rw [mul_assoc];omega
  obtain ⟨_,eq⟩ := residue_step (by omega) (by omega) e
  obtain ⟨rfl,_⟩ := residue_card u₁ v₁ eq
  rw [j,j₂] at c ⊢
  rw [j] at l
  rw [Multiset.card_add,Multiset.card_add] at c
  rw [Multiset.card_add] at l
  have w' : u'.sum=v'.sum := by
    have y := z.trans (e.trans z'.symm)
    rwa [j,j₂,Multiset.sum_add,Multiset.sum_add,add_left_inj] at y
  rw [withTail_order f b a g w (by omega) (by omega) w']

end OrderCompletion
end


noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

variable {F A : Set ℤ} {h k M : ℕ} {x q : ℤ}

lemma shift_order (h : ℕ) (p : 0 < q) (b : Bh k A) :
    Bh k (shiftMap h q '' A) := by
  intro u v g t c l e
  obtain ⟨i,w,r,s,f⟩ := shift_uses g
  obtain ⟨j,z,m,n,y⟩ := shift_uses t
  rw [s,n] at e
  have w₁ := mul_left_cancel₀ p.ne' e
  have cr : i.card=j.card := by omega
  rw [cr] at w₁
  have w₂ := add_right_cancel w₁
  have d : i.sum=j.sum := mul_left_cancel₀ (by omega : (h:ℤ)+1 ≠ 0) w₂
  rw [f,y,b w z cr (by omega) d]

lemma lattice_pos (h M : ℕ) : 0 < lattice h M :=
  lt_of_lt_of_le (lt_of_le_of_lt (Int.natCast_nonneg M) (pitch_gt _ _)) (lattice_gt _ _)

lemma big_tail (p : Positive A) (u : x ∈ tailSet h M A) : (M:ℤ)<x := by
  obtain ⟨y,b,rfl⟩ := u
  have t := p y b
  have v : 0 ≤ ((h:ℤ)+1)*y := by positivity
  exact lt_of_lt_of_le ((pitch_gt h M).trans_le (lattice_gt _ _))
    (le_mul_of_one_le_right (lattice_pos _ _).le (by omega))

lemma tail_infinite (a : A.Infinite) (h M : ℕ) : (tailSet h M A).Infinite := by
  apply (Set.infinite_image_iff _).mpr a
  intro i _ j _ e
  have u := mul_left_cancel₀ (lattice_pos h M).ne' e
  exact mul_left_cancel₀ (by omega : (h:ℤ)+1 ≠ 0) (add_right_cancel u)

lemma tail_large (a : A.Infinite) (b : Positive A) (h M : ℕ) (N : ℤ) :
    ∃ x ∈ tailSet h M A, N<x := by
  by_contra! r
  apply tail_infinite a h M
  exact (Set.finite_Icc (M:ℤ) N).subset fun x e => ⟨(big_tail b e).le,r x e⟩

lemma withTail_rare (m : ℕ) (f : F.Finite) (a : Bh 4 A) :
    Rare 2 (withTail h m F A) := by
  have e : Bh (2*2) (tailSet h m A) := shift_order h (lattice_pos _ _) a
  rw [withTail,Set.union_comm]
  exact e.prepares.finite_add f

end OrderCompletion
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

open Filter Topology
open OrderCompletion (Bh Rare pitch withTail tailSet)

variable {h : ℕ} {A : Set ℤ}

lemma movable_input (w : A.Infinite) (p : Positive A) (b : Bh (max 2 h) A)
    (t : Rare 2 A) : bits A ∈ atOrder h := by
  obtain ⟨B,g,bh,u,_⟩ := OrderCompletion.complete_rare (by decide : 2≤2)
    (OrderCompletion.smaller b (le_max_left _ _)) t w.nonempty true
    OrderCompletion.UniformZero.empty (fun _ => 0)
  change InputOrder h (readSet (bits A)) ∧ Extendible (readSet (bits A))
  rw [read_bits]
  exact ⟨⟨w,p,OrderCompletion.smaller b (le_max_right _ _)⟩,
    B,g.sub,OrderCompletion.perfect_iff.mpr ⟨g.pos p,bh,u⟩⟩

def Unstable (a : Solved h) : Prop :=
  ∃ d : ℤ, 0<d ∧ ∀ n : ℕ, ∃ b : Solved h,
    (∀ z : ℤ, z ≤ n → b.val z = a.val z) ∧
    ∃ x : ℤ, (n:ℤ)<x ∧ x ∈ readSet b.val ∧ x+d ∈ readSet b.val

lemma large_order (a : Solved h) : Bh (max 2 h) (readSet a.val) := by
  rcases le_total 2 h with l|l
  · rw [max_eq_right l];exact a.property.1.2.2
  rw [max_eq_left l]
  obtain ⟨B,s,p⟩ := a.property.2
  exact OrderCompletion.Sidon.bh (p.sidon.down s)

lemma unstable_prefix (a : Solved h) (M : ℕ) :
    ∃ c : Solved h, Unstable c ∧ ∀ z : ℤ, z ≤ M → c.val z=a.val z := by
  let m := max 2 h
  let F := {z ∈ readSet a.val | z ≤ M}
  have init : Within F M := fun _ u => ⟨a.property.1.2.1 u.1,u.2⟩
  have lim : OrderCompletion.Limited F M := by
    intro x w
    have := init _ w
    omega
  have fin : F.Finite := (Set.finite_Icc (0:ℤ) (M:ℤ)).subset
    fun _ u => ⟨(init _ u).1.le,u.2⟩
  have f : Bh m F := (large_order a).restrict (fun _ u => u.1)
  obtain ⟨A,p,i,b,_⟩ := OrderCompletion.critical_seed (m:=m+4) (by omega)
  have t : Bh m A := OrderCompletion.smaller b (by omega)
  let C := withTail m M F A
  have cp : Positive C := by
    rintro x (e|e)
    · exact (init _ e).1
    exact lt_of_le_of_lt (Int.natCast_nonneg M) (OrderCompletion.big_tail p e)
  have ci : C.Infinite := (OrderCompletion.tail_infinite i m M).mono Set.subset_union_right
  have co : Bh m C := OrderCompletion.withTail_order f lim t
  have cr : Rare 2 C := OrderCompletion.withTail_rare M fin (OrderCompletion.smaller b (by omega))
  let c : Solved h := ⟨bits C,movable_input ci cp co cr⟩
  refine ⟨c,?_,?_⟩
  · have l : 0 < pitch m M := lt_of_le_of_lt (Int.natCast_nonneg M) (OrderCompletion.pitch_gt _ _)
    refine ⟨pitch m M,l,?_⟩
    intro n
    obtain ⟨x,v,r⟩ := OrderCompletion.tail_large i p m M n
    let E := C ∪ {x+pitch m M}
    have ep : Positive E := by
      rintro y (e|e)
      · exact cp e
      rw [Set.mem_singleton_iff.mp e]
      omega
    have eo := OrderCompletion.duplicate_order f lim t v
    have ei : E.Infinite := ci.mono Set.subset_union_left
    have er := cr.finite_add (Set.finite_singleton (x+pitch m M))
    refine ⟨⟨bits E,movable_input ei ep eo er⟩,?_,x,r,?_⟩
    · intro z e
      have ne : z ≠ x+pitch m M := by omega
      change bits E z=bits C z
      simp [bits,E,ne]
    change x ∈ readSet (bits E) ∧ x+pitch m M ∈ readSet (bits E)
    rw [read_bits]
    exact ⟨Or.inl (Or.inr v),Or.inr rfl⟩
  · intro z e
    have eq : z ∈ C ↔ a.val z=true := by
      constructor
      · rintro (r|r)
        · exact r.1
        exact ((OrderCompletion.big_tail p r).not_ge e).elim
      exact fun w => Or.inl ⟨w,e⟩
    change bits C z=a.val z
    simp [bits,eq]

lemma tends_prefix {a : Solved h} {c : ℕ → Solved h}
    (g : ∀ n : ℕ, ∀ z : ℤ, z≤n → (c n).val z=a.val z) :
    Tendsto c atTop (𝓝 a) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro z
  rw [nhds_discrete Bool,tendsto_pure]
  exact (eventually_ge_atTop z.toNat).mono fun n t => g n z (by omega)

/-- A dense set of inputs, independent of the selector, at which no
rule assigning a perfect extension can be continuous. -/
theorem unstable_dense (h : ℕ) : Dense {a : Solved h | Unstable a} := by
  intro a
  choose c v w using unstable_prefix a
  exact mem_closure_of_tendsto (tends_prefix w) (Eventually.of_forall v)

theorem Unstable.discontinuous {a : Solved h} (u : Unstable a)
    {f : Solved h → Bits} (s : Selects f) : ¬ContinuousAt f a := by
  intro l
  obtain ⟨d,p,g⟩ := u
  choose c w v using g
  have lim : Tendsto (fun n => f (c n)) atTop (𝓝 (f a)) := l.tendsto.comp (tends_prefix w)
  have ev (z : ℤ) : ∀ᶠ n in atTop, f (c n) z=f a z := by
    have r := tendsto_pi_nhds.mp lim z
    rwa [nhds_discrete Bool,tendsto_pure] at r
  obtain ⟨y,⟨b,k⟩,_⟩ := (s a).2.2 d p
  obtain ⟨n,n₀,i,j⟩ := ((eventually_ge_atTop y.toNat).and ((ev y).and (ev (y+d)))).exists
  obtain ⟨x,q,r,t⟩ := v n
  have e : x=y := ((s (c n)).2.2 d p).unique ⟨(s _).1 r,(s _).1 t⟩
    ⟨show f (c n) y=true from i.trans b,show f (c n) (y+d)=true from j.trans k⟩
  omega

lemma solved_nonempty (h : ℕ) : Nonempty (Solved h) := by
  obtain ⟨A,p,i,b,_⟩ := OrderCompletion.critical_seed (m:=h+4) (by omega)
  have o : InputOrder (max 4 h) A := ⟨i,p,OrderCompletion.smaller b (by omega)⟩
  have t : InputOrder h A := ⟨i,p,OrderCompletion.smaller b (by omega)⟩
  refine ⟨⟨bits A,?_⟩⟩
  change InputOrder h (readSet (bits A)) ∧ Extendible (readSet (bits A))
  rw [read_bits]
  exact ⟨t,(automatic_iff _).mpr (le_max_left 4 h) _ o⟩

theorem no_continuous_selector (h : ℕ) :
    ¬∃ f : Solved h → Bits, Continuous f ∧ Selects f := by
  rintro ⟨f,c,s⟩
  obtain ⟨a⟩ := solved_nonempty h
  obtain ⟨b,u,_⟩ := unstable_prefix a 0
  exact u.discontinuous s c.continuousAt

theorem sharp_selection (h : ℕ) :
    ((∃ f : Solved h → Bits, Measurable f ∧ Selects f) ↔ 4≤h) ∧
    ((∃ f : Solved h → Bits, FirstClass f ∧ Selects f) ↔ 4≤h) ∧
    (¬∃ f : Solved h → Bits, Continuous f ∧ Selects f) ∧
    (∃ D : Set (Solved h), Dense D ∧ ∀ a ∈ D, ∀ f : Solved h → Bits,
      Selects f → ¬ContinuousAt f a) :=
  ⟨(selector_threshold h).1,(selector_threshold h).2,no_continuous_selector h,
    {a | Unstable a},unstable_dense h,fun _ u _ s => Unstable.discontinuous u s⟩

end SidonTrees
end


noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

/-! The category question for positive and two-sided inputs.
The topology is the relative topology on characteristic functions. -/

open Filter Topology
open SidonTrees (Bits bits readSet read_bits)

def Admissible (pos : Bool) (h : ℕ) (A : Set ℤ) : Prop :=
  A.Infinite ∧ (pos=true → Positive A) ∧ Bh h A

abbrev Sample (pos : Bool) (h : ℕ) := {a : Bits // Admissible pos h (readSet a)}

def Full (pos : Bool) (h : ℕ) : Set (Sample pos h) :=
  {a | ∀ i, Need pos h (readSet a.val) i}

def Can (pos : Bool) (m : ℕ) (A : Set ℤ) : Prop :=
  if pos then ∃ B, Completes m A B else ∃ B, A ⊆ B ∧ UniqueSums B m

variable {A B : Set ℤ} {pos : Bool} {h m : ℕ}

lemma need_all (g : UniqueSigns B h) (u : pos=false → UniqueSums B h) :
    ∀ i, Need pos h B i := by
  rintro ⟨z,j,k⟩ e p
  dsimp at e p ⊢
  by_cases t : 0<k
  · exact (g (by omega) t e.symm z).1
  have v : pos=false := by cases pos <;> simp_all
  obtain ⟨s,⟨b,c,r⟩,_⟩ := u v z
  exact ⟨(s,0),b,uses_empty,by dsimp;omega,by simp;omega,by simp [r]⟩

lemma uses_near {a : Sample pos h} {u : Bag} (w : Uses (readSet a.val) u) :
    ∀ᶠ b in 𝓝 a, Uses (readSet b.val) u := by
  have v (x : ℤ) : ∀ᶠ b in 𝓝 a, b.val x=a.val x := by
    have c : Continuous (fun b : Sample pos h => b.val x) :=
      (continuous_apply x).comp continuous_subtype_val
    have t := c.tendsto a
    rwa [nhds_discrete Bool,tendsto_pure] at t
  have e : ∀ᶠ b in 𝓝 a, ∀ x ∈ u.toFinset, b.val x=a.val x :=
    (eventually_all_finset _).mpr fun x _ => v x
  exact e.mono fun _ r x u₁ => (r x (Multiset.mem_toFinset.mpr u₁)).trans (w x u₁)

lemma request_open (pos : Bool) (h : ℕ) (i : Ticket) :
    IsOpen {a : Sample pos h | Need pos h (readSet a.val) i} := by
  apply isOpen_iff_mem_nhds.mpr
  intro a r
  by_cases q : h=i.2.1+1+i.2.2 ∧ (pos=true → 0 < i.2.2)
  · obtain ⟨P,p⟩ := r q.1 q.2
    exact ((uses_near p.pos).and (uses_near p.neg)).mono fun b v _ _ =>
      ⟨P,v.1,v.2,p.pc,p.nc,p.value⟩
  exact Eventually.of_forall fun _ e w => (q ⟨e,w⟩).elim

theorem full_gdelta (pos : Bool) (h : ℕ) : IsGδ (Full pos h) := by
  rw [show Full pos h=⋂ i, {a : Sample pos h | Need pos h (readSet a.val) i}
    by ext a;rw [Set.mem_iInter];rfl]
  exact IsGδ.iInter_of_isOpen (request_open pos h)

lemma sample_dense {P : Set ℤ → Prop}
    (extend : ∀ F : Set ℤ, ∀ N : ℕ, F.Nonempty → Limited F N → (pos=true → Positive F) →
       Bh h F → ∃ C, Admissible pos h C ∧ P C ∧ ∀ x : ℤ, |x| ≤ (N:ℤ) → (x ∈ C ↔ x ∈ F)) :
    Dense {a : Sample pos h | P (readSet a.val)} := by
  intro a
  obtain ⟨x,q⟩ := a.property.1.nonempty
  have near (n : ℕ) :
      ∃ b : Sample pos h, P (readSet b.val) ∧ ∀ z : ℤ, |z|≤(n:ℤ) → b.val z=a.val z := by
    let N := max x.natAbs n
    let F := Plan.truncation (readSet a.val) N
    have sub : F ⊆ readSet a.val := fun _ u => u.1
    have init : Limited F N := fun _ u => abs_le.mp u.2
    obtain ⟨C,p,w,g⟩ := extend F N ⟨x,q,abs_le.mpr (by unfold N;omega)⟩ init
      (fun r z e => a.property.2.1 r z (sub e)) (a.property.2.2.restrict sub)
    refine ⟨⟨bits C,by rwa [read_bits]⟩,show P (readSet (bits C)) by rwa [read_bits],?_⟩
    intro z l
    have m : |z|≤(N:ℤ) := by unfold N;omega
    have t : z ∈ C ↔ a.val z=true := (g z m).trans ⟨fun e => e.1,fun e => ⟨e,m⟩⟩
    change bits C z=a.val z
    simp [bits,t]
  choose c v u using near
  refine mem_closure_of_tendsto (f:=c) (b:=atTop) ?_ (Eventually.of_forall v)
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro z
  rw [nhds_discrete Bool,tendsto_pure]
  exact (eventually_ge_atTop z.natAbs).mono fun n t => u n z (abs_le.mpr (by omega))

theorem full_dense (pos : Bool) (l : 2≤h) : Dense (Full pos h) := by
  apply sample_dense (P:=fun A => ∀ i, Need pos h A i)
  intro F N ne lim p b
  let E := Set.Icc (-(N:ℤ)) (N:ℤ)
  have sub : F ⊆ E := fun _ w => lim _ w
  have f : E.Finite := Set.finite_Icc _ _
  obtain ⟨B,g,r,s,u⟩ := complete_rare l b (Rare.finite (f.subset sub)) ne pos
    (UniformZero.of_finite f) (fun _ => 0)
  refine ⟨B,⟨s.full.infinite l,?_,r⟩,need_all s u,?_⟩
  · rintro rfl
    exact g.pos (p rfl)
  intro z m
  refine ⟨fun y => ?_,fun y => g.sub y⟩
  by_contra t
  exact (g.permit z ⟨y,t⟩).1 (abs_le.mp m)

end OrderCompletion
end

noncomputable section
namespace OrderCompletion
open Finset
open scoped Classical

open Filter Topology
open SidonTrees (Bits bits readSet read_bits)

variable {pos : Bool} {h m : ℕ} {A : Set ℤ} {a : Sample pos h}

lemma full_signs (e : a ∈ Full pos h) : UniqueSigns (readSet a.val) h := by
  intro j k jp kp ord z
  refine ⟨?_,a.property.2.2.single ord⟩
  have t := e (z,j-1,k) (by dsimp;omega) (fun _ => kp)
  rwa [show j-1+1=j by omega] at t

lemma full_same (e : a ∈ Full pos h) (l : 2≤h) : Can pos h (readSet a.val) := by
  have t := full_signs e
  unfold Can
  split
  · next eq => exact ⟨_,Set.Subset.rfl,a.property.2.1 eq,a.property.2.2,t⟩
  next eq =>
    refine ⟨_,Set.Subset.rfl,cover_to_sum ?_ a.property.2.2⟩
    intro z
    have w := e (z,h-1,0) (by dsimp;omega) (fun r => (eq r).elim)
    rwa [show h-1+1=h by omega] at w

lemma Can.superset (c : Can pos m A) (ne : A.Nonempty) (l : 2≤m) :
    ∃ B, A ⊆ B ∧ Bh m B ∧ ∃ j k : ℕ, j+k=m ∧ ∀ z : ℤ, Covers B j k z := by
  unfold Can at c
  split at c
  · obtain ⟨B,u,_,b,t⟩ := c
    exact ⟨B,u,b,1,m-1,by omega,t.full (by omega) (by omega) (by omega)⟩
  obtain ⟨B,u,w⟩ := c
  refine ⟨B,u,w.bh (ne.mono u),m,0,rfl,?_⟩
  intro z
  obtain ⟨v,⟨p,k,r⟩,_⟩ := w z
  exact ⟨(v,0),p,uses_empty,k,rfl,by simp [r]⟩

lemma prevents (bh : Bh h A) (w : A.Infinite) {j k : ℕ} (l : j+k<h)
    (e : ∀ z, Covers A j k z) : False := by
  obtain ⟨z,_,q⟩ := (sparse_lower_forms bh w l).misses 1
  exact q (e z)

lemma can_rare (p : pos=true → Positive A) (a : A.Infinite) (b : Bh m A) (l : 2≤m)
    (r : Rare m A) : Can pos m A := by
  obtain ⟨B,g,u,s,t⟩ := complete_rare l b r a.nonempty pos UniformZero.empty (fun _ => 0)
  unfold Can
  split
  · next e =>
    have x := p e
    rw [e] at g
    exact ⟨B,g.sub,g.pos x,u,s⟩
  next e => exact ⟨B,g.sub,t (by cases pos <;> simp_all)⟩

theorem full_spectrum (l : 2≤h) (e : a ∈ Full pos h) (m : ℕ) (q : 2≤m) :
    Can pos m (readSet a.val) ↔ m=h ∨ 2*m≤h := by
  have w := a.property.1
  have u := a.property.2.2
  have g := (full_signs e).full
  constructor
  · intro c
    obtain ⟨B,sub,b,j,k,eq,f⟩ := c.superset w.nonempty q
    by_contra! t
    by_cases mh : h<m
    · exact prevents (b.restrict sub) w (by omega : 1+(h-1)<m)
        (g (by omega) (by omega) (by omega))
    have ba := (g.maximal l u (by omega : h/2+1≤m) (by omega)).2 B sub b
    exact prevents u w (by omega : j+k<h) fun z => (f z).mono ba
  rintro (rfl|v)
  · exact full_same e l
  exact can_rare a.property.2.1 w (smaller u (by omega)) q (smaller u v).prepares

/-- A single dense Gδ family gives the completion orders simultaneously. -/
theorem generic_orders (pos : Bool) (l : 2≤h) :
    Dense (Full pos h) ∧ IsGδ (Full pos h) ∧
    (∀ a ∈ Full pos h, ∀ m : ℕ, 2≤m →
      (Can pos m (readSet a.val) ↔ m=h ∨ 2*m≤h)) ∧
    {a : Sample pos h | ∀ m : ℕ, 2≤m →
      (Can pos m (readSet a.val) ↔ m=h ∨ 2*m≤h)} ∈ residual (Sample pos h) :=
  ⟨full_dense pos l,full_gdelta _ _,fun _ e => full_spectrum l e,
    mem_of_superset (residual_of_dense_Gδ (full_gdelta _ _) (full_dense pos l))
      (fun _ e => full_spectrum l e)⟩

theorem dense_lower_orders (pos : Bool) (h : ℕ) :
    Dense {a : Sample pos h | ∀ m : ℕ, 2≤m → m≤h → Can pos m (readSet a.val)} := by
  apply sample_dense (P:=fun B => ∀ m : ℕ, 2≤m → m≤h → Can pos m B)
  intro F N _ lim pf b
  have fin : F.Finite := (Set.finite_Icc (-(N:ℤ)) (N:ℤ)).subset fun _ u => lim _ u
  obtain ⟨A,p,i,t,_⟩ := critical_seed (m:=h+2) (by omega)
  let C := withTail h N F A
  have inf : C.Infinite := (tail_infinite i h N).mono Set.subset_union_right
  have posC : pos=true → Positive C := by
    rintro v x (e|e)
    · exact pf v x e
    exact lt_of_le_of_lt (Int.natCast_nonneg N) (big_tail p e)
  have c : Bh h C := withTail_order b lim (smaller t (by omega))
  refine ⟨C,⟨inf,posC,c⟩,?_,?_⟩
  · intro m l q
    apply can_rare posC inf (smaller c q) l
    have w : Bh (2*m) (tailSet h N A) :=
      shift_order h (lattice_pos _ _) (smaller t (by omega))
    rw [show C=tailSet h N A ∪ F from Set.union_comm _ _]
    exact w.prepares.finite_add fin
  intro x l
  exact ⟨fun e => e.resolve_right (fun y => (big_tail p y).not_ge (abs_le.mp l).2),Or.inl⟩

lemma can_difference (A : Set ℤ) :
    Can true 2 A ↔ SidonTrees.Extendible A := by
  change (∃ B, Completes 2 A B) ↔ ∃ B, A ⊆ B ∧ Perfect B
  simp only [Completes,perfect_iff]

/-- At order two a generic set is itself perfect. At order three a
generic set has no perfect extension. From order four all extend. -/
theorem category_transition :
    {a : Sample true 2 | SidonTrees.Perfect (readSet a.val)} ∈ residual (Sample true 2) ∧
    {a : Sample true 3 | ¬SidonTrees.Extendible (readSet a.val)} ∈ residual (Sample true 3) ∧
    Dense {a : Sample true 3 | SidonTrees.Extendible (readSet a.val)} ∧
    ∀ h : ℕ, 4≤h → ∀ a : Sample true h, SidonTrees.Extendible (readSet a.val) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply mem_of_superset (residual_of_dense_Gδ (full_gdelta true 2) (full_dense true (by decide)))
    intro a e
    exact perfect_iff.mpr ⟨a.property.2.1 rfl,a.property.2.2,full_signs e⟩
  · apply mem_of_superset (residual_of_dense_Gδ (full_gdelta true 3) (full_dense true (by decide)))
    intro a e u
    have r := (full_spectrum (by decide : 2≤3) e 2 (by decide)).mp ((can_difference _).mpr u)
    omega
  · refine Dense.mono ?_ (dense_lower_orders true 3)
    intro a u
    exact (can_difference _).mp (u 2 (by decide) (by decide))
  intro h l a
  exact (SidonTrees.automatic_iff h).mpr l _ ⟨a.property.1,a.property.2.1 rfl,a.property.2.2⟩

end OrderCompletion
end



#print axioms OrderCompletion.uses_add
#print axioms OrderCompletion.uses_cons
#print axioms OrderCompletion.uses_empty
#print axioms OrderCompletion.Uses.mono
#print axioms OrderCompletion.Uses.split
#print axioms OrderCompletion.finite_limited
#print axioms OrderCompletion.Uses.size
#print axioms OrderCompletion.Expression.mono
#print axioms OrderCompletion.Expression.eq
#print axioms OrderCompletion.Bh.single
#print axioms OrderCompletion.Covers.mono
#print axioms OrderCompletion.Row.out_card
#print axioms OrderCompletion.Row.out_sum
#print axioms OrderCompletion.Row.pieces
#print axioms OrderCompletion.Row.first_bound
#print axioms OrderCompletion.Row.read_digit
#print axioms OrderCompletion.uses_replicate
#print axioms OrderCompletion.cover_pad
#print axioms OrderCompletion.Row.Aligned.flip
#print axioms OrderCompletion.Row.Aligned.same
#print axioms OrderCompletion.Row.Aligned.unit
#print axioms OrderCompletion.Row.Aligned.twice
#print axioms OrderCompletion.Row.Aligned.covered
#print axioms OrderCompletion.Uses.stage
#print axioms OrderCompletion.AllSplits.nonempty
#print axioms OrderCompletion.AllSplits.infinite
#print axioms OrderCompletion.AllSplits.maximal
#print axioms OrderCompletion.seg_card
#print axioms OrderCompletion.mem_hits
#print axioms OrderCompletion.sign_choice
#print axioms OrderCompletion.Expression.subtract
#print axioms OrderCompletion.Bh.cancel
#print axioms OrderCompletion.bh_transfer
#print axioms OrderCompletion.sparse_lower_forms
#print axioms OrderCompletion.UniformZero.empty
#print axioms OrderCompletion.UniformZero.mono
#print axioms OrderCompletion.UniformZero.union
#print axioms OrderCompletion.UniformZero.finite_union
#print axioms OrderCompletion.UniformZero.affine
#print axioms OrderCompletion.UniformZero.misses
#print axioms OrderCompletion.UniformZero.reflect
#print axioms OrderCompletion.UniformZero.linear
#print axioms OrderCompletion.Rare.short
#print axioms OrderCompletion.short_value
#print axioms OrderCompletion.Row.slope_eq
#print axioms OrderCompletion.Row.exceptions
#print axioms OrderCompletion.Row.Avoids.align
#print axioms OrderCompletion.Row.Avoids.preserve
#print axioms OrderCompletion.new_cover
#print axioms OrderCompletion.fresh_step
#print axioms OrderCompletion.UniformZero.of_finite
#print axioms OrderCompletion.finite_forms
#print axioms OrderCompletion.Rare.finite
#print axioms OrderCompletion.Bh.prepares
#print axioms OrderCompletion.Rare.more_forms
#print axioms OrderCompletion.Rare.finite_add
#print axioms OrderCompletion.Bh.increasing
#print axioms OrderCompletion.smaller
#print axioms OrderCompletion.Need.mono
#print axioms OrderCompletion.cover_to_sum
#print axioms OrderCompletion.Bh.restrict
#print axioms OrderCompletion.stable_order
#print axioms OrderCompletion.stable_need
#print axioms OrderCompletion.leastIndex_good
#print axioms OrderCompletion.leastIndex_le
#print axioms OrderCompletion.stable_least
#print axioms OrderCompletion.request_onto
#print axioms OrderCompletion.batch_finite
#print axioms OrderCompletion.batch_onto
#print axioms OrderCompletion.Plan.Eligible.of_higher
#print axioms OrderCompletion.Plan.Eligible.available
#print axioms OrderCompletion.Plan.Eligible.spec
#print axioms OrderCompletion.Plan.Eligible.segment
#print axioms OrderCompletion.Plan.segment_mono
#print axioms OrderCompletion.Plan.Eligible.fresh
#print axioms OrderCompletion.Plan.Eligible.early
#print axioms OrderCompletion.Plan.Eligible.count
#print axioms OrderCompletion.Plan.Eligible.growth
#print axioms OrderCompletion.Plan.Eligible.correct
#print axioms OrderCompletion.complete_rare
#print axioms OrderCompletion.complete_higher
#print axioms OrderCompletion.singleton_bh
#print axioms OrderCompletion.Growth.pos
#print axioms OrderCompletion.UniqueSigns.full
#print axioms OrderCompletion.critical_seed
#print axioms OrderCompletion.UniqueSums.bh
#print axioms OrderCompletion.universal_signs_iff
#print axioms OrderCompletion.universal_sums_iff
#print axioms OrderCompletion.one_mem
#print axioms OrderCompletion.two_mem
#print axioms OrderCompletion.Bh.sidon
#print axioms OrderCompletion.Sidon.bh
#print axioms OrderCompletion.Sidon.unique
#print axioms OrderCompletion.Perfect.sidon
#print axioms OrderCompletion.difference_iff
#print axioms OrderCompletion.perfect_iff
#print axioms OrderCompletion.perfect_threshold
#print axioms SidonTrees.Gap.mono
#print axioms SidonTrees.Sidon.down
#print axioms SidonTrees.Sidon.unique
#print axioms SidonTrees.Perfect.sidon
#print axioms SidonTrees.Sidon.add
#print axioms SidonTrees.Sidon.far
#print axioms SidonTrees.pair_gap
#print axioms SidonTrees.Sidon.add_pair
#print axioms SidonTrees.Sidon.add_pins
#print axioms SidonTrees.Sidon.add_lock
#print axioms SidonTrees.Sidon.locked
#print axioms SidonTrees.scale_bound
#print axioms SidonTrees.scale_pos
#print axioms SidonTrees.scale_mono
#print axioms SidonTrees.origin_small
#print axioms SidonTrees.apart
#print axioms SidonTrees.scale_injective
#print axioms SidonTrees.Band.earlier
#print axioms SidonTrees.Band.positive
#print axioms SidonTrees.Band.tag
#print axioms SidonTrees.Band.not_scale
#print axioms SidonTrees.label_pos
#print axioms SidonTrees.label_le
#print axioms SidonTrees.key_pos
#print axioms SidonTrees.key_le
#print axioms SidonTrees.guard_le
#print axioms SidonTrees.offer_le
#print axioms SidonTrees.label_inj
#print axioms SidonTrees.key_band
#print axioms SidonTrees.clash_band
#print axioms SidonTrees.mem_mark
#print axioms SidonTrees.key_mark
#print axioms SidonTrees.key_only
#print axioms SidonTrees.pair_bound
#print axioms SidonTrees.lock_bound
#print axioms SidonTrees.pair_internal
#print axioms SidonTrees.lock_internal
#print axioms SidonTrees.Place.mark_iff
#print axioms SidonTrees.Place.gates_iff
#print axioms SidonTrees.Place.guard_iff
#print axioms SidonTrees.Place.offer_iff
#print axioms SidonTrees.Place.bound
#print axioms SidonTrees.Place.band
#print axioms SidonTrees.Place.world
#print axioms SidonTrees.key_world
#print axioms SidonTrees.world_pos
#print axioms SidonTrees.Past.small
#print axioms SidonTrees.Past.skip
#print axioms SidonTrees.Past.located
#print axioms SidonTrees.Located.world
#print axioms SidonTrees.Past.push
#print axioms SidonTrees.Place.above
#print axioms SidonTrees.Place.above_band
#print axioms SidonTrees.Place.le
#print axioms SidonTrees.Place.distinct
#print axioms SidonTrees.Place.internal
#print axioms SidonTrees.compulsory.regular
#print axioms SidonTrees.Place.level_gap
#print axioms SidonTrees.Located.gap
#print axioms SidonTrees.world_level
#print axioms SidonTrees.Place.before
#print axioms SidonTrees.no_label_shift
#print axioms SidonTrees.Compatible.fresh
#print axioms SidonTrees.Place.chosen
#print axioms SidonTrees.Located.chosen
#print axioms SidonTrees.Compatible.available
#print axioms SidonTrees.step_mark
#print axioms SidonTrees.key_absent
#print axioms SidonTrees.step_switch
#print axioms SidonTrees.step_guard
#print axioms SidonTrees.step_offer
#print axioms SidonTrees.round_step
#print axioms SidonTrees.Sidon.chain
#print axioms SidonTrees.Compatible.empty
#print axioms SidonTrees.Compatible.supply_exact
#print axioms SidonTrees.done_seed
#print axioms SidonTrees.seed_valid
#print axioms SidonTrees.Compatible.realise
#print axioms SidonTrees.CompleteChoice.extend
#print axioms SidonTrees.core_lower
#print axioms SidonTrees.anchor_mem
#print axioms SidonTrees.guard_required
#print axioms SidonTrees.pair_required
#print axioms SidonTrees.Sidon.inside
#print axioms SidonTrees.key_enabled
#print axioms SidonTrees.key_not_left
#print axioms SidonTrees.cannot_clash
#print axioms SidonTrees.Sidon.recover
#print axioms SidonTrees.recover_choice
#print axioms SidonTrees.extension_equiv
#print axioms SidonTrees.triple_count
#print axioms SidonTrees.place_count
#print axioms SidonTrees.past_count
#print axioms SidonTrees.world_bound
#print axioms SidonTrees.extension_bound
#print axioms SidonTrees.origin_sub
#print axioms SidonTrees.world_initial
#print axioms SidonTrees.words_surj
#print axioms SidonTrees.row_covers
#print axioms SidonTrees.Compatible.agree
#print axioms SidonTrees.choice_branch
#print axioms SidonTrees.branch_equiv
#print axioms SidonTrees.index_inj
#print axioms SidonTrees.same_code
#print axioms SidonTrees.code_agree
#print axioms SidonTrees.encode_path
#print axioms SidonTrees.tendsto_prefixes
#print axioms SidonTrees.code_range
#print axioms SidonTrees.universal_codes
#print axioms SidonTrees.diagonal_not_borel
#print axioms SidonTrees.continuous_code
#print axioms SidonTrees.continuous_value
#print axioms SidonTrees.read_bits
#print axioms SidonTrees.measurable_witnesses
#print axioms SidonTrees.Blocked.ban
#print axioms SidonTrees.not_blocked
#print axioms SidonTrees.double_of_gap
#print axioms SidonTrees.Sidon.two_eq
#print axioms SidonTrees.three_swap
#print axioms SidonTrees.three_cycle
#print axioms SidonTrees.Three.add
#print axioms SidonTrees.Three.far
#print axioms SidonTrees.Three.pins
#print axioms SidonTrees.Three.chain
#print axioms SidonTrees.pin_triple
#print axioms SidonTrees.pin_pair
#print axioms SidonTrees.Three.guard
#print axioms SidonTrees.Three.pair
#print axioms SidonTrees.request_le
#print axioms SidonTrees.radii_large
#print axioms SidonTrees.key_mod
#print axioms SidonTrees.compulsory.mod_four
#print axioms SidonTrees.compulsory.special
#print axioms SidonTrees.key_early
#print axioms SidonTrees.key_diff
#print axioms SidonTrees.compulsory.interval
#print axioms SidonTrees.compulsory.sum
#print axioms SidonTrees.compulsory.sub
#print axioms SidonTrees.Special.small
#print axioms SidonTrees.core_sidon
#print axioms SidonTrees.core_positive
#print axioms SidonTrees.core_row
#print axioms SidonTrees.core_inside
#print axioms SidonTrees.no_marker
#print axioms SidonTrees.core_outside
#print axioms SidonTrees.core_gap
#print axioms SidonTrees.core_gap_even
#print axioms SidonTrees.core_double
#print axioms SidonTrees.incompatible_gaps
#print axioms SidonTrees.DoubleGap.small
#print axioms SidonTrees.no_delta
#print axioms SidonTrees.no_gap_eq
#print axioms SidonTrees.lock_sum
#print axioms SidonTrees.lock_preserve
#print axioms SidonTrees.pair_sum
#print axioms SidonTrees.pair_preserve
#print axioms SidonTrees.far_bound
#print axioms SidonTrees.Ready.later
#print axioms SidonTrees.protect_incl
#print axioms SidonTrees.force_incl
#print axioms SidonTrees.stages_mono
#print axioms SidonTrees.later_bound
#print axioms SidonTrees.Ready.protect_step
#print axioms SidonTrees.Ready.force_step
#print axioms SidonTrees.stages_ready
#print axioms SidonTrees.reduced_three
#print axioms SidonTrees.reduced_core
#print axioms SidonTrees.protect_sub
#print axioms SidonTrees.reduced_offers
#print axioms SidonTrees.outsider_blocked
#print axioms SidonTrees.reduced_inside
#print axioms SidonTrees.reduced_infinite
#print axioms SidonTrees.clash_reduced
#print axioms SidonTrees.Sidon.recover_reduced
#print axioms SidonTrees.recover_reduced_choice
#print axioms SidonTrees.reduced_equiv
#print axioms SidonTrees.across_bip
#print axioms SidonTrees.Compatible.across_pair
#print axioms SidonTrees.across_equiv
#print axioms SidonTrees.reduced_path
#print axioms SidonTrees.edge_unique
#print axioms SidonTrees.signal_local
#print axioms SidonTrees.compulsory_local
#print axioms SidonTrees.stages_local
#print axioms SidonTrees.reduced_early
#print axioms SidonTrees.continuous_tripleMap
#print axioms SidonTrees.Three.isSidon
#print axioms SidonTrees.three_iff
#print axioms SidonTrees.tripleMap_spec
#print axioms SidonTrees.hard_at_order
#print axioms SidonTrees.no_test_at_order
#print axioms SidonTrees.automatic_iff
#print axioms SidonTrees.infinite_test
#print axioms SidonTrees.borel_input
#print axioms SidonTrees.analytic_at_order
#print axioms SidonTrees.borel_iff_four
#print axioms SidonTrees.completion_dichotomy
#print axioms SidonTrees.triple_control
#print axioms SidonTrees.local_three
#print axioms SidonTrees.local_no_test
#print axioms OrderCompletion.Plan.union_limit
#print axioms OrderCompletion.Plan.accept_limit
#print axioms OrderCompletion.Plan.Eligible.stable
#print axioms OrderCompletion.Plan.Eligible.limit_segment
#print axioms OrderCompletion.Plan.truncation_mono
#print axioms OrderCompletion.Plan.truncation_all
#print axioms OrderCompletion.Plan.Eligible.truncated
#print axioms OrderCompletion.Plan.continuous_approx
#print axioms OrderCompletion.Plan.limit_bounds
#print axioms OrderCompletion.Plan.converge
#print axioms OrderCompletion.Plan.selects
#print axioms OrderCompletion.Plan.selector
#print axioms SidonTrees.firstClass_measurable
#print axioms SidonTrees.no_borel_choice
#print axioms SidonTrees.first_class_choice
#print axioms SidonTrees.selector_threshold
#print axioms OrderCompletion.pitch_gt
#print axioms OrderCompletion.shift_uses
#print axioms OrderCompletion.residue_step
#print axioms OrderCompletion.residue_card
#print axioms OrderCompletion.old_bound
#print axioms OrderCompletion.separated_union
#print axioms OrderCompletion.lattice_gt
#print axioms OrderCompletion.bits_sum
#print axioms OrderCompletion.extra_form
#print axioms OrderCompletion.withTail_order
#print axioms OrderCompletion.duplicate_order
#print axioms OrderCompletion.shift_order
#print axioms OrderCompletion.lattice_pos
#print axioms OrderCompletion.big_tail
#print axioms OrderCompletion.tail_infinite
#print axioms OrderCompletion.tail_large
#print axioms OrderCompletion.withTail_rare
#print axioms SidonTrees.movable_input
#print axioms SidonTrees.large_order
#print axioms SidonTrees.unstable_prefix
#print axioms SidonTrees.tends_prefix
#print axioms SidonTrees.unstable_dense
#print axioms SidonTrees.Unstable.discontinuous
#print axioms SidonTrees.solved_nonempty
#print axioms SidonTrees.no_continuous_selector
#print axioms SidonTrees.sharp_selection
#print axioms OrderCompletion.need_all
#print axioms OrderCompletion.uses_near
#print axioms OrderCompletion.request_open
#print axioms OrderCompletion.full_gdelta
#print axioms OrderCompletion.sample_dense
#print axioms OrderCompletion.full_dense
#print axioms OrderCompletion.full_signs
#print axioms OrderCompletion.full_same
#print axioms OrderCompletion.Can.superset
#print axioms OrderCompletion.prevents
#print axioms OrderCompletion.can_rare
#print axioms OrderCompletion.full_spectrum
#print axioms OrderCompletion.generic_orders
#print axioms OrderCompletion.dense_lower_orders
#print axioms OrderCompletion.can_difference
#print axioms OrderCompletion.category_transition
