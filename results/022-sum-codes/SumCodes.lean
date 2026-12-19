/-
Counting sets with bounded sum representations
Mounir Sy, 19 December 2026
Mounir Sy directed this work with OpenAI Codex.
Lean 4.33.0 with Mathlib v4.33.0. Apache-2.0.

A counting theorem in the setting of Green, Problem 34. For the definition
see reps, unordered and Family. The main statements are encoding,
ordered_count, green_count and fixed_cap. The weighted argument uses
the conditional sampling idea of Campos and Samotij (arXiv:2408.06617).
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace SumCodes
open Finset
open scoped Classical
set_option maxHeartbeats 950000

variable {X A B C S T U V : Finset ℕ} {i j m k n x t g : ℕ} {q : ℝ}

/-! # 1. Forcing vertices in a weighted family -/

section

def mass (X : Finset ℕ) (z : ℝ) (f : Finset ℕ → ℝ) :=
  ∑ S ∈ X.powerset, z^S.card * f S

def mark (q : ℝ) (U S : Finset ℕ) : ℝ :=
  if U ⊆ S then q^U.card else 0

lemma split (hx : x ∉ X) (z : ℝ) (f : Finset ℕ → ℝ) :
    mass (insert x X) z f = mass X z f + z * mass X z (fun S => f (insert x S)) := by
  have h (S) (hs : S ∈ X.powerset) : x ∉ S := fun e => hx (mem_powerset.mp hs e)
  have hd : Disjoint X.powerset (X.powerset.image (insert x)) := by
    rw [disjoint_left]
    intro S hs hi
    obtain ⟨T,_,rfl⟩ := mem_image.mp hi
    exact h _ hs (mem_insert_self ..)
  have hi : Set.InjOn (insert x) (↑X.powerset : Set (Finset ℕ)) := by
    intro S hs T ht e
    simpa [erase_insert (h S hs),erase_insert (h T ht)] using congrArg (fun A : Finset ℕ => A.erase x) e
  unfold mass
  rw [powerset_insert,sum_union hd,sum_image hi,mul_sum]
  congr 1
  exact sum_congr rfl fun S hs => by rw [card_insert_of_notMem (h _ hs),pow_succ]; ring

lemma whole (X : Finset ℕ) (z : ℝ) :
    mass X z (fun _ => 1) = (1+z)^X.card := by
  induction X using Finset.induction_on with
  | empty => simp [mass]
  | @insert x X hx ih =>
    rw [split hx,ih,card_insert_of_notMem hx,pow_succ]
    ring

lemma force_one {z : ℝ} (hz : q*z = 1+z) (h : x ∈ X) (f : Finset ℕ → ℝ) :
    mass X z (fun S => f (insert x S)) =
    mass X z (fun S => if x ∈ S then q * f S else 0) := by
  have he := insert_erase h
  conv_lhs => rw [← he,split (notMem_erase _ _)]
  conv_rhs => rw [← he,split (notMem_erase _ _)]
  simp only [insert_idem,mem_insert, true_or, if_true]
  unfold mass
  rw [mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun S hs => ?_
  have hn : x ∉ S := fun hm => notMem_erase x X (mem_powerset.mp hs hm)
  simp only [if_neg hn]
  linear_combination -z^S.card*f (insert x S)*hz

lemma force {z : ℝ} (hz : q*z = 1+z) (hu : U ⊆ X) (f : Finset ℕ → ℝ) :
    mass X z (fun S => f (U ∪ S)) = mass X z (fun S => mark q U S * f S) := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [mark]
  | @insert x U hx ih =>
    have h := insert_subset_iff.mp hu
    simp only [insert_union]
    rw [ih h.2 (fun S => f (insert x S))]
    have aux (S : Finset ℕ) : mark q U (insert x S) = mark q U S := by
      have hc : U ⊆ insert x S ↔ U ⊆ S := by
        constructor
        · intro he y hy
          rcases mem_insert.mp (he hy) with rfl|hc
          · exact (hx hy).elim
          exact hc
        exact fun h' _ hy => mem_insert_of_mem (h' hy)
      simp only [mark,hc]
    have h1 := force_one hz h.1 (fun S => mark q U S * f S)
    simp only [aux] at h1
    rw [h1]
    apply congrArg (mass X z)
    funext S
    simp only [mark,insert_subset_iff,card_insert_of_notMem hx,pow_succ]
    by_cases a : x ∈ S <;> by_cases b : U ⊆ S <;> simp [a,b]
    ring

lemma mark_mul (q : ℝ) (U V S : Finset ℕ) :
    mark q U S * mark q V S = q^(U ∩ V).card * mark q (U ∪ V) S := by
  simp only [mark,union_subset_iff]
  by_cases hu : U ⊆ S <;> by_cases hv : V ⊆ S <;> simp [hu,hv]
  rw [← pow_add,← pow_add,add_comm (U ∩ V).card,card_union_add_card_inter]

end

/-! # 2. Loss and a second moment -/

section

variable {ι : Type} {I : Finset ι} {z : ℝ} {f : Finset ℕ → ℝ}

def loss (f : Finset ℕ → ℝ) (x : ℕ) (S : Finset ℕ) :=
  f S - f (insert x S)

lemma mark_pos (hq : 0 ≤ q) (U S : Finset ℕ) : 0 ≤ mark q U S := by
  unfold mark
  split <;> positivity

lemma mass_le (hz : 0 ≤ z) {b : Finset ℕ → ℝ} (h : ∀ S, f S ≤ b S) :
    mass X z f ≤ mass X z b :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S) (by positivity)

lemma loss_bounds (hf : Antitone f) (hn : ∀ S, 0 ≤ f S) (x : ℕ) (S : Finset ℕ) :
    0 ≤ loss f x S ∧ loss f x S ≤ f S :=
  ⟨sub_nonneg.mpr (hf (subset_insert ..)),sub_le_self _ (hn _)⟩

lemma measure_shift (X : Finset ℕ) (z : ℝ) (f : Finset ℕ → ℝ) (U : Finset ℕ) (x : ℕ) :
    mass X z (fun S => loss f x (U ∪ S)) =
    mass X z (fun S => f (U ∪ S)) - mass X z (fun S => f (insert x U ∪ S)) := by
  simp only [mass,loss,insert_union,mul_sub,sum_sub_distrib]

lemma first_loss (E : Finset ℕ) (D : Finset ℕ → ℝ) (a : ℝ)
    (h : E.card*a < D ∅ - D E) :
    ∃ x ∈ E, ∃ U ⊆ E.erase x, a < D U - D (insert x U) := by
  induction E using Finset.induction_on with
  | empty => simp at h
  | @insert x E hx ih =>
    by_cases hl : a < D E - D (insert x E)
    · exact ⟨x,mem_insert_self ..,E,by rw [erase_insert hx],hl⟩
    rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one] at h
    obtain ⟨y,hy,U,hU,hv⟩ := ih (by linarith)
    exact ⟨y,mem_insert_of_mem hy,U,hU.trans (erase_subset_erase _ (subset_insert ..)),hv⟩

lemma overlap_mass (hz : q*z = 1+z) (hz0 : 0 ≤ z) (hq : 0 ≤ q)
    (hf : Antitone f) (hn : ∀ S, 0 ≤ f S) (hu : U ⊆ X) (hv : V ⊆ X) :
    mass X z (fun S => mark q U S * mark q V S * loss f x S) ≤
      q^(U ∩ V).card * mass X z f := by
  calc
    _ ≤ mass X z (fun S => mark q U S * mark q V S * f S) :=
      mass_le hz0 (fun S => mul_le_mul_of_nonneg_left (loss_bounds hf hn _ _).2
        (mul_nonneg (mark_pos hq _ _) (mark_pos hq _ _)))
    _ = q^(U ∩ V).card * mass X z (fun S => f ((U ∪ V) ∪ S)) := by
      rw [force hz (union_subset hu hv)]
      unfold mass
      rw [mul_sum]
      exact sum_congr rfl fun S _ => by simp only [mark_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mass_le hz0 fun _ => hf subset_union_right) (by positivity)

lemma weighted_bound (X : Finset ℕ) (hz : 0 ≤ z) (hn : ∀ S, 0 ≤ f S)
    (w : ι → ℝ) (L : ι → Finset ℕ → ℝ) (I : Finset ι) :
    (∑ i ∈ I, w i * mass X z (fun S => L i S * f S))^2 ≤ mass X z f *
      ∑ i ∈ I, w i * ∑ j ∈ I, w j * mass X z (fun S => L i S * L j S * f S) := by
  let u (S : Finset ℕ) := z^S.card * f S
  let F (S : Finset ℕ) := ∑ i ∈ I, w i * L i S
  have hu (S) : 0 ≤ u S := mul_nonneg (by positivity) (hn S)
  have h := sum_mul_sq_le_sq_mul_sq X.powerset (fun S => √(u S)) (fun S => √(u S) * F S)
  simp only [← mul_assoc,Real.mul_self_sqrt (hu _),mul_pow,Real.sq_sqrt (hu _)] at h
  have hl : ∀ b : Finset ℕ → ℝ, (∑ S ∈ X.powerset, b S * F S) =
      ∑ i ∈ I, w i * ∑ S ∈ X.powerset, b S * L i S := by
    intro b
    simp only [F,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun S _ => by ring
  rw [hl] at h
  have hr (S) : u S * F S ^2 = u S * F S * F S := by ring
  simp only [hr] at h
  rw [hl (fun S => u S * F S)] at h
  have hl' : (∑ i ∈ I, w i * mass X z (fun S => L i S * f S)) =
      ∑ i ∈ I, w i * ∑ S ∈ X.powerset, u S * L i S := by
    refine sum_congr rfl fun i _ => congrArg (w i * ·) (sum_congr rfl fun S _ => ?_)
    simp only [u]; ring
  rw [hl']
  apply h.trans
  apply le_of_eq
  apply congrArg (mass X z f * ·)
  symm
  · refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
    have he (S) : u S * F S * L i S = (u S * L i S) * F S := by ring
    simp only [he]
    rw [hl (fun S => u S * L i S)]
    refine sum_congr rfl fun j _ => congrArg (w j * ·) (sum_congr rfl fun S _ => ?_)
    simp only [u]; ring

end

/-! # 3. The charge at a single vertex -/

section

variable {ι : Type} {I : Finset ι} {z : ℝ} {f : Finset ℕ → ℝ}
variable {D K δ : ℝ} {w : ι → ℝ} {U' : ι → Finset ℕ}

lemma charge_one (hz : q*z = 1+z) (hz0 : 0 ≤ z) (hq : 0 ≤ q)
    (hf : Antitone f) (hn : ∀ S, 0 ≤ f S) (hm : 0 < mass X z f)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hu : ∀ i ∈ I, U' i ⊆ X)
    (hK : ∀ i ∈ I, (∑ j ∈ I, w j * q^(U' i ∩ U' j).card) ≤ K)
    (hd : ∀ i ∈ I, D * mass X z f ≤ mass X z (fun S => loss f x (U' i ∪ S)))
    (ha : mass X z (loss f x) ≤ δ * mass X z f)
    (hD : 0 < D) (hk : 0 ≤ K) (hδ : 0 ≤ δ) :
    (∑ i ∈ I, w i) * D^2 ≤ δ*K := by
  let W := ∑ i ∈ I, w i
  have hp : 0 ≤ W := sum_nonneg hw
  by_cases he : W = 0
  · exact le_trans (show W*D^2 ≤ 0 by rw [he,zero_mul]) (mul_nonneg hδ hk)
  have hl : W*(D * mass X z f) ≤ ∑ i ∈ I, w i *
      mass X z (fun S => mark q (U' i) S * loss f x S) := by
    unfold W
    rw [sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rw [← force hz (hu i hi)]
    exact hd i hi
  have hb := weighted_bound X hz0 (fun S => (loss_bounds hf hn x S).1)
    w (fun i => mark q (U' i)) I
  have hr : (W*(D * mass X z f))^2 ≤ (δ * mass X z f) * (W * (K * mass X z f)) := by
    apply le_trans (pow_le_pow_left₀ (by positivity) hl 2)
    apply hb.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ W * (K * mass X z f)))
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ mass X z (loss f x) from
      sum_nonneg fun S _ => mul_nonneg (by positivity) (loss_bounds hf hn _ _).1)
    unfold W
    rw [sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
    apply le_trans _ (mul_le_mul_of_nonneg_right (hK i hi) hm.le)
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (overlap_mass hz hz0 hq hf hn (hu i hi) (hu j hj)) (hw j hj)
  apply le_of_mul_le_mul_left _ (show 0 < W*(mass X z f)^2 from mul_pos
    (lt_of_le_of_ne hp (Ne.symm he)) (by positivity))
  change W*(mass X z f)^2 * (W*D^2) ≤ _
  linarith only [hr]

end

/-! # 4. The weighted obstruction lemma -/

section

variable {ι : Type} {I : Finset ι} {z : ℝ} {f : Finset ℕ → ℝ}
variable {D K δ : ℝ} {w : ι → ℝ}

lemma charge (hz : q*z = 1+z) (hz0 : 0 ≤ z) (hq : 1 ≤ q)
    (hf : Antitone f) (hn : ∀ S, 0 ≤ f S) (hm : 0 < mass X z f)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hc : C ⊆ X)
    (E : ι → Finset ℕ)
    (he : ∀ i ∈ I, E i ⊆ C ∧ (E i).card ≤ k ∧ f (E i) = 0)
    (hk : ∀ x ∈ C, ∀ V : Finset ℕ, V.card ≤ k → x ∉ V →
      (∑ i ∈ I with x ∈ E i, w i * q^(V ∩ E i).card) ≤ K)
    (ha : ∀ x ∈ C, mass X z (loss f x) ≤ δ * mass X z f)
    (hD : 0 < D) (hd : k*D < 1) (hK : 0 ≤ K) (hδ : 0 ≤ δ) :
    (∑ i ∈ I, w i) * D^2 ≤ C.card * (δ*K) := by
  have hq0 : 0 ≤ q := by linarith
  let P (U : Finset ℕ) := mass X z (fun S => f (U ∪ S))
  have hl (i) (hi : i ∈ I) : ∃ x ∈ E i, ∃ U ⊆ (E i).erase x,
      D * mass X z f ≤ mass X z (fun S => loss f x (U ∪ S)) := by
    have h0 : P (E i) = 0 := by
      have aux (S) : f (E i ∪ S) = 0 := le_antisymm
        ((hf subset_union_left).trans (he _ hi).2.2.le) (hn _)
      simp [P,mass,aux]
    have he' : P ∅ = mass X z f := by simp [P]
    have hlt : ((E i).card:ℝ)* D < 1 := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (he _ hi).2.1) hD.le) hd
    obtain ⟨x,hx,U,hu,h⟩ := first_loss (E i) P (D * mass X z f)
      (by rw [h0,he',sub_zero,← mul_assoc]; simpa using mul_lt_mul_of_pos_right hlt hm)
    exact ⟨x,hx,U,hu,by rw [measure_shift]; exact h.le⟩
  choose! a ha' U hu hs using hl
  have hsu (i) (hi : i ∈ I) := (hu i hi).trans (erase_subset _ _)
  have hmem : ∀ i ∈ I, a i ∈ C := fun i hi => (he _ hi).1 (ha' _ hi)
  rw [← sum_fiberwise_of_maps_to hmem w,sum_mul]
  conv_rhs => rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  have bound (i) (hi : i ∈ I.filter (fun j => a j = x)) :
      (∑ j ∈ I with a j = x, w j * q^((U i) ∩ U j).card) ≤ K := by
    obtain ⟨hi,hix⟩ := mem_filter.mp hi
    have hn' : x ∉ U i := fun e => (mem_erase.mp (hu i hi e)).1 hix.symm
    apply le_trans _ (hk _ hx (U i) ((card_le_card (hsu i hi)).trans (he i hi).2.1) hn')
    apply le_trans (b := ∑ j ∈ I with a j = x, w j * q^(U i ∩ E j).card)
    · refine sum_le_sum fun j hj => ?_
      have hj' := (mem_filter.mp hj).1
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq
        (card_le_card (inter_subset_inter (Subset.refl _) (hsu j hj')))) (hw j hj')
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨hj',rfl⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj',ha' _ hj'⟩
    exact fun j hj _ => mul_nonneg (hw _ (mem_filter.mp hj).1) (by positivity)
  exact charge_one hz hz0 hq0 hf hn hm (fun j hj => hw _ (mem_filter.mp hj).1)
    (fun j hj => (hsu _ (mem_filter.mp hj).1).trans ((he _ (mem_filter.mp hj).1).1.trans hc))
    bound (fun j hj => by obtain ⟨hj',rfl⟩ := mem_filter.mp hj; exact hs j hj')
    (ha _ hx) hD hK hδ

end

/-! # 5. Equal-sum pairs and disjoint blocks -/

section

abbrev Pair := ℕ × ℕ
def reps (X : Finset ℕ) (n : ℕ) : Finset Pair :=
  (X ×ˢ X).filter fun p => p.1+p.2=n

def Limited (X : Finset ℕ) (k : ℕ) : Prop := ∀ n, (reps X n).card < k
def Valid (X : Finset ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  X.powerset.filter fun A => Limited A k

lemma mem_reps {p : Pair} : p ∈ reps X n ↔ (p.1 ∈ X ∧ p.2 ∈ X) ∧ p.1+p.2=n := by
  simp [reps]

lemma restrict_reps (hab : A ⊆ B) (n : ℕ) : reps A n ⊆ reps B n := by
  intro p hp
  obtain ⟨⟨ha,hb⟩,h⟩ := mem_reps.mp hp
  exact mem_reps.mpr ⟨⟨hab ha,hab hb⟩,h⟩

lemma Limited.sub (h : Limited B k) (ha : A ⊆ B) : Limited A k :=
  fun n => lt_of_le_of_lt (card_le_card (restrict_reps ha n)) (h n)

def totals (A B : Finset ℕ) := (A ×ˢ B).image (fun p => p.1 + p.2)
lemma totals_bound (A B : Finset ℕ) : (totals A B).card ≤ A.card * B.card :=
  card_image_le.trans (by rw [card_product])

lemma sum_mem {p : Pair} (hp : p ∈ reps X n) (hx : x=p.1 ∨ x=p.2) :
    n ∈ totals {x} X := by
  obtain ⟨⟨h1,h2⟩,h⟩ := mem_reps.mp hp
  rcases hx with rfl|rfl
  · exact mem_image.mpr ⟨(p.1,p.2),mem_product.mpr ⟨mem_singleton_self _,h2⟩,h⟩
  exact mem_image.mpr ⟨(p.2,p.1),mem_product.mpr ⟨mem_singleton_self _,h1⟩,(add_comm ..).trans h⟩

def ends (p : Pair) : Finset ℕ := {p.1,p.2}
lemma end_card (p : Pair) : (ends p).card ≤ 2 := by
  apply (card_insert_le ..).trans
  simp

lemma ends_in {p : Pair} (hp : p ∈ reps X n) : ends p ⊆ X := by
  have h := (mem_reps.mp hp).1
  exact insert_subset h.1 (singleton_subset_iff.mpr h.2)

lemma hit_count {P : Finset Pair} (hP : P ⊆ reps X n) (V : Finset ℕ) :
    (P.filter fun p => (V ∩ ends p).Nonempty).card ≤ 2 * V.card := by
  let F := fun y : ℕ => ({(y,n-y),(n-y,y)} : Finset Pair)
  have hs : (P.filter fun p => (V ∩ ends p).Nonempty) ⊆ V.biUnion F := by
    intro p hp
    obtain ⟨hp,y,hy⟩ := mem_filter.mp hp
    have he := (mem_reps.mp (hP hp)).2
    obtain ⟨hy,hz⟩ := mem_inter.mp hy
    apply mem_biUnion.mpr
    refine ⟨y,hy,?_⟩
    simp only [ends,mem_insert,mem_singleton] at hz
    simp only [F,mem_insert,mem_singleton,Prod.ext_iff]
    omega
  rw [mul_comm]
  exact (card_le_card hs).trans (card_biUnion_le_card_mul V F 2
    (fun y _ => (card_insert_le ..).trans (by simp)))

abbrev Row (k : ℕ) := Fin k → Pair
abbrev Box (k : ℕ) := Fin k → Finset Pair
def support (u : Row k) := univ.biUnion (fun j => ends (u j))
def rows (B : Box k) : Finset (Row k) := Fintype.piFinset B

structure Block (X : Finset ℕ) (n k L : ℕ) (B : Box k) : Prop where
  sub : ∀ j, B j ⊆ reps X n
  size : ∀ j, (B j).card = L
  sep : ∀ i j, ∀ p ∈ B i, p ∈ B j → i = j

lemma blocks {L : ℕ} (h : k * L ≤ (reps X n).card) :
    ∃ B, Block X n k L B := by
  let e : Fin k × Fin L ↪ ↥(reps X n) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using h))
  let f (i : Fin k) (a : Fin L) : Pair := (e (i,a)).val
  refine ⟨fun i => univ.image (f i),?_,?_,?_⟩
  · intro i p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact (e (i,a)).property
  · intro i
    have hi : Function.Injective (f i) := fun a b he =>
      (Prod.mk.inj (e.injective (Subtype.ext he))).2
    simp [card_image_of_injective _ hi]
  intro i j p hp hp'
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  obtain ⟨b,_,he⟩ := mem_image.mp hp'
  exact (Prod.mk.inj (e.injective (Subtype.ext he.symm))).1

lemma block_valid {L : ℕ} {B : Box k} (h : Block X n k L B) {u : Row k}
    (hu : u ∈ rows B) :
    support u ⊆ X ∧ (support u).card ≤ 2*k ∧ ¬Limited (support u) k := by
  have hi := Fintype.mem_piFinset.mp hu
  have he (i) := h.sub i (hi i)
  refine ⟨biUnion_subset.mpr (fun i _ => ends_in (he i)),?_,?_⟩
  · apply (card_biUnion_le_card_mul _ _ 2 (fun i _ => end_card (u i))).trans
    simp [mul_comm]
  intro hbad
  have hs : univ.image u ⊆ reps (support u) n := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    have hsub : ends (u i) ⊆ support u := subset_biUnion_of_mem (fun j => ends (u j)) (mem_univ i)
    exact mem_reps.mpr ⟨⟨hsub (by simp [ends]),hsub (by simp [ends])⟩,(mem_reps.mp (he i)).2⟩
  have hin : Function.Injective u := fun i j heq => h.sep i j _ (hi i) (heq.symm ▸ hi j)
  have hc := (card_le_card hs).trans_lt (hbad n)
  simp [card_image_of_injective _ hin] at hc

end

/-! # 6. Costs over a Cartesian product -/

section

variable {P : Finset Pair} {L : ℕ} {d : ℝ}
def cost (q : ℝ) (V : Finset ℕ) (p : Pair) := q^(V ∩ ends p).card

lemma pair_cost  (hP : P ⊆ reps X n)
    (hV : V.card ≤ 2*k) (h0 : 0 ≤ d)
    (hb : ∀ p ∈ P, cost q V p ≤ d) :
    (∑ p ∈ P, cost q V p) ≤ (P.card:ℝ) + 4*k*d := by
  let R := P.filter fun p => (V ∩ ends p).Nonempty
  have hr : R.card ≤ 4*k := by
    have h : R.card ≤ 2*V.card := hit_count hP V
    omega
  calc
    _ ≤ ∑ p ∈ P, (1 + if (V ∩ ends p).Nonempty then d else 0) := by
      refine sum_le_sum fun p hp => ?_
      split
      · linarith [hb p hp]
      · rename_i h
        rw [cost,not_nonempty_iff_eq_empty.mp h,card_empty,pow_zero,add_zero]
    _ = (P.card:ℝ) + R.card*d := by
      rw [sum_add_distrib,← sum_filter]
      simp [R]
    _ ≤ _ := by gcongr; exact_mod_cast hr

lemma fixed_cost (hP : P ⊆ reps X n) (h0 : 0 ≤ d)
    (hb : ∀ p ∈ P, x ∈ ends p → cost q V p ≤ d) :
    (∑ p ∈ P, if x ∈ ends p then cost q V p else 0) ≤ 2*d := by
  rw [← sum_filter]
  have hs : (P.filter fun p => x ∈ ends p).card ≤ 2 := by
    simpa [Finset.Nonempty] using hit_count hP {x}
  apply (sum_le_sum (fun p hp => hb p (mem_filter.mp hp).1 (mem_filter.mp hp).2)).trans
  rw [sum_const,nsmul_eq_mul]
  gcongr
  exact_mod_cast hs

lemma many_cost (hq : 1 ≤ q) (V : Finset ℕ) (u : Row k) :
    q^(V ∩ support u).card ≤ ∏ i, cost q V (u i) := by
  have h : V ∩ support u ⊆ univ.biUnion (fun i => V ∩ ends (u i)) := by
    intro a ha
    obtain ⟨ha,hb⟩ := mem_inter.mp ha
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hb
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨ha,h⟩⟩
  simp only [cost,prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hq ((card_le_card h).trans card_biUnion_le)

def chargeCost (q : ℝ) (V : Finset ℕ) (x : ℕ) (j i : Fin k) (p : Pair) :=
  if i=j ∧ x ∉ ends p then 0 else cost q V p

lemma row_cost (hq : 1 ≤ q) (V : Finset ℕ) (x : ℕ) (u : Row k) :
    (if x ∈ support u then q^(V ∩ support u).card else 0) ≤
      ∑ j, ∏ i, chargeCost q V x j i (u i) := by
  have hq0 : 0 ≤ q := by linarith
  have hp (j : Fin k) (_ : j ∈ univ) : 0 ≤ ∏ i, chargeCost q V x j i (u i) := by
    refine prod_nonneg fun i _ => ?_
    unfold chargeCost cost
    split <;> positivity
  split
  · rename_i h
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp h
    apply le_trans _ (single_le_sum hp hj)
    apply (many_cost hq _ u).trans
    exact le_of_eq (prod_congr rfl (fun i _ => by
      have he : ¬(i=j ∧ x ∉ ends (u i)) := fun h => h.2 (h.1.symm ▸ hx)
      rw [chargeCost,if_neg he]))
  exact sum_nonneg hp

lemma box_cost {B : Box (g+1)} (hB : Block X n (g+1) L B)
    (hq : 1 ≤ q) (hV : V.card ≤ 2*(g+1)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : ∀ p ∈ reps X n, x ∈ ends p → cost q V p ≤ a)
    (hc : ∀ p ∈ reps X n, cost q V p ≤ b) :
    (∑ u ∈ rows B, if x ∈ support u then q^(V ∩ support u).card else 0) ≤
      ((g:ℝ)+1)*(2*a)*((L:ℝ)+4*(g+1)*b)^g := by
  have hq0 : 0 ≤ q := by linarith
  apply (sum_le_sum (fun u _ => row_cost hq V x u)).trans
  rw [sum_comm, mul_assoc]
  let D := (L:ℝ)+4*(g+1)*b
  have hd : 0 ≤ D := by unfold D; positivity
  have he : ((g:ℝ)+1)*(2*a*D^g) = ∑ _ : Fin (g+1), 2*a*D^g := by simp
  rw [he]
  refine sum_le_sum fun j hj => ?_
  unfold rows
  rw [← prod_univ_sum B (chargeCost q V x j),← mul_prod_erase _ _ hj]
  have hn (i : Fin (g+1)) : 0 ≤ ∑ p ∈ B i, chargeCost q V x j i p := by
    refine sum_nonneg fun p _ => ?_
    unfold chargeCost cost
    split <;> positivity
  apply mul_le_mul _ _ (prod_nonneg fun i _ => hn i) (by positivity)
  · simpa [chargeCost] using fixed_cost (hB.sub j) ha (fun p h => hm p (hB.sub j h))
  have hd' : D^g = ∏ _i ∈ univ.erase j, D := by simp [card_erase_of_mem hj]
  rw [hd']
  refine prod_le_prod (fun i _ => hn i) fun i hi => ?_
  simpa [chargeCost,(mem_erase.mp hi).1,hB.size,D] using
    pair_cost (q := q) (hB.sub i) hV hb (fun p h => hc p (hB.sub i h))

end

/-! # 7. Exceptional sums and the choice of parameters -/

section

def price (g : ℕ) : ℝ := ((g:ℝ)+1)*2*(1+4*(g+1))^g
lemma price_pos (g : ℕ) : 0 < price g := by unfold price; positivity

def exceptional (V : Finset ℕ) (x : ℕ) := totals (insert x V) (insert x V)

lemma low_cost {p : Pair} (hq : 1 ≤ q) (hn : ¬(p.1 ∈ V ∧ p.2 ∈ V)) :
    cost q V p ≤ q := by
  have h : (V ∩ ends p).card ≤ 1 := by
    rw [card_le_one]
    intro u hu v hv
    simp only [mem_inter,ends,mem_insert,mem_singleton] at hu hv
    grind
  simpa [cost] using pow_le_pow_right₀ hq h

lemma scale_box {a b r : ℝ} {L : ℕ} {B : Box (g+1)}
    (hB : Block X n (g+1) L B)
    (hq : 1 ≤ q) (hV : V.card ≤ 2*(g+1)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : ∀ p ∈ reps X n, x ∈ ends p → cost q V p ≤ a)
    (hc : ∀ p ∈ reps X n, cost q V p ≤ b)
    (hl : 0 < L) (hr : 1 ≤ r) (hbr : b ≤ L*r) :
    (∑ u ∈ rows B, if x ∈ support u then q^(V ∩ support u).card else 0) /
      (L:ℝ)^g ≤ price g * (a*r^g) := by
  rw [div_le_iff₀ (by positivity : 0 < (L:ℝ)^g)]
  apply (box_cost hB hq hV ha hb hm hc).trans
  have hd : (L:ℝ) ≤ L*r := le_mul_of_one_le_right (by positivity) hr
  calc
    _ ≤ ((g:ℝ)+1)*(2*a)*((L:ℝ)*r+4*(g+1)*(L*r))^g := by gcongr
    _ = _ := by
      rw [show (L:ℝ)*r+4*(g+1)*(L*r) = (1+4*(g+1))*r*L by ring,mul_pow,mul_pow]
      unfold price
      ring

def height (t g : ℕ) := t^(2*g+1)
def rate (t g : ℕ) := t^(g+1)

lemma box_estimate {L : ℕ} {B : Box (g+1)}
    (hB : Block X n (g+1) L B) (ht : 1 ≤ t) (hl : height t g ≤ L)
    (hV : V.card ≤ 2*(g+1)) (hx : x ∉ V) (hq : q = rate t g) :
    (∑ u ∈ rows B, if x ∈ support u then q^(V ∩ support u).card else 0) /
      (L:ℝ)^g ≤ price g * (1 + if n ∈ exceptional V x then (height t g:ℝ) else 0) := by
  have hp : 0 < t := ht
  have hL : 0 < L := lt_of_lt_of_le (by unfold height; positivity) hl
  have hq1 : 1 ≤ q := by rw [hq,rate]; exact_mod_cast Nat.one_le_pow _ _ hp
  have he : q * (t:ℝ)^g = (height t g:ℝ) := by
    rw [hq,rate,height,Nat.cast_pow,Nat.cast_pow,← pow_add,show g+1+g=2*g+1 by omega]
  have hh : (height t g:ℝ) ≤ L := by exact_mod_cast hl
  have hqL : q ≤ (L:ℝ) := (le_mul_of_one_le_right (by linarith : 0 ≤ q)
    (one_le_pow₀ (by exact_mod_cast ht : (1:ℝ) ≤ t) (n:=g))).trans (he.le.trans hh)
  by_cases hn : n ∈ exceptional V x
  · rw [if_pos hn]
    have h2 : q^2 ≤ (L:ℝ)*t := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg t))
      rw [hq,rate,height,Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_succ]
      rw [show (g+1)*2 = 2*g+1+1 by omega]
    have hm (p) (_ : p ∈ reps X n) (h : x ∈ ends p) : cost q V p ≤ q := by
      apply low_cost hq1
      simp only [ends,mem_insert,mem_singleton] at h
      grind
    have hc (p) (_ : p ∈ reps X n) : cost q V p ≤ q^2 :=
      pow_le_pow_right₀ hq1 ((card_le_card inter_subset_right).trans (end_card p))
    apply (scale_box hB hq1 hV (by linarith : 0 ≤ q) (sq_nonneg q) hm hc
      hL (by exact_mod_cast ht : (1:ℝ) ≤ t) h2).trans
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith) (price_pos g).le
  rw [if_neg hn,add_zero]
  have hne (p) (h : p ∈ reps X n) : ¬(p.1 ∈ insert x V ∧ p.2 ∈ insert x V) :=
    fun he => hn (mem_image.mpr ⟨p,mem_product.mpr he,(mem_reps.mp h).2⟩)
  have hm (p) (h : p ∈ reps X n) (hx' : x ∈ ends p) : cost q V p ≤ 1 := by
    have ht' := hne p h
    have h0 : V ∩ ends p = ∅ := by
      ext y
      simp only [mem_inter,ends,mem_insert,mem_singleton,notMem_empty,iff_false] at *
      grind
    rw [cost,h0,card_empty,pow_zero]
  have hc (p) (h : p ∈ reps X n) : cost q V p ≤ q :=
    low_cost hq1 fun hh => hne p h ⟨mem_insert_of_mem hh.1,mem_insert_of_mem hh.2⟩
  simpa using scale_box hB hq1 hV zero_le_one (by linarith : 0 ≤ q) hm hc
    hL le_rfl (by simpa : q ≤ (L:ℝ)*1)

end

/-! # 8. Total weight and incidence -/

section

abbrev Ticket (k : ℕ) := Σ _n : ℕ, Row k

def deck (J : Finset ℕ) (B : ℕ → Box k) : Finset (Ticket k) :=
  J.sigma fun n => rows (B n)

def shadow (e : Ticket k) := support e.2
def weight (L : ℕ → ℕ) (g : ℕ) (e : Ticket (g+1)) : ℝ := ((L e.1:ℝ)^g)⁻¹

variable {J : Finset ℕ} {B : ℕ → Box (g+1)} {L : ℕ → ℕ}
lemma total_weight (hB : ∀ n ∈ J, Block C n (g+1) (L n) (B n))
    (hl : ∀ n ∈ J, 0 < L n) :
    ∑ e ∈ deck J B, weight L g e = ∑ n ∈ J, (L n:ℝ) := by
  unfold deck
  rw [sum_sigma]
  refine sum_congr rfl fun n hn => ?_
  have h := hl n hn
  simp only [weight,sum_const,nsmul_eq_mul,rows,Fintype.card_piFinset,
    (hB n hn).size,prod_const,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,pow_succ]
  field_simp

def factor (g : ℕ) : ℝ := price g * (1+(2*((g:ℝ)+1)+1)^2)
lemma factor_pos (g : ℕ) : 0 < factor g := mul_pos (price_pos g) (by positivity)

lemma hit_total {n : ℕ} (hB : Block C n (g+1) (L n) (B n))
    {u : Row (g+1)} (hu : u ∈ rows (B n)) (hm : x ∈ support u) :
    n ∈ totals {x} C := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
  have h := hB.sub i (Fintype.mem_piFinset.mp hu i)
  exact sum_mem h (by simpa [ends] using hi)

lemma incident (hB : ∀ n ∈ J, Block C n (g+1) (L n) (B n))
    (hl : ∀ n ∈ J, height t g ≤ L n) (ht : 1 ≤ t)
    (hs : height t g ≤ C.card) (hV : V.card ≤ 2*(g+1)) (hx : x ∉ V) :
    (∑ e ∈ deck J B with x ∈ shadow e,
      weight L g e * (rate t g : ℝ)^(V ∩ shadow e).card) ≤ factor g * C.card := by
  let J' := J.filter fun n => n ∈ totals {x} C
  have hsub : J' ⊆ J := filter_subset ..
  have hv : J'.card ≤ C.card :=
    (card_le_card (show J' ⊆ totals {x} C from fun _ h => (mem_filter.mp h).2)).trans
      ((totals_bound ..).trans (by simp))
  have he : (J'.filter fun n => n ∈ exceptional V x).card ≤ (2*(g+1)+1)^2 := by
    apply (card_le_card (show (J'.filter fun n => n ∈ exceptional V x) ⊆ exceptional V x from
      fun _ h => (mem_filter.mp h).2)).trans
    apply (totals_bound ..).trans
    rw [sq]
    have h := (card_insert_le x V).trans (Nat.add_le_add_right hV 1)
    exact Nat.mul_le_mul h h
  rw [sum_filter,deck,sum_sigma]
  apply le_trans (b := ∑ n ∈ J', price g * (1 + if n ∈ exceptional V x then (height t g:ℝ) else 0))
  · apply le_trans (le_of_eq (sum_subset hsub (f := fun n => ∑ u ∈ rows (B n),
      if x ∈ support u then weight L g ⟨n,u⟩ * (rate t g:ℝ)^(V ∩ support u).card else 0)
      (by
        intro n hn hne
        apply sum_eq_zero
        intro u hu
        exact if_neg (fun hx' => hne (mem_filter.mpr ⟨hn,hit_total (hB n hn) hu hx'⟩)))).symm)
    refine sum_le_sum fun n hn => ?_
    apply le_trans _ (box_estimate (hB n (hsub hn)) ht (hl n (hsub hn)) hV hx rfl)
    rw [div_eq_inv_mul,mul_sum]
    exact le_of_eq (sum_congr rfl fun u _ => by simp [weight,mul_ite])
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,factor,mul_assoc,add_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ (price_pos _).le
  exact add_le_add (by exact_mod_cast hv) (mul_le_mul (by exact_mod_cast he)
    (by exact_mod_cast hs) (by positivity) (by positivity))

end

/-! # 9. Counting the available pairs -/

section

def width (C : Finset ℕ) (g n : ℕ) := (reps C n).card / (g+1)
def links (C : Finset ℕ) (g N H : ℕ) :=
  (range (2*N)).filter fun n => H ≤ width C g n

lemma total_pairs {N : ℕ} (hc : C ⊆ range N) :
    (∑ n ∈ range (2*N), (reps C n).card) = C.card*C.card := by
  have hm : ∀ p ∈ C ×ˢ C, p.1+p.2 ∈ range (2*N) := by
    intro p hp
    have h1 := mem_range.mp (hc (mem_product.mp hp).1)
    have h2 := mem_range.mp (hc (mem_product.mp hp).2)
    exact mem_range.mpr (by omega)
  simpa [reps] using sum_fiberwise_of_maps_to (g := fun p : Pair => p.1+p.2)
    hm (fun _ => (1:ℕ))

lemma width_bound {N H : ℕ} (hc : C ⊆ range N) (hp : 0 < H) (g : ℕ) :
    C.card*C.card ≤ (g+1)*((∑ n ∈ links C g N H, width C g n) + 2*N*H) := by
  rw [← total_pairs hc,links,sum_filter]
  have he : 2*N*H = ∑ _n ∈ range (2*N), H := by simp
  rw [he,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun n _ => ?_
  have hi : (reps C n).card < (g+1) * (width C g n+1) := by
    rw [mul_comm,← Nat.div_lt_iff_lt_mul (by omega)]
    exact Nat.lt_succ_self _
  apply hi.le.trans
  apply Nat.mul_le_mul_left
  split <;> omega

lemma small_card {N H : ℕ} (hc : C ⊆ range N) (hp : 0 < H)
    (h : H ≤ C.card →
      4*((g:ℝ)+1)*(∑ n ∈ links C g N H, (width C g n:ℝ)) ≤ (C.card:ℝ)^2) :
    C.card^2 ≤ 4*(g+1)*N*H := by
  by_cases hs : H ≤ C.card
  · have h' : 4*(g+1)*(∑ n ∈ links C g N H, width C g n) ≤ C.card^2 := by exact_mod_cast h hs
    nlinarith [width_bound hc hp g]
  have hh : C.card ≤ N := (card_le_card hc).trans (by simp)
  rw [sq]
  exact Nat.mul_le_mul (hh.trans (Nat.le_mul_of_pos_left _ (by omega))) (le_of_not_ge hs)

end

/-! # 10. Bounding the set of candidates -/

section

def toll (g : ℕ) : ℝ := (2*((g:ℝ)+1)+1)⁻¹
def fee (g : ℕ) : ℝ := toll g ^2 / (4*((g:ℝ)+1)*factor g)

lemma toll_pos (g : ℕ) : 0 < toll g := by unfold toll; positivity
lemma fee_pos (g : ℕ) : 0 < fee g := by
  have := factor_pos g
  have := toll_pos g
  unfold fee
  positivity

def pool (X : Finset ℕ) (g : ℕ) (z : ℝ) (f : Finset ℕ → ℝ) :=
  X.filter fun x => mass X z (loss f x) ≤ fee g * mass X z f

lemma pool_bound {N : ℕ} (hX : X ⊆ range N) {z : ℝ}
    (ht : 1 ≤ t) (hz : (rate t g:ℝ)*z = 1+z) (hz0 : 0 ≤ z)
    {f : Finset ℕ → ℝ} (hf : Antitone f) (hn : ∀ S, 0 ≤ f S)
    (hm : 0 < mass X z f) (he : ∀ S, ¬Limited S (g+1) → f S = 0) :
    (pool X g z f).card^2 ≤ 4*(g+1)*N*height t g := by
  let C := pool X g z f
  let L := width C g
  let J := links C g N (height t g)
  have hc : C ⊆ X := filter_subset ..
  have hp : 0 < height t g := pow_pos ht _
  apply small_card (hc.trans hX) hp
  intro hs
  have hl : ∀ n ∈ J, height t g ≤ L n := fun _ h => (mem_filter.mp h).2
  have hb (n : ℕ) : ∃ B, Block C n (g+1) (L n) B :=
    blocks (Nat.mul_div_le _ _)
  choose B hB using hb
  have hd : ((2*(g+1):ℕ):ℝ)*toll g < 1 := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,toll]
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith
  have hq : 1 ≤ (rate t g:ℝ) := by exact_mod_cast (Nat.one_le_pow (g+1) t ht)
  have ha := charge (I := deck J B) (k := 2*(g+1)) (w := weight L g)
    hz hz0 hq hf hn hm (fun i _ => by unfold weight; positivity) hc shadow
    (fun i hi => by
      have h := block_valid (hB i.1) (mem_sigma.mp hi).2
      exact ⟨h.1,h.2.1,he _ h.2.2⟩)
    (fun x _ V hv hx => incident (fun n _ => hB n) hl ht hs hv hx)
    (fun x hx => (mem_filter.mp hx).2) (toll_pos g) hd
    (mul_nonneg (factor_pos g).le (Nat.cast_nonneg C.card)) (fee_pos g).le
  rw [total_weight (fun n _ => hB n) (fun n h => hp.trans_le (hl n h))] at ha
  have hF := factor_pos g
  have hD := toll_pos g
  change 4*((g:ℝ)+1)*(∑ n ∈ J, (L n:ℝ)) ≤ (C.card:ℝ)^2
  unfold fee at ha
  field_simp at ha
  nlinarith only [ha]

end

/-! # 11. Choosing a fingerprint -/

section

open Real
variable {N : ℕ} {z : ℝ}

def accept (g : ℕ) (T S : Finset ℕ) : ℝ :=
  if Limited (T ∪ S) (g+1) then 1 else 0

lemma accept_nn (g : ℕ) (T S : Finset ℕ) : 0 ≤ accept g T S := by
  unfold accept
  split <;> norm_num

lemma accept_down (g : ℕ) (T : Finset ℕ) : Antitone (accept g T) := by
  intro U V h
  have ha : Limited (T ∪ V) (g+1) → Limited (T ∪ U) (g+1) :=
    fun h' => h'.sub (union_subset_union (Subset.refl _) h)
  unfold accept
  split_ifs <;> first | norm_num; done | tauto

lemma accept_mass (hz : 0 ≤ z) (X : Finset ℕ) (h : Limited T (g+1)) :
    1 ≤ mass X z (accept g T) := by
  have h' : ∅ ∈ X.powerset := by simp
  apply le_trans _ (single_le_sum (f := fun S => z^S.card * accept g T S)
    (fun S _ => mul_nonneg (by positivity) (accept_nn ..)) h')
  simp [accept,h]

lemma accept_diff (X T : Finset ℕ) (g x : ℕ) (z : ℝ) :
    mass X z (loss (accept g T) x) =
      mass X z (accept g T) - mass X z (accept g (insert x T)) := by
  simp only [mass,loss,accept,union_insert,insert_union,mul_sub,sum_sub_distrib]

lemma mass_exp (X : Finset ℕ) (hz : 0 ≤ z) :
    mass X z (fun _ => 1) ≤ exp (X.card*z) := by
  rw [whole,exp_nat_mul,add_comm]
  exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _

def scan (X : Finset ℕ) (g : ℕ) (z : ℝ) (T : Finset ℕ) :=
  pool X g z (accept g T)

lemma seed (ha : Limited A (g+1)) (hx : A ⊆ X) (hz : 0 ≤ z) :
    ∃ T ⊆ A, T.card * fee g ≤ X.card*z ∧ A ⊆ scan X g z T := by
  let P (U : Finset ℕ) := mass X z (accept g U)
  let G (U : Finset ℕ) := exp (U.card * fee g) * P U
  obtain ⟨T,ht,hm⟩ := exists_min_image A.powerset G (by exact ⟨∅,by simp⟩)
  have ht' := mem_powerset.mp ht
  have hp : 1 ≤ P T := accept_mass hz _ (ha.sub ht')
  have hn : 0 ≤ P T := by linarith
  refine ⟨T,ht',?_,?_⟩
  · apply exp_le_exp.mp
    calc
      _ ≤ G T := le_mul_of_one_le_right (exp_pos _).le hp
      _ ≤ G ∅ := hm _ (by simp)
      _ = P ∅ := by simp [G]
      _ ≤ mass X z (fun _ => 1) := mass_le hz (by intro S; unfold accept; split <;> norm_num)
      _ ≤ _ := mass_exp X hz
  intro x h
  refine mem_filter.mpr ⟨hx h,?_⟩
  rw [accept_diff]
  change P T - P (insert x T) ≤ fee g * P T
  by_cases hxt : x ∈ T
  · rw [insert_eq_of_mem hxt,sub_self]
    exact mul_nonneg (fee_pos _).le hn
  have he := hm (insert x T) (mem_powerset.mpr (insert_subset h ht'))
  simp only [G,card_insert_of_notMem hxt,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
    exp_add,mul_assoc] at he
  have hu := le_of_mul_le_mul_left he (exp_pos _)
  have hv : exp (-fee g) * P T ≤ P (insert x T) := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    exact hu
  linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (-fee g)) hn]

theorem encoding (hX : X ⊆ range N) (ha : Limited A (g+1)) (hx : A ⊆ X)
    (ht : 1 ≤ t) (hz : (rate t g:ℝ)*z = 1+z) (hz0 : 0 ≤ z) :
    ∃ T ⊆ A, T.card * fee g ≤ X.card*z ∧ A ⊆ scan X g z T ∧
      (scan X g z T).card^2 ≤ 4*(g+1)*N*height t g := by
  obtain ⟨T,hT,hh,h⟩ := seed ha hx hz0
  have hp := accept_mass hz0 X (ha.sub hT)
  refine ⟨T,hT,hh,h,pool_bound hX ht hz hz0 (accept_down ..) (accept_nn g T)
    (lt_of_lt_of_le zero_lt_one hp) ?_⟩
  intro S hS
  exact if_neg (fun h => hS (h.sub subset_union_right))

end

/-! # 12. Counting fingerprints -/

section

open Real
variable {N : ℕ} {r z b : ℝ}

def seeds (X : Finset ℕ) (g t N : ℕ) (z : ℝ) :=
  X.powerset.filter fun T => T.card * fee g ≤ X.card*z ∧
    (scan X g z T).card^2 ≤ 4*(g+1)*N*height t g

lemma count_seeds (X : Finset ℕ) (g t N : ℕ)
    (hz : 0 ≤ z) (hr : 0 ≤ r) (hs : exp (-r) ≤ z) :
    ((seeds X g t N z).card:ℝ) ≤ exp ((1+r/fee g)*(X.card*z)) := by
  have hp := fee_pos g
  let c := r/fee g*(X.card*z)
  have hw (T) (ht : T ∈ seeds X g t N z) : exp (-c) ≤ z^T.card * (1:ℝ) := by
    have hlt := (mem_filter.mp ht).2.1
    have hc : (T.card:ℝ)*r ≤ c := by
      unfold c
      rw [div_mul_eq_mul_div,le_div_iff₀ hp]
      nlinarith only [mul_le_mul_of_nonneg_left hlt hr]
    rw [mul_one]
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le hs T.card)
    rw [← exp_nat_mul,exp_le_exp]
    linarith
  have hm : (seeds X g t N z).card * exp (-c) ≤ exp (X.card*z) := by
    apply le_trans _ (mass_exp X hz)
    rw [← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum hw).trans
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
  rw [add_mul,one_mul,exp_add]
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hm
  exact hm

lemma count_step (hX : X ⊆ range N) (ht : 1 ≤ t)
    (he : (rate t g:ℝ)*z = 1+z) (hz : 0 ≤ z) (hr : 0 ≤ r) (hs : exp (-r) ≤ z)
    (hb : ∀ C : Finset ℕ, C ⊆ range N → C.card^2 ≤ 4*(g+1)*N*height t g →
       ((Valid C (g+1)).card:ℝ) ≤ exp b) :
    ((Valid X (g+1)).card:ℝ) ≤ exp (b + (1+r/fee g)*(X.card*z)) := by
  let W (T) := Valid (scan X g z T) (g+1)
  let I := seeds X g t N z
  have hh : Valid X (g+1) ⊆ I.biUnion W := by
    intro A hA
    obtain ⟨hA,h⟩ := mem_filter.mp hA
    have ha := mem_powerset.mp hA
    obtain ⟨T,hT,hw,hc,hs⟩ := encoding hX h ha ht he hz
    exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (hT.trans ha),hw,hs⟩,
      mem_filter.mpr ⟨mem_powerset.mpr hc,h⟩⟩
  have hsum := (card_le_card hh).trans card_biUnion_le
  rw [exp_add,mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (count_seeds X g t N hz hr hs) (exp_pos _).le)
  apply (Nat.cast_le.mpr hsum).trans
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun T hT =>
    hb _ ((filter_subset _ X).trans hX) (mem_filter.mp hT).2.2

end

/-! # 13. The sequence of scales -/

section

open Real
def ratio (g : ℕ) : ℝ := 2^(2*g+1)
def radius (g N : ℕ) : ℝ := 2*((g:ℝ)+1)*√(N:ℝ)
def stepCost (g N : ℕ) : ℝ := 2*radius g N*ratio g*(1+(2*(g:ℝ)+2)/fee g)
def bank (g N j : ℕ) : ℝ := radius g N * ratio g +
  stepCost g N * (4 - (2*(j:ℝ)+4)/2^j)

lemma rad_nn (g N : ℕ) : 0 ≤ radius g N := by unfold radius; positivity
lemma ratio_ge (g : ℕ) : 2 ≤ ratio g := by
  simpa [ratio] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega : 1 ≤ 2*g+1)
lemma step_nn (g N : ℕ) : 0 ≤ stepCost g N := by
  have := fee_pos g
  have := rad_nn g N
  unfold stepCost ratio
  positivity

lemma volume {N : ℕ} (hc : C.card^2 ≤ 4*(g+1)*N*height (4^j) g) :
    (C.card:ℝ) ≤ radius g N * ratio g ^ j := by
  have hh : (height (4^j) g:ℝ) = (ratio g ^ j)^2 := by
    simp only [height,ratio,Nat.cast_pow,Nat.cast_ofNat]
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
    congr 1
    ring
  have he : (C.card:ℝ)^2 ≤ 4*((g:ℝ)+1)*N*(height (4^j) g:ℝ) := by exact_mod_cast hc
  rw [hh] at he
  have h0 := rad_nn g N
  have hr : 0 < ratio g := by unfold ratio; positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply he.trans
  rw [mul_pow,radius,mul_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
  gcongr
  nlinarith [(Nat.cast_nonneg (α:=ℝ) g)]

def scale (g j : ℕ) : ℝ := rate (4^j) g
lemma scale_eq (g j : ℕ) : scale g j = (2*ratio g)^j := by
  simp only [scale,rate,ratio,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_succ',← pow_mul,← pow_mul,← pow_mul]
  congr 1
  ring

lemma scale_large (g : ℕ) (hj : 1 ≤ j) : 2 ≤ scale g j := by
  rw [scale_eq]
  have h := ratio_ge g
  exact le_trans (by linarith : 2 ≤ 2*ratio g)
    (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 2*ratio g) hj)

def activity (g j : ℕ) : ℝ := (scale g j - 1)⁻¹
def logprice (g j : ℕ) : ℝ := (2*(g:ℝ)+2)*j

lemma activity_id (g : ℕ) (hj : 1 ≤ j) :
    (rate (4^j) g:ℝ)*activity g j = 1+activity g j := by
  have h := scale_large g hj
  change scale g j * _ = _
  unfold activity
  have hp : 0 < scale g j - 1 := by linarith
  field_simp
  ring

lemma activity_lb (g : ℕ) (hj : 1 ≤ j) :
    exp (-logprice g j) ≤ activity g j := by
  have h := scale_large g hj
  rw [exp_neg,activity]
  apply (inv_le_inv₀ (exp_pos _) (by linarith : 0 < scale g j - 1)).mpr
  apply le_trans (sub_le_self _ zero_le_one)
  have he : scale g j = (2:ℝ)^((2*g+2)*j) := by
    rw [scale_eq,ratio,← pow_succ',pow_mul]
  rw [he,show logprice g j = (((2*g+2)*j:ℕ):ℝ)*1 by simp [logprice],exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _

lemma step_price {N : ℕ} (hj : 1 ≤ j) (hm : (X.card:ℝ) ≤ radius g N * ratio g^(j+1)) :
    bank g N j + (1+logprice g j/fee g)*(X.card*activity g j) ≤ bank g N (j+1) := by
  have h := scale_large g hj
  have hp := fee_pos g
  have hh := rad_nn g N
  have hr : 0 < ratio g := by unfold ratio; positivity
  have h1 : (X.card:ℝ)*activity g j ≤ 2*radius g N*ratio g/2^j := by
    rw [activity,← div_eq_mul_inv,div_le_div_iff₀ (by linarith : 0 < scale g j - 1)
      (by positivity)]
    calc
      _ ≤ (radius g N*ratio g^(j+1)) * 2^j := by gcongr
      _ = radius g N*ratio g*scale g j := by rw [scale_eq,mul_pow,pow_succ]; ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h
                     (show 0 ≤ radius g N*ratio g by positivity)]
  have he : 1+logprice g j/fee g ≤ (1+(2*(g:ℝ)+2)/fee g)*(j+1) := by
    unfold logprice
    field_simp
    nlinarith
  have hz : 0 ≤ activity g j := inv_nonneg.mpr (by linarith : 0 ≤ scale g j - 1)
  apply le_trans (add_le_add_right (mul_le_mul he h1 (by positivity) (by positivity)) _)
  unfold bank stepCost
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  exact le_of_eq (by ring)

end

/-! # 14. Iteration and passage to unordered pairs -/

section

open Real
variable {N : ℕ}

lemma layered (g N j : ℕ) (hj : 1 ≤ j) (X : Finset ℕ) (hX : X ⊆ range N)
    (hm : (X.card:ℝ) ≤ radius g N * ratio g ^ j) :
    ((Valid X (g+1)).card:ℝ) ≤ exp (bank g N j) := by
  induction j, hj using Nat.le_induction generalizing X with
  | base =>
    apply le_trans (Nat.cast_le.mpr (card_le_card (show Valid X (g+1) ⊆ X.powerset from
      filter_subset ..)))
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    apply le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) _)
    rw [← exp_nat_mul,exp_le_exp,mul_one]
    rw [pow_one] at hm
    unfold bank
    norm_num
    linarith [step_nn g N]
  | succ j hj ih =>
    have hz : 0 ≤ activity g j := inv_nonneg.mpr (by linarith [scale_large g hj] :
      0 ≤ scale g j - 1)
    apply le_trans _ (exp_le_exp.mpr (step_price hj hm))
    exact count_step hX (show 1 ≤ 4^j from Nat.one_le_pow _ _ (by decide)) (activity_id g hj) hz
      (by unfold logprice; positivity) (activity_lb g hj) (fun C hc h => ih C hc (volume h))

def constant (g : ℕ) : ℝ := 2*((g:ℝ)+1)*ratio g *
  (1+8*(1+(2*(g:ℝ)+2)/fee g))

theorem ordered_count (g N : ℕ) :
    ((Valid (range N) (g+1)).card:ℝ) ≤ exp (constant g * √(N:ℝ)) := by
  have hh : (N:ℝ) ≤ radius g N * ratio g ^ (N+1) := by
    by_cases hN : N=0
    · simp [hN,radius]
    have hs : (1:ℝ) ≤ √(N:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)
    have hb : 1 ≤ radius g N := by
      unfold radius
      exact one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg (α:=ℝ) g)]) hs
    calc
      _ ≤ (2:ℝ)^(N+1) := by exact_mod_cast (show N ≤ 2^(N+1) by have := Nat.lt_two_pow_self (n:=N+1); omega)
      _ ≤ ratio g^(N+1) := by gcongr; exact ratio_ge _
      _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (by linarith [ratio_ge g]) _) hb
  apply (layered g N (N+1) (by omega) (range N) (Subset.refl _) (by simpa)).trans
  apply exp_le_exp.mpr
  unfold bank
  calc
    _ ≤ radius g N * ratio g + stepCost g N * 4 := by
      have := step_nn g N
      exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) this) _
    _ = _ := by unfold stepCost constant radius; ring

def unordered (A : Finset ℕ) (s : ℕ) := (reps A s).filter fun p => p.1 ≤ p.2
def Family (g N : ℕ) := (range N).powerset.filter fun A =>
  ∀ s, (unordered A s).card ≤ g

lemma ordered_of_unordered (A : Finset ℕ) (n : ℕ) :
    (reps A n).card ≤ 2 * (unordered A n).card := by
  have h : reps A n ⊆ unordered A n ∪ (unordered A n).image Prod.swap := by
    intro p hp
    rcases le_total p.1 p.2 with hu|hu
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hu⟩)
    have hh : p.swap ∈ reps A n := by
      obtain ⟨⟨a,b⟩,he⟩ := mem_reps.mp hp
      exact mem_reps.mpr ⟨⟨b,a⟩,(add_comm _ _).trans he⟩
    exact mem_union_right _ (mem_image.mpr ⟨p.swap,mem_filter.mpr ⟨hh,hu⟩,Prod.swap_swap _⟩)
  rw [two_mul]
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem counting (g N : ℕ) :
    ((Family g N).card:ℝ) ≤ exp (constant (2*g) * √(N:ℝ)) := by
  apply le_trans _ (ordered_count (2*g) N)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro A hA
  obtain ⟨ha,h⟩ := mem_filter.mp hA
  exact mem_filter.mpr ⟨ha,fun n => Nat.lt_succ_of_le ((ordered_of_unordered A n).trans
    (Nat.mul_le_mul_left 2 (h n)))⟩

end

/-! # 15. The elementary lower bound, using the alphabet from note 018 -/

section

variable {a b : ℕ}
def hi (m t a : ℕ) := (a+t)/m
def lo (m t a : ℕ) := (a+t)%m
lemma unpack (hx : x < m) (y : ℕ) :
    hi m 0 (x+m*y) = y ∧ lo m 0 (x+m*y) = x := by
  have hm : 0 < m := by omega
  simp only [lo,hi,add_zero,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt hx,zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,and_self]
def symbol (p x : ℕ) : ℕ := x^2 % p + 2*p*x
def alphabet (p : ℕ) := (range p).image (symbol p)

lemma symbol_coords {p x : ℕ} (hp : 0 < p) :
    hi (2*p) 0 (symbol p x) = x := by
  exact (unpack (show x^2%p < 2*p by have := Nat.mod_lt (x^2) hp; omega) _).1

lemma symbol_lt {p x : ℕ} (hp : 0 < p) (hx : x < p) :
    symbol p x < 2*p^2 := by
  apply lt_of_lt_of_le (b := 2*p*(x+1))
  · unfold symbol
    rw [Nat.mul_succ]
    have := Nat.mod_lt (x^2) hp
    omega
  · rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_left _ hx

lemma alphabet_size {p : ℕ} (hp : 0 < p) : (alphabet p).card = p := by
  unfold alphabet
  rw [card_image_of_injective,card_range]
  intro a b h
  rw [← symbol_coords (x := a) hp,← symbol_coords (x := b) hp]
  exact congrArg _ h

lemma field_step {p : ℕ} [Fact p.Prime] (hp : 2 < p) (x y z w : ZMod p)
    (hs : x+y=z+w) (ht : x^2+y^2=z^2+w^2) : z=x ∨ z=y := by
  have h2 : (2:ZMod p) ≠ 0 := by
    have h : (2:ℕ) % p ≠ 0 % p := by rw [Nat.mod_eq_of_lt hp, Nat.zero_mod]; decide
    simpa using mt (ZMod.natCast_eq_natCast_iff' 2 0 p).mp h
  have h : 2*((z-x)*(z-y))=0 := by
    rw [show 2*((z-x)*(z-y)) = (x+y-(z+w))*(x+y-z+w) - (x^2+y^2-(z^2+w^2)) by ring]
    rw [hs,ht,sub_self,sub_self,zero_mul,sub_zero]
  simpa only [sub_eq_zero] using mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2)

lemma alphabet_exchange {p : ℕ} [Fact p.Prime] (hp : 2 < p) {c d : ℕ}
    (ha : a ∈ alphabet p) (hb : b ∈ alphabet p) (hc : c ∈ alphabet p) (hd : d ∈ alphabet p)
    (h : a+b=c+d) : c=a ∨ c=b := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  obtain ⟨w,_,rfl⟩ := mem_image.mp hd
  have h0 : 0 < p := by omega
  have e (u v : ℕ) : hi (2*p) 0 (symbol p u + symbol p v) = u+v ∧
      lo (2*p) 0 (symbol p u + symbol p v) = u^2%p+v^2%p := by
    rw [show symbol p u + symbol p v = (u^2%p+v^2%p)+2*p*(u+v) by unfold symbol; ring]
    apply unpack
    have := Nat.mod_lt (u^2) h0
    have := Nat.mod_lt (v^2) h0
    omega
  have h1 := e x y
  rw [h] at h1
  have hs := h1.1.symm.trans (e z w).1
  have ht := congrArg (fun r : ℕ => (r:ZMod p)) (h1.2.symm.trans (e z w).2)
  simp only [Nat.cast_add,ZMod.natCast_mod,Nat.cast_pow] at ht
  have he := field_step hp x y z w (by rw [← Nat.cast_add,← Nat.cast_add,hs]) ht
  simp only [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (mem_range.mp hx),
    Nat.mod_eq_of_lt (mem_range.mp hy),Nat.mod_eq_of_lt (mem_range.mp hz)] at he
  exact he.imp (congrArg _) (congrArg _)

lemma alphabet_sub {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (ha : A ⊆ alphabet p) (n : ℕ) : (unordered A n).card ≤ 1 := by
  rw [card_le_one]
  rintro ⟨a,b⟩ h ⟨c,d⟩ h'
  obtain ⟨hr,h1⟩ := mem_filter.mp h
  obtain ⟨hr',h2⟩ := mem_filter.mp h'
  obtain ⟨⟨ha1,hb1⟩,he⟩ := mem_reps.mp hr
  obtain ⟨⟨hc1,hd1⟩,he'⟩ := mem_reps.mp hr'
  have hh := alphabet_exchange hp (ha ha1) (ha hb1) (ha hc1) (ha hd1) (he.trans he'.symm)
  simp only [Prod.mk.injEq]
  omega

theorem lower (hg : 1 ≤ g) (hn : 32 ≤ n) :
    ∃ p : ℕ, n ≤ 8*p^2 ∧ 2^p ≤ (Family g n).card := by
  let t := Nat.sqrt (n/2)
  have h1 : t^2 ≤ n/2 := Nat.sqrt_le' _
  have h2 : n/2 < (t+1)^2 := Nat.lt_succ_sqrt' _
  have ht : 4 ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_left (show t+1 ≤ 4 by omega) 2
    omega
  obtain ⟨p,hp,hu,hv⟩ := Nat.exists_prime_lt_and_le_two_mul (t/2) (by omega)
  have : Fact p.Prime := ⟨hp⟩

  have hp' : t+1 ≤ 2*p := by omega
  have h3 := Nat.pow_le_pow_left hp' 2
  rw [Nat.mul_pow] at h3
  have hl : p ≤ t := by omega
  have he : (alphabet p).powerset ⊆ Family g n := by
    intro A hA
    have hsub := mem_powerset.mp hA
    refine mem_filter.mpr ⟨mem_powerset.mpr (hsub.trans ?_),fun s =>
      (alphabet_sub (by omega) hsub s).trans hg⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr ((symbol_lt hp.pos (mem_range.mp hx)).trans_le
      (by have hh := Nat.pow_le_pow_left hl 2; omega))
  refine ⟨p,by omega,?_⟩
  simpa [card_powerset,alphabet_size hp.pos] using card_le_card he

open Real

theorem green_count (g : ℕ) (hg : 1 ≤ g) (n : ℕ) (hn : 32 ≤ n) :
    exp ((log 2/3)*√(n:ℝ)) ≤ ((Family g n).card:ℝ) ∧
      ((Family g n).card:ℝ) ≤ exp (constant (2*g)*√(n:ℝ)) := by
  refine ⟨?_,counting g n⟩
  obtain ⟨p,hp,h⟩ := lower hg hn
  have hs : √(n:ℝ) ≤ 3*p := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by have h' : (n:ℝ) ≤ 8*(p:ℝ)^2 := by exact_mod_cast hp
                            nlinarith⟩
  apply le_trans _ (Nat.cast_le.mpr h)
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.exp_log (by norm_num : (0:ℝ)<2),← exp_nat_mul]
  simp only [Real.log_exp]
  rw [exp_le_exp]
  nlinarith [Real.log_pos (by norm_num : (1:ℝ)<2)]

end

/-! # 16. The combined counting theorem -/

section

theorem fixed_cap :
    ∀ g : ℕ, 1 ≤ g → ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 32 ≤ N →
      Real.exp ((Real.log 2 / 3) * Real.sqrt N) ≤ ((Family g N).card:ℝ) ∧
      ((Family g N).card:ℝ) ≤ Real.exp (D * Real.sqrt N) := by
  intro g hg
  refine ⟨constant (2*g),?_,fun n hn => green_count g hg n hn⟩
  have := fee_pos (2*g)
  unfold constant ratio
  positivity

end

end SumCodes
end

/-! # Dependency reports -/
#print axioms SumCodes.mass
#print axioms SumCodes.mark
#print axioms SumCodes.split
#print axioms SumCodes.whole
#print axioms SumCodes.force_one
#print axioms SumCodes.force
#print axioms SumCodes.mark_mul
#print axioms SumCodes.loss
#print axioms SumCodes.mark_pos
#print axioms SumCodes.mass_le
#print axioms SumCodes.loss_bounds
#print axioms SumCodes.measure_shift
#print axioms SumCodes.first_loss
#print axioms SumCodes.overlap_mass
#print axioms SumCodes.weighted_bound
#print axioms SumCodes.charge_one
#print axioms SumCodes.charge
#print axioms SumCodes.Pair
#print axioms SumCodes.reps
#print axioms SumCodes.Limited
#print axioms SumCodes.Valid
#print axioms SumCodes.mem_reps
#print axioms SumCodes.restrict_reps
#print axioms SumCodes.Limited.sub
#print axioms SumCodes.totals
#print axioms SumCodes.totals_bound
#print axioms SumCodes.sum_mem
#print axioms SumCodes.ends
#print axioms SumCodes.end_card
#print axioms SumCodes.ends_in
#print axioms SumCodes.hit_count
#print axioms SumCodes.Row
#print axioms SumCodes.Box
#print axioms SumCodes.support
#print axioms SumCodes.rows
#print axioms SumCodes.Block
#print axioms SumCodes.blocks
#print axioms SumCodes.block_valid
#print axioms SumCodes.cost
#print axioms SumCodes.pair_cost
#print axioms SumCodes.fixed_cost
#print axioms SumCodes.many_cost
#print axioms SumCodes.chargeCost
#print axioms SumCodes.row_cost
#print axioms SumCodes.box_cost
#print axioms SumCodes.price
#print axioms SumCodes.price_pos
#print axioms SumCodes.exceptional
#print axioms SumCodes.low_cost
#print axioms SumCodes.scale_box
#print axioms SumCodes.height
#print axioms SumCodes.rate
#print axioms SumCodes.box_estimate
#print axioms SumCodes.Ticket
#print axioms SumCodes.deck
#print axioms SumCodes.shadow
#print axioms SumCodes.weight
#print axioms SumCodes.total_weight
#print axioms SumCodes.factor
#print axioms SumCodes.factor_pos
#print axioms SumCodes.hit_total
#print axioms SumCodes.incident
#print axioms SumCodes.width
#print axioms SumCodes.links
#print axioms SumCodes.total_pairs
#print axioms SumCodes.width_bound
#print axioms SumCodes.small_card
#print axioms SumCodes.toll
#print axioms SumCodes.fee
#print axioms SumCodes.toll_pos
#print axioms SumCodes.fee_pos
#print axioms SumCodes.pool
#print axioms SumCodes.pool_bound
#print axioms SumCodes.accept
#print axioms SumCodes.accept_nn
#print axioms SumCodes.accept_down
#print axioms SumCodes.accept_mass
#print axioms SumCodes.accept_diff
#print axioms SumCodes.mass_exp
#print axioms SumCodes.scan
#print axioms SumCodes.seed
#print axioms SumCodes.encoding
#print axioms SumCodes.seeds
#print axioms SumCodes.count_seeds
#print axioms SumCodes.count_step
#print axioms SumCodes.ratio
#print axioms SumCodes.radius
#print axioms SumCodes.stepCost
#print axioms SumCodes.bank
#print axioms SumCodes.rad_nn
#print axioms SumCodes.ratio_ge
#print axioms SumCodes.step_nn
#print axioms SumCodes.volume
#print axioms SumCodes.scale
#print axioms SumCodes.scale_eq
#print axioms SumCodes.scale_large
#print axioms SumCodes.activity
#print axioms SumCodes.logprice
#print axioms SumCodes.activity_id
#print axioms SumCodes.activity_lb
#print axioms SumCodes.step_price
#print axioms SumCodes.layered
#print axioms SumCodes.constant
#print axioms SumCodes.ordered_count
#print axioms SumCodes.unordered
#print axioms SumCodes.Family
#print axioms SumCodes.ordered_of_unordered
#print axioms SumCodes.counting
#print axioms SumCodes.hi
#print axioms SumCodes.lo
#print axioms SumCodes.unpack
#print axioms SumCodes.symbol
#print axioms SumCodes.alphabet
#print axioms SumCodes.symbol_coords
#print axioms SumCodes.symbol_lt
#print axioms SumCodes.alphabet_size
#print axioms SumCodes.field_step
#print axioms SumCodes.alphabet_exchange
#print axioms SumCodes.alphabet_sub
#print axioms SumCodes.lower
#print axioms SumCodes.green_count
#print axioms SumCodes.fixed_cap
