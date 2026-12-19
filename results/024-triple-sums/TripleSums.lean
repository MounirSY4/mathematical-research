/-
Triple-sum relations in dense sets with bounded representations
Mounir Sy, 19 December 2026. Mounir Sy directed this work with OpenAI Codex.
Lean 4.33.0, Mathlib v4.33.0. Apache-2.0.

Structural results in the setting of Green, Problem 34.
See determination, green_structure, models_bound, libraries, pair_free
and many_models. The final construction uses the Sidon alphabet of
Erdős and Turán from note 022.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Finset.Prod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Triple
open Finset Module
open scoped Classical RealInnerProductSpace
set_option maxHeartbeats 850000

/-! ## A dimension estimate and selection of coordinates -/

section
theorem budget {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : ι → E →ₗ[ℝ] ℝ) (M : ℕ) (hn : ∀ x, ∑ i, (v i x)^2 = ‖x‖^2)
    (hc : ∀ i x, (M:ℝ)*(v i x)^2 ≤ 9 * ‖x‖^2) :
    M * finrank ℝ E ≤ 9 * Fintype.card ι := by
  let b := stdOrthonormalBasis ℝ E
  have hr (i : ι) : (M:ℝ) * (∑ j, (v i (b j))^2) ≤ 9 := by
    let u : EuclideanSpace ℝ (Fin (finrank ℝ E)) := WithLp.toLp 2 (fun j => v i (b j))
    let x := b.repr.symm u
    have hval : v i x = ∑ j, (v i (b j))^2 := by
      unfold x
      rw [← b.sum_repr_symm u, map_sum]
      exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, sq]
    have he : ‖x‖^2 = ∑ j, (v i (b j))^2 := by
      unfold x
      rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
      exact sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
    have h := hc i x
    rw [hval, ← he, sq (‖x‖^2), ← mul_assoc] at h
    rw [← he]
    rcases (sq_nonneg ‖x‖).eq_or_lt with h0|h0
    · rw [← h0, mul_zero]; norm_num
    exact le_of_mul_le_mul_right h h0
  have ht := sum_le_sum (s := (univ : Finset ι)) (fun i _ => hr i)
  rw [← mul_sum, sum_comm] at ht
  have hs (j : Fin (finrank ℝ E)) : ∑ i, (v i (b j))^2 = 1 := by
    rw [hn,b.orthonormal.norm_eq_one]; norm_num
  simp only [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at ht
  rw [mul_comm (Fintype.card ι : ℝ)] at ht
  exact_mod_cast ht

theorem probes {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Finset ℕ) (v : ℕ → E →ₗ[ℝ] ℝ)
    (P : Submodule ℝ E) :
    ∃ T ⊆ A, T.card ≤ finrank ℝ P ∧
      ∀ f ∈ P, (∀ a ∈ T, v a f = 0) → ∀ a ∈ A, v a f = 0 := by
  by_cases h : ∀ f ∈ P, ∀ a ∈ A, v a f = 0
  · exact ⟨∅,empty_subset _,by simp,fun f hf _ => h f hf⟩
  push Not at h
  obtain ⟨f,hf,a,ha,hx⟩ := h
  let Q := P ⊓ LinearMap.ker (v a)
  have lt : Q < P := by
    refine lt_of_le_not_ge inf_le_left (fun hle => hx ?_)
    exact (LinearMap.mem_ker.mp (hle hf).2)
  have hr := Submodule.finrank_lt_finrank_of_lt lt
  obtain ⟨T,ht,hsize,hs⟩ := probes A v Q
  refine ⟨insert a T,insert_subset ha ht,?_,?_⟩
  · exact (card_insert_le ..).trans (by omega)
  intro g hg he
  exact hs g ⟨hg, LinearMap.mem_ker.mpr (he a (mem_insert_self ..))⟩
    fun x hx => he x (mem_insert_of_mem hx)
termination_by finrank ℝ P
decreasing_by exact hr
end

/-! ## Functions on triple sums -/

section
def two (A : Finset ℕ) := (A ×ˢ A).image fun p => p.1+p.2
def three (A : Finset ℕ) := (A ×ˢ two A).image fun p => p.1+p.2

variable {A : Finset ℕ} {x y z b : ℕ}

lemma pair_mem (hy : y ∈ A) (hz : z ∈ A) : y+z ∈ two A :=
  mem_image.mpr ⟨(y,z),mem_product.mpr ⟨hy,hz⟩,rfl⟩

lemma pair_rep (hb : b ∈ two A) : ∃ y ∈ A, ∃ z ∈ A, b=y+z := by
  obtain ⟨⟨y,z⟩,hyz,he⟩ := mem_image.mp hb
  exact ⟨y,(mem_product.mp hyz).1,z,(mem_product.mp hyz).2,he.symm⟩

lemma plus_mem (hx : x ∈ A) (hb : b ∈ two A) : x+b ∈ three A :=
  mem_image.mpr ⟨(x,b),mem_product.mpr ⟨hx,hb⟩,rfl⟩

lemma third (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) : x+y+z ∈ three A := by
  rw [add_assoc]
  exact plus_mem hx (pair_mem hy hz)

lemma rep {s : ℕ} (hs : s ∈ three A) : ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, s=x+y+z := by
  obtain ⟨⟨x,b⟩,hb,rfl⟩ := mem_image.mp hs
  obtain ⟨hx,hb⟩ := mem_product.mp hb
  obtain ⟨y,hy,z,hz,rfl⟩ := pair_rep hb
  exact ⟨x,hx,y,hy,z,hz,(add_assoc x y z).symm⟩

abbrev Space (A : Finset ℕ) := EuclideanSpace ℝ (three A)

def readAt (A : Finset ℕ) (s : ℕ) : Space A →ₗ[ℝ] ℝ where
  toFun F := if h : s ∈ three A then F ⟨s,h⟩ else 0
  map_add' F G := by split <;> simp
  map_smul' r F := by split <;> simp

lemma readAt_eq {s : ℕ} (hs : s ∈ three A) (F : Space A) :
    readAt A s F = F ⟨s,hs⟩ := by simp [readAt,hs]

def space (A : Finset ℕ) : Submodule ℝ (Space A) where
  carrier := {F | ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, 3 * readAt A (a+b+c) F =
    readAt A (a+a+a) F + readAt A (b+b+b) F + readAt A (c+c+c) F}
  zero_mem' := by simp
  add_mem' := by
    intro F G hf hg a ha b hb c hc
    simp only [map_add]
    linarith only [hf a ha b hb c hc, hg a ha b hb c hc]
  smul_mem' := by
    intro r F hf a ha b hb c hc
    simp only [map_smul,smul_eq_mul]
    linarith only [congrArg (fun x : ℝ => r*x) (hf a ha b hb c hc)]

def total (A : Finset ℕ) (x : ℕ) : Space A →ₗ[ℝ] ℝ :=
  ∑ b ∈ two A, readAt A (x+b)

def offset (A : Finset ℕ) (x : ℕ) : (space A) →ₗ[ℝ] ℝ :=
  (3 • total A x - (two A).card • readAt A (x+x+x)).comp (space A).subtype

lemma total_eq (F : Space A) (x : ℕ) :
    total A x F = ∑ b ∈ two A, readAt A (x+b) F := by
  simp [total,LinearMap.sum_apply]

lemma balance {a : ℕ} (ha : a ∈ A) (hx : x ∈ A) (F : space A)
    (hf : offset A a F = 0) :
    3 * total A x F = ((two A).card:ℝ) * readAt A (x+x+x) F := by
  simp only [offset, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at hf
  rw [total_eq] at hf ⊢
  have h : ∑ b ∈ two A, (3 * readAt A (x+b) F - readAt A (x+x+x) F) =
      ∑ b ∈ two A, (3 * readAt A (a+b) F - readAt A (a+a+a) F) := by
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨y,hy,z,hz,rfl⟩ := pair_rep hb
    rw [← add_assoc, ← add_assoc a y z]
    linarith only [F.property x hx y hy z hz, F.property a ha y hy z hz]
  simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  linarith
end

/-! ## Bounding the dimension after one linear constraint -/

section
variable {A : Finset ℕ} {a x : ℕ}

lemma square_sum (F : Space A) :
    ∑ s ∈ three A, (readAt A s F)^2 = ‖F‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun s _ => by rw [readAt_eq s.property, Real.norm_eq_abs,sq_abs]

lemma slice (hx : x ∈ A) (F : Space A) :
    (total A x F)^2 ≤ ((two A).card:ℝ)*‖F‖^2 := by
  have hh : (two A).image (fun b => x+b) ⊆ three A := by
    intro s hs
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    exact plus_mem hx hb
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun s => (readAt A s F)^2) hh
    (fun _ _ _ => sq_nonneg _)
  rw [sum_image (by intro i _ j _ h; exact Nat.add_left_cancel h), square_sum] at ht
  have hc := sum_mul_sq_le_sq_mul_sq (two A) (fun _ => (1:ℝ)) (fun b => readAt A (x+b) F)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  rw [total_eq]
  exact hc.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))

lemma diagonal (ha : a ∈ A) (hx : x ∈ A) (F : space A) (hf : offset A a F = 0) :
    ((two A).card:ℝ)*(readAt A (x+x+x) F)^2 ≤ 9*‖(F:Space A)‖^2 := by
  have hm : 0 < ((two A).card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨a+a,pair_mem ha ha⟩
  have h := congrArg (fun z : ℝ => z^2) (balance ha hx F hf)
  apply le_of_mul_le_mul_left _ hm
  linarith only [h, slice hx (F:Space A)]

lemma pointwise (ha : a ∈ A) (s : three A) (F : space A) (hf : offset A a F = 0) :
    ((two A).card:ℝ)*((F:Space A) s)^2 ≤ 9*‖(F:Space A)‖^2 := by
  rw [← readAt_eq s.property]
  obtain ⟨x,hx,y,hy,z,hz,hs⟩ := rep s.property
  rw [hs]
  have h3 (u v w d m : ℝ) (hm : 0 ≤ m) (he : 3*d=u+v+w) :
      3*(m*d^2) ≤ m*u^2 + m*v^2 + m*w^2 := by
    have hd : 3*d^2 ≤ u^2+v^2+w^2 := by
      nlinarith only [sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (v-w),
        congrArg (fun x : ℝ => x^2) he]
    linarith only [mul_le_mul_of_nonneg_left hd hm]
  linarith only [h3 _ _ _ _ _ (Nat.cast_nonneg (α:=ℝ) (two A).card)
    (F.property x hx y hy z hz),diagonal ha hx F hf,diagonal ha hy F hf,diagonal ha hz F hf]

set_option maxHeartbeats 3800000 in
theorem dimension (ha : a ∈ A) :
    (two A).card * finrank ℝ (space A) ≤ (two A).card + 9*(three A).card := by
  let L := offset A a
  let v (s : three A) : (LinearMap.ker L) →ₗ[ℝ] ℝ :=
    ((readAt A s).comp (space A).subtype).comp (LinearMap.ker L).subtype
  have hn (F : LinearMap.ker L) : ∑ s, (v s F)^2 = ‖F‖^2 := by
    have he := square_sum (A:=A) (F.val.val)
    rw [← Finset.sum_attach] at he
    exact he
  have hc (s : three A) (F : LinearMap.ker L) :
      ((two A).card:ℝ)*(v s F)^2 ≤ 9*‖F‖^2 := by
    change ((two A).card:ℝ)*(readAt A s F.val.val)^2 ≤ 9*‖F‖^2
    rw [readAt_eq s.property]
    exact pointwise ha s F.val (LinearMap.mem_ker.mp F.property)
  have hb := budget (ι := ↥(three A)) (E := ↥(LinearMap.ker L)) v (two A).card hn hc
  rw [Fintype.card_coe] at hb
  have hl : finrank ℝ L.range ≤ 1 := by simpa using L.range.finrank_le
  rw [← L.finrank_range_add_finrank_ker, Nat.mul_add]
  exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left (two A).card hl) hb
end

/-! ## Triple-sum maps and the representation cap -/

section
variable {A : Finset ℕ} {f g : ℕ → ℝ}

def Respects (A : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    a+b+c=x+y+z → f a + f b + f c = f x + f y + f z

def Determines (A T : Finset ℕ) : Prop :=
  ∀ f g : ℕ → ℝ, Respects A f → Respects A g →
    (∀ a ∈ T, f a = g a) → ∀ a ∈ A, f a = g a

lemma subtract (hf : Respects A f) (hg : Respects A g) : Respects A (f-g) := by
  intro a ha b hb c hc x hx y hy z hz he
  simp only [Pi.sub_apply]
  linarith only [hf a ha b hb c hc x hx y hy z hz he,hg a ha b hb c hc x hx y hy z hz he]

lemma realize (hf : Respects A f) :
    ∃ F ∈ space A, ∀ x ∈ A, readAt A (x+x+x) F = 3*f x := by
  have h (s : three A) := rep s.property
  choose x hx y hy z hz hs using h
  let F : Space A := WithLp.toLp 2 (fun s : three A => f (x s) + f (y s) + f (z s))
  have he (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) (c : ℕ) (hc : c ∈ A) :
      readAt A (a+b+c) F = f a + f b + f c := by
    let s : three A := ⟨a+b+c,third ha hb hc⟩
    rw [readAt_eq (third ha hb hc)]
    exact (hf a ha b hb c hc (x s) (hx s) (y s) (hy s) (z s) (hz s) (hs s)).symm
  have hd (a : ℕ) (ha : a ∈ A) : readAt A (a+a+a) F = 3*f a := by
    rw [he a ha a ha a ha]; ring
  refine ⟨F,?_,hd⟩
  intro a ha b hb c hc
  rw [he a ha b hb c hc,hd a ha,hd b hb,hd c hc]
  ring

def Capped (A : Finset ℕ) (g : ℕ) : Prop :=
  ∀ n, ((A ×ˢ A).filter fun p => p.1+p.2=n ∧ p.1 ≤ p.2).card ≤ g

lemma pair_size {g : ℕ} (hc : Capped A g) : A.card^2 ≤ (two A).card * (2*g) := by
  have hm : Set.MapsTo (fun p : ℕ × ℕ => p.1+p.2) ↑(A ×ˢ A) ↑(two A) := by
    exact fun _ h => mem_image_of_mem _ h
  rw [sq, ← card_product, card_eq_sum_card_fiberwise hm]
  apply sum_le_card_nsmul
  intro n _
  let P := (A ×ˢ A).filter fun p => p.1+p.2=n ∧ p.1 ≤ p.2
  have h : ((A ×ˢ A).filter fun p => p.1+p.2=n) ⊆ P ∪ P.image Prod.swap := by
    intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    rcases le_total p.1 p.2 with hl|hl
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,he,hl⟩)
    obtain ⟨⟨hx,hy⟩,hs⟩ := And.intro (mem_product.mp hm) he
    exact mem_union_right _ (mem_image.mpr ⟨p.swap,mem_filter.mpr
      ⟨mem_product.mpr ⟨hy,hx⟩,(add_comm _ _).trans hs,hl⟩,Prod.swap_swap p⟩)
  rw [two_mul]
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add (hc n) (card_image_le.trans (hc n))))
end

/-! ## Determination by a bounded number of values -/

section
variable {A : Finset ℕ} {g N D : ℕ}

theorem determination (A : Finset ℕ) :
    ∃ T ⊆ A, (two A).card * T.card ≤ (two A).card + 9*(three A).card ∧ Determines A T := by
  rcases A.eq_empty_or_nonempty with hA|⟨a,ha⟩
  · subst A
    exact ⟨∅,Subset.rfl,by simp,fun _ _ _ _ _ x hx => (notMem_empty x hx).elim⟩
  obtain ⟨T,ht,hs,hh⟩ := probes A (fun x => readAt A (x+x+x)) (space A)
  refine ⟨T,ht,(Nat.mul_le_mul_left _ hs).trans (dimension ha),?_⟩
  intro f g hf hg he x hx
  obtain ⟨F,hF,h⟩ := realize (subtract hf hg)
  have hz (y : ℕ) (hy : y ∈ T) : readAt A (y+y+y) F = 0 := by
    rw [h y (ht hy),Pi.sub_apply,he y hy,sub_self,mul_zero]
  have h0 : readAt A (x+x+x) F = 0 := hh F hF hz x hx
  rw [h x hx,Pi.sub_apply] at h0
  linarith

lemma short_range (hA : A ⊆ range N) : (three A).card ≤ 3*N := by
  have h : three A ⊆ range (3*N) := by
    intro s hs
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := rep hs
    exact mem_range.mpr (by have := mem_range.mp (hA hx)
                            have h2 := mem_range.mp (hA hy)
                            have h3 := mem_range.mp (hA hz)
                            omega)
  exact (card_le_card h).trans (by rw [card_range])

theorem green_structure (hA : A ⊆ range N) (hc : Capped A g) (hd : N ≤ D*A.card^2) :
    ∃ T ⊆ A, T.card ≤ 1+54*g*D ∧ Determines A T := by
  obtain ⟨T,ht,hs,hh⟩ := determination A
  refine ⟨T,ht,?_,hh⟩
  rcases A.eq_empty_or_nonempty with he|⟨a,ha⟩
  · subst A
    rw [subset_empty.mp ht]
    simp
  have hm := card_pos.mpr (show (two A).Nonempty from ⟨a+a,pair_mem ha ha⟩)
  have h3 := short_range hA
  have h4 := hd.trans (Nat.mul_le_mul_left D (pair_size hc))
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    _ ≤ (two A).card + 9*(three A).card := hs
    _ ≤ (two A).card + 9*(3*(D*((two A).card*(2*g)))) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 9 (h3.trans (Nat.mul_le_mul_left 3 h4))) _
    _ = _ := by ring
end

/-! ## Images and covering families -/

section
variable {A : Finset ℕ} {g N D : ℕ}

def Model (A B : Finset ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Respects A (fun x => (f x:ℝ)) ∧ A.image f = B

def models (A : Finset ℕ) (N : ℕ) :=
  (range N).powerset.filter fun B => Model A B

theorem models_bound (hn : 0 < N) (hA : A ⊆ range N) (hc : Capped A g)
    (hd : N ≤ D*A.card^2) : (models A N).card ≤ N^(1+54*g*D) := by
  obtain ⟨T,hT,hs,he⟩ := green_structure hA hc hd
  have h (B : models A N) : ∃ f : ℕ → ℕ, Respects A (fun x => (f x:ℝ)) ∧
      A.image f = B.val ∧ ∀ a ∈ A, f a < N := by
    obtain ⟨hb,f,hf,hg⟩ := mem_filter.mp B.property
    refine ⟨f,hf,hg,fun a ha => mem_range.mp (mem_powerset.mp hb ?_)⟩
    rw [← hg]
    exact mem_image_of_mem f ha
  choose f hf hg hb using h
  let code : (models A N) → (↥T → Fin N) :=
    fun B t => ⟨f B t, hb B t (hT t.property)⟩
  have hinj : Function.Injective code := by
    intro B C hbc
    have hh (x : ℕ) (hx : x ∈ T) : (f B x:ℝ) = (f C x:ℝ) := by
      have h1 : f B x = f C x := congrArg Fin.val (congrFun hbc ⟨x,hx⟩)
      rw [h1]
    apply Subtype.ext
    rw [← hg B, ← hg C]
    exact image_congr (fun x hx => Nat.cast_injective (R:=ℝ) (he _ _ (hf B) (hf C) hh x hx))
  have hu := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_coe, Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hu
  exact hu.trans (Nat.pow_le_pow_right hn hs)

def Dense (N D g : ℕ) (A : Finset ℕ) :=
  A ⊆ range N ∧ Capped A g ∧ N ≤ D*A.card^2

def Library (N D g : ℕ) (L : Finset (Finset ℕ)) :=
  (∀ A ∈ L, Dense N D g A) ∧
  ∀ B, Dense N D g B → ∃ A ∈ L, Model A B

theorem cover_size {L : Finset (Finset ℕ)} (hn : 0 < N) (hl : Library N D g L)
    {S : Finset (Finset ℕ)} (hs : ∀ B ∈ S, Dense N D g B) :
    S.card ≤ L.card*N^(1+54*g*D) := by
  have h : S ⊆ L.biUnion (fun A => models A N) := by
    intro B hb
    obtain ⟨A,ha,hm⟩ := hl.2 B (hs B hb)
    exact mem_biUnion.mpr ⟨A,ha,mem_filter.mpr ⟨mem_powerset.mpr (hs B hb).1,hm⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  apply sum_le_card_nsmul
  intro A ha
  obtain ⟨hu,hc,hd⟩ := hl.1 A ha
  exact models_bound hn hu hc hd

theorem libraries {L : Finset (Finset ℕ)} (hn : 0 < N) (hl : Library N D g L)
    (hA : A ⊆ range N) (hc : Capped A g) {m : ℕ} (hm : m ≤ A.card)
    (hd : N ≤ D*(A.card-m)^2) :
    2^m ≤ L.card*N^(1+54*g*D) := by
  obtain ⟨X,hx,hsize⟩ := exists_subset_card_eq hm
  let S := X.powerset.image (fun Y => A \ Y)
  have hs : S.card = 2^m := by
    unfold S
    rw [card_image_of_injOn,card_powerset,hsize]
    intro Y hy Z hz he
    have hy' := (mem_powerset.mp hy).trans hx
    have hz' := (mem_powerset.mp hz).trans hx
    change A \ Y = A \ Z at he
    exact (Finset.sdiff_sdiff_eq_self hy').symm.trans ((congrArg (fun W => A \ W) he).trans
      (Finset.sdiff_sdiff_eq_self hz'))
  rw [← hs]
  apply cover_size hn hl
  intro B hb
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
  have hy' := mem_powerset.mp hy
  have hle : Y.card ≤ m := hsize ▸ card_le_card hy'
  refine ⟨sdiff_subset.trans hA,fun n => ?_,?_⟩
  · refine (card_le_card ?_).trans (hc n)
    exact filter_subset_filter _ (product_subset_product sdiff_subset sdiff_subset)
  · rw [card_sdiff_of_subset (hy'.trans hx)]
    exact hd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le_sub_left hle _) 2))
end

/-! ## The Erdős–Turán construction from note 022 -/

section
variable {m x : ℕ}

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

lemma sidon_alphabet {p : ℕ} [Fact p.Prime] (hp : 2 < p) : Capped (alphabet p) 1 := by
  intro n
  rw [card_le_one]
  rintro ⟨a,b⟩ h ⟨c,d⟩ h'
  obtain ⟨hab,he,h1⟩ := mem_filter.mp h
  obtain ⟨hcd,hf,h2⟩ := mem_filter.mp h'
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  have hh := alphabet_exchange hp ha hb hc hd (he.trans hf.symm)
  simp only [Prod.mk.injEq]
  omega
end

/-! ## Pairs and triples in the Sidon case -/

section
def PairRespects (A : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → f a+f b=f c+f d

theorem pair_free {A : Finset ℕ} (hc : Capped A 1) (f : ℕ → ℝ) : PairRespects A f := by
  have hs (n a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (he : a+b=n) :
      (min a b,max a b) ∈ ((A ×ˢ A).filter fun p => p.1+p.2=n ∧ p.1 ≤ p.2) ∧
      f a+f b=f (min a b)+f (max a b) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h]
      exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,he,h⟩,rfl⟩
    · rw [min_eq_right h,max_eq_left h]
      exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,(add_comm _ _).trans he,h⟩,add_comm ..⟩
  intro a ha b hb c hc' d hd he
  obtain ⟨hu,h1⟩ := hs (c+d) a b ha hb he
  obtain ⟨hv,h2⟩ := hs (c+d) c d hc' hd rfl
  obtain ⟨h3,h4⟩ := Prod.mk.inj (card_le_one.mp (hc (c+d)) _ hu _ hv)
  rw [h1,h2,h3,h4]

set_option exponentiation.threshold 512 in
theorem many_models (p : ℕ) (hp : Nat.Prime p) (ho : 2 < p)
    (L : Finset (Finset ℕ)) (hl : Library (2*p^2) 8 1 L) :
    2^(p/2) ≤ L.card * (2*p^2)^433 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ha : alphabet p ⊆ range (2*p^2) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (symbol_lt hp.pos (mem_range.mp hx))
  have hm : p/2 ≤ (alphabet p).card := by rw [alphabet_size hp.pos]; omega
  have hd : 2*p^2 ≤ 8*((alphabet p).card-p/2)^2 := by
    rw [alphabet_size hp.pos]
    have h := Nat.pow_le_pow_left (show p ≤ 2*(p-p/2) by omega) 2
    rw [Nat.mul_pow] at h
    omega
  simpa only [show 1+54*1*8 = 433 by rfl] using libraries (by positivity) hl ha (sidon_alphabet ho) hm hd
end

end Triple
end

/-! # Dependency reports -/
#print axioms Triple.budget
#print axioms Triple.probes
#print axioms Triple.two
#print axioms Triple.three
#print axioms Triple.pair_mem
#print axioms Triple.pair_rep
#print axioms Triple.plus_mem
#print axioms Triple.third
#print axioms Triple.rep
#print axioms Triple.Space
#print axioms Triple.readAt
#print axioms Triple.readAt_eq
#print axioms Triple.space
#print axioms Triple.total
#print axioms Triple.offset
#print axioms Triple.total_eq
#print axioms Triple.balance
#print axioms Triple.square_sum
#print axioms Triple.slice
#print axioms Triple.diagonal
#print axioms Triple.pointwise
#print axioms Triple.dimension
#print axioms Triple.Respects
#print axioms Triple.Determines
#print axioms Triple.subtract
#print axioms Triple.realize
#print axioms Triple.Capped
#print axioms Triple.pair_size
#print axioms Triple.determination
#print axioms Triple.short_range
#print axioms Triple.green_structure
#print axioms Triple.Model
#print axioms Triple.models
#print axioms Triple.models_bound
#print axioms Triple.Dense
#print axioms Triple.Library
#print axioms Triple.cover_size
#print axioms Triple.libraries
#print axioms Triple.hi
#print axioms Triple.lo
#print axioms Triple.unpack
#print axioms Triple.symbol
#print axioms Triple.alphabet
#print axioms Triple.symbol_coords
#print axioms Triple.symbol_lt
#print axioms Triple.alphabet_size
#print axioms Triple.field_step
#print axioms Triple.alphabet_exchange
#print axioms Triple.sidon_alphabet
#print axioms Triple.PairRespects
#print axioms Triple.pair_free
#print axioms Triple.many_models
