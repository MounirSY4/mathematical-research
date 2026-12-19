/-
Sidon sets in powers of the cyclic group of order nine
Mounir Sy, 19 December 2026
Mounir Sy directed this work with OpenAI Codex.
Lean 4.33.0 with Mathlib v4.33.0. Apache-2.0.

The general bounds are all_powers and powers_upper. The plane is exact_board.
See main_results at the end for a single statement. Parts III to VII treat
the modulus-nine example in Bajnok, arXiv:1705.07444v2, p. 156.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace NineSidon
open Finset
open scoped Classical
set_option maxHeartbeats 800000

variable {m x k : ℕ}
variable {K : Type} [Field K] [CharP K 3]

/-! # I. The length-two Witt addition law and multiplication by three -/

def Sidon {G : Type} [Add G] (S : Finset G) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a+b = c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

structure Lift (K : Type) where
  lo : K
  hi : K

lemma l_ext {K : Type} {x y : Lift K} (h : x.lo = y.lo) (h' : x.hi = y.hi) : x=y := by
  cases x; cases y
  simp_all

def lplus {K : Type} [Field K] (x y : Lift K) : Lift K :=
  ⟨x.lo+y.lo,x.hi+y.hi-x.lo*y.lo*(x.lo+y.lo)⟩

instance liftAdd {K : Type} [Field K] : Add (Lift K) := ⟨lplus⟩
instance liftZero {K : Type} [Field K] : Zero (Lift K) := ⟨⟨0,0⟩⟩
instance liftNeg {K : Type} [Field K] : Neg (Lift K) := ⟨fun x => ⟨-x.lo,-x.hi⟩⟩

instance liftGroup {K : Type} [Field K] : AddCommGroup (Lift K) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by change lplus (lplus x y) z = lplus x (lplus y z); apply l_ext <;> simp only [lplus] <;> ring
  zero_add x := by change lplus ⟨0,0⟩ x = x; apply l_ext <;> simp [lplus]
  add_zero x := by change lplus x ⟨0,0⟩ = x; apply l_ext <;> simp [lplus]
  neg_add_cancel x := by change lplus ⟨-x.lo,-x.hi⟩ x = ⟨0,0⟩; apply l_ext <;> simp [lplus]
  add_comm x y := by change lplus x y = lplus y x; apply l_ext <;> simp only [lplus] <;> ring

lemma lo_add {K : Type} [Field K] (x y : Lift K) : (x+y).lo = x.lo+y.lo := rfl
lemma hi_add {K : Type} [Field K] (x y : Lift K) :
    (x+y).hi = x.hi+y.hi-x.lo*y.lo*(x.lo+y.lo) := rfl

lemma char_three (K : Type) [Field K] [CharP K 3] : (3:K) = 0 := by
  simpa using CharP.cast_eq_zero K 3

lemma triple (u : Lift K) : 3 • u = (⟨0,u.lo^3⟩ : Lift K) := by
  rw [show (3:ℕ) = 2+1 by decide,add_smul,two_smul,one_smul]
  apply l_ext
  · simp only [lo_add]
    linear_combination u.lo * char_three K
  simp only [hi_add,lo_add]
  linear_combination (u.hi - 3*u.lo^3)*char_three K

lemma nine (u : Lift K) : 9 • u = 0 := by
  rw [show (9:ℕ) = 3*3 by decide,mul_smul,triple,triple]
  apply l_ext
  · rfl
  change (0:K)^3 = 0
  simp

def lead {K : Type} [Field K] : Lift K →+ K where
  toFun x := x.lo
  map_zero' := rfl
  map_add' _ _ := rfl

lemma lead_apply {K : Type} [Field K] (u : Lift K) : lead u = u.lo := rfl

/-! # Coordinates from a basis over the field with three elements -/

abbrev Grid (k : ℕ) := Fin k → ZMod 9
abbrev Space (k : ℕ) := Fin k → ZMod 3

def axis (i : Fin k) : Space k := fun j => if i = j then 1 else 0

lemma axis_sum (v : Space k) : ∑ i, (v i).val • axis i = v := by
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, axis, smul_ite, smul_zero, sum_ite_eq',
    mem_univ, if_true]
  simp

lemma smul_nine (v : Lift K) (m : ℕ) : (m%9) • v = m • v := by
  conv => rhs; rw [← Nat.mod_add_div m 9]
  rw [add_smul,Nat.mul_comm 9,mul_smul,nine,smul_zero,add_zero]

lemma smul_plus (v : Lift K) (x y : ZMod 9) : (x+y).val • v = x.val • v + y.val • v := by
  have he : (x+y).val = (x.val + y.val)%9 := by
    rw [← ZMod.val_natCast,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rw [he,smul_nine,add_smul]

def enc (e : Space k ≃+ K) : Grid k →+ Lift K where
  toFun x := ∑ i, (x i).val • (⟨e (axis i),0⟩ : Lift K)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,smul_plus,sum_add_distrib]

lemma all_low (e : Space k ≃+ K) (x : K) : ∃ a, (enc e a).lo = x := by
  let v := e.symm x
  let a : Grid k := fun i => ((v i).val : ZMod 9)
  refine ⟨a,?_⟩
  have hv (i : Fin k) : (a i).val = (v i).val :=
    ZMod.val_natCast_of_lt (lt_trans (v i).val_lt (by decide))
  change lead (∑ i, (a i).val • (⟨e (axis i),0⟩ : Lift K)) = x
  rw [map_sum]
  simp only [map_nsmul,lead_apply,hv]
  calc
    _ = e (∑ i, (v i).val • axis i) := by rw [map_sum]; simp only [map_nsmul]
    _ = x := by rw [axis_sum]; exact e.apply_symm_apply _

theorem carries_surjective [Finite K] (e : Space k ≃+ K) : Function.Surjective (enc e) := by
  rintro ⟨x,y⟩
  obtain ⟨a,ha⟩ := all_low e x
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective (frobenius_inj K 3) (y - (enc e a).hi)
  rw [frobenius_def] at hz
  obtain ⟨b,hb⟩ := all_low e z
  refine ⟨a+3 • b,?_⟩
  rw [map_add,map_nsmul,triple,hb,hz]
  apply l_ext
  · simp only [lo_add,ha,add_zero]
  simp only [hi_add,mul_zero,zero_mul,sub_zero]
  exact add_sub_cancel _ _

/-! # II. A Sidon set on one representative of each sign pair -/

lemma choose_half (K : Type) [Field K] [CharP K 3] [Fintype K] :
    ∃ T : Finset K, Fintype.card K + 1 ≤ 2*T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, x+y = 0 → x=0 ∧ y=0 := by
  let f := Fintype.equivFin K
  let T := univ.filter fun x => f x ≤ f (-x)
  have ht (x : K) : x ∈ T ↔ f x ≤ f (-x) := by simp [T]
  have hcov : T ∪ T.image Neg.neg = univ := by
    ext x
    simp only [mem_union,mem_image,mem_univ,iff_true]
    rcases le_total (f x) (f (-x)) with h|h
    · exact .inl ((ht _).mpr h)
    exact .inr ⟨-x,(ht _).mpr (by rwa [neg_neg]),neg_neg _⟩
  have h0 : 0 ∈ T := (ht _).mpr (by simp)
  have hpos : 0 < (T ∩ T.image Neg.neg).card :=
    card_pos.mpr ⟨0,mem_inter.mpr ⟨h0,mem_image.mpr ⟨0,h0,neg_zero⟩⟩⟩
  have hc := card_union_add_card_inter T (T.image Neg.neg)
  rw [hcov,card_univ,card_image_of_injective _ neg_injective] at hc
  refine ⟨T,by omega,?_⟩
  intro x hx y hy he
  have he' := eq_neg_of_add_eq_zero_left he
  have he'' := eq_neg_of_add_eq_zero_right he
  have h1 := (ht _).mp hx
  have h2 := (ht _).mp hy
  rw [← he''] at h1
  rw [← he'] at h2
  have hxy := f.injective (le_antisymm h1 h2)
  rw [← hxy] at he ⊢
  have h : x = 0 := by linear_combination x * char_three K - he
  exact ⟨h,h⟩

omit [CharP K 3] in
lemma unique_nonzero {a b c d : K} (h : (⟨a,0⟩ : Lift K) + ⟨b,0⟩ = ⟨c,0⟩ + ⟨d,0⟩)
    (hne : a+b ≠ 0) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have h1 : a+b = c+d := congrArg Lift.lo h
  have h2 := congrArg Lift.hi h
  simp only [hi_add,zero_add,zero_sub,neg_inj,← h1] at h2
  have h3 := mul_right_cancel₀ hne h2
  have h4 : (a-c)*(a-d) = 0 := by linear_combination a*h1 - h3
  rcases mul_eq_zero.mp h4 with h|h
  · have he := sub_eq_zero.mp h
    rw [he] at h1
    exact .inl ⟨he,add_left_cancel h1⟩
  have he := sub_eq_zero.mp h
  rw [he,add_comm c d] at h1
  exact .inr ⟨he,add_left_cancel h1⟩

lemma grid_family [Fintype K] (e : Space k ≃+ K) :
    ∃ S : Finset (Grid k), Sidon S ∧ Fintype.card K + 1 ≤ 2*S.card := by
  obtain ⟨T,hT,ht⟩ := choose_half K
  have hf (x : K) : ∃ a, enc e a = (⟨x,0⟩ : Lift K) := carries_surjective e _
  choose f he using hf
  have hinj : Function.Injective f := by
    intro x y h
    have h' := congrArg (enc e) h
    rw [he,he] at h'
    exact congrArg Lift.lo h'
  refine ⟨T.image f,?_,by rw [card_image_of_injective _ hinj]; exact hT⟩
  intro a ha b hb c hc d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
  intro h
  have h1 := congrArg (enc e) h
  simp only [map_add,he] at h1
  by_cases hn : x+y = 0
  · have hh : x+y = z+w := congrArg Lift.lo h1
    obtain ⟨rfl,rfl⟩ := ht x hx y hy hn
    obtain ⟨rfl,rfl⟩ := ht z hz w hw (hh.symm.trans hn)
    simp
  rcases unique_nonzero h1 hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem all_powers (k : ℕ) :
    ∃ S : Finset (Grid k), Sidon S ∧ 3^k+1 ≤ 2*S.card := by
  by_cases hk : k=0
  · subst k
    exact ⟨{0},by simp [Sidon], by simp⟩
  let K := GaloisField 3 k
  let : Fintype K := Fintype.ofFinite K
  have hdim : Module.finrank (ZMod 3) (Space k) = Module.finrank (ZMod 3) K := by
    rw [Module.finrank_fin_fun,GaloisField.finrank _ hk]
  let e := (LinearEquiv.ofFinrankEq _ _ hdim).toAddEquiv
  have hc : Fintype.card K = 3^k := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 k hk)
  rw [← hc]
  exact grid_family e

/-! # III. The finite search in dimension two -/

def dif (x y : ℕ) : ℕ :=
  ((x/9%9 + 9 - y/9%9)%9)*9 + (x%9 + 9 - y%9)%9

/-- Test each forward difference against the old mask and earlier reverse differences. -/
def good (x : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | y::s, m =>
    if m.testBit (dif x y) then false else good x s (m ||| (1 <<< dif y x))

/-- Add both signs of every new difference to the mask. -/
def extend (x : ℕ) : List ℕ → ℕ → ℕ
  | [], m => m
  | y::s, m => extend x s (m ||| (1 <<< dif x y) ||| (1 <<< dif y x))

def branches (f : ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] => false
  | x::l => f x l || branches f l

/-- Choose the next point from the surviving list and recurse only on its suffix. -/
def search : ℕ → List ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | k+1, s, m, l =>
    let g := l.filter fun x => good x s m
    if g.length ≤ k then false
    else branches (fun x t => search k (x::s) (extend x s m) t) g

def start : List ℕ := [9,1,0]

def initial : ℕ := extend 9 [1,0] (extend 1 [0] 0)

def rest : List ℕ := (List.range 81).filter fun i => i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 9

/-! # What the recorded bits certify -/

abbrev Board := ZMod 9 × ZMod 9

def cell (x : ℕ) : Board := (↑(x/9),↑(x%9))

lemma dif_cell (x y : ℕ) : cell (dif x y) = cell x - cell y := by
  have h (a b : ℕ) : (↑((a%9 + 9 - b%9)%9) : ZMod 9) = ↑a - ↑b := by
    rw [ZMod.natCast_mod,Nat.cast_sub (by omega),Nat.cast_add,
      ZMod.natCast_mod,ZMod.natCast_mod,ZMod.natCast_self,add_zero]
  have hh : dif x y / 9 = (x/9%9 + 9 - y/9%9)%9 := by unfold dif; omega
  have hh' : dif x y % 9 = (x%9 + 9 - y%9)%9 := by unfold dif; omega
  ext
  · exact congrArg (Nat.cast (R := ZMod 9)) hh |>.trans (h _ _)
  change (↑(dif x y%9) : ZMod 9) = ↑(x%9) - ↑(y%9)
  rw [hh',h,ZMod.natCast_mod,ZMod.natCast_mod]

lemma setbit {m d i : ℕ} (h : (m ||| (1 <<< d)).testBit i) : m.testBit i ∨ i = d := by
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true] at h
  rcases h with h|⟨h,h'⟩
  · exact .inl h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h'
  simp at h
  exact .inr (by omega)

/-- All set bits have witnesses. Completeness of the mask is unnecessary. -/
def Records (A : Finset Board) (m : ℕ) : Prop :=
  ∀ i, m.testBit i → ∃ a ∈ A, ∃ b ∈ A, cell i = a-b

lemma more_bits {A : Finset Board} {s : List ℕ} (h : Records A m)
    (hx : cell x ∈ A) (hs : ∀ y ∈ s, cell y ∈ A) : Records A (extend x s m) := by
  induction s generalizing m with
  | nil => exact h
  | cons y l ih =>
    have hy := hs y (by simp)
    apply ih _ (fun z hz => hs z (by simp [hz]))
    intro i hi
    rcases setbit hi with hi|rfl
    · rcases setbit hi with hi|rfl
      · exact h _ hi
      exact ⟨_,hx,_,hy,dif_cell x y⟩
    exact ⟨_,hy,_,hx,dif_cell y x⟩

lemma difference {A : Finset Board} (hA : Sidon A) {a b c d : Board}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hn : a ≠ b) (he : a-b = c-d) : a=c ∧ b=d := by
  rcases hA a ha d hd c hc b hb (sub_eq_sub_iff_add_eq_add.mp he) with h|h
  · exact ⟨h.1,h.2.symm⟩
  exact (hn h.1).elim

lemma good_of_sidon {A : Finset Board} {s : List ℕ} (hA : Sidon A)
    (hx : cell x ∈ A) (hs : ∀ y ∈ s, cell y ∈ A ∧ cell y ≠ cell x)
    (hm : ∀ i, m.testBit i → ∃ a ∈ A, ∃ b ∈ A, cell i = a-b ∧ a ≠ cell x) :
    good x s m = true := by
  induction s generalizing m with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨hy,hn⟩ := hs y (by simp)
    have hd : ¬ m.testBit (dif x y) := by
      intro h
      obtain ⟨a,ha,b,hb,he,hne⟩ := hm _ h
      rw [dif_cell] at he
      exact hne (difference hA hx hy ha hb hn.symm he).1.symm
    rw [good,if_neg hd]
    apply ih (fun z hz => hs z (by simp [hz]))
    intro i hi
    rcases setbit hi with hi|rfl
    · exact hm _ hi
    exact ⟨_,hy,_,hx,dif_cell y x,hn⟩

/-! # IV. The search finds every possible extension -/

def Covers (l : List ℕ) (T : Finset Board) : Prop :=
  ∀ z ∈ T, ∃ i ∈ l, cell i = z

lemma find_branch {f : ℕ → List ℕ → Bool} {T : Finset Board} {l : List ℕ}
    (h : Covers l T) (ht : T.Nonempty)
    (hh : ∀ x t, cell x ∈ T → Covers t (T.erase (cell x)) → f x t = true) :
    branches f l = true := by
  induction l with
  | nil =>
    obtain ⟨z,hz⟩ := ht
    obtain ⟨i,hi,_⟩ := h _ hz
    simp at hi
  | cons x l ih =>
    rw [branches,Bool.or_eq_true]
    by_cases hx : cell x ∈ T
    · left
      apply hh _ _ hx
      intro z hz
      obtain ⟨hn,hz⟩ := mem_erase.mp hz
      obtain ⟨i,hi,rfl⟩ := h _ hz
      rcases List.mem_cons.mp hi with rfl|hi
      · exact (hn rfl).elim
      exact ⟨_,hi,rfl⟩
    right
    apply ih
    intro z hz
    obtain ⟨i,hi,rfl⟩ := h _ hz
    rcases List.mem_cons.mp hi with rfl|hi
    · exact (hx hz).elim
    exact ⟨_,hi,rfl⟩

lemma survives {A B : Finset Board} {s : List ℕ} (hA : Sidon A)
    (hB : B ⊆ A) (hs : ∀ y ∈ s, cell y ∈ B) (hm : Records B m)
    (hx : cell x ∈ A) (hn : cell x ∉ B) : good x s m = true := by
  apply good_of_sidon hA hx
  · exact fun y hy => ⟨hB (hs _ hy), fun he => hn (he ▸ hs _ hy)⟩
  intro i hi
  obtain ⟨a,ha,b,hb,h⟩ := hm _ hi
  exact ⟨a,hB ha,b,hB hb,h,fun he => hn (he ▸ ha)⟩

lemma enlarge {A : Finset Board} {s : List ℕ} (h : Records A m)
    (hs : ∀ y ∈ s, cell y ∈ A) (x : ℕ) :
    Records (insert (cell x) A) (extend x s m) := by
  refine more_bits ?_ (mem_insert_self ..) (fun y hy => mem_insert_of_mem (hs _ hy))
  intro i hi
  obtain ⟨a,ha,b,hb,he⟩ := h i hi
  exact ⟨_,mem_insert_of_mem ha,_,mem_insert_of_mem hb,he⟩

lemma complete_search {A B : Finset Board} {s l : List ℕ} (hA : Sidon A)
    (hB : B ⊆ A) (hs : ∀ y ∈ s, cell y ∈ B) (hm : Records B m)
    (hl : Covers l (A \ B)) (hk : k + B.card ≤ A.card) :
    search k s m l = true := by
  induction k generalizing B s l m with
  | zero => rfl
  | succ k ih =>
    let g := l.filter fun x => good x s m
    have hg : Covers g (A \ B) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := hl _ hz
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hz
      exact ⟨i,List.mem_filter.mpr ⟨hi,survives hA hB hs hm ha hb⟩,rfl⟩
    have hc : k < (A \ B).card := by rw [card_sdiff_of_subset hB]; omega
    have hlen : k < g.length := by
      have hsub : A \ B ⊆ (g.map cell).toFinset := by
        intro z hz
        exact List.mem_toFinset.mpr (List.mem_map.mpr (hg _ hz))
      have hh := (card_le_card hsub).trans (List.toFinset_card_le _)
      rw [List.length_map] at hh
      omega
    rw [search]
    rw [if_neg (not_le_of_gt hlen)]
    apply find_branch hg (card_pos.mp (by omega))
    intro x t hx ht
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    refine ih (B := insert (cell x) B) (insert_subset ha hB) ?_ (enlarge hm hs x) ?_ ?_
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact mem_insert_self ..
      exact mem_insert_of_mem (hs _ hy)
    · intro z hz
      apply ht
      simp only [mem_erase,mem_sdiff,mem_insert] at hz ⊢
      tauto
    rw [card_insert_of_notMem hb]
    omega

/-! # V. Affine normalization -/

def det (u v : Board) : ZMod 9 := u.1*v.2 - u.2*v.1

def Ready (o b c : Board) : Prop := 3*det (b-o) (c-o) ≠ 0

lemma inverse_nine : ∀ r : ZMod 9, 3*r ≠ 0 → r^5*r = 1 := by decide +kernel

def coordinates (u v : Board) : Board →+ Board where
  toFun z := ((det u v)^5 * det z v,(det u v)^5 * det u z)
  map_zero' := by simp [det]
  map_add' z w := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,det] <;> ring

lemma axes {u v : Board} (h : 3*det u v ≠ 0) :
    coordinates u v u = cell 9 ∧ coordinates u v v = cell 1 := by
  have h0 (w : Board) : det w w = 0 := by unfold det; ring
  change ((det u v)^5 * det u v,(det u v)^5 * det u u) = cell 9 ∧
    ((det u v)^5 * det v v,(det u v)^5 * det u v) = cell 1
  rw [inverse_nine _ h,h0,h0,mul_zero]
  decide +kernel

lemma coord_inj {u v : Board} (h : 3*det u v ≠ 0) :
    Function.Injective (coordinates u v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  let r := (det u v)^5
  have hr : r * (u.1*v.2-u.2*v.1) = 1 := inverse_nine _ h
  have h1 : r * (z.1*v.2-z.2*v.1) = 0 := congrArg Prod.fst hz
  have h2 : r * (u.1*z.2-u.2*z.1) = 0 := congrArg Prod.snd hz
  apply Prod.ext
  · change z.1 = 0
    linear_combination u.1 * h1 + v.1 * h2 - z.1 * hr
  change z.2 = 0
  linear_combination u.2 * h1 + v.2 * h2 - z.2 * hr

def turn (o b c z : Board) : Board := coordinates (b-o) (c-o) (z-o)

def Framed (A : Finset Board) : Prop :=
  Sidon A ∧ 9 ≤ A.card ∧ cell 0 ∈ A ∧ cell 9 ∈ A ∧ cell 1 ∈ A

lemma normalize_set {A : Finset Board} (hs : Sidon A) (hn : 9 ≤ A.card)
    {o b c : Board} (ho : o ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hr : Ready o b c) :
    Framed (A.image (turn o b c)) := by
  have hi := coord_inj hr
  have hf : Function.Injective (turn o b c) :=
    fun _ _ h => sub_left_inj.mp (hi h)
  have hC := axes hr
  refine ⟨?_,by rw [card_image_of_injective _ hf]; exact hn,?_,?_,?_⟩
  · intro a ha d hd e he f hff
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hff
    unfold turn
    rw [← map_add,← map_add]
    intro h
    have heq := hi h
    rw [sub_add_sub_comm,sub_add_sub_comm z,sub_left_inj] at heq
    rcases hs _ hx _ hy _ hz _ hw heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · exact mem_image.mpr ⟨o,ho,by unfold turn; rw [sub_self,map_zero]; rfl⟩
  · exact mem_image.mpr ⟨b,hb,hC.1⟩
  exact mem_image.mpr ⟨c,hc,hC.2⟩

/-! # Forcing independent directions by counting differences -/

def horiz : Finset Board := univ.filter fun z => 3*z.1 ≠ 0 ∧ 3*z.2 = 0
def vert : Finset Board := univ.filter fun z => 3*z.1 = 0 ∧ 3*z.2 ≠ 0

lemma cross_nonzero {u v : Board} (hu : u ∈ horiz) (hv : v ∈ vert) :
    3*det u v ≠ 0 := by
  have chk : ∀ x y : ZMod 9, 3*x ≠ 0 → 3*y ≠ 0 → 3*x*y ≠ 0 := by decide +kernel
  obtain ⟨h1,h2⟩ := (mem_filter.mp hu).2
  obtain ⟨_,h4⟩ := (mem_filter.mp hv).2
  rw [det,mul_sub,← mul_assoc,← mul_assoc,h2,zero_mul,sub_zero]
  exact chk _ _ h1 h4

lemma hits {A : Finset Board} (hA : Sidon A) (hn : 9 ≤ A.card)
    (S : Finset Board) (hS : S.card = 18) :
    ∃ a ∈ A, ∃ b ∈ A, a-b ∈ S := by
  let f : Board × Board → Board := fun z => z.1-z.2
  have hi : Set.InjOn f ↑A.offDiag := by
    intro x hx y hy h
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hx
    obtain ⟨hc,hd,_⟩ := mem_offDiag.mp hy
    exact Prod.ext_iff.mpr (difference hA ha hb hc hd hn h)
  have hc := card_union_add_card_inter (A.offDiag.image f) S
  have hu := card_le_univ (A.offDiag.image f ∪ S)
  have hsize : Fintype.card Board = 81 := by decide +kernel
  rw [hsize] at hu
  rw [card_image_of_injOn hi,offDiag_card] at hc
  have hp : 72 ≤ A.card*A.card-A.card := by
    have h8 : 72+A.card ≤ A.card*A.card := by nlinarith
    omega
  obtain ⟨u,hm⟩ := card_pos.mp (show 0 < (A.offDiag.image f ∩ S).card by omega)
  obtain ⟨hi,hS⟩ := mem_inter.mp hm
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hp
  exact ⟨_,ha,_,hb,hS⟩

lemma some_frame {A : Finset Board} (hA : Sidon A) (hn : 9 ≤ A.card) :
    ∃ B, Framed B := by
  obtain ⟨a,ha,b,hb,h1⟩ := hits hA hn horiz (by decide +kernel)
  obtain ⟨c,hc,d,hd,h2⟩ := hits hA hn vert (by decide +kernel)
  have hh := cross_nonzero h1 h2
  by_cases h : Ready a b c
  · exact ⟨_,normalize_set hA hn ha hb hc h⟩
  have he : 3*det (a-b) (c-d) = 3*det (b-a) (d-a) - 3*det (b-a) (c-a) := by
    simp only [det,Prod.fst_sub,Prod.snd_sub]
    ring
  unfold Ready at h
  rw [he,not_not.mp h,sub_zero] at hh
  exact ⟨_,normalize_set hA hn ha hb hd hh⟩

/-! # VI. The eight finite calculations -/

/-- Points are numbered by 9 times the first coordinate plus the second.
Each row starts with its representative. The checks below certify the table. -/
def level : ℕ → List ℕ
  | 0 => [22,38,40,43,44,52,67,68,70,71,76,79]
  | 1 => [11,13,14,16,19,25,37,41,46,49,64,65]
  | 2 => [3,4,6,7,27,34,36,42,54,58,63,66]
  | 3 => [20,24,51,53,56,59,62,77,78]
  | 4 => [21,23,29,32,47,48]
  | 5 => [12,15,28,33,55,57]
  | 6 => [30,31,39,60,61,69]
  | 7 => [35,75,80]
  | _ => []

def seed (j : ℕ) := (level j).headD 0

def tailCells (j : ℕ) := ((List.range 8).filter (fun t => j ≤ t)).flatMap level

def runCase (j : ℕ) :=
   search 5 (seed j :: start) (extend (seed j) start initial) (tailCells j)

lemma listed : ∀ i ∈ rest, good i start initial = true →
    ∃ j ∈ List.range 8, i ∈ level j := by decide +kernel

set_option maxRecDepth 8000 in
lemma lastCases : ∀ j ∈ [3,4,5,6,7], runCase j = false := by decide +kernel

set_option maxRecDepth 8000 in
lemma thirdCase : runCase 2 = false := by decide +kernel

set_option maxRecDepth 8000 in
lemma secondCase : runCase 1 = false := by decide +kernel

set_option maxRecDepth 8000 in
lemma firstCase : runCase 0 = false := by decide +kernel

lemma exhaustion (j : ℕ) (hj : j < 8) : runCase j = false := by
  interval_cases j
  · exact firstCase
  · exact secondCase
  · exact thirdCase
  all_goals exact lastCases _ (by decide)

/-! # Changing frames within a four-point set -/

def hasTurn (x y : ℕ) : Bool :=
  let z := x::start
  z.any fun i => z.any fun j => z.any fun k =>
    decide (3*det (cell j - cell i) (cell k - cell i) ≠ 0) &&
    z.any fun l => decide (turn (cell i) (cell j) (cell k) (cell l) = cell y)

set_option maxRecDepth 8000 in
lemma turns : ∀ j ∈ List.range 8, ∀ x ∈ level j, hasTurn x (seed j) = true := by
  decide +kernel

def Occurs (j : ℕ) : Prop := ∃ A, Framed A ∧ ∃ x ∈ level j, cell x ∈ A

lemma move_seed {j : ℕ} (hj : j < 8) (h : Occurs j) :
    ∃ A, Framed A ∧ cell (seed j) ∈ A := by
  obtain ⟨A,⟨hs,hn,h0,h9,h1⟩,x,hx,hx'⟩ := h
  have hm : ∀ t ∈ x::start, cell t ∈ A := by simp [start,h0,h9,h1,hx']
  have hh := turns _ (List.mem_range.mpr hj) _ hx
  simp only [hasTurn,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨a,ha,b,hb,c,hc,hr,d,hd,he⟩ := hh
  exact ⟨_,normalize_set hs hn (hm _ ha) (hm _ hb) (hm _ hc) hr,
    mem_image.mpr ⟨_,hm _ hd,he⟩⟩

/-! # VII. The least possible class and the exact maximum -/

def base : Finset Board := {cell 9,cell 1,cell 0}

lemma base_mem {A : Finset Board} (hA : Framed A) : base ⊆ A := by
  obtain ⟨_,_,h0,h9,h1⟩ := hA
  exact insert_subset h9 (insert_subset h1 (singleton_subset_iff.mpr h0))

lemma base_list : ∀ x ∈ start, cell x ∈ base := by decide +kernel

lemma initial_records : Records base initial := by
  apply more_bits _ (by decide +kernel) (by decide +kernel)
  apply more_bits _ (by decide +kernel) (by decide +kernel)
  intro i hi
  simp at hi

lemma outside {z : Board} (hz : z ∉ base) : ∃ i ∈ rest, cell i = z := by
  let i := z.1.val * 9 + z.2.val
  have h1 := z.1.val_lt
  have h2 := z.2.val_lt
  have hi : cell i = z := by
    have hd : i/9 = z.1.val := by unfold i; omega
    have hm : i%9 = z.2.val := by unfold i; omega
    rw [cell,hd,hm,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  have hn : ∀ x ∈ start, i ≠ x := by
    intro x hx he
    exact hz (hi ▸ (he.symm ▸ base_list _ hx : cell i ∈ base))
  refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr (by unfold i; omega),?_⟩,hi⟩
  simp [hn 0 (by decide),hn 1 (by decide),hn 9 (by decide)]

lemma classify {A : Finset Board} (hA : Framed A) {z : Board} (hz : z ∈ A)
    (hb : z ∉ base) : ∃ j < 8, ∃ i ∈ level j, cell i = z := by
  obtain ⟨i,hi,rfl⟩ := outside hb
  obtain ⟨j,hj,hm⟩ := listed i hi
    (survives hA.1 (base_mem hA) base_list initial_records hz hb)
  exact ⟨j,List.mem_range.mp hj,i,hm,rfl⟩

lemma occurs_some {A : Finset Board} (hA : Framed A) :
    ∃ j, j < 8 ∧ Occurs j := by
  have hh : base.card = 3 := by decide +kernel
  have hn := hA.2.1
  have hp : 0 < (A \ base).card := by rw [card_sdiff_of_subset (base_mem hA)]; omega
  obtain ⟨z,hz⟩ := card_pos.mp hp
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hz
  obtain ⟨j,hj,i,hi,rfl⟩ := classify hA ha hb
  exact ⟨j,hj,A,hA,i,hi,ha⟩

theorem board_upper (A : Finset Board) (hs : Sidon A) : A.card ≤ 8 := by
  by_contra! hn
  obtain ⟨B,hB⟩ := some_frame hs hn
  have h := occurs_some hB
  let j := Nat.find h
  obtain ⟨hj,hj'⟩ := Nat.find_spec h
  obtain ⟨T,hT,hm⟩ := move_seed hj hj'
  let U := insert (cell (seed j)) base
  have hu : U ⊆ T := insert_subset hm (base_mem hT)
  have hcover : Covers (tailCells j) (T \ U) := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    have hb : z ∉ base := fun hb => hn (mem_insert_of_mem hb)
    obtain ⟨r,hr,i,hi,rfl⟩ := classify hT hz hb
    have hmin : j ≤ r := Nat.find_min' h ⟨hr,T,hT,i,hi,hz⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr
      ⟨List.mem_range.mpr hr,decide_eq_true hmin⟩,hi⟩,rfl⟩
  have hfound : runCase j = true := by
    apply complete_search hT.1 hu _ (enlarge initial_records base_list (seed j)) hcover
    · have hc : base.card = 3 := by decide +kernel
      have hc' : U.card ≤ base.card+1 := card_insert_le _ _
      have hn' := hT.2.1
      omega
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact mem_insert_self ..
    exact mem_insert_of_mem (base_list _ hy)
  exact Bool.false_ne_true ((exhaustion j hj).symm.trans hfound)

/-- Bajnok's eight-point example, page 156. -/
def eight : Finset Board := {(0,0),(0,1),(0,3),(1,0),(1,4),(2,2),(3,7),(5,3)}

set_option maxRecDepth 8000 in
lemma witness : Sidon eight ∧ eight.card = 8 := by
  unfold Sidon
  decide +kernel

theorem exact_board : (∃ A : Finset Board, Sidon A ∧ A.card = 8) ∧
    ∀ A : Finset Board, Sidon A → A.card ≤ 8 :=
  ⟨⟨eight,witness⟩,board_upper⟩

/-! # VIII. The general counting bound and the combined statement -/

lemma count_differences {G : Type} [AddCommGroup G] [Fintype G] (A : Finset G)
    (hs : Sidon A) : A.card*A.card - A.card ≤ Fintype.card G := by
  let f : G × G → G := fun z => z.1-z.2
  have hi : Set.InjOn f ↑A.offDiag := by
    intro x hx y hy h
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hx
    obtain ⟨hc,hd,_⟩ := mem_offDiag.mp hy
    have he : x.1-x.2 = y.1-y.2 := h
    rcases hs _ ha _ hd _ hc _ hb (sub_eq_sub_iff_add_eq_add.mp he) with h|h
    · exact Prod.ext h.1 h.2.symm
    exact (hn h.1).elim
  have hh := card_le_univ (A.offDiag.image f)
  rwa [card_image_of_injOn hi,offDiag_card] at hh

theorem powers_upper (k : ℕ) (A : Finset (Grid k)) (hA : Sidon A) : A.card ≤ 3^k := by
  have hc := count_differences A hA
  have hq : Fintype.card (Grid k) = 3^k*3^k := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,← mul_pow]
    rfl
  rw [hq] at hc
  have ht : 0 < 3^k := by positivity
  by_contra! h
  have hh : 3^k + 1 ≤ A.card := h
  have hp : 3^k * 3^k + A.card < A.card*A.card := by nlinarith
  omega

theorem main_results :
    ((∀ k : ℕ, ∃ S : Finset (Grid k), Sidon S ∧ 3^k+1 ≤ 2*S.card) ∧
      (∀ k : ℕ, ∀ A : Finset (Grid k), Sidon A → A.card ≤ 3^k)) ∧
    ((∃ A : Finset Board, Sidon A ∧ A.card = 8) ∧
      ∀ A : Finset Board, Sidon A → A.card ≤ 8) :=
  ⟨⟨all_powers,powers_upper⟩,exact_board⟩

end NineSidon
end

/-! # Dependency reports -/
#print axioms NineSidon.Sidon
#print axioms NineSidon.Lift
#print axioms NineSidon.l_ext
#print axioms NineSidon.lplus
#print axioms NineSidon.liftAdd
#print axioms NineSidon.liftZero
#print axioms NineSidon.liftNeg
#print axioms NineSidon.liftGroup
#print axioms NineSidon.lo_add
#print axioms NineSidon.hi_add
#print axioms NineSidon.char_three
#print axioms NineSidon.triple
#print axioms NineSidon.nine
#print axioms NineSidon.lead
#print axioms NineSidon.lead_apply
#print axioms NineSidon.Grid
#print axioms NineSidon.Space
#print axioms NineSidon.axis
#print axioms NineSidon.axis_sum
#print axioms NineSidon.smul_nine
#print axioms NineSidon.smul_plus
#print axioms NineSidon.enc
#print axioms NineSidon.all_low
#print axioms NineSidon.carries_surjective
#print axioms NineSidon.choose_half
#print axioms NineSidon.unique_nonzero
#print axioms NineSidon.grid_family
#print axioms NineSidon.all_powers
#print axioms NineSidon.dif
#print axioms NineSidon.good
#print axioms NineSidon.extend
#print axioms NineSidon.branches
#print axioms NineSidon.search
#print axioms NineSidon.start
#print axioms NineSidon.initial
#print axioms NineSidon.rest
#print axioms NineSidon.Board
#print axioms NineSidon.cell
#print axioms NineSidon.dif_cell
#print axioms NineSidon.setbit
#print axioms NineSidon.Records
#print axioms NineSidon.more_bits
#print axioms NineSidon.difference
#print axioms NineSidon.good_of_sidon
#print axioms NineSidon.Covers
#print axioms NineSidon.find_branch
#print axioms NineSidon.survives
#print axioms NineSidon.enlarge
#print axioms NineSidon.complete_search
#print axioms NineSidon.det
#print axioms NineSidon.Ready
#print axioms NineSidon.inverse_nine
#print axioms NineSidon.coordinates
#print axioms NineSidon.axes
#print axioms NineSidon.coord_inj
#print axioms NineSidon.turn
#print axioms NineSidon.Framed
#print axioms NineSidon.normalize_set
#print axioms NineSidon.horiz
#print axioms NineSidon.vert
#print axioms NineSidon.cross_nonzero
#print axioms NineSidon.hits
#print axioms NineSidon.some_frame
#print axioms NineSidon.level
#print axioms NineSidon.seed
#print axioms NineSidon.tailCells
#print axioms NineSidon.runCase
#print axioms NineSidon.listed
#print axioms NineSidon.lastCases
#print axioms NineSidon.thirdCase
#print axioms NineSidon.secondCase
#print axioms NineSidon.firstCase
#print axioms NineSidon.exhaustion
#print axioms NineSidon.hasTurn
#print axioms NineSidon.turns
#print axioms NineSidon.Occurs
#print axioms NineSidon.move_seed
#print axioms NineSidon.base
#print axioms NineSidon.base_mem
#print axioms NineSidon.base_list
#print axioms NineSidon.initial_records
#print axioms NineSidon.outside
#print axioms NineSidon.classify
#print axioms NineSidon.occurs_some
#print axioms NineSidon.board_upper
#print axioms NineSidon.eight
#print axioms NineSidon.witness
#print axioms NineSidon.exact_board
#print axioms NineSidon.count_differences
#print axioms NineSidon.powers_upper
#print axioms NineSidon.main_results
