/-
A uniform lower bound for Sidon sets in abelian groups of odd order
Mounir Sy, 19 December 2026
Mounir Sy directed this work with OpenAI Codex.
Lean 4.33.0 with Mathlib v4.33.0. Apache-2.0.

For every finite abelian group G of odd order n, there is a Sidon set
of size at least n^(9/25) / 8. The main theorem AbelianSidon.odd_order
uses the equivalent natural-number inequality, with a literal unordered
sum definition including diagonal sums. Both exponents are positive.
No claim is made to reach the conjectured exponent 1/2.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 800000

/-! # I. Sidon sets and cyclic coordinates -/


noncomputable section
namespace AbelianSidon
open Finset
open scoped Classical

variable {m n p q u x y a b k s t h r : ℕ}
variable {G H K J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] [AddCommGroup J]
variable {l l' : List ℕ}

/-- Repeated summands are allowed. -/
def Sidon (S : Finset G) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a+b = c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

def Rigid {X : Type} (f : X → G) : Prop :=
  ∀ a b c d, f a + f b = f c + f d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

lemma Rigid.inj {X : Type} {f : X → G} (h : Rigid f) : Function.Injective f := by
  intro x y he
  rcases h x x y y (by rw [he]) with h|h <;> exact h.1

lemma rigid_set {X : Type} [Fintype X] {f : X → G} (h : Rigid f) :
    ∃ S : Finset G, Sidon S ∧ S.card = Fintype.card X := by
  refine ⟨univ.image f,?_,by rw [card_image_of_injective _ h.inj,card_univ]⟩
  intro x hx y hy z hz w hw
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  obtain ⟨c,_,rfl⟩ := mem_image.mp hz
  obtain ⟨d,_,rfl⟩ := mem_image.mp hw
  intro he
  rcases h a b c d he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

def Model : List ℕ → (G : Type) → [AddCommGroup G] → Prop
  | [], G, _ => Subsingleton G
  | a::l, G, _ => ∃ H : Type, ∃ _ : AddCommGroup H, Model l H ∧ Nonempty (G ≃+ ZMod a × H)

lemma cons_model (h : Model l H) (e : G ≃+ ZMod m × H) : Model (m::l) G :=
  ⟨H,_,h,⟨e⟩⟩

lemma Model.move (h : Model l G) (e : H ≃+ G) : Model l H := by
  cases l with
  | nil =>
    have : Subsingleton G := h
    exact e.injective.subsingleton
  | cons a l =>
    obtain ⟨J,_,hJ,⟨ee⟩⟩ := h
    exact cons_model hJ (e.trans ee)

lemma Model.swap (h : Model (m::n::l) G) : Model (n::m::l) G := by
  obtain ⟨H,_,hH,⟨e⟩⟩ := h
  obtain ⟨K,_,hK,⟨f⟩⟩ := hH
  have h1 := cons_model (m:=m) hK (AddEquiv.refl _)
  exact cons_model h1 ((e.trans ((AddEquiv.refl _).prodCongr f)).trans
    (((AddEquiv.prodAssoc).symm.trans ((AddEquiv.prodComm).prodCongr
      (AddEquiv.refl _))).trans (AddEquiv.prodAssoc)))

lemma Model.rearrange (h : Model l G) (hp : l.Perm l') : Model l' G := by
  induction hp generalizing G with
  | nil => exact h
  | cons m _ ih =>
    obtain ⟨H,_,hH,⟨e⟩⟩ := h
    exact cons_model (ih hH) e
  | swap => exact h.swap
  | trans _ _ ih ij => exact ij (ih h)

lemma Model.combine (h : Model (m::n::l) G) (hc : m.Coprime n) :
    Model ((m*n)::l) G := by
  obtain ⟨H,_,hH,⟨e⟩⟩ := h
  obtain ⟨K,_,hK,⟨f⟩⟩ := hH
  exact cons_model hK (((e.trans ((AddEquiv.refl _).prodCongr f)).trans
    (AddEquiv.prodAssoc).symm).trans
      ((ZMod.chineseRemainder hc).symm.toAddEquiv.prodCongr (AddEquiv.refl _)))

lemma Model.size (h : Model l G) (hp : ∀ x ∈ l, 0 < x) : Nat.card G = l.prod := by
  induction l generalizing G with
  | nil =>
    have : Subsingleton G := h
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  | cons a l ih =>
    obtain ⟨H,_,hH,⟨e⟩⟩ := h
    have : NeZero a := ⟨(hp a (by simp)).ne'⟩
    rw [Nat.card_congr e.toEquiv,Nat.card_prod,Nat.card_eq_fintype_card (α:=ZMod a),
      ZMod.card,ih hH (fun x hx => hp x (by simp [hx])),List.prod_cons]

end AbelianSidon
end


noncomputable section
namespace AbelianSidon
open Finset
open scoped Classical

variable {m n p q u x y a b k s t h r : ℕ}
variable {G H K J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] [AddCommGroup J]
variable {l l' : List ℕ}

lemma model_pi (ι : Type) [Fintype ι] (n : ι → ℕ) (h : ∀ i, 1 < n i) :
    ∃ l, (∀ m ∈ l, 1 < m) ∧ Model l ((i : ι) → ZMod (n i)) := by
  refine Fintype.induction_empty_option
    (P:=fun α _ => ∀ d : α → ℕ, (∀ i, 1 < d i) →
      ∃ l, (∀ m ∈ l, 1 < m) ∧ Model l ((i : α) → ZMod (d i))) ?_ ?_ ?_ ι n h
  · intro α β _ e ih n h
    obtain ⟨l,hl,hf⟩ := ih (n ∘ e) (fun i => h _)
    let f : ((i : α) → ZMod (n (e i))) ≃+ ((i : β) → ZMod (n i)) :=
      { toEquiv := Equiv.piCongrLeft (fun i => ZMod (n i)) e
        map_add' := by
          intro x y
          funext i
          obtain ⟨a,rfl⟩ := e.surjective i
          let q := Equiv.piCongrLeft (fun i => ZMod (n i)) e
          change q (x+y) (e a) = q x (e a) + q y (e a)
          simp only [q, Equiv.piCongrLeft_apply_apply, Pi.add_apply] }
    exact ⟨l,hl,hf.move f.symm⟩
  · intro n _
    exact ⟨[],by simp, inferInstanceAs (Subsingleton ((i : PEmpty) → ZMod (n i)))⟩
  · intro α _ ih n h
    obtain ⟨l,hl,hf⟩ := ih (fun i => n (some i)) (fun i => h _)
    let f : ((i : Option α) → ZMod (n i)) ≃+ ZMod (n none) × ((i : α) → ZMod (n (some i))) :=
      { toEquiv := Equiv.piOptionEquivProd
        map_add' := by intro x y; rfl }
    exact ⟨n none::l,by rw [List.forall_mem_cons]; exact ⟨h _,hl⟩,cons_model hf f⟩

lemma model_exists (G : Type) [AddCommGroup G] [Finite G] :
    ∃ l, (∀ m ∈ l, 1 < m) ∧ Model l G := by
  obtain ⟨ι,_,n,hn,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  obtain ⟨l,hl,hf⟩ := model_pi ι n hn
  exact ⟨l,hl,hf.move (e.trans (DirectSum.addEquivProd _))⟩

lemma shortest (G : Type) [AddCommGroup G] [Finite G] :
    ∃ l, (∀ m ∈ l, 1 < m) ∧ Model l G ∧
      ∀ p ∈ l, Nat.Prime p → ∀ m ∈ l, p ∣ m := by
  have h : ∃ k, ∃ l : List ℕ, (∀ m ∈ l, 1 < m) ∧ Model l G ∧ l.length = k := by
    obtain ⟨l,hl,hf⟩ := model_exists G
    exact ⟨_,l,hl,hf,rfl⟩
  obtain ⟨l,hl,hf,he⟩ := Nat.find_spec h
  refine ⟨l,hl,hf,?_⟩
  intro p hp hpr m hm
  by_contra hn
  have hne : m ≠ p := by rintro rfl; exact hn dvd_rfl
  let T := (l.erase p).erase m
  have hperm : l.Perm (p::m::T) := (List.perm_cons_erase hp).trans
    (.cons _ (List.perm_cons_erase ((List.mem_erase_of_ne hne).mpr hm)))
  have hnew := (hf.rearrange hperm).combine (hpr.coprime_iff_not_dvd.mpr hn)
  have hh : ∀ a ∈ (p*m)::T, 1 < a := by
    rw [List.forall_mem_cons]
    refine ⟨one_lt_mul_of_lt_of_le (hl _ hp) (le_of_lt (hl _ hm)),?_⟩
    exact fun a ha => hl a (List.erase_subset (List.erase_subset ha))
  have hmin := Nat.find_min' h ⟨_,hh,hnew,rfl⟩
  have hlen := hperm.length_eq
  simp only [List.length_cons] at hmin hlen
  omega

lemma odd_factor (h : Odd l.prod) (ha : m ∈ l) : Odd m := by
  exact h.of_dvd_nat (List.dvd_prod ha)

end AbelianSidon
end

/-! # II. An interval construction -/

noncomputable section
namespace AbelianSidon
open Finset
open scoped Classical

variable {m n p q u x y a b k s t h r : ℕ}
variable {G H K J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] [AddCommGroup J]
variable {l l' : List ℕ}

def half (a : ℕ) := (a+1)/2

def width (l : List ℕ) := (l.map half).prod

lemma width_cons : width (m::l) = half m * width l := by simp [width]

lemma width_pos (h : ∀ x ∈ l, 0 < x) : 0 < width l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [width_cons]
    exact Nat.mul_pos (by unfold half; omega) (ih h.2)

/-- Sums equal in the group must come from equal integer sums. -/
def Chart (G : Type) [AddCommGroup G] (w : ℕ) :=
  ∃ f : ℕ → G, ∀ a < w, ∀ b < w, ∀ c < w, ∀ d < w,
    f a + f b = f c + f d → a+b = c+d

lemma low_digits (ha : 0 < m) (x y z w : ℕ)
    (he : ((x % half m : ℕ) : ZMod m) + (y % half m : ℕ) =
      ((z % half m : ℕ) : ZMod m) + (w % half m : ℕ)) :
    x % half m + y % half m = z % half m + w % half m := by
  have hp : 0 < half m := by unfold half; omega
  have hx := Nat.mod_lt x hp
  have hy := Nat.mod_lt y hp
  have hz := Nat.mod_lt z hp
  have hw := Nat.mod_lt w hp
  have hb : 2*half m ≤ m+1 := by unfold half; omega
  rw [← Nat.cast_add,← Nat.cast_add,ZMod.natCast_eq_natCast_iff] at he
  unfold Nat.ModEq at he
  rwa [Nat.mod_eq_of_lt (by omega : x%half m+y%half m < m),
    Nat.mod_eq_of_lt (by omega : z%half m+w%half m < m)] at he

lemma Model.chart (h : Model l G) (hp : ∀ x ∈ l, 0 < x) : Chart G (width l) := by
  induction l generalizing G with
  | nil =>
    refine ⟨fun _ => 0,?_⟩
    simp [width]
  | cons m l ih =>
    obtain ⟨H,_,hH,⟨e⟩⟩ := h
    rw [List.forall_mem_cons] at hp
    have hhalf : 0 < half m := by unfold half; omega
    obtain ⟨f,hf⟩ := ih hH hp.2
    rw [width_cons,mul_comm]
    refine ⟨fun x => e.symm (↑(x%half m),f (x/half m)),?_⟩
    intro x hx y hy z hz w hw he
    have hn := congrArg e he
    simp only [map_add,AddEquiv.apply_symm_apply,Prod.mk_add_mk,Prod.mk.injEq] at hn
    have h1 := low_digits hp.1 x y z w hn.1
    have h2 := hf _ ((Nat.div_lt_iff_lt_mul hhalf).mpr hx)
      _ ((Nat.div_lt_iff_lt_mul hhalf).mpr hy)
      _ ((Nat.div_lt_iff_lt_mul hhalf).mpr hz)
      _ ((Nat.div_lt_iff_lt_mul hhalf).mpr hw) hn.2
    have h3 := congrArg (half m * ·) h2
    simp only [Nat.mul_add] at h3
    have := Nat.mod_add_div x (half m)
    have := Nat.mod_add_div y (half m)
    have := Nat.mod_add_div z (half m)
    have := Nat.mod_add_div w (half m)
    omega

end AbelianSidon
end


noncomputable section
namespace AbelianSidon
open Finset
open scoped Classical

variable {m n p q u x y a b k s t h r : ℕ}
variable {G H K J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] [AddCommGroup J]
variable {l l' : List ℕ}

lemma quadratic {K : Type} [Field K] {x y z w : K} (h2 : (2:K) ≠ 0)
    (h : x+y=z+w) (hh : x^2+y^2=z^2+w^2) :
    (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
  have H : 2*((x-z)*(x-w)) = 0 := by
    linear_combination (x-y-z-w)*h + hh
  rcases mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left h2) with he|he
  · have hv := sub_eq_zero.mp he
    rw [hv] at h
    exact .inl ⟨hv,add_left_cancel h⟩
  have hv := sub_eq_zero.mp he
  rw [hv,add_comm z w] at h
  exact .inr ⟨hv,add_left_cancel h⟩

def et (p x : ℕ) := (2*p)*x + (x*x)%p

lemma et_bound (hx : x < p) : et p x < 2*p^2 := by
  have := Nat.mod_lt (x*x) (by omega : 0 < p)
  unfold et
  nlinarith

lemma et_unique (hp : 2 < p) [Fact p.Prime] (a b c d : Fin p)
    (h : et p a + et p b = et p c + et p d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  let f (i : Fin p) := (i.val*i.val)%p
  have hmod (i : Fin p) : f i < p := Nat.mod_lt _ (by omega)
  have hb1 : f a + f b < 2*p := by have := hmod a; have := hmod b; omega
  have hb2 : f c + f d < 2*p := by have := hmod c; have := hmod d; omega
  have he : a.val+b.val = c.val+d.val ∧ f a + f b = f c + f d := by
    have h0 : 2*p*(a.val+b.val) + (f a+f b) = 2*p*(c.val+d.val) + (f c+f d) := by
      unfold f
      unfold et at h
      linarith
    have h1 := congrArg (· % (2*p)) h0
    rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hb1,Nat.mod_eq_of_lt hb2] at h1
    rw [h1] at h0
    exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h0),h1⟩
  let F (i : Fin p) := (i.val:ZMod p)
  have hf : Function.Injective F := by
    intro i j hij
    have he := congrArg ZMod.val hij
    unfold F at he
    rw [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] at he
    exact Fin.ext he
  have h1 : F a + F b = F c + F d := by unfold F; rw [← Nat.cast_add, ← Nat.cast_add, he.1]
  have hsq (i : Fin p) : F i ^ 2 = (f i : ZMod p) := by
    unfold F f
    rw [sq,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
    exact (Nat.mod_mod _ _).symm
  have h2 : F a ^ 2 + F b ^ 2 = F c ^ 2 + F d ^ 2 := by
    simp only [hsq,← Nat.cast_add,he.2]
  have hh : (2:ZMod p) ≠ 0 := by
    have hx := ZMod.val_natCast_of_lt hp
    norm_num at hx
    intro he'
    rw [he'] at hx
    simp at hx
  rcases quadratic hh h1 h2 with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact .inl ⟨hf hx,hf hy⟩
  exact .inr ⟨hf hx,hf hy⟩

lemma singleton_sidon (a : G) : Sidon {a} := by
  simp [Sidon]

lemma of_chart (hc : Chart G n) : ∃ S : Finset G, Sidon S ∧ n ≤ 32*S.card^2 := by
  by_cases hh : n < 32
  · exact ⟨{0},singleton_sidon _,by simpa using hh.le⟩
  let t := Nat.sqrt (n/2)
  have h1 : t^2 ≤ n/2 := Nat.sqrt_le' _
  have h2 : n/2 < (t+1)^2 := Nat.lt_succ_sqrt' _
  have ht : 4 ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_left (show t+1 ≤ 4 by omega) 2
    omega
  obtain ⟨p,hp,hu,hv⟩ := Nat.exists_prime_lt_and_le_two_mul (t/2) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f,hf⟩ := hc
  have he (i : Fin p) : et p i < n := by
    have hq : p ≤ t := by omega
    exact (et_bound i.isLt).trans_le (by have := Nat.pow_le_pow_left hq 2; omega)
  have hg : Rigid (fun i : Fin p => f (et p i)) :=
    fun a b c d h => et_unique (by omega) a b c d (hf _ (he _) _ (he _) _ (he _) _ (he _) h)
  obtain ⟨S,hS,hm⟩ := rigid_set hg
  rw [Fintype.card_fin] at hm
  refine ⟨S,hS,?_⟩
  have hp' : t+1 ≤ 2*p := by omega
  have h3 := Nat.pow_le_pow_left hp' 2
  rw [Nat.mul_pow] at h3
  rw [hm]
  omega

end AbelianSidon
end

/-! # III. Passing from a quotient and a vector space to the group -/

noncomputable section
namespace AbelianSidon
open Finset
open scoped Classical

variable {m n p q u x y a b k s t h r : ℕ}
variable {G H K J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] [AddCommGroup J]
variable {l l' : List ℕ}

abbrev Vec (p k : ℕ) := Fin k → ZMod p

/-- A labelling by cosets. Once the labels are matched, the residual equality is linear. -/
def Fibres (G H : Type) [AddCommGroup G] [AddCommGroup H] (p t : ℕ) : Prop :=
  ∃ f : H → Vec p t → G,
    (∀ a b c d x y z w, f a x + f b y = f c z + f d w → a+b = c+d) ∧
    (∀ a b x y z w, f a x + f b y = f a z + f b w → x+y = z+w)

def slot {m p : ℕ} [NeZero m] [NeZero p] (a : ZMod m) (x : ZMod p) : ZMod (m*p) :=
  ↑(a.val + m*x.val)

lemma slot_base [NeZero m] [NeZero p] {a b c d : ZMod m} {x y z w : ZMod p}
    (h : slot a x + slot b y = slot c z + slot d w) : a+b = c+d := by
  let π := ZMod.castHom (dvd_mul_right m p) (ZMod m)
  have he (a : ZMod m) (x : ZMod p) : π (slot a x) = a := by
    unfold slot
    rw [map_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,ZMod.natCast_zmod_val]
  simpa only [map_add,he] using congrArg π h

lemma slot_residue [NeZero m] [NeZero p] {a b : ZMod m} {x y z w : ZMod p}
    (h : slot a x + slot b y = slot a z + slot b w) : x+y = z+w := by
  unfold slot at h
  simp only [Nat.cast_add,Nat.cast_mul] at h
  rw [add_add_add_comm,add_add_add_comm (a.val:ZMod (m*p)) _ (b.val:ZMod (m*p))] at h
  have h' := add_left_cancel h
  rw [← mul_add,← mul_add,← Nat.cast_add,← Nat.cast_add,← Nat.cast_mul,← Nat.cast_mul,
     ZMod.natCast_eq_natCast_iff] at h'
  have he : x.val+y.val ≡ z.val+w.val [MOD p] :=
    Nat.ModEq.mul_left_cancel' (NeZero.ne m) h'
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  simpa using hh

lemma Fibres.keep (h : Fibres G H p t) (m : ℕ) : Fibres (ZMod m × G) (ZMod m × H) p t := by
  obtain ⟨f,hf,hs⟩ := h
  refine ⟨fun a x => (a.1, f a.2 x),?_,?_⟩
  · intro a b c d x y z w he
    exact Prod.ext (congrArg (Prod.fst (β:=G)) he) (hf _ _ _ _ _ _ _ _ (congrArg Prod.snd he))
  intro a b x y z w he
  exact hs _ _ _ _ _ _ (congrArg Prod.snd he)

lemma Fibres.take (h : Fibres G H p t) (m : ℕ) [NeZero m] [NeZero p] :
    Fibres (ZMod (m*p) × G) (ZMod m × H) p (t+1) := by
  obtain ⟨f,hf,hs⟩ := h
  refine ⟨fun a x => (slot a.1 (x 0), f a.2 (fun i => x i.succ)),?_,?_⟩
  · intro a b c d x y z w he
    exact Prod.ext (slot_base (congrArg Prod.fst he))
      (hf _ _ _ _ _ _ _ _ (congrArg Prod.snd he))
  intro a b x y z w he
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact slot_residue (congrArg Prod.fst he)
  exact congrFun (hs _ _ _ _ _ _ (congrArg Prod.snd he)) j

lemma Fibres.move (h : Fibres G H p t) (e : K ≃+ G) : Fibres K H p t := by
  obtain ⟨f,hf,hs⟩ := h
  refine ⟨fun a x => e.symm (f a x),?_,?_⟩
  · intro a b c d x y z w he
    exact hf a b c d x y z w (e.symm.injective (by rw [map_add,map_add]; exact he))
  intro a b x y z w he
  exact hs a b x y z w (e.symm.injective (by rw [map_add,map_add]; exact he))

end AbelianSidon
end


noncomputable section
namespace AbelianSidon
open Finset
open scoped Classical

variable {m n p q u x y a b k s t h r : ℕ}
variable {G H K J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] [AddCommGroup J]
variable {l l' : List ℕ}

def reduced (p m : ℕ) := if p ∣ m then m/p else m
def mult (p m : ℕ) := if p ∣ m then p else 1
def dropLayer (p : ℕ) (l : List ℕ) := l.map (reduced p)
def mass (p : ℕ) (l : List ℕ) := (l.map (mult p)).prod

lemma mass_cons : mass p (m::l) = mult p m * mass p l := by simp [mass]
lemma drop_cons : dropLayer p (m::l) = reduced p m :: dropLayer p l := rfl

lemma recover (p m : ℕ) : reduced p m * mult p m = m := by
  unfold reduced mult
  split
  · exact Nat.div_mul_cancel ‹_›
  rw [mul_one]

lemma reduced_pos (p : ℕ) (hm : 0 < m) : 0 < reduced p m := by
  have h := recover p m
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,zero_mul] at h
  omega

lemma drop_pos (p : ℕ) (h : ∀ x ∈ l, 0 < x) : ∀ x ∈ dropLayer p l, 0 < x := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact reduced_pos _ (h a ha)

lemma Model.peel (hf : Model l G) (h : ∀ x ∈ l, 0 < x) (p : ℕ) [NeZero p] :
    ∃ H : Type, ∃ _ : AddCommGroup H, ∃ t : ℕ, Model (dropLayer p l) H ∧
      Fibres G H p t ∧ mass p l = p^t := by
  induction l generalizing G with
  | nil =>
    have : Subsingleton G := hf
    exact ⟨G,_,0,hf,⟨fun a _ => a,fun _ _ _ _ _ _ _ _ h => h,
      fun _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩,by simp [mass]⟩
  | cons m l ih =>
    obtain ⟨K,_,hk,⟨e⟩⟩ := hf
    rw [List.forall_mem_cons] at h
    obtain ⟨H,_,t,hH,hs,he⟩ := ih hk h.2
    rw [drop_cons,mass_cons,he]
    have hnew := cons_model (m:=reduced p m) hH (AddEquiv.refl _)
    by_cases hd : p ∣ m
    · have hu : NeZero (reduced p m) := ⟨(reduced_pos _ h.1).ne'⟩
      have hm : reduced p m * p = m := by simpa [mult,hd] using recover p m
      let f := (ZMod.ringEquivCongr hm.symm).toAddEquiv.prodCongr (AddEquiv.refl K)
      exact ⟨_,_,t+1,hnew,(hs.take (reduced p m)).move (e.trans f),
        by rw [mult,if_pos hd,pow_succ']⟩
    rw [reduced,if_neg hd] at hnew ⊢
    exact ⟨_,_,t,hnew,(hs.keep m).move e,by simp [mult,hd]⟩

lemma Fibres.transport {X : Type} {f : X → Vec p t × Vec p s} (h : Fibres G H p t)
    (hf : Rigid f) {S : Finset H} (hS : Sidon S) (he : p^s ≤ S.card) [NeZero p] :
    ∃ g : X → G, Rigid g := by
  have hc : Fintype.card (Vec p s) ≤ Fintype.card S := by
    rw [Fintype.card_coe,Fintype.card_fun,ZMod.card,Fintype.card_fin]
    exact he
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hc
  let label (x : X) := (i (f x).2).val
  have mem (x : X) : label x ∈ S := (i (f x).2).property
  have eq (x y : X) (hxy : label x = label y) : (f x).2 = (f y).2 :=
    i.injective (Subtype.ext hxy)
  obtain ⟨ψ,hψ,hk⟩ := h
  let g (x : X) := ψ (label x) (f x).1
  have matching (a b c d : X) (hg : g a + g b = g c + g d)
      (ha : label a = label c) (hb : label b = label d) :
      (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
    apply hf
    apply Prod.ext
    · unfold g at hg
      rw [← ha,← hb] at hg
      exact hk _ _ _ _ _ _ hg
    simp only [Prod.snd_add,eq _ _ ha,eq _ _ hb]
  refine ⟨g,?_⟩
  intro a b c d hg
  have hl : label a + label b = label c + label d := hψ _ _ _ _ _ _ _ _ hg
  rcases hS _ (mem a) _ (mem b) _ (mem c) _ (mem d) hl with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact matching _ _ _ _ hg ha hb
  exact (matching a b d c (by rw [add_comm (g d)]; exact hg) ha hb).symm

end AbelianSidon
end

/-! # IV. The parabola and two iterations -/

noncomputable section
namespace AbelianSidon
open Finset
open scoped Classical

variable {m n p q u x y a b k s t h r : ℕ}
variable {G H K J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] [AddCommGroup J]
variable {l l' : List ℕ}

lemma vec_bound (p t s : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ S : Finset (Vec p t × Vec p s), Sidon S ∧ p^(t+s) ≤ p*S.card^2 := by
  let k := (t+s)/2
  by_cases hk : k = 0
  · refine ⟨{0},singleton_sidon _,?_⟩
    rw [card_singleton,one_pow,mul_one]
    have e : t+s = 0 ∨ t+s = 1 := by unfold k at hk; omega
    rcases e with h|h <;> rw [h] <;> simp; omega
  let K := GaloisField p k
  have h2 : (2 : K) ≠ 0 := by
    rw [← Nat.cast_ofNat (R:=K) (n:=2),Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  have hdim : Module.finrank (ZMod p) ((K × K) × Vec p (t+s-2*k)) =
      Module.finrank (ZMod p) (Vec p t × Vec p s) := by
    simp only [K,Vec,Module.finrank_prod,Module.finrank_fin_fun,GaloisField.finrank p hk]
    unfold k
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hdim
  have hq : Rigid (fun x : K => e ((x,x^2),0)) := by
    intro a b c d h
    rw [← map_add,← map_add] at h
    have he := e.injective h
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at he
    exact quadratic h2 he.1.1 he.1.2
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨S,hS,he⟩ := rigid_set hq
  refine ⟨S,hS,?_⟩
  have hcard : Fintype.card K = p^k := Nat.card_eq_fintype_card.symm.trans (GaloisField.card p k hk)
  rw [he,hcard,← pow_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by unfold k; omega)

end AbelianSidon
end


noncomputable section
namespace AbelianSidon
open Finset
open scoped Classical

variable {m n p q u x y a b k s t h r : ℕ}
variable {G H K J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] [AddCommGroup J]
variable {l l' : List ℕ}

lemma Sidon.rigid {S : Finset G} (hs : Sidon S) : Rigid (fun x : S => x.val) := by
  intro a b c d he
  rcases hs a a.property b b.property c c.property d d.property he with
    ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact .inl ⟨Subtype.ext h1,Subtype.ext h2⟩
  exact .inr ⟨Subtype.ext h1,Subtype.ext h2⟩

lemma Fibres.lift (h : Fibres G H p t) [Fact p.Prime] (hp : 2 < p)
    {B : Finset H} (hb : Sidon B) :
    ∃ S : Finset G, Sidon S ∧ p^t * B.card ≤ p^2*S.card^2 := by
  by_cases h0 : B.card = 0
  · exact ⟨{0},singleton_sidon _,by simp [h0]⟩
  let s := Nat.log p B.card
  have he : p^s ≤ B.card := Nat.pow_log_le_self p h0
  have hf : B.card < p^(s+1) := Nat.lt_pow_succ_log_self (by omega) _
  obtain ⟨V,hV,hc⟩ := vec_bound p t s hp
  obtain ⟨g,hg⟩ := h.transport hV.rigid hb he
  obtain ⟨S,hS,hcard⟩ := rigid_set hg
  rw [Fintype.card_coe] at hcard
  refine ⟨S,hS,?_⟩
  calc
    _ ≤ p^t*p^(s+1) := Nat.mul_le_mul_left _ hf.le
    _ = p*p^(t+s) := by rw [← pow_add,← pow_succ', add_assoc]
    _ ≤ p*(p*V.card^2) := Nat.mul_le_mul_left _ hc
    _ = _ := by rw [hcard,sq p,mul_assoc]

def stageOne (p : ℕ) (l : List ℕ) := mass p l ^ 2 * width (dropLayer p l)
def stageTwo (p : ℕ) (l : List ℕ) := mass p l ^ 4 * stageOne p (dropLayer p l)

lemma Model.once (h : Model l G) (hl : ∀ x ∈ l, 0 < x) [Fact p.Prime] (hp : 2 < p) :
    ∃ S : Finset G, Sidon S ∧ stageOne p l ≤ 32*p^4*S.card^4 := by
  obtain ⟨H,_,t,hH,hf,he⟩ := h.peel hl p
  obtain ⟨B,hb,hc⟩ := of_chart (hH.chart (drop_pos p hl))
  obtain ⟨S,hS,hs⟩ := hf.lift hp hb
  refine ⟨S,hS,?_⟩
  unfold stageOne
  rw [he]
  calc
    _ ≤ (p^t)^2 * (32*B.card^2) := Nat.mul_le_mul_left _ hc
    _ = 32 * (p^t * B.card)^2 := by ring
    _ ≤ 32 * (p^2 * S.card^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = _ := by ring

lemma Model.twice (h : Model l G) (hl : ∀ x ∈ l, 0 < x) [Fact p.Prime] (hp : 2 < p) :
    ∃ S : Finset G, Sidon S ∧ stageTwo p l ≤ 32*p^12*S.card^8 := by
  obtain ⟨H,_,t,hH,hf,he⟩ := h.peel hl p
  obtain ⟨B,hb,hc⟩ := hH.once (drop_pos p hl) hp
  obtain ⟨S,hS,hs⟩ := hf.lift hp hb
  refine ⟨S,hS,?_⟩
  unfold stageTwo
  rw [he]
  calc
    _ ≤ (p^t)^4 * (32*p^4*B.card^4) := Nat.mul_le_mul_left _ hc
    _ = 32*p^4 * (p^t * B.card)^4 := by ring
    _ ≤ 32*p^4 * (p^2 * S.card^2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = _ := by ring

end AbelianSidon
end

/-! # V. A multiplicative inequality for a cyclic factor -/

noncomputable section
namespace AbelianSidon
open Finset
open scoped Classical

variable {m n p q u x y a b k s t h r : ℕ}
variable {G H K J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] [AddCommGroup J]
variable {l l' : List ℕ}

def coeff (p m : ℕ) :=
  half m ^ 131 * (mult p m ^ 2 * half (reduced p m)) ^ 16 *
    (mult p m ^ 4 * (mult p (reduced p m) ^ 2 * half (reduced p (reduced p m)))) ^ 3

def score (p : ℕ) (l : List ℕ) := width l ^ 131 * stageOne p l ^ 16 * stageTwo p l ^ 3

lemma score_cons (p m : ℕ) (l : List ℕ) :
    score p (m::l) = coeff p m * score p l := by
  simp only [score,coeff,stageTwo,stageOne,mass_cons,drop_cons,width_cons]
  ring

lemma half_ineq (m : ℕ) : m ≤ 2*half m := by unfold half; omega

lemma factor_large (hp : 3 ≤ p) (hd : p ∣ m) (hm : 25 ≤ m) :
    m^126 ≤ coeff p m := by
  let y := reduced p m
  let z := reduced p y
  let q := mult p y
  have he : mult p m = p := by rw [mult,if_pos hd]
  have hm' : y * p = m := by simpa only [he] using recover p m
  have hq : 1 ≤ q := by unfold q mult; split <;> omega
  have hz : z*q = y := recover p y
  have ha : m ≤ 2*half m := half_ineq _
  have hb : m ≤ 2*half y * p := hm' ▸ Nat.mul_le_mul_right _ (half_ineq _)
  have hc : m ≤ 2*half z * q * p := by
    calc
      _ = y*p := hm'.symm
      _ = z*q*p := by rw [hz]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (half_ineq _))
  have hh : 2^150 ≤ m^24 * p^25 * q^3 := by
    have h0 : 2^150 ≤ 25^24 * 3^25 * 1^3 := by decide
    exact h0.trans (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_left hm _) (Nat.pow_le_pow_left hp _)) (Nat.pow_le_pow_left hq _))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m^24 by positivity)
  calc
    m^24 * m^126 = m^131 * m^16 * m^3 := by ring
    _ ≤ (2*half m)^131 * (2*half y*p)^16 * (2*half z*q*p)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ha _) (Nat.pow_le_pow_left hb _))
        (Nat.pow_le_pow_left hc _)
    _ = 2^150 * (half m ^ 131 * half y ^ 16 * half z ^ 3 * p^19 * q^3) := by ring
    _ ≤ m^24 * p^25 * q^3 * (half m ^ 131 * half y ^ 16 * half z ^ 3 * p^19 * q^3) :=
      Nat.mul_le_mul_right _ hh
    _ = m^24 * coeff p m := by
      unfold coeff
      rw [he]
      change _ = m^24 * (half m ^ 131 * (p ^ 2 * half y) ^ 16 *
        (p ^ 4 * (q ^ 2 * half z)) ^ 3)
      ring

lemma factor_all (hpr : p = 3 ∨ p = 5 ∨ p = 7) (hm : Odd m) (hd : p ∣ m) :
    m^126 ≤ coeff p m := by
  by_cases hx : 25 ≤ m
  · exact factor_large (by omega) hd hx
  have ho := Nat.odd_iff.mp hm
  rcases hpr with rfl|rfl|rfl
  · have : m = 3 ∨ m = 9 ∨ m = 15 ∨ m = 21 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide
  · have : m = 5 ∨ m = 15 := by omega
    rcases this with rfl|rfl <;> decide
  have : m = 7 ∨ m = 21 := by omega
  rcases this with rfl|rfl <;> decide

lemma score_le (hp : p = 3 ∨ p = 5 ∨ p = 7) (ho : ∀ m ∈ l, Odd m)
    (hd : ∀ m ∈ l, p ∣ m) : l.prod^126 ≤ score p l := by
  induction l with
  | nil => simp [score,stageOne,stageTwo,width,dropLayer,mass]
  | cons m l ih =>
    rw [List.forall_mem_cons] at ho hd
    rw [score_cons,List.prod_cons,mul_pow]
    exact Nat.mul_le_mul (factor_all hp ho.1 hd.1) (ih ho.2 hd.2)

end AbelianSidon
end

/-! # VI. Uniform estimates and the odd-order theorem -/

noncomputable section
namespace AbelianSidon
open Finset
open scoped Classical

variable {m n p q u x y a b k s t h r : ℕ}
variable {G H K J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] [AddCommGroup J]
variable {l l' : List ℕ}

lemma half_large (hm : 9 ≤ m) (ho : Odd m) : m^18 ≤ half m ^ 25 := by
  by_cases hx : m < 12
  · have := Nat.odd_iff.mp ho
    have h : m = 9 ∨ m = 11 := by omega
    rcases h with rfl|rfl <;> decide
  have hb : 2^25 ≤ m^7 := (show 2^25 ≤ 12^7 by decide).trans
    (Nat.pow_le_pow_left (by omega) _)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m^7 by positivity)
  calc
    m^7*m^18 = m^25 := by ring
    _ ≤ (2*half m)^25 := Nat.pow_le_pow_left (half_ineq _) _
    _ = 2^25*half m^25 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ hb

lemma width_large (h : ∀ a ∈ l, 9 ≤ a) (ho : ∀ a ∈ l, Odd a) :
    l.prod^18 ≤ width l ^ 25 := by
  induction l with
  | nil => simp [width]
  | cons m l ih =>
    rw [List.forall_mem_cons] at h ho
    rw [List.prod_cons,width_cons,mul_pow,mul_pow]
    exact Nat.mul_le_mul (half_large h.1 ho.1) (ih h.2 ho.2)

lemma three_sets {A B C : Finset G} (ha : Sidon A) (hb : Sidon B) (hc : Sidon C) :
    ∃ S : Finset G, Sidon S ∧ A.card ≤ S.card ∧ B.card ≤ S.card ∧ C.card ≤ S.card := by
  rcases le_total A.card B.card with h|h
  · rcases le_total B.card C.card with k|k
    · exact ⟨C,hc,h.trans k,k,le_rfl⟩
    exact ⟨B,hb,h,le_rfl,k⟩
  rcases le_total A.card C.card with k|k
  · exact ⟨C,hc,k,h.trans k,le_rfl⟩
  exact ⟨A,ha,le_rfl,h,k⟩

theorem three_bounds (h : Model l G) (hl : ∀ m ∈ l, 0 < m)
    [Fact p.Prime] (hp : 2 < p) :
    ∃ S : Finset G, Sidon S ∧ width l ≤ 32*S.card^2 ∧
      stageOne p l ≤ 32*p^4*S.card^4 ∧ stageTwo p l ≤ 32*p^12*S.card^8 := by
  obtain ⟨A,ha,ha'⟩ := of_chart (h.chart hl)
  obtain ⟨B,hb,hb'⟩ := h.once hl hp
  obtain ⟨C,hc,hc'⟩ := h.twice hl hp
  obtain ⟨S,hs,h1,h2,h3⟩ := three_sets ha hb hc
  exact ⟨S,hs,ha'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)),
    hb'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)),
    hc'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _))⟩

set_option exponentiation.threshold 512 in
lemma scale_score (hp : p ≤ 8) (h1 : width l ≤ 32*m^2)
    (h2 : stageOne p l ≤ 32*p^4*m^4) (h3 : stageTwo p l ≤ 32*p^12*m^8) :
    score p l ≤ (8*m)^350 := by
  calc
    _ ≤ (32*m^2)^131 * (32*p^4*m^4)^16 * (32*p^12*m^8)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _))
        (Nat.pow_le_pow_left h3 _)
    _ = 32^150 * p^100 * m^350 := by ring
    _ ≤ 32^150 * 8^100 * m^350 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))
    _ = _ := by ring

set_option exponentiation.threshold 512 in
lemma has_small (h : Model l G) (hl : ∀ m ∈ l, 0 < m) (ho : ∀ m ∈ l, Odd m)
    (hp : p = 3 ∨ p = 5 ∨ p = 7) (hd : ∀ m ∈ l, p ∣ m) :
    ∃ S : Finset G, Sidon S ∧ l.prod^9 ≤ (8*S.card)^25 := by
  have hpr : Fact p.Prime := ⟨by rcases hp with rfl|rfl|rfl <;> decide⟩
  obtain ⟨S,hs,h1,h2,h3⟩ := three_bounds (p:=p) h hl (by omega)
  refine ⟨S,hs,?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 14 ≠ 0)).mp
  rw [← pow_mul,← pow_mul]
  exact (score_le hp ho hd).trans (scale_score (by omega) h1 h2 h3)

lemma no_small (h : Model l G) (hl : ∀ m ∈ l, 9 ≤ m) (ho : ∀ m ∈ l, Odd m) :
    ∃ S : Finset G, Sidon S ∧ l.prod^9 ≤ (8*S.card)^25 := by
  obtain ⟨S,hs,hc⟩ := of_chart (h.chart (fun m hm => by have := hl m hm; omega))
  refine ⟨S,hs,?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,← pow_mul,show 25*2 = 2*25 by decide,pow_mul (8*S.card)]
  exact (width_large hl ho).trans (Nat.pow_le_pow_left
    (hc.trans (by nlinarith : 32*S.card^2 ≤ (8*S.card)^2)) 25)

theorem odd_order (G : Type) [AddCommGroup G] [Finite G] (hn : Odd (Nat.card G)) :
    ∃ S : Finset G, Sidon S ∧ (Nat.card G)^9 ≤ (8*S.card)^25 := by
  obtain ⟨l,hl,h,ht⟩ := shortest G
  have hpos (m) (hm : m ∈ l) : 0 < m := Nat.zero_lt_of_lt (hl m hm)
  rw [h.size hpos] at hn ⊢
  have ho (m) (hm : m ∈ l) : Odd m := odd_factor hn hm
  by_cases hl' : ∀ m ∈ l, 9 ≤ m
  · exact no_small h hl' ho
  push Not at hl'
  obtain ⟨p,hp,hp'⟩ := hl'
  have ht' := Nat.odd_iff.mp (ho _ hp)
  have h1 := hl p hp
  have hpr : p = 3 ∨ p = 5 ∨ p = 7 := by omega
  exact has_small h hpos ho hpr (ht p hp (by rcases hpr with rfl|rfl|rfl <;> decide))

end AbelianSidon
end

/-! # VII. A lifting inequality for an arbitrary elementary subgroup -/

noncomputable section
namespace AbelianSidon
open Finset
open scoped Classical

variable {m n p q u x y a b k s t h r : ℕ}
variable {G H K J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] [AddCommGroup J]
variable {l l' : List ℕ}

theorem quotient_fibres (U : AddSubgroup G) (e : Vec p t ≃+ U) :
    Fibres G (G ⧸ U) p t := by
  let π := QuotientAddGroup.mk' U
  have hh (a : G ⧸ U) : ∃ x : G, π x = a := QuotientAddGroup.mk'_surjective U a
  choose b hb using hh
  let j : Vec p t →+ G := U.subtype.comp e.toAddMonoidHom
  have hj : Function.Injective j := U.subtype_injective.comp e.injective
  have hz (x : Vec p t) : π (j x) = 0 :=
    (QuotientAddGroup.eq_zero_iff (N:=U) (j x)).mpr (e x).property
  refine ⟨fun a x => b a + j x,?_,?_⟩
  · intro a b' c d x y z w he
    have h1 := congrArg π he
    simp only [map_add,hz,add_zero] at h1
    simpa only [hb] using h1
  intro a b' x y z w he
  change b a + j x + (b b' + j y) = b a + j z + (b b' + j w) at he
  rw [add_add_add_comm,add_add_add_comm (b a) (j z)] at he
  exact hj (by rw [map_add,map_add]; exact add_left_cancel he)

/-- The subgroup need not have a complement. -/
theorem lift_quotient (U : AddSubgroup G) [Fact p.Prime] (hp : 2 < p)
    (e : Vec p t ≃+ U) {B : Finset (G ⧸ U)} (hb : Sidon B) :
    ∃ S : Finset G, Sidon S ∧ Nat.card U * B.card ≤ p^2*S.card^2 := by
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card,Fintype.card_fin]
  exact (quotient_fibres U e).lift hp hb

end AbelianSidon
end

/-! # Dependency reports -/
#print axioms AbelianSidon.Sidon
#print axioms AbelianSidon.Rigid
#print axioms AbelianSidon.Rigid.inj
#print axioms AbelianSidon.rigid_set
#print axioms AbelianSidon.Model
#print axioms AbelianSidon.cons_model
#print axioms AbelianSidon.Model.move
#print axioms AbelianSidon.Model.swap
#print axioms AbelianSidon.Model.rearrange
#print axioms AbelianSidon.Model.combine
#print axioms AbelianSidon.Model.size
#print axioms AbelianSidon.model_pi
#print axioms AbelianSidon.model_exists
#print axioms AbelianSidon.shortest
#print axioms AbelianSidon.odd_factor
#print axioms AbelianSidon.half
#print axioms AbelianSidon.width
#print axioms AbelianSidon.width_cons
#print axioms AbelianSidon.width_pos
#print axioms AbelianSidon.Chart
#print axioms AbelianSidon.low_digits
#print axioms AbelianSidon.Model.chart
#print axioms AbelianSidon.quadratic
#print axioms AbelianSidon.et
#print axioms AbelianSidon.et_bound
#print axioms AbelianSidon.et_unique
#print axioms AbelianSidon.singleton_sidon
#print axioms AbelianSidon.of_chart
#print axioms AbelianSidon.Vec
#print axioms AbelianSidon.Fibres
#print axioms AbelianSidon.slot
#print axioms AbelianSidon.slot_base
#print axioms AbelianSidon.slot_residue
#print axioms AbelianSidon.Fibres.keep
#print axioms AbelianSidon.Fibres.take
#print axioms AbelianSidon.Fibres.move
#print axioms AbelianSidon.reduced
#print axioms AbelianSidon.mult
#print axioms AbelianSidon.dropLayer
#print axioms AbelianSidon.mass
#print axioms AbelianSidon.mass_cons
#print axioms AbelianSidon.drop_cons
#print axioms AbelianSidon.recover
#print axioms AbelianSidon.reduced_pos
#print axioms AbelianSidon.drop_pos
#print axioms AbelianSidon.Model.peel
#print axioms AbelianSidon.Fibres.transport
#print axioms AbelianSidon.vec_bound
#print axioms AbelianSidon.Sidon.rigid
#print axioms AbelianSidon.Fibres.lift
#print axioms AbelianSidon.stageOne
#print axioms AbelianSidon.stageTwo
#print axioms AbelianSidon.Model.once
#print axioms AbelianSidon.Model.twice
#print axioms AbelianSidon.coeff
#print axioms AbelianSidon.score
#print axioms AbelianSidon.score_cons
#print axioms AbelianSidon.half_ineq
#print axioms AbelianSidon.factor_large
#print axioms AbelianSidon.factor_all
#print axioms AbelianSidon.score_le
#print axioms AbelianSidon.half_large
#print axioms AbelianSidon.width_large
#print axioms AbelianSidon.three_sets
#print axioms AbelianSidon.three_bounds
#print axioms AbelianSidon.scale_score
#print axioms AbelianSidon.has_small
#print axioms AbelianSidon.no_small
#print axioms AbelianSidon.odd_order
#print axioms AbelianSidon.quotient_fibres
#print axioms AbelianSidon.lift_quotient
