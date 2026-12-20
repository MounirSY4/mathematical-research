/-
Distinct summands in sparse additive bases.
Mounir Sy directed this work with OpenAI Codex.
20 December 2026. Reference for comparison: Yi Yu, aiXiv:2612.00771.
The two definitions in Erdos338 follow the Formal Conjectures project.
https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/ErdosProblems/338.lean
-/
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

open Finset
open scoped Pointwise Classical

noncomputable section
namespace Domino

abbrev ZSet := Finset ℤ

/-- The starts of directed segments of length d in W. -/
def starts (W : ZSet) (d : ℤ) : ZSet :=
  W.filter (fun x => x + d ∈ W)

/-- A difference used at least a 1/C fraction of the time. -/
def pop (W : ZSet) (C : ℕ) : ZSet :=
  (W - W).filter (fun d => W.card ≤ C * (starts W d).card)

lemma mem_starts {W : ZSet} {d w : ℤ} :
    w ∈ starts W d ↔ w ∈ W ∧ w+d ∈ W := by
  simp [starts]

lemma zero_pop {W : ZSet} (hw : W.Nonempty) {C : ℕ} (hc : 0 < C) :
    0 ∈ pop W C := by
  obtain ⟨w,h⟩ := hw
  refine mem_filter.mpr ⟨mem_sub.mpr ⟨w,h,w,h,sub_self _⟩, ?_⟩
  have : starts W 0 = W := by ext; simp [mem_starts]
  rw [this]
  exact Nat.le_mul_of_pos_left _ hc

lemma rect_count {α β : Type} (X : Finset α) (Y : Finset β)
    (P : α → β → Prop) [∀ x y, Decidable (P x y)] :
    ((X ×ˢ Y).filter (fun t => P t.1 t.2)).card =
      ∑ x ∈ X, (Y.filter (P x)).card := by
  simp only [card_filter, sum_product]

lemma swap_count {α β : Type} (X : Finset α) (Y : Finset β)
    (P : α → β → Prop) [∀ x y, Decidable (P x y)] :
    (∑ x ∈ X, (Y.filter (P x)).card) =
      ∑ y ∈ Y, (X.filter (fun x => P x y)).card := by
  simp only [card_filter]
  rw [sum_comm]

lemma pop_bound (W : ZSet) (hw : W.Nonempty) (C : ℕ) :
    (pop W C).card ≤ C * W.card := by
  let P := pop W C
  let R := (P ×ˢ W).filter (fun t => t.2 + t.1 ∈ W)
  have cnt : R.card = ∑ d ∈ P, (starts W d).card :=
    rect_count P W (fun d w => w + d ∈ W)
  have inj : R.card ≤ (W ×ˢ W).card := by
    apply card_le_card_of_injOn (fun t => (t.2,t.2+t.1))
    · intro t ht
      obtain ⟨hs,h⟩ := mem_filter.mp ht
      exact mem_product.mpr ⟨(mem_product.mp hs).2,h⟩
    · intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.1
  rw [card_product] at inj
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hw)
  calc
    P.card * W.card = ∑ _d ∈ P, W.card := by simp
    _ ≤ ∑ d ∈ P, C * (starts W d).card :=
      sum_le_sum fun d hd => (mem_filter.mp hd).2
    _ = C * R.card := by rw [cnt, mul_sum]
    _ ≤ C * W.card * W.card := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ inj

/-- A three-term sum-difference bound, in integer form. -/
lemma three_bound (B : ZSet) (hb : B.Nonempty) :
    (B+B-B).card * B.card ^ 2 ≤ (B-B).card ^ 3 := by
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hb B 2 1
  rw [show (2:ℕ) • B = B+B by rw [show (2:ℕ)=Nat.succ 1 by rfl, succ_nsmul, one_nsmul], one_nsmul] at h
  have hp : (0 : ℚ≥0) < B.card := by exact_mod_cast card_pos.mpr hb
  have hh : ((B+B-B).card : ℚ≥0) * B.card ^ 2 ≤ ((B-B).card : ℚ≥0) ^ 3 := by
    calc
      _ ≤ (((B-B).card : ℚ≥0) / B.card) ^ (2 + 1) * B.card * B.card ^ 2 := by
        gcongr
      _ = _ := by rw [show 2+1=(3:ℕ) by rfl, div_pow]; field_simp
  exact_mod_cast hh


/-- For each shift s, these are the neighbours it fails to connect to. -/
def bad (P Q : ZSet) (s : ℤ) : ZSet := P.filter (fun r => s-r ∉ Q)

def clean (W P Q : ZSet) (v : ℤ) (H K : ℕ) : ZSet :=
  (W-W).filter (fun s => v+s ∈ W ∧ 4*K*(bad P Q s).card ≤ H)

lemma small_diff (B P Q : ZSet) (H K : ℕ) (hp : H ≤ K*P.card)
    (good : ∀ s ∈ B, 4*K*(bad P Q s).card ≤ H) :
    (B-B).card * H ≤ 2*K*Q.card^2 := by
  let fibres (t : ℤ) := (Q ×ˢ Q).filter (fun p => p.1-p.2 = t)
  have bound (t : ℤ) (ht : t ∈ B-B) : H ≤ 2*K*(fibres t).card := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp ht
    let R := (bad P Q x) ∪ (bad P Q y)
    have hj : (P \ R).card ≤ (fibres (x-y)).card := by
      apply card_le_card_of_injOn (fun r => (x-r,y-r))
      · intro r hr
        obtain ⟨hr,hnot⟩ := mem_sdiff.mp hr
        have hc (z : ℤ) (hz : bad P Q z ⊆ R) : z-r ∈ Q := by
          by_contra hh
          exact hnot (hz (mem_filter.mpr ⟨hr,hh⟩))
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hc x subset_union_left,
          hc y subset_union_right⟩, show x-r-(y-r) = x-y by omega⟩
      · intro a _ b _ h
        have e : x - a = x - b := congrArg Prod.fst h
        omega
    have hsub : P ⊆ P \ R ∪ R := by
      intro r hr
      by_cases hh : r ∈ R
      · exact mem_union_right _ hh
      exact mem_union_left _ (mem_sdiff.mpr ⟨hr,hh⟩)
    have c := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add hj (card_union_le _ _)))
    have co := Nat.mul_le_mul_left (4*K) c
    have gx := good x hx
    have gy := good y hy
    nlinarith only [co, hp, gx, gy]
  have cnt : (∑ t ∈ B-B, (fibres t).card) ≤ Q.card^2 := by
    rw [← rect_count (B-B) (Q ×ˢ Q) (fun t p => p.1-p.2 = t)]
    rw [sq, ← card_product]
    apply card_le_card_of_injOn Prod.snd
    · intro p h
      exact (mem_product.mp (mem_filter.mp h).1).2
    · intro p hp' q hq' e
      apply Prod.ext _ e
      exact (mem_filter.mp hp').2.symm.trans
        ((congrArg (fun t : ℤ × ℤ => t.1-t.2) e).trans (mem_filter.mp hq').2)
  calc
    _ = ∑ _t ∈ B-B, H := by simp
    _ ≤ ∑ t ∈ B-B, 2*K*(fibres t).card := sum_le_sum bound
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ cnt


def steps (W H : ZSet) (v : ℤ) : ZSet :=
  H.filter fun r => v+r ∈ W

def keep (W H Q : ZSet) (K : ℕ) (v : ℤ) : ZSet :=
  clean W (steps W H v) Q v H.card K

def rejected (W H Q S : ZSet) (K : ℕ) (v : ℤ) : ZSet :=
  (steps W S v) \ (keep W H Q K v)

lemma few_common (W : ZSet) (s r : ℤ) (L : ℕ) (hn : s-r ∉ pop W L) :
    L * (W.filter (fun v => v+s ∈ W ∧ v+r ∈ W)).card ≤ W.card := by
  let T := W.filter (fun v => v+s ∈ W ∧ v+r ∈ W)
  rcases T.eq_empty_or_nonempty with h|⟨v,hv⟩
  · change L * T.card ≤ _
    simp [h]
  obtain ⟨hs,hr⟩ := (mem_filter.mp hv).2
  have hm : s-r ∈ W-W := mem_sub.mpr ⟨v+s,hs,v+r,hr,by omega⟩
  have hlt : L * (starts W (s-r)).card < W.card :=
    lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hm,h⟩))
  apply le_trans _ hlt.le
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun w => w+r)
  · intro w hw
    obtain ⟨h1,h2⟩ := (mem_filter.mp hw).2
    exact mem_starts.mpr ⟨h2, by rwa [show w+r+(s-r)=w+s by omega]⟩
  · intro x _ y _ h
    exact add_right_cancel h

lemma few_rejected (W H S : ZSet) (K L : ℕ) (hp : H.Nonempty) :
    L * ∑ v ∈ W, (rejected W H (pop W L) S K v).card ≤ 4*K*S.card*W.card := by
  let Q := pop W L
  let hit (v s r : ℤ) := v+s ∈ W ∧ v+r ∈ W ∧ s-r ∉ Q
  have weak (s r : ℤ) : L * (W.filter (fun v => hit v s r)).card ≤ W.card := by
    by_cases he : s-r ∈ Q
    · simp [hit, he]
    simpa only [hit, he, not_false_eq_true, and_true] using few_common W s r L he
  let score (v s : ℤ) := (H.filter fun r => hit v s r).card
  have total : L * (∑ v ∈ W, ∑ s ∈ S, score v s) ≤ S.card*H.card*W.card := by
    rw [sum_comm, mul_sum]
    calc
      _ ≤ ∑ _s ∈ S, ∑ _r ∈ H, W.card := by
        refine sum_le_sum fun s _ => ?_
        dsimp only [score]
        rw [swap_count W H (fun v r => hit v s r), mul_sum]
        exact sum_le_sum fun r _ => weak s r
      _ = _ := by simp [mul_assoc]
  have deficit (v : ℤ) (hv : v ∈ W) :
      (rejected W H Q S K v).card * H.card ≤ 4*K * (∑ s ∈ S, score v s) := by
    let D := rejected W H Q S K v
    have ds : D ⊆ S := fun _ hd => (mem_filter.mp (mem_sdiff.mp hd).1).1
    calc
      D.card * H.card = ∑ _s ∈ D, H.card := by simp
      _ ≤ ∑ s ∈ D, 4*K * score v s := by
        refine sum_le_sum fun s hs => ?_
        obtain ⟨hm,hn⟩ := mem_sdiff.mp hs
        have hw := (mem_filter.mp hm).2
        have hbad : score v s = (bad (steps W H v) Q s).card := by
          unfold score bad steps
          congr 1
          ext r
          simp [hit,hw,and_assoc]
        rw [hbad]
        apply le_of_lt
        apply lt_of_not_ge
        intro h
        exact hn (mem_filter.mpr ⟨mem_sub.mpr ⟨v+s,hw,v,hv,by omega⟩,hw,h⟩)
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum_of_subset ds
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hp)
  have hh := sum_le_sum deficit
  rw [← sum_mul, ← mul_sum] at hh
  calc
    _ = L * ((∑ v ∈ W, (rejected W H Q S K v).card) * H.card) := by rw [mul_assoc]
    _ ≤ L * (4*K*(∑ v ∈ W, ∑ s ∈ S, score v s)) := Nat.mul_le_mul_left _ hh
    _ = 4*K*(L*(∑ v ∈ W, ∑ s ∈ S, score v s)) := by ring
    _ ≤ 4*K*(S.card*H.card*W.card) := Nat.mul_le_mul_left _ total
    _ = _ := by ring


lemma common_mass {α : Type} [DecidableEq α] (W : ZSet) (X : Finset α)
    (S : ℤ → Finset α) (sub : ∀ w, S w ⊆ X) :
    (∑ w ∈ W, (S w).card)^2 ≤ X.card *
        ∑ v ∈ W, ∑ w ∈ W, (S v ∩ S w).card := by
  let N (x : α) := W.filter fun w => x ∈ S w
  have self (v : ℤ) : X.filter (fun x => x ∈ S v) = S v := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨sub v h,h⟩⟩
  have left : (∑ w ∈ W, (S w).card) = ∑ x ∈ X, (N x).card := by
    simpa only [self,N] using swap_count W X (fun w x => x ∈ S w)
  have right : (∑ v ∈ W, ∑ w ∈ W, (S v ∩ S w).card) =
      ∑ x ∈ X, (N x).card ^ 2 := by
    have row (v : ℤ) : (∑ w ∈ W, (S v ∩ S w).card) =
        ∑ x ∈ X, if x ∈ S v then (N x).card else 0 := by
      rw [← sum_filter, self]
      have pair (w : ℤ) : S v ∩ S w = (S v).filter fun x => x ∈ S w := by
        ext; simp
      simp_rw [pair]
      exact swap_count W (S v) (fun w x => x ∈ S w)
    simp_rw [row]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, sq, Nat.cast_id]
  rw [left,right]
  simpa using sum_mul_sq_le_sq_mul_sq X (fun _ => (1:ℕ)) (fun x => (N x).card)

/-- A directed edge at w carries label d and ends at w+d.
The Boolean distinguishes the two orientations. -/
structure System (W D : ZSet) where
  lab : ℤ → ZSet
  sub : ∀ w, lab w ⊆ D
  edge : ∀ w ∈ W, ∀ d ∈ lab w, w+d ∈ W
  unique : ∀ w ∈ W, ∀ d ∈ lab w, ∀ w' ∈ W, ∀ d' ∈ lab w',
    2*w+d = 2*w'+d' → decide (0 ≤ d) = decide (0 ≤ d') → w = w' ∧ d = d'

variable {W D : ZSet}

def cols (G : System W D) (H : ZSet) (w : ℤ) := steps W H w ×ˢ G.lab w

lemma many_cols (G : System W D) (C : ℕ)
    (deg : ∀ w ∈ W, D.card ≤ C*(G.lab w).card) :
    W.card * (pop W C).card * D.card ≤ C^2 * ∑ w ∈ W, (cols G (pop W C) w).card := by
  let H := pop W C
  have rich : W.card * H.card ≤ C*(∑ w ∈ W, (steps W H w).card) := by
    have s : (∑ w ∈ W, (steps W H w).card) = ∑ d ∈ H, (starts W d).card :=
      swap_count W H (fun w d => w+d ∈ W)
    rw [s,mul_sum,mul_comm W.card]
    simpa using (sum_le_sum (s := H) (f := fun _ => W.card)
      (g := fun d => C*(starts W d).card) fun _ h => (mem_filter.mp h).2)
  calc
    _ ≤ C*(∑ w ∈ W, (steps W H w).card)*D.card := Nat.mul_le_mul_right _ rich
    _ = C*(∑ w ∈ W, (steps W H w).card * D.card) := by rw [← sum_mul, mul_assoc]
    _ ≤ C*(∑ w ∈ W, (steps W H w).card * (C*(G.lab w).card)) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun w hw => Nat.mul_le_mul_left _ (deg w hw))
    _ = _ := by
      rw [mul_sum,mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [cols, card_product]
      dsimp [H]
      ring

def loadAt (G : System W D) (H B : ZSet) : ℕ :=
  ∑ w ∈ W, (cols G H w ∩ (B ×ˢ B)).card

lemma overlap_upper (G : System W D) (H Q : ZSet) (K : ℕ) (v : ℤ) (hv : v ∈ W) :
    (∑ w ∈ W, (cols G H v ∩ cols G H w).card) ≤
    loadAt G H (keep W H Q K v) + W.card *
     ((rejected W H Q H K v).card * D.card + H.card * (rejected W H Q D K v).card) := by
  let B := keep W H Q K v
  let X := rejected W H Q H K v ×ˢ D
  let Y := H ×ˢ rejected W H Q D K v
  have bound (w : ℤ) :
      (cols G H v ∩ cols G H w).card ≤ (cols G H w ∩ (B ×ˢ B)).card +
        ((rejected W H Q H K v).card * D.card + H.card * (rejected W H Q D K v).card) := by
    have hs : cols G H v ∩ cols G H w ⊆ (cols G H w ∩ (B ×ˢ B)) ∪ (X ∪ Y) := by
      intro t ht
      obtain ⟨he,hf⟩ := mem_inter.mp ht
      obtain ⟨ha,hb⟩ := mem_product.mp he
      have hx : t.1 ∈ H := (mem_filter.mp ha).1
      have hy := G.sub v hb
      by_cases h1 : t.1 ∈ B
      · by_cases h2 : t.2 ∈ B
        · exact mem_union_left _ (mem_inter.mpr ⟨hf,mem_product.mpr ⟨h1,h2⟩⟩)
        · have hc : t.2 ∈ steps W D v := mem_filter.mpr ⟨hy,G.edge v hv _ hb⟩
          exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨hx,mem_sdiff.mpr ⟨hc,h2⟩⟩))
      exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨ha,h1⟩,hy⟩))
    have h := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le X Y) _))
    simpa only [X,Y,card_product] using h
  have u := sum_le_sum (s := W) fun w _ => bound w
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at u
  exact u


def gain (C : ℕ) := 2*C^4
def nextC (C : ℕ) := 8*(gain C)^2

lemma total_loss (W D H : ZSet) (hp : H.Nonempty) {K : ℕ} (hk : 0 < K) :
    let Q := pop W (8*K^2)
    K * (∑ v ∈ W, W.card *
      ((rejected W H Q H K v).card * D.card + H.card * (rejected W H Q D K v).card))
       ≤ W.card * (W.card * H.card * D.card) := by
  intro Q
  let L := 8*K^2
  let x := ∑ v ∈ W, (rejected W H Q H K v).card
  let y := ∑ v ∈ W, (rejected W H Q D K v).card
  have hx : L*x ≤ 4*K*H.card*W.card := few_rejected W H H K L hp
  have hy : L*y ≤ 4*K*D.card*W.card := few_rejected W H D K L hp
  rw [← mul_sum, sum_add_distrib, ← sum_mul, ← mul_sum]
  change K*(W.card*(x*D.card + H.card*y)) ≤ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*K by positivity)
  calc
    _ = W.card*((L*x)*D.card + H.card*(L*y)) := by unfold L; ring
    _ ≤ W.card*((4*K*H.card*W.card)*D.card + H.card*(4*K*D.card*W.card)) := by gcongr
    _ = _ := by ring

lemma anchor (G : System W D) (hw : W.Nonempty) (hd : D.Nonempty)
    {C : ℕ} (hc : 0 < C) (deg : ∀ w ∈ W, D.card ≤ C*(G.lab w).card) :
    let H := pop W C
    let Q := pop W (nextC C)
    ∃ v ∈ W, W.card * H.card * D.card ≤ gain C * loadAt G H (keep W H Q (gain C) v) := by
  intro H Q
  let K := gain C
  have hk : 0 < K := by unfold K gain; positivity
  have hp : H.Nonempty := ⟨0,zero_pop hw hc⟩
  let f (v : ℤ) := ∑ w ∈ W, (cols G H v ∩ cols G H w).card
  let g (v : ℤ) := loadAt G H (keep W H Q K v)
  have lower : 2*(W.card*(W.card*H.card*D.card)) ≤ K*∑ v ∈ W, f v := by
    have inc (w : ℤ) : cols G H w ⊆ H ×ˢ D := by
      intro p h
      obtain ⟨ha,hb⟩ := mem_product.mp h
      exact mem_product.mpr ⟨(mem_filter.mp ha).1,G.sub w hb⟩
    have cs := common_mass W _ _ inc
    rw [card_product] at cs
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (card_pos.mpr hp) (card_pos.mpr hd))
    calc
      _ = 2*(W.card*H.card*D.card)^2 := by ring
      _ ≤ 2*(C^2 * ∑ v ∈ W, (cols G H v).card)^2 := Nat.mul_le_mul_left _ (by
        exact Nat.pow_le_pow_left (many_cols G C deg) 2)
      _ = K * (∑ v ∈ W, (cols G H v).card)^2 := by unfold K gain; ring
      _ ≤ K * (H.card * D.card * ∑ v ∈ W, f v) := Nat.mul_le_mul_left _ cs
      _ = _ := by ring
  have up := sum_le_sum (s := W) (fun v hv => overlap_upper G H Q K v hv)
  rw [sum_add_distrib] at up
  have aux := (lower.trans (Nat.mul_le_mul_left K up))
  rw [mul_add] at aux
  have loss := total_loss W D H hp hk
  have sum : W.card * (W.card*H.card*D.card) ≤ K * (∑ v ∈ W, g v) := by
    change K * _ ≤ _ at loss
    change 2 * _ ≤ K * (∑ v ∈ W, g v) + _ at aux
    have hh := aux.trans (Nat.add_le_add_left loss _)
    omega
  apply exists_le_of_sum_le hw
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum]
  exact sum


lemma load_first (G : System W D) (H B F : ZSet)
    (hf : ∀ s ∈ H, s ∈ B → s ∈ F) :
    loadAt G H B ≤ W.card * F.card * D.card := by
  have u (w : ℤ) : cols G H w ∩ (B ×ˢ B) ⊆ F ×ˢ D := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_inter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp ha
    exact mem_product.mpr ⟨hf _ (mem_filter.mp hx).1 (mem_product.mp hb).1,G.sub w hy⟩
  calc
    _ ≤ ∑ _w ∈ W, (F ×ˢ D).card := sum_le_sum fun w _ => card_le_card (u w)
    _ = _ := by simp [mul_assoc]

/-- The first coordinate and the difference recover the sum of the original edge. -/
lemma load_encode (G : System W D) (H B : ZSet) :
    loadAt G H B ≤ 2 * W.card * (B+B-B).card := by
  let T := (W ×ˢ (B ×ˢ B)).filter (fun t => t.2 ∈ cols G H t.1)
  have eq : T.card = loadAt G H B := by
    unfold T loadAt
    rw [rect_count W (B ×ˢ B) (fun w p => p ∈ cols G H w)]
    apply sum_congr rfl
    intro w _
    congr 1
    ext p
    simp [and_comm]
  let enc := fun t : ℤ × ℤ × ℤ => (decide (0 ≤ t.2.2),t.1+t.2.1,t.2.1+t.2.1-t.2.2)
  rw [← eq]
  have decode : ∀ t ∈ T, t.1 ∈ W ∧ t.2.2 ∈ G.lab t.1 := by
    intro t ht
    obtain ⟨hc,he⟩ := mem_filter.mp ht
    exact ⟨(mem_product.mp hc).1,(mem_product.mp he).2⟩
  have h : T.card ≤ ((univ : Finset Bool) ×ˢ (W ×ˢ (B+B-B))).card := by
    apply card_le_card_of_injOn enc
    · intro t ht
      obtain ⟨hc,he⟩ := mem_filter.mp ht
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp hc).2
      have hw := (mem_filter.mp (mem_product.mp he).1).2
      exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨hw,
        mem_sub.mpr ⟨_,mem_add.mpr ⟨_,ha,_,ha,rfl⟩,_,hb,rfl⟩⟩⟩
    · rintro ⟨w,s,d⟩ ht ⟨w',s',d'⟩ ht' e
      obtain ⟨hw,hd⟩ : w ∈ W ∧ d ∈ G.lab w := decode _ ht
      obtain ⟨hw',hd'⟩ : w' ∈ W ∧ d' ∈ G.lab w' := decode _ ht'
      simp only [enc,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := G.unique w hw d hd w' hw' d' hd' (by omega) e.1
      have : s = s' := by omega
      rw [this]
  simpa [mul_assoc] using h

lemma growth_arith {n h d k b p q e t : ℕ}
    (hn : 0 < n) (hd : 0 < d)
    (greedy : n*h*d ≤ k*e) (bp : e ≤ n*b*d)
    (enc : e ≤ 2*n*t) (pl : t*b^2 ≤ p^3) (sd : p*h ≤ 2*k*q^2) :
    d*h^6 ≤ 16*k^6*q^6 := by
  have hb : h ≤ k*b := by
    apply Nat.le_of_mul_le_mul_right _ hd
    apply Nat.le_of_mul_le_mul_left _ hn
    have a := greedy.trans (Nat.mul_le_mul_left k bp)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using a
  have ee : h*d ≤ 2*k*t := by
    apply Nat.le_of_mul_le_mul_left _ hn
    have a := greedy.trans (Nat.mul_le_mul_left k enc)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using a
  calc
    _ = ((h*d)*h^2)*h^3 := by ring
    _ ≤ ((2*k*t)*(k*b)^2)*h^3 := by gcongr
    _ = 2*k^3*(t*b^2)*h^3 := by ring
    _ ≤ 2*k^3*p^3*h^3 := by gcongr
    _ = 2*k^3*(p*h)^3 := by ring
    _ ≤ 2*k^3*(2*k*q^2)^3 := by gcongr
    _ = _ := by ring

theorem expand (G : System W D) (hw : W.Nonempty) (hd : D.Nonempty)
    {C : ℕ} (hc : 0 < C) (deg : ∀ w ∈ W, D.card ≤ C*(G.lab w).card) :
    D.card * (pop W C).card^6 ≤ 16*(gain C)^6 * (pop W (nextC C)).card^6 := by
  let H := pop W C
  let Q := pop W (nextC C)
  let K := gain C
  obtain ⟨v,_,hm⟩ := anchor G hw hd hc deg
  let B := keep W H Q K v
  have hp : 0 < H.card := card_pos.mpr ⟨0,zero_pop hw hc⟩
  have hn := card_pos.mpr hw
  have ha := card_pos.mpr hd
  have hb := load_first G H B B (fun _ _ h => h)
  have hs := load_first G H B (steps W H v) (fun s h g => mem_filter.mpr ⟨h,(mem_filter.mp g).2.1⟩)
  have pos : 0 < B.card := by
    by_contra! he
    have bad' : W.card * H.card * D.card ≤ K * (W.card*B.card*D.card) :=
      hm.trans (Nat.mul_le_mul_left _ hb)
    rw [Nat.eq_zero_of_le_zero he,mul_zero,zero_mul,mul_zero] at bad'
    exact (not_le_of_gt (by positivity)) bad'
  have big : H.card ≤ K*(steps W H v).card := by
    apply Nat.le_of_mul_le_mul_right _ ha
    apply Nat.le_of_mul_le_mul_left _ hn
    have a : W.card * H.card * D.card ≤ K * (W.card*(steps W H v).card*D.card) :=
      hm.trans (Nat.mul_le_mul_left _ hs)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using a
  have sd := small_diff B _ Q _ _ big (fun _ h => (mem_filter.mp h).2.2)
  exact growth_arith hn ha hm hb (load_encode G H B) (three_bound B (card_pos.mp pos)) sd


/-- The constants depend on the number of applications, not on the sets. -/
def loss : ℕ → ℕ → ℕ
  | 0, C => C^6
  | j+1, C => 16*(gain C)^6*loss j (nextC C)

lemma next_ge (C : ℕ) : C ≤ nextC C := by
  have m : C ≤ C^4 := Nat.le_self_pow (by decide) _
  have g : C ≤ gain C := by unfold gain; omega
  have h : gain C ≤ (gain C)^2 := Nat.le_self_pow (by decide) _
  unfold nextC
  omega

theorem telescope (G : System W D) (hw : W.Nonempty) (hd : D.Nonempty)
    (j : ℕ) {C : ℕ} (hc : 0 < C) (deg : ∀ w ∈ W, D.card ≤ C*(G.lab w).card) :
    D.card^j * (pop W C).card^6 ≤ loss j C * W.card^6 := by
  induction j generalizing C with
  | zero =>
    rw [loss, pow_zero, one_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (pop_bound _ hw _) _
  | succ j ih =>
    have le := next_ge C
    have step := ih (hc.trans_le le) (fun w hw' =>
      (deg w hw').trans (Nat.mul_le_mul_right _ le))
    calc
      _ = D.card^j * (D.card * (pop W C).card^6) := by rw [pow_succ, mul_assoc]
      _ ≤ D.card^j * (16*(gain C)^6 * (pop W (nextC C)).card^6) :=
        Nat.mul_le_mul_left _ (expand G hw hd hc deg)
      _ = 16*(gain C)^6 * (D.card^j * (pop W (nextC C)).card^6) := by ring
      _ ≤ 16*(gain C)^6 * (loss j (nextC C) * W.card^6) := Nat.mul_le_mul_left _ step
      _ = _ := by simp only [loss, mul_assoc]

abbrev Edges := Finset (ℤ × ℤ)

/-- E is a table of ordered pairs with distinct sums. Both signs of every
difference lie in the label alphabet D. -/
structure Layout (E : Edges) (D : ZSet) : Prop where
  lab : ∀ p ∈ E, p.2-p.1 ∈ D ∧ p.1-p.2 ∈ D
  inj : Set.InjOn (fun p : ℤ × ℤ => p.1+p.2) E

def induced (E : Edges) (W : ZSet) := E ∩ (W ×ˢ W)

def neighbours (E : Edges) (W : ZSet) (w : ℤ) :=
  W.filter fun z => (w,z) ∈ E ∨ (z,w) ∈ E

variable {E : Edges}

def Layout.model (R : Layout E D) (W : ZSet) : System W D where
  lab w := (neighbours E W w).image (fun z => z-w)
  sub w := by
    intro d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    rcases (mem_filter.mp hz).2 with e|e
    · exact (R.lab _ e).1
    exact (R.lab _ e).2
  edge w _ d hd := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    rw [show w+(z-w)=z by omega]
    exact (mem_filter.mp hz).1
  unique w _ d hd x _ e he eq sign := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    have same : (0 ≤ y-w ↔ 0 ≤ z-x) := by simpa using sign
    rcases (mem_filter.mp hy).2 with a|a <;> rcases (mem_filter.mp hz).2 with b|b
    all_goals
      have l := R.inj (show _ ∈ (E : Set (ℤ × ℤ)) from a)
        (show _ ∈ (E : Set (ℤ × ℤ)) from b) (by dsimp; omega)
      simp only [Prod.mk.injEq] at l
      omega

lemma count_loss (R : Layout E D) (W : ZSet) (w : ℤ) :
    (induced E W).card ≤ (induced E (W.erase w)).card + ((R.model W).lab w).card := by
  let F := induced E W \ induced E (W.erase w)
  let label (p : ℤ × ℤ) := (p.1+p.2)-2*w
  have rem : F.card ≤ ((R.model W).lab w).card := by
    apply card_le_card_of_injOn label
    · rintro ⟨a,b⟩ h
      obtain ⟨hy,hn⟩ := mem_sdiff.mp h
      obtain ⟨he,hw⟩ := mem_inter.mp hy
      obtain ⟨ha,hb⟩ := mem_product.mp hw
      change a ∈ W at ha
      change b ∈ W at hb
      by_cases e : a = w
      · subst a
        exact mem_image.mpr ⟨b, mem_filter.mpr ⟨hb,Or.inl he⟩,show b-w=w+b-2*w by omega⟩
      have hbw : b = w := by
        by_contra hh
        exact hn (mem_inter.mpr ⟨he,mem_product.mpr
          ⟨mem_erase.mpr ⟨e,ha⟩,mem_erase.mpr ⟨hh,hb⟩⟩⟩)
      subst b
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha,Or.inr he⟩,show a-w=a+w-2*w by omega⟩
    · intro p hp q hq h
      exact R.inj (mem_inter.mp (mem_sdiff.mp hp).1).1
        (mem_inter.mp (mem_sdiff.mp hq).1).1 (sub_left_inj.mp h)
  have sub : induced E W ⊆ induced E (W.erase w) ∪ F := by
    intro p hp
    by_cases hn : p ∈ induced E (W.erase w)
    · exact mem_union_left _ hn
    exact mem_union_right _ (mem_sdiff.mpr ⟨hp,hn⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left rem _))


lemma extract (R : Layout E D) (W : ZSet) {C : ℕ}
    (big : W.card*D.card < C*(induced E W).card) :
    ∃ V ⊆ W, V.Nonempty ∧ ∀ w ∈ V, D.card ≤ C*((R.model V).lab w).card := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases h : ∀ w ∈ W, D.card ≤ C*((R.model W).lab w).card
    · refine ⟨W, Subset.rfl, ?_, h⟩
      rcases W.eq_empty_or_nonempty with e|a
      · simp [e,induced] at big
      exact a
    push Not at h
    obtain ⟨w,hw,hd⟩ := h
    have less := erase_ssubset hw
    have loss' := Nat.mul_le_mul_left C (count_loss R W w)
    rw [mul_add] at loss'
    have nt : (W.erase w).card + 1 = W.card := card_erase_add_one hw
    rw [← nt,add_mul,one_mul] at big
    have hsm : (W.erase w).card*D.card < C*(induced E (W.erase w)).card := by omega
    obtain ⟨V,hv,hn,hg⟩ := ih _ less hsm
    exact ⟨V,hv.trans (erase_subset _ _),hn,hg⟩

/-- If a positive fraction of all vertex-label pairs are edges, injectivity
of their sums forces more than any fixed polynomial number of vertices
in terms of the number of labels. -/
theorem midpoint_power (R : Layout E D) (hw : E ⊆ W ×ˢ W)
    {C : ℕ} (big : W.card*D.card < C*E.card) (j : ℕ) :
    D.card^j ≤ loss j C * W.card^6 := by
  have pos : 0 < C*E.card := (Nat.zero_le _).trans_lt big
  have hc := Nat.pos_of_mul_pos_right pos
  have he := Nat.pos_of_mul_pos_left pos
  obtain ⟨p,hp⟩ := card_pos.mp he
  have hd : D.Nonempty := ⟨_,(R.lab _ hp).1⟩
  have eq : induced E W = E := inter_eq_left.mpr hw
  rw [← eq] at big
  obtain ⟨V,hv,hn,deg⟩ := extract R W big
  have hpos : 0 < (pop V C).card := card_pos.mpr ⟨0,zero_pop hn hc⟩
  calc
    _ ≤ D.card^j * (pop V C).card^6 := Nat.le_mul_of_pos_right _ (by positivity)
    _ ≤ loss j C * V.card^6 := telescope (R.model V) hn hd j hc deg
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card hv) _)

end Domino


open Filter


-- The two definitions below follow the Formal Conjectures transcription of Erdős 338.
namespace Erdos338

def HasOrder (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = m

def HasRestrictedOrder (A : Set ℕ) (t : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ t ∧ ∑ x ∈ S, x = m

end Erdos338

namespace Domino
open Erdos338
abbrev NSet := Finset ℕ

def box (A : Set ℕ) (n : ℕ) : NSet :=
  insert 0 ((range (n+1)).filter (fun a => a ∈ A ∧ a ≠ 0))

lemma box_mem {A : Set ℕ} {x n : ℕ} :
    x ∈ box A n ↔ x = 0 ∨ (x ∈ A ∧ x ≤ n) := by
  simp only [box,mem_insert,mem_filter,mem_range]
  grind

lemma box_pos (A : Set ℕ) (n : ℕ) : 0 < (box A n).card :=
  card_pos.mpr ⟨0,mem_insert_self ..⟩

def conflicts (B U : NSet) (n : ℕ) : NSet :=
  (range (n+1)).filter fun x => ∃ a ∈ B, ∃ u ∈ U, ∃ v ∈ U, u+a=x ∧ v+a=n-x

def vertexSet (U : NSet) (n : ℕ) : ZSet :=
  U.image (fun t : ℕ => (t:ℤ)) ∪ U.image (fun t : ℕ => (n:ℤ)-t)

def signs (B : NSet) : ZSet :=
  B.image (fun a : ℕ => 2*(a:ℤ)) ∪ B.image (fun a : ℕ => -(2*(a:ℤ)))

lemma signs_card (B : NSet) : B.card ≤ (signs B).card ∧ (signs B).card ≤ 2*B.card := by
  constructor
  · have inj : Set.InjOn (fun a : ℕ => 2*(a:ℤ)) B := by
      intro x _ y _ e
      dsimp at e
      omega
    exact (card_image_of_injOn inj).ge.trans (card_le_card subset_union_left)
  · rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma vertex_card (U : NSet) (n : ℕ) : (vertexSet U n).card ≤ 2*U.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma encode_conflicts (B U : NSet) (n : ℕ) :
    ∃ E : Edges, Layout E (signs B) ∧ E ⊆ vertexSet U n ×ˢ vertexSet U n ∧
      E.card = (conflicts B U n).card := by
  let X := conflicts B U n
  have cert (x : ℕ) (hx : x ∈ X) :
      ∃ p ∈ vertexSet U n ×ˢ vertexSet U n,
      p.2-p.1 ∈ signs B ∧ p.1-p.2 ∈ signs B ∧ p.1+p.2=2*(x:ℤ) := by
    obtain ⟨hr,a,ha,u,hu,v,hv,e,g⟩ := mem_filter.mp hx
    have hn := mem_range.mp hr
    refine ⟨((u:ℤ),(n:ℤ)-v),mem_product.mpr ⟨mem_union_left _ (mem_image.mpr ⟨u,hu,rfl⟩),
      mem_union_right _ (mem_image.mpr ⟨v,hv,rfl⟩)⟩,?_,?_,?_⟩
    · exact mem_union_left _ (mem_image.mpr ⟨a,ha,by dsimp; omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨a,ha,by dsimp; omega⟩)
    · dsimp; omega
  choose! f hf he hg hs using cert
  refine ⟨X.image f, ⟨?_,?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact ⟨he x hx,hg x hx⟩
  · intro p hp q hq eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    dsimp at eq
    have e := hs x hx
    have g := hs y hy
    rw [show x=y by omega]
  · exact image_subset_iff.mpr hf
  · apply card_image_of_injOn
    intro x hx y hy eq
    have a := hs x hx
    have b := hs y hy
    rw [eq] at a
    omega

lemma conflicts_bound (B : NSet) (n k C : ℕ)
    (huge : 64*loss (6*k+1) C < B.card) :
    C * (conflicts B (k • B) n).card ≤ 4 * B.card^(k+1) := by
  by_contra! bad
  let U := k • B
  obtain ⟨E,lay,sub,hc⟩ := encode_conflicts B U n
  have hv := (vertex_card U n).trans (Nat.mul_le_mul_left 2
    (show U.card ≤ B.card^k from card_nsmul_le))
  have he : (vertexSet U n).card*(signs B).card < C*E.card := by
    rw [hc]
    apply lt_of_le_of_lt _ bad
    calc
      _ ≤ (2*B.card^k)*(2*B.card) := Nat.mul_le_mul hv (signs_card B).2
      _ = _ := by ring
  have t := midpoint_power lay sub he (6*k+1)
  have pos : 0 < B.card := (Nat.zero_le _).trans_lt huge
  apply (not_le_of_gt huge)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pos (6*k))
  calc
    _ = B.card^(6*k+1) := by rw [pow_succ]
    _ ≤ (signs B).card^(6*k+1) := Nat.pow_le_pow_left (signs_card B).1 _
    _ ≤ _ := t
    _ ≤ loss (6*k+1) C * (2*B.card^k)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)
    _ = _ := by ring


lemma pad {B : NSet} (hz : 0 ∈ B) (s : Multiset ℕ) (hb : ∀ a ∈ s, a ∈ B)
    (k : ℕ) (hs : s.card ≤ k) : s.sum ∈ k • B := by
  induction k generalizing s with
  | zero =>
    have he : s = 0 := Multiset.card_eq_zero.mp (by omega)
    simp [he]
  | succ k ih =>
    rw [succ_nsmul]
    by_cases h : s.card ≤ k
    · exact mem_add.mpr ⟨_,ih s hb h,0,hz,by simp⟩
    obtain ⟨a,ha⟩ : ∃ a, a ∈ s := Multiset.card_pos_iff_exists_mem.mp (by omega)
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.card_cons] at hs
    exact mem_add.mpr ⟨_, ih t (fun x hx => hb x (Multiset.mem_cons_of_mem hx)) (by omega),
      a,hb a ha,by rw [Multiset.sum_cons,add_comm]⟩

def exceptions (B F : NSet) (k b : ℕ) : NSet :=
  range b ∪ (insert 0 F + (k+1) • B) ∪ (B.image (fun x => x+x) + k • B)

lemma exceptions_bound (B F : NSet) (k b : ℕ) :
    (exceptions B F k b).card ≤ b + (F.card+2)*B.card^(k+1) := by
  have i : (insert 0 F + (k+1) • B).card ≤ (F.card+1)*B.card^(k+1) :=
    card_add_le.trans (Nat.mul_le_mul (card_insert_le _ _) card_nsmul_le)
  have j : (B.image (fun x => x+x) + k • B).card ≤ B.card*B.card^k :=
    card_add_le.trans (Nat.mul_le_mul card_image_le card_nsmul_le)
  have u := (card_union_le (range b) (insert 0 F + (k+1) • B)).trans
    (Nat.add_le_add (card_range _).le i)
  calc
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add u j)
    _ = _ := by ring

def OrdinaryFrom (A : Set ℕ) (h b : ℕ) : Prop :=
  ∀ x : ℕ, b ≤ x → ∃ s : Multiset ℕ, (∀ a ∈ s, a ∈ A) ∧ s.card ≤ h ∧ s.sum = x

def admissible (A : Set ℕ) (F : NSet) (S : NSet) : Prop :=
  ∀ a ∈ S, a ∈ A ∧ a ≠ 0 ∧ a ∉ F

lemma lift_regular {A : Set ℕ} {k b n x : ℕ} (F : NSet)
    (hb : OrdinaryFrom A (k+2) b) (hx : x ≤ n)
    (hn : x ∉ exceptions (box A n) F k b) :
    ∃ S : NSet, admissible A F S ∧ S.card = k+2 ∧ (∑ a ∈ S, a) = x := by
  let B := box A n
  have hz : 0 ∈ B := mem_insert_self ..
  have start : b ≤ x := by
    by_contra! h
    exact hn (mem_union_left _ (mem_union_left _ (mem_range.mpr h)))
  have left : x ∉ insert 0 F + (k+1) • B :=
    fun h => hn (mem_union_left _ (mem_union_right _ h))
  have right : x ∉ B.image (fun a => a+a) + k • B :=
    fun h => hn (mem_union_right _ h)
  obtain ⟨s,ha,hc,he⟩ := hb x start
  have sub (a : ℕ) (hm : a ∈ s) : a ∈ B := box_mem.mpr
    (Or.inr ⟨ha a hm,(Multiset.le_sum_of_mem hm).trans (he.le.trans hx)⟩)
  have full : s.card = k+2 := by
    by_contra g
    exact left (mem_add.mpr ⟨0,mem_insert_self ..,s.sum,pad hz s sub _ (by omega),by simpa⟩)
  have nd : s.Nodup := by
    rw [Multiset.nodup_iff_ne_cons_cons]
    rintro a t rfl
    rw [Multiset.card_cons,Multiset.card_cons] at full
    have ht := pad hz t (fun x h => sub x (by simp [h])) k (by omega)
    apply right
    exact mem_add.mpr ⟨_,mem_image.mpr ⟨a,sub a (by simp),rfl⟩,_,ht,by
      simpa only [Multiset.sum_cons,add_assoc] using he⟩
  refine ⟨⟨s,nd⟩,?_,full,?_⟩
  · intro a hm
    change a ∈ s at hm
    have hh : a ∉ insert 0 F := by
      intro h
      obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hm
      rw [ht,Multiset.card_cons] at full
      rw [ht,Multiset.sum_cons] at he
      apply left
      exact mem_add.mpr ⟨a,h,_,pad hz t (fun x hx' => sub x (by simp [ht,hx'])) _ (by omega),he⟩
    simp only [mem_insert,not_or] at hh
    exact ⟨ha a hm,hh⟩
  · rw [sum_mk]
    simpa using he


/-- Literal unordered representations with exactly t distinct positive summands. -/
def reps (A : Set ℕ) (F : NSet) (t n : ℕ) : Finset NSet :=
  ((range (n+1)).powersetCard t).filter (fun S => admissible A F S ∧ ∑ a ∈ S, a = n)

lemma mem_reps {A : Set ℕ} {F S : NSet} {t n : ℕ} :
    S ∈ reps A F t n ↔ admissible A F S ∧ S.card = t ∧ (∑ a ∈ S, a) = n := by
  rw [reps,mem_filter,mem_powersetCard]
  constructor
  · exact fun h => ⟨h.2.1,h.1.2,h.2.2⟩
  rintro ⟨ha,hc,he⟩
  refine ⟨⟨?_,hc⟩,ha,he⟩
  intro a hm
  exact mem_range.mpr (Nat.lt_succ_of_le ((single_le_sum (f := id) (by intros; omega) hm).trans he.le))

lemma sum_mem {A : Set ℕ} {F S : NSet} {n k : ℕ}
    (ha : admissible A F S) (hc : S.card ≤ k) (he : (∑ a ∈ S, a) ≤ n) :
    (∑ a ∈ S, a) ∈ k • box A n := by
  have sub (a : ℕ) (h : a ∈ S.val) : a ∈ box A n := by
    rw [mem_val] at h
    have l := single_le_sum (f := fun a : ℕ => a) (fun _ _ => Nat.zero_le _) h
    exact box_mem.mpr (Or.inr ⟨(ha a h).1,l.trans he⟩)
  have p := pad (show 0 ∈ box A n from mem_insert_self ..) S.val sub k hc
  change (S.val.map (fun a => a)).sum ∈ _
  simpa using p

lemma split_off {A : Set ℕ} {F S : NSet} {k n x a : ℕ} (hx : x ≤ n)
    (ha : admissible A F S) (hc : S.card = k+1) (he : (∑ t ∈ S, t) = x) (hm : a ∈ S) :
    ∃ u ∈ k • box A n, u + a = x := by
  have hu := (sum_erase_add S (fun a => a) hm).trans he
  have hk : (S.erase a).card ≤ k := by rw [card_erase_of_mem hm,hc]; omega
  exact ⟨_,sum_mem (A := A) (F := F) (fun t ht => ha t (mem_of_mem_erase ht))
    hk (show (∑ t ∈ S.erase a, t) ≤ n by omega),hu⟩

def splits (h : ℕ) (T : Finset NSet) : NSet :=
  T.biUnion fun S => (S.powersetCard h).image (fun R => ∑ a ∈ R, a)

lemma splits_card (A : Set ℕ) (F : NSet) (h n : ℕ) :
    (splits h (reps A F (2*h) n)).card ≤
      (reps A F (2*h) n).card * (2*h).choose h := by
  apply card_biUnion_le.trans
  rw [show (reps A F (2*h) n).card * (2*h).choose h =
    ∑ _s ∈ reps A F (2*h) n, (2*h).choose h by simp]
  refine sum_le_sum fun S hs => card_image_le.trans ?_
  rw [card_powersetCard, (mem_reps.mp hs).2.1]

lemma combine {A : Set ℕ} {F S T : NSet} {k n x : ℕ} (hx : x ≤ n)
    (ha : admissible A F S) (hc : S.card = k+1) (he : (∑ a ∈ S, a) = x)
    (hb : admissible A F T) (hd : T.card = k+1) (hf : (∑ a ∈ T, a) = n-x)
    (hn : x ∉ conflicts (box A n) (k • box A n) n) :
    x ∈ splits (k+1) (reps A F (2*(k+1)) n) := by
  have dis : Disjoint S T := by
    refine disjoint_left.mpr fun a h g => hn (mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩)
    obtain ⟨u,hu,eu⟩ := split_off hx ha hc he h
    obtain ⟨v,hv,ev⟩ := split_off (Nat.sub_le _ _) hb hd hf g
    exact ⟨a,box_mem.mpr (Or.inr ⟨(ha _ h).1,by omega⟩),u,hu,v,hv,eu,ev⟩
  have mem : S ∪ T ∈ reps A F (2*(k+1)) n := by
    refine mem_reps.mpr ⟨?_,?_,?_⟩
    · intro a hm
      exact (mem_union.mp hm).elim (ha a) (hb a)
    · rw [card_union_of_disjoint dis,hc,hd,two_mul]
    rw [sum_union dis,he,hf]; omega
  exact mem_biUnion.mpr ⟨S ∪ T,mem,mem_image.mpr
    ⟨S,mem_powersetCard.mpr ⟨subset_union_left,hc⟩,he⟩⟩

/-- All cuts except the two end errors and midpoint conflicts are admissible. -/
theorem splitting {A : Set ℕ} {k b : ℕ} (hb : OrdinaryFrom A (k+2) b)
    (F : NSet) (n : ℕ) :
    n+1 ≤ 2*(b+(F.card+2)*(box A n).card^(k+1)) +
      (conflicts (box A n) ((k+1) • box A n) n).card +
      (reps A F (2*(k+2)) n).card * (2*(k+2)).choose (k+2) := by
  let B := box A n
  let T := exceptions B F k b
  let L := T.image (fun x => n-x)
  let X := conflicts B ((k+1) • B) n
  let Y := splits (k+2) (reps A F (2*(k+2)) n)
  have sub : range (n+1) ⊆ T ∪ L ∪ X ∪ Y := by
    intro x hr
    have hx := Nat.le_of_lt_succ (mem_range.mp hr)
    by_cases eh : x ∈ T
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ eh))
    by_cases el : n-x ∈ T
    · have hl : x ∈ L := mem_image.mpr ⟨n-x,el,by omega⟩
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ hl))
    by_cases ef : x ∈ X
    · exact mem_union_left _ (mem_union_right _ ef)
    obtain ⟨S,ha,hc,he⟩ := lift_regular F hb hx eh
    obtain ⟨R,hb',hd,hf⟩ := lift_regular F hb (Nat.sub_le _ _) el
    exact mem_union_right _ (combine hx ha hc he hb' hd hf ef)
  have ab : (T ∪ L).card ≤ 2*(b+(F.card+2)*B.card^(k+1)) := by
    rw [two_mul]
    have h := exceptions_bound B F k b
    exact (card_union_le _ _).trans (Nat.add_le_add h (card_image_le.trans h))
  rw [← card_range (n+1)]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_right ab _)) (splits_card _ _ _ _)))


/-- Iterating the expansion argument costs only a fixed power at each order. -/
def cost : ℕ → ℕ
  | 0 => 6
  | j+1 => 34 + 13 * cost j

lemma cost_pos (j : ℕ) : 0 < cost j := by
  cases j <;> rw [cost] <;> omega

lemma polynomial (j : ℕ) {C : ℕ} (hc : 2 ≤ C) : loss j C ≤ C ^ cost j := by
  induction j generalizing C with
  | zero => rw [loss,cost]
  | succ j ih =>
    have hg : gain C ≤ C^5 := by
      rw [gain, show 5=1+4 by rfl, pow_add, pow_one]
      exact Nat.mul_le_mul_right _ hc
    have hn : nextC C ≤ C^13 := by
      calc
        _ ≤ C^3*(C^5)^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hc 3) (Nat.pow_le_pow_left hg 2)
        _ = _ := by ring
    have h := ih (hc.trans (next_ge C))
    rw [loss,cost]
    calc
      _ ≤ (C^4)*(C^5)^6*(C^13)^cost j := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul (Nat.pow_le_pow_left hc 4) (Nat.pow_le_pow_left hg 6)
        exact h.trans (Nat.pow_le_pow_left hn _)
      _ = _ := by ring

def exponent (h : ℕ) := 2*cost (6*(h-1)+1)

/-- Written without real powers. For L = exponent h, the growth threshold is
M(n) = O(n^(L/(hL-1))), where M(n) counts positive elements and one zero. -/
def NearThin (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ D : ℕ, ∀ᶠ n : ℕ in atTop,
    ((box A n).card^h)^exponent h ≤ D * n^exponent h * (box A n).card

def Thin (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ D : ℕ, ∀ᶠ n : ℕ in atTop, (box A n).card^h ≤ D*n

lemma Thin.near {A : Set ℕ} {h : ℕ} (ht : Thin A h) : NearThin A h := by
  obtain ⟨D,hd⟩ := ht
  refine ⟨D^exponent h, hd.mono fun n hn => ?_⟩
  exact (Nat.pow_le_pow_left hn _).trans (by
    rw [mul_pow]
    exact Nat.le_mul_of_pos_right _ (box_pos A n))

lemma covers_prefix {A : Set ℕ} {h b : ℕ} (ha : OrdinaryFrom A h b) (n : ℕ) :
    n+1 ≤ b + (box A n).card^h := by
  have sub : range (n+1) ⊆ range b ∪ h • box A n := by
    intro x hx
    rcases lt_or_ge x b with he|he
    · exact mem_union_left _ (mem_range.mpr he)
    obtain ⟨S,hs,hc,hx'⟩ := ha x he
    have conv : ∀ a ∈ S, a ∈ box A n := fun a h => box_mem.mpr (Or.inr
      ⟨hs a h,(Multiset.le_sum_of_mem h).trans (hx'.le.trans (Nat.le_of_lt_succ (mem_range.mp hx)))⟩)
    exact mem_union_right _ (hx' ▸ pad (show 0 ∈ box A n from mem_insert_self ..) S conv _ hc)
  exact (card_range _).ge.trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_range _).le card_nsmul_le)))

lemma box_large {A : Set ℕ} {h b : ℕ} (ha : OrdinaryFrom A h b) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, R < (box A n).card := by
  refine eventually_atTop.mpr ⟨b+R^h, fun n hn => ?_⟩
  by_contra! bad
  have u := (covers_prefix ha n).trans (Nat.add_le_add_left (Nat.pow_le_pow_left bad h) b)
  omega

lemma margin_arith {C n M j D R k : ℕ} (hn : 0 < n) (hc : 2 ≤ C)
    (cap : C*n ≤ R*M^(k+1))
    (sp : (M^(k+1))^(2*cost j) ≤ D*n^(2*cost j)*M)
    (large : 64^2 * R^(2*cost j) * D < M) :
    64 * loss j C < M := by
  have hp : 0 < M := (Nat.zero_le _).trans_lt large
  have est : C^(2*cost j) ≤ R^(2*cost j)*D*M := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hn (2*cost j))
    rw [← mul_pow]
    calc
      _ ≤ (R*M^(k+1))^(2*cost j) := Nat.pow_le_pow_left cap _
      _ = R^(2*cost j)*(M^(k+1))^(2*cost j) := mul_pow _ _ _
      _ ≤ R^(2*cost j)*(D*n^(2*cost j)*M) := Nat.mul_le_mul_left _ sp
      _ = _ := by ring
  have goal : (64 * loss j C)^2 < M^2 := by
    calc
      _ ≤ (64*C^cost j)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (polynomial j hc)) _
      _ = 64^2*C^(2*cost j) := by ring
      _ ≤ 64^2*(R^(2*cost j)*D*M) := Nat.mul_le_mul_left _ est
      _ = (64^2*R^(2*cost j)*D)*M := by ring
      _ < M*M := Nat.mul_lt_mul_of_pos_right large hp
      _ = _ := (sq _).symm
  by_contra! bad
  exact (not_lt_of_ge (Nat.pow_le_pow_left bad 2)) goal


lemma loss_large {C : ℕ} (hc : 0 < C) (j : ℕ) : C ≤ loss j C := by
  induction j generalizing C with
  | zero =>
    rw [loss]
    exact Nat.le_self_pow (by decide) _
  | succ j ih =>
    rw [loss]
    have le := next_ge C
    exact (le.trans (ih (hc.trans_le le))).trans
      (Nat.le_mul_of_pos_left _ (by unfold gain; positivity))

lemma choose_margin {n M k b J : ℕ} (hn : 0 < n) (hb : 2*b ≤ n)
    (small : n+1 ≤ b+M^(k+1)) :
    ∃ C : ℕ, 2 ≤ C ∧ 16*J*M^(k+1) ≤ C*n ∧ C*n ≤ (16*J+4)*M^(k+1) := by
  let p := 16*J*M^(k+1)
  refine ⟨p/n+2,Nat.le_add_left _ _,?_,?_⟩
  · have l := Nat.mod_lt p hn
    have e := Nat.mod_add_div p n
    rw [add_mul, mul_comm (p/n)]
    change p ≤ _
    omega
  rw [add_mul]
  have l := Nat.div_mul_le_self p n
  rw [add_mul  _ 4]
  unfold p at *
  omega

/-- For any fixed J the possible overlaps account for o(n) splits. The same
scale also bounds the smaller sumsets used by padding and deletion. -/
theorem uniform_errors {A : Set ℕ} {k b : ℕ} (ha : OrdinaryFrom A (k+1) b)
    (hs : NearThin A (k+1)) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, 8*J*b ≤ n ∧ 16*J*(box A n).card^k ≤ n ∧
      4*J * (conflicts (box A n) (k • box A n) n).card ≤ n := by
  obtain ⟨D,hs⟩ := hs
  let j := 6*k+1
  have eq : exponent (k+1) = 2*cost j := by simp [exponent,j]
  let R := 16*J+4
  have hl := box_large ha (64^2 * R^(2*cost j) * D)
  have ht : ∀ᶠ n : ℕ in atTop, 1+2*b+8*J*b ≤ n := eventually_ge_atTop _
  refine (ht.and (hl.and hs)).mono ?_
  rintro n ⟨hn,hlarge,hsp⟩
  rw [eq] at hsp
  let M := (box A n).card
  have pos : 0 < n := by omega
  have pm : 0 < M := box_pos A n
  obtain ⟨C,hc,lo,hi⟩ := choose_margin (J := J) pos (by omega : 2*b ≤ n)
    (covers_prefix ha n)
  have huge : 64*loss j C < M := margin_arith pos hc hi hsp hlarge
  have pc : 0 < C := by omega
  have cm : C ≤ M := (loss_large pc j).trans ((Nat.le_mul_of_pos_left _ (by decide : 0<64)).trans huge.le)
  refine ⟨by omega,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ pm
    calc
      _ = 16*J*M^(k+1) := by change 16*J*M^k*M = _; ring
      _ ≤ C*n := lo
      _ ≤ M*n := Nat.mul_le_mul_right _ cm
      _ = _ := mul_comm _ _
  let f := (conflicts (box A n) (k • box A n) n).card
  have ub : C*f ≤ 4*M^(k+1) := conflicts_bound _ _ _ _ huge
  apply Nat.le_of_mul_le_mul_left _ pc
  calc
    _ = 4*J*(C*f) := by change C*(4*J*f) = _; ring
    _ ≤ 4*J*(4*M^(k+1)) := Nat.mul_le_mul_left _ ub
    _ = 16*J*M^(k+1) := by ring
    _ ≤ C*n := lo

/-- The uniform loss can be made arbitrarily small compared with n,
apart from the explicit term charged to deleted elements. -/
theorem representation_count {A : Set ℕ} {h : ℕ} (hh : 2 ≤ h)
    (ha : HasOrder A h) (hs : NearThin A h) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ F : NSet, J*n ≤ n +
      J*(2*F.card*(box A n).card^(h-1) + (reps A F (2*h) n).card * (2*h).choose h) := by
  obtain ⟨k,rfl⟩ : ∃ k, h = k+2 := ⟨h-2,by omega⟩
  obtain ⟨b,hb⟩ := eventually_atTop.mp ha
  have hc : OrdinaryFrom A (k+2) b := hb
  refine (uniform_errors (k := k+1) hc hs J).mono ?_
  rintro n ⟨h1,h2,h3⟩ F
  have h4 := Nat.mul_le_mul_left J (splitting hc F n)
  rw [show k+2-1=k+1 by omega]
  nlinarith only [h1,h2,h3,h4,Nat.zero_le J,Nat.zero_le n]

theorem resilient {A : Set ℕ} {h : ℕ} (hh : 2 ≤ h)
    (ha : HasOrder A h) (hs : NearThin A h) :
    ∀ᶠ n : ℕ in atTop, ∀ F : NSet, 8*F.card*(box A n).card^(h-1) ≤ n →
      n ≤ 2 * (reps A F (2*h) n).card * (2*h).choose h := by
  refine (representation_count hh ha hs 4).mono ?_
  intro n hn F hf
  have h := hn F
  nlinarith only [h,hf]


/-- Uniform deletion, with a prescribed number of pairwise disjoint representations. -/
theorem packing {A : Set ℕ} {h : ℕ} (hh : 2 ≤ h)
    (ha : HasOrder A h) (hs : NearThin A h) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : NSet) (k : ℕ),
      8*(F.card + 2*h*k)*(box A n).card^(h-1) ≤ n →
      ∃ T : Finset NSet, T.card = k+1 ∧ T ⊆ reps A F (2*h) n ∧
        ∀ S ∈ T, ∀ U ∈ T, S ≠ U → Disjoint S U := by
  refine ((eventually_ge_atTop (1:ℕ)).and (resilient hh ha hs)).mono ?_
  rintro n ⟨hn,hr⟩
  have one (F : NSet) (hc : 8*F.card*(box A n).card^(h-1) ≤ n) :
      (reps A F (2*h) n).Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have he := hr F hc
    rw [Nat.eq_zero_of_le_zero hz,mul_zero,zero_mul] at he
    omega
  intro F k
  induction k generalizing F with
  | zero =>
    intro hc
    obtain ⟨S,hm⟩ := one F (by simpa using hc)
    exact ⟨{S},by simp, singleton_subset_iff.mpr hm, by simp⟩
  | succ k ih =>
    intro hc
    have hf : 8*F.card*(box A n).card^(h-1) ≤ n := by
      apply le_trans _ hc
      gcongr
      exact Nat.le_add_right ..
    obtain ⟨S,hm⟩ := one F hf
    obtain ⟨_,hcS,_⟩ := mem_reps.mp hm
    have hu : 8*((F ∪ S).card + 2*h*k)*(box A n).card^(h-1) ≤ n := by
      have hd := card_union_le F S
      rw [hcS] at hd
      apply le_trans _ hc
      have hle : (F ∪ S).card + 2*h*k ≤ F.card + 2*h*(k+1) := by
        rw [mul_add,mul_one]
        omega
      gcongr
    obtain ⟨T,ht,hts,hdis⟩ := ih (F ∪ S) hu
    have good (U : NSet) (hu' : U ∈ T) : U ∈ reps A F (2*h) n ∧ Disjoint U S := by
      obtain ⟨hx,hy,hz⟩ := mem_reps.mp (hts hu')
      refine ⟨mem_reps.mpr ⟨?_,hy,hz⟩,disjoint_left.mpr ?_⟩
      · intro a h
        obtain ⟨l,m,r⟩ := hx a h
        exact ⟨l,m,fun e => r (mem_union_left _ e)⟩
      intro a h j
      exact (hx a h).2.2 (mem_union_right _ j)
    have hnS : S ∉ T := by
      intro hi
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
      exact disjoint_left.mp (good S hi).2 hx hx
    refine ⟨insert S T,by rw [card_insert_of_notMem hnS,ht],?_,?_⟩
    · intro U h
      rcases mem_insert.mp h with rfl|e
      · exact hm
      exact (good U e).1
    intro U hu' V hv' ne
    rcases mem_insert.mp hu' with rfl|a
    · rcases mem_insert.mp hv' with rfl|b
      · exact (ne rfl).elim
      exact (good V b).2.symm
    rcases mem_insert.mp hv' with rfl|b
    · exact (good U a).2
    exact hdis U a V b ne

/-- The bound in the language of restricted order, with repetition
allowed only in the ordinary-order hypothesis. -/
theorem restricted_order {A : Set ℕ} {h : ℕ} (hh : 2 ≤ h)
    (ha : HasOrder A h) (hs : NearThin A h) : HasRestrictedOrder A (2*h) := by
  refine (packing hh ha hs).mono fun n hn => ?_
  obtain ⟨T,hc,hs',_⟩ := hn ∅ 0 (by simp)
  obtain ⟨S,hS⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨haa,hbb,hcc⟩ := mem_reps.mp (hs' hS)
  exact ⟨S,fun x hx => (haa _ hx).1,hbb.le,hcc⟩

theorem restricted_order_thin {A : Set ℕ} {h : ℕ} (hh : 2 ≤ h)
    (ha : HasOrder A h) (hs : Thin A h) : HasRestrictedOrder A (2*h) :=
  restricted_order hh ha hs.near


lemma tail_estimate {m r h D n : ℕ} (hp : 0 < h)
    (hm : m^h ≤ D*n) (hr : r^h ≤ D*(n / (16*D)^h)) :
    16*r*m^(h-1) ≤ n := by
  have a : (16*D)^h*r^h ≤ D*n := by
    calc
      _ ≤ (16*D)^h*(D*(n/(16*D)^h)) := Nat.mul_le_mul_left _ hr
      _ = D*((16*D)^h*(n/(16*D)^h)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have b : (16*r*m^(h-1))^h ≤ n^h := by
    have hd : 0 < D ∨ D = 0 := by omega
    rcases hd with hd | rfl
    · apply Nat.le_of_mul_le_mul_left _ (pow_pos hd h)
      calc
        _ = (16*D)^h*r^h*(m^h)^(h-1) := by rw [← pow_mul m, mul_comm h, pow_mul]; ring
        _ ≤ (D*n)*(D*n)^(h-1) := Nat.mul_le_mul a (Nat.pow_le_pow_left hm _)
        _ = (D*n)^h := by rw [← pow_succ',Nat.sub_add_cancel hp]
        _ = _ := mul_pow _ _ _
    simp only [zero_mul] at hr
    have hz : r = 0 := by
      by_contra! hr0
      have t : 0 < r^h := pow_pos (Nat.pos_of_ne_zero hr0) h
      omega
    simp [hz, Nat.ne_of_gt hp]
  exact (Nat.pow_le_pow_iff_left hp.ne').mp b

/-- In the thin case a positive proportion of the elements up to n
can be packed into disjoint representations, all outside a fixed initial fraction. -/
theorem large_packing {A : Set ℕ} {h : ℕ} (hh : 2 ≤ h)
    (ha : HasOrder A h) (hs : Thin A h) :
    ∃ L C : ℕ, 0 < L ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ T : Finset NSet,
      (box A n).card < C * T.card ∧
      (∀ S ∈ T, S ∈ reps A ∅ (2*h) n ∧ ∀ x ∈ S, n < L*x) ∧
      ∀ S ∈ T, ∀ U ∈ T, S ≠ U → Disjoint S U := by
  have pack := packing hh ha hs.near
  obtain ⟨D',hd⟩ := hs
  let D := D'+1
  have pd : 0 < D := Nat.succ_pos _
  have ph : 0 < h := by omega
  have ht : ∀ᶠ n : ℕ in atTop, (box A n).card^h ≤ D*n :=
    hd.mono fun _ hn => hn.trans (Nat.mul_le_mul_right _ (Nat.le_succ D'))
  let L := (16*D)^h
  let C := 32*h*D
  have pl : 0 < L := by unfold L; positivity
  have pc : 0 < C := by unfold C; positivity
  obtain ⟨b,hb⟩ := eventually_atTop.mp ht
  refine ⟨L,C,pl,pc, ((pack.and ht).and (eventually_ge_atTop (b*L))).mono ?_⟩
  rintro n ⟨⟨hp,hq⟩,hn⟩
  let F := box A (n/L)
  let m := (box A n).card
  let k := m/C
  have tail : 16*F.card*m^(h-1) ≤ n :=
    tail_estimate ph hq (hb _ ((Nat.le_div_iff_mul_le pl).mpr hn))
  have bound : 16*(2*h*k)*m^(h-1) ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ pd
    calc
      _ = (C*k)*m^(h-1) := by unfold C; ring
      _ ≤ m*m^(h-1) := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
      _ = m^h := by rw [← pow_succ',Nat.sub_add_cancel ph]
      _ ≤ _ := hq
  have limit : 8*(F.card + 2*h*k)*m^(h-1) ≤ n := by nlinarith only [tail,bound]
  obtain ⟨T,hc,he,hdis⟩ := hp F k limit
  refine ⟨T,?_,?_,hdis⟩
  · rw [hc]
    change m < C*(m/C+1)
    exact (Nat.div_lt_iff_lt_mul pc).mp (Nat.lt_succ_self _) |>.trans_eq (mul_comm _ _)
  intro S hS
  obtain ⟨hx,hy,hz⟩ := mem_reps.mp (he hS)
  refine ⟨mem_reps.mpr ⟨?_,hy,hz⟩,?_⟩
  · intro x hu
    exact ⟨(hx x hu).1,(hx x hu).2.1,notMem_empty _⟩
  intro x hu
  obtain ⟨ha',_,hf'⟩ := hx x hu
  have less : n/L < x := lt_of_not_ge fun g => hf' (box_mem.mpr (Or.inr ⟨ha',g⟩))
  exact ((Nat.div_lt_iff_lt_mul pl).mp less).trans_eq (mul_comm _ _)

end Domino

/-! ## Reflected sums and the sparse case -/

namespace Domino


abbrev Flags := Finset (ℕ × ℕ)

-- A flag is a pair of a sum and one of its chosen summands.
def pin (p : ℕ × ℕ) : ℤ := (p.2:ℤ)-p.1
def shift (n : ℕ) (q : ℕ × ℕ) : ℤ := (n:ℤ)-q.1-q.2

def joins (P : Flags) (W : ZSet) (n : ℕ) :=
  (P ×ˢ P).filter fun t => t.1.2 = t.2.2 ∧ pin t.1 + shift n t.2 ∈ W

def fibres (P : Flags) (v : ℤ) := P.filter fun p => pin p = v

def choices (P : Flags) (B : ZSet) (n : ℕ) (p : ℕ × ℕ) :=
  P.filter fun q => q.2 = p.2 ∧ shift n q ∈ B

lemma pin_unique {p q : ℕ × ℕ} (e : pin p = pin q) (f : p.2 = q.2) : p = q := by
  unfold pin at e
  exact Prod.ext (by omega) f

/-- Two choices at a fixed anchor encode the first sum via a three-term
sum-difference. Its summand has at most h possibilities. -/
lemma choice_square {P : Flags} {W : ZSet} {h : ℕ} {f : ℕ → NSet}
    (hp : ∀ q ∈ P, pin q ∈ W ∧ q.2 ∈ f q.1) (hf : ∀ x, (f x).card ≤ h)
    (n : ℕ) (B : ZSet) (v : ℤ) :
    (∑ p ∈ fibres P v, (choices P B n p).card^2) ≤
      W.card * (B+B-B).card * h := by
  let M := (fibres P v).sigma (fun p => (choices P B n p) ×ˢ (choices P B n p))
  let out (t : ℤ × ℤ) := ((n:ℤ)-t.1-t.2).toNat/2
  let D := (W ×ˢ (B+B-B)).sigma fun t => f (out t)
  let enc : (Σ _ : ℕ × ℕ, (ℕ × ℕ) × (ℕ × ℕ)) → Σ _ : ℤ × ℤ, ℕ :=
    fun r => ⟨(pin r.2.2, (shift n r.2.1 + shift n r.2.1) - shift n r.2.2), r.2.1.2⟩
  have readout (r) (hr : r ∈ M) : out (enc r).1 = r.2.1.1 := by
    obtain ⟨_,hm⟩ := mem_sigma.mp hr
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    have ex := (mem_filter.mp hx).2.1
    have ey := (mem_filter.mp hy).2.1
    dsimp [out,enc,pin,shift]
    omega
  have cmp : M.card ≤ D.card := by
    apply card_le_card_of_injOn enc
    · intro r hr
      obtain ⟨_,hm⟩ := mem_sigma.mp hr
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      obtain ⟨h1,_,a⟩ := mem_filter.mp hx
      obtain ⟨h2,_,b⟩ := mem_filter.mp hy
      refine mem_sigma.mpr ⟨mem_product.mpr ⟨(hp _ h2).1, ?_⟩, ?_⟩
      · exact sub_mem_sub (add_mem_add a a) b
      · rw [readout r hr]
        exact (hp _ h1).2
    · intro r hr s hs eq
      have eqx := (readout r hr).symm.trans ((congrArg (fun z => out z.1) eq).trans (readout s hs))
      have eqa : r.2.1.2 = s.2.1.2 := congrArg (fun z => z.2) eq
      have eqv : pin r.2.2 = pin s.2.2 := congrArg (fun z => z.1.1) eq
      obtain ⟨pr,cr⟩ := mem_sigma.mp hr
      obtain ⟨ps,cs⟩ := mem_sigma.mp hs
      obtain ⟨rx,ry⟩ := mem_product.mp cr
      obtain ⟨sx,sy⟩ := mem_product.mp cs
      have ep := ((mem_filter.mp rx).2.1).symm.trans (eqa.trans (mem_filter.mp sx).2.1)
      have e1 := pin_unique ((mem_filter.mp pr).2.trans (mem_filter.mp ps).2.symm) ep
      have e2 := pin_unique eqv ((mem_filter.mp ry).2.1.trans (ep.trans (mem_filter.mp sy).2.1.symm))
      exact Sigma.ext e1 (heq_of_eq (Prod.ext (Prod.ext eqx eqa) e2))
  calc
    _ = M.card := by simp [M,card_sigma,sq]
    _ ≤ D.card := cmp
    _ ≤ ∑ _ ∈ W ×ˢ (B+B-B), h := by unfold D; rw [card_sigma]; exact sum_le_sum fun _ _ => hf _
    _ = _ := by simp


def scale (K : ℕ) := 4*K^3
def portion (W : ZSet) (K : ℕ) (v : ℤ) :=
  steps W (pop W K) v ∩ keep W (pop W K) (pop W (scale K)) (K^2) v

def overhead (K : ℕ) := (2*K^2*(scale K)^2*K)^3*K^2

lemma portion_size (W : ZSet) (hw : W.Nonempty) (K : ℕ) (v : ℤ)
    (large : W.card ≤ K * (portion W K v).card) :
    (portion W K v + portion W K v - portion W K v).card ≤ overhead K * W.card := by
  let B := portion W K v
  let P := pop W K
  let Q := pop W (scale K)
  have pw : 0 < W.card := card_pos.mpr hw
  have pb : 0 < B.card := Nat.pos_of_mul_pos_left (pw.trans_le large)
  have sub : B ⊆ steps W P v := inter_subset_left
  have hp : P.card ≤ K^2*(steps W P v).card := by
    calc
      _ ≤ K * W.card := pop_bound W hw K
      _ ≤ K * (K*(steps W P v).card) :=
        Nat.mul_le_mul_left _ (large.trans (Nat.mul_le_mul_left _ (card_le_card sub)))
      _ = _ := by rw [sq,mul_assoc]
  have sd : (B-B).card * P.card ≤ 2*K^2 * Q.card^2 :=
    small_diff B (steps W P v) Q P.card (K^2) hp fun _ hb =>
      (mem_filter.mp (mem_inter.mp hb).2).2.2
  have wc : W.card ≤ P.card * K := by
    rw [mul_comm]
    refine large.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    exact sub.trans (filter_subset _ _)
  have db : (B-B).card ≤ 2*K^2*(scale K)^2*K*W.card := by
    apply Nat.le_of_mul_le_mul_right _ pw
    calc
      _ ≤ (B-B).card * (P.card*K) := Nat.mul_le_mul_left _ wc
      _ ≤ 2*K^2 * Q.card^2 * K := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ sd
      _ ≤ 2*K^2 * (scale K * W.card)^2 * K := by
        have hpq : Q.card ≤ scale K * W.card := pop_bound W hw _
        gcongr
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pw 2)
  calc
    _ ≤ (B+B-B).card * (K*B.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left large 2)
    _ = (B+B-B).card * B.card^2 * K^2 := by ring
    _ ≤ (B-B).card^3 * K^2 :=
      Nat.mul_le_mul_right _ (three_bound B (card_pos.mp pb))
    _ ≤ (2*K^2*(scale K)^2*K*W.card)^3*K^2 := by gcongr
    _ = _ := by unfold overhead; ring

lemma choices_size (P : Flags) (B : ZSet) (n : ℕ) (p : ℕ × ℕ) :
    (choices P B n p).card ≤ B.card := by
  apply card_le_card_of_injOn (shift n)
  · exact fun q hq => (mem_filter.mp hq).2.2
  · intro a ha b hb e
    have h := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
    unfold shift at e
    exact Prod.ext (by omega) h

lemma row_bound {P : Flags} {W : ZSet} {h : ℕ} {f : ℕ → NSet}
    (hp : ∀ q ∈ P, pin q ∈ W ∧ q.2 ∈ f q.1) (hf : ∀ x, (f x).card ≤ h)
    (hw : W.Nonempty) (n K : ℕ) (v : ℤ) :
    K * (∑ p ∈ fibres P v, (choices P (portion W K v) n p).card) ≤
      (fibres P v).card * W.card + K^2 * overhead K * h * W.card := by
  let B := portion W K v
  by_cases big : W.card ≤ K * B.card
  · apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hw)
    have indiv (r : ℕ) : K*r*W.card ≤ W.card * W.card + K^2*r^2 := by
      rcases le_total (K*r) W.card with h|h <;> nlinarith [Nat.mul_le_mul_right W.card h, Nat.mul_le_mul_right (K*r) h]
    calc
      _ ≤ ∑ p ∈ fibres P v, (W.card * W.card + K^2*(choices P B n p).card^2) := by
        rw [mul_sum, sum_mul]
        exact sum_le_sum fun _ _ => indiv _
      _ = (fibres P v).card * W.card * W.card +
            K^2 * ∑ p ∈ fibres P v, (choices P B n p).card^2 := by
        simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_sum,mul_assoc]
      _ ≤ (fibres P v).card * W.card * W.card + K^2 * (W.card * (B+B-B).card * h) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (choice_square hp hf n B v)) _
      _ ≤ (fibres P v).card * W.card * W.card + K^2 * (W.card * (overhead K * W.card) * h) := by
        have bt : (B+B-B).card ≤ overhead K * W.card := portion_size W hw K v big
        gcongr
      _ = _ := by ring
  · refine le_trans ?_ (Nat.le_add_right _ _)
    rw [mul_sum, show (fibres P v).card * W.card = ∑ _ ∈ fibres P v, W.card by simp]
    exact sum_le_sum fun p _ => (Nat.mul_le_mul_left _ (choices_size ..)).trans (le_of_not_ge big)


lemma omitted_shifts (W : ZSet) (hw : W.Nonempty) (K : ℕ) (hk : 0 < K) (d : ℤ) :
    K * (W.filter fun v => v+d ∈ W ∧ d ∉ portion W K v).card ≤ W.card := by
  let T := W.filter fun v => v+d ∈ W ∧ d ∉ portion W K v
  rcases T.eq_empty_or_nonempty with ht|⟨v,hv⟩
  · change K * T.card ≤ _
    rw [ht,card_empty,mul_zero]; omega
  let H := pop W K
  by_cases hm : d ∈ H
  · let R := fun v => rejected W H (pop W (scale K)) {d} (K^2) v
    have p : H.Nonempty := ⟨0,zero_pop hw hk⟩
    have bound : T.card ≤ ∑ v ∈ W, (R v).card := by
      calc
        _ = ∑ _ ∈ T, 1 := by simp
        _ ≤ ∑ v ∈ T, (R v).card := by
          apply sum_le_sum
          intro w h
          obtain ⟨_,hit,hn⟩ := mem_filter.mp h
          apply card_pos.mpr
          refine ⟨d,Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_singleton_self _,hit⟩,?_⟩⟩
          exact fun hh => hn (mem_inter.mpr ⟨mem_filter.mpr ⟨hm,hit⟩,hh⟩)
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    have b := few_rejected W H {d} (K^2) (scale K) p
    rw [card_singleton,mul_one] at b
    change K * T.card ≤ _
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*K^2 by positivity)
    calc
      _ = scale K * T.card := by unfold scale; ring
      _ ≤ _ := (Nat.mul_le_mul_left _ bound).trans b
  · obtain ⟨av,hit,_⟩ := mem_filter.mp hv
    have diff : d ∈ W-W := mem_sub.mpr ⟨v+d,hit,v,av,by omega⟩
    have small : K * (starts W d).card ≤ W.card :=
      (lt_of_not_ge fun a => hm (mem_filter.mpr ⟨diff,a⟩)).le
    apply le_trans _ small
    exact Nat.mul_le_mul_left _ (card_le_card fun a ha =>
      mem_starts.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.1⟩)

lemma join_loss (P : Flags) {W : ZSet} (hp : ∀ p ∈ P, pin p ∈ W)
    (hw : W.Nonempty) (n K : ℕ) (hk : 0 < K) :
    K * (joins P W n).card ≤ P.card * W.card +
      K * ∑ p ∈ P, (choices P (portion W K (pin p)) n p).card := by
  let A (q p : ℕ × ℕ) := p.2 = q.2 ∧ pin p + shift n q ∈ W
  let B (q p : ℕ × ℕ) := q.2 = p.2 ∧ shift n q ∈ portion W K (pin p)
  have col (q) : K * (P.filter (A q)).card ≤ W.card + K * (P.filter (B q)).card := by
    let S := P.filter (A q)
    let R := P.filter (B q)
    let T := W.filter fun v => v+shift n q ∈ W ∧ shift n q ∉ portion W K v
    have bound : (S \ R).card ≤ T.card := by
      apply card_le_card_of_injOn pin
      · intro p h
        obtain ⟨hh,hn⟩ := Finset.mem_sdiff.mp h
        obtain ⟨mp,e,hit⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨hp p mp,hit,fun he => hn (mem_filter.mpr ⟨mp,e.symm,he⟩)⟩
      · intro p h r g eq
        exact pin_unique eq (((mem_filter.mp (Finset.mem_sdiff.mp h).1).2.1).trans
          (mem_filter.mp (Finset.mem_sdiff.mp g).1).2.1.symm)
    have hb : K * (S \ R).card ≤ W.card :=
      (Nat.mul_le_mul_left _ bound).trans (omitted_shifts W hw K hk _)
    have sub : S ⊆ S \ R ∪ R := by
      intro p h
      by_cases e : p ∈ R
      · exact mem_union_right _ e
      exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,e⟩)
    have c := Nat.mul_le_mul_left K ((card_le_card sub).trans (card_union_le _ _))
    rw [mul_add] at c
    exact c.trans (Nat.add_le_add_right hb _)
  have left : (joins P W n).card = ∑ q ∈ P, (P.filter (A q)).card := by
    rw [swap_count P P A]
    exact rect_count P P (fun p q => A q p)
  have bound := sum_le_sum (s:=P) (fun q _ => col q)
  rw [← mul_sum,sum_add_distrib,← mul_sum,swap_count P P B,sum_const,nsmul_eq_mul,
    Nat.cast_id] at bound
  rw [left]
  exact bound


/-- Reflected sums among flags. The estimate is uniform in the choice of supports. -/
theorem flag_bound {P : Flags} {W : ZSet} {h : ℕ} {f : ℕ → NSet}
    (hp : ∀ q ∈ P, pin q ∈ W ∧ q.2 ∈ f q.1) (hf : ∀ x, (f x).card ≤ h)
    (hw : W.Nonempty) (n K : ℕ) (hk : 0 < K) :
    K * (joins P W n).card ≤ 2 * P.card * W.card +
      K^2 * overhead K * h * W.card^2 := by
  have map : ∀ p ∈ P, pin p ∈ W := fun p h => (hp p h).1
  have bound := sum_le_sum (s:=W) (fun v _ => row_bound hp hf hw n K v)
  have wrap : (∑ p ∈ P, (choices P (portion W K (pin p)) n p).card) =
      ∑ v ∈ W, ∑ p ∈ fibres P v, (choices P (portion W K v) n p).card := by
    refine (Finset.sum_fiberwise_of_maps_to map
      (fun p => (choices P (portion W K (pin p)) n p).card)).symm.trans ?_
    exact sum_congr rfl fun v _ => sum_congr rfl fun p hm => by rw [(mem_filter.mp hm).2]
  have pc : (∑ v ∈ W, (fibres P v).card) = P.card := by
    simpa [fibres] using Finset.sum_fiberwise_of_maps_to map (fun _ => (1:ℕ))
  rw [← mul_sum,← wrap,sum_add_distrib,← sum_mul,pc,sum_const,nsmul_eq_mul,Nat.cast_id] at bound
  apply (join_loss P map hw n K hk).trans
  exact (Nat.add_le_add_left bound _).trans (by ring_nf; exact le_rfl)

def ceiling (n : ℕ) : ℕ := 2*n/3

def tailset (A : Set ℕ) (F : NSet) (h n : ℕ) :=
  (range (ceiling n + 1)).filter fun t => (reps A F (h-1) t).Nonempty

def mirror (T : NSet) :=
  T.image (fun t : ℕ => (t:ℤ)) ∪ T.image (fun t : ℕ => -(t:ℤ))

lemma mirror_bound (T : NSet) : (mirror T).card ≤ 2*T.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma tail_bound (A : Set ℕ) (F : NSet) (h n : ℕ) :
    (tailset A F h n).card ≤ (box A n).card^(h-1) := by
  apply le_trans _ (card_nsmul_le (s := box A n) (n := h-1))
  apply card_le_card
  intro t ht
  obtain ⟨h1,S,hS⟩ := mem_filter.mp ht
  obtain ⟨ha,hc,he⟩ := mem_reps.mp hS
  have h := mem_range.mp h1
  unfold ceiling at h
  exact he ▸ sum_mem ha hc.le (show (∑ a ∈ S, a) ≤ n by omega)


lemma tail_mem {A : Set ℕ} {F S : NSet} {h n x a : ℕ}
    (hx : x ≤ ceiling n) (hs : S ∈ reps A F h x) (hm : a ∈ S) :
    ∃ u ∈ tailset A F h n, x = a+u := by
  obtain ⟨ha,hc,he⟩ := mem_reps.mp hs
  let R := S.erase a
  have eq : a + ∑ b ∈ R, b = x := (add_sum_erase S _ hm).trans he
  refine ⟨_,mem_filter.mpr ⟨mem_range.mpr (by omega),R,mem_reps.mpr ⟨?_,?_,rfl⟩⟩,eq.symm⟩
  · exact fun b hb => ha b (mem_of_mem_erase hb)
  · rw [show R = S.erase a by rfl, card_erase_of_mem hm,hc]

def okay (x n : ℕ) (E : NSet) : Prop := x ≤ ceiling n ∧ x ∉ E

def links (f : ℕ → NSet) (n : ℕ) :=
  (range (ceiling n + 1)).biUnion fun x => (f x).image fun a => (x,a)

lemma mem_links {f : ℕ → NSet} {n x a : ℕ} :
    (x,a) ∈ links f n ↔ x ≤ ceiling n ∧ a ∈ f x := by
  simp [links,Nat.lt_succ_iff]

lemma links_bound {h : ℕ} {f : ℕ → NSet} (hf : ∀ x, (f x).card ≤ h) (n : ℕ) :
    (links f n).card ≤ (n+1)*h := by
  have hh : ceiling n ≤ n := by unfold ceiling; omega
  calc
    _ ≤ ∑ x ∈ range (ceiling n+1), ((f x).image fun a => (x,a)).card := card_biUnion_le
    _ ≤ ∑ _ ∈ range (ceiling n+1), h := sum_le_sum fun x _ => card_image_le.trans (hf x)
    _ ≤ _ := by simp; gcongr

lemma supports {A : Set ℕ} {k b : ℕ} (hb : OrdinaryFrom A (k+2) b)
    (F : NSet) (n : ℕ) :
    ∃ f : ℕ → NSet, (∀ x, (f x).card ≤ k+2) ∧
      (∀ x, okay x n (exceptions (box A n) F k b) → f x ∈ reps A F (k+2) x) ∧
      ∀ p ∈ links f n, pin p ∈ mirror (tailset A F (k+2) n) ∧ p.2 ∈ f p.1 := by
  let E := exceptions (box A n) F k b
  have ex (x : ℕ) : ∃ S : NSet, (okay x n E → S ∈ reps A F (k+2) x) ∧
      (¬okay x n E → S = ∅) := by
    by_cases hx : okay x n E
    · have l := hx.1
      unfold ceiling at l
      obtain ⟨s,h⟩ := lift_regular F hb (show x ≤ n by omega) hx.2
      exact ⟨s,fun _ => mem_reps.mpr h,fun h => (h hx).elim⟩
    exact ⟨∅,fun h => (hx h).elim,fun _ => rfl⟩
  choose f hf using ex
  refine ⟨f,?_,fun x => (hf x).1,?_⟩
  · intro x
    by_cases h : okay x n E
    · exact (mem_reps.mp ((hf x).1 h)).2.1.le
    · simp [(hf x).2 h]
  · rintro ⟨x,a⟩ h
    obtain ⟨hx,ha⟩ := mem_links.mp h
    have hh : okay x n E := by
      by_contra z
      simp [(hf x).2 z] at ha
    obtain ⟨u,hu,he⟩ := tail_mem hx ((hf x).1 hh) ha
    exact ⟨mem_union_right _ (mem_image.mpr ⟨u,hu,by dsimp [pin]; omega⟩),ha⟩

def cuts (T E : NSet) (g : ℕ → NSet) (n t : ℕ) :=
  (range (ceiling n + 1)).filter fun x =>
    x + t ≤ n ∧ n-t-x ≤ ceiling n ∧ x ∉ E ∪ (g t + T) ∧ n-t-x ∉ E ∪ (g t + T)

lemma enough_cuts (T E : NSet) (g : ℕ → NSet) (n : ℕ) {t : ℕ} (ht : t ≤ ceiling n) :
    n/3 ≤ (cuts T E g n t).card + 2*(E.card + (g t).card*T.card) := by
  let R := E ∪ (g t + T)
  let J := R.image fun y => n-t-y
  let pred := fun i => n-t-ceiling n + i
  have sub : (range (n/3)).image pred ⊆ cuts T E g n t ∪ R ∪ J := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have h := mem_range.mp hi
    have sub1 : pred i + t ≤ n := by unfold pred; unfold ceiling at *; omega
    by_cases hz : pred i ∈ R
    · exact mem_union_left _ (mem_union_right _ hz)
    by_cases hy : n-t-pred i ∈ R
    · exact mem_union_right _ (mem_image.mpr ⟨_,hy,by omega⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_range.mpr (by unfold pred; unfold ceiling at *; omega),sub1,
        by unfold pred; unfold ceiling at *; omega,hz,hy⟩))
  have eq : ((range (n/3)).image pred).card = n/3 := by
    rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),card_range]
  have l : R.card ≤ E.card + (g t).card*T.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_add_le _)
  calc
    _ ≤ _ := eq.symm.le.trans (card_le_card sub)
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_left l _)) (card_image_le.trans l))
    _ = _ := by ring


def routes (T E : NSet) (g : ℕ → NSet) (n : ℕ) :=
  (T ×ˢ range (ceiling n + 1)).filter fun p => p.2 ∈ cuts T E g n p.1

lemma routes_count (T E : NSet) (g : ℕ → NSet) (n : ℕ) :
    (routes T E g n).card = ∑ t ∈ T, (cuts T E g n t).card := by
  rw [routes,
    rect_count T _ (fun t x => x ∈ cuts T E g n t)]
  apply sum_congr rfl
  intro t _
  congr 1
  ext x
  simp only [mem_filter,cuts,and_iff_right_iff_imp]
  tauto

def witnesses (R : Finset NSet) : Flags :=
  R.biUnion fun S => (S.powerset ×ˢ S.powerset).image fun r => (∑ a ∈ r.1, a, ∑ a ∈ r.2, a)

def taken (n : ℕ) (J : Finset ((ℕ × ℕ) × ℕ × ℕ)) :=
  J.image fun r => (n-r.1.1-r.2.1,r.1.1)

lemma wit_count (A : Set ℕ) (F : NSet) (l n : ℕ) :
    (witnesses (reps A F l n)).card ≤ (reps A F l n).card * (2^l)^2 := by
  apply card_biUnion_le.trans
  rw [show (reps A F l n).card * (2^l)^2 = ∑ _ ∈ reps A F l n, (2^l)^2 by simp]
  refine sum_le_sum fun S hs => card_image_le.trans ?_
  rw [card_product,card_powerset, (mem_reps.mp hs).2.1,sq]

lemma reps_union {A : Set ℕ} {F S T : NSet} {i j x y : ℕ}
    (hs : S ∈ reps A F i x) (ht : T ∈ reps A F j y) (dis : Disjoint S T) :
    S ∪ T ∈ reps A F (i+j) (x+y) := by
  obtain ⟨a,b,c⟩ := mem_reps.mp hs
  obtain ⟨d,e,f⟩ := mem_reps.mp ht
  refine mem_reps.mpr ⟨?_,?_,?_⟩
  · intro u hu
    exact (mem_union.mp hu).elim (a _) (d _)
  · rw [card_union_of_disjoint dis,b,e]
  · rw [sum_union dis,c,f]

lemma route_cover {A : Set ℕ} {F E : NSet} {h n : ℕ} {g f : ℕ → NSet}
    (hg : ∀ t ∈ tailset A F h n, g t ∈ reps A F (h-1) t)
    (hf : ∀ x, okay x n E → f x ∈ reps A F h x) :
    routes (tailset A F h n) E g n ⊆
      taken n (joins (links f n) (mirror (tailset A F h n)) n) ∪
      witnesses (reps A F (3*h-1) n) := by
  let T := tailset A F h n
  rintro ⟨t,x⟩ hr
  obtain ⟨ht,hc⟩ := mem_filter.mp hr
  obtain ⟨mt,_⟩ := mem_product.mp ht
  obtain ⟨xr,le,yr,xx,yy⟩ := mem_filter.mp hc
  let y := n-t-x
  change x+t ≤ n at le
  change y ≤ ceiling n at yr
  have xc : x ≤ ceiling n := Nat.le_of_lt_succ (mem_range.mp xr)
  have ex : f x ∈ reps A F h x :=
    hf x ⟨xc,fun h => xx (mem_union_left _ h)⟩
  have ey : f y ∈ reps A F h y :=
    hf y ⟨yr,fun h => yy (mem_union_left _ h)⟩
  have eq : x+y+t=n := by unfold y; omega
  by_cases sep : Disjoint (f x) (f y)
  · have away (z) (hz : z ≤ ceiling n) (sz : f z ∈ reps A F h z)
        (hn : z ∉ E ∪ (g t + T)) : Disjoint (f z) (g t) := by
      refine disjoint_left.mpr fun a ha aa => ?_
      obtain ⟨u,hu,he⟩ := tail_mem hz sz ha
      exact hn (mem_union_right _ (mem_add.mpr ⟨a,aa,u,hu,he.symm⟩))
    have more : Disjoint (f x ∪ f y) (g t) :=
      disjoint_union_left.mpr ⟨away x xc ex xx,away y yr ey yy⟩
    have claim := reps_union (reps_union ex ey sep) (hg t mt) more
    rw [eq, show h+h+(h-1) = 3*h-1 by omega] at claim
    refine mem_union_right _ (mem_biUnion.mpr ⟨_,claim,mem_image.mpr
      ⟨(g t,f x),mem_product.mpr ⟨mem_powerset.mpr subset_union_right,
        mem_powerset.mpr (subset_union_left.trans subset_union_left)⟩,?_⟩⟩)
    exact Prod.ext (mem_reps.mp (hg t mt)).2.2 (mem_reps.mp ex).2.2
  · obtain ⟨a,hx,hy⟩ := not_disjoint_iff.mp sep
    refine mem_union_left _ (mem_image.mpr ⟨((x,a),(y,a)),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_links.mpr ⟨xc,hx⟩,mem_links.mpr ⟨yr,hy⟩⟩,rfl,?_⟩,?_⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨t,mt,by dsimp [pin,shift]; omega⟩)
    · exact Prod.ext (by dsimp; omega) rfl


def reserve (h : ℕ) := (512*h)^2 * overhead (512*h) * h

lemma short_enough {n t b h j r : ℕ} (hh : 2 ≤ h) (hn : 128 ≤ n)
    (h1 : 12*(b+reserve h*t) ≤ n)
    (h2 : t*(n/3) ≤ j+r+t*(2*b))
    (h3 : 512*h*j ≤ 2*((n+1)*h)*(2*t) + reserve h * (2*t)^2) :
    n*t ≤ 8*r := by
  have hj : 32*j ≤ n*t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 512*h by omega)
    have low : 1 ≤ n := by omega
    have v : 12*(reserve h*t) ≤ n := by omega
    nlinarith only [Nat.mul_le_mul_right t v,Nat.mul_le_mul_right (n*t) hh,
      Nat.mul_le_mul_right (h*t) low, h3]
  have cut : n ≤ 3*(n/3)+2 := by omega
  have h4 : 12*b ≤ n := by omega
  nlinarith only [h2,hj,Nat.mul_le_mul_right t hn, Nat.mul_le_mul_right t h4,
    Nat.mul_le_mul_right t cut]

lemma tail_many {A : Set ℕ} {k b n : ℕ} (hb : OrdinaryFrom A (k+2) b)
    (F : NSet) (small : 12*(b+(F.card+2)*(box A n).card^(k+1)) ≤ n) :
    n ≤ 2*(box A n).card * (tailset A F (k+2) n).card := by
  let E := exceptions (box A n) F k b
  let B := box A n
  let T := tailset A F (k+2) n
  have sub : range (ceiling n + 1) ⊆ E ∪ (B + T) := by
    intro x hx
    have h : x ≤ ceiling n := Nat.le_of_lt_succ (mem_range.mp hx)
    have l : x ≤ n := by unfold ceiling at h; omega
    by_cases mx : x ∈ E
    · exact mem_union_left _ mx
    obtain ⟨S,ha,hc,he⟩ := lift_regular F hb l mx
    obtain ⟨a,hm⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨u,hu,eq⟩ := tail_mem h (mem_reps.mpr ⟨ha,hc,he⟩) hm
    have ab : a ∈ B := box_mem.mpr (Or.inr ⟨(ha a hm).1,by omega⟩)
    exact mem_union_right _ (mem_add.mpr ⟨a,ab,u,hu,eq.symm⟩)
  have c := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (exceptions_bound _ _ _ _) card_add_le))
  rw [card_range] at c
  change n ≤ 2*B.card*T.card
  rw [mul_assoc]
  unfold ceiling B at *
  omega

/-- A finite count at a single scale. T consists of the available sums of
h−1 distinct terms below two thirds of the target. -/
theorem sparse_finite {A : Set ℕ} {k b n : ℕ} (hb : OrdinaryFrom A (k+2) b)
    (F : NSet) (hn : 128 ≤ n)
    (small : 12*(b+(F.card+2+(k+2)+reserve (k+2))*(box A n).card^(k+1)) ≤ n) :
    n ≤ 2*(box A n).card * (tailset A F (k+2) n).card ∧
    n*(tailset A F (k+2) n).card ≤
      8*((reps A F (3*(k+2)-1) n).card*(2^(3*(k+2)-1))^2) := by
  let h := k+2
  let E := exceptions (box A n) F k b
  let T := tailset A F h n
  let W := mirror T
  let d := (box A n).card^(k+1)
  have he : E.card ≤ b+(F.card+2)*d := exceptions_bound _ _ _ _
  have ht : T.card ≤ d := tail_bound A F (k+2) n
  have sc : 12*(E.card + h*T.card + reserve h*T.card) ≤ n := by
    calc
      _ ≤ 12*(b+(F.card+2)*d+h*d+reserve h*d) := by gcongr
      _ = 12*(b+(F.card+2+h+reserve h)*d) := by ring
      _ ≤ n := small
  have many := tail_many hb (n:=n) F (le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show F.card+2 ≤ F.card+2+(k+2)+reserve (k+2) by omega)) _)) small)
  refine ⟨many,?_⟩
  have nz : 0 < T.card := Nat.pos_of_mul_pos_left ((by omega : 0 < n).trans_le many)
  have ne : W.Nonempty := by
    obtain ⟨t,mt⟩ := card_pos.mp nz
    exact ⟨_,mem_union_left _ (mem_image_of_mem _ mt)⟩
  obtain ⟨f,hf,hff,flags⟩ := supports hb F n
  have ex (t : ℕ) : ∃ S : NSet, t ∈ T → S ∈ reps A F (h-1) t := by
    by_cases hh : t ∈ T
    · obtain ⟨s,hs⟩ := (mem_filter.mp hh).2
      exact ⟨s,fun _ => hs⟩
    exact ⟨∅,fun hm => (hh hm).elim⟩
  choose g hg using ex
  let J := joins (links f n) W n
  let R := (reps A F (3*h-1) n).card*(2^(3*h-1))^2
  have top : (routes T E g n).card ≤ J.card + R :=
    (card_le_card (route_cover hg hff)).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le (wit_count ..)))
  apply short_enough (j:=J.card) (h:=h) (b:=E.card + h*T.card) (by unfold h; omega) hn sc
  · have each (t) (mt : t ∈ T) : n/3 ≤ (cuts T E g n t).card + 2*(E.card+h*T.card) := by
      have l : t ≤ ceiling n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp mt).1)
      have c : (g t).card ≤ h := (mem_reps.mp (hg t mt)).2.1.le.trans (Nat.sub_le _ _)
      exact (enough_cuts T E g n l).trans (by gcongr)
    have total := sum_le_sum (s:=T) each
    rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      Nat.cast_id,← routes_count] at total
    exact total.trans (Nat.add_le_add_right top _)
  · have K : 0 < 512*h := by unfold h; omega
    apply (flag_bound flags hf ne n (512*h) K).trans
    change 2 * (links f n).card * W.card + reserve h * W.card^2 ≤ _
    have mw : W.card ≤ 2*T.card := mirror_bound _
    have ll : (links f n).card ≤ (n+1)*h := links_bound hf _
    gcongr


open Erdos338
/-- The integer-quantified version of M(n)^(h−1) = o(n). -/
def Sparse (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ J : ℕ, ∀ᶠ n : ℕ in atTop, J*(box A n).card^(h-1) ≤ n

theorem sparse_resilient {A : Set ℕ} {h : ℕ} (hh : 2 ≤ h)
    (ha : HasOrder A h) (hs : Sparse A h) :
    ∀ᶠ n : ℕ in atTop, ∀ F : NSet, 16*F.card*(box A n).card^(h-1) ≤ n →
      n^2 ≤ 16*(box A n).card * ((reps A F (3*h-1) n).card*(2^(3*h-1))^2) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, h=k+2 := ⟨h-2,by omega⟩
  obtain ⟨b,hb⟩ := eventually_atTop.mp ha
  let L := 2+(k+2)+reserve (k+2)
  refine ((eventually_ge_atTop (128+96*b)).and (hs (96*L))).mono ?_
  rintro n ⟨hn,ht⟩ F hf
  let d := (box A n).card^(k+1)
  have tiny : 12*(b+(F.card+2+(k+2)+reserve (k+2))*d) ≤ n := by
    rw [show F.card+2+(k+2)+reserve (k+2)=F.card+L by unfold L; omega,add_mul]
    change 16*F.card*d ≤ n at hf
    change 96*L*d ≤ n at ht
    rw [mul_assoc] at ht
    rw [mul_assoc] at hf
    omega
  obtain ⟨size,wt⟩ := sparse_finite (A:=A) (b:=b) (k:=k) hb F
    (show 128 ≤ n by omega) tiny
  calc
    _ ≤ n*(2*(box A n).card*(tailset A F (k+2) n).card) := by
      rw [sq]; exact Nat.mul_le_mul_left _ size
    _ = 2*(box A n).card * (n*(tailset A F (k+2) n).card) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ wt).trans (by ring_nf; exact le_rfl)

theorem sparse_packing {A : Set ℕ} {h : ℕ} (hh : 2 ≤ h)
    (ha : HasOrder A h) (hs : Sparse A h) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : NSet) (k : ℕ),
      16*(F.card + (3*h-1)*k)*(box A n).card^(h-1) ≤ n →
      ∃ T : Finset NSet, T.card = k+1 ∧ T ⊆ reps A F (3*h-1) n ∧
        ∀ S ∈ T, ∀ U ∈ T, S ≠ U → Disjoint S U := by
  refine ((eventually_ge_atTop (1:ℕ)).and (sparse_resilient hh ha hs)).mono ?_
  rintro n ⟨hn,hr⟩
  have one (F : NSet) (hc : 16*F.card*(box A n).card^(h-1) ≤ n) :
      (reps A F (3*h-1) n).Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have he := hr F hc
    rw [Nat.eq_zero_of_le_zero hz,zero_mul,mul_zero] at he
    exact (not_lt_of_ge he) (pow_pos hn 2)
  intro F k
  induction k generalizing F with
  | zero =>
    intro hc
    obtain ⟨S,hm⟩ := one F (by simpa using hc)
    exact ⟨{S},by simp, singleton_subset_iff.mpr hm, by simp⟩
  | succ k ih =>
    intro hc
    have hf : 16*F.card*(box A n).card^(h-1) ≤ n := by
      apply le_trans _ hc
      gcongr
      exact Nat.le_add_right ..
    obtain ⟨S,hm⟩ := one F hf
    obtain ⟨_,hcS,_⟩ := mem_reps.mp hm
    have hu : 16*((F ∪ S).card + (3*h-1)*k)*(box A n).card^(h-1) ≤ n := by
      have hd := card_union_le F S
      rw [hcS] at hd
      apply le_trans _ hc
      have hle : (F ∪ S).card + (3*h-1)*k ≤ F.card + (3*h-1)*(k+1) := by
        rw [mul_add,mul_one]
        omega
      gcongr
    obtain ⟨T,ht,hts,hdis⟩ := ih (F ∪ S) hu
    have good (U : NSet) (hu' : U ∈ T) : U ∈ reps A F (3*h-1) n ∧ Disjoint U S := by
      obtain ⟨hx,hy,hz⟩ := mem_reps.mp (hts hu')
      refine ⟨mem_reps.mpr ⟨?_,hy,hz⟩,disjoint_left.mpr ?_⟩
      · intro a h
        obtain ⟨l,m,r⟩ := hx a h
        exact ⟨l,m,fun e => r (mem_union_left _ e)⟩
      intro a h j
      exact (hx a h).2.2 (mem_union_right _ j)
    have hnS : S ∉ T := by
      intro hi
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
      exact disjoint_left.mp (good S hi).2 hx hx
    refine ⟨insert S T,by rw [card_insert_of_notMem hnS,ht],?_,?_⟩
    · intro U h
      rcases mem_insert.mp h with rfl|e
      · exact hm
      exact (good U e).1
    intro U hu' V hv' ne
    rcases mem_insert.mp hu' with rfl|a
    · rcases mem_insert.mp hv' with rfl|b
      · exact (ne rfl).elim
      exact (good V b).2.symm
    rcases mem_insert.mp hv' with rfl|b
    · exact (good U a).2
    exact hdis U a V b ne

/-- The bound in the language of restricted order, with repetition
allowed only in the ordinary-order hypothesis. -/
theorem sparse_order {A : Set ℕ} {h : ℕ} (hh : 2 ≤ h)
    (ha : HasOrder A h) (hs : Sparse A h) : HasRestrictedOrder A (3*h-1) := by
  refine (sparse_packing hh ha hs).mono fun n hn => ?_
  obtain ⟨T,hc,hs',_⟩ := hn ∅ 0 (by simp)
  obtain ⟨S,hS⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨haa,hbb,hcc⟩ := mem_reps.mp (hs' hS)
  exact ⟨S,fun x hx => (haa _ hx).1,hbb.le,hcc⟩


end Domino

#print axioms Domino.mem_starts
#print axioms Domino.zero_pop
#print axioms Domino.rect_count
#print axioms Domino.swap_count
#print axioms Domino.pop_bound
#print axioms Domino.three_bound
#print axioms Domino.small_diff
#print axioms Domino.few_common
#print axioms Domino.few_rejected
#print axioms Domino.common_mass
#print axioms Domino.many_cols
#print axioms Domino.overlap_upper
#print axioms Domino.total_loss
#print axioms Domino.anchor
#print axioms Domino.load_first
#print axioms Domino.load_encode
#print axioms Domino.growth_arith
#print axioms Domino.expand
#print axioms Domino.next_ge
#print axioms Domino.telescope
#print axioms Domino.count_loss
#print axioms Domino.extract
#print axioms Domino.midpoint_power
#print axioms Domino.box_mem
#print axioms Domino.box_pos
#print axioms Domino.signs_card
#print axioms Domino.vertex_card
#print axioms Domino.encode_conflicts
#print axioms Domino.conflicts_bound
#print axioms Domino.pad
#print axioms Domino.exceptions_bound
#print axioms Domino.lift_regular
#print axioms Domino.mem_reps
#print axioms Domino.sum_mem
#print axioms Domino.split_off
#print axioms Domino.splits_card
#print axioms Domino.combine
#print axioms Domino.splitting
#print axioms Domino.cost_pos
#print axioms Domino.polynomial
#print axioms Domino.Thin.near
#print axioms Domino.covers_prefix
#print axioms Domino.box_large
#print axioms Domino.margin_arith
#print axioms Domino.loss_large
#print axioms Domino.choose_margin
#print axioms Domino.uniform_errors
#print axioms Domino.representation_count
#print axioms Domino.resilient
#print axioms Domino.packing
#print axioms Domino.restricted_order
#print axioms Domino.restricted_order_thin
#print axioms Domino.tail_estimate
#print axioms Domino.large_packing
#print axioms Domino.pin_unique
#print axioms Domino.choice_square
#print axioms Domino.portion_size
#print axioms Domino.choices_size
#print axioms Domino.row_bound
#print axioms Domino.omitted_shifts
#print axioms Domino.join_loss
#print axioms Domino.flag_bound
#print axioms Domino.mirror_bound
#print axioms Domino.tail_bound
#print axioms Domino.tail_mem
#print axioms Domino.mem_links
#print axioms Domino.links_bound
#print axioms Domino.supports
#print axioms Domino.enough_cuts
#print axioms Domino.routes_count
#print axioms Domino.wit_count
#print axioms Domino.reps_union
#print axioms Domino.route_cover
#print axioms Domino.short_enough
#print axioms Domino.tail_many
#print axioms Domino.sparse_finite
#print axioms Domino.sparse_resilient
#print axioms Domino.sparse_packing
#print axioms Domino.sparse_order
