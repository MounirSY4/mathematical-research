/-
The complexity of completing a Sidon set
Mounir Sy
Mounir Sy directed this work with OpenAI Codex.
20 December 2026. Lean 4.33.0 with Mathlib v4.33.0.

Motivation: Cilleruelo and Nathanson, Perfect difference sets constructed
from Sidon sets, Section 4.2, Problem 4.2 (Problem 2 in arXiv:math/0609244).

The arithmetic input is a set of integers. Perfect requires positive elements
and a unique lower endpoint for each positive difference. The topology on
characteristic functions is the product topology with discrete coordinates.

SidonTrees.extension_equiv codes compatible choices by individual marks.
SidonTrees.fixed_interval, analytic_hard, analytic_completion and
no_borel_test give the descriptive complexity, including the restriction
to the infinite subsets between two fixed positive Sidon sets.
SidonTrees.completion_iff characterises completion by accessibility.
SidonTrees.one_omission and SidonTrees.finite_demands give a counterexample
with just one prescribed omission. SidonTrees.spectrum_classification
characterises all families of simultaneous requests on the label sequence.
SidonTrees.powers_of_ten states the concrete example without parameters.
SidonTrees.local_universality and local_spectra impose any finite initial
segment and arbitrarily sparse growth on all positive Sidon extensions.
SidonTrees.generic_perfect and obstruction_dense concern Baire category.
SidonTrees.no_borel_selector and no_borel_rates concern the subspace of
extendible inputs. For the geometric model take Layout := standard.
-/
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Countable.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough

set_option autoImplicit false
set_option maxHeartbeats 1500000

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

lemma seeds_antitone (C : Conflict) {T U : Set ℕ} (s : T ⊆ U) :
    seed C U ⊆ seed C T := by
  rintro x (p|⟨i,h,rfl⟩)
  · exact Or.inl p
  exact Or.inr ⟨i,fun a => h (s a),rfl⟩

lemma anchor_mem (C : Conflict) (T : Set ℕ) (i : ℕ) : anchors i ⊆ seed C T :=
  fun _ p => Or.inl (Or.inr ⟨i,Or.inl p⟩)

theorem seed_infinite (C : Conflict) (T : Set ℕ) : (seed C T).Infinite := by
  have inj : Function.Injective (fun i : ℕ => 10*scale (4*i+1)) := by
    intro i j h
    have e : scale (4*i+1) = scale (4*j+1) := by dsimp at h;omega
    have := scale_injective e
    omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro x ⟨i,rfl⟩
  exact anchor_mem C T i (by simp [anchors,pins])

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

lemma switch_gate (i : ℕ) : switch i ∈ gates i := Set.mem_insert _ _

lemma switch_band (i : ℕ) : Band (4*i+1) (switch i) :=
  (Place.gates_iff (S:=∅) |>.mpr (switch_gate i)).band

lemma switch_injective : Function.Injective switch := by
  intro i j h
  have b := switch_band i
  rw [h] at b
  have := b.tag (switch_band j)
  omega

lemma switch_outside (C : Conflict) (i : ℕ) : switch i ∉ core C := by
  rintro (p|⟨j,(a|⟨_,a⟩|⟨q,a⟩)⟩)
  · have g := origin_small p (4*i+1)
    have r := switch_band i
    unfold Band at r
    omega
  · have g : switch i ∈ gates j := Set.mem_insert_of_mem _ a
    have := (switch_band i).tag ((Place.gates_iff (S:=∅)).mpr g).band
    have e : i=j := by omega
    subst j
    have := key_le i
    have := key_pos i
    simp only [anchors,pins,Set.mem_insert_iff,Set.mem_singleton_iff,switch,tip] at a
    omega
  · have := (switch_band i).tag ((Place.guard_iff (S:=∅)).mpr a).band
    omega
  have := (switch_band i).tag ((Place.offer_iff (S:=∅)).mpr ⟨q.regular,a⟩).band
  omega

lemma switch_mem : switch i ∈ seed C T ↔ i ∉ T := by
  constructor
  · rintro (p|⟨j,q,w⟩)
    · exact (switch_outside _ _ p).elim
    exact switch_injective w ▸ q
  exact fun p => Or.inr ⟨_,p,rfl⟩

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

def solvable : Set Bits := {a | Extendible (readSet a)}

variable [Layout]

def reduction (p : Stream → Stream) (x : Stream) : Bits :=
  bits (seed conflict (vertices (p x) x))

lemma reduction_iff (p : Stream → Stream) (x : Stream) :
    reduction p x ∈ solvable ↔ Accepts (p x) x := by
  change Extendible (readSet (bits _)) ↔ _
  rw [read_bits,encode_path]

lemma continuous_reduction {p : Stream → Stream} (hp : Continuous p) :
    Continuous (reduction p) := by
  apply continuous_pi
  intro z
  by_cases h : ∃ i, switch i=z
  · obtain ⟨i,rfl⟩ := h
    let f : ℕ → Bool := fun n => decide (n=0)
    have c : Continuous f := continuous_of_discreteTopology
    have eq : (fun x => reduction p x (switch i)) =
        f ∘ (fun x => p x (code (level i) x (row i))) := by
      funext x
      simp [reduction,bits,switch_mem,vertices,f]
    rw [eq]
    exact c.comp (continuous_value p hp _ (continuous_code _ _))
  have eq : (fun x => reduction p x z) = (fun _ : Stream => bits (core conflict) z) := by
    funext x
    have w : z ∉ switch '' (vertices (p x) x)ᶜ := fun ⟨i,_,e⟩ => h ⟨i,e⟩
    simp [reduction,bits,seed,w]
  rw [eq]
  exact continuous_const

omit [Layout] in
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

omit [Layout] in
/-- The upper bound on complexity, for all sets of integers. -/
theorem analytic_completion : AnalyticSet solvable := by
  let F := {q : Bits × Bits | readSet q.1 ⊆ readSet q.2 ∧ Perfect (readSet q.2)}
  have e : solvable=Prod.fst '' F := by
    ext a
    constructor
    · rintro ⟨B,s,p⟩
      refine ⟨(a,bits B),?_,rfl⟩
      change readSet a ⊆ readSet (bits B) ∧ Perfect (readSet (bits B))
      rw [read_bits]
      exact ⟨s,p⟩
    rintro ⟨⟨a,b⟩,⟨s,p⟩,rfl⟩
    exact ⟨readSet b,s,p⟩
  rw [e]
  exact measurable_witnesses.analyticSet_image measurable_fst

def lower : Set ℤ := core conflict
def upper : Set ℤ := seed conflict ∅

lemma lower_eq : lower=seed conflict Set.univ := by
  simp [lower,seed]

lemma reduction_bounds (p : Stream → Stream) (x : Stream) :
    lower ⊆ readSet (reduction p x) ∧ readSet (reduction p x) ⊆ upper := by
  unfold reduction
  rw [read_bits]
  exact ⟨core_lower _ _,seeds_antitone _ (Set.empty_subset _)⟩

/-- Every analytic subset of Baire space reduces continuously to
completion. Every output lies in the same fixed interval of sets. -/
theorem analytic_hard {A : Set Stream} (h : AnalyticSet A) :
    ∃ f : Stream → Bits, Continuous f ∧ ∀ x,
      (lower ⊆ readSet (f x) ∧ readSet (f x) ⊆ upper) ∧
      (x ∈ A ↔ Extendible (readSet (f x))) := by
  obtain ⟨p,hp⟩ := universal_codes h
  exact ⟨reduction (fun _ => p),continuous_reduction continuous_const,
    fun x => ⟨reduction_bounds _ _,(hp x).symm.trans (reduction_iff (fun _ => p) x).symm⟩⟩

theorem no_borel_test (D : Set Bits)
    (spec : ∀ a : Bits, lower ⊆ readSet a → readSet a ⊆ upper →
      (a ∈ D ↔ Extendible (readSet a))) : ¬ MeasurableSet D := by
  intro h
  have e : {p : Stream | Accepts p p} = (reduction id) ⁻¹' D := by
    ext x
    have b := reduction_bounds id x
    exact (reduction_iff id x).symm.trans (spec _ b.1 b.2).symm
  exact diagonal_not_borel (e.symm ▸ h.preimage (continuous_reduction continuous_id).measurable)

omit [Layout] in
theorem not_borel : ¬MeasurableSet solvable := by
  let _ : Layout := standard
  exact no_borel_test _ fun _ _ _ => Iff.rfl

theorem fixed_interval : lower.Infinite ∧ lower ⊆ upper ∧ Positive upper ∧ Sidon upper := by
  rw [lower_eq]
  exact ⟨seed_infinite _ _,seeds_antitone _ (Set.empty_subset _),seed_valid _ _⟩

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! A test on finite sets of additional points. A state is eliminated as
soon as all of its immediate successors have been eliminated. Acc is
Lean's inductive accessibility predicate, with no bound on the rank. -/

abbrev State := ℕ × Finset ℤ

def root : State := (0,∅)

def augment (A : Set ℤ) (u : State) := A ∪ (u.2 : Set ℤ)

def Child (A : Set ℤ) (v u : State) : Prop :=
  v.1=u.1+1 ∧
  (∃ x : ℤ, v.2=insert x (insert (x+(u.1+1:ℤ)) u.2)) ∧
  Positive (augment A v) ∧ Sidon (augment A v)

variable {A B : Set ℤ} {u v : State}

lemma Child.sub (h : Child A v u) : augment A u ⊆ augment A v := by
  obtain ⟨x,e⟩ := h.2.1
  rintro y (a|b)
  · exact Or.inl a
  right
  simp only [Finset.mem_coe,e,Finset.mem_insert]
  exact Or.inr (Or.inr b)

lemma Child.gap (h : Child A v u) : Gap (augment A v) (u.1+1) := by
  obtain ⟨x,e⟩ := h.2.1
  exact ⟨x,Or.inr (by simp [e]),Or.inr (by simp [e])⟩

lemma blocked (a : Acc (Child A) u) (p : Perfect B) : ¬augment A u ⊆ B := by
  induction a with
  | intro u _ ih =>
    intro b
    obtain ⟨x,⟨h,k⟩,_⟩ := p.2 (u.1+1) (by omega)
    let v : State := (u.1+1, insert x (insert (x+(u.1+1:ℤ)) u.2))
    have t : augment A v ⊆ B := by
      rintro y (c|d)
      · exact b (Or.inl c)
      simp only [v,Finset.mem_coe,Finset.mem_insert] at d
      rcases d with rfl|rfl|e
      · exact h
      · exact k
      exact b (Or.inr e)
    exact ih v ⟨rfl,⟨x,rfl⟩,fun _ e => p.1 (t e),p.sidon.down t⟩ t

lemma continue_branch (a : ¬ Acc (Child A) u) :
    ∃ v, Child A v u ∧ ¬Acc (Child A) v := by
  by_contra! q
  exact a (Acc.intro _ q)

/-- A necessary and sufficient criterion for every set of integers. The
relation only asks for arithmetic checks involving the input and a finite
set of additional points. The starting set need not be decidable. -/
theorem completion_iff (A : Set ℤ) :
    Extendible A ↔ ¬ Acc (Child A) root := by
  constructor
  · rintro ⟨B,sub,p⟩ a
    exact blocked a p (by simpa [augment,root] using sub)
  intro r
  let I := {u : State // ¬Acc (Child A) u}
  have step (u : I) : ∃ v : I, Child A v.val u.val := by
    obtain ⟨v,h,c⟩ := continue_branch u.property
    exact ⟨⟨v,c⟩,h⟩
  choose next ok using step
  let f : ℕ → I := Nat.rec ⟨root,r⟩ (fun _ z => next z)
  let F := fun n => augment A (f n).val
  have a (n : ℕ) : Child A (f (n+1)).val (f n).val := ok (f n)
  have l (n : ℕ) : (f n).val.1=n := by
    induction n with
    | zero => rfl
    | succ n ih => exact (a n).1.trans (congrArg Nat.succ ih)
  have m : Monotone F := monotone_nat_of_le_succ fun n => (a n).sub
  have s : Sidon (⋃ n, F n) :=
    Sidon.chain (fun n => (a n).2.2.2.down (a n).sub) m
  refine ⟨⋃ n, F n,fun x h => Set.mem_iUnion.mpr ⟨0,Or.inl h⟩,?_,?_⟩
  · intro x e
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp e
    exact (a n).2.2.1 ((a n).sub h)
  intro d hd
  let n := (d-1).toNat
  have g : Gap (F (n+1)) ((f n).val.1+1) := (a n).gap
  rw [l,show (n:ℤ)+1=d by unfold n;omega] at g
  exact s.unique hd (g.mono (Set.subset_iUnion _ _))

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! If all unreserved differences have been supplied, no point can
be added, even if the ambient set is allowed to contain negative integers. -/

def MaximalSidon (B : Set ℤ) : Prop :=
  Sidon B ∧ ∀ D : Set ℤ, B ⊆ D → Sidon D → D=B

variable [Layout] {B : Set ℤ} {T : Set ℕ} {C : Conflict}

lemma maximal_filled (h : seed C T ⊆ B) (s : Sidon B)
    (r : ∀ d : ℤ, 0<d → regular d → Gap B d) : MaximalSidon B := by
  refine ⟨s,?_⟩
  intro D sub t
  apply Set.Subset.antisymm _ sub
  intro x hx
  let i := x.natAbs
  let y := 10 * scale (4*i+1)
  have hy : y ∈ B := h (anchor_mem C T i (by simp [y,anchors,pins]))
  have b : Band (4*i+1) (y-x) := by
    have k := scale_bound (4*i+1)
    unfold Band y
    have : - (i:ℤ) ≤ x ∧ x ≤ (i:ℤ) := by unfold i;omega
    constructor <;> omega
  obtain ⟨z,hz,u⟩ := r _ b.positive (fun _ => b.not_scale _)
  have v : x+(y-x) ∈ D := by simpa using sub hy
  have eq : x=z := (t.unique b.positive ⟨_,hx,v⟩).unique ⟨hx,v⟩ ⟨sub hz,sub u⟩
  rwa [eq]

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! A single nonextendible Sidon set with an arbitrary choice of one
omission among infinitely many possible positive differences. -/

def tag (i : ℕ) := (Nat.unpair i).2

def different : Conflict := fun i j => tag i ≠ tag j
def allowed : Set ℕ := {i | level i ≠ tag i}
def exceptOne (n : ℕ) := {i | tag i = n ∧ level i ≠ n}

lemma same_tag {S : Set ℕ} (c : Compatible different S) {i j : ℕ}
    (hi : i ∈ S) (hj : j ∈ S) : tag i=tag j := by
  rcases lt_trichotomy i j with l|rfl|l
  · exact not_not.mp (c.allow hi hj l)
  · rfl
  exact (show tag j=tag i from not_not.mp (c.allow hj hi l)).symm

lemma incompatible_all : ¬CompleteChoice different allowed := by
  rintro ⟨S,sub,c,v⟩
  obtain ⟨i,hi,_⟩ := v 0
  obtain ⟨j,hj,m⟩ := v (tag i)
  exact (sub hj) (m.trans (same_tag c hi hj))

lemma compatible_except (n : ℕ) : Compatible different (exceptOne n) := by
  constructor
  · intro i j hi hj a
    have e : Nat.unpair i=Nat.unpair j := Prod.ext a (hi.1.trans hj.1.symm)
    exact (Nat.pair_unpair i).symm.trans (by rw [e,Nat.pair_unpair])
  intro i j hi hj _ h
  exact h (hi.1.trans hj.1.symm)

def OmitsOnly (B : Set ℤ) (d : ℤ) : Prop :=
  Positive B ∧ MaximalSidon B ∧ ¬Gap B d ∧
    ∀ e : ℤ, 0<e → e≠d → ∃! x : ℤ, x ∈ B ∧ x+e ∈ B

variable [Layout]

lemma omit_label (n : ℕ) :
    ∃ B, seed different allowed ⊆ B ∧ OmitsOnly B (label n) := by
  have sub : exceptOne n ⊆ allowed := fun _ hi e => hi.2 (e.trans hi.1)
  obtain ⟨B,h,p,s,r,g⟩ := (compatible_except n).realise sub
  refine ⟨B,h,p,maximal_filled h s r,?_,?_⟩
  · intro w
    obtain ⟨i,a,b⟩ := (g n).mp w
    exact a.2 b
  intro e q u
  apply s.unique q
  by_cases t : regular e
  · exact r e q t
  unfold regular at t
  push Not at t
  obtain ⟨m,rfl⟩ := t
  have ne : m ≠ n := fun e => u (congrArg label e)
  exact (g m).mpr ⟨Nat.pair m n,by simp [exceptOne,level,tag,ne],by simp [level]⟩

/-- There is a nonextendible set for which even the sole missing
difference in an extension can be prescribed from an unbounded list. -/
theorem one_omission :
    ∃ A : Set ℤ, A.Infinite ∧ Positive A ∧ Sidon A ∧ ¬Extendible A ∧
      ∀ n : ℕ, ∃ B, A ⊆ B ∧ OmitsOnly B (label n) := by
  obtain ⟨p,s⟩ := seed_valid different allowed
  exact ⟨_,seed_infinite _ _,p,s,mt (extension_equiv _ _).mp incompatible_all,omit_label⟩

omit [Layout] in
theorem finite_demands :
    ∃ A : Set ℤ, A.Infinite ∧ Positive A ∧ Sidon A ∧ ¬Extendible A ∧
      ∀ D : Finset ℤ, ∃ B, A ⊆ B ∧ Positive B ∧ MaximalSidon B ∧
        ∀ d ∈ D, 0<d → ∃! x : ℤ, x ∈ B ∧ x+d ∈ B := by
  let _ : Layout := standard
  obtain ⟨A,e,p,s,h,w⟩ := one_omission
  refine ⟨A,e,p,s,h,fun D => ?_⟩
  let n := D.sup Int.toNat
  obtain ⟨B,b,q,t,_,u⟩ := w n
  refine ⟨B,b,q,t,fun d hd pos => u _ pos ?_⟩
  have r : d.toNat ≤ n := Finset.le_sup (f:=Int.toNat) hd
  unfold label
  have := scale_bound (4*n)
  omega

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! Which families of demands for distinguished differences can be met? -/

open Filter Topology MeasureTheory

abbrev Pattern := ℕ → Bool

def Hereditary (H : Set Pattern) : Prop :=
  ∀ ⦃p q⦄, q ∈ H → (∀ n : ℕ, p n=true → q n=true) → p ∈ H

variable [Layout]

def spectrum (A : Set ℤ) : Set Pattern :=
  {p | ∃ B, A ⊆ B ∧ Positive B ∧ Sidon B ∧ ∀ n, p n=true → Gap B (label n)}

def exactSpectrum (A : Set ℤ) : Set Pattern :=
  {p | ∃ B, A ⊆ B ∧ Positive B ∧ MaximalSidon B ∧
    (∀ d : ℤ, 0<d → regular d → Gap B d) ∧
    (∀ n, Gap B (label n) ↔ p n=true)}

variable {A : Set ℤ} {H : Set Pattern} {g : Stream → Pattern} {S : Set ℕ}
  {i j k n : ℕ} {p : Pattern}

lemma exact_subset (A : Set ℤ) : exactSpectrum A ⊆ spectrum A := by
  rintro p ⟨B,s,b,m,_,q⟩
  exact ⟨B,s,b,m.1,fun n => (q n).mpr⟩

lemma hereditary_spectrum (A : Set ℤ) : Hereditary (spectrum A) := by
  rintro p q ⟨B,s,b,m,u⟩ e
  exact ⟨B,s,b,m,fun n a => u n (e n a)⟩

lemma nonempty_spectrum (a : Positive A) (s : Sidon A) : (spectrum A).Nonempty :=
  ⟨fun _ => false,A,Set.Subset.rfl,a,s,fun _ h => False.elim (by contradiction)⟩

lemma measurable_patterns (A : Set ℤ) :
    MeasurableSet {q : Pattern × Bits | A ⊆ readSet q.2 ∧ Positive (readSet q.2) ∧
      Sidon (readSet q.2) ∧ ∀ n, q.1 n=true → Gap (readSet q.2) (label n)} := by
  have first (n : ℕ) : Measurable (fun q : Pattern × Bits => q.1 n = true) :=
    ((measurable_pi_apply n).comp measurable_fst).eq measurable_const
  have second (x : ℤ) : Measurable (fun q : Pattern × Bits => x ∈ readSet q.2) :=
    ((measurable_pi_apply x).comp measurable_snd).eq measurable_const
  apply measurableSet_setOfPred.mpr
  apply Measurable.and
  · exact Measurable.forall fun x => Measurable.imp measurable_const (second x)
  apply Measurable.and
  · exact Measurable.forall fun x => (second x).imp measurable_const
  apply Measurable.and
  · apply Measurable.forall
    intro a
    apply Measurable.forall
    intro b
    apply Measurable.forall
    intro c
    apply Measurable.forall
    intro d
    exact (second a).imp ((second b).imp ((second c).imp ((second d).imp measurable_const)))
  exact Measurable.forall fun n => (first n).imp
    (Measurable.exists fun x => (second x).and (second (x+label n)))

theorem analytic_spectrum (A : Set ℤ) : AnalyticSet (spectrum A) := by
  let F := {q : Pattern × Bits | A ⊆ readSet q.2 ∧ Positive (readSet q.2) ∧
      Sidon (readSet q.2) ∧ ∀ n, q.1 n=true → Gap (readSet q.2) (label n)}
  have e : spectrum A=Prod.fst '' F := by
    ext p
    constructor
    · rintro ⟨B,s,a,b,r⟩
      refine ⟨(p,bits B),?_,rfl⟩
      change A ⊆ readSet (bits B) ∧ Positive (readSet (bits B)) ∧
        Sidon (readSet (bits B)) ∧ ∀ n, p n=true → Gap (readSet (bits B)) (label n)
      rw [read_bits]
      exact ⟨s,a,b,r⟩
    rintro ⟨⟨x,b⟩,h,rfl⟩
    exact ⟨readSet b,h⟩
  rw [e]
  exact (measurable_patterns A).analyticSet_image measurable_fst

omit [Layout] in
/-- Continuity in a discrete output coordinate is witnessed by a finite prefix. -/
lemma finite_prefix (cg : Continuous g) (x : Stream) (n : ℕ) :
    ∃ m, ∀ y, Agree m y x → g y n=g x n := by
  by_contra! h
  choose a u v using h
  have l : Tendsto (fun m => g (a m) n) atTop (𝓝 (g x n)) :=
    (((continuous_apply n).comp cg).tendsto x).comp (tendsto_prefixes u)
  rw [nhds_discrete Bool,tendsto_pure] at l
  obtain ⟨m,e⟩ := l.exists
  exact v m e

/-- A vertex consists of a requested coordinate and a word of arbitrary
finite length which certifies the value of that coordinate. -/
def clash : Conflict := fun i j => conflict (tag i) (tag j)

def certificates (g : Stream → Pattern) : Set ℕ :=
  {i | ∀ z, Agree (level (tag i)) z (row (tag i)) → g z (level i)=true}

omit [Layout] in
lemma certified (cg : Continuous g) (x : Stream) (n : ℕ) (q : g x n=true) :
    ∃ i ∈ certificates g, level i=n ∧ Agree (level (tag i)) x (row (tag i)) := by
  obtain ⟨m,s⟩ := finite_prefix cg x n
  obtain ⟨j,r,u⟩ := row_covers m x
  refine ⟨Nat.pair n j,?_,by simp [level],by simpa only [tag,Nat.unpair_pair,r] using u⟩
  intro z a
  simp only [tag,Nat.unpair_pair,r] at a
  rw [show level (Nat.pair n j)=n by simp [level]]
  exact (s z (fun k h => (a k h).trans (u k h).symm)).trans q

omit [Layout] in
lemma Compatible.common_word (c : Compatible clash S) :
    ∃ y : Stream, ∀ i ∈ S, Agree (level (tag i)) y (row (tag i)) := by
  have a (k : ℕ) : ∃ v : ℕ, ∀ i ∈ S, k < level (tag i) → v=row (tag i) k := by
    by_cases q : ∃ j ∈ S, k < level (tag j)
    · obtain ⟨j,hj,t⟩ := q
      refine ⟨row (tag j) k,?_⟩
      intro i hi u
      rcases lt_trichotomy i j with l|rfl|l
      · have w : Agree (min (level (tag i)) (level (tag j))) (row (tag i)) (row (tag j)) :=
          not_not.mp (c.allow hi hj l)
        exact (w k (by omega)).symm
      · rfl
      have w : Agree (min (level (tag j)) (level (tag i))) (row (tag j)) (row (tag i)) :=
        not_not.mp (c.allow hj hi l)
      exact w k (by omega)
    exact ⟨0,fun i hi u => (q ⟨i,hi,u⟩).elim⟩
  choose y e using a
  exact ⟨y,fun i hi k => e k i hi⟩

def encoding (g : Stream → Pattern) := seed clash (certificates g)

lemma dominated (h : p ∈ spectrum (encoding g)) :
    ∃ y, ∀ n, p n=true → g y n=true := by
  obtain ⟨B,sub,a,b,t⟩ := h
  obtain ⟨S,s,c,w⟩ := b.recover a sub
  obtain ⟨y,m⟩ := c.common_word
  refine ⟨y,fun n hn => ?_⟩
  obtain ⟨i,hi,rfl⟩ := (w n).mp (t n hn)
  exact s hi y (m i hi)

lemma realise_pattern (cg : Continuous g) (x : Stream) :
    g x ∈ exactSpectrum (encoding g) := by
  let I := {n : ℕ // g x n=true}
  have a (n : I) : ∃ i ∈ certificates g,
      level i=n.val ∧ Agree (level (tag i)) x (row (tag i)) :=
    certified cg x n.val n.property
  choose f v w z using a
  have sub : Set.range f ⊆ certificates g := by
    rintro _ ⟨n,rfl⟩
    exact v n
  have c : Compatible clash (Set.range f) := by
    constructor
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ e
      rw [w i,w j] at e
      exact congrArg f (Subtype.ext e)
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ _ t
    apply t
    intro k h
    exact (z i k (by omega)).symm.trans (z j k (by omega))
  obtain ⟨B,b,p,s,r,u⟩ := c.realise sub
  refine ⟨B,b,p,maximal_filled b s r,r,fun n => (u n).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    rw [w i]
    exact i.property
  intro h
  exact ⟨f ⟨n,h⟩, Set.mem_range_self _,w _⟩

def baseSet := seed clash Set.univ
def topSet := seed clash ∅

lemma universal_bounds : baseSet.Infinite ∧ baseSet ⊆ topSet ∧ Positive topSet ∧ Sidon topSet :=
  ⟨seed_infinite _ _,seeds_antitone _ (Set.empty_subset _),seed_valid _ _⟩

/-- Uniform realisation. The same two infinite bounding sets work
for every nonempty analytic hereditary family of requests. -/
theorem realise_hereditary (a : AnalyticSet H) (b : H.Nonempty) (h : Hereditary H) :
    ∃ A, baseSet ⊆ A ∧ A ⊆ topSet ∧ H=spectrum A ∧ H=exactSpectrum A := by
  rw [AnalyticSet] at a
  rcases a with rfl|⟨g,c,rfl⟩
  · exact (Set.not_nonempty_empty b).elim
  have l : Set.range g ⊆ exactSpectrum (encoding g) := by
    rintro _ ⟨x,rfl⟩
    exact realise_pattern c x
  have u : spectrum (encoding g) ⊆ Set.range g := by
    intro p hp
    obtain ⟨y,e⟩ := dominated hp
    exact h (Set.mem_range_self y) e
  exact ⟨encoding g,seeds_antitone _ (Set.subset_univ _),seeds_antitone _ (Set.empty_subset _),
    Set.Subset.antisymm (l.trans (exact_subset _)) u,
    Set.Subset.antisymm l ((exact_subset _).trans u)⟩

theorem spectrum_classification (H : Set Pattern) :
    (AnalyticSet H ∧ H.Nonempty ∧ Hereditary H) ↔
    ∃ A : Set ℤ, A.Infinite ∧ Positive A ∧ Sidon A ∧ H=spectrum A ∧ H=exactSpectrum A := by
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨A,l,u,s,t⟩ := realise_hereditary a b h
    obtain ⟨k,_,p,q⟩ := universal_bounds
    exact ⟨A,k.mono l,fun _ v => p (u v),q.down u,s,t⟩
  rintro ⟨A,_,p,s,rfl,_⟩
  exact ⟨analytic_spectrum A,nonempty_spectrum p s, hereditary_spectrum A⟩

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

/-! Local forms of the hardness and omission theorems. The function R
can grow as fast as desired and need not be monotone. -/

open MeasureTheory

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

variable {F A : Set ℤ} {M : ℕ}

abbrev tailored (s : Sidon F) (b : Within F M) (R : ℕ → ℕ) : Layout where
  initial := F
  radius := fun k => radii M R k
  sidon := s
  bound := by
    intro x h
    have := b x h
    simp only [radii,request]
    omega
  start := by simp only [radii,request];omega
  grow := by intro n;rw [radii];push_cast;omega

lemma tailored_control (s : Sidon F) (b : Within F M) (R : ℕ → ℕ)
    (C : Conflict) (T : Set ℕ) :
    control F M R (@seed (tailored s b R) C T) := by
  let _ : Layout := tailored s b R
  refine ⟨origin_sub _ _,?_⟩
  intro B h p u
  have z : (M:ℤ) ≤ scale 0 := by
    change (M:ℤ) ≤ (radii M R 0:ℤ)
    rw [radii,request]
    omega
  refine ⟨fun _ hx l => world_initial (u.inside p h) z hx l,fun n => ?_⟩
  have q : (R n:ℤ) ≤ scale (n/3) := Int.ofNat_le.mpr (radii_large M R n)
  exact le_trans (extension_bound h p u q) (by omega)

lemma control.mono {R : ℕ → ℕ} {B : Set ℤ} (c : control F M R A) (h : A ⊆ B) :
    control F M R B :=
  ⟨c.1.trans h,fun D sub => c.2 D (h.trans sub)⟩

/-- The extension problem has full analytic complexity in every
consistent finite cylinder, even with an arbitrary sparsity requirement
on all positive Sidon supersets of all the outputs. -/
theorem local_universality (s : Sidon F) (b : Within F M) (R : ℕ → ℕ) :
    ∃ L U : Set ℤ, L.Infinite ∧ L ⊆ U ∧ Positive U ∧ Sidon U ∧ control F M R L ∧
      (∀ H : Set Stream, AnalyticSet H → ∃ f : Stream → Bits, Continuous f ∧
         ∀ x, (L ⊆ readSet (f x) ∧ readSet (f x) ⊆ U) ∧
          (x ∈ H ↔ Extendible (readSet (f x)))) ∧
      (∀ D : Set Bits, (∀ a : Bits, L ⊆ readSet a → readSet a ⊆ U →
        (a ∈ D ↔ Extendible (readSet a))) → ¬MeasurableSet D) := by
  let _ : Layout := tailored s b R
  obtain ⟨i,h,p,t⟩ := fixed_interval
  refine ⟨lower,upper,i,h,p,t,?_,fun H a => analytic_hard a,no_borel_test⟩
  rw [lower_eq]
  exact tailored_control s b R _ _

/-- A maximal extension omitting a single, freely chosen difference
from an unbounded list. The same input has no perfect extension. -/
theorem local_omissions (s : Sidon F) (b : Within F M) (R : ℕ → ℕ) :
    ∃ A : Set ℤ, A.Infinite ∧ Positive A ∧ Sidon A ∧ control F M R A ∧ ¬Extendible A ∧
      ∀ m : ℤ, ∃ d > m, 0<d ∧ ∃ B, A ⊆ B ∧ OmitsOnly B d := by
  let _ : Layout := tailored s b R
  obtain ⟨p,t⟩ := seed_valid different allowed
  refine ⟨_,seed_infinite _ _,p,t,tailored_control s b R _ _,
    mt (extension_equiv _ _).mp incompatible_all,fun m => ?_⟩
  refine ⟨label m.toNat,?_,label_pos _,omit_label _⟩
  unfold label
  have := scale_bound (4*m.toNat)
  omega

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! Category in the space of positive Sidon sets, with its relative
product topology. No probability measure is being specified. -/

open Filter Topology

abbrev Space := {a : Bits // Positive (readSet a) ∧ Sidon (readSet a)}

def propertySet (P : Set ℤ → Prop) : Set Space := {a | P (readSet a.val)}

lemma dense_of_prefix {P : Set ℤ → Prop}
    (extend : ∀ (F : Set ℤ) (m : ℕ), Sidon F → Within F m →
      ∃ B, Positive B ∧ Sidon B ∧ P B ∧ (∀ z : ℤ, z ≤ m → (z ∈ B ↔ z ∈ F))) :
    Dense (propertySet P) := by
  intro a
  have near (m : ℕ) : ∃ b : Space, b ∈ propertySet P ∧ ∀ z : ℤ, z≤m → b.val z=a.val z := by
    let F := {x ∈ readSet a.val | x≤m}
    have s : Sidon F := a.property.2.down (fun _ h => h.1)
    have w : Within F m := fun _ h => ⟨a.property.1 h.1,h.2⟩
    obtain ⟨B,p,q,r,u⟩ := extend F m s w
    have k : Positive (readSet (bits B)) ∧ Sidon (readSet (bits B)) := by
      rw [read_bits];exact ⟨p,q⟩
    refine ⟨⟨bits B,k⟩,show P (readSet (bits B)) by rwa [read_bits],?_⟩
    intro z l
    have e : z ∈ B ↔ a.val z=true :=
      (u z l).trans ⟨fun h => h.1,fun h => ⟨h,l⟩⟩
    change bits B z=a.val z
    simp [bits,e]
  choose b h u using near
  refine mem_closure_of_tendsto (f:=b) (b:=atTop) ?_ (Eventually.of_forall h)
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro z
  rw [nhds_discrete Bool,tendsto_pure]
  exact (eventually_ge_atTop z.toNat).mono (fun n v => u n z (by omega))

lemma gap_open (d : ℤ) : IsOpen (propertySet (fun A => Gap A d)) := by
  let U := fun x : ℤ => {a : Space | a.val x=true}
  have h (x : ℤ) : IsOpen (U x) := by
    have c : Continuous (fun a : Space => a.val x) :=
      (continuous_apply x).comp (continuous_subtype_val : Continuous (fun a : Space => a.val))
    exact (isOpen_discrete ({true} : Set Bool)).preimage c
  have e : propertySet (fun A => Gap A d) = ⋃ x : ℤ, U x ∩ U (x+d) := by
    ext a
    rw [Set.mem_iUnion]
    rfl
  rw [e]
  exact isOpen_iUnion fun x => (h x).inter (h (x+d))

lemma perfect_gdelta : IsGδ (propertySet Perfect) := by
  have e : propertySet Perfect =
      ⋂ d : {d : ℤ // 0<d}, propertySet (fun A => Gap A d.val) := by
    ext a
    rw [Set.mem_iInter]
    constructor
    · intro h d
      exact (show Perfect (readSet a.val) from h).2 d.val d.property |>.exists
    exact fun h => ⟨a.property.1,fun d hd => a.property.2.unique hd (h ⟨d,hd⟩)⟩
  rw [e]
  exact IsGδ.iInter_of_isOpen (fun _ => gap_open _)

lemma perfect_dense : Dense (propertySet Perfect) := by
  apply dense_of_prefix
  intro F m s b
  let R : ℕ → ℕ := fun _ => 0
  let _ : Layout := tailored s b R
  have p : Extendible (seed conflict Set.univ) := by
    rw [branch_equiv]
    refine ⟨fun _ => 0,fun n => ?_⟩
    obtain ⟨i,k,h⟩ := row_covers n (fun _ => 0)
    exact ⟨i,Set.mem_univ _,k,h⟩
  obtain ⟨B,h,r⟩ := p
  have c := tailored_control s b R conflict Set.univ
  refine ⟨B,r.1,r.sidon,r,?_⟩
  intro z l
  exact ⟨fun u => (c.2 _ h r.1 r.sidon).1 _ u l,fun v => h (c.1 v)⟩

lemma obstruction_dense :
    Dense (propertySet fun A => A.Infinite ∧ ¬Extendible A ∧
      ∀ m : ℤ, ∃ d > m, 0<d ∧ ∃ B, A ⊆ B ∧ OmitsOnly B d) := by
  apply dense_of_prefix
  intro F m s b
  obtain ⟨A,i,p,q,c,h,u⟩ := local_omissions s b (fun _ => 0)
  exact ⟨A,p,q,⟨i,h,u⟩,fun z l => ⟨fun v =>
    (c.2 _ Set.Subset.rfl p q).1 _ v l,fun v => c.1 v⟩⟩

theorem generic_perfect : propertySet Perfect ∈ residual Space :=
  residual_of_dense_Gδ perfect_gdelta perfect_dense

theorem generic_extendible : propertySet Extendible ∈ residual Space :=
  mem_of_superset generic_perfect fun _ h => ⟨_,Set.Subset.rfl,h⟩

end SidonTrees
end



noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! Bounded witnesses. A prescribed bound on each lower endpoint makes
the relation closed. Even a countable list of Borel choices of bounds
cannot cover the positive instances in the universal interval. -/

open Filter Topology MeasureTheory

def Limited (A : Set ℤ) (w : Stream) : Prop :=
  ∃ B, A ⊆ B ∧ Positive B ∧ Sidon B ∧
    ∀ n : ℕ, ∃ x : ℤ, x ≤ w n ∧ x ∈ B ∧ x+((n:ℤ)+1) ∈ B

lemma Limited.extend {A : Set ℤ} {w : Stream} (h : Limited A w) : Extendible A := by
  obtain ⟨B,t,p,s,u⟩ := h
  refine ⟨B,t,p,fun d hd => s.unique hd ?_⟩
  let n := (d-1).toNat
  obtain ⟨x,_,q,r⟩ := u n
  rw [show d=(n:ℤ)+1 by unfold n;omega]
  exact ⟨x,q,r⟩

lemma bounded_iff (A : Set ℤ) : Extendible A ↔ ∃ w, Limited A w := by
  constructor
  · rintro ⟨B,h,p⟩
    have v (n : ℕ) : ∃ x : ℤ, x ∈ B ∧ x+((n:ℤ)+1) ∈ B := (p.2 _ (by omega)).exists
    choose x a b using v
    exact ⟨fun n => (x n).toNat,B,h,p.1,p.sidon,fun n => ⟨x n,by dsimp;omega,a n,b n⟩⟩
  exact fun ⟨_,w⟩ => w.extend

abbrev Candidate := (Bits × Stream) × Bits
def validBounds (q : Candidate) : Prop :=
  readSet q.1.1 ⊆ readSet q.2 ∧ Positive (readSet q.2) ∧ Sidon (readSet q.2) ∧
    ∀ n : ℕ, ∃ x : ℤ, x ≤ q.1.2 n ∧ x ∈ readSet q.2 ∧ x+((n:ℤ)+1) ∈ readSet q.2

lemma eventually_value {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] {f : X → Y} (c : Continuous f) {x : X} {l : Filter X}
    (h : l ≤ 𝓝 x) : ∀ᶠ q in l, f q=f x := by
  have a := (c.tendsto x).mono_left h
  rwa [nhds_discrete Y,tendsto_pure] at a

lemma bounds_closed : IsClosed {q : Candidate | validBounds q} := by
  apply isClosed_iff_forall_filter.mpr
  intro q l ne i t
  have h : ∀ᶠ a in l, validBounds a := le_principal_iff.mp i
  have f (x : ℤ) : ∀ᶠ a in l, a.1.1 x=q.1.1 x :=
    eventually_value (f:=fun a : Candidate => a.1.1 x)
      ((continuous_apply x).comp (continuous_fst.comp continuous_fst)) t
  have g (x : ℤ) : ∀ᶠ a in l, a.2 x=q.2 x :=
    eventually_value (f:=fun a : Candidate => a.2 x)
      ((continuous_apply x).comp continuous_snd) t
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,r,e⟩ := (h.and ((f x).and (g x))).exists
    exact e.symm.trans (ha.1 (show a.1.1 x=true from r.trans hx))
  · intro x hx
    obtain ⟨a,ha,e⟩ := (h.and (g x)).exists
    exact ha.2.1 (show a.2 x=true from e.trans hx)
  · intro x y z w hx hy hz hw
    obtain ⟨a,ha,r,u,v,e⟩ := (h.and ((g x).and ((g y).and ((g z).and (g w))))).exists
    exact ha.2.2.1 (show a.2 x=true from r.trans hx) (show a.2 y=true from u.trans hy)
      (show a.2 z=true from v.trans hz) (show a.2 w=true from e.trans hw)
  intro n
  have d : ∀ᶠ a in l, a.1.2 n=q.1.2 n :=
    eventually_value (f:=fun a : Candidate => a.1.2 n)
      ((continuous_apply n).comp (continuous_snd.comp continuous_fst)) t
  let I := Icc (1:ℤ) (q.1.2 n)
  have k : ∀ᶠ a in l, ∀ x ∈ (I : Set ℤ), a.2 x=q.2 x ∧
      a.2 (x+((n:ℤ)+1))=q.2 (x+((n:ℤ)+1)) :=
    (eventually_all_finite I.finite_toSet).mpr fun x _ => (g _).and (g _)
  obtain ⟨a,r,e,u⟩ := (h.and (d.and k)).exists
  obtain ⟨x,v,y,z⟩ := r.2.2.2 n
  rw [e] at v
  have xp := r.2.1 y
  obtain ⟨b,c⟩ := u x (mem_Icc.mpr ⟨by omega,v⟩)
  exact ⟨x,v,b.symm.trans y,c.symm.trans z⟩

theorem limited_closed : IsClosed {u : Bits × Stream | Limited (readSet u.1) u.2} := by
  have e : {u : Bits × Stream | Limited (readSet u.1) u.2}
      = Prod.fst '' {q : Candidate | validBounds q} := by
    ext u
    constructor
    · rintro ⟨B,h,p,s,v⟩
      refine ⟨(u,bits B),?_,rfl⟩
      change validBounds (u,bits B)
      unfold validBounds
      simp only [read_bits]
      exact ⟨h,p,s,v⟩
    rintro ⟨⟨a,b⟩,t,rfl⟩
    exact ⟨readSet b,t⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ bounds_closed

theorem no_borel_bounds [Layout] (u : ℕ → Bits → Stream) (m : ∀ k, Measurable (u k)) :
    ∃ a : Bits, lower ⊆ readSet a ∧ readSet a ⊆ upper ∧ Extendible (readSet a) ∧
      ∀ k, ¬Limited (readSet a) (u k a) := by
  let D := ⋃ k : ℕ, {a : Bits | Limited (readSet a) (u k a)}
  have d : MeasurableSet D :=
    MeasurableSet.iUnion fun k => limited_closed.measurableSet.preimage
      (measurable_id.prodMk (m k))
  by_contra! v
  refine no_borel_test D ?_ d
  intro a l r
  constructor
  · intro h
    obtain ⟨k,g⟩ := Set.mem_iUnion.mp h
    exact Limited.extend (w:=u k a) g
  intro h
  exact Set.mem_iUnion.mpr (v a l r h)

end SidonTrees
end

noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! The rates may even be supplied on the space of positive instances
itself with its relative Borel structure. No global extension of such
an input rule is assumed. -/

open MeasureTheory

variable [Layout]

abbrev Yes := {a : Bits // lower ⊆ readSet a ∧ readSet a ⊆ upper ∧ Extendible (readSet a)}

lemma no_relative_bounds (u : ℕ → Yes → Stream) (h : ∀ k, Measurable (u k)) :
    ∃ a : Yes, ∀ k, ¬Limited (readSet a.val) (u k a) := by
  have ext (k : ℕ) : ∃ v : Bits → Stream, Measurable v ∧
      u k=v ∘ (Subtype.val : Yes → Bits) :=
    Measurable.exists_eq_measurable_comp (f:=(Subtype.val : Yes → Bits)) (h k)
  choose v m e using ext
  obtain ⟨a,l,r,s,t⟩ := no_borel_bounds v m
  exact ⟨⟨a,l,r,s⟩,fun k => by rw [e k];exact t k⟩

/-- Even on the promise of extendibility, a countable list of Borel
growth rates fails simultaneously for some input, for every completion,
up to every multiplicative constant and every finite exceptional set. -/
theorem no_borel_rates (u : ℕ → Yes → Stream) (h : ∀ k, Measurable (u k)) :
    ∃ a : Yes, ∀ B, readSet a.val ⊆ B → Perfect B →
      ∀ k c M : ℕ, ∃ n > M, ∃ x : ℤ, x ∈ B ∧ x+((n:ℤ)+1) ∈ B ∧
        ((c*(u k a n+1) : ℕ) : ℤ) < x := by
  let w : ℕ → Yes → Stream := fun j a n =>
    (Nat.unpair j).2 * (u (Nat.unpair j).1 a n + 1)
  have m (j : ℕ) : Measurable (w j) := by
    apply measurable_pi_lambda
    intro n
    let f : ℕ → ℕ := fun x => (Nat.unpair j).2*(x+1)
    exact (show Measurable f from measurable_of_countable f).comp
      ((measurable_pi_apply n).comp (h _))
  obtain ⟨a,t⟩ := no_relative_bounds w m
  refine ⟨a,?_⟩
  intro B b p k c M
  by_contra! r
  have v (n : ℕ) : ∃ x : ℤ, x ∈ B ∧ x+((n:ℤ)+1) ∈ B := (p.2 _ (by omega)).exists
  choose x q z using v
  let C := max c ((range (M+1)).sup fun n => (x n).toNat)
  apply t (Nat.pair k C)
  refine ⟨B,b,p.1,p.sidon,fun n => ⟨x n,?_,q n,z n⟩⟩
  simp only [w,Nat.unpair_pair]
  rcases le_or_gt n M with l|l
  · have a1 : (x n).toNat ≤ C :=
      le_trans (le_sup (f:=fun j => (x j).toNat) (mem_range.mpr (show n<M+1 by omega)))
        (le_max_right _ _)
    have a2 := Nat.le_mul_of_pos_right C (show 0<u k a n+1 by omega)
    omega
  have a1 := r n l (x n) (q n) (z n)
  have a2 := Nat.mul_le_mul_right (u k a n+1) (show c≤C from le_max_left _ _)
  omega

theorem no_borel_selector (f : Yes → Bits) (m : Measurable f) :
    ¬ ∀ a : Yes, readSet a.val ⊆ readSet (f a) ∧ Perfect (readSet (f a)) := by
  intro h
  obtain ⟨g,u,e⟩ := Measurable.exists_eq_measurable_comp
    (f:=(Subtype.val : Yes → Bits)) m
  let D := {a : Bits | readSet a ⊆ readSet (g a) ∧ Perfect (readSet (g a))}
  have d : MeasurableSet D := measurable_witnesses.preimage (measurable_id.prodMk u)
  apply no_borel_test D _ d
  intro a l r
  constructor
  · exact fun b => ⟨readSet (g a),b⟩
  intro p
  rw [e] at h
  exact h ⟨a,l,r,p⟩

end SidonTrees
end


noncomputable section
namespace SidonTrees
open Finset
open scoped Classical

/-! Explicit specialisations. -/

open MeasureTheory

/-- A fixed geometric sequence, with no parameters from the coding. -/
theorem powers_of_ten :
    ∃ A : Set ℤ, A.Infinite ∧ Positive A ∧ Sidon A ∧ ¬Extendible A ∧
      ∀ n : ℕ, ∃ B, A ⊆ B ∧ OmitsOnly B ((10:ℤ)^(8*n)) := by
  let _ : Layout := standard
  obtain ⟨A,h,p,s,t,v⟩ := one_omission
  refine ⟨A,h,p,s,t,fun n => ?_⟩
  have e : (10:ℤ)^(8*n) = label n := by
    change (10:ℤ)^(8*n) = (100:ℤ)^(4*n)
    rw [show 8*n=2*(4*n) by omega, pow_mul]
    rfl
  rw [e]
  exact v n

theorem local_spectra {F : Set ℤ} {M : ℕ} (s : Sidon F) (b : Within F M)
    (R : ℕ → ℕ) :
    let _ : Layout := tailored s b R
    ∃ L U : Set ℤ, L.Infinite ∧ L ⊆ U ∧ Positive U ∧ Sidon U ∧ control F M R L ∧
      ∀ H : Set Pattern, AnalyticSet H → H.Nonempty → Hereditary H →
        ∃ A, L ⊆ A ∧ A ⊆ U ∧ H=spectrum A ∧ H=exactSpectrum A := by
  let _ : Layout := tailored s b R
  obtain ⟨i,l,p,t⟩ := universal_bounds
  exact ⟨baseSet,topSet,i,l,p,t,tailored_control s b R _ _,
    fun _ a n h => realise_hereditary a n h⟩

end SidonTrees
end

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
#print axioms SidonTrees.seeds_antitone
#print axioms SidonTrees.anchor_mem
#print axioms SidonTrees.seed_infinite
#print axioms SidonTrees.guard_required
#print axioms SidonTrees.pair_required
#print axioms SidonTrees.Sidon.inside
#print axioms SidonTrees.key_enabled
#print axioms SidonTrees.key_not_left
#print axioms SidonTrees.cannot_clash
#print axioms SidonTrees.Sidon.recover
#print axioms SidonTrees.recover_choice
#print axioms SidonTrees.extension_equiv
#print axioms SidonTrees.switch_gate
#print axioms SidonTrees.switch_band
#print axioms SidonTrees.switch_injective
#print axioms SidonTrees.switch_outside
#print axioms SidonTrees.switch_mem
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
#print axioms SidonTrees.reduction_iff
#print axioms SidonTrees.continuous_reduction
#print axioms SidonTrees.measurable_witnesses
#print axioms SidonTrees.analytic_completion
#print axioms SidonTrees.lower_eq
#print axioms SidonTrees.reduction_bounds
#print axioms SidonTrees.analytic_hard
#print axioms SidonTrees.no_borel_test
#print axioms SidonTrees.not_borel
#print axioms SidonTrees.fixed_interval
#print axioms SidonTrees.Child.sub
#print axioms SidonTrees.Child.gap
#print axioms SidonTrees.blocked
#print axioms SidonTrees.continue_branch
#print axioms SidonTrees.completion_iff
#print axioms SidonTrees.maximal_filled
#print axioms SidonTrees.same_tag
#print axioms SidonTrees.incompatible_all
#print axioms SidonTrees.compatible_except
#print axioms SidonTrees.omit_label
#print axioms SidonTrees.one_omission
#print axioms SidonTrees.finite_demands
#print axioms SidonTrees.exact_subset
#print axioms SidonTrees.hereditary_spectrum
#print axioms SidonTrees.nonempty_spectrum
#print axioms SidonTrees.measurable_patterns
#print axioms SidonTrees.analytic_spectrum
#print axioms SidonTrees.finite_prefix
#print axioms SidonTrees.certified
#print axioms SidonTrees.Compatible.common_word
#print axioms SidonTrees.dominated
#print axioms SidonTrees.realise_pattern
#print axioms SidonTrees.universal_bounds
#print axioms SidonTrees.realise_hereditary
#print axioms SidonTrees.spectrum_classification
#print axioms SidonTrees.triple_count
#print axioms SidonTrees.place_count
#print axioms SidonTrees.past_count
#print axioms SidonTrees.world_bound
#print axioms SidonTrees.extension_bound
#print axioms SidonTrees.origin_sub
#print axioms SidonTrees.world_initial
#print axioms SidonTrees.request_le
#print axioms SidonTrees.radii_large
#print axioms SidonTrees.tailored_control
#print axioms SidonTrees.control.mono
#print axioms SidonTrees.local_universality
#print axioms SidonTrees.local_omissions
#print axioms SidonTrees.dense_of_prefix
#print axioms SidonTrees.gap_open
#print axioms SidonTrees.perfect_gdelta
#print axioms SidonTrees.perfect_dense
#print axioms SidonTrees.obstruction_dense
#print axioms SidonTrees.generic_perfect
#print axioms SidonTrees.generic_extendible
#print axioms SidonTrees.Limited.extend
#print axioms SidonTrees.bounded_iff
#print axioms SidonTrees.eventually_value
#print axioms SidonTrees.bounds_closed
#print axioms SidonTrees.limited_closed
#print axioms SidonTrees.no_borel_bounds
#print axioms SidonTrees.no_relative_bounds
#print axioms SidonTrees.no_borel_rates
#print axioms SidonTrees.no_borel_selector
#print axioms SidonTrees.powers_of_ten
#print axioms SidonTrees.local_spectra
