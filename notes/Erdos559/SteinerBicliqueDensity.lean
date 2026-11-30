import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite red density bound from blue biclique exclusion

This is the deterministic biclique-density input for the densifier argument of
Draganić and Petrova, *Size-Ramsey numbers of graphs with maximum degree three*,
Lemma 5.22 (https://arxiv.org/abs/2207.05048).

`red_half` counts ordered pairs in an actual finite rectangle. A blue pair
is any pair outside the red relation. The proof uses a window of `8s` rows:
each of its `s`-subsets can have fewer than `s` common blue neighbours.
`graph_red_half` gives the corresponding interedge count for a simple graph.
No asymptotic extremal result is assumed.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerBicliqueDensity

variable {α β : Type*}

def NoBlueBiclique (R : α → β → Prop) (X : Finset α) (Y : Finset β) (s : ℕ) : Prop :=
  ¬ ∃ A ⊆ X, ∃ B ⊆ Y, A.card = s ∧ B.card = s ∧ ∀ x∈A, ∀ y∈B, ¬ R x y

def threshold (s : ℕ) := 32*s*(2^(8*s)+1)

noncomputable def redPairs (R : α → β → Prop) (X : Finset α) (Y : Finset β) : Finset (α × β) :=
  (X ×ˢ Y).filter fun z => R z.1 z.2

private theorem capped_sum {ι : Type*} (S H : Finset ι) (sub : H ⊆ S) (f : ι → ℕ) (a b : ℕ)
    (low : ∀ i∈S, i ∉ H → f i ≤ a) (high : ∀ i∈H, f i ≤ b) :
    ∑ i∈S, f i ≤ S.card*a + H.card*b := calc
  _ ≤ ∑ i∈S, (a + if i ∈ H then b else 0) := by
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases h : i ∈ H
    · rw [if_pos h]
      exact (high i h).trans (Nat.le_add_left _ _)
    · simpa only [if_neg h,Nat.add_zero] using low i hi h
  _ = _ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub]
    simp

/-- At most `8s-1` rows can have blue degree at least one quarter of the
right side when that side is larger than `8s 2^(8s)`. -/
theorem few_blue_rows (R : α → β → Prop) (X : Finset α) (Y : Finset β) (s : ℕ) (hs : 0 < s)
    (wide : 8*s*2^(8*s) < Y.card) (free : NoBlueBiclique R X Y s) :
    (X.filter fun x => Y.card ≤ 4*(Y.filter fun y => ¬ R x y).card).card < 8*s := by
  let rows := X.filter fun x => Y.card ≤ 4*(Y.filter fun y => ¬R x y).card
  change rows.card < 8*s
  by_contra! many
  obtain ⟨W,hw,cardW⟩ := Finset.exists_subset_card_eq many
  have wx : W ⊆ X := hw.trans (Finset.filter_subset ..)
  let common (P : Finset α) := Y.filter fun y => ∀ x∈P, ¬ R x y
  have commonSmall (P) (hP : P ∈ W.powersetCard s) : (common P).card ≤ s := by
    by_contra! big
    obtain ⟨A,hA,hAs⟩ := Finset.exists_subset_card_eq big.le
    obtain ⟨pw,psize⟩ := Finset.mem_powersetCard.mp hP
    apply free
    exact ⟨P,pw.trans wx,A,hA.trans (Finset.filter_subset ..),psize,hAs,
      fun x hx y hy => (Finset.mem_filter.mp (hA hy)).2 x hx⟩
  let col (y : β) := W.filter fun x => ¬R x y
  let H := Y.filter fun y => s ≤ (col y).card
  have cov : H ⊆ (W.powersetCard s).biUnion common := by
    intro y hy
    obtain ⟨yY,hy⟩ := Finset.mem_filter.mp hy
    obtain ⟨P,hP,psz⟩ := Finset.exists_subset_card_eq hy
    exact Finset.mem_biUnion.mpr ⟨P,Finset.mem_powersetCard.mpr ⟨hP.trans (Finset.filter_subset ..),psz⟩,
      Finset.mem_filter.mpr ⟨yY,fun x hx => (Finset.mem_filter.mp (hP hx)).2⟩⟩
  have cardH : H.card ≤ 2^(8*s)*s := calc
    _ ≤ _ := Finset.card_le_card cov
    _ ≤ (W.powersetCard s).card*s := Finset.card_biUnion_le_card_mul _ _ _ commonSmall
    _ ≤ _ := by
      rw [Finset.card_powersetCard,cardW]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)
  have total : W.card*Y.card ≤ 4*(∑ y∈Y,(col y).card) := calc
    _ = ∑ _x ∈ W,Y.card := by simp
    _ ≤ ∑ x ∈ W,4*(Y.filter fun y => ¬R x y).card :=
      Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp (hw hx)).2
    _ = _ := by
      rw [← Finset.mul_sum]
      apply congrArg (4*·)
      simp only [col,Finset.card_filter]
      rw [Finset.sum_comm]
  have upper : (∑ y∈Y,(col y).card) ≤ Y.card*s + H.card*W.card := by
    apply capped_sum Y H (Finset.filter_subset ..) (fun y => (col y).card)
    · intro y hy no
      exact Nat.le_of_not_ge fun h => no (Finset.mem_filter.mpr ⟨hy,h⟩)
    · intro y _
      exact Finset.card_filter_le ..
  rw [cardW] at total upper
  have hslots := Nat.mul_le_mul_right (8*s) cardH
  have margin := Nat.mul_lt_mul_of_pos_left wide (by omega : 0 < 4*s)
  nlinarith only [total,upper,hslots,margin]

theorem red_half_asymmetric (R : α → β → Prop) (X : Finset α) (Y : Finset β) (s : ℕ)
    (hs : 0 < s) (leftSize : 32*s ≤ X.card) (rightSize : 8*s*2^(8*s) < Y.card)
    (free : NoBlueBiclique R X Y s) :
    X.card*Y.card ≤ 2*(redPairs R X Y).card := by
  let deg (x : α) := (Y.filter fun y => ¬R x y).card
  let H := X.filter fun x => Y.card ≤ 4*deg x
  have rare : H.card < 8*s := few_blue_rows R X Y s hs rightSize free
  have cap : (∑ x∈X,4*deg x) ≤ X.card*Y.card + H.card*(4*Y.card) := by
    apply capped_sum X H (Finset.filter_subset ..) (fun x => 4*deg x)
    · intro x hx h
      exact Nat.le_of_not_ge fun h₁ => h (Finset.mem_filter.mpr ⟨hx,h₁⟩)
    · intro x _
      exact Nat.mul_le_mul_left _ (Finset.card_filter_le ..)
  have hc : H.card*(4*Y.card) ≤ X.card*Y.card := calc
    _ = (4*H.card)*Y.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((show 4*H.card ≤ 32*s by omega).trans leftSize)
  have sums : (redPairs R X Y).card + (∑ x∈X,deg x) = X.card*Y.card := by
    calc
      _ = ∑ x∈X, ((Y.filter (R x)).card + (Y.filter fun y => ¬R x y).card) := by
        simp only [redPairs,deg,Finset.card_filter,Finset.sum_product,Finset.sum_add_distrib]
      _ = ∑ _x∈X,Y.card := Finset.sum_congr rfl fun x _ => Finset.card_filter_add_card_filter_not (R x)
      _ = _ := by simp
  rw [← Finset.mul_sum] at cap
  omega

/-- Two sides of at least `threshold s` force red density at least one half if
the opposite relation contains no `s`-by-`s` rectangle. -/
theorem red_half (R : α → β → Prop) (X : Finset α) (Y : Finset β) (s : ℕ)
    (hs : 0 < s) (largeX : threshold s ≤ X.card) (largeY : threshold s ≤ Y.card)
    (free : NoBlueBiclique R X Y s) :
    X.card*Y.card ≤ 2*(redPairs R X Y).card := by
  apply red_half_asymmetric R X Y s hs _ _ free
  · calc
      32*s = (32*s)*1 := (Nat.mul_one _).symm
      _ ≤ (32*s)*(2^(8*s)+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))
      _ ≤ _ := largeX
  · apply Nat.lt_of_lt_of_le _ largeY
    unfold threshold
    nlinarith only [hs,Nat.zero_le (2^(8*s)*s)]

/-- On disjoint sides, this ordered count counts each ambient cross-edge once. -/
theorem graph_red_half (R : SimpleGraph α) (X Y : Finset α) (s : ℕ) (hs : 0 < s)
    (largeX : threshold s ≤ X.card) (largeY : threshold s ≤ Y.card)
    (free : NoBlueBiclique R.Adj X Y s) :
    X.card*Y.card ≤ 2*(R.interedges X Y).card :=
  red_half R.Adj X Y s hs largeX largeY free

end SteinerBicliqueDensity