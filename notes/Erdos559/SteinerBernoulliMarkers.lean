import notes.Erdos559.SteinerConditionalLaw
import notes.Erdos559.SteinerDegreeConcentration

/-!
# Bernoulli laws for marked disjoint blocks

A test of the selected edges in each block produces independent marks
when the blocks are disjoint. The result applies to fully exposed
stars and to the union of several such star events.
-/

open Finset FiniteBernoulli
open scoped BigOperators Classical

namespace SteinerBernoulliMarkers

variable {I E : Type*} [DecidableEq E]

theorem event_not (U : Finset E) (p : ℝ) (P : Finset E → Prop) :
    eventMass U p (fun D => ¬P D) = 1 - eventMass U p P := by
  have split : eventMass U p P + eventMass U p (fun D => ¬P D) =
      ∑ D ∈ U.powerset, mass U D p := by
    unfold eventMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro D _
    by_cases h : P D <;> simp only [h, not_true, not_false_eq_true, if_true, if_false, add_zero, zero_add]
  rw [mass_sum] at split
  linarith

noncomputable def marked (J : Finset I) (part : I → Finset E)
    (test : I → Finset E → Prop) (D : Finset E) : Finset I :=
  J.filter fun i => test i (D ∩ part i)

theorem marked_iff (J : Finset I) (part : I → Finset E) (test : I → Finset E → Prop)
    (D : Finset E) {i : I} :
    i ∈ marked J part test D ↔ i ∈ J ∧ test i (D ∩ part i) := Finset.mem_filter

theorem marked_restrict (J : Finset I) (part : I → Finset E) (test : I → Finset E → Prop)
    (S : Finset E) : marked J part test (S ∩ J.biUnion part) = marked J part test S := by
  ext i
  simp only [marked_iff]
  apply and_congr_right
  intro hi
  have included : part i ⊆ J.biUnion part := fun _ h => Finset.mem_biUnion.mpr ⟨i,hi,h⟩
  rw [Finset.inter_assoc,Finset.inter_eq_right.mpr included]

/-- Every prescribed outcome factors into the probabilities of its local
tests, even when the tests have different probabilities. -/
theorem point_law (J : Finset I) (part : I → Finset E)
    (disj : (J : Set I).PairwiseDisjoint part) (test : I → Finset E → Prop)
    (p : ℝ) (Y : Finset I) (subY : Y ⊆ J) :
    eventMass (J.biUnion part) p (fun D => marked J part test D = Y) =
      ∏ i ∈ J, if i ∈ Y then eventMass (part i) p (test i) else 1 - eventMass (part i) p (test i) := by
  let W (i : I) (D : Finset E) := if (test i D ↔ i ∈ Y) then mass (part i) D p else 0
  have point (D : Finset E) : marked J part test D = Y ↔
      ∀ i ∈ J, test i (D ∩ part i) ↔ i ∈ Y := by
    constructor
    · intro eq i hi
      rw [← eq, marked_iff, and_iff_right hi]
    · intro h
      ext i
      rw [marked_iff]
      by_cases hi : i ∈ J
      · simp only [hi,true_and,h i hi]
      · simp only [hi, false_and]
        exact ⟨False.elim,fun hy => hi (subY hy)⟩
  have factors (D : Finset E) (sub : D ⊆ J.biUnion part) :
      (if marked J part test D = Y then mass (J.biUnion part) D p else 0) =
        ∏ i ∈ J, W i (D ∩ part i) := by
    by_cases eq : marked J part test D = Y
    · rw [if_pos eq, ← mass_block_product J part disj D sub p]
      apply Finset.prod_congr rfl
      intro i hi
      exact (if_pos ((point D).mp eq i hi)).symm
    · rw [if_neg eq]
      have miss : ¬ ∀ i ∈ J, test i (D ∩ part i) ↔ i ∈ Y :=
        fun all => eq ((point D).mpr all)
      push Not at miss
      obtain ⟨i,hi,bad⟩ := miss
      symm
      apply Finset.prod_eq_zero hi
      apply if_neg
      intro agrees
      rcases bad with ⟨testYes,out⟩ | ⟨testNo,inside⟩
      · exact out (agrees.mp testYes)
      · exact testNo (agrees.mpr inside)
  have localSum (i : I) : ∑ D ∈ (part i).powerset, W i D =
      if i ∈ Y then eventMass (part i) p (test i) else 1-eventMass (part i) p (test i) := by
    by_cases hi : i ∈ Y
    · rw [if_pos hi]
      unfold eventMass
      apply Finset.sum_congr rfl
      intro D _
      by_cases h : test i D <;> simp [W,hi,h]
    · rw [if_neg hi, ← event_not]
      unfold eventMass
      apply Finset.sum_congr rfl
      intro D _
      by_cases h : test i D <;> simp [W,hi,h]
  calc
    _ = ∑ D ∈ (J.biUnion part).powerset, ∏ i ∈ J, W i (D ∩ part i) := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro D hD
      by_cases h : marked J part test D = Y
      · simpa only [h, if_true] using factors D (Finset.mem_powerset.mp hD)
      · simpa only [h, if_false] using factors D (Finset.mem_powerset.mp hD)
    _ = ∏ i ∈ J, ∑ D ∈ (part i).powerset, W i D := BlockPartition.partition_function J part W disj
    _ = _ := Finset.prod_congr rfl fun i _ => localSum i

theorem point_constant (J : Finset I) (part : I → Finset E)
    (disj : (J : Set I).PairwiseDisjoint part) (test : I → Finset E → Prop)
    (p q : ℝ) (prob : ∀ i ∈ J, eventMass (part i) p (test i) = q)
    (Y : Finset I) (subY : Y ⊆ J) :
    eventMass (J.biUnion part) p (fun D => marked J part test D = Y) = mass J Y q := by
  rw [point_law J part disj test p Y subY]
  calc
    _ = ∏ i ∈ J, if i ∈ Y then q else 1-q := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [prob i hi]
    _ = (∏ i ∈ J \ Y, if i ∈ Y then q else 1-q) * ∏ i ∈ Y, if i ∈ Y then q else 1-q :=
      (Finset.prod_sdiff (f := fun i => if i ∈ Y then q else 1-q) subY).symm
    _ = _ := by
      have off : (∏ i ∈ J \ Y, if i ∈ Y then q else 1-q) = (1-q)^(J \ Y).card :=
        Finset.prod_eq_pow_card (fun i hi => if_neg (Finset.mem_sdiff.mp hi).2)
      have on : (∏ i ∈ Y, if i ∈ Y then q else 1-q) = q^Y.card :=
        Finset.prod_eq_pow_card (fun i hi => if_pos hi)
      rw [off,on,mul_comm]
      rfl

theorem event_constant (J : Finset I) (part : I → Finset E)
    (disj : (J : Set I).PairwiseDisjoint part) (test : I → Finset E → Prop)
    (p q : ℝ) (prob : ∀ i ∈ J, eventMass (part i) p (test i) = q)
    (P : Finset I → Prop) :
    eventMass (J.biUnion part) p (fun D => P (marked J part test D)) = eventMass J q P := by
  let Y := J.powerset.filter P
  calc
    _ = ∑ D ∈ (J.biUnion part).powerset, ∑ A ∈ Y,
      if marked J part test D = A then mass (J.biUnion part) D p else 0 := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro D _
      rw [Finset.sum_ite_eq]
      have included : marked J part test D ⊆ J := Finset.filter_subset ..
      simp only [Y, Finset.mem_filter, Finset.mem_powerset, included, true_and]
    _ = ∑ A ∈ Y, eventMass (J.biUnion part) p (fun D => marked J part test D = A) := by
      rw [Finset.sum_comm]
      unfold eventMass
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro D _
      by_cases h : marked J part test D = A <;> simp [h]
    _ = ∑ A ∈ Y, mass J A q := by
      apply Finset.sum_congr rfl
      intro A hA
      exact point_constant J part disj test p q prob A
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
    _ = _ := by unfold eventMass; exact Finset.sum_filter ..

end SteinerBernoulliMarkers
