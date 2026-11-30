import notes.Erdos559.SteinerConditioning
import notes.Erdos559.SteinerDegreeConcentration
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counting edges with repeated exposures

For the overlap estimate of Draganić and Petrova, *Size-Ramsey numbers of
graphs with maximum degree three*, Lemma 5.20
(https://arxiv.org/abs/2207.05048), each potential edge has a fixed set of
eligible trials. A trial is selected independently with probability `p`. The
sets of eligible trials for two different edges may overlap arbitrarily.

When there are at most `z` eligible trials per edge, the expected number of
edges appearing in at least `k` trials is at most `|U|*(z*p)^k`. In particular,
a union bound and Markov's inequality control the event that more than
`n^(3/2)` edges appear twice or that even one edge appears five times.
-/

open Finset FiniteBernoulli
open scoped BigOperators Classical

namespace SteinerOverlapProbability

variable {I E : Type*} [DecidableEq I]

/-- Every trial in a prescribed subset is selected. -/
theorem subset_mass (S D : Finset I) (sub : D ⊆ S) (p : ℝ) :
    eventMass S p (fun A => D ⊆ A) = p^D.card := by
  classical
  have pred : (fun A : Finset I => D ⊆ A) = (fun A => A ∩ D = D) := by
    funext A
    exact propext Finset.inter_eq_right.symm
  rw [pred,BernoulliRestriction.restrict_event S D sub p (fun X => X = D)]
  unfold eventMass
  calc
    _ = ∑ A ∈ D.powerset, (if A = D then p^D.card else 0) := by
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases eq : A = D
      · subst A; simp [mass]
      · simp [eq]
    _ = _ := by simp

/-- If at least `k` eligible trials are selected, they contain a selected `k`-subset. -/
theorem one_edge (S T : Finset I) (k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (sub : T ⊆ S) :
    eventMass S p (fun A => k ≤ (A ∩ T).card) ≤ (T.card.choose k : ℝ)*p^k := by
  classical
  calc
    _ ≤ eventMass S p (fun A => ∃ D ∈ T.powersetCard k, D ⊆ A) := by
      apply event_mono S hp hp1
      intro A _ large
      obtain ⟨D,hD,card⟩ := Finset.exists_subset_card_eq large
      exact ⟨D,Finset.mem_powersetCard.mpr ⟨hD.trans Finset.inter_subset_right,card⟩,
        hD.trans Finset.inter_subset_left⟩
    _ ≤ ∑ D ∈ T.powersetCard k, eventMass S p (fun A => D ⊆ A) :=
      union_bound S hp hp1 _ (fun D A => D ⊆ A)
    _ = ∑ _D ∈ T.powersetCard k, p^k := by
      apply Finset.sum_congr rfl
      intro D hD
      obtain ⟨inT,card⟩ := Finset.mem_powersetCard.mp hD
      rw [subset_mass S D (inT.trans sub) p,card]
    _ = _ := by simp

/-- Number of edges with at least `k` selected trials. -/
noncomputable def count (U : Finset E) (T : E → Finset I) (k : ℕ) (A : Finset I) : ℕ :=
  (U.filter fun e => k ≤ (A ∩ T e).card).card

theorem mean_count_le (S : Finset I) (U : Finset E) (T : E → Finset I) (z k : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (sub : ∀ e ∈ U, T e ⊆ S) (size : ∀ e ∈ U, (T e).card ≤ z) :
    (∑ A ∈ S.powerset, mass S A p*(count U T k A:ℝ)) ≤ (U.card:ℝ)*((z:ℝ)*p)^k := by
  classical
  have indicators (A : Finset I) :
      (count U T k A:ℝ) = ∑ e ∈ U, if k ≤ (A ∩ T e).card then (1:ℝ) else 0 := by
    simp only [count, Finset.sum_boole]
  have individual (e : E) (he : e ∈ U) :
      eventMass S p (fun A => k ≤ (A ∩ T e).card) ≤ ((z:ℝ)*p)^k := calc
    _ ≤ _ := one_edge S (T e) k hp hp1 (sub e he)
    _ ≤ (z:ℝ)^k*p^k := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Nat.choose_le_pow (T e).card k).trans (Nat.pow_le_pow_left (size e he) k))
      (pow_nonneg hp k)
    _ = _ := (mul_pow ..).symm
  calc
    _ = ∑ A ∈ S.powerset, ∑ e ∈ U, if k ≤ (A ∩ T e).card then mass S A p else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      rw [indicators A,Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    _ = ∑ e ∈ U, eventMass S p (fun A => k ≤ (A ∩ T e).card) := by
      rw [Finset.sum_comm]
      unfold eventMass
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_congr rfl fun A _ => by by_cases h : k ≤ (A ∩ T e).card <;> simp [h]
    _ ≤ ∑ _e ∈ U, ((z:ℝ)*p)^k := Finset.sum_le_sum individual
    _ = _ := by simp

theorem count_tail (S : Finset I) (U : Finset E) (T : E → Finset I) (z k : ℕ)
    {p a : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 < a)
    (sub : ∀ e ∈ U, T e ⊆ S) (size : ∀ e ∈ U, (T e).card ≤ z) :
    eventMass S p (fun A => a ≤ (count U T k A:ℝ)) ≤ (U.card:ℝ)*((z:ℝ)*p)^k/a := by
  exact (SteinerConditioning.markov S (fun A => (count U T k A:ℝ)) hp hp1 ha
    (fun _ _ => Nat.cast_nonneg _)).trans (div_le_div_of_nonneg_right
      (mean_count_le S U T z k hp hp1 sub size) ha.le)

/-- Finite bound for the joint failure event in the overlap argument. -/
theorem overlap_failure (S : Finset I) (U : Finset E) (T : E → Finset I) (z n : ℕ)
    (hn : 0 < n) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (sub : ∀ e ∈ U, T e ⊆ S) (size : ∀ e ∈ U, (T e).card ≤ z) :
    eventMass S p (fun A => (n:ℝ)^(3/2:ℝ) < (count U T 2 A:ℝ) ∨ count U T 5 A ≠ 0) ≤
      (U.card:ℝ)*((z:ℝ)*p)^2/(n:ℝ)^(3/2:ℝ) + (U.card:ℝ)*((z:ℝ)*p)^5 := by
  let a := (n:ℝ)^(3/2:ℝ)
  have apos : 0 < a := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have two : eventMass S p (fun A => a < (count U T 2 A:ℝ)) ≤
      (U.card:ℝ)*((z:ℝ)*p)^2/a := by
    refine le_trans (event_mono S hp hp1 (fun _ _ h => le_of_lt h)) ?_
    exact count_tail S U T z 2 hp hp1 apos sub size
  have five : eventMass S p (fun A => count U T 5 A ≠ 0) ≤ (U.card:ℝ)*((z:ℝ)*p)^5 := by
    have link : eventMass S p (fun A => count U T 5 A ≠ 0) ≤
        eventMass S p (fun A => (1:ℝ) ≤ (count U T 5 A:ℝ)) :=
      event_mono S hp hp1 (fun A _ h => by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    exact link.trans (by simpa only [div_one] using count_tail S U T z 5 hp hp1 zero_lt_one sub size)
  exact (event_or_le S hp hp1 _ _).trans (add_le_add two five)

end SteinerOverlapProbability
