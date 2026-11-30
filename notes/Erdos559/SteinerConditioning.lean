import notes.Erdos559.SteinerSampling

/-!
# Fixing a first-stage graph before thinning

A finite Fubini and Markov argument for the step before Definition 5.14 in
Draganić and Petrova, https://arxiv.org/abs/2207.05048. If a bad event for the
independent-edge graph has probability ε, the mass of first-stage block samples
whose conditional bad-event mass is at least η is at most ε/η.
-/

open Finset SimpleGraph
open scoped Classical
namespace SteinerConditioning
open FiniteBernoulli BlockThinning SteinerCut SteinerEdgePartition PaperBlockThinning

variable {I V : Type*} [Fintype V]

noncomputable def conditionalOutcome (B : I → Finset V) (s A : Finset I) (E : Finset (Sym2 V))
    (q : ℝ) : ℝ :=
  (∏ i ∈ A, condMass (blockEdges B i) (E ∩ blockEdges B i) q) *
    ∏ i ∈ s \ A, (if E ∩ blockEdges B i = ∅ then (1:ℝ) else 0)

noncomputable def conditionalBad (B : I → Finset V) (s A : Finset I) (q : ℝ)
    (bad : Finset (Sym2 V) → Prop) : ℝ :=
  ∑ E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset, if bad E then conditionalOutcome B s A E q else 0

theorem mixture (B : I → Finset V) (s : Finset I) (E : Finset (Sym2 V)) (p q : ℝ) :
    ∑ A ∈ s.powerset, mass s A p * conditionalOutcome B s A E q = twoStageMass B s E p q := by
  unfold twoStageMass
  apply Finset.sum_congr rfl
  intro A _
  have factor (i : I) : (if E ∩ blockEdges B i = ∅ then 1-p else 0) =
      (1-p)*(if E ∩ blockEdges B i = ∅ then (1:ℝ) else 0) := by
    split_ifs <;> simp
  simp only [conditionalOutcome, mass, factor, Finset.prod_mul_distrib, Finset.prod_const]
  ring

theorem average_bad (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    {p q : ℝ} (hp : 0 < p) (active : ∀ i ∈ s, p=activeProb (blockEdges B i) q)
    (bad : Finset (Sym2 V) → Prop) :
    ∑ A ∈ s.powerset, mass s A p * conditionalBad B s A q bad =
      eventMass (⊤ : SimpleGraph V).edgeFinset q bad := by
  unfold conditionalBad eventMass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro E hE
  by_cases h : bad E
  · simp only [if_pos h]
    exact (mixture B s E p q).trans (all_outcomes B s design E (Finset.mem_powerset.mp hE) hp active)
  · simp [h]

theorem conditional_nonneg (B : I → Finset V) (s A : Finset I) (hA : A ⊆ s) {p q : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (active : ∀ i ∈ s, p=activeProb (blockEdges B i) q) (bad : Finset (Sym2 V) → Prop) :
    0 ≤ conditionalBad B s A q bad := by
  apply Finset.sum_nonneg
  intro E _
  split_ifs
  · apply mul_nonneg
    · exact Finset.prod_nonneg (fun i hi => cond_nonneg _ _ hq hq1 ((active i (hA hi)).symm ▸ hp))
    · apply Finset.prod_nonneg
      intro i _
      split_ifs <;> norm_num
  · exact le_rfl

theorem markov {X : Type*} [DecidableEq X] (S : Finset X) {p η : ℝ} (f : Finset X → ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 < η) (hf : ∀ A ⊆ S, 0 ≤ f A) :
    eventMass S p (fun A => η ≤ f A) ≤ (∑ A ∈ S.powerset, mass S A p * f A)/η := by
  apply (le_div_iff₀ hη).mpr
  unfold eventMass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro A hA
  have nonnegative := mass_nonneg S A hp hp1
  split_ifs with hi
  · exact mul_le_mul_of_nonneg_left hi nonnegative
  · simpa using mul_nonneg nonnegative (hf A (Finset.mem_powerset.mp hA))

theorem base_failure_bound (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    {p q η : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hη : 0 < η)
    (active : ∀ i ∈ s, p=activeProb (blockEdges B i) q) (bad : Finset (Sym2 V) → Prop) :
    eventMass s p (fun A => η ≤ conditionalBad B s A q bad) ≤
      eventMass (⊤ : SimpleGraph V).edgeFinset q bad / η := by
  have h := markov s (fun A => conditionalBad B s A q bad) hp.le hp1 hη
    (fun A hA => conditional_nonneg B s A hA hp hq hq1 active bad)
  rwa [average_bad B s design hp active bad] at h

end SteinerConditioning

namespace SteinerConditioning
open FiniteBernoulli BlockThinning SteinerCut SteinerEdgePartition
variable {I V : Type*} [Fintype V]

theorem simultaneous_witness {X : Type*} [DecidableEq X] (s : Finset X) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (P Q : Finset X → Prop)
    (total : eventMass s p P + eventMass s p Q < 1) : ∃ A ⊆ s, ¬P A ∧ ¬Q A := by
  classical
  by_contra! h
  have upper : (1:ℝ) ≤ eventMass s p P + eventMass s p Q := calc
    1 = ∑ A ∈ s.powerset, mass s A p := (mass_sum s p).symm
    _ ≤ ∑ A ∈ s.powerset, ((if P A then mass s A p else 0) + (if Q A then mass s A p else 0)) := by
      apply Finset.sum_le_sum
      intro A hA
      have hm := mass_nonneg s A hp hp1
      by_cases b : P A
      · by_cases c : Q A <;> simp [b,c,hm]
      · have c := h A (Finset.mem_powerset.mp hA) b
        simp [b,c]
    _ = _ := by rw [Finset.sum_add_distrib]; rfl
  exact (not_le_of_gt total) upper

theorem fix_good_base (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    {p q η : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hη : 0 < η)
    (active : ∀ i ∈ s, p=activeProb (blockEdges B i) q)
    (baseBad : Finset I → Prop) (thinBad : Finset (Sym2 V) → Prop)
    (room : eventMass s p baseBad + eventMass (⊤ : SimpleGraph V).edgeFinset q thinBad / η < 1) :
    ∃ A ⊆ s, ¬baseBad A ∧ conditionalBad B s A q thinBad < η := by
  have tail := base_failure_bound B s design hp hp1 hq hq1 hη active thinBad
  obtain ⟨A,hA,works,light⟩ := simultaneous_witness s hp.le hp1 baseBad
    (fun A => η ≤ conditionalBad B s A q thinBad)
    ((add_le_add (le_refl (eventMass s p baseBad)) tail).trans_lt room)
  exact ⟨A,hA,works,lt_of_not_ge light⟩

end SteinerConditioning
