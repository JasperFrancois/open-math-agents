import notes.Erdos559.SteinerLinearColouring

/-!
# Probability of almost-perfect block matching classes

This is the probabilistic passage in Lemma 5.13 of Draganić and Petrova.
The colouring input is the precise bounded-rank, linear-family theorem in
the accepted Erdős 19 reduction. Near-regularity is proved for the random
Steiner blocks, with an explicit bound for the probability of failure.
-/
open Finset Filter
open scoped Classical Topology
open SteinerCut SteinerDegreeConcentration SteinerMatchingExtraction SteinerLinearColouring FiniteBernoulli

namespace SteinerAlmostPerfect
universe u

def HasClasses {I : Type u} {n : ℕ} (B : I → Finset (Fin n)) (A : Finset I) (t η : ℝ) : Prop :=
  ∃ (z : ℕ) (colour : I → Fin z) (good : Finset (Fin z)),
    (∀ j, ((classBlocks A colour j : Finset I) : Set I).PairwiseDisjoint B) ∧
    (1-η)*t ≤ good.card ∧ (good.card:ℝ) ≤ (1+η)*t ∧
    ∀ j ∈ good, (1-η)*(n:ℝ) ≤ (covered B A colour j).card

theorem failure_bound (prior : LinearFamilyColouring) (C : ℕ) (hC : 2 ≤ C)
    (η : ℝ) (hη : 0 < η) (half : η ≤ 1/2) :
    ∃ N : ℕ, ∀ (I : Type u) (n : ℕ) (B : I → Finset (Fin n)) (s : Finset I) (p : ℝ),
      0<n → PairDesign B s → (∀ i∈s,(B i).card=C) → 0≤p → p≤1 →
      (N:ℝ) ≤ p*(replication n C) →
      12*Real.log (n:ℝ) ≤ (tolerance (η^3))^2*p*(replication n C) →
      eventMass s p (fun A => ¬HasClasses B A (p*(replication n C)) η) ≤ 2/(n:ℝ) := by
  classical
  obtain ⟨N,colour⟩ := near_perfect.{u} prior C hC hη half
  refine ⟨N,?_⟩
  intro I n B s p hn design uniform hp hp1 big threshold
  let τ := tolerance (η^3)
  have tau : 0 ≤ τ := le_min (by positivity) (by norm_num)
  have small : τ ≤ 1 := min_le_right _ _
  have reduce : eventMass s p (fun A => ¬HasClasses B A (p*(replication n C)) η) ≤
      eventMass s p (fun A => ∃ v : Fin n, Irregular (through B A v).card (replication n C) p τ) := by
    apply event_mono s hp hp1
    intro A sub fails
    by_contra h
    have ok (v : Fin n) : ¬ Irregular (through B A v).card (replication n C) p τ := fun hh => h ⟨v,hh⟩
    have low (v : Fin n) : (1-τ)*(p*(replication n C)) ≤ (through B A v).card := by
      rw [←mul_assoc]
      exact le_of_not_gt (fun hh => ok v (Or.inl hh))
    have high (v : Fin n) : ((through B A v).card:ℝ) ≤ (1+τ)*(p*(replication n C)) := by
      rw [←mul_assoc]
      exact le_of_not_gt (fun hh => ok v (Or.inr hh))
    exact fails (colour I n hn B s A design sub uniform (p*(replication n C)) big low high)
  apply reduce.trans
  have H := failure_mass_le_inv B s design hC uniform (by simpa only [Fintype.card_fin] using hn)
    hp hp1 tau small (by simpa only [Fintype.card_fin] using threshold)
  simpa only [failureMass, Fintype.card_fin] using H

theorem whp (prior : LinearFamilyColouring) (C : ℕ) (hC : 2≤C) (η : ℝ) (hη : 0<η) (half : η≤1/2)
    {I : ℕ → Type u} (n : ℕ → ℕ) (B : ∀ j, I j → Finset (Fin (n j))) (s : ∀ j, Finset (I j))
    (p : ℕ → ℝ) (design : ∀ j, PairDesign (B j) (s j))
    (uniform : ∀ j i, i∈s j → ((B j) i).card=C) (hp : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (vertices : Tendsto n atTop atTop)
    (expectation : Tendsto (fun j => p j*(replication (n j) C:ℝ)) atTop atTop)
    (threshold : ∀ᶠ j in atTop, 12*Real.log (n j:ℝ) ≤ (tolerance (η^3))^2*p j*(replication (n j) C)) :
    Tendsto (fun j => eventMass (s j) (p j) (fun A => ¬HasClasses (B j) A (p j*(replication (n j) C)) η))
      atTop (𝓝 0) := by
  obtain ⟨N,bound⟩ := failure_bound.{u} prior C hC η hη half
  have growth := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp vertices
  have decay := tendsto_inv_atTop_zero.comp growth
  have limit : Tendsto (fun j => 2/(n j:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def,div_eq_mul_inv] using (tendsto_const_nhds (x:=(2:ℝ))).mul decay
  apply squeeze_zero' (Eventually.of_forall fun j => event_nonneg _ (hp j) (hp1 j) _) _ limit
  filter_upwards [vertices.eventually_ge_atTop 1, expectation.eventually_ge_atTop (N:ℝ), threshold]
    with j hn mean th
  exact bound (I j) (n j) (B j) (s j) (p j) hn (design j) (uniform j) (hp j) (hp1 j) mean th

end SteinerAlmostPerfect
