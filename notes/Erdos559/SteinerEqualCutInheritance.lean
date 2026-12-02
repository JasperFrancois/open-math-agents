import notes.Erdos559.SteinerRandomInheritance

/-!
Inheritance with a budget depending on the common cell size. This keeps
the regularity tolerance independent of the lower bound on cell sizes.
-/

open Finset SimpleGraph FiniteBernoulli
open scoped BigOperators Classical
open SteinerInheritanceConditioning SteinerInheritanceSampling

namespace SteinerEqualCutInheritance

variable {V : Type*} [Fintype V]

local notation "cutGraph" => fun F : Finset (Sym2 V) => fromEdgeSet (F : Set (Sym2 V))

def eligible (γ : ℝ) (X Y : Finset V) : Prop :=
  Disjoint X Y ∧ X.card = Y.card ∧ γ*(Fintype.card V : ℝ) ≤ X.card

def Good (D : Finset (Sym2 V)) (r : ℕ) (q m : ℕ → ℕ) (γ ε η p : ℝ) : Prop :=
  SteinerMediumCutUniformity.Good p r D ∧
    ∀ X Y : Finset V, eligible γ X Y → ∀ F ⊆ D ∩ cut X Y,
      SparsePairs.Regular (cutGraph F) ε p X Y →
      ¬largeCover X Y (SteinerRandomInheritance.badSamples X Y F (q X.card) η p)
        (m X.card) (D \ cut X Y)

set_option maxHeartbeats 2600000 in
theorem failure_mass (r : ℕ) (q m budget : ℕ → ℕ) (ρ : ℕ → ℝ)
    {γ ε η p b : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (b0 : 0 ≤ b)
    (N2 : 2 ≤ Fintype.card V) (r1 : 1 ≤ r)
    (rate : 42*Real.log (Fintype.card V) ≤ p*r)
    (num : ∀ M : ℕ, γ*(Fintype.card V : ℝ) ≤ M →
      0 ≤ ρ M ∧ 2*p*(M:ℝ)^2 ≤ budget M ∧
        Real.exp (-(p*(M:ℝ)^2)/6)+(2:ℝ)^(budget M)*
          (((Fintype.card V : ℝ)^2)*ρ M)^(m M+1) ≤ b)
    (small : ∀ X Y : Finset V, eligible γ X Y → ∀ F : Finset (Sym2 V),
      SparsePairs.Regular (cutGraph F) ε p X Y →
      SteinerInheritanceWeightedCut.upperCuts (cutGraph F) X Y r p →
      ((SteinerRandomInheritance.badSamples X Y F (q X.card) η p).card:ℝ)*
        p^(q X.card+q X.card) ≤ ρ X.card) :
    eventMass (⊤ : SimpleGraph V).edgeFinset p (fun D => ¬Good D r q m γ ε η p) ≤
      1/(Fintype.card V : ℝ)^3 + (4:ℝ)^(Fintype.card V)*b := by
  let E := (⊤ : SimpleGraph V).edgeFinset
  let J := (Finset.univ : Finset (Finset V × Finset V)).filter fun U => eligible γ U.1 U.2
  let failure (U : Finset V × Finset V) (D : Finset (Sym2 V)) : Prop :=
    ∃ F ⊆ D ∩ cut U.1 U.2,
      (SparsePairs.Regular (cutGraph F) ε p U.1 U.2 ∧
        SteinerInheritanceWeightedCut.upperCuts (cutGraph F) U.1 U.2 r p) ∧
      largeCover U.1 U.2 (SteinerRandomInheritance.badSamples U.1 U.2 F (q U.1.card) η p)
        (m U.1.card) (D \ cut U.1 U.2)
  let mediumFail (D : Finset (Sym2 V)) := ¬SteinerMediumCutUniformity.Good p r D
  let inheritedFail (D : Finset (Sym2 V)) := ∃ U ∈ J, failure U D
  have split : eventMass E p (fun D => ¬Good D r q m γ ε η p) ≤
      eventMass E p (fun D => mediumFail D ∨ inheritedFail D) := by
    apply event_mono E p0 p1
    intro D _ fail
    by_cases good : SteinerMediumCutUniformity.Good p r D
    · right
      by_contra absent
      apply fail
      refine ⟨good,?_⟩
      intro X Y chosen F inside reg hCover
      have sub : cutGraph F ≤ cutGraph D := SimpleGraph.fromEdgeSet_mono
        (fun _ hx => (inside.trans inter_subset_left) hx)
      have upper := SteinerInheritanceWeightedCut.upper_of_sample good (cutGraph F) sub X Y chosen.1
      exact absent ⟨(X,Y),mem_filter.mpr ⟨mem_univ _,chosen⟩,F,inside,⟨reg,upper⟩,hCover⟩
    · exact Or.inl good
  have each (U : Finset V × Finset V) (inJ : U ∈ J) : eventMass E p (failure U) ≤ b := by
    obtain ⟨apart,same,large⟩ := (mem_filter.mp inJ).2
    have chosen : eligible γ U.1 U.2 := ⟨apart,same,large⟩
    obtain ⟨ρ0,enough,final⟩ := num U.1.card large
    have enough' : 2*p*(U.1.card:ℝ)*(U.2.card:ℝ) ≤ budget U.1.card := by
      rw [← same]
      exact (by nlinarith only [enough])
    have sides (F : Finset (Sym2 V)) (A : Finset V × Finset V)
        (mem : A ∈ SteinerRandomInheritance.badSamples U.1 U.2 F (q U.1.card) η p) :
        A.1 ⊆ U.1 ∧ A.2 ⊆ U.2 ∧ A.1.card = q U.1.card ∧ A.2.card = q U.1.card := by
      have parts := mem_product.mp (mem_filter.mp mem).1
      have left := mem_powersetCard.mp parts.1
      have right := mem_powersetCard.mp parts.2
      exact ⟨left.1,right.1,left.2,right.2⟩
    have rate := SteinerInheritanceUniform.fixed_cut_tail U.1 U.2 apart
      (fun F => SteinerRandomInheritance.badSamples U.1 U.2 F (q U.1.card) η p)
      (fun F => SparsePairs.Regular (cutGraph F) ε p U.1 U.2 ∧
        SteinerInheritanceWeightedCut.upperCuts (cutGraph F) U.1 U.2 r p)
      (q U.1.card) (q U.1.card) (m U.1.card) (budget U.1.card) sides p0 p1 ρ0 enough'
      (fun F re => small U.1 U.2 chosen F re.1 re.2)
    refine rate.trans ?_
    rw [← same]
    simpa only [pow_two, mul_assoc] using final
  have count : J.card ≤ 4^(Fintype.card V) := by
    refine (card_le_card (filter_subset ..)).trans_eq ?_
    simp [Fintype.card_prod,Fintype.card_finset,← mul_pow]
  have sumBound : eventMass E p inheritedFail ≤ (4:ℝ)^(Fintype.card V)*b := by
    calc
      _ ≤ ∑ j ∈ J, eventMass E p (failure j) := FiniteBernoulli.union_bound E p0 p1 _ _
      _ ≤ ∑ _j ∈ J, b := sum_le_sum each
      _ = (J.card:ℝ)*b := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) b0
  have medium := SteinerMediumCutUniformity.failure_mass E p0 p1 N2 r1 rate
  exact (split.trans (event_or_le E p0 p1 mediumFail inheritedFail)).trans
    (add_le_add medium sumBound)

end SteinerEqualCutInheritance
