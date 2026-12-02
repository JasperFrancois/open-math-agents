import notes.Erdos559.SteinerInheritanceWeightedCut
import notes.Erdos559.SteinerInheritanceUniform

/-!
A single Bernoulli graph controls both the medium cuts and all external
anchor pairs of every large regular cut in every subgraph.
-/

open Finset SimpleGraph FiniteBernoulli
open scoped BigOperators Classical
open SteinerInheritanceConditioning SteinerInheritanceSampling

namespace SteinerRandomInheritance

variable {V : Type*} [Fintype V]

local notation "cutGraph" => fun F : Finset (Sym2 V) => fromEdgeSet (F : Set (Sym2 V))

noncomputable def badSamples (X Y : Finset V) (F : Finset (Sym2 V)) (q : ℕ) (η p : ℝ) :
    Finset (Finset V × Finset V) :=
  SteinerInheritanceSmallSets.badPairs (cutGraph F) X Y q η p (η*p/8)

def Good (D : Finset (Sym2 V)) (r q m : ℕ) (γ ε η p : ℝ) : Prop :=
  SteinerMediumCutUniformity.Good p r D ∧
    ∀ X Y : Finset V, Disjoint X Y →
      γ*(Fintype.card V : ℝ) ≤ X.card → γ*(Fintype.card V : ℝ) ≤ Y.card →
      ∀ F ⊆ D ∩ cut X Y, SparsePairs.Regular (cutGraph F) ε p X Y →
        ¬largeCover X Y (badSamples X Y F q η p) m (D \ cut X Y)

set_option maxHeartbeats 1500000 in
theorem failure_mass (r q m budget : ℕ) {γ ε η p ρ : ℝ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (γ0 : 0 ≤ γ) (ρ0 : 0 ≤ ρ)
    (N2 : 2 ≤ Fintype.card V) (r1 : 1 ≤ r)
    (rate : 42*Real.log (Fintype.card V) ≤ p*r)
    (enough : 2*p*(Fintype.card V : ℝ)^2 ≤ budget)
    (small : ∀ X Y : Finset V, Disjoint X Y →
      γ*(Fintype.card V : ℝ) ≤ X.card → γ*(Fintype.card V : ℝ) ≤ Y.card →
      ∀ F : Finset (Sym2 V), SparsePairs.Regular (cutGraph F) ε p X Y →
        SteinerInheritanceWeightedCut.upperCuts (cutGraph F) X Y r p →
        ((badSamples X Y F q η p).card:ℝ)*p^(q+q) ≤ ρ) :
    eventMass (⊤ : SimpleGraph V).edgeFinset p (fun D => ¬Good D r q m γ ε η p) ≤
      1/(Fintype.card V : ℝ)^3 +
        (4:ℝ)^(Fintype.card V)*
        (Real.exp (-(p*(γ*(Fintype.card V : ℝ))^2)/6) +
          (2:ℝ)^budget*((((Fintype.card V:ℝ)^2)*ρ)^(m+1))) := by
  let E := (⊤ : SimpleGraph V).edgeFinset
  let exposed (X Y : Finset V) (F : Finset (Sym2 V)) : Prop :=
    Disjoint X Y ∧ γ*(Fintype.card V : ℝ) ≤ X.card ∧ γ*(Fintype.card V : ℝ) ≤ Y.card ∧
      SparsePairs.Regular (cutGraph F) ε p X Y ∧
        SteinerInheritanceWeightedCut.upperCuts (cutGraph F) X Y r p
  let mediumFail (D : Finset (Sym2 V)) : Prop := ¬SteinerMediumCutUniformity.Good p r D
  let inheritFail (D : Finset (Sym2 V)) : Prop :=
    ∃ X Y : Finset V, Disjoint X Y ∧ γ*(Fintype.card V : ℝ) ≤ X.card ∧
      γ*(Fintype.card V : ℝ) ≤ Y.card ∧
      ∃ F ⊆ D ∩ cut X Y, exposed X Y F ∧ largeCover X Y (badSamples X Y F q η p) m (D \ cut X Y)
  have project : eventMass E p (fun D => ¬Good D r q m γ ε η p) ≤
      eventMass E p (fun D => mediumFail D ∨ inheritFail D) := by
    apply event_mono E p0 p1
    intro D _ bad
    by_cases good : SteinerMediumCutUniformity.Good p r D
    · right
      by_contra absent
      apply bad
      refine ⟨good,?_⟩
      intro X Y apart xLarge yLarge F inside reg hCover
      have sub : cutGraph F ≤ cutGraph D := SimpleGraph.fromEdgeSet_mono
        (fun _ hx => (inside.trans inter_subset_left) hx)
      have upper := SteinerInheritanceWeightedCut.upper_of_sample good (cutGraph F) sub X Y apart
      exact absent ⟨X,Y,apart,xLarge,yLarge,F,inside,⟨apart,xLarge,yLarge,reg,upper⟩,hCover⟩
    · exact Or.inl good
  have medium := SteinerMediumCutUniformity.failure_mass E p0 p1 N2 r1 rate
  have sides (X Y : Finset V) (F : Finset (Sym2 V)) (Z : Finset V × Finset V)
      (mem : Z ∈ badSamples X Y F q η p) :
      Z.1 ⊆ X ∧ Z.2 ⊆ Y ∧ Z.1.card = q ∧ Z.2.card = q := by
    have parts := mem_product.mp (mem_filter.mp mem).1
    have left := mem_powersetCard.mp parts.1
    have right := mem_powersetCard.mp parts.2
    exact ⟨left.1,right.1,left.2,right.2⟩
  have inherited := SteinerInheritanceUniform.all_large_cuts
    (fun X Y F => badSamples X Y F q η p) exposed q q m budget sides p0 p1 ρ0 γ0 enough
    (fun X Y F hex => small X Y hex.1 hex.2.1 hex.2.2.1 F hex.2.2.2.1 hex.2.2.2.2)
  exact (project.trans (event_or_le E p0 p1 mediumFail inheritFail)).trans
    (add_le_add medium inherited)

end SteinerRandomInheritance
