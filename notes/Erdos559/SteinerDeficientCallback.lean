import notes.Erdos559.SteinerActivatedRegionAlternative
import notes.Erdos559.SteinerRegionDeletionFromRobust
import notes.Erdos559.SteinerSelectedLayerHost

/-!
The deficient-colour extractor for a fixed activated host. The tagged
draw comes from the chosen draw for the opposite colour. The base draw
uses the conditional law of the same robust base activation used to find
the deletion cells.
-/

open Finset SimpleGraph
open BlockThinning SteinerConditioning SteinerEdgePartition
open SteinerCut SteinerFixedHostBudget SteinerHostColourAssembly SteinerUniversalColourCases
open SteinerDeficientExtraction SteinerLayerUniformRates SteinerUnionRate
open scoped Classical

namespace SteinerDeficientCallback

variable {I J V : Type*} [Fintype V] [Nonempty V] [Nonempty J]

/-- Numerical conditions for slicing the activated layer graph inside the region. -/
structure LayerRequirements (N m minimum C c groups t : ℕ) (α ρ β ε γ μ : ℝ) : Prop where
  groups42 : 42 ≤ groups
  cellsPositive : 0 < t
  betaPositive : 0 < β
  epsilonPositive : 0 < ε
  epsilonAtMostOne : ε ≤ 1
  widthNonnegative : 0 ≤ μ
  cliqueRoom : ((3*coreWidth minimum+2)+(3*coreWidth minimum+2)^2)*coreWidth minimum ≤ c
  packRoom : 2*c ≤ ρ*C
  mass : 160*(m:ℝ)*((3*coreWidth minimum+2:ℕ):ℝ)^2*groups*c ≤ α*ρ*N
  incidence : 240*((3*coreWidth minimum+2:ℕ):ℝ)^2*groups*β ≤ α*ρ
  room : 8*(SparseRamseySlicing.cellBase ε t:ℝ) ≤ α*N
  threshold : γ ≤ (1/(2*(SparseRamseySlicing.cellBase ε t:ℝ)))*α
  width : 8*μ*(SparseRamseySlicing.cellBase ε t:ℝ) ≤ α
  lossRoom : 4*(SparseRamseySlicing.cellBase ε t:ℝ) ≤ β*N
  manyRoom : 42 ≤ β*(t:ℝ)
  hierarchy : ε/4 ≤ (β/2)^21 / (2*(Nat.factorial 21:ℝ))
  bicliqueRoom : 48*(SparseRamseySlicing.cellBase ε t:ℝ)*
    (SteinerBicliqueDensity.threshold
      (((3*coreWidth minimum+2)+(3*coreWidth minimum+2)^2)*coreWidth minimum):ℝ) ≤ c

/-- Numerical conditions for deletion-side slicing and its conditional thinning. -/
structure BaseRequirements (N C c ramsey t : ℕ) (α ρ β ε γ μ τ p q : ℝ) : Prop where
  ramseyTwo : 2 ≤ ramsey
  ramseyBound : (2*c+21).choose (2*c) ≤ ramsey
  many : 4*ramsey+4 ≤ t
  epsilonPositive : 0 < ε
  epsilonAtMostOne : ε ≤ 1
  widthPositive : 0 < μ
  betaNonnegative : 0 ≤ β
  betaCap : β ≤ α/3072
  rhoCap : ρ ≤ β/16
  room : 8*(SparseRamseySlicing.cellBase ε t:ℝ) ≤ α*N
  threshold : γ ≤ (1/(2*(SparseRamseySlicing.cellBase ε t:ℝ)))*α
  width : 8*μ*(SparseRamseySlicing.cellBase ε t:ℝ) ≤ α
  irregularSmall : ((2^(ramsey+1)*ramsey.choose 2:ℕ):ℝ)*ε ≤ 1
  spread : 16 ≤ β^2*(C:ℝ)*μ
  blockRoom : 400 ≤ (C:ℝ)*μ
  mass : 768*(C:ℝ)^2 ≤ α*p*(N:ℝ)^2
  floorDensity : τ*((10^ramsey*(2*c-1):ℕ):ℝ) ≤ α*(1/24)/(32*400^2)
  gap : 2*ε ≤ τ
  thinning : 6*(C.choose 2:ℝ)*(N:ℝ)*(Real.log 4+1) ≤ ε^4*p*q*(μ*(N:ℝ))^2

set_option maxHeartbeats 850000 in
theorem extract_one {C : ℕ} (D : Packing I J V C) (A : Finset (I × Finset J))
    (subA : A ⊆ D.activations) (blocks : Finset J) (design : PairDesign D.blocks blocks)
    (baseSub : D.selected ⊆ blocks) (uniform : ∀ j ∈ blocks, (D.blocks j).card = C)
    (separate : (D.layers : Set I).PairwiseDisjoint D.labels) (layersNonempty : D.layers.Nonempty)
    (m minimum coreSize largeSize c groups tLayer ramsey tBase : ℕ)
    (m0 : 0 < m) (C2 : 2 ≤ C) (c2 : 2 ≤ c) (N2 : 2 ≤ Fintype.card V)
    {α ρ η z δ βLayer εLayer γLayerUpper μLayer βBase εBase γBaseUpper μBase τ pBase qBase qLayer
      εSparseLayer εSparseBase dLayer dBase θ : ℝ}
    (alpha0 : 0 < α) (alpha1 : α ≤ 1) (rho0 : 0 ≤ ρ)
    (regionFloor : α*(Fintype.card V:ℝ) ≤ largeSize)
    (coverage : ∀ i ∈ D.layers, (1-η)*(Fintype.card V:ℝ) ≤ ((D.labels i).biUnion D.blocks).card)
    (coverLoss : η ≤ α/4)
    (layerCount : pBase*(Fintype.card V:ℝ)/(6*(C:ℝ)) ≤ z) (majority : z/2 ≤ (D.layers.card:ℝ))
    (layerRequirements : LayerRequirements (Fintype.card V) m minimum C c groups tLayer
      α ρ βLayer εLayer γLayerUpper μLayer)
    (baseRequirements : BaseRequirements (Fintype.card V) C c ramsey tBase
      α ρ βBase εBase γBaseUpper μBase τ pBase qBase)
    (mono : Finset (I × Finset J) → Prop) (test : ℕ)
    (activation : SteinerSelectedLayerHost.GoodActivation D δ γLayerUpper βLayer test mono A)
    (adaptive : ∀ b : ℕ, μLayer*(Fintype.card V:ℝ) ≤ b → b ≤ Fintype.card V →
      SteinerDensifierRedSampling.GoodOutcome (fun (_ : I) => D.blocks) D.layers D.labels
        (rate (Fintype.card V)) βLayer b A)
    (window : ¬SteinerBothColourExtraction.WindowFails D.blocks pBase γBaseUpper D.selected)
    (robust : ¬SteinerJointRobustBase.Failure D.blocks blocks C βBase ρ pBase D.selected)
    (pBase0 : 0 < pBase) (qBase1 : qBase ≤ 1)
    (active : ∀ i ∈ blocks, pBase = activeProb (blockEdges D.blocks i) qBase)
    (layerAmbient baseAmbient : Finset (Sym2 V) → Prop)
    (baseConditional : conditionalBad D.blocks blocks D.selected qBase (fun E => ¬baseAmbient E) ≤ θ)
    (conditionalRoom : θ+441*(2*Real.exp (-(Fintype.card V:ℝ))) < 1)
    (layerWidths : ∀ b : ℕ, 0 < b → μLayer*(Fintype.card V:ℝ) ≤ b → b ≤ Fintype.card V →
      ∃ s : SparseParameters (Fintype.card V) b m minimum coreSize
          (unionRate D.layers.card qLayer) εSparseLayer dLayer,
        s.μ = μLayer ∧ ∀ E, layerAmbient E → s.good E)
    (baseWidths : ∀ b : ℕ, 0 < b → μBase*(Fintype.card V:ℝ) ≤ b → b ≤ Fintype.card V →
      ∃ s : SparseParameters (Fintype.card V) b m minimum coreSize qBase εSparseBase dBase,
        ∀ E, baseAmbient E → s.good E)
    (layerEps : 4*εLayer ≤ εSparseLayer)
    (layerDense : dLayer ≤ (SteinerDensifierRed.paperTau groups (3*βLayer) 1/2)*
      unionRate D.layers.card qLayer)
    (baseEps : 4*εBase ≤ εSparseBase) (baseDense : dBase ≤ (τ/2)*qBase) :
    ∀ red : SimpleGraph V, red ≤ D.host A → ∀ draw,
      SteinerSelectedLayerHost.Compatible D A qLayer εLayer
        (SteinerDensifierRed.paperTau groups (3*βLayer) 1) μLayer layerAmbient red draw →
      ∀ region : Finset V, largeSize ≤ region.card → ∀ missingColour,
      ¬SteinerMonochromaticTree.Universal (colourGraph (D.host A) red region missingColour)
        m (3*coreWidth minimum+2) (coreWidth minimum) →
      (∀ U ⊆ region, coreSize ≤ U.card →
        SteinerMonochromaticTree.Universal (colourGraph (D.host A) red U (!missingColour))
          m (3*coreWidth minimum+2) (coreWidth minimum)) →
      ∃ data : ExtractedCells (colourHost (D.host A) red (!missingColour)) m minimum,
        (∀ i, data.original i ⊆ region) ∧ (coreSize:ℝ) ≤ (3/8:ℝ)*data.width := by
  intro red redSub draw compatible region regionLarge missingColour missing _
  let N := Fintype.card V
  let W := fun (_ : I) => D.blocks
  let γLayer := SteinerDensifierRed.paperTau groups (3*βLayer) 1
  have sizeRegion : α*(N:ℝ) ≤ region.card := regionFloor.trans (by exact_mod_cast regionLarge)
  have coverHalf : η ≤ 1/2 := by linarith only [coverLoss,alpha1]
  have loss (i : I) (hi : i ∈ D.layers) :
      ((Finset.univ \ (D.labels i).biUnion (W i)).card:ℝ) ≤ α*(N:ℝ)/4 := by
    have split : ((Finset.univ \ (D.labels i).biUnion (W i)).card:ℝ) +
        (((D.labels i).biUnion (W i)).card:ℝ) = N := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ ((D.labels i).biUnion (W i)))).trans Finset.card_univ
    have scaled := mul_le_mul_of_nonneg_right coverLoss (Nat.cast_nonneg (α := ℝ) N)
    have covered := coverage i hi
    nlinarith only [split,scaled,covered]
  have activeLabels : D.layers.biUnion D.labels ⊆ D.selected := by
    intro j hj
    obtain ⟨i,hi,hij⟩ := Finset.mem_biUnion.mp hj
    exact D.selected_labels i hi hij
  obtain ⟨bLayer,bL0,bLwide,bLcap,alternative⟩ :=
    SteinerActivatedRegionAlternative.of_activation (D.host A) red redSub region missingColour
      m minimum m0 missing W D.labels D.layers layersNonempty A subA (D.activated_le subA)
      D.matching C c groups tLayer (by omega) (by omega) layerRequirements.groups42
      layerRequirements.cellsPositive D.uniform layerRequirements.cliqueRoom alpha0 alpha1 rho0
      layerRequirements.betaPositive layerRequirements.epsilonPositive layerRequirements.epsilonAtMostOne
      layerRequirements.widthNonnegative N2 layerRequirements.packRoom loss sizeRegion
      layerRequirements.mass layerRequirements.incidence layerRequirements.room layerRequirements.threshold
      layerRequirements.width layerRequirements.lossRoom layerRequirements.manyRoom
      layerRequirements.hierarchy layerRequirements.bicliqueRoom activation.layer.uniform adaptive
  obtain ⟨bBase,bB0,bBwide,bBcap,baseCells⟩ :=
    SteinerRegionDeletionFromRobust.base_cells (D.host A) red redSub region missingColour
      D.blocks blocks D.selected design baseSub (D.base_le A) D.layers D.labels activeLabels separate
      D.matching C c ramsey tBase C2 c2 baseRequirements.ramseyTwo baseRequirements.ramseyBound
      baseRequirements.many uniform alpha0 alpha1 pBase0 baseRequirements.epsilonPositive
      baseRequirements.epsilonAtMostOne baseRequirements.widthPositive baseRequirements.betaNonnegative
      baseRequirements.betaCap baseRequirements.rhoCap coverHalf layerCount majority coverage sizeRegion
      baseRequirements.room baseRequirements.threshold baseRequirements.width window
      baseRequirements.irregularSmall baseRequirements.spread baseRequirements.blockRoom
      baseRequirements.mass baseRequirements.floorDensity robust
  obtain ⟨layer,layerWidth,layerGood⟩ := layerWidths bLayer bL0 bLwide bLcap
  obtain ⟨base,baseGood⟩ := baseWidths bBase bB0 bBwide bBcap
  let S := if missingColour then draw.2 else draw.1
  have oppositeDraw : SteinerSelectedLayerHost.Draw D A
      (colourHost (D.host A) red (!missingColour)) qLayer εLayer γLayer μLayer layerAmbient S := by
    cases missingColour
    · exact compatible.1
    · exact compatible.2
  have transfer : ¬SteinerLayerRegularityTransfer.BadPair W A
      (colourHost (D.host A) red (!missingColour)) εLayer γLayer layer.μ
      (unionRate D.layers.card (rate N)) (unionRate D.layers.card qLayer)
      (S ∩ SteinerLayerCoupling.eligible D.layers D.labels W) := by
    rw [layerWidth]
    exact oppositeDraw.transfer
  have conditional : conditionalBad D.blocks blocks D.selected qBase (fun E => ¬base.good E) ≤ θ :=
    (SteinerNestedCellAmbient.conditional_mono D.blocks blocks D.selected base.p0.le qBase1
      (fun i hi => (active i (baseSub hi)).symm ▸ pBase0)
      (P := fun E => ¬base.good E) (Q := fun E => ¬baseAmbient E)
      (fun E bad good => bad (baseGood E good))).trans baseConditional
  have threshold : 6*(C.choose 2:ℝ)*(N:ℝ)*(Real.log 4+1) ≤
      εBase^4*pBase*qBase*(bBase:ℝ)*bBase := calc
    _ ≤ εBase^4*pBase*qBase*(μBase*(N:ℝ))^2 := baseRequirements.thinning
    _ ≤ εBase^4*pBase*qBase*(bBase:ℝ)^2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg baseRequirements.widthPositive.le (Nat.cast_nonneg N)) bBwide 2)
        (mul_nonneg (mul_nonneg (pow_nonneg baseRequirements.epsilonPositive.le _) pBase0.le) base.p0.le)
    _ = _ := by ring
  exact SteinerDeficientExtraction.extract_deficient (D.host A) red region missingColour
    D.blocks blocks D.selected design baseSub D.layers D.labels A S layer base alternative
    (layerGood _ oppositeDraw.ambientGood) transfer layerEps layerDense baseCells C2
    (fun j hj => (uniform j (baseSub hj)).le) pBase0 qBase1 active baseRequirements.epsilonPositive
    baseRequirements.epsilonAtMostOne baseRequirements.gap threshold conditional conditionalRoom
    baseEps baseDense

end SteinerDeficientCallback
