import notes.Erdos559.SteinerCanonicalDenseEvents
import notes.Erdos559.SteinerLocalLayerUniverse
import notes.Erdos559.SteinerTeamBaseEquipartition
import notes.Erdos559.SteinerDeficientCallback

/-!
Assemble the three colour-extraction fields for the one canonical packing
and one selected activation. The numerical and ambient requirements are
inputs to this finite statement.
-/

open Finset SimpleGraph
open BlockThinning SteinerConditioning SteinerEdgePartition
open SteinerCut SteinerHostColourAssembly SteinerBothColourExtraction
open SteinerDeficientExtraction SteinerDeficientCallback SteinerUnionRate
open scoped Classical

namespace SteinerFixedHostCallbacks

/-- Whole-host regularity and thinning requirements for the both-colours branch. -/
structure BothRequirements (N C largeSize : ℕ)
    (p q γ εDense εSparse μ d₀ a : ℝ) : Prop where
  gammaPositive : 0 < γ
  gammaHalf : γ ≤ 1/2
  epsilonPositive : 0 < εDense
  epsilonAtMostOne : εDense ≤ 1
  widthNonnegative : 0 ≤ μ
  room : 8*(SparseRamseySlicing.cellBase εDense ramseyOrder:ℝ) ≤ N
  upperThreshold : γ ≤ 1/(2*(SparseRamseySlicing.cellBase εDense ramseyOrder:ℝ))
  width : 8*μ*(SparseRamseySlicing.cellBase εDense ramseyOrder:ℝ) ≤ 1
  whereWindow : γ ≤ εDense*μ
  few : εDense*(ramseyOrder.choose 2:ℝ) < 2
  transferMargin : 2*(εDense+2*γ) ≤ 1/4
  widen : 4*(εDense+2*γ) ≤ εSparse
  thinning : 6*(C.choose 2:ℝ)*(N:ℝ)*(Real.log 4+1) ≤ (εDense+2*γ)^4*p*q*(μ*(N:ℝ))^2
  armPositive : 0 < a
  density : d₀ ≤ q/8
  reserveSize : (largeSize:ℝ) ≤ (3/8:ℝ)*(μ*(N:ℝ))

set_option maxHeartbeats 850000 in
theorem of_activation {N C z : ℕ} {selected : Finset (Finset (Fin N))} {δ η : ℝ}
    (R : SteinerCanonicalHostPacking.Reindexed selected C z δ η)
    (A : Finset (Fin z × Finset (Finset (Fin N)))) (subA : A ⊆ R.packing.activations)
    (blocks : Finset (Finset (Fin N))) (design : PairDesign id blocks)
    (baseSub : selected ⊆ blocks) (uniform : ∀ j ∈ blocks, j.card = C)
    (m minimum coreSize largeSize c groups tLayer ramsey tBase rBoth : ℕ)
    (m0 : 0 < m) (C2 : 2 ≤ C) (c2 : 2 ≤ c) (N2 : 2 ≤ N) (z0 : 0 < z)
    {α ρ γMono βMono βLayer εLayer γLayerUpper μLayer βBase εBase γBaseUpper μBase τ pBase qBase qLayer
      εSparseLayer εSparseBase dLayer dBase θ
      εBoth εSparseBoth μBoth ηBoth d₀Both dBoth KBoth reserveBoth slackBoth aBoth : ℝ}
    (alpha0 : 0 < α) (alpha1 : α ≤ 1) (rho0 : 0 ≤ ρ)
    (regionFloor : α*(N:ℝ) ≤ largeSize) (coverLoss : η ≤ α/4)
    (layerCount : pBase*(N:ℝ)/(6*(C:ℝ)) ≤ z)
    (coreRoom : γMono*(N:ℝ) ≤ coreSize) (orderRoom : (m:ℝ) ≤ βMono*N)
    (layerRequirements : LayerRequirements N m minimum C c groups tLayer
      α ρ βLayer εLayer γLayerUpper μLayer)
    (baseRequirements : BaseRequirements N C c ramsey tBase
      α ρ βBase εBase γBaseUpper μBase τ pBase qBase)
    (bothRequirements : BothRequirements N C largeSize pBase qBase γBaseUpper
      εBoth εSparseBoth μBoth d₀Both aBoth)
    (test : ℕ)
    (activation : SteinerSelectedLayerHost.GoodActivation R.packing δ γLayerUpper βLayer test
      (SteinerCanonicalDenseEvents.Good R γMono βMono βLayer μLayer
        (3*coreWidth minimum+2) (coreWidth minimum)) A)
    (window : ¬ WindowFails id pBase γBaseUpper selected)
    (robust : ¬SteinerJointRobustBase.Failure id blocks C βBase ρ pBase selected)
    (pBase0 : 0 < pBase) (qBase0 : 0 < qBase) (qBase1 : qBase ≤ 1)
    (active : ∀ i ∈ blocks, pBase = activeProb (blockEdges id i) qBase)
    (layerAmbient baseAmbient : Finset (Sym2 (Fin N)) → Prop)
    (baseConditional : conditionalBad id blocks selected qBase (fun E => ¬baseAmbient E) ≤ θ)
    (conditionalRoom : θ+441*(2*Real.exp (-(N:ℝ))) < 1)
    (layerWidths : ∀ b : ℕ, 0 < b → μLayer*(N:ℝ) ≤ b → b ≤ N →
      ∃ s : SparseParameters (Fintype.card (Fin N)) b m minimum coreSize
          (unionRate R.packing.layers.card qLayer) εSparseLayer dLayer,
        s.μ = μLayer ∧ ∀ E, layerAmbient E → s.good E)
    (baseWidths : ∀ b : ℕ, 0 < b → μBase*(N:ℝ) ≤ b → b ≤ N →
      ∃ s : SparseParameters (Fintype.card (Fin N)) b m minimum coreSize qBase εSparseBase dBase,
        ∀ E, baseAmbient E → s.good E)
    (layerEps : 4*εLayer ≤ εSparseLayer)
    (layerDense : dLayer ≤ (SteinerDensifierRed.paperTau groups (3*βLayer) 1/2)*
      unionRate R.packing.layers.card qLayer)
    (baseEps : 4*εBase ≤ εSparseBase) (baseDense : dBase ≤ (τ/2)*qBase)
    (wantBoth coversBoth : ℕ → ℕ)
    (bothConditional : conditionalBad id blocks selected qBase (fun E =>
      ¬SteinerSparseAmbient.Good E rBoth wantBoth coversBoth μBoth εSparseBoth ηBoth
        qBase KBoth reserveBoth slackBoth aBoth) ≤ θ)
    (bothWidths : ∀ b : ℕ, 0 < b → μBoth*(N:ℝ) ≤ b → b ≤ N →
      Nonempty (WidthBudget N b m minimum qBase εSparseBoth ηBoth d₀Both dBoth
        KBoth reserveBoth slackBoth aBoth wantBoth coversBoth)) :
    ColourExtractors (R.packing.host A) m minimum coreSize largeSize
      (SteinerSelectedLayerHost.Compatible R.packing A qLayer εLayer
        (SteinerDensifierRed.paperTau groups (3*βLayer) 1) μLayer layerAmbient) := by
  have : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let D := R.packing
  have size : Fintype.card (Fin N) = N := Fintype.card_fin N
  have separate : (D.layers : Set (Fin z)).PairwiseDisjoint D.labels := by
    intro i _ j _ different
    exact R.separate different
  have layersNonempty : D.layers.Nonempty := by
    change (Finset.univ : Finset (Fin z)).Nonempty
    exact ⟨⟨0,z0⟩,Finset.mem_univ _⟩
  have majority : (z:ℝ)/2 ≤ (D.layers.card:ℝ) := by
    change (z:ℝ)/2 ≤ (R.packing.layers.card:ℝ)
    rw [R.tagCount]
    linarith only [Nat.cast_nonneg (α := ℝ) z]
  have cover (i : Fin z) (_ : i ∈ D.layers) :
      (1-η)*(Fintype.card (Fin N):ℝ) ≤
        (@Finset.biUnion _ _ (Classical.decEq (Fin N)) (D.labels i) D.blocks).card := by
    change (1-η)*(Fintype.card (Fin N):ℝ) ≤
      (@Finset.biUnion _ _ (Classical.decEq (Fin N)) (R.M i) id).card
    have same : Classical.decEq (Fin N) = instDecidableEqFin N := Subsingleton.elim _ _
    rw [size,same]
    exact R.coverage i
  have adaptive (b : ℕ) (lower : μLayer*(Fintype.card (Fin N):ℝ) ≤ b)
      (upper : b ≤ Fintype.card (Fin N)) :
      SteinerDensifierRedSampling.GoodOutcome (fun (_ : Fin z) => D.blocks) D.layers D.labels
        (SteinerLayerUniformRates.rate (Fintype.card (Fin N))) βLayer b A := by
    have good := activation.monoGood.2 b (by simpa only [size] using lower)
      (by simpa only [size] using upper)
    simpa only [size] using good
  refine ⟨?_,?_,?_⟩
  · exact SteinerLocalLayerUniverse.localUniversal (minimum := minimum) R.M selected R.inside
      (fun i => (R.layerSpec i).1) (fun i => (R.layerSpec i).2.1)
      A z0 coreRoom m0 orderRoom activation.monoGood.1
  · intro red redSub _ _ _
    refine SteinerBothColourExtraction.extract_both (d := dBoth) id blocks selected design baseSub (D.host A)
      (D.base_le A) m minimum largeSize rBoth wantBoth coversBoth C2
      (fun j hj => (uniform j (baseSub hj)).le) pBase0 qBase0 qBase1 active
      bothRequirements.gammaPositive bothRequirements.gammaHalf bothRequirements.widthNonnegative
      bothRequirements.epsilonPositive window bothRequirements.whereWindow bothRequirements.few
      bothRequirements.transferMargin bothRequirements.widen ?_ ?_ bothConditional ?_
      bothRequirements.armPositive bothRequirements.density ?_ ?_ red redSub
    · simpa only [size] using bothRequirements.thinning
    · intro G _
      exact SteinerTeamBaseEquipartition.base_partition id selected G pBase0
        bothRequirements.epsilonPositive bothRequirements.epsilonAtMostOne bothRequirements.widthNonnegative
        (by simpa only [size] using bothRequirements.room) bothRequirements.upperThreshold
        bothRequirements.width window
    · simpa only [size] using conditionalRoom
    · simpa only [size] using bothRequirements.reserveSize
    · intro b b0 lower upper
      simpa only [size] using bothWidths b b0 (by simpa only [size] using lower)
        (by simpa only [size] using upper)
  · exact SteinerDeficientCallback.extract_one D A subA blocks design baseSub uniform separate layersNonempty
      m minimum coreSize largeSize c groups tLayer ramsey tBase m0 C2 c2
      (by simpa only [size] using N2) alpha0 alpha1 rho0 (by simpa only [size] using regionFloor)
      cover coverLoss (by simpa only [size] using layerCount) majority
      (by simpa only [size] using layerRequirements) (by simpa only [size] using baseRequirements)
      _ test activation adaptive window robust pBase0 qBase1 active layerAmbient baseAmbient baseConditional
      (by simpa only [size] using conditionalRoom)
      (fun b b0 lower upper => layerWidths b b0 (by simpa only [size] using lower)
        (by simpa only [size] using upper))
      (fun b b0 lower upper => baseWidths b b0 (by simpa only [size] using lower)
        (by simpa only [size] using upper)) layerEps layerDense baseEps baseDense

end SteinerFixedHostCallbacks
