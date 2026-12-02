import notes.Erdos559.SteinerCanonicalHostPacking

/-!
# Canonical packing for an arbitrary chosen layer count
-/

open Finset
open SteinerCanonicalHostPacking

namespace SteinerCanonicalHostPackingFromLayers

/-- Reindex any family of chosen matching layers over fixed base blocks. -/
theorem of_layers {N C z : ℕ} {δ η : ℝ} (blocks selected : Finset (Finset (Fin N)))
    (sub : selected ⊆ blocks) (C2 : 2 ≤ C) (design : SteinerCut.PairDesign id blocks)
    (uniform : ∀ a ∈ blocks, a.card = C)
    (chosen : SteinerTaggedLayerSelection.HasTaggedLayers id selected C z η)
    (baseFit : ((SteinerCut.blockGraph id selected).edgeSet.ncard : ℝ) ≤
      (N : ℝ)^2 * SteinerMatchingRates.probability δ N)
    (layerFit : (z : ℝ) ≤ 2 * (N : ℝ) * SteinerMatchingRates.probability δ N / C) :
    Nonempty (Reindexed selected C z δ η) := by
  obtain ⟨M, hi, separate, coverage, layerSpec⟩ :=
    SteinerCanonicalMatchingLayers.reindex id blocks selected C2 design sub uniform chosen
  have inside : ∀ i, M i ⊆ selected := by simpa only [Finset.image_id] using hi
  let P := SteinerCanonicalLayerMonoEvent.packing M selected inside
    (fun i => (layerSpec i).1) (fun i => (layerSpec i).2.1)
  have valid : P.Valid δ := by
    unfold SteinerFixedHostBudget.Packing.Valid
    simpa [P, SteinerFixedHostBudget.Packing.base, SteinerCanonicalLayerMonoEvent.packing] using
      And.intro baseFit layerFit
  exact ⟨⟨M, inside, separate, coverage, layerSpec, valid⟩⟩

end SteinerCanonicalHostPackingFromLayers
