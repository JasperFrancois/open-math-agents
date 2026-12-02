import notes.Erdos559.SteinerAffineFinDesign
import notes.Erdos559.SteinerCanonicalHostPackingFromLayers
import notes.Erdos559.SteinerDeletionLayerRate
import notes.Erdos559.SteinerJointRobustBase
import notes.Erdos559.SteinerRobustWitnessSequence

/-!
# Base inputs on affine orders

At order `C^d`, the robust selector uses the deletion layer count.
The selected blocks, the deletion data, and the canonical matching
packing come from the same robust witness.
-/

open Filter Finset SimpleGraph FiniteBernoulli
open SteinerMatchingRates SteinerTaggedRateCalibration SteinerDeletionLayerRate
open scoped Classical

namespace SteinerAffineBaseInputs

abbrev BaseWitness (C d : ℕ) [Fact C.Prime] (δ γ η θ β ρ : ℝ)
    (leftBad rightBad : Finset (Sym2 (Fin (C^d))) → Prop) :=
  let p := probability δ (C^d)
  SteinerJointRobustBase.RobustWitness id (SteinerAffineFinDesign.blocks C d) C
    (layerCount C δ (C^d)) δ p (tagRate (C.choose 2) p) γ η θ β ρ leftBad rightBad

set_option maxHeartbeats 850000 in
/-- With the two ambient events fixed, choose the sequence of robust bases
and reindex its matching layers for the canonical activation. -/
theorem eventually_inputs (C : ℕ) [Fact C.Prime] {δ γ η θ β ρ : ℝ}
    (δ0 : 0 < δ) (δHalf : δ < 1/2) (γ0 : 0 < γ) (γ1 : γ ≤ 1)
    (η0 : 0 < η) (ηHalf : η ≤ 1/2) (θ0 : 0 < θ) (θ1 : θ ≤ 1)
    (hβ : β ∈ Set.Ioc (0:ℝ) 1) (ρ0 : 0 ≤ ρ) (ρCap : ρ ≤ β/16)
    (leftBad rightBad : ∀ d, Finset (Sym2 (Fin (C^d))) → Prop)
    (leftSmall : ∀ᶠ d in atTop, eventMass (⊤ : SimpleGraph (Fin (C^d))).edgeFinset
      (tagRate (C.choose 2) (probability δ (C^d))) (leftBad d) ≤ θ/8)
    (rightSmall : ∀ᶠ d in atTop, eventMass (⊤ : SimpleGraph (Fin (C^d))).edgeFinset
      (tagRate (C.choose 2) (probability δ (C^d))) (rightBad d) ≤ θ/8) :
    let W (d : ℕ) := BaseWitness C d δ γ η θ β ρ (leftBad d) (rightBad d)
    ∃ (selected : ∀ d, Finset (Finset (Fin (C^d)))) (witnesses : ∀ d, Option (W d)),
      (∀ d, ¬ Nonempty (W d) → witnesses d = none ∧ selected d = ∅) ∧
      ∀ᶠ d in atTop, ∃ w : W d, witnesses d = some w ∧ selected d = w.packing.selected ∧
        Nonempty (SteinerCanonicalHostPacking.Reindexed (selected d) C
          (layerCount C δ (C^d)) δ η) := by
  let n (d : ℕ) := C^d
  let z (d : ℕ) := layerCount C δ (n d)
  let W (d : ℕ) := BaseWitness C d δ γ η θ β ρ (leftBad d) (rightBad d)
  have prime : C.Prime := Fact.out
  have C2 := prime.two_le
  have grow : Tendsto n atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (show 1 < C by omega)
  have design (d : ℕ) := (SteinerAffineFinDesign.prime_power_design C d).1
  have uniform (d : ℕ) := (SteinerAffineFinDesign.prime_power_design C d).2
  have fits := grow.eventually (eventually_matching_fit C2 δ0 ηHalf)
  have good : ∀ᶠ d in atTop, Nonempty (W d) :=
    SteinerJointRobustBase.eventually_choose C C2 δ0 δHalf γ0 γ1 η0 θ0 θ1 hβ ρ0 ρCap
      (I := fun d => Finset (Fin (n d))) n z (fun _ => id)
      (fun d => SteinerAffineFinDesign.blocks C d) design uniform grow
      (fits.mono fun _ h => h.1) (fits.mono fun _ h => h.2)
      leftBad rightBad leftSmall rightSmall
  obtain ⟨selected,witnesses,absent,agrees⟩ :=
    SteinerRobustWitnessSequence.choose n (W := W) (fun _ w => w.packing.selected) good
  refine ⟨selected,witnesses,absent,?_⟩
  apply agrees.mono
  rintro d ⟨w,stored,same⟩
  refine ⟨w,stored,same,?_⟩
  rw [same]
  have tagged : SteinerTaggedLayerSelection.HasTaggedLayers id w.packing.selected C (z d) η := by
    refine ⟨w.k,w.packing.layers,w.packing.labels,w.tagCount,w.packing.selected_labels,w.separate,
      ?_,?_,?_⟩
    · simpa only [w.sameBlocks] using w.packing.matching
    · simpa only [w.sameBlocks] using w.packing.uniform
    · simpa only [w.sameBlocks] using w.coverage
  have baseFit : ((SteinerCut.blockGraph id w.packing.selected).edgeSet.ncard:ℝ) ≤
      (n d:ℝ)^2*probability δ (n d) := by
    simpa only [SteinerFixedHostBudget.Packing.base,w.sameBlocks,Fintype.card_fin] using w.valid.1
  have layerFit : (z d:ℝ) ≤ 2*(n d:ℝ)*probability δ (n d)/C := by
    simpa only [w.tagCount,Fintype.card_fin] using w.valid.2
  exact SteinerCanonicalHostPackingFromLayers.of_layers (SteinerAffineFinDesign.blocks C d)
    w.packing.selected w.selected_sub C2 (design d) (uniform d) tagged baseFit layerFit

end SteinerAffineBaseInputs
