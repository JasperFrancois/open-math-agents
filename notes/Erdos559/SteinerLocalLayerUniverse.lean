import notes.Erdos559.SteinerCanonicalLayerMonoEvent
import notes.Erdos559.SteinerHostColourAssembly

/-!
# Local monochromatic universality for the fixed host

A single good matching layer suffices for the local colour dichotomy.
-/

open Finset SimpleGraph
open SteinerUniversalColourCases

namespace SteinerLocalLayerUniverse

private theorem colour_mono {V : Type*} {G H : SimpleGraph V} (sub : G ≤ H)
    (red : SimpleGraph V) (S : Finset V) (colour : Bool) :
    colourGraph G red S colour ≤ colourGraph H red S colour := by
  cases colour <;> intro x y e <;> exact ⟨⟨e.1.1, e.1.2.1, sub e.1.2.2⟩, e.2⟩

/-- The local universality field of the host colour extractors. -/
theorem localUniversal {N z C m minimum coreSize : ℕ}
    (M : Fin z → Finset (Finset (Fin N))) (selected : Finset (Finset (Fin N)))
    (inside : ∀ i, M i ⊆ selected)
    (matching : ∀ i, (M i : Set (Finset (Fin N))).PairwiseDisjoint id)
    (size : ∀ i, ∀ a ∈ M i, a.card = C)
    (A : Finset (SteinerLayerDegrees.Tag z (Finset (Fin N)))) (hz : 0 < z)
    {γ β : ℝ} (coreRoom : γ * (N : ℝ) ≤ coreSize) (hm : 0 < m)
    (orderRoom : (m : ℝ) ≤ β * N)
    (good : SteinerCanonicalLayerMonoEvent.Good M γ β
      (3 * SteinerHostColourAssembly.coreWidth minimum + 2)
      (SteinerHostColourAssembly.coreWidth minimum) A) :
    let H := (SteinerCanonicalLayerMonoEvent.packing M selected inside matching size).host A
    ∀ red : SimpleGraph (Fin N), red ≤ H → ∀ S : Finset (Fin N), coreSize ≤ S.card →
      SteinerMonochromaticTree.Universal (colourGraph H red S false)
        m (3 * SteinerHostColourAssembly.coreWidth minimum + 2)
          (SteinerHostColourAssembly.coreWidth minimum) ∨
      SteinerMonochromaticTree.Universal (colourGraph H red S true)
        m (3 * SteinerHostColourAssembly.coreWidth minimum + 2)
          (SteinerHostColourAssembly.coreWidth minimum) := by
  let i : Fin z := ⟨0, hz⟩
  intro H red _ S hS
  have room : γ * (N : ℝ) ≤ S.card := coreRoom.trans (Nat.cast_le.mpr hS)
  have sub : SteinerSampledCliqueMono.layer M A i ≤ H :=
    SteinerCanonicalLayerMonoEvent.layer_le_host M selected inside matching size A i
  rcases good i S room red m hm orderRoom with blue | redUniverse
  · exact Or.inl (universal_mono (colour_mono sub red S false) blue)
  · exact Or.inr (universal_mono (colour_mono sub red S true) redUniverse)

end SteinerLocalLayerUniverse
