import notes.Erdos559.SteinerMatchingLayerMono

/-!
# Colour cases for the monochromatic reserve

Either both colours contain the required tree universes in every
sufficiently large set, or one large set misses one colour. In the
latter case the universality dichotomy forces the opposite colour in
every sufficiently large subset of that set.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerUniversalColourCases

variable {V : Type*}

/-- The two colour graphs inside a prescribed vertex set. -/
def colourGraph (H R : SimpleGraph V) (S : Finset V) : Bool → SimpleGraph V
  | false => SteinerMatchingLayerMono.restrictTo H S \ R
  | true => SteinerMatchingLayerMono.restrictTo H S ⊓ R

theorem colourGraph_mono (H R : SimpleGraph V) {S T : Finset V} (sub : S ⊆ T)
    (colour : Bool) : colourGraph H R S colour ≤ colourGraph H R T colour := by
  cases colour <;> intro x y e <;> exact ⟨⟨sub e.1.1,sub e.1.2.1,e.1.2.2⟩,e.2⟩

theorem universal_mono {G H : SimpleGraph V} (sub : G ≤ H) {m D k : ℕ}
    (univ : SteinerMonochromaticTree.Universal G m D k) :
    SteinerMonochromaticTree.Universal H m D k := by
  intro A _ T tree order degree
  exact (univ A T tree order degree).mono_right sub

/-- Dispatch to the appropriate cell extraction argument. The local
universality premise is the matching-layer dichotomy, and the two
callbacks may then use different graphs or sampling constructions. -/
theorem dispatch (H R : SimpleGraph V) (m D k coreSize largeSize : ℕ) {goal : Prop}
    (localUniversal : ∀ S : Finset V, coreSize ≤ S.card →
      SteinerMonochromaticTree.Universal (colourGraph H R S false) m D k ∨
      SteinerMonochromaticTree.Universal (colourGraph H R S true) m D k)
    (bothColours : (∀ S : Finset V, largeSize ≤ S.card → ∀ colour,
      SteinerMonochromaticTree.Universal (colourGraph H R S colour) m D k) → goal)
    (oneColour : ∀ S : Finset V, largeSize ≤ S.card → ∀ colour,
      ¬ SteinerMonochromaticTree.Universal (colourGraph H R S colour) m D k →
      (∀ U ⊆ S, coreSize ≤ U.card →
        SteinerMonochromaticTree.Universal (colourGraph H R U (!colour)) m D k) → goal) :
    goal := by
  by_cases failure : ∃ S : Finset V, largeSize ≤ S.card ∧ ∃ colour,
      ¬SteinerMonochromaticTree.Universal (colourGraph H R S colour) m D k
  · obtain ⟨S,large,colour,absent⟩ := failure
    apply oneColour S large colour absent
    intro U inside enough
    have missing : ¬SteinerMonochromaticTree.Universal (colourGraph H R U colour) m D k :=
      fun existsU => absent (universal_mono (colourGraph_mono H R inside colour) existsU)
    cases colour with
    | false => exact (localUniversal U enough).resolve_left missing
    | true => exact (localUniversal U enough).resolve_right missing
  · apply bothColours
    intro S large colour
    by_contra absent
    exact failure ⟨S,large,colour,absent⟩

end SteinerUniversalColourCases

