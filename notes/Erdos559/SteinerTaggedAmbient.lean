import notes.Erdos559.SteinerSparseAmbientRates
import notes.Erdos559.SteinerTaggedRateWindow

/-!
The four sparse ambient events hold at the rate produced by the actual
tagged layer construction with exact cell activation log N / N.
-/

open Filter Finset SimpleGraph FiniteBernoulli
open scoped Classical
open SteinerMatchingRates SteinerInheritanceCanonicalParameters SteinerInheritanceIntegerParameters
open SteinerTaggedRateCalibration SteinerTaggedRateWindow SteinerLayerUniformRates SteinerUnionRate

namespace SteinerTaggedAmbient

theorem exists_tolerance {δlo δ δhi κ ξ η : ℝ}
    (δlo0 : 0 < δlo) (lowerMargin : δlo < δ) (upperMargin : δ < δhi)
    (δhiHalf : δhi < 1/2) (κ0 : 0 < κ) (ξ0 : 0 < ξ) (η0 : 0 < η) (η1 : η ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {b : ℕ}, 0 < b → ∀ {γ a K α slack : ℝ},
      0 < γ → 0 < a → 0 ≤ α → 6*(Real.log 4+1) ≤ K*α → 0 < slack → slack ≤ 1 →
      ∀ᶠ N : ℕ in atTop,
        let y := rate N
        let z := tagCount b (probability δ N) y
        let p := unionRate z (tagRate b y)
        eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset p
          (fun D => ¬SteinerSparseAmbient.Good D (trialSize N p)
            (fun M => candidates κ M p) (cellSize ξ) γ ε η p K α slack a) ≤
          SteinerSparseAmbientRates.error N := by
  obtain ⟨ε,ε0,certified⟩ := SteinerSparseAmbientRates.exists_tolerance_on_window
    δlo0 δhiHalf κ0 ξ0 η0 η1
  refine ⟨ε,ε0,?_⟩
  intro b b0 γ a K α slack γ0 a0 α0 budget slack0 slack1
  have window := eventually_rate_window b0 δlo0 lowerMargin upperMargin δhiHalf
  filter_upwards [certified γ0 a0 α0 budget slack0 slack1,window] with N estimate good
  exact estimate _ good.1 good.2

end SteinerTaggedAmbient
