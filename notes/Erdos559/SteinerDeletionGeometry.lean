import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The deletion density floor is chosen from the clique size and the region
fraction. That choice precedes the deletion regularity tolerance and
partition size, and the block size is chosen later still.
-/

namespace SteinerDeletionGeometry

theorem choose_robust_constants {α : ℝ} (α0 : 0 < α) (α1 : α ≤ 1) :
    ∃ β ρ : ℝ, 0 < β ∧ β ≤ 1 ∧ β ≤ α/3072 ∧ 0 < ρ ∧ ρ ≤ β/16 := by
  refine ⟨α/3072,α/(3072*32),by positivity,by linarith only [α1],le_rfl,by positivity,?_⟩
  linarith only [α0]

theorem choose_density (c : ℕ) {α : ℝ} (α0 : 0 < α) :
    ∃ (ramsey t : ℕ) (τ : ℝ), 2 ≤ ramsey ∧ (2*c+21).choose (2*c) ≤ ramsey ∧
      0 < t ∧ 4*ramsey+4 ≤ t ∧ 0 < τ ∧
      τ*((10^ramsey*(2*c-1):ℕ):ℝ) ≤ α*(1/24)/(32*400^2) := by
  let ramsey := max 2 ((2*c+21).choose (2*c))
  let t := 4*ramsey+4
  let D : ℝ := ((10^ramsey*(2*c-1):ℕ):ℝ)
  let a := α*(1/24)/(32*400^2)
  have D0 : 0 ≤ D := by positivity
  have a0 : 0 < a := by positivity
  let τ := a/(D+1)
  have τ0 : 0 < τ := by positivity
  have sum : τ*(D+1) = a := div_mul_cancel₀ _ (by positivity)
  have density : τ*D ≤ a := by nlinarith only [sum,τ0]
  exact ⟨ramsey,t,τ,le_max_left _ _,le_max_right _ _,by dsimp [t]; omega,
    le_rfl,τ0,density⟩

theorem choose_tolerance (ramsey : ℕ) {τ epsSparse : ℝ}
    (τ0 : 0 < τ) (sparse0 : 0 < epsSparse) :
    ∃ eps : ℝ, 0 < eps ∧ eps ≤ 1 ∧ 2*eps ≤ τ ∧ 4*eps ≤ epsSparse ∧
      ((2^(ramsey+1)*ramsey.choose 2:ℕ):ℝ)*eps ≤ 1 := by
  let D : ℝ := ((2^(ramsey+1)*ramsey.choose 2:ℕ):ℝ)
  have D0 : 0 ≤ D := by positivity
  let eps := min 1 (min (τ/2) (min (epsSparse/4) (1/(D+1))))
  have e0 : 0 < eps := lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  have e1 : eps ≤ 1 := min_le_left _ _
  have small : eps ≤ _ := min_le_right _ _
  have density : eps ≤ τ/2 := small.trans (min_le_left _ _)
  have tiny : eps ≤ _ := small.trans (min_le_right _ _)
  have sparse : eps ≤ epsSparse/4 := tiny.trans (min_le_left _ _)
  have irregular : eps ≤ 1/(D+1) := tiny.trans (min_le_right _ _)
  have product := (le_div_iff₀ (by positivity : 0 < D+1)).mp irregular
  exact ⟨eps,e0,e1,by linarith only [density],by linarith only [sparse],
    by nlinarith only [e0,product]⟩

end SteinerDeletionGeometry
