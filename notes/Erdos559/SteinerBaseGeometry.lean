import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Choose the first regularity tolerance and a whole-host width before
choosing the common host cut threshold. The positive region fraction
then remains available for the other two regularity partitions.
-/

namespace SteinerBaseGeometry

theorem choose (cellBase : ℝ → ℕ) (r : ℕ) {epsSparse : ℝ}
    (sparse0 : 0 < epsSparse) (base0 : ∀ e : ℝ, 0 < e → 0 < cellBase e) :
    ∃ eps μ α γCap : ℝ,
      0 < eps ∧ eps ≤ 1 ∧ 0 < μ ∧ 8*μ*(cellBase eps:ℝ) ≤ 1 ∧
      0 < α ∧ α ≤ 1 ∧ α < (3/8:ℝ)*μ ∧ eps*(r.choose 2:ℝ) < 2 ∧
      0 < γCap ∧ ∀ γ : ℝ, γ ≤ γCap →
        γ ≤ 1/2 ∧ γ ≤ eps*μ ∧ γ ≤ 1/(2*(cellBase eps:ℝ)) ∧
        2*(eps+2*γ) ≤ 1/4 ∧ 4*(eps+2*γ) ≤ epsSparse := by
  let pairs : ℝ := r.choose 2
  have pairs0 : 0 ≤ pairs := by positivity
  let eps := min (epsSparse/16) (min (1/32) (1/(pairs+1)))
  have eps0 : 0 < eps := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have epsSparseBound : eps ≤ epsSparse/16 := min_le_left _ _
  have epsSmall : eps ≤ 1/32 := (min_le_right _ _).trans (min_le_left _ _)
  have epsPairs : eps ≤ 1/(pairs+1) := (min_le_right _ _).trans (min_le_right _ _)
  have pairBound : eps*pairs < 2 := by
    have product := (le_div_iff₀ (by positivity : 0 < pairs+1)).mp epsPairs
    nlinarith only [product,eps0]
  let B : ℝ := cellBase eps
  have B0 : 0 < B := by
    change (0:ℝ) < (cellBase eps:ℝ)
    exact_mod_cast base0 eps eps0
  let μ := 1/(8*(B+1))
  have μ0 : 0 < μ := by positivity
  have den : 0 < 8*(B+1) := by positivity
  have μ1 : μ ≤ 1 := (div_le_iff₀ den).mpr (by nlinarith only [B0])
  have width : 8*μ*B ≤ 1 := by
    have equality : μ*(8*(B+1)) = 1 := div_mul_cancel₀ _ den.ne'
    nlinarith only [equality,μ0]
  let α := μ/8
  let γCap := min (1/2) (min (eps*μ) (min (1/(2*B)) eps))
  have γCap0 : 0 < γCap := by dsimp [γCap]; positivity
  have γCapHalf : γCap ≤ 1/2 := min_le_left _ _
  have γCapWidth : γCap ≤ eps*μ := (min_le_right _ _).trans (min_le_left _ _)
  have γCapCells : γCap ≤ 1/(2*B) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have γCapEps : γCap ≤ eps :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨eps,μ,α,γCap,eps0,by linarith only [epsSmall],μ0,width,
    by dsimp [α]; positivity,by dsimp [α]; linarith only [μ1],
    by dsimp [α]; linarith only [μ0],pairBound,γCap0,?_⟩
  intro γ bound
  have γeps := bound.trans γCapEps
  exact ⟨bound.trans γCapHalf,bound.trans γCapWidth,bound.trans γCapCells,
    by linarith only [γeps,epsSmall],by linarith only [γeps,epsSparseBound,eps0]⟩

end SteinerBaseGeometry
