import notes.Erdos559.SteinerPreparedCellNumeric
import notes.Erdos559.SteinerSparseAmbientRates
import notes.Erdos559.SteinerAmbientAccuracy

/-!
# Sparse parameters chosen before the host widths

The bounds for `finite_slices` and `finite_regular_parameters` can be
imposed when choosing the ambient inheritance tolerance. Each branch can
make this choice with its own relative density and tolerance cap.
-/

open Filter Finset SimpleGraph FiniteBernoulli
open SteinerMatchingRates SteinerPreparedCellNumeric
open SteinerInheritanceCanonicalParameters SteinerInheritanceIntegerParameters
open scoped Classical

namespace SteinerEarlySparseParameters

set_option maxHeartbeats 850000 in
/-- The candidate coefficient, inherited accuracy and regularity tolerance
depend on the relative density and the ambient rate window. The cell width,
reserve and arm parameters may be chosen afterwards. -/
theorem exists_on_window (l : ℕ) {θ ξ cap δlo δhi : ℝ}
    (θ0 : 0 < θ) (ξ0 : 0 < ξ) (cap0 : 0 < cap)
    (δlo0 : 0 < δlo) (δhiHalf : δhi < 1/2) :
    ∃ κ η ε : ℝ, 0 < κ ∧ κ ≤ θ/128 ∧
      0 < η ∧ η ≤ 1 ∧ η ≤ (sliceProportion l/2)/16 ∧
      η ≤ θ*(sliceProportion l/2)/64 ∧
      0 < ε ∧ ε ≤ θ/32 ∧ ε ≤ 1/160 ∧ ε ≤ cap ∧
      ∀ {γ a K α slack : ℝ}, 0 < γ → 0 < a → 0 ≤ α →
        6*(Real.log 4+1) ≤ K*α → 0 < slack → slack ≤ 1 →
        ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, probability δlo N ≤ p → p ≤ probability δhi N →
          eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset p
            (fun D => ¬SteinerSparseAmbient.Good D (trialSize N p)
              (fun M => candidates κ M p) (cellSize ξ) γ ε η p K α slack a) ≤
            SteinerSparseAmbientRates.error N := by
  let κ := θ/128
  let s := sliceProportion l/2
  let η := min 1 (min (s/16) (θ*s/64))
  have κ0 : 0 < κ := by dsimp [κ]; positivity
  have η0 : 0 < η := by dsimp [η,s,sliceProportion]; positivity
  have η1 : η ≤ 1 := min_le_left _ _
  have ηCap : η ≤ min (s/16) (θ*s/64) := min_le_right _ _
  obtain ⟨raw,raw0,ambient⟩ := SteinerSparseAmbientRates.exists_tolerance_on_window
    δlo0 δhiHalf κ0 ξ0 η0 η1
  let localCap := min cap (min (θ/32) (1/160))
  let ε := min raw localCap
  have localCap0 : 0 < localCap := by dsimp [localCap]; positivity
  have εCap : ε ≤ localCap := min_le_right _ _
  have εWidth : ε ≤ min (θ/32) (1/160) := εCap.trans (min_le_right _ _)
  refine ⟨κ,η,ε,κ0,le_rfl,η0,η1,ηCap.trans (min_le_left _ _),ηCap.trans (min_le_right _ _),
    lt_min raw0 localCap0,εWidth.trans (min_le_left _ _),εWidth.trans (min_le_right _ _),
    εCap.trans (min_le_left _ _),?_⟩
  intro γ a K α slack γ0 a0 α0 reserve slack0 slack1
  filter_upwards [ambient γ0 a0 α0 reserve slack0 slack1,eventually_ge_atTop (1:ℕ)]
    with N tail N1
  intro p lo hi
  have N1R : (1:ℝ) ≤ N := by exact_mod_cast N1
  have p0 : 0 ≤ p := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans lo
  have p1 : p ≤ 1 := hi.trans (Real.rpow_le_one_of_one_le_of_nonpos N1R
    (sub_nonpos.mpr δhiHalf.le))
  have capMass := SteinerAmbientAccuracy.failure_le
    (⊤ : SimpleGraph (Fin N)).edgeFinset p0 p1 (show ε ≤ raw from min_le_left _ _)
    (r := trialSize N p) (want := fun M => candidates κ M p) (covers := cellSize ξ)
    (γ := γ) (η := η) (K := K) (α := α) (slack := slack) (a := a)
  have decEq : (fun x y : Fin N => Classical.propDecidable (x = y)) = instDecidableEqFin N :=
    Subsingleton.elim _ _
  try rw [decEq] at capMass
  exact capMass.trans (tail p lo hi)

end SteinerEarlySparseParameters
