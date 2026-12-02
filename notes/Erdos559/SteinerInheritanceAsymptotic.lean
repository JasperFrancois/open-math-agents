import notes.Erdos559.SteinerInheritanceFailureBudget
import notes.Erdos559.SteinerMatchingRates

/-!
# Parameter absorption for the inheritance failure bound

The cut term needs a fixed lower bound on the expected degree Np.
The pair term needs a fixed exponential decay rate, after the sample
size and the number of disjoint witnesses are both bounded below.
-/

open Filter
open SteinerMatchingRates (probability)
open scoped Topology

namespace SteinerInheritanceAsymptotic

/-- The decay rate that pays for all cuts, the edge budget, and the final
factor exp(−N) in the pair contribution. -/
noncomputable def pairRate (κ ξ : ℝ) : ℝ :=
  (3 * Real.log 2 + Real.log 4 + 1) / (ξ * κ)

/-- Finite hypotheses sufficient for the two exponential budgets and the
pair intensity. The extra unit of decay pays for the factor N². -/
theorem rooms {N budget m : ℕ} {p γ κ ξ q ρ L : ℝ}
    (Npos : 0 < (N : ℝ)) (γpos : 0 < γ) (κpos : 0 < κ) (ξpos : 0 < ξ)
    (degree : 1 ≤ (N : ℝ) * p)
    (cutDegree : 6 * (Real.log 4 + 1) / γ ^ 2 ≤ (N : ℝ) * p)
    (logDegree : 2 * Real.log N ≤ κ * ((N : ℝ) * p))
    (qLower : κ * ((N : ℝ) * p) ≤ q)
    (mLower : ξ * (N : ℝ) - 1 ≤ (m : ℝ))
    (budgetUpper : (budget : ℝ) ≤ 3 * (N : ℝ) ^ 2 * p)
    (decayRate : pairRate κ ξ + 1 ≤ L)
    (decay : ρ ≤ Real.exp (-L * q)) :
    (N : ℝ) * Real.log 4 + N ≤ p * (γ * (N : ℝ)) ^ 2 / 6 ∧
    (N : ℝ) * Real.log 4 + (budget : ℝ) * Real.log 2 + N ≤
      ((m + 1 : ℕ) : ℝ) * (pairRate κ ξ * q) ∧
    (N : ℝ) ^ 2 * ρ ≤ Real.exp (-pairRate κ ξ * q) := by
  let c : ℝ := Real.log 4 + 1
  let d : ℝ := 3 * Real.log 2 + c
  let b := pairRate κ ξ
  have twoLog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have fourLog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have cpos : 0 < c := by dsimp [c]; linarith
  have bpos : 0 < b := by
    change 0 < (3 * Real.log 2 + Real.log 4 + 1) / (ξ * κ)
    exact div_pos (by linarith) (mul_pos ξpos κpos)
  have coeff : ξ * κ * b = d := by
    change ξ * κ * ((3 * Real.log 2 + Real.log 4 + 1) / (ξ * κ)) = _
    dsimp [d, c]
    field_simp
    ring
  have qnonneg : 0 ≤ q := (mul_nonneg κpos.le (zero_le_one.trans degree)).trans qLower
  have mSuccessor : ξ * (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith only [mLower]
  refine ⟨?_, ?_, ?_⟩
  · have C := (div_le_iff₀ (sq_pos_of_pos γpos)).mp cutDegree
    have scaled := mul_le_mul_of_nonneg_left C Npos.le
    nlinarith only [scaled]
  · have vertexBudget : (N : ℝ) ≤ (N : ℝ) * ((N : ℝ) * p) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left degree Npos.le
    calc
      _ = c * N + (budget : ℝ) * Real.log 2 := by dsimp [c]; ring
      _ ≤ c * ((N : ℝ) * ((N : ℝ) * p)) + (3 * (N : ℝ) ^ 2 * p) * Real.log 2 :=
        add_le_add (mul_le_mul_of_nonneg_left vertexBudget cpos.le)
          (mul_le_mul_of_nonneg_right budgetUpper twoLog)
      _ = d * (N : ℝ) * ((N : ℝ) * p) := by dsimp [d]; ring
      _ = (ξ * (N : ℝ)) * (b * (κ * ((N : ℝ) * p))) := by
        rw [← coeff]
        ring
      _ ≤ _ := mul_le_mul mSuccessor
        (mul_le_mul_of_nonneg_left qLower bpos.le)
        (mul_nonneg bpos.le (mul_nonneg κpos.le (zero_le_one.trans degree))) (by positivity)
  · apply SteinerInheritanceFailureBudget.pair_intensity Npos decay
    change 2 * Real.log N + b * q ≤ L * q
    calc
      _ ≤ q + b * q := add_le_add (logDegree.trans qLower) le_rfl
      _ = (b + 1) * q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right decayRate qnonneg

private theorem rate_thresholds {δ κ γ : ℝ}
    (hδ : 0 < δ + 1 / 2) (κpos : 0 < κ) :
    ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) ∧ 1 ≤ (N : ℝ) * probability δ N ∧
      6 * (Real.log 4 + 1) / γ ^ 2 ≤ (N : ℝ) * probability δ N ∧
      2 * Real.log N ≤ κ * ((N : ℝ) * probability δ N) := by
  have castGrow : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have powerGrow : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ + 1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp castGrow
  have logs : ∀ᶠ N : ℕ in atTop,
      ‖Real.log (N : ℝ)‖ ≤ (κ / 2) * ‖(N : ℝ) ^ (δ + 1 / 2 : ℝ)‖ :=
    castGrow.eventually ((isLittleO_log_rpow_atTop hδ).bound (by positivity))
  filter_upwards [eventually_ge_atTop (1 : ℕ), powerGrow.eventually_ge_atTop 1,
    powerGrow.eventually_ge_atTop (6 * (Real.log 4 + 1) / γ ^ 2), logs]
    with N hn degree cutDegree logDegree
  have Npos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have power_eq : (N : ℝ) ^ (δ + 1 / 2 : ℝ) = (N : ℝ) * probability δ N := by
    unfold probability
    rw [show δ + 1 / 2 = (δ - 1 / 2) + 1 by ring, Real.rpow_add_one Npos.ne', mul_comm]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg N1), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg Npos.le _), power_eq] at logDegree
  rw [power_eq] at degree cutDegree
  exact ⟨Npos, degree, cutDegree, by linarith only [logDegree]⟩

/-- Along natural vertex counts the finite conditions eventually hold,
uniformly in every budget and witness count with the stated bounds. -/
theorem eventually_rooms {δ γ κ ξ L : ℝ} (hδ : 0 < δ + 1 / 2)
    (γpos : 0 < γ) (κpos : 0 < κ) (ξpos : 0 < ξ)
    (decayRate : pairRate κ ξ + 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∀ {budget m : ℕ} {q ρ : ℝ},
      κ * ((N : ℝ) * probability δ N) ≤ q →
      ξ * (N : ℝ) - 1 ≤ (m : ℝ) →
      (budget : ℝ) ≤ 3 * (N : ℝ) ^ 2 * probability δ N →
      ρ ≤ Real.exp (-L * q) →
      (N : ℝ) * Real.log 4 + N ≤ probability δ N * (γ * (N : ℝ)) ^ 2 / 6 ∧
      (N : ℝ) * Real.log 4 + (budget : ℝ) * Real.log 2 + N ≤
        ((m + 1 : ℕ) : ℝ) * (pairRate κ ξ * q) ∧
      (N : ℝ) ^ 2 * ρ ≤ Real.exp (-pairRate κ ξ * q) := by
  filter_upwards [rate_thresholds (γ := γ) hδ κpos] with N rates
  intro budget m q ρ hq hm hb hρ
  exact rooms rates.1 γpos κpos ξpos rates.2.1 rates.2.2.1 rates.2.2.2
    hq hm hb decayRate hρ

/-- The scalar inheritance bound is eventually at most 2 exp(−N) for all
parameters satisfying the prescribed estimates. -/
theorem eventually_total_failure {δ γ κ ξ L : ℝ} (hδ : 0 < δ + 1 / 2)
    (γpos : 0 < γ) (κpos : 0 < κ) (ξpos : 0 < ξ)
    (decayRate : pairRate κ ξ + 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∀ {budget m : ℕ} {q ρ : ℝ},
      0 ≤ ρ →
      κ * ((N : ℝ) * probability δ N) ≤ q →
      ξ * (N : ℝ) - 1 ≤ (m : ℝ) →
      (budget : ℝ) ≤ 3 * (N : ℝ) ^ 2 * probability δ N →
      ρ ≤ Real.exp (-L * q) →
      (4 : ℝ) ^ N * (Real.exp (-(probability δ N * (γ * (N : ℝ)) ^ 2) / 6) +
        (2 : ℝ) ^ budget * (((N : ℝ) ^ 2) * ρ) ^ (m + 1)) ≤ 2 * Real.exp (-(N : ℝ)) := by
  filter_upwards [eventually_rooms hδ γpos κpos ξpos decayRate] with N estimates
  intro budget m q ρ ρ0 hq hm hb hρ
  obtain ⟨cutroom, pairroom, small⟩ := estimates hq hm hb hρ
  exact SteinerInheritanceFailureBudget.total_failure ρ0 small cutroom pairroom

end SteinerInheritanceAsymptotic
