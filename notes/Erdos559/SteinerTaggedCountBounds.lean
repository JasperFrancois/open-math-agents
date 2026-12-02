import notes.Erdos559.SteinerTaggedRateWindow
import notes.Erdos559.SteinerInheritanceLocalTail

/-!
The actual rounded number of matching layers has distinct lower and upper
power bounds. The logarithm in the activation rate affects the lower bound.
-/

open Filter Topology
open SteinerTaggedRateCalibration SteinerTaggedRateWindow
open SteinerLayerUniformRates SteinerMatchingRates

namespace SteinerTaggedCountBounds

theorem tag_rate_mem (b N : ℕ) : tagRate b (rate N) ∈ Set.Icc (0:ℝ) 1 := by
  have y := rate_mem N
  have base0 : 0 ≤ 1-rate N := sub_nonneg.mpr y.2
  have base1 : 1-rate N ≤ 1 := sub_le_self _ y.1
  unfold tagRate
  exact ⟨sub_nonneg.mpr (Real.rpow_le_one base0 base1 (by positivity)),
    sub_le_self _ (Real.rpow_nonneg base0 _)⟩

theorem eventually_count_bounds {b : ℕ} (b0 : 0 < b) {δlo δ : ℝ}
    (δlo0 : 0 ≤ δlo) (gap : δlo < δ) :
    ∀ᶠ N : ℕ in atTop,
      let z := tagCount b (probability δ N) (rate N)
      (N:ℝ)^(1/2+δlo:ℝ) ≤ z ∧ (z:ℝ) ≤ ((b:ℝ)+1)*(N:ℝ)^(1/2+δ:ℝ) := by
  have casts : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logGrow := Real.tendsto_log_atTop.comp casts
  have little := casts.eventually ((isLittleO_log_rpow_atTop (sub_pos.mpr gap)).bound
    (show (0:ℝ) < 1 by norm_num))
  filter_upwards [eventually_ge_atTop (2:ℕ),logGrow.eventually_ge_atTop 1,little] with N N2 log1 small
  let z := tagCount b (probability δ N) (rate N)
  change 1 ≤ Real.log (N:ℝ) at log1
  have N0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have log0 : 0 < Real.log N := by linarith only [log1]
  have y0 : 0 < rate N := div_pos log0 N0
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast b0
  have exponent0 : (0:ℝ) ≤ 1/2+δ := by linarith only [δlo0,gap]
  have pow1 : (1:ℝ) ≤ (N:ℝ)^(1/2+δ:ℝ) := Real.one_le_rpow N1 exponent0
  have scale : (N:ℝ)*probability δ N = (N:ℝ)^(1/2+δ:ℝ) := by
    simpa [add_comm] using SteinerInheritanceLocalTail.scaled_probability (delta := δ)
      (show 0 < N by omega)
  have ratio : (b:ℝ)*probability δ N/rate N = (b:ℝ)*(N:ℝ)^(1/2+δ:ℝ)/Real.log N := by
    rw [←scale,rate]
    field_simp [N0.ne',log0.ne']
  change ‖Real.log (N:ℝ)‖ ≤ 1*‖(N:ℝ)^(δ-δlo:ℝ)‖ at small
  rw [Real.norm_of_nonneg log0.le,Real.norm_of_nonneg (Real.rpow_nonneg N0.le _),one_mul] at small
  have multiplied := mul_le_mul_of_nonneg_left small (Real.rpow_nonneg N0.le (1/2+δlo))
  have power : (N:ℝ)^(1/2+δlo:ℝ)*(N:ℝ)^(δ-δlo:ℝ) = (N:ℝ)^(1/2+δ:ℝ) := by
    rw [←Real.rpow_add N0]
    congr 1
    ring
  rw [power] at multiplied
  have bMul : (N:ℝ)^(1/2+δ:ℝ) ≤ (b:ℝ)*(N:ℝ)^(1/2+δ:ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right b1 (Real.rpow_nonneg N0.le (1/2+δ))
  have roundLo : (b:ℝ)*probability δ N/rate N ≤ (z:ℝ) := Nat.le_ceil _
  have roundHi : (z:ℝ) ≤ (b:ℝ)*probability δ N/rate N+1 :=
    (Nat.ceil_lt_add_one
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg N0.le _)) y0.le)).le
  constructor
  · rw [ratio] at roundLo
    exact ((le_div_iff₀ log0).mpr (multiplied.trans bMul)).trans roundLo
  · rw [ratio] at roundHi
    calc
      _ ≤ _ := roundHi
      _ ≤ (b:ℝ)*(N:ℝ)^(1/2+δ:ℝ)+1 :=
        add_le_add (div_le_self (by positivity) log1) le_rfl
      _ ≤ (b:ℝ)*(N:ℝ)^(1/2+δ:ℝ)+(N:ℝ)^(1/2+δ:ℝ) := add_le_add le_rfl pow1
      _ = _ := by ring

end SteinerTaggedCountBounds
