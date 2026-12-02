import notes.Erdos559.SteinerTaggedRateCalibration
import notes.Erdos559.SteinerLayerUniformRates
import notes.Erdos559.SteinerInheritanceCanonicalParameters

/-!
# Rounded tag counts for logarithmic activation

The cell activation stays fixed at log N divided by N. Rounding the
number of tags controls the ambient probability at the desired
polynomial scale and uses a sublinear number of tags.
-/

open Filter SteinerUnionRate SteinerTaggedRateCalibration
open SteinerLayerUniformRates (rate)
open SteinerMatchingRates (probability)
open scoped Topology Asymptotics

namespace SteinerTaggedRateWindow

/-- Number of tags for target ambient rate p and cell activation y,
when a cell has b independent entries. -/
noncomputable def tagCount (b : ℕ) (p y : ℝ) : ℕ :=
  ⌈(b : ℝ) * p / y⌉₊

theorem tagCount_pos {b : ℕ} (hb : 0 < b) {p y : ℝ} (p0 : 0 < p) (y0 : 0 < y) :
    0 < tagCount b p y := by
  apply Nat.ceil_pos.mpr
  have bpos : (0 : ℝ) < b := by exact_mod_cast hb
  positivity

theorem exact_activation {b : ℕ} (hb : 0 < b) (N : ℕ) :
    unionRate b (tagRate b (rate N)) = rate N :=
  ambient_eq hb (SteinerLayerUniformRates.rate_mem N).2

/-- Rounding and the union error change the target by constant factors
when the target is small and the cell rate is no larger than it. -/
theorem finite_rate_window {b : ℕ} (hb : 0 < b) {p y : ℝ}
    (y0 : 0 < y) (yp : y ≤ p) (small : p ≤ 1 / 8) :
    p / 2 ≤ unionRate (tagCount b p y) (tagRate b y) ∧
      unionRate (tagCount b p y) (tagRate b y) ≤ 4 * p := by
  let z := tagCount b p y
  let q := tagRate b y
  let target := (b : ℝ) * p / y
  let x := (z : ℝ) * q
  change p / 2 ≤ unionRate z q ∧ unionRate z q ≤ 4 * p
  have bpos : (0 : ℝ) < b := by exact_mod_cast hb
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have p0 := y0.trans_le yp
  have y1 : y < 1 := by linarith only [yp, small]
  have target0 : 0 ≤ target := by dsimp [target]; positivity
  have roundLower : target ≤ (z : ℝ) := Nat.le_ceil _
  have roundUpper : (z : ℝ) ≤ target + 1 := (Nat.ceil_lt_add_one target0).le
  have qmem : q ∈ Set.Ioo 0 1 := tagRate_mem hb y0 y1
  obtain ⟨qlo, qhi⟩ := mass_bounds hb y0 y1
  have qLower : y / (b : ℝ) ≤ q :=
    (div_le_iff₀ bpos).mpr (by simpa only [mul_comm] using qlo)
  have qUpper : q ≤ (y / (1 - y)) / (b : ℝ) :=
    (le_div_iff₀ bpos).mpr (by simpa only [mul_comm] using qhi)
  have lower : p ≤ x := by
    calc
      _ = target * (y / (b : ℝ)) := by dsimp [target]; field_simp [y0.ne', bpos.ne']
      _ ≤ _ := mul_le_mul roundLower qLower (by positivity) (Nat.cast_nonneg _)
  have upper : x ≤ 4 * p := by
    calc
      x ≤ (target + 1) * ((y / (1 - y)) / (b : ℝ)) :=
        mul_le_mul roundUpper qUpper qmem.1.le (by positivity)
      _ = (p + y / (b : ℝ)) / (1 - y) := by
        dsimp [target]
        field_simp [y0.ne', bpos.ne', (sub_pos.mpr y1).ne']
      _ ≤ _ := by
        apply (div_le_iff₀ (sub_pos.mpr y1)).mpr
        have oneHalf : (1 / 2 : ℝ) ≤ 1 - y := by linarith only [yp, small]
        have scale := mul_le_mul_of_nonneg_left oneHalf (show 0 ≤ 4 * p by positivity)
        have fraction : y / (b : ℝ) ≤ p := (div_le_self y0.le b1).trans yp
        linarith only [scale, fraction]
  obtain ⟨nonnegError, error⟩ := error_bounds z qmem.1.le qmem.2.le
  have bound : (z.choose 2 : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow z 2
  have errorSq : x - unionRate z q ≤ x ^ 2 := calc
    _ ≤ _ := error
    _ ≤ (z : ℝ) ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_right bound (sq_nonneg q)
    _ = _ := by dsimp [x]; ring
  have half : x ≤ 1 / 2 := by linarith only [upper, small]
  have square := mul_le_mul_of_nonneg_left half (p0.trans_le lower).le
  exact ⟨by nlinarith only [lower, errorSq, square],
    (sub_nonneg.mp nonnegError).trans upper⟩

private theorem rate_le_probability_eventually {δ : ℝ} (δpos : 0 < δ + 1 / 2) :
    ∀ᶠ N : ℕ in atTop, rate N ≤ probability δ N := by
  have castGrow : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have logs : ∀ᶠ N : ℕ in atTop,
      ‖Real.log (N : ℝ)‖ ≤ (1 : ℝ) * ‖(N : ℝ) ^ (δ + 1 / 2 : ℝ)‖ :=
    castGrow.eventually ((isLittleO_log_rpow_atTop δpos).bound zero_lt_one)
  filter_upwards [logs, eventually_ge_atTop (1 : ℕ)] with N hlog hN
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have Npos : (0 : ℝ) < N := zero_lt_one.trans_le N1
  have power : probability δ N * (N : ℝ) = (N : ℝ) ^ (δ + 1 / 2 : ℝ) := by
    unfold probability
    rw [show δ + 1 / 2 = (δ - 1 / 2) + 1 by ring, Real.rpow_add_one Npos.ne']
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg N1), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg Npos.le _), one_mul] at hlog
  apply (div_le_iff₀ Npos).mpr
  rw [power]
  exact hlog

private theorem probability_shift {N : ℕ} (Npos : (0 : ℝ) < N) (d₁ d₂ : ℝ) :
    probability d₁ N * (N : ℝ) ^ (d₂ - d₁ : ℝ) = probability d₂ N := by
  unfold probability
  rw [← Real.rpow_add Npos, show (d₁ - 1 / 2) + (d₂ - d₁) = d₂ - 1 / 2 by ring]

/-- With y equal to log N divided by N, the rounded full ambient rate
lies between any two fixed powers with strictly enclosing exponents. -/
theorem eventually_rate_window {b : ℕ} (hb : 0 < b) {δlo δ δhi : ℝ}
    (δlo0 : 0 < δlo) (lowerMargin : δlo < δ) (upperMargin : δ < δhi)
    (δhiHalf : δhi < 1 / 2) :
    ∀ᶠ N : ℕ in atTop,
      let y := rate N
      let z := tagCount b (probability δ N) y
      let q := tagRate b y
      probability δlo N ≤ unionRate z q ∧ unionRate z q ≤ probability δhi N := by
  have castGrow : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have growsLower : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ - δlo : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr lowerMargin)).comp castGrow
  have growsUpper : Tendsto (fun n : ℕ => (n : ℝ) ^ (δhi - δ : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr upperMargin)).comp castGrow
  have pSmall := (SteinerInheritanceCanonicalParameters.probability_tendsto_zero
    (upperMargin.trans δhiHalf)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    rate_le_probability_eventually (by linarith only [δlo0, lowerMargin] : 0 < δ + 1 / 2),
    pSmall, growsLower.eventually_ge_atTop 2, growsUpper.eventually_ge_atTop 4]
    with N hn hy hp hlo hhi
  have N1 : (1 : ℝ) < N := by exact_mod_cast hn
  have Npos := zero_lt_one.trans N1
  have y0 : 0 < rate N := div_pos (Real.log_pos N1) Npos
  have finite := finite_rate_window hb y0 hy hp.le
  have low := mul_le_mul_of_nonneg_left hlo
    (Real.rpow_nonneg Npos.le (δlo - 1 / 2 : ℝ))
  have high := mul_le_mul_of_nonneg_left hhi
    (Real.rpow_nonneg Npos.le (δ - 1 / 2 : ℝ))
  change probability δlo N * 2 ≤ probability δlo N * (N : ℝ) ^ (δ - δlo : ℝ) at low
  change probability δ N * 4 ≤ probability δ N * (N : ℝ) ^ (δhi - δ : ℝ) at high
  rw [probability_shift Npos] at low high
  exact ⟨(by linarith only [low] : probability δlo N ≤ probability δ N / 2).trans finite.1,
    finite.2.trans (by linarith only [high])⟩

theorem tagCount_ratio_zero (b : ℕ) {δ : ℝ} (δHalf : δ < 1 / 2) :
    Tendsto (fun N : ℕ => (tagCount b (probability δ N) (rate N) : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  have castGrow : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have logGrow := Real.tendsto_log_atTop.comp castGrow
  have inverse := tendsto_inv_atTop_zero.comp castGrow
  have upperLimit : Tendsto (fun N : ℕ => (b : ℝ) * probability δ N + (N : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (b : ℝ))).mul
      (SteinerInheritanceCanonicalParameters.probability_tendsto_zero δHalf)).add inverse
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ upperLimit
  filter_upwards [logGrow.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℕ)] with N hlog hn
  have N1 : (1 : ℝ) < N := by exact_mod_cast hn
  have Npos := zero_lt_one.trans N1
  have y0 : 0 < rate N := div_pos (Real.log_pos N1) Npos
  have p0 : 0 ≤ probability δ N := (SteinerMatchingRates.probability_mem δHalf N).1
  have round : (tagCount b (probability δ N) (rate N) : ℝ) ≤
      (b : ℝ) * probability δ N / rate N + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (b : ℝ) * probability δ N / rate N)).le
  calc
    _ ≤ ((b : ℝ) * probability δ N / rate N + 1) / (N : ℝ) :=
      div_le_div_of_nonneg_right round Npos.le
    _ = (b : ℝ) * probability δ N / Real.log N + (N : ℝ)⁻¹ := by
      unfold rate
      field_simp [Npos.ne', (Real.log_pos N1).ne']
    _ ≤ _ := add_le_add (div_le_self (by positivity) hlog) le_rfl

/-- The ceiling in the tag count costs only a sublinear number of tags. -/
theorem tagCount_littleO (b : ℕ) {δ : ℝ} (δHalf : δ < 1 / 2) :
    (fun N : ℕ => (tagCount b (probability δ N) (rate N) : ℝ)) =o[atTop]
      (fun N : ℕ => (N : ℝ)) := by
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr (tagCount_ratio_zero b δHalf)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN hzero
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact (N0.ne' hzero).elim

end SteinerTaggedRateWindow
