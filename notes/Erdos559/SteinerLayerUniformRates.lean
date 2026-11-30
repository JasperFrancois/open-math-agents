import notes.Erdos559.SteinerUnionRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Rates for upper-uniformity across multiple sparse layers

In the layer construction of Draganić and Petrova, *Size-Ramsey numbers of
graphs with maximum degree three*, Lemma 5.19
(https://arxiv.org/abs/2207.05048), each layer has rate `log(n)/n`. The tail
bound on a sum of exposures controls the union at parameter `1+γ` once the
relative loss from repeated edges fits the remaining slack.

The finite comparison `absorb_overlap` includes zero layers and zero edge
probability. The filter theorem `along` supplies the probability range,
a vanishing sum of rates, the logarithmic threshold, and the eventual
comparison to the exact union probability for varying layer counts.
-/

open Filter Real SteinerUnionRate
open scoped Topology

namespace SteinerLayerUniformRates

noncomputable def rate (n : ℕ) : ℝ := Real.log (n:ℝ)/n

theorem absorb_overlap (z : ℕ) {p γ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 < γ)
    (small : 2*(1+γ)*((z:ℝ)*p) ≤ γ) :
    (1+γ/2)*((z:ℝ)*p) ≤ (1+γ)*unionRate z p := by
  let x := (z:ℝ)*p
  have xpos : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hp
  have choose : (z.choose 2:ℝ) ≤ (z:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow z 2
  have err : x-unionRate z p ≤ x^2 := calc
    _ ≤ _ := (error_bounds z hp hp1).2
    _ ≤ (z:ℝ)^2*p^2 := mul_le_mul_of_nonneg_right choose (sq_nonneg p)
    _ = _ := by dsimp [x]; ring
  change (1+γ/2)*x ≤ (1+γ)*unionRate z p
  change 2*(1+γ)*x ≤ γ at small
  have weighted := mul_le_mul_of_nonneg_left err (by linarith : 0 ≤ 1+γ)
  have margin := mul_le_mul_of_nonneg_right small xpos
  nlinarith only [weighted, margin]

theorem rate_mem (n : ℕ) : rate n ∈ Set.Icc (0:ℝ) 1 := by
  by_cases zero : n = 0
  · simp [zero, rate]
  · have one : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
    have pos : (0:ℝ) < n := by linarith
    refine ⟨div_nonneg (Real.log_nonneg one) pos.le, (div_le_one pos).mpr ?_⟩
    linarith [Real.log_le_sub_one_of_pos pos]

/-- The extra logarithm is absorbed by the positive power `1/2−δ`. -/
theorem sum_rate_tendsto_zero {S : Type*} {l : Filter S} (n z : S → ℕ)
    (grow : Tendsto n l atTop) {K δ : ℝ} (hK : 0 ≤ K) (hδ : δ < 1/2)
    (size : ∀ᶠ j in l, (z j:ℝ) ≤ K * (n j:ℝ)^(1/2+δ:ℝ)) :
    Tendsto (fun j => (z j:ℝ)*rate (n j)) l (𝓝 0) := by
  have nreal : Tendsto (fun j => (n j:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp grow
  have pos : 0 < 1/2-δ := sub_pos.mpr hδ
  have slow : Tendsto (fun j => Real.log (n j:ℝ)/(n j:ℝ)^(1/2-δ:ℝ)) l (𝓝 0) :=
    (isLittleO_log_rpow_atTop pos).tendsto_div_nhds_zero.comp nreal
  have fade : Tendsto (fun j => K*(Real.log (n j:ℝ)/(n j:ℝ)^(1/2-δ:ℝ))) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=K)).mul slow
  apply squeeze_zero' (Eventually.of_forall fun j => mul_nonneg (Nat.cast_nonneg _) (rate_mem (n j)).1) _ fade
  filter_upwards [size,grow.eventually_ge_atTop 1] with j hz hn
  have np : 0 < (n j:ℝ) := by exact_mod_cast hn
  have powers : (n j:ℝ)^(1/2+δ:ℝ)/(n j:ℝ) = 1/(n j:ℝ)^(1/2-δ:ℝ) := by
    apply (div_eq_div_iff np.ne' (Real.rpow_pos_of_pos np _).ne').mpr
    rw [←Real.rpow_add np, show (1/2+δ:ℝ)+(1/2-δ)=1 by ring, Real.rpow_one, one_mul]
  calc
    _ ≤ (K*(n j:ℝ)^(1/2+δ:ℝ))*rate (n j) := mul_le_mul hz le_rfl (rate_mem (n j)).1
      (mul_nonneg hK (Real.rpow_nonneg np.le _))
    _ = K*(Real.log (n j:ℝ)*((n j:ℝ)^(1/2+δ:ℝ)/(n j:ℝ))) := by unfold rate; ring
    _ = _ := by rw [powers]; ring

/-- All layer-rate inputs along an arbitrary growing sequence of ground sizes. -/
theorem along {S : Type*} {l : Filter S} (n z : S → ℕ) (grow : Tendsto n l atTop)
    {K δ γ : ℝ} (hK : 0 ≤ K) (hδ : δ < 1/2) (hγ : 0 < γ) (C : ℕ)
    (size : ∀ᶠ j in l, (z j:ℝ) ≤ K*(n j:ℝ)^(1/2+δ:ℝ)) :
    (∀ j, rate (n j) ∈ Set.Icc (0:ℝ) 1) ∧
    Tendsto (fun j => (z j:ℝ)*rate (n j)) l (𝓝 0) ∧
    ∀ᶠ j in l, 24*(C:ℝ)^2*(Real.log 4+1)/γ^4 ≤ rate (n j)*(n j:ℝ) ∧
      (1+γ/2)*((z j:ℝ)*rate (n j)) ≤ (1+γ)*unionRate (z j) (rate (n j)) := by
  have sumSmall := sum_rate_tendsto_zero n z grow hK hδ size
  refine ⟨fun j => rate_mem (n j),sumSmall,?_⟩
  have logGrow : Tendsto (fun j => Real.log (n j:ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)
  have denom : 0 < 2*(1+γ) := by linarith
  have tiny : ∀ᶠ j in l, (z j:ℝ)*rate (n j) < γ/(2*(1+γ)) :=
    sumSmall.eventually (Iio_mem_nhds (div_pos hγ denom))
  filter_upwards [grow.eventually_ge_atTop 1,
    logGrow.eventually_ge_atTop (24*(C:ℝ)^2*(Real.log 4+1)/γ^4),tiny] with j hn hlog hj
  have np : 0 < (n j:ℝ) := by exact_mod_cast hn
  constructor
  · rwa [rate, div_mul_cancel₀ _ np.ne']
  · apply absorb_overlap (z j) (rate_mem (n j)).1 (rate_mem (n j)).2 hγ
    simpa only [mul_comm (2*(1+γ))] using (le_div_iff₀ denom).mp hj.le

end SteinerLayerUniformRates
