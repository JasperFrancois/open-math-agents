import notes.Erdos559.SteinerSampling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Growth at the sparse thinning rate

When the activation probability is n^(δ−1/2) for δ>0, the quantity npq
tends to infinity. This is the scale needed to union bound additive density
errors without a cap on the parent red density.
-/
open Real Filter

namespace SteinerThinningRates

theorem growth {S : Type*} {l : Filter S} (n : S → ℕ) (grow : Tendsto n l atTop)
    (p q : S → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) {b : ℕ} (hb : 0 < b)
    {δ : ℝ} (hd : 0 < δ) (density : ∀ j, p j = (n j:ℝ)^(δ-1/2:ℝ))
    (activation : ∀ j, p j = 1-(1-q j)^b) :
    Tendsto (fun j => (n j:ℝ)*p j*q j) l atTop := by
  have geom (j) : RamseyBlockActivation.geom b (q j) ≤ (b:ℝ) := calc
    _ ≤ ∑ _i ∈ Finset.range b, (1:ℝ) := by
      exact Finset.sum_le_sum (fun i _ => pow_le_one₀ (sub_nonneg.mpr (hq1 j)) (by linarith [hq j]))
    _ = _ := by simp
  have compare (j) : p j ≤ q j*b := by
    rw [activation, RamseyBlockActivation.activation_eq]
    exact mul_le_mul_of_nonneg_left (geom j) (hq j)
  have high := (tendsto_rpow_atTop (show 0 < 2*δ by linarith)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow)
  apply Filter.tendsto_atTop.2
  intro target
  filter_upwards [high.eventually_ge_atTop ((b:ℝ)*target),grow.eventually_ge_atTop 1] with j large hn
  have np : 0 < (n j:ℝ) := by exact_mod_cast hn
  have pp : 0 ≤ p j := by rw [density]; positivity
  have bound : (n j:ℝ)^(2*δ) ≤ (b:ℝ)*((n j:ℝ)*p j*q j) := calc
    _ = (n j:ℝ)*p j*p j := by
      rw [density, show 2*δ = (1+(δ-1/2))+(δ-1/2) by ring, Real.rpow_add np,
        Real.rpow_add np, Real.rpow_one]
    _ ≤ ((n j:ℝ)*p j)*(q j*b) := mul_le_mul_of_nonneg_left (compare j) (mul_nonneg np.le pp)
    _ = _ := by ring
  exact le_of_mul_le_mul_left (large.trans bound) (by exact_mod_cast hb : (0:ℝ) < b)

theorem parent_threshold (n x y C : ℕ) {μ ε p q : ℝ} (hμ : 0 ≤ μ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : μ*(n:ℝ) ≤ x) (hy : μ*(n:ℝ) ≤ y)
    (enough : 6*(C.choose 2:ℝ)*(log 4+1) ≤ (ε^4*μ^2)*((n:ℝ)*p*q)) :
    6*(C.choose 2:ℝ)*(n:ℝ)*(log 4+1) ≤ ε^4*p*q*(x:ℝ)*y := by
  have nn : 0 ≤ μ*(n:ℝ) := mul_nonneg hμ (Nat.cast_nonneg _)
  have area := mul_le_mul hx hy nn (nn.trans hx)
  calc
    _ = (6*(C.choose 2:ℝ)*(log 4+1))*n := by ring
    _ ≤ ((ε^4*μ^2)*((n:ℝ)*p*q))*n := mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg n)
    _ = (ε^4*p*q)*((μ*n)*(μ*n)) := by ring
    _ ≤ (ε^4*p*q)*((x:ℝ)*y) := mul_le_mul_of_nonneg_left area (by positivity)
    _ = _ := by ring

end SteinerThinningRates
