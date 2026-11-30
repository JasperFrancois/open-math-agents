import notes.Erdos559.SteinerLayerUniformRates

/-!
# Rates for repeated edges in the bipartite layers

For z ≤ K n^(1/2+δ) and p=log(n)/n, the scaled rate n^(2/5) z p
tends to zero whenever δ < 1/10. This one estimate controls both the
number of edges in two or more layers and the absence of five-fold edges
in Draganić–Petrova, Lemma 5.20 (https://arxiv.org/abs/2207.05048).
-/

open Filter Real Asymptotics SteinerLayerUniformRates
open scoped Topology
namespace SteinerOverlapRates

theorem scaled_rate_zero {S : Type*} {l : Filter S} (n z : S → ℕ)
    (grow : Tendsto n l atTop) {K δ : ℝ} (hδ : δ < 1/10)
    (size : ∀ᶠ j in l, (z j:ℝ) ≤ K*(n j:ℝ)^(1/2+δ:ℝ)) :
    Tendsto (fun j => (n j:ℝ)^(2/5:ℝ)*((z j:ℝ)*rate (n j))) l (𝓝 0) := by
  have nreal : Tendsto (fun j => (n j:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp grow
  have pos : 0 < 1/10-δ := sub_pos.mpr hδ
  have slow : Tendsto (fun j => Real.log (n j:ℝ)/(n j:ℝ)^(1/10-δ:ℝ)) l (𝓝 0) :=
    (isLittleO_log_rpow_atTop pos).tendsto_div_nhds_zero.comp nreal
  have fade : Tendsto (fun j => K*(Real.log (n j:ℝ)/(n j:ℝ)^(1/10-δ:ℝ))) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=K)).mul slow
  apply squeeze_zero' (Eventually.of_forall (fun j =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (Nat.cast_nonneg _) (rate_mem _).1))) _ fade
  filter_upwards [size,grow.eventually_ge_atTop 1] with j hz hn
  have np : 0 < (n j:ℝ) := by exact_mod_cast hn
  have powers : ((n j:ℝ)^(2/5:ℝ)*(n j:ℝ)^(1/2+δ:ℝ))/(n j:ℝ) =
      1/(n j:ℝ)^(1/10-δ:ℝ) := by
    apply (div_eq_div_iff np.ne' (Real.rpow_pos_of_pos np _).ne').mpr
    rw [← Real.rpow_add np, ← Real.rpow_add np,
      show (2/5:ℝ) + (1/2+δ) + (1/10-δ) = 1 by ring, Real.rpow_one, one_mul]
  calc
    _ ≤ (n j:ℝ)^(2/5:ℝ)*((K*(n j:ℝ)^(1/2+δ:ℝ))*rate (n j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz (rate_mem _).1)
        (Real.rpow_nonneg np.le _)
    _ = K*(Real.log (n j:ℝ)*(((n j:ℝ)^(2/5:ℝ)*(n j:ℝ)^(1/2+δ:ℝ))/(n j:ℝ))) := by
      unfold rate; ring
    _ = _ := by rw [powers]; ring

theorem finite_comparison (n : ℕ) {x : ℝ} (hn : 1≤n) :
    (n:ℝ)^2*x^2/(n:ℝ)^(3/2:ℝ) + (n:ℝ)^2*x^5 ≤
      ((n:ℝ)^(2/5:ℝ)*x)^2 + ((n:ℝ)^(2/5:ℝ)*x)^5 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have half : (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(3/2:ℝ) = (n:ℝ)^2 := by rw [← Real.rpow_add np]; norm_num
  have square : ((n:ℝ)^(2/5:ℝ))^2 = (n:ℝ)^(4/5:ℝ) := by rw [← Real.rpow_mul_natCast np.le]; norm_num
  have fifth : ((n:ℝ)^(2/5:ℝ))^5 = (n:ℝ)^2 := by rw [← Real.rpow_mul_natCast np.le]; norm_num
  have cancel : (n:ℝ)^2*x^2/(n:ℝ)^(3/2:ℝ) = (n:ℝ)^(1/2:ℝ)*x^2 := by
    apply (div_eq_iff (Real.rpow_pos_of_pos np _).ne').mpr
    rw [←half]; ring
  rw [cancel, mul_pow, mul_pow, square, fifth]
  exact add_le_add (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le nn (by norm_num)) (sq_nonneg _)) le_rfl

theorem moment_rates {S : Type*} {l : Filter S} (n z : S → ℕ)
    (grow : Tendsto n l atTop) {K δ : ℝ} (hδ : δ<1/10)
    (size : ∀ᶠ j in l, (z j:ℝ) ≤ K*(n j:ℝ)^(1/2+δ:ℝ)) :
    Tendsto (fun j => let x := (z j:ℝ)*rate (n j)
      (n j:ℝ)^2*x^2/(n j:ℝ)^(3/2:ℝ) + (n j:ℝ)^2*x^5) l (𝓝 0) := by
  have scaled := scaled_rate_zero n z grow hδ size
  have fade := (scaled.pow 2).add (scaled.pow 5)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 5 ≠ 0), add_zero] at fade
  apply squeeze_zero' (Eventually.of_forall (fun j => by
    dsimp only
    have xpos := mul_nonneg (Nat.cast_nonneg (z j)) (rate_mem (n j)).1
    positivity)) _ fade
  filter_upwards [grow.eventually_ge_atTop 1] with j hn
  exact finite_comparison (n j) hn

end SteinerOverlapRates
