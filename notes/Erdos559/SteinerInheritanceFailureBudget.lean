import notes.Erdos559.SteinerInheritanceUniform
import notes.Erdos559.SteinerInheritanceRates

/-!
Scalar probability estimates for converting the uniform inheritance bound
into a failure probability of at most twice the inverse exponential in N.
-/

namespace SteinerInheritanceFailureBudget

private theorem pow_eq_exp_nat_mul_log {x : ℝ} (x0 : 0 < x) (n : ℕ) :
    x^n = Real.exp ((n:ℝ)*Real.log x) := by
  rw [Real.exp_nat_mul, Real.exp_log x0]

theorem pair_intensity {N ρ a b q : ℝ} (N0 : 0 < N)
    (decay : ρ ≤ Real.exp (-a*q)) (room : 2*Real.log N + b*q ≤ a*q) :
    N^2*ρ ≤ Real.exp (-b*q) := by
  calc
    _ ≤ N^2*Real.exp (-a*q) := mul_le_mul_of_nonneg_left decay (by positivity)
    _ = Real.exp (2*Real.log N + (-a*q)) := by
      rw [pow_eq_exp_nat_mul_log N0 2, ← Real.exp_add]
      norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [room])

theorem total_failure {N budget m : ℕ} {p γ ρ b q : ℝ}
    (ρ0 : 0 ≤ ρ)
    (small : (N:ℝ)^2*ρ ≤ Real.exp (-b*q))
    (cutroom : (N:ℝ)*Real.log 4 + N ≤ p*(γ*(N:ℝ))^2/6)
    (pairroom : (N:ℝ)*Real.log 4 + (budget:ℝ)*Real.log 2 + N ≤ (m+1:ℕ)*(b*q)) :
    (4:ℝ)^N * (Real.exp (-(p*(γ*(N:ℝ))^2)/6) +
        (2:ℝ)^budget*((((N:ℝ)^2)*ρ)^(m+1))) ≤ 2*Real.exp (-(N:ℝ)) := by
  have cut : (4:ℝ)^N * Real.exp (-(p*(γ*(N:ℝ))^2)/6) ≤ Real.exp (-(N:ℝ)) := by
    rw [pow_eq_exp_nat_mul_log (show (0:ℝ) < 4 by norm_num) N, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [cutroom]
  have pairs : (4:ℝ)^N * ((2:ℝ)^budget*((((N:ℝ)^2)*ρ)^(m+1))) ≤
      Real.exp (-(N:ℝ)) := by
    have grow := pow_le_pow_left₀ (show 0 ≤ (N:ℝ)^2*ρ by positivity) small (m+1)
    calc
      _ ≤ (4:ℝ)^N * ((2:ℝ)^budget*(Real.exp (-b*q))^(m+1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left grow (by positivity)) (by positivity)
      _ = Real.exp ((N:ℝ)*Real.log 4+(budget:ℝ)*Real.log 2+((m+1:ℕ):ℝ)*(-b*q)) := by
        rw [pow_eq_exp_nat_mul_log (show (0:ℝ) < 4 by norm_num) N,
          pow_eq_exp_nat_mul_log (show (0:ℝ) < 2 by norm_num) budget,
          ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [pairroom])
  rw [mul_add]
  linarith only [cut,pairs]

end SteinerInheritanceFailureBudget
