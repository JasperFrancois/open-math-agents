import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Growth budgets at the sparse-cycle exponent

At the exponent `-(k-2)/(2k-3)`, both `n p²` and
`n^(k-1) p^(2k-1)` dominate powers of the logarithm.
This supplies the finite cut and arm growth budgets for large hosts.
-/

open Filter
open scoped Topology

namespace SteinerArmBudget

noncomputable def decay (k : ℕ) : ℝ := ((k : ℝ)-2)/(2*(k : ℝ)-3)

noncomputable def gain (k : ℕ) : ℝ := 1/(2*(k : ℝ)-3)

theorem gain_pos {k : ℕ} (k3 : 3 ≤ k) : 0 < gain k := by
  have kr : (3 : ℝ) ≤ k := by exact_mod_cast k3
  exact one_div_pos.mpr (by linarith : 0 < 2*(k : ℝ)-3)

theorem growth_exponent {k : ℕ} (k3 : 3 ≤ k) :
    ((k-1 : ℕ) : ℝ) + (-decay k)*((2*k-1 : ℕ) : ℝ) = gain k := by
  have kr : (3 : ℝ) ≤ k := by exact_mod_cast k3
  have denom : 2*(k : ℝ)-3 ≠ 0 := by linarith
  rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 1 ≤ 2*k by omega)]
  push_cast
  unfold decay gain
  rw [←neg_div, div_mul_eq_mul_div, add_div_eq_mul_add_div _ _ denom]
  apply congrArg (fun x : ℝ => x/(2*(k : ℝ)-3))
  ring

theorem single_exponent {k : ℕ} (k3 : 3 ≤ k) : 1 + (-decay k)*2 = gain k := by
  have kr : (3 : ℝ) ≤ k := by exact_mod_cast k3
  have denom : 2*(k : ℝ)-3 ≠ 0 := by linarith
  unfold decay gain
  rw [←neg_div, div_mul_eq_mul_div, add_div_eq_mul_add_div _ _ denom]
  apply congrArg (fun x : ℝ => x/(2*(k : ℝ)-3))
  ring

theorem scaled_powers {k : ℕ} (k3 : 3 ≤ k) {n p : ℝ} (n0 : 0 < n)
    (tail : n^(-decay k) ≤ p) :
    n^(gain k) ≤ n*p^2 ∧ n^(gain k) ≤ n^(k-1)*p^(2*k-1) := by
  have nPower : 0 ≤ n^(-decay k) := Real.rpow_nonneg n0.le _
  refine ⟨?_,?_⟩
  · calc
      _ = n^(1+(-decay k)*2) := by rw [single_exponent k3]
      _ = n*(n^(-decay k))^2 := by
        rw [Real.rpow_add n0, Real.rpow_mul n0.le, Real.rpow_one, Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nPower tail _) n0.le
  · calc
      _ = n^(((k-1 : ℕ) : ℝ) + (-decay k)*((2*k-1 : ℕ) : ℝ)) := by
        rw [growth_exponent k3]
      _ = n^(k-1)*(n^(-decay k))^(2*k-1) := by
        rw [Real.rpow_add n0, Real.rpow_mul n0.le, Real.rpow_natCast, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nPower tail _) (pow_nonneg n0.le _)

/-- The finite budget for one arm of (k+1) edges. The supplier needs
only a power-law lower bound on the actual sampling probability. -/
theorem finite_growth {k : ℕ} (k3 : 3 ≤ k) {n p ell cap : ℝ}
    (n1 : 1 < n) (ell0 : 0 < ell)
    (tail : n^(-decay k) ≤ p)
    (budget : cap*(48*Real.log n)^(k-1) ≤ ell^k*n^(gain k)) :
    cap*n*p ≤ (ell*n*p^2/(48*Real.log n))^(k-1)*(ell*n*p^2) := by
  have n0 : 0 < n := zero_lt_one.trans n1
  have p0 : 0 ≤ p := (Real.rpow_nonneg n0.le _).trans tail
  have ⟨_,power⟩ := scaled_powers k3 n0 tail
  have growth := budget.trans (mul_le_mul_of_nonneg_left power (pow_nonneg ell0.le _))
  have D0 : 0 < (48*Real.log n)^(k-1) := pow_pos (mul_pos (by norm_num) (Real.log_pos n1)) _
  have splitK : k-1+1 = k := by omega
  have splitP : 2*k-1+1 = 2*k := by omega
  have nPow : n^(k-1)*n = n^k := by rw [←pow_succ,splitK]
  have pPow : p^(2*k-1)*p = p^(2*k) := by rw [←pow_succ,splitP]
  have identity : ell^k*(n^(k-1)*p^(2*k-1))*(n*p) =
      (ell*n*p^2)^(k-1)*(ell*n*p^2) := by
    calc
      _ = ell^k*(n^(k-1)*n)*(p^(2*k-1)*p) := by ring
      _ = ell^k*n^k*(p^(2*k)) := by rw [nPow,pPow]
      _ = _ := by rw [←pow_succ,splitK,mul_pow,mul_pow,pow_mul]
  rw [div_pow,div_mul_eq_mul_div]
  apply (le_div_iff₀ D0).mpr
  calc
    _ = cap*(48*Real.log n)^(k-1)*(n*p) := by ring
    _ ≤ ell^k*(n^(k-1)*p^(2*k-1))*(n*p) :=
      mul_le_mul_of_nonneg_right growth (mul_nonneg n0.le p0)
    _ = _ := identity

/-- The probability budget and the growth budget both hold eventually,
uniformly above the required power-law rate. -/
theorem eventually_budgets {k : ℕ} (k3 : 3 ≤ k) {ell cap : ℝ} (ell0 : 0 < ell) (cap0 : 0 < cap) :
    ∀ᶠ n : ℝ in atTop, 2 ≤ n ∧ ∀ p : ℝ, n^(-decay k) ≤ p →
      96*Real.log n ≤ ell*n*p^2 ∧
        cap*n*p ≤ (ell*n*p^2/(48*Real.log n))^(k-1)*(ell*n*p^2) := by
  let factor := cap*(48 : ℝ)^(k-1)
  let c := ell^k/factor
  have fac0 : 0 < factor := by dsimp [factor]; positivity
  have c0 : 0 < c := by dsimp [c]; positivity
  have cCut : 0 < ell/96 := by positivity
  have gain0 := gain_pos k3
  have grow := (isLittleO_log_rpow_rpow_atTop ((k-1 : ℕ) : ℝ) gain0).bound c0
  have cut := (isLittleO_log_rpow_atTop gain0).bound cCut
  filter_upwards [eventually_ge_atTop (2 : ℝ),grow,cut] with n n2 estimate cutEst
  have n1 : 1 < n := by linarith
  have n0 : 0 < n := by linarith
  have log0 := Real.log_nonneg n1.le
  have rpow0 : 0 ≤ n^(gain k) := Real.rpow_nonneg n0.le _
  change ‖Real.log n ^ ((k-1 : ℕ) : ℝ)‖ ≤ c*‖n^gain k‖ at estimate
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg log0 _), Real.norm_of_nonneg rpow0] at estimate
  change ‖Real.log n‖ ≤ ell/96*‖n^gain k‖ at cutEst
  rw [Real.norm_of_nonneg log0, Real.norm_of_nonneg rpow0] at cutEst
  refine ⟨n2, fun p lower => ⟨?_, ?_⟩⟩
  · have pow := (scaled_powers k3 n0 lower).1
    have mul := mul_le_mul_of_nonneg_left pow ell0.le
    linarith only [cutEst,mul]
  · apply finite_growth k3 n1 ell0 lower
    calc
      _ = factor*(Real.log n)^(k-1) := by dsimp [factor]; rw [mul_pow]; ring
      _ ≤ factor*(c*n^gain k) := mul_le_mul_of_nonneg_left estimate fac0.le
      _ = _ := by dsimp [c]; field_simp [fac0.ne']

theorem eventually_nat_budgets {k : ℕ} (k3 : 3 ≤ k) {ell cap : ℝ} (ell0 : 0 < ell) (cap0 : 0 < cap) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ∀ p : ℝ, (n : ℝ)^(-decay k) ≤ p →
      96*Real.log n ≤ ell*n*p^2 ∧
        cap*n*p ≤ (ell*n*p^2/(48*Real.log n))^(k-1)*(ell*n*p^2) := by
  have limit : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [limit.eventually (eventually_budgets k3 ell0 cap0)] with n bound
  exact ⟨by exact_mod_cast bound.1, bound.2⟩

end SteinerArmBudget
