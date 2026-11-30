import notes.Erdos559.SteinerUpperUniform

/-!
# Weighted Bernoulli deviations above a capped mean

In an independent Bernoulli-`p` sample of a finite index set, give each index
a weight in `[0,B]`. If the sum of the weights is at most `M`, the probability
of reaching `(1+g)*p*M` is at most `exp(-g²pM/(6B))` for `0 ≤ g ≤ 1`.
This form is useful when only an upper bound on the number or total weight
of candidates is available, as in the sparse-host estimates of Draganić and
Petrova, https://arxiv.org/abs/2207.05048.
-/

open FiniteBernoulli
open scoped BigOperators

namespace SteinerCappedTail

variable {I : Type*} [DecidableEq I]

/-- Normalize individual weights to the unit interval before applying the exponential tilt. -/
theorem unit_tail_of_cap (s : Finset I) (w : I → ℝ) {p g K : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (unit : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (cap : ∑ i ∈ s, w i ≤ K) :
    upperMass s p w ((1+g)*p*K) ≤ Real.exp (-(p*K)*(g^2/6)) := by
  let t := Real.log (1+g/2)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have expt : Real.exp t = 1+g/2 := Real.exp_log (by linarith)
  have Kpos : 0 ≤ K := (Finset.sum_nonneg fun i hi => (unit i hi).1).trans cap
  have coeff : 0 ≤ p*(Real.exp t-1) := by
    rw [expt]
    exact mul_nonneg hp (by linarith)
  calc
    _ ≤ Real.exp (-t*((1+g)*p*K)) * ∏ i ∈ s, (p*Real.exp (t*w i)+(1-p)) :=
      upperMass_le s w _ hp hp1 ht
    _ ≤ Real.exp (-t*((1+g)*p*K)) * Real.exp ((p*(Real.exp t-1))*∑ i ∈ s, w i) :=
      mul_le_mul_of_nonneg_left (RamseyWeightedChernoff.moment_bound s w hp hp1 unit t) (Real.exp_pos _).le
    _ ≤ Real.exp (-t*((1+g)*p*K)) * Real.exp ((p*(Real.exp t-1))*K) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left cap coeff)) (Real.exp_pos _).le
    _ = Real.exp (-(p*K)*((1+g)*t-g/2)) := by rw [←Real.exp_add,expt]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (RamseyWeightedChernoff.tilt_gap hg hg1) (neg_nonpos.mpr (mul_nonneg hp Kpos)))

/-- The threshold and the exponent both use the same upper bound `p*M` on the mean. -/
theorem upper_tail_of_cap (s : Finset I) (w : I → ℝ) {p g B M : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hB : 0 < B)
    (bounded : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ B) (cap : ∑ i ∈ s, w i ≤ M) :
    upperMass s p w ((1+g)*p*M) ≤ Real.exp (-(g^2*p*M)/(6*B)) := by
  let u := fun i => w i/B
  have unit : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1 := fun i hi =>
    ⟨div_nonneg (bounded i hi).1 hB.le,(div_le_one hB).mpr (bounded i hi).2⟩
  have scale (A : Finset I) : ∑ i ∈ A, u i = (∑ i ∈ A, w i)/B := by
    simp only [u,div_eq_mul_inv,Finset.sum_mul]
  have sumCap : ∑ i ∈ s, u i ≤ M/B := by
    rw [scale]
    exact div_le_div_of_nonneg_right cap hB.le
  have same : upperMass s p w ((1+g)*p*M) = upperMass s p u ((1+g)*p*(M/B)) := by
    unfold upperMass
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [scale,←mul_div_assoc,div_le_div_iff_of_pos_right hB]
  calc
    _ = _ := same
    _ ≤ Real.exp (-(p*(M/B))*(g^2/6)) := unit_tail_of_cap s u hp hp1 hg hg1 unit sumCap
    _ = _ := by congr 1; ring

end SteinerCappedTail
