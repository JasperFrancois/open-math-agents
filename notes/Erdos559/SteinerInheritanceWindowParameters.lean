import notes.Erdos559.SteinerInheritanceLocalParameters

/-!
The local edge and cover budgets are uniform over a power window for the
actual sampling probability. They do not require a fixed power identity.
-/

open Filter Topology
open SteinerMatchingRates SteinerInheritanceCanonicalParameters SteinerInheritanceLocalTail

namespace SteinerInheritanceWindowParameters

set_option maxHeartbeats 1500000 in
theorem eventually_parameters {δlo δhi γ κ ξ L : ℝ}
    (δlo0 : 0 < δlo) (δhi1 : δhi < 1/2) (γ0 : 0 < γ) (κ0 : 0 < κ) (ξ0 : 0 < ξ)
    (Llarge : 1+(3*Real.log 2+1)/(ξ*κ) ≤ L) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ ∀ p : ℝ, probability δlo N ≤ p →
      p ≤ probability δhi N → 0 < p ∧ p ≤ 1 ∧ ∀ M : ℕ, γ*(N:ℝ) ≤ M →
      let q := candidates κ M p
      let B := edgeBudget M p
      let m := cellSize ξ M
      let ρ := Real.exp (-L*(q:ℝ))
      2 ≤ M ∧ κ*(M:ℝ)*p ≤ q ∧ q ≤ M ∧ 2*(M:ℝ)^2*p ≤ (B:ℝ) ∧
        Real.exp (-(p*(M:ℝ)^2)/6)+(2:ℝ)^B*((N:ℝ)^2*ρ)^(m+1) ≤
          2*Real.exp (-((Real.log 4+1)*(N:ℝ))) := by
  let c := Real.log 4+1
  let d := δlo+1/2
  have log4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have c1 : 1 ≤ c := by dsimp [c]; linarith
  have d0 : 0 < d := by dsimp [d]; linarith only [δlo0]
  have gSq : 0 < γ^2 := sq_pos_of_pos γ0
  have casts : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have growing := (tendsto_rpow_atTop d0).comp casts
  have big := growing.eventually_ge_atTop (6*c/γ^2)
  have coeff : 0 < κ*γ/2 := by positivity
  have little := casts.eventually ((isLittleO_log_rpow_atTop d0).bound coeff)
  have pSmall := (probability_tendsto_zero δhi1).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/(2*κ) by positivity))
  have Nlarge := casts.eventually_ge_atTop (2/γ)
  filter_upwards [eventually_ge_atTop (2:ℕ),big,little,pSmall,Nlarge] with N N2 big logarithm pSmall Nlarge
  refine ⟨N2,?_⟩
  intro p pLower pUpper
  have Npos : 0 < N := by omega
  have N0 : (0:ℝ) < N := by exact_mod_cast Npos
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have p0 : 0 < p := (Real.rpow_pos_of_pos N0 _).trans_le pLower
  have p1 : p ≤ 1 := pUpper.trans
    (Real.rpow_le_one_of_one_le_of_nonpos N1 (sub_nonpos.mpr δhi1.le))
  refine ⟨p0,p1,?_⟩
  intro M mLarge
  let q := candidates κ M p
  let B := edgeBudget M p
  let m := cellSize ξ M
  let ρ := Real.exp (-L*(q:ℝ))
  have M2R : (2:ℝ) ≤ M := by
    have minimum : (2:ℝ) ≤ (N:ℝ)*γ := (div_le_iff₀ γ0).mp Nlarge
    nlinarith only [minimum,mLarge]
  have M2 : 2 ≤ M := by exact_mod_cast M2R
  have M0 : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
  have small : κ*p ≤ (1:ℝ)/2 := by
    change probability δhi N < 1/(2*κ) at pSmall
    have product := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) κ0)).mp pSmall
    have comparison := mul_le_mul_of_nonneg_left pUpper κ0.le
    nlinarith only [product,comparison]
  have qlo : κ*(M:ℝ)*p ≤ q := Nat.le_ceil _
  have qcap : q ≤ M := by
    have rounding : (q:ℝ) < κ*(M:ℝ)*p+1 := Nat.ceil_lt_add_one (by positivity)
    have fit := mul_le_mul_of_nonneg_right small M0
    exact_mod_cast (show (q:ℝ) ≤ M by nlinarith only [rounding,fit,M2R])
  have scaled := scaled_probability (delta := δlo) Npos
  have greater : (N:ℝ)^d ≤ (N:ℝ)*p := by
    rw [← scaled]
    exact mul_le_mul_of_nonneg_left pLower N0.le
  change 6*c/γ^2 ≤ (N:ℝ)^d at big
  change ‖Real.log (N:ℝ)‖ ≤ κ*γ/2*‖(N:ℝ)^d‖ at logarithm
  rw [Real.norm_of_nonneg (Real.log_nonneg N1),Real.norm_of_nonneg (Real.rpow_nonneg N0.le _)] at logarithm
  have first : 6*c ≤ ((N:ℝ)*p)*γ^2 := (div_le_iff₀ gSq).mp (big.trans greater)
  have firstN := mul_le_mul_of_nonneg_right first N0.le
  have larger := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg γ0.le N0.le) mLarge 2) p0.le
  have largeCut : 6*c*(N:ℝ) ≤ p*(M:ℝ)^2 := by nlinarith only [firstN,larger]
  have mpOne : (1:ℝ) ≤ (M:ℝ)^2*p := by
    have Nfloor := mul_le_mul_of_nonneg_right c1 N0.le
    nlinarith only [largeCut,Nfloor,N1]
  have blo : 2*(M:ℝ)^2*p ≤ (B:ℝ) := Nat.le_ceil _
  have bhi : (B:ℝ) ≤ 3*(M:ℝ)^2*p := by
    have round : (B:ℝ) < 2*(M:ℝ)^2*p+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith only [round,mpOne]
  have logBound : 2*Real.log (N:ℝ) ≤ q := by
    have logP := logarithm.trans (mul_le_mul_of_nonneg_left greater coeff.le)
    have slope := mul_le_mul_of_nonneg_left mLarge (mul_nonneg κ0.le p0.le)
    nlinarith only [logP,slope,qlo]
  have pairBound := pair_cost N0 M0 p0.le κ0 ξ0 logBound qlo (cell_bounds ξ M ξ0.le).1 bhi
    (rho := ρ) (Real.exp_pos _).le le_rfl Llarge
  have major : c*(N:ℝ) ≤ p*(M:ℝ)^2 := by
    nlinarith only [largeCut,mul_nonneg (zero_le_one.trans c1) N0.le]
  have one : Real.exp (-(p*(M:ℝ)^2)/6) ≤ Real.exp (-(c*(N:ℝ))) :=
    Real.exp_le_exp.mpr (by linarith only [largeCut])
  have two : (2:ℝ)^B*((N:ℝ)^2*ρ)^(m+1) ≤ Real.exp (-(c*(N:ℝ))) :=
    pairBound.trans (Real.exp_le_exp.mpr (neg_le_neg major))
  exact ⟨M2,qlo,qcap,blo,(add_le_add one two).trans_eq (by dsimp [c]; ring)⟩

end SteinerInheritanceWindowParameters
