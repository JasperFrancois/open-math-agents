import notes.Erdos559.SteinerSparseAmbient

/-!
The joint sparse ambient event holds with probability tending to one.
The equal-cut regularity tolerance is chosen before the cell fraction.
-/

open Filter Topology Finset SimpleGraph FiniteBernoulli
open scoped Classical
open SteinerMatchingRates SteinerInheritanceCanonicalParameters SteinerInheritanceIntegerParameters

namespace SteinerSparseAmbientRates

theorem degree_square {N : ℕ} (N0 : 0 < N) (δ : ℝ) :
    (N:ℝ)*(probability δ N)^2 = (N:ℝ)^(2*δ) := by
  have n0 : (0:ℝ) < N := by exact_mod_cast N0
  unfold probability
  calc
    _ = (N:ℝ)^(1:ℝ)*((N:ℝ)^(δ-1/2:ℝ))^(2:ℝ) := by rw [Real.rpow_one,Real.rpow_two]
    _ = (N:ℝ)^(1+(δ-1/2)*2:ℝ) := by
      rw [← Real.rpow_mul n0.le, ← Real.rpow_add n0]
    _ = _ := by congr 1; ring

theorem eventually_degrees {δ A c : ℝ} (δ0 : 0 < δ) (A0 : 0 < A) (c0 : 0 < c)
    (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ ∀ p, probability δ N ≤ p →
      B ≤ (N:ℝ)*p^2 ∧ A*Real.log N ≤ c*(N:ℝ)*p^2 := by
  have casts : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have exponent : 0 < 2*δ := by positivity
  have growing := ((tendsto_rpow_atTop exponent).comp casts).eventually_ge_atTop B
  have coeff : 0 < c/A := div_pos c0 A0
  have logSmall := casts.eventually ((isLittleO_log_rpow_atTop exponent).bound coeff)
  filter_upwards [eventually_ge_atTop (2:ℕ),growing,logSmall] with N N2 big logarithm
  refine ⟨N2,?_⟩
  intro p lower
  have Npos : 0 < N := by omega
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have N0 : (0:ℝ) < N := by exact_mod_cast Npos
  have p0 : 0 ≤ probability δ N := Real.rpow_nonneg N0.le _
  have compare : (N:ℝ)^(2*δ) ≤ (N:ℝ)*p^2 := by
    rw [← degree_square Npos δ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p0 lower 2) N0.le
  change B ≤ (N:ℝ)^(2*δ) at big
  change ‖Real.log (N:ℝ)‖ ≤ (c/A)*‖(N:ℝ)^(2*δ)‖ at logarithm
  rw [Real.norm_of_nonneg (Real.log_nonneg N1),Real.norm_of_nonneg (Real.rpow_nonneg N0.le _)] at logarithm
  have log := logarithm.trans (mul_le_mul_of_nonneg_left compare coeff.le)
  refine ⟨big.trans compare,?_⟩
  have scaled := mul_le_mul_of_nonneg_right log A0.le
  have cancel : c/A*A = c := div_mul_cancel₀ _ A0.ne'
  calc
    _ = Real.log N*A := mul_comm _ _
    _ ≤ (c/A*((N:ℝ)*p^2))*A := scaled
    _ = _ := by rw [mul_right_comm, cancel]; ring

noncomputable def error (N : ℕ) : ℝ :=
  1/(N:ℝ)^3 + 3*Real.exp (-(N:ℝ)) + 2/(N:ℝ) + 2/(N:ℝ)^2

private theorem inverse_power (k : ℕ) (hk : k ≠ 0) (c : ℝ) :
    Tendsto (fun N : ℕ => c/(N:ℝ)^k) atTop (𝓝 0) := by
  have casts : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have inv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp casts
  have powers : Tendsto (fun N : ℕ => ((N:ℝ)^k)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,inv_pow,zero_pow hk] using inv.pow k
  simpa only [div_eq_mul_inv,mul_zero] using
    (tendsto_const_nhds (x := c)).mul powers

theorem error_tendsto_zero : Tendsto error atTop (𝓝 0) := by
  have exponential : Tendsto (fun N : ℕ => 3*Real.exp (-(N:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (3:ℝ))).mul SteinerUniformExponent.exp_neg_nat_tendsto
  have onePower := inverse_power 1 (by decide) 2
  have twoPower := inverse_power 2 (by decide) 2
  have threePower := inverse_power 3 (by decide) 1
  change Tendsto (fun N : ℕ => 1/(N:ℝ)^3+3*Real.exp (-(N:ℝ))+2/(N:ℝ)+2/(N:ℝ)^2) atTop (𝓝 0)
  simpa only [zero_add,pow_one] using (((threePower.add exponential).add onePower).add twoPower)

set_option maxHeartbeats 2300000 in
theorem exists_tolerance_on_window {δlo δhi κ ξ η : ℝ}
    (δ0 : 0 < δlo) (δ1 : δhi < 1/2) (κ0 : 0 < κ) (ξ0 : 0 < ξ) (η0 : 0 < η) (η1 : η ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {γ a K α slack : ℝ}, 0 < γ → 0 < a → 0 ≤ α →
      6*(Real.log 4+1) ≤ K*α → 0 < slack → slack ≤ 1 →
      ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, probability δlo N ≤ p → p ≤ probability δhi N →
        eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset p
          (fun D => ¬SteinerSparseAmbient.Good D (trialSize N p)
            (fun M => candidates κ M p) (cellSize ξ) γ ε η p K α slack a) ≤ error N := by
  obtain ⟨ε,ε0,inheritance⟩ := SteinerInheritanceLocalAtScale.exists_tolerance_on_window δ0 δ1 κ0 ξ0 η0 η1
  refine ⟨ε,ε0,?_⟩
  intro γ a K α slack γ0 a0 α0 reserve slack0 slack1
  have commonRates := eventually_degrees δ0 (show (0:ℝ) < 192 by norm_num)
    (sq_pos_of_pos slack0) (8/slack)
  have armRates := eventually_degrees δ0 (show (0:ℝ) < 96 by norm_num) (mul_pos a0 γ0) 0
  filter_upwards [inheritance γ0,commonRates,armRates] with N inherited common arms
  intro p lo hi
  have inherited := inherited p lo hi
  let r := trialSize N p
  let q (M : ℕ) := candidates κ M p
  let m := cellSize ξ
  have N2 : 2 ≤ N := common.1
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have p0 : 0 ≤ p := (Real.rpow_nonneg (by positivity) _).trans lo
  have p1 : p ≤ 1 := hi.trans (Real.rpow_le_one_of_one_le_of_nonpos N1 (sub_nonpos.mpr δ1.le))
  have decEq :
      (fun a b : Fin N => Classical.propDecidable (a=b)) = instDecidableEqFin N :=
    Subsingleton.elim _ _
  rw [← decEq] at inherited
  have commonDegree : 8 ≤ slack*(N:ℝ)*p^2 := by
    have d := (div_le_iff₀ slack0).mp (common.2 p lo).1
    nlinarith only [d]
  have estimate := SteinerSparseAmbient.failure_mass (V := Fin N) r q m γ0 a0.le p0 p1
    (by simpa using N2) α0 reserve slack0.le slack1 (by simpa using commonDegree)
    (by simpa using (common.2 p lo).2) (by simpa using (arms.2 p lo).2)
    (by simpa [q,m,r] using inherited)
  rw [decEq] at estimate
  exact (by simpa [r,q,m] using estimate : _ ≤
    (1/(N:ℝ)^3 + 2*Real.exp (-(N:ℝ)))+Real.exp (-(N:ℝ))+2/(N:ℝ)+2/(N:ℝ)^2).trans_eq
      (by unfold error; ring)

theorem exists_tolerance {δ κ ξ η : ℝ}
    (δ0 : 0 < δ) (δ1 : δ < 1/2) (κ0 : 0 < κ) (ξ0 : 0 < ξ) (η0 : 0 < η) (η1 : η ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {γ a K α slack : ℝ}, 0 < γ → 0 < a → 0 ≤ α →
      6*(Real.log 4+1) ≤ K*α → 0 < slack → slack ≤ 1 →
      ∀ᶠ N : ℕ in atTop,
        let p := probability δ N
        eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset p
          (fun D => ¬SteinerSparseAmbient.Good D (trialSize N p)
            (fun M => candidates κ M p) (cellSize ξ) γ ε η p K α slack a) ≤ error N := by
  obtain ⟨ε,ε0,full⟩ := exists_tolerance_on_window (δlo := δ) (δhi := δ) δ0 δ1 κ0 ξ0 η0 η1
  refine ⟨ε,ε0,?_⟩
  intro γ a K α slack γ0 a0 α0 reserve slack0 slack1
  filter_upwards [full γ0 a0 α0 reserve slack0 slack1] with N estimate
  exact estimate (probability δ N) le_rfl le_rfl

theorem error_eventually_lt {τ : ℝ} (τ0 : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, error N < τ :=
  error_tendsto_zero.eventually (gt_mem_nhds τ0)

end SteinerSparseAmbientRates
