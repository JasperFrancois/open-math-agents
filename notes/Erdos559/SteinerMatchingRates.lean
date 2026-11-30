import notes.Erdos559.SteinerDegreeConcentration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sampling rate for the Steiner matching argument

In the sparse host of Draganić and Petrova, *Size-Ramsey numbers of graphs with
maximum degree three*, Lemma 5.13 (https://arxiv.org/abs/2207.05048), each block
is sampled with `p(n)=n^(δ−1/2)`. For fixed block size `C≥2`, a point belongs
to `r=(n−1)/(C−1)` blocks in an admissible pair design. The expected sampled
degree `p(n)*r` grows to infinity. Every fixed positive relative tolerance `τ`
eventually satisfies `12 log n ≤ τ² p(n) r`. These estimates are proved for
the floor-defined natural number `r` on all large `n`, so they apply verbatim
along any growing sequence of eligible design sizes.
-/

open Filter Real SteinerDegreeConcentration
open scoped Topology

namespace SteinerMatchingRates

noncomputable def probability (δ : ℝ) (n : ℕ) : ℝ := (n:ℝ) ^ (δ - 1/2 : ℝ)

noncomputable def expectedDegree (C : ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  probability δ n * replication n C

theorem probability_mem {δ : ℝ} (hδ : δ < 1/2) (n : ℕ) :
    probability δ n ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · by_cases zero : n = 0
    · subst n
      rw [probability, Nat.cast_zero, Real.zero_rpow (ne_of_lt (sub_neg.mpr hδ))]
      norm_num
    · apply Real.rpow_le_one_of_one_le_of_nonpos
      · exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
      · linarith

theorem replication_lower {n C : ℕ} (hC : 2 ≤ C) (hn : C ≤ n) :
    n ≤ 2*C*replication n C := by
  let r := replication n C
  have den : 0 < C-1 := by omega
  have rpos : 1 ≤ r := (Nat.le_div_iff_mul_le den).mpr (by simp; omega)
  have hmod := Nat.mod_lt (n-1) den
  have partition : (n-1) % (C-1) + (C-1)*r = n-1 := Nat.mod_add_div _ _
  have prod : (C-1)*r ≤ C*r := Nat.mul_le_mul_right r (Nat.sub_le _ _)
  have size : C ≤ C*r := (Nat.mul_one C).symm.trans_le (Nat.mul_le_mul_left C rpos)
  change n ≤ 2*C*r
  rw [Nat.mul_assoc]
  omega

/-- Finite lower bound by a positive power, up to the constant `2C`. -/
theorem power_le_scaled {C n : ℕ} (hC : 2 ≤ C) (hn : C ≤ n) (δ : ℝ) :
    (n:ℝ) ^ (δ+1/2 : ℝ) ≤ (2*(C:ℝ))*expectedDegree C δ n := by
  have npos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have low : (n:ℝ) ≤ 2*(C:ℝ)*(replication n C:ℝ) := by exact_mod_cast replication_lower hC hn
  have ppos : 0 ≤ probability δ n := Real.rpow_nonneg npos.le _
  calc
    _ = probability δ n * n := by
      dsimp [probability]
      rw [show δ+1/2 = (δ-1/2)+1 by ring, Real.rpow_add_one npos.ne']
    _ ≤ probability δ n * (2*(C:ℝ)*(replication n C:ℝ)) := mul_le_mul_of_nonneg_left low ppos
    _ = _ := by unfold expectedDegree; ring

theorem degree_tendsto {C : ℕ} (hC : 2 ≤ C) {δ : ℝ} (positive_power : 0 < δ+1/2) :
    Tendsto (expectedDegree C δ) atTop atTop := by
  have high : Tendsto (fun n : ℕ => (n:ℝ)^(δ+1/2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop positive_power).comp tendsto_natCast_atTop_atTop
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [high.eventually_ge_atTop ((2*(C:ℝ))*b), eventually_ge_atTop C] with n hb hn
  exact le_of_mul_le_mul_left (hb.trans (power_le_scaled hC hn δ))
    (mul_pos (by norm_num) (by exact_mod_cast (show 0 < C by omega)))

theorem threshold_eventually {C : ℕ} (hC : 2 ≤ C) {δ τ : ℝ}
    (positive_power : 0 < δ+1/2) (tol : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, 12*Real.log (n:ℝ) ≤ τ^2 * probability δ n * replication n C := by
  let c : ℝ := τ^2 / (24*C)
  have Cpos : (0:ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have pos : 0 < c := div_pos (sq_pos_of_pos tol) (by positivity)
  have logs : ∀ᶠ n : ℕ in atTop, ‖Real.log (n:ℝ)‖ ≤ c*‖(n:ℝ)^(δ+1/2:ℝ)‖ :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually
      ((isLittleO_log_rpow_atTop positive_power).bound pos)
  filter_upwards [logs, eventually_ge_atTop C] with n hlog hn
  have hpow := power_le_scaled hC hn δ
  have ln : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  rw [Real.norm_eq_abs, abs_of_nonneg ln, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hlog
  have cc : 12*c*(2*(C:ℝ)) = τ^2 := by dsimp [c]; field_simp; ring
  calc
    _ ≤ (12*c)*((n:ℝ)^(δ+1/2:ℝ)) := by linarith only [hlog]
    _ ≤ (12*c)*((2*(C:ℝ))*expectedDegree C δ n) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = τ^2*expectedDegree C δ n := by rw [←mul_assoc,cc]
    _ = _ := by unfold expectedDegree; ring

/-- All rate hypotheses together along any growing sequence of vertex counts. -/
theorem along {X : Type*} {l : Filter X} (n : X → ℕ) (grow : Tendsto n l atTop)
    {C : ℕ} (hC : 2 ≤ C) {δ τ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1/2) (tol : 0 < τ) :
    (∀ j, probability δ (n j) ∈ Set.Icc (0:ℝ) 1) ∧
    Tendsto (fun j => expectedDegree C δ (n j)) l atTop ∧
    ∀ᶠ j in l, 12*Real.log (n j:ℝ) ≤ τ^2 * probability δ (n j) * replication (n j) C := by
  have pos : 0 < δ+1/2 := by linarith
  exact ⟨fun j => probability_mem hδ1 _, (degree_tendsto hC pos).comp grow,
    grow.eventually (threshold_eventually hC pos tol)⟩

end SteinerMatchingRates
