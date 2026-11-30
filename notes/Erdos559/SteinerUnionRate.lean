import notes.Erdos559.SteinerMultipleExposure
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sparse union rate for multiple edge exposures

In the Bernoulli union law `SteinerMultipleExposure.union_law`, one edge appears
with probability `1-(1-q)^z` after `z` independent exposures at rate `q`. This
module bounds the error in using `z*q` by `choose(z,2)*q²`. It also proves that
the ratio of the two rates tends to one when `z*q` tends to zero through positive
values, even when the number of exposures changes. This is the sparse-rate
estimate used in Draganić and Petrova, *Size-Ramsey numbers of graphs with maximum
degree three*, Lemma 5.18 (https://arxiv.org/abs/2207.05048).
-/

open Filter
open scoped Topology

namespace SteinerUnionRate

noncomputable def unionRate (z : ℕ) (q : ℝ) : ℝ := 1-(1-q)^z

theorem error_bounds (z : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ (z:ℝ)*q-unionRate z q ∧
    (z:ℝ)*q-unionRate z q ≤ (z.choose 2:ℝ)*q^2 := by
  induction z with
  | zero => simp [unionRate]
  | succ z ih =>
    have nonneg : 0 ≤ unionRate z q :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith))
    have cap : unionRate z q ≤ (z:ℝ)*q := sub_nonneg.mp ih.1
    have step : ((z+1:ℕ):ℝ)*q-unionRate (z+1) q =
        ((z:ℝ)*q-unionRate z q) + q*unionRate z q := by
      unfold unionRate
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [step]
    refine ⟨add_nonneg ih.1 (mul_nonneg hq nonneg), ?_⟩
    rw [Nat.choose_succ_succ z 1, Nat.choose_one_right, Nat.cast_add]
    nlinarith only [ih.2,mul_le_mul_of_nonneg_left cap hq]

theorem relative_error (z : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (positive : 0 < (z:ℝ)*q) :
    0 ≤ 1 - unionRate z q / ((z:ℝ)*q) ∧
      1 - unionRate z q / ((z:ℝ)*q) ≤ (z:ℝ)*q := by
  obtain ⟨lower,upper⟩ := error_bounds z hq hq1
  have sq : (z.choose 2:ℝ) ≤ (z:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow z 2
  have err : (z:ℝ)*q-unionRate z q ≤ ((z:ℝ)*q)*((z:ℝ)*q) := calc
    _ ≤ _ := upper
    _ ≤ (z:ℝ)^2*q^2 := mul_le_mul_of_nonneg_right sq (sq_nonneg q)
    _ = _ := by ring
  have eq : 1 - unionRate z q / ((z:ℝ)*q) = ((z:ℝ)*q-unionRate z q) / ((z:ℝ)*q) := by
    rw [sub_div, div_self positive.ne']
  rw [eq]
  exact ⟨div_nonneg lower positive.le, (div_le_iff₀ positive).mpr err⟩

theorem ratio_limit {κ : Type*} {l : Filter κ} (z : κ → ℕ) (q : κ → ℝ)
    (valid : ∀ᶠ i in l, q i ∈ Set.Icc (0:ℝ) 1)
    (positive : ∀ᶠ i in l, 0 < (z i:ℝ)*q i)
    (small : Tendsto (fun i => (z i:ℝ)*q i) l (𝓝 0)) :
    Tendsto (fun i => unionRate (z i) (q i) / ((z i:ℝ)*q i)) l (𝓝 1) := by
  have both : ∀ᶠ i in l,
      0 ≤ 1-unionRate (z i) (q i)/((z i:ℝ)*q i) ∧
      1-unionRate (z i) (q i)/((z i:ℝ)*q i) ≤ (z i:ℝ)*q i := by
    filter_upwards [valid,positive] with i hi hp
    exact relative_error (z i) hi.1 hi.2 hp
  have vanish := squeeze_zero' (both.mono fun _ h => h.1) (both.mono fun _ h => h.2) small
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub vanish

end SteinerUnionRate
