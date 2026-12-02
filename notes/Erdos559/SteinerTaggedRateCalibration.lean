import notes.Erdos559.SteinerUnionRate
import notes.Erdos559.SteinerSampling
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Calibrating the tagged ambient sample

The ambient graph uses one exposure per tag. A cell uses one exposure
per edge of its biclique. Calibrating the former therefore determines
the latter, with a different exponent.
-/

open Finset SteinerUnionRate
open scoped BigOperators

namespace SteinerTaggedRateCalibration

/-- Per-tag probability that gives ambient union probability p over z tags. -/
noncomputable def tagRate (z : ℕ) (p : ℝ) : ℝ :=
  1 - (1 - p) ^ (1 / (z : ℝ))

theorem tagRate_mem {z : ℕ} (hz : 0 < z) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    tagRate z p ∈ Set.Ioo 0 1 := by
  have zpos : (0 : ℝ) < z := by exact_mod_cast hz
  have basePos : 0 < 1 - p := sub_pos.mpr p1
  have baseLt : 1 - p < 1 := sub_lt_self _ p0
  refine ⟨sub_pos.mpr (Real.rpow_lt_one basePos.le baseLt (by positivity)), ?_⟩
  exact sub_lt_self _ (Real.rpow_pos_of_pos basePos _)

/-- The exact activation rate for b independent entries of a cell pool.
For a C-by-C biclique, set b to C squared. -/
theorem activation_eq {z b : ℕ} {p : ℝ} (p1 : p ≤ 1) :
    unionRate b (tagRate z p) = 1 - (1 - p) ^ ((b : ℝ) / (z : ℝ)) := by
  have exponent : (b : ℝ) / (z : ℝ) = (1 / (z : ℝ)) * (b : ℝ) := by ring
  rw [exponent, Real.rpow_mul (sub_nonneg.mpr p1), Real.rpow_natCast]
  simp only [unionRate, tagRate, sub_sub_cancel]

theorem ambient_eq {z : ℕ} (hz : 0 < z) {p : ℝ} (p1 : p ≤ 1) :
    unionRate z (tagRate z p) = p := by
  have zpos : (0 : ℝ) < z := by exact_mod_cast hz
  rw [activation_eq p1, div_self zpos.ne', Real.rpow_one, sub_sub_cancel]

private theorem lower_union (z : ℕ) {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    (z : ℝ) * q * (1 - q) ^ z ≤ unionRate z q := by
  have geomLower : (z : ℝ) * (1 - q) ^ z ≤ RamseyBlockActivation.geom z q := by
    unfold RamseyBlockActivation.geom
    calc
      _ = ∑ _i ∈ Finset.range z, (1 - q) ^ z := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        pow_le_pow_of_le_one (sub_nonneg.mpr q1) (by linarith only [q0])
          (Finset.mem_range.mp hi).le
  calc
    _ = q * ((z : ℝ) * (1 - q) ^ z) := by ring
    _ ≤ q * RamseyBlockActivation.geom z q := mul_le_mul_of_nonneg_left geomLower q0
    _ = _ := (RamseyBlockActivation.activation_eq z q).symm

/-- The expected number of tags on an edge is between p and p/(1-p). -/
theorem mass_bounds {z : ℕ} (hz : 0 < z) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    p ≤ (z : ℝ) * tagRate z p ∧
      (z : ℝ) * tagRate z p ≤ p / (1 - p) := by
  let q := tagRate z p
  have mem := tagRate_mem hz p0 p1
  have eq : unionRate z q = p := ambient_eq hz p1.le
  have same : (1 - q) ^ z = 1 - p := by
    unfold unionRate at eq
    linarith only [eq]
  constructor
  · have key := sub_nonneg.mp (error_bounds z (q := q) mem.1.le mem.2.le).1
    exact (le_of_eq eq.symm).trans key
  · apply (le_div_iff₀ (sub_pos.mpr p1)).mpr
    have key := lower_union z (q := q) mem.1.le mem.2.le
    rw [same, eq] at key
    exact key

/-- For at most z cell entries, the activation is close to (b/z)p.
The two errors depend only on the small ambient probability p. -/
theorem activation_bounds {z b : ℕ} (hz : 0 < z) (hb : b ≤ z)
    {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    (1 - p) * ((b : ℝ) / (z : ℝ) * p) ≤ unionRate b (tagRate z p) ∧
      unionRate b (tagRate z p) ≤ ((b : ℝ) / (z : ℝ) * p) / (1 - p) := by
  let q := tagRate z p
  let factor := (b : ℝ) / (z : ℝ)
  have zpos : (0 : ℝ) < z := by exact_mod_cast hz
  have factor0 : 0 ≤ factor := by dsimp [factor]; positivity
  have mem := tagRate_mem hz p0 p1
  have mass := mass_bounds hz p0 p1
  have scale : factor * ((z : ℝ) * q) = (b : ℝ) * q := by
    dsimp [factor]
    field_simp [zpos.ne']
  have lowerLinear : factor * p ≤ (b : ℝ) * q :=
    (mul_le_mul_of_nonneg_left mass.1 factor0).trans_eq scale
  have upperLinear : (b : ℝ) * q ≤ (factor * p) / (1 - p) := by
    calc
      _ = factor * ((z : ℝ) * q) := scale.symm
      _ ≤ factor * (p / (1 - p)) := mul_le_mul_of_nonneg_left mass.2 factor0
      _ = _ := by ring
  have equal : (1 - q) ^ z = 1 - p := by
    have h : unionRate z q = p := ambient_eq hz p1.le
    unfold unionRate at h
    linarith only [h]
  have baseLower : 1 - p ≤ (1 - q) ^ b := by
    rw [← equal]
    exact pow_le_pow_of_le_one (sub_nonneg.mpr mem.2.le) (by linarith only [mem.1]) hb
  refine ⟨?_, ?_⟩
  · calc
      _ = (factor * p) * (1 - p) := by dsimp [factor]; ring
      _ ≤ (b : ℝ) * q * (1 - q) ^ b :=
        mul_le_mul lowerLinear baseLower (sub_nonneg.mpr p1.le)
          (mul_nonneg (Nat.cast_nonneg _) mem.1.le)
      _ ≤ _ := lower_union b mem.1.le mem.2.le
  · exact (sub_nonneg.mp (error_bounds b mem.1.le mem.2.le).1).trans upperLinear

end SteinerTaggedRateCalibration
