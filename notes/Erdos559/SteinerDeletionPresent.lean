import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Quantitative accounting for the blocks available in a deletion-majority
subfamily of the activated matching layers.
-/

open Finset
open scoped BigOperators Classical

namespace SteinerDeletionPresent

theorem retained_blocks {I J : Type*} (L : Finset I) (labels : I → Finset J)
    (disjoint : (L : Set I).PairwiseDisjoint labels)
    {p n c θ z : ℝ} (n0 : 0 ≤ n) (c0 : 0 < c) (θ0 : 0 ≤ θ)
    (layerCount : p*n/(6*c) ≤ z) (majority : z/2 ≤ (L.card:ℝ))
    (each : ∀ i ∈ L, θ*n ≤ c*((labels i).card:ℝ)) :
    θ*p*n^2/12 ≤ ((L.biUnion labels).card:ℝ)*c^2 := by
  have count : (L.card:ℝ)*(θ*n) ≤ c*((L.biUnion labels).card:ℝ) := by
    rw [card_biUnion disjoint, Nat.cast_sum, mul_sum]
    calc
      _ = ∑ _i ∈ L, θ*n := by simp
      _ ≤ _ := sum_le_sum each
  have enough : p*n ≤ z*(6*c) := (div_le_iff₀ (by positivity : 0 < 6*c)).mp layerCount
  have more := mul_le_mul_of_nonneg_left majority (by positivity : 0 ≤ 12*c)
  have mass : p*n ≤ 12*c*(L.card:ℝ) := enough.trans (by nlinarith only [more])
  have combined := mul_le_mul_of_nonneg_right mass (mul_nonneg θ0 n0)
  have scaled := mul_le_mul_of_nonneg_left count (by positivity : 0 ≤ 12*c)
  nlinarith only [combined,scaled]

theorem exceptional_relative {p n c β α a blocks present bad : ℝ}
    (p0 : 0 ≤ p) (c0 : 0 < c) (β0 : 0 ≤ β) (α0 : 0 ≤ α)
    (designBlocks : blocks*c^2 ≤ 2*n^2)
    (retained : a*(p*n^2) ≤ present*c^2)
    (badCount : bad ≤ 2*p*β*blocks)
    (βcap : 4*β ≤ (α/32)*a) :
    bad ≤ (α/32)*present := by
  have b := mul_le_mul_of_nonneg_right badCount (sq_nonneg c)
  have design := mul_le_mul_of_nonneg_left designBlocks (by positivity : 0 ≤ 2*p*β)
  have scale := mul_le_mul_of_nonneg_right βcap (mul_nonneg p0 (sq_nonneg n))
  have retained' := mul_le_mul_of_nonneg_left retained (by positivity : 0 ≤ α/32)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos c0)
  nlinarith only [b,design,scale,retained']

end SteinerDeletionPresent
