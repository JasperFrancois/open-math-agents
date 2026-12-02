import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Rounding the linear region sizes, matching-loss allowance and target
size leaves the required strict fraction margins for all large orders.
-/

open Filter

namespace SteinerHostSizeThresholds

theorem eventually_ceil_bounds {α β : ℝ} (α0 : 0 ≤ α) (gap : α < β) :
    ∀ᶠ n : ℕ in atTop, α*(n:ℝ) ≤ (⌈α*(n:ℝ)⌉₊:ℝ) ∧
      (⌈α*(n:ℝ)⌉₊:ℝ) ≤ β*(n:ℝ) := by
  obtain ⟨N,Nbig⟩ := exists_nat_ge (1/(β-α))
  filter_upwards [eventually_ge_atTop N] with n hn
  have large : 1/(β-α) ≤ (n:ℝ) := Nbig.trans (by exact_mod_cast hn)
  have room := (div_le_iff₀ (sub_pos.mpr gap)).mp large
  have ceil := Nat.ceil_lt_add_one (mul_nonneg α0 (Nat.cast_nonneg n))
  exact ⟨Nat.le_ceil _,by nlinarith only [room,ceil]⟩

theorem eventually_loss_room {η γ : ℝ} (η0 : 0 ≤ η) (gap : η < γ/4) :
    ∀ᶠ n : ℕ in atTop, 4*(⌈η*(n:ℝ)⌉₊:ℝ) ≤ γ*(n:ℝ) := by
  filter_upwards [eventually_ceil_bounds η0 gap] with n h
  have bound := mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ) ≤ 4)
  linarith only [bound]

theorem eventually_target_floor {μ : ℝ} (μ0 : 0 < μ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊μ*(n:ℝ)⌋₊ ∧
      ∀ k : ℕ, (k:ℝ) ≤ μ*(n:ℝ) → k ≤ ⌊μ*(n:ℝ)⌋₊ := by
  obtain ⟨N,Nbig⟩ := exists_nat_ge (1/μ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have large : 1/μ ≤ (n:ℝ) := Nbig.trans (by exact_mod_cast hn)
  have room : (1:ℝ) ≤ μ*(n:ℝ) := by
    have := (div_le_iff₀ μ0).mp large
    simpa [mul_comm] using this
  exact ⟨Nat.le_floor (by simpa using room),fun k fits => Nat.le_floor fits⟩

end SteinerHostSizeThresholds
