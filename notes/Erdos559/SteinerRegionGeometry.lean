import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Choose a regional partition threshold and width after the regularity
tolerance, then choose a clique size above the resulting partition cap.
-/

open Filter

namespace SteinerRegionGeometry

theorem choose (cellBase : ℕ → ℕ) (neededClique threshold : ℕ)
    {α β : ℝ} (α0 : 0 < α) (β0 : 0 < β)
    (base0 : ∀ t : ℕ, 0 < t → 0 < cellBase t) :
    ∃ (t₀ c : ℕ) (μ cutCap : ℝ),
      0 < t₀ ∧ 42 ≤ β*(t₀:ℝ) ∧
      0 < μ ∧ 8*μ*(cellBase t₀:ℝ) ≤ α ∧
      0 < cutCap ∧ cutCap ≤ (1/(2*(cellBase t₀:ℝ)))*α ∧
      0 < c ∧ neededClique ≤ c ∧ 48*(cellBase t₀:ℝ)*(threshold:ℝ) ≤ c ∧
      ∀ᶠ N : ℕ in atTop, 8*(cellBase t₀:ℝ) ≤ α*(N:ℝ) ∧
        4*(cellBase t₀:ℝ) ≤ β*(N:ℝ) := by
  let t₀ : ℕ := ⌈42/β⌉₊+1
  have t₀0 : 0 < t₀ := by dsimp [t₀]; omega
  have tRound : 42/β ≤ (t₀:ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (show ⌈42/β⌉₊ ≤ t₀ by dsimp [t₀]; omega)
  have many : 42 ≤ β*(t₀:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ β0).mp tRound
  let B : ℝ := cellBase t₀
  have B0 : 0 < B := by
    change (0:ℝ) < (cellBase t₀:ℝ)
    exact_mod_cast base0 t₀ t₀0
  let μ := α/(8*(B+1))
  have μ0 : 0 < μ := by positivity
  have width : 8*μ*B ≤ α := by
    have equality : μ*(8*(B+1)) = α := div_mul_cancel₀ _ (by positivity)
    nlinarith only [equality,μ0]
  let cutCap := (1/(2*B))*α
  have cut0 : 0 < cutCap := by dsimp [cutCap]; positivity
  let c := 48*cellBase t₀*threshold+neededClique+1
  have c0 : 0 < c := by dsimp [c]; omega
  have cNeed : neededClique ≤ c := by dsimp [c]; omega
  have cWidth : 48*B*(threshold:ℝ) ≤ c := by
    change 48*(cellBase t₀:ℝ)*(threshold:ℝ) ≤ (c:ℝ)
    exact_mod_cast (show 48*cellBase t₀*threshold ≤ c by dsimp [c]; omega)
  refine ⟨t₀,c,μ,cutCap,t₀0,many,μ0,width,cut0,le_rfl,c0,cNeed,cWidth,?_⟩
  obtain ⟨N₀,large⟩ := exists_nat_ge (max (8*B/α) (4*B/β))
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have enough : max (8*B/α) (4*B/β) ≤ (N:ℝ) := large.trans (by exact_mod_cast hN)
  have left := (div_le_iff₀ α0).mp ((le_max_left (8*B/α) (4*B/β)).trans enough)
  have right := (div_le_iff₀ β0).mp ((le_max_right (8*B/α) (4*B/β)).trans enough)
  exact ⟨by simpa only [mul_comm] using left,by simpa only [mul_comm] using right⟩

end SteinerRegionGeometry
