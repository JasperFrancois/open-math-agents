import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Choose the prime block size after the regional cell width and clique size.
The matching loss is chosen below both the region and local-core margins.
-/

namespace SteinerHostBlockChoices

theorem choose_block_size (c t : ℕ) {ρ β μ γ : ℝ}
    (ρ0 : 0 < ρ) (β0 : 0 < β) (μ0 : 0 < μ) (γ0 : 0 < γ) :
    ∃ C : ℕ, C.Prime ∧ 15 ≤ C ∧ 2*(c:ℝ) ≤ ρ*(C:ℝ) ∧
      16 ≤ β^2*(C:ℝ)*μ ∧ 400 ≤ (C:ℝ)*μ ∧
      4*((t+t).choose t:ℝ) ≤ γ*(C:ℝ) := by
  let u := 2*(c:ℝ)/ρ
  let v := 16/(β^2*μ)
  let w := 400/μ
  let x := 4*((t+t).choose t:ℝ)/γ
  let cap := max 15 (max u (max v (max w x)))
  obtain ⟨m,hm⟩ := exists_nat_ge cap
  obtain ⟨C,mC,prime⟩ := Nat.exists_infinite_primes m
  have large : cap ≤ (C:ℝ) := hm.trans (by exact_mod_cast mC)
  have lower : (15:ℝ) ≤ C := (le_max_left _ _).trans large
  have uvwx : max u (max v (max w x)) ≤ (C:ℝ) := (le_max_right _ _).trans large
  have vwx : max v (max w x) ≤ (C:ℝ) := (le_max_right _ _).trans uvwx
  have wx : max w x ≤ (C:ℝ) := (le_max_right _ _).trans vwx
  have packs : 2*(c:ℝ) ≤ (C:ℝ)*ρ :=
    (div_le_iff₀ ρ0).mp ((le_max_left _ _).trans uvwx)
  have spread : 16 ≤ (C:ℝ)*(β^2*μ) :=
    (div_le_iff₀ (mul_pos (sq_pos_of_pos β0) μ0)).mp ((le_max_left _ _).trans vwx)
  have room : 400 ≤ (C:ℝ)*μ := (div_le_iff₀ μ0).mp ((le_max_left _ _).trans wx)
  have ramsey : 4*((t+t).choose t:ℝ) ≤ (C:ℝ)*γ :=
    (div_le_iff₀ γ0).mp ((le_max_right _ _).trans wx)
  exact ⟨C,prime,by exact_mod_cast lower,by simpa only [mul_comm] using packs,
    by simpa only [mul_assoc,mul_left_comm,mul_comm] using spread,room,
    by simpa only [mul_comm] using ramsey⟩

theorem choose_matching_loss {α γ : ℝ} (α0 : 0 < α) (γ0 : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ η ≤ α/4 ∧ 4*η < γ := by
  let η := min (1/2) (min (α/4) (γ/8))
  have η0 : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ηHalf : η ≤ 1/2 := min_le_left _ _
  have region : η ≤ α/4 := (min_le_right _ _).trans (min_le_left _ _)
  have core : η ≤ γ/8 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨η,η0,ηHalf,region,by linarith only [core,γ0]⟩

end SteinerHostBlockChoices
