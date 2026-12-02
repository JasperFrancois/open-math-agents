import notes.Erdos559.SteinerInheritanceCanonicalParameters
import notes.Erdos559.SteinerInheritanceLocalTail

/-!
The sampling probability is global, but the canonical candidate,
edge, and cover counts depend on the size of the particular cut.
-/

open Filter
open scoped Topology

namespace SteinerInheritanceLocalParameters

open SteinerInheritanceCanonicalParameters

/-- Uniform rounded budgets for every sufficiently large local cell. -/
theorem eventually_parameters {delta gamma kappa xi : ℝ} (delta0 : 0 < delta)
    (delta1 : delta < 1/2) (gamma0 : 0 < gamma) (kappa0 : 0 < kappa) (xi0 : 0 < xi) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, gamma*(N : ℝ) ≤ (M : ℝ) →
      let p := SteinerMatchingRates.probability delta N
      let q := candidates kappa M p
      let B := edgeBudget M p
      let m := cellSize xi M
      2 ≤ M ∧ kappa*(M : ℝ)*p ≤ (q : ℝ) ∧ q ≤ M ∧
        2*(M : ℝ)^2*p ≤ (B : ℝ) ∧ (B : ℝ) ≤ 3*(M : ℝ)^2*p ∧
        xi*(M : ℝ)-1 ≤ (m : ℝ) := by
  have casts : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have pSmall := (probability_tendsto_zero delta1).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1/(2*kappa) by positivity))
  have Nlarge := casts.eventually_ge_atTop (2/gamma)
  have gsq : 0 < gamma^2 := sq_pos_of_pos gamma0
  have power := ((tendsto_rpow_atTop (show 0<delta+1/2 by linarith)).comp casts).eventually_ge_atTop
    (1/gamma^2)
  filter_upwards [eventually_ge_atTop (2 : ℕ),pSmall,Nlarge,power] with N N2 hp hN hpN
  intro M localSize
  let p := SteinerMatchingRates.probability delta N
  let q := candidates kappa M p
  let B := edgeBudget M p
  let m := cellSize xi M
  have p0 : 0 ≤ p := (SteinerMatchingRates.probability_mem delta1 N).1
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have M2R : (2 : ℝ) ≤ M := by
    have threshold := (div_le_iff₀ gamma0).mp hN
    have scaled : (2 : ℝ) ≤ gamma*N := by simpa only [mul_comm] using threshold
    exact scaled.trans localSize
  have M2 : 2 ≤ M := by exact_mod_cast M2R
  change p < 1/(2*kappa) at hp
  have small := (lt_div_iff₀ (show 0<2*kappa by positivity)).mp hp
  have qSmall : kappa*(M : ℝ)*p ≤ (M : ℝ) := by
    have scaled := mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg (α := ℝ) M)
    nlinarith only [scaled,Nat.cast_nonneg (α := ℝ) M]
  have qCap : q ≤ M := Nat.ceil_le.mpr qSmall
  have qLower : kappa*(M : ℝ)*p ≤ (q : ℝ) := Nat.le_ceil _
  change 1/gamma^2 ≤ (N : ℝ)^(delta+1/2 : ℝ) at hpN
  rw [←SteinerInheritanceLocalTail.scaled_probability (show 0<N by omega)] at hpN
  have rare := (div_le_iff₀ gsq).mp hpN
  have one := mul_le_mul_of_nonneg_right rare (Nat.cast_nonneg (α := ℝ) N)
  have localSq := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ gamma*(N : ℝ)) localSize 2) p0
  have large : 1 ≤ (M : ℝ)^2*p := by nlinarith only [one,localSq,N1]
  have lowB : 2*(M : ℝ)^2*p ≤ (B : ℝ) := Nat.le_ceil _
  have topB : (B : ℝ) < 2*(M : ℝ)^2*p+1 :=
    Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(M : ℝ)^2*p)
  exact ⟨M2,qLower,qCap,lowB,by linarith only [topB,large],(cell_bounds xi M xi0.le).1⟩

end SteinerInheritanceLocalParameters
