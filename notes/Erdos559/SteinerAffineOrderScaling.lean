import notes.Erdos559.SteinerSampling
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scaling affine orders to arbitrary target sizes

Use the least power of the fixed field order above the required
linear host size. The next order costs at most one fixed factor,
which an arbitrarily small increase in the bound's exponent absorbs.
-/

open Filter
open scoped Topology

namespace SteinerAffineOrderScaling

/-- The ceiling logarithm chooses an order in a bounded window. -/
theorem adjacent_orders {C M : ℕ} (C2 : 2 ≤ C) (M0 : 0 < M) :
    M ≤ C^Nat.clog C M ∧ C^Nat.clog C M < C*M := by
  have C1 : 1 < C := C2
  refine ⟨Nat.le_pow_clog C1 M,?_⟩
  by_cases large : 1 < M
  · have below := Nat.pow_pred_clog_lt_self C1 large
    have d0 := Nat.clog_pos C1 large
    have step : (Nat.clog C M).pred+1 = Nat.clog C M := Nat.succ_pred_eq_of_pos d0
    calc
      _ = C^(Nat.clog C M).pred*C := by rw [←pow_succ,step]
      _ < M*C := Nat.mul_lt_mul_of_pos_right below (by omega)
      _ = _ := Nat.mul_comm ..
  · have eq : M = 1 := by omega
    rw [eq,Nat.clog_one_right,pow_zero,Nat.mul_one]
    exact C1

/-- An affine host of uniformly sized blocks exists in the same window. -/
theorem affine_host_between {C M : ℕ} [Fact C.Prime] (M0 : 0 < M) :
    ∃ d : ℕ, M ≤ Fintype.card (Fin d → ZMod C) ∧
      Fintype.card (Fin d → ZMod C) < C*M ∧
      SteinerCut.PairDesign id (AffineSteiner.blocks (ZMod C) (Fin d → ZMod C)) ∧
      ∀ S ∈ AffineSteiner.blocks (ZMod C) (Fin d → ZMod C), S.card = C := by
  let d := Nat.clog C M
  have prime : C.Prime := Fact.out
  obtain ⟨lower,upper⟩ := adjacent_orders prime.two_le M0
  obtain ⟨design,uniform,order⟩ := AffineSteiner.prime_power_design C d
  exact ⟨d,order.symm ▸ lower,order.symm ▸ upper,design,uniform⟩

/-- Choosing the affine order above any fixed linear multiple of the
target size costs no exponent once there is a positive gap. -/
theorem eventually_scaled_power (C L : ℕ) (C2 : 2 ≤ C) (L0 : 0 < L)
    {a b : ℝ} (a0 : 0 ≤ a) (gap : a < b) :
    ∀ᶠ n : ℕ in atTop,
      let d := Nat.clog C (L*n)
      L*n ≤ C^d ∧ ((C^d : ℕ) : ℝ)^a ≤ (n : ℝ)^b := by
  let factor := (C : ℝ)*(L : ℝ)
  have f0 : 0 ≤ factor := by dsimp [factor]; positivity
  have grow := (tendsto_rpow_atTop (sub_pos.mpr gap)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have large := grow.eventually_ge_atTop (factor^a)
  filter_upwards [eventually_ge_atTop (1 : ℕ),large] with n n1 budget
  let d := Nat.clog C (L*n)
  have n0 : 0 < n := by omega
  have nPos : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨lower,upper⟩ := adjacent_orders C2 (Nat.mul_pos L0 n0)
  have cap : ((C^d : ℕ) : ℝ) ≤ factor*(n : ℝ) := by
    dsimp [factor,d]
    exact_mod_cast (upper.le.trans_eq (Nat.mul_assoc ..).symm)
  change factor^a ≤ (n : ℝ)^(b-a) at budget
  refine ⟨lower,?_⟩
  calc
    _ ≤ (factor*(n : ℝ))^a := Real.rpow_le_rpow (Nat.cast_nonneg _) cap a0
    _ = factor^a*(n : ℝ)^a := Real.mul_rpow f0 nPos.le
    _ ≤ (n : ℝ)^(b-a)*(n : ℝ)^a :=
      mul_le_mul_of_nonneg_right budget (Real.rpow_nonneg nPos.le _)
    _ = (n : ℝ)^((b-a)+a) := (Real.rpow_add nPos _ _).symm
    _ = _ := by rw [sub_add_cancel]

theorem tendsto_scaled_order (C L : ℕ) (C2 : 2 ≤ C) (L0 : 0 < L) :
    Tendsto (fun n : ℕ => C^Nat.clog C (L*n)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (max 1 b)] with n hn
  have n0 : 0 < n := (show 0 < 1 by decide).trans_le ((le_max_left 1 b).trans hn)
  have size : n ≤ L*n := by
    simpa only [one_mul] using Nat.mul_le_mul_right n (show 1≤L from L0)
  exact ((le_max_right 1 b).trans hn).trans
    (size.trans (adjacent_orders C2 (Nat.mul_pos L0 n0)).1)

end SteinerAffineOrderScaling
