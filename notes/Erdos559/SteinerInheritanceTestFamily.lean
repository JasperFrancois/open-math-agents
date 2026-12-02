import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Number of finite degree tests

The family of small test subsets in a sparse regularity inheritance
argument has negligible exponential cost at the power-law sparsity
threshold.
-/

open Filter
open scoped BigOperators Classical

namespace SteinerInheritanceTestFamily

variable {V : Type*}

noncomputable def tests (Y : Finset V) (s : ℕ) : Finset (Finset V) :=
  (Finset.range (2*s+1)).biUnion fun k => Y.powersetCard k

@[simp] theorem mem_tests {Y T : Finset V} {s : ℕ} :
    T ∈ tests Y s ↔ T ⊆ Y ∧ T.card ≤ 2*s := by
  constructor
  · intro ht
    obtain ⟨k, hk, hT⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨sub, rfl⟩ := Finset.mem_powersetCard.mp hT
    exact ⟨sub, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩
  · rintro ⟨sub, hT⟩
    exact Finset.mem_biUnion.mpr ⟨T.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hT),
      Finset.mem_powersetCard.mpr ⟨sub,rfl⟩⟩

/-- Count tests by their sizes and bound each fixed-size class. -/
theorem card_tests_le (Y : Finset V) (s N : ℕ) (N1 : 1 ≤ N) (room : Y.card ≤ N) :
    (tests Y s).card ≤ (2*s+1)*N^(2*s) := by
  unfold tests
  calc
    _ ≤ (Finset.range (2*s+1)).card * N^(2*s) := by
      apply Finset.card_biUnion_le_card_mul
      intro k hk
      have hk' : k ≤ 2*s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left room k).trans (Nat.pow_le_pow_right (by omega) hk'))
    _ = _ := by simp

/-- A logarithmic entropy margin absorbs the test family into a
single exponential in the candidate sample size. -/
theorem card_tests_le_two_pow (Y : Finset V) (s N q : ℕ) (N2 : 2 ≤ N)
    (room : Y.card ≤ N)
    (entropy : 4*(s:ℝ)*Real.log N ≤ (q:ℝ)*Real.log 2) :
    (tests Y s).card ≤ 2^q := by
  have NatBound : 2*s+1 ≤ 2^(2*s) := (2*s).lt_two_pow_self
  have Ntwo : (2:ℝ) ≤ N := by exact_mod_cast N2
  have Npos : (0:ℝ) < N := by linarith
  have logprod : Real.log (2*(N:ℝ)) ≤ 2*Real.log N := by
    rw [Real.log_mul (by norm_num) Npos.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) Ntwo]
  have comp : ((2*s : ℕ) : ℝ)*Real.log (2*(N:ℝ)) ≤ (q:ℝ)*Real.log 2 := by
    calc
      _ ≤ ((2*s : ℕ) : ℝ)*(2*Real.log N) :=
        mul_le_mul_of_nonneg_left logprod (Nat.cast_nonneg _)
      _ = 4*(s:ℝ)*Real.log N := by push_cast; ring
      _ ≤ _ := entropy
  have powers : (2*N)^(2*s) ≤ (2:ℕ)^q := by
    have realPowers : ((2:ℝ)*N)^(2*s) ≤ (2:ℝ)^q := by
      calc
        _ = Real.exp (((2*s : ℕ) : ℝ)*Real.log (2*(N:ℝ))) := by
          rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
        _ ≤ Real.exp ((q:ℝ)*Real.log 2) := Real.exp_le_exp.mpr comp
        _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    exact_mod_cast realPowers
  calc
    _ ≤ (2*s+1)*N^(2*s) := card_tests_le Y s N (by omega) room
    _ ≤ 2^(2*s)*N^(2*s) := Nat.mul_le_mul_right _ NatBound
    _ = (2*N)^(2*s) := (mul_pow ..).symm
    _ ≤ _ := powers

/-- The entropy margin holds uniformly throughout the sparse host regime.
The witness size may be the ceiling of a logarithmic sample budget. -/
theorem eventually_test_entropy {δ κ K : ℝ} (δpos : 0 < δ) (κpos : 0 < κ) (K0 : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ {p : ℝ} {s q : ℕ},
      (n:ℝ)^(-(1/2)+δ) ≤ p → p ≤ 1 →
      (s:ℝ) ≤ K*Real.log n/p+1 → κ*(n:ℝ)*p ≤ q →
      4*(s:ℝ)*Real.log n ≤ (q:ℝ)*Real.log 2 := by
  let c := κ * Real.log 2 / (4*K+4)
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have denom : 0 < 4*K+4 := by linarith
  have cpos : 0 < c := div_pos (mul_pos κpos log2) denom
  have loglittle := isLittleO_log_rpow_rpow_atTop (s := 2*δ) 2
    (by positivity : 0 < 2*δ)
  have realBound := (Asymptotics.isLittleO_iff.mp loglittle) cpos
  have natBound := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually realBound
  have loglarge := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [natBound, loglarge, eventually_ge_atTop (2:ℕ)] with n raw log1 n2
  intro p s q lower upper fit enough
  have npos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have ppos : 0 < p := (Real.rpow_pos_of_pos npos _).trans_le lower
  change 1 ≤ Real.log (n:ℝ) at log1
  have logpos : 0 < Real.log n := by linarith only [log1]
  have squareLog : (Real.log n)^2 ≤ c*(n:ℝ)^(2*δ) := by
    have logPow : Real.log (n:ℝ) ^ (2:ℝ) = Real.log (n:ℝ)^2 := by
      exact Real.rpow_natCast (Real.log (n:ℝ)) 2
    simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg logpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg npos.le _), logPow,
      Real.norm_of_nonneg (sq_nonneg _)] using raw
  have scale : (n:ℝ)^(2*δ) ≤ (n:ℝ)*p^2 := by
    have powers := pow_le_pow_left₀ (Real.rpow_nonneg npos.le _) lower 2
    calc
      _ = (n:ℝ)^(1+(-(1/2)+δ)*2 : ℝ) := by
        congr 1
        ring
      _ = (n:ℝ)*((n:ℝ)^(-(1/2)+δ : ℝ))^2 := by
        rw [Real.rpow_add npos, Real.rpow_one, Real.rpow_mul npos.le, Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_left powers npos.le
  have logScale : (4*K+4)*(Real.log n)^2 ≤ (κ*Real.log 2)*((n:ℝ)*p^2) := by
    calc
      _ ≤ (4*K+4)*(c*((n:ℝ)*p^2)) :=
        mul_le_mul_of_nonneg_left (squareLog.trans (mul_le_mul_of_nonneg_left scale cpos.le))
          denom.le
      _ = _ := by
        dsimp [c]
        field_simp [denom.ne']
  have multiplied := mul_le_mul_of_nonneg_right fit ppos.le
  have small : (s:ℝ)*p ≤ K*Real.log n+p := by
    calc
      _ ≤ (K*Real.log n/p+1)*p := multiplied
      _ = _ := by field_simp
  have pLog : p*Real.log n ≤ (Real.log n)^2 := by
    calc
      _ ≤ 1*Real.log n := mul_le_mul_of_nonneg_right upper logpos.le
      _ ≤ Real.log n*Real.log n := mul_le_mul_of_nonneg_right log1 logpos.le
      _ = _ := by ring
  apply (mul_le_mul_iff_left₀ ppos).mp
  calc
    (4*(s:ℝ)*Real.log n)*p = 4*((s:ℝ)*p)*Real.log n := by ring
    _ ≤ 4*(K*Real.log n+p)*Real.log n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left small (by norm_num)) logpos.le
    _ ≤ (4*K+4)*(Real.log n)^2 := by nlinarith only [pLog]
    _ ≤ (κ*Real.log 2)*((n:ℝ)*p^2) := logScale
    _ = (κ*(n:ℝ)*p)*(p*Real.log 2) := by ring
    _ ≤ (q:ℝ)*(p*Real.log 2) :=
      mul_le_mul_of_nonneg_right enough (mul_nonneg ppos.le log2.le)
    _ = _ := by ring

end SteinerInheritanceTestFamily

