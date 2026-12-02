import notes.Erdos559.SteinerInheritanceTestFamily
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Rounded sample sizes for sparse inheritance

The logarithmic entropy margin controls both the exceptional threshold
and the relative size of a witness in a linear cell. Keeping the ceiling
and floor errors explicit makes the final integer budgets usable.
-/

open Filter
open scoped Classical

namespace SteinerInheritanceIntegerParameters

noncomputable def witnessSize (K : ℝ) (N : ℕ) (p : ℝ) : ℕ :=
  ⌈K*Real.log N/p⌉₊

noncomputable def trialSize (N : ℕ) (p : ℝ) : ℕ :=
  ⌈42*Real.log N/p⌉₊

noncomputable def threshold (eta : ℝ) (q : ℕ) : ℕ :=
  ⌊eta^2*(q : ℝ)/16⌋₊

theorem trial_rounding (N : ℕ) {K p : ℝ} (Klarge : 86 ≤ K)
    (logOne : 1 ≤ Real.log N) (p0 : 0 < p) (p1 : p ≤ 1) :
    0 < trialSize N p ∧ 2 * trialSize N p ≤ witnessSize K N p := by
  let L := Real.log (N : ℝ)/p
  have one : 1 ≤ L := (le_div_iff₀ p0).mpr (by linarith only [logOne,p1])
  have lower : K*L ≤ (witnessSize K N p : ℝ) := by
    simpa only [witnessSize,L,mul_div_assoc] using Nat.le_ceil (K*Real.log (N : ℝ)/p)
  have upper : (trialSize N p : ℝ) < 42*L+1 := by
    have nonneg : 0 ≤ 42*Real.log (N : ℝ)/p := by
      exact div_nonneg (mul_nonneg (by norm_num) (by linarith only [logOne])) p0.le
    simpa only [trialSize,L,mul_div_assoc] using Nat.ceil_lt_add_one nonneg
  have boundK := mul_le_mul_of_nonneg_right Klarge (by linarith only [one] : 0 ≤ L)
  have twice : (2 : ℝ)*(trialSize N p : ℝ) ≤ witnessSize K N p := by
    linarith only [upper,lower,boundK,one]
  refine ⟨?_, by exact_mod_cast twice⟩
  apply Nat.ceil_pos.mpr
  exact div_pos (mul_pos (by norm_num) (by linarith only [logOne])) p0

/-- All finite floor bounds, including the density margin for removing
the exceptional vertices. -/
theorem threshold_rounding (q : ℕ) {eta p D : ℝ}
    (q0 : 0 < q) (eta0 : 0 < eta) (eta1 : eta ≤ 1) (p0 : 0 ≤ p)
    (Dlarge : 16/eta^2 ≤ D) :
    let h := threshold eta q
    h+1 ≤ q ∧
      (2*p)*(h : ℝ) ≤ (eta*p/8)*(eta*(q : ℝ)) ∧
      (q : ℝ) ≤ D*((h : ℝ)+1) := by
  let h := threshold eta q
  let H := eta^2*(q : ℝ)/16
  have H0 : 0 ≤ H := by dsimp [H]; positivity
  have floorUpper : (h : ℝ) ≤ H := Nat.floor_le H0
  have floorLower : H ≤ (h : ℝ)+1 := (Nat.lt_floor_add_one H).le
  have qpos : (0 : ℝ) < q := by exact_mod_cast q0
  have etaSq : eta^2 ≤ 1 := pow_le_one₀ eta0.le eta1
  have epos : 0 < eta^2 := sq_pos_of_pos eta0
  have part : H ≤ (q : ℝ)/16 := by
    dsimp [H]
    have h := mul_le_mul_of_nonneg_right etaSq qpos.le
    linarith only [h]
  have ltqR : (h : ℝ) < q := floorUpper.trans_lt (part.trans_lt (by linarith only [qpos]))
  have ltq : h < q := by exact_mod_cast ltqR
  refine ⟨ltq, ?_, ?_⟩
  · have cut := mul_le_mul_of_nonneg_left floorUpper (by positivity : 0 ≤ 2*p)
    dsimp [H] at cut
    nlinarith only [cut]
  · calc
      _ = (16/eta^2)*H := by dsimp [H]; field_simp [epos.ne']
      _ ≤ (16/eta^2)*((h : ℝ)+1) :=
        mul_le_mul_of_nonneg_left floorLower (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right Dlarge (by positivity)

set_option maxHeartbeats 850000 in
/-- Uniform eventual budgets over all admissible host probabilities,
candidate sizes and linear cell sizes. -/
theorem eventually_parameters {delta kappa K eta alpha beta D : ℝ}
    (delta0 : 0 < delta) (kappa0 : 0 < kappa) (Klarge : 86 ≤ K)
    (eta0 : 0 < eta) (eta1 : eta ≤ 1)
    (alpha0 : 0 < alpha) (beta0 : 0 < beta) (Dlarge : 16/eta^2 ≤ D) :
    ∀ᶠ N : ℕ in atTop, ∀ {p : ℝ} {q m : ℕ},
      (N : ℝ)^(-(1/2)+delta) ≤ p → p ≤ 1 →
      kappa*(N : ℝ)*p ≤ q → beta*(N : ℝ) ≤ m →
      let s := witnessSize K N p
      let r := trialSize N p
      let h := threshold eta q
      0 < p ∧ 0 < r ∧ 2*r ≤ s ∧ r ≤ h ∧ s ≤ h ∧ h+1 ≤ q ∧
        (2*p)*(h : ℝ) ≤ (eta*p/8)*(eta*(q : ℝ)) ∧
        (q : ℝ) ≤ D*((h : ℝ)+1) ∧ (s : ℝ) ≤ alpha*(m : ℝ) ∧
        4*(s : ℝ)*Real.log N ≤ (q : ℝ)*Real.log 2 := by
  have K0 : 0 ≤ K := by linarith only [Klarge]
  have entropyQ := SteinerInheritanceTestFamily.eventually_test_entropy delta0 kappa0 K0
  have entropyN := SteinerInheritanceTestFamily.eventually_test_entropy delta0 zero_lt_one K0
  have growing := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have epos : 0 < eta^2 := sq_pos_of_pos eta0
  have ab : 0 < 4*alpha*beta := by positivity
  have logOne := growing.eventually_ge_atTop (1 : ℝ)
  have logThreshold := growing.eventually_ge_atTop ((4*Real.log 2)/eta^2)
  have logCell := growing.eventually_ge_atTop (Real.log 2/(4*alpha*beta))
  filter_upwards [eventually_ge_atTop (2 : ℕ), entropyQ, entropyN, logOne, logThreshold, logCell]
    with N N2 entQ entN log1 logH logM
  intro p q m low high many cell
  change 1 ≤ Real.log (N : ℝ) at log1
  change (4*Real.log 2)/eta^2 ≤ Real.log (N : ℝ) at logH
  change Real.log 2/(4*alpha*beta) ≤ Real.log (N : ℝ) at logM
  let s := witnessSize K N p
  let r := trialSize N p
  let h := threshold eta q
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have p0 : 0 < p := (Real.rpow_pos_of_pos N0 _).trans_le low
  have q0 : 0 < q := by
    have pos : (0 : ℝ) < q := (show 0 < kappa*(N : ℝ)*p by positivity).trans_le many
    exact_mod_cast pos
  have logpos : 0 < Real.log N := by linarith only [log1]
  have top : (s : ℝ) ≤ K*Real.log N/p+1 := by
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ K*Real.log N/p)).le
  have entropy : 4*(s : ℝ)*Real.log N ≤ (q : ℝ)*Real.log 2 := entQ low high top many
  have hMargin := mul_le_mul_of_nonneg_right ((div_le_iff₀ epos).mp logH)
    (Nat.cast_nonneg (α := ℝ) q)
  have cut : (s : ℝ) ≤ eta^2*(q : ℝ)/16 := by
    apply le_of_mul_le_mul_right _ (show 0 < 4*Real.log N by positivity)
    nlinarith only [entropy,hMargin]
  have sh : s ≤ h := Nat.le_floor cut
  have ⟨r0,twice⟩ := trial_rounding N Klarge log1 p0 high
  have rh : r ≤ h := (show r ≤ 2*r by omega).trans (twice.trans sh)
  have pone : (1 : ℝ)*(N : ℝ)*p ≤ N := by
    simpa only [one_mul,mul_one] using mul_le_mul_of_nonneg_left high N0.le
  have en : 4*(s : ℝ)*Real.log N ≤ (N : ℝ)*Real.log 2 :=
    entN low high top pone
  have cellMargin := mul_le_mul_of_nonneg_right ((div_le_iff₀ ab).mp logM) N0.le
  have sn : (s : ℝ) ≤ alpha*beta*(N : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < 4*Real.log N by positivity)
    nlinarith only [en,cellMargin]
  have sm : (s : ℝ) ≤ alpha*(m : ℝ) := by
    have cmp := mul_le_mul_of_nonneg_left cell alpha0.le
    nlinarith only [sn,cmp]
  obtain ⟨hq,charge,cover⟩ := threshold_rounding q q0 eta0 eta1 p0.le Dlarge
  exact ⟨p0,r0,twice,rh,sh,hq,charge,cover,sm,entropy⟩

end SteinerInheritanceIntegerParameters
