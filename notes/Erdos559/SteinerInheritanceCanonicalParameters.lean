import notes.Erdos559.SteinerInheritanceIntegerParameters
import notes.Erdos559.SteinerInheritanceTestParameters
import notes.Erdos559.SteinerMatchingRates

/-!
# Canonical rounded budgets for sparse inheritance

The sampling probability is the one used by the Steiner host.
Candidate and edge budgets are rounded up and the linear cell size
is rounded down. The two logarithmic margins feed the finite
simultaneous-test bound without discarding the rounding errors.
-/

open Filter
open scoped Topology

namespace SteinerInheritanceCanonicalParameters

noncomputable def candidates (kappa : ℝ) (N : ℕ) (p : ℝ) : ℕ :=
  ⌈kappa*(N : ℝ)*p⌉₊

noncomputable def edgeBudget (N : ℕ) (p : ℝ) : ℕ :=
  ⌈2*(N : ℝ)^2*p⌉₊

noncomputable def cellSize (xi : ℝ) (N : ℕ) : ℕ :=
  ⌊xi*(N : ℝ)⌋₊

theorem probability_tendsto_zero {delta : ℝ} (delta1 : delta < 1/2) :
    Tendsto (SteinerMatchingRates.probability delta) atTop (𝓝 0) := by
  have pos : 0 < 1/2-delta := sub_pos.mpr delta1
  change Tendsto (fun n : ℕ => (n : ℝ)^(delta-1/2 : ℝ)) atTop (𝓝 0)
  simpa only [Function.comp_def,neg_sub] using
    (tendsto_rpow_neg_atTop pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem eventually_candidate_cap {delta kappa gamma : ℝ} (delta1 : delta < 1/2)
    (kappa0 : 0 < kappa) (gamma0 : 0 < gamma) :
    ∀ᶠ N : ℕ in atTop,
      let p := SteinerMatchingRates.probability delta N
      kappa*(N : ℝ)*p ≤ (candidates kappa N p : ℝ) ∧
        (candidates kappa N p : ℝ) ≤ gamma*N := by
  have pSmall := (probability_tendsto_zero delta1).eventually
    (gt_mem_nhds (show (0 : ℝ) < gamma/(2*kappa) by positivity))
  have Nlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2/gamma)
  filter_upwards [pSmall,Nlarge] with N hp hn
  let p := SteinerMatchingRates.probability delta N
  have p0 : 0 ≤ p := (SteinerMatchingRates.probability_mem delta1 N).1
  have threshold : 0 ≤ kappa*(N : ℝ)*p := by positivity
  have upper := Nat.ceil_lt_add_one threshold
  have lower := Nat.le_ceil (kappa*(N : ℝ)*p)
  change p < gamma/(2*kappa) at hp
  have h := (lt_div_iff₀ (show 0<2*kappa by positivity)).mp hp
  have hN := mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) N)
  have size := (div_le_iff₀ gamma0).mp hn
  refine ⟨lower,?_⟩
  change (candidates kappa N p : ℝ) ≤ gamma*N
  dsimp only [candidates]
  nlinarith only [hN,size,upper]

theorem edge_budget_bounds {delta : ℝ} (delta0 : 0 < delta) {N : ℕ} (N1 : 1 ≤ N) :
    let p := SteinerMatchingRates.probability delta N
    2*(N : ℝ)^2*p ≤ (edgeBudget N p : ℝ) ∧
      (edgeBudget N p : ℝ) ≤ 3*(N : ℝ)^2*p := by
  let p := SteinerMatchingRates.probability delta N
  have N1R : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have N0 : (0 : ℝ) < N := zero_lt_one.trans_le N1R
  have p0 : 0 ≤ p := Real.rpow_nonneg N0.le _
  have identity : (N : ℝ)^2*p = (N : ℝ)^(delta+3/2 : ℝ) := by
    dsimp [p,SteinerMatchingRates.probability]
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add N0]
    congr 1
    push_cast
    ring
  have large : 1 ≤ (N : ℝ)^2*p := by
    rw [identity]
    exact Real.one_le_rpow N1R (by linarith only [delta0])
  refine ⟨Nat.le_ceil _,?_⟩
  change (edgeBudget N p : ℝ) ≤ 3*(N : ℝ)^2*p
  have upper : (edgeBudget N p : ℝ) < 2*(N : ℝ)^2*p+1 :=
    Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(N : ℝ)^2*p)
  linarith only [large,upper]

theorem cell_bounds (xi : ℝ) (N : ℕ) (xi0 : 0 ≤ xi) :
    xi*(N : ℝ)-1 ≤ (cellSize xi N : ℝ) ∧ (cellSize xi N : ℝ) ≤ xi*N := by
  have lower := Nat.lt_floor_add_one (xi*(N : ℝ))
  have upper := Nat.floor_le (by positivity : 0 ≤ xi*(N : ℝ))
  refine ⟨?_,upper⟩
  change xi*(N : ℝ)-1 ≤ (⌊xi*(N : ℝ)⌋₊ : ℝ)
  linarith only [lower]

theorem trial_log (N : ℕ) {p : ℝ} (p0 : 0 < p) :
    42*Real.log N ≤ p*(SteinerInheritanceIntegerParameters.trialSize N p : ℝ) := by
  have c := (div_le_iff₀ p0).mp (Nat.le_ceil (42*Real.log (N : ℝ)/p))
  simpa only [SteinerInheritanceIntegerParameters.trialSize,mul_comm p] using c

/-- Both logarithmic tests follow from the same lower ceiling bound.
The size test uses `p ≤ 1`. The intersection test uses the sampled
expectation scaled by `p`. -/
theorem sampling_logs (N : ℕ) {p K eta : ℝ} (p0 : 0 < p) (p1 : p ≤ 1)
    (log0 : 0 ≤ Real.log N) (eta0 : 0 < eta) (Klarge : 24/(eta/1024)^2 ≤ K) :
    let s := SteinerInheritanceIntegerParameters.witnessSize K N p
    let z := eta/1024
    let g := eta/1024
    4*Real.log N ≤ z^2*(s : ℝ)/6 ∧ 4*Real.log N ≤ g^2*(3*(s : ℝ)*p)/6 := by
  let s := SteinerInheritanceIntegerParameters.witnessSize K N p
  let z := eta/1024
  have square : 0 < z^2 := by dsimp [z]; positivity
  have coeff : 24 ≤ K*z^2 := (div_le_iff₀ square).mp Klarge
  have logCoeff := mul_le_mul_of_nonneg_right coeff log0
  have take : K*Real.log N ≤ (s : ℝ)*p :=
    (div_le_iff₀ p0).mp (Nat.le_ceil (K*Real.log (N : ℝ)/p))
  have count : (s : ℝ)*p ≤ s := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left p1 (Nat.cast_nonneg (α := ℝ) s)
  have bothP := mul_le_mul_of_nonneg_right take square.le
  have bothS := mul_le_mul_of_nonneg_right (take.trans count) square.le
  change 4*Real.log N ≤ z^2*(s : ℝ)/6 ∧ 4*Real.log N ≤ z^2*(3*(s : ℝ)*p)/6
  constructor
  · nlinarith only [logCoeff,bothS]
  · nlinarith only [logCoeff,bothP,log0]

theorem sampling_failure (N : ℕ) (N2 : 2 ≤ N) {X p K eta : ℝ} (Xcap : X ≤ N)
    (p0 : 0 < p) (p1 : p ≤ 1) (eta0 : 0 < eta) (Klarge : 24/(eta/1024)^2 ≤ K) :
    let s := SteinerInheritanceIntegerParameters.witnessSize K N p
    let z := eta/1024
    let g := eta/1024
    2*Real.exp (-(z^2*(s : ℝ))/6) +
      X*(2*Real.exp (-(g^2*(3*(s : ℝ)*p))/6)) < 1 := by
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨size,links⟩ := sampling_logs N p0 p1 (Real.log_nonneg n1) eta0 Klarge
  exact SteinerInheritanceTestParameters.failure_budget
    (by exact_mod_cast N2 : (2 : ℝ) ≤ N) Xcap size links

theorem K_large {eta K : ℝ} (eta0 : 0 < eta) (eta1 : eta ≤ 1)
    (Klarge : 24/(eta/1024)^2 ≤ K) : 86 ≤ K := by
  have sq : 0 < (eta/1024)^2 := by positivity
  have K0 : 0 ≤ K := (div_nonneg (by norm_num) sq.le).trans Klarge
  have product := (div_le_iff₀ sq).mp Klarge
  have upper : (eta/1024)^2 ≤ (1/2 : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [eta1]) 2
  have cap := mul_le_mul_of_nonneg_left upper K0
  linarith only [product,cap]

set_option maxHeartbeats 850000 in
/-- Put the exact host rate and every canonical integer choice
together in one eventual statement. -/
theorem eventually_canonical {delta kappa gamma xi eta K : ℝ}
    (delta0 : 0 < delta) (delta1 : delta < 1/2)
    (kappa0 : 0 < kappa) (gamma0 : 0 < gamma) (xi0 : 0 < xi)
    (eta0 : 0 < eta) (Klarge : 24/(eta/1024)^2 ≤ K) :
    ∀ᶠ N : ℕ in atTop,
      let p := SteinerMatchingRates.probability delta N
      let q := candidates kappa N p
      let B := edgeBudget N p
      let m := cellSize xi N
      let s := SteinerInheritanceIntegerParameters.witnessSize K N p
      let r := SteinerInheritanceIntegerParameters.trialSize N p
      let z := eta/1024
      let g := eta/1024
      2 ≤ N ∧ (N : ℝ)^(-(1/2)+delta) ≤ p ∧ 0 < p ∧ p ≤ 1 ∧
        kappa*(N : ℝ)*p ≤ (q : ℝ) ∧ (q : ℝ) ≤ gamma*N ∧
        2*(N : ℝ)^2*p ≤ (B : ℝ) ∧ (B : ℝ) ≤ 3*(N : ℝ)^2*p ∧
        xi*(N : ℝ)-1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ xi*N ∧ (xi/2)*(N : ℝ) ≤ (m : ℝ) ∧
        42*Real.log N ≤ p*(r : ℝ) ∧
        4*Real.log N ≤ z^2*(s : ℝ)/6 ∧ 4*Real.log N ≤ g^2*(3*(s : ℝ)*p)/6 := by
  have candidateCap := eventually_candidate_cap delta1 kappa0 gamma0
  have largeCell := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2/xi)
  filter_upwards [eventually_ge_atTop (2 : ℕ),candidateCap,largeCell] with N N2 cb lc
  let p := SteinerMatchingRates.probability delta N
  have pLower : (N : ℝ)^(-(1/2)+delta) ≤ p := by
    simp [p,SteinerMatchingRates.probability,sub_eq_add_neg,add_comm]
  have N0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have p0 : 0 < p := Real.rpow_pos_of_pos N0 _
  have p1 : p ≤ 1 := (SteinerMatchingRates.probability_mem delta1 N).2
  have n1 : 1 ≤ N := by omega
  have log0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast n1)
  have ⟨loB,hiB⟩ := edge_budget_bounds delta0 n1
  have ⟨loC,hiC⟩ := cell_bounds xi N xi0.le
  have lcell : 2 ≤ (N : ℝ)*xi := (div_le_iff₀ xi0).mp lc
  have halfCell : (xi/2)*(N : ℝ) ≤ (cellSize xi N : ℝ) := by
    nlinarith only [lcell,loC]
  have ⟨sLog,pLog⟩ := sampling_logs N p0 p1 log0 eta0 Klarge
  exact ⟨N2,pLower,p0,p1,cb.1,cb.2,loB,hiB,loC,hiC,halfCell,trial_log N p0,sLog,pLog⟩

end SteinerInheritanceCanonicalParameters
