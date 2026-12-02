import notes.Erdos559.SteinerMatchingRates

/-!
# Local exponential cost in sparse inheritance

The pair-witness exponent pays for the graph choices at the scale of
the original cell. The coefficient required of the witness rate does
not depend on the fraction of vertices in that cell.
-/

open Filter
open scoped Topology

namespace SteinerInheritanceLocalTail

theorem pair_cost {N M p kappa xi L rho : ℝ} {q m B : ℕ}
    (N0 : 0 < N) (M0 : 0 ≤ M) (p0 : 0 ≤ p) (kappa0 : 0 < kappa) (xi0 : 0 < xi)
    (logBound : 2*Real.log N ≤ q) (qLower : kappa*M*p ≤ q) (mLower : xi*M-1 ≤ m)
    (Bcap : (B : ℝ) ≤ 3*M^2*p)
    (rho0 : 0 ≤ rho) (rhoCap : rho ≤ Real.exp (-L*q))
    (Llarge : 1+(3*Real.log 2+1)/(xi*kappa) ≤ L) :
    (2 : ℝ)^B*(N^2*rho)^(m+1) ≤ Real.exp (-(p*M^2)) := by
  have log2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have coeff0 : 0 ≤ L-1 := by
    have pos : 0 ≤ (3*Real.log 2+1)/(xi*kappa) := by positivity
    linarith only [pos,Llarge]
  have coeff : 3*Real.log 2+1 ≤ (L-1)*(xi*kappa) := by
    apply (div_le_iff₀ (mul_pos xi0 kappa0)).mp
    linarith only [Llarge]
  have sq : Real.exp (2*Real.log N) = N^2 := by
    simpa only [Nat.cast_ofNat,Real.exp_log N0] using Real.exp_nat_mul (Real.log N) 2
  have base : N^2*rho ≤ Real.exp (-(L-1)*(q : ℝ)) := by
    calc
      _ ≤ N^2*Real.exp (-L*(q : ℝ)) := mul_le_mul_of_nonneg_left rhoCap (sq_nonneg N)
      _ = Real.exp (2*Real.log N + -L*(q : ℝ)) := by rw [Real.exp_add,sq]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [logBound])
  have powered := pow_le_pow_left₀ (mul_nonneg (sq_nonneg N) rho0) base (m+1)
  have two : (2 : ℝ)^B = Real.exp ((B : ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have many : (kappa*M*p)*(xi*M) ≤ (q : ℝ)*((m : ℝ)+1) :=
    mul_le_mul qLower (by linarith only [mLower]) (by positivity) (Nat.cast_nonneg _)
  have gain := mul_le_mul_of_nonneg_left many coeff0
  have outweigh := mul_le_mul_of_nonneg_right coeff (by positivity : 0 ≤ p*M^2)
  have paid := mul_le_mul_of_nonneg_right Bcap log2
  calc
    _ ≤ (2 : ℝ)^B*(Real.exp (-(L-1)*(q : ℝ)))^(m+1) :=
      mul_le_mul_of_nonneg_left powered (by positivity)
    _ = Real.exp ((B : ℝ)*Real.log 2+((m : ℝ)+1)*(-(L-1)*(q : ℝ))) := by
      rw [two,←Real.exp_nat_mul,Nat.cast_add,Nat.cast_one,←Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [gain,outweigh,paid])

theorem scaled_probability {delta : ℝ} {N : ℕ} (N0 : 0 < N) :
    (N : ℝ)*SteinerMatchingRates.probability delta N = (N : ℝ)^(delta+1/2 : ℝ) := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast N0
  unfold SteinerMatchingRates.probability
  calc
    _ = (N : ℝ)^(1 : ℝ)*(N : ℝ)^(delta-1/2 : ℝ) := by rw [Real.rpow_one]
    _ = (N : ℝ)^(1+(delta-1/2) : ℝ) := (Real.rpow_add n0 _ _).symm
    _ = _ := by congr 1; ring

set_option maxHeartbeats 850000 in
/-- Uniform local tail. The coefficient L pays the local graph cost.
The ambient size enters only in the eventual lower bound on the cell. -/
theorem eventually_local_tail {delta gamma kappa xi L : ℝ}
    (delta0 : 0 < delta) (gamma0 : 0 < gamma) (kappa0 : 0 < kappa) (xi0 : 0 < xi)
    (Llarge : 1+(3*Real.log 2+1)/(xi*kappa) ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∀ {M q m B : ℕ} {rho : ℝ},
      let p := SteinerMatchingRates.probability delta N
      gamma*(N : ℝ) ≤ (M : ℝ) → kappa*(M : ℝ)*p ≤ q → xi*(M : ℝ)-1 ≤ m →
      (B : ℝ) ≤ 3*(M : ℝ)^2*p → 0 ≤ rho → rho ≤ Real.exp (-L*(q : ℝ)) →
      Real.exp (-(p*(M : ℝ)^2)/6)+(2 : ℝ)^B*((N : ℝ)^2*rho)^(m+1) ≤
        2*Real.exp (-((Real.log 4+1)*(N : ℝ))) := by
  let c := Real.log 4+1
  let d := delta+1/2
  have c0 : 0 < c := by dsimp [c]; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
  have d0 : 0 < d := by dsimp [d]; linarith only [delta0]
  have gSq : 0 < gamma^2 := sq_pos_of_pos gamma0
  have casts : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have growing := (tendsto_rpow_atTop d0).comp casts
  have large := growing.eventually_ge_atTop (6*c/gamma^2)
  have coeff : 0 < kappa*gamma/2 := by positivity
  have little := casts.eventually ((isLittleO_log_rpow_atTop d0).bound coeff)
  filter_upwards [eventually_ge_atTop (2:ℕ),large,little] with N N2 big logarithm
  intro M q m B rho p Mlarge qLower mLower Bcap rho0 rhoCap
  have Npos : 0 < N := by omega
  have N0 : (0 : ℝ) < N := by exact_mod_cast Npos
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have p0 : 0 ≤ p := Real.rpow_nonneg N0.le _
  have fact : (N : ℝ)*p = (N : ℝ)^d := scaled_probability Npos
  change 6*c/gamma^2 ≤ (N : ℝ)^d at big
  change ‖Real.log (N : ℝ)‖ ≤ kappa*gamma/2*‖(N : ℝ)^d‖ at logarithm
  rw [Real.norm_of_nonneg (Real.log_nonneg N1),Real.norm_of_nonneg (Real.rpow_nonneg N0.le _),
    ←fact] at logarithm
  have first : 6*c ≤ ((N : ℝ)*p)*gamma^2 := (div_le_iff₀ gSq).mp (by rwa [fact])
  have firstN := mul_le_mul_of_nonneg_right first N0.le
  have larger := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg gamma0.le N0.le) Mlarge 2) p0
  have budget : 6*c*(N : ℝ) ≤ p*(M : ℝ)^2 := by nlinarith only [firstN,larger]
  have logScale := mul_le_mul_of_nonneg_left Mlarge (mul_nonneg kappa0.le p0)
  have logBound : 2*Real.log (N : ℝ) ≤ q := by nlinarith only [logarithm,logScale,qLower]
  have pairBound := pair_cost N0 (Nat.cast_nonneg (α := ℝ) M) p0 kappa0 xi0
    logBound qLower mLower Bcap rho0 rhoCap Llarge
  have major : c*(N : ℝ) ≤ p*(M : ℝ)^2 := by nlinarith only [budget,mul_nonneg c0.le N0.le]
  have one : Real.exp (-(p*(M : ℝ)^2)/6) ≤ Real.exp (-(c*(N : ℝ))) :=
    Real.exp_le_exp.mpr (by linarith only [budget])
  have two : (2 : ℝ)^B*((N : ℝ)^2*rho)^(m+1) ≤ Real.exp (-(c*(N : ℝ))) :=
    pairBound.trans (Real.exp_le_exp.mpr (neg_le_neg major))
  exact (add_le_add one two).trans_eq (by dsimp [c]; ring)

end SteinerInheritanceLocalTail
