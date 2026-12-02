import notes.Erdos559.SteinerPreparedCellEmbedding
import notes.Erdos559.SteinerInheritanceCanonicalParameters
import notes.Erdos559.SteinerInheritanceLocalTail
import notes.Erdos559.SteinerArmBudget

/-!
# Numerical budgets for embedding in prepared cells

The original cell order is used for the candidate and arm scalings.
The target order and the probability estimates use the ambient order.
Keeping these scales distinct avoids requiring the inheritance
accuracy to be chosen after the regularity cell fraction.
-/

open Filter
open scoped Topology

namespace SteinerPreparedCellNumeric

open SteinerInheritanceCanonicalParameters

noncomputable def targetSize (mu : ℝ) (N : ℕ) : ℕ :=
  ⌊mu*(N : ℝ)⌋₊

noncomputable def fullSize (theta : ℝ) (M : ℕ) (p : ℝ) : ℕ :=
  ⌊theta*(M : ℝ)*p/8⌋₊

/-- Multiplying the squared edge probability by the host order gives the common-neighbour scale. -/
theorem square_probability {delta : ℝ} {N : ℕ} (N0 : 0 < N) :
    (N : ℝ)*SteinerMatchingRates.probability delta N^2 = (N : ℝ)^(2*delta : ℝ) := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast N0
  unfold SteinerMatchingRates.probability
  calc
    _ = (N : ℝ)^(1 : ℝ)*(N : ℝ)^((delta-1/2)*2 : ℝ) := by
      rw [Real.rpow_one,Real.rpow_mul n0.le,Real.rpow_two]
    _ = _ := by
      rw [←Real.rpow_add n0]
      congr 1
      ring

theorem square_probability_le {delta p : ℝ} {N : ℕ} (N0 : 0 < N)
    (rate : SteinerMatchingRates.probability delta N ≤ p) :
    (N : ℝ)^(2*delta : ℝ) ≤ (N : ℝ)*p^2 := by
  rw [←square_probability N0]
  have q0 : 0 ≤ SteinerMatchingRates.probability delta N := by
    unfold SteinerMatchingRates.probability
    positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0 rate 2) (Nat.cast_nonneg _)

/-- Rounding the target, candidate and full-link sizes at one original
cell supplies the reserve and cell-room conditions. -/
theorem finite_shell (N M : ℕ) {p K theta eps kappa mu : ℝ}
    (p0 : 0 < p) (K0 : 0 < K) (theta0 : 0 < theta)
    (epsTheta : eps ≤ theta/8) (epsSmall : eps ≤ 1/160)
    (kappaSmall : kappa ≤ theta/128)
    (candidateLarge : 1 ≤ kappa*(M : ℝ)*p) (fullLarge : 64 ≤ theta*(M : ℝ)*p)
    (spareScale : 48*K ≤ theta*(M : ℝ)*p^2)
    (targetLarge : 2 ≤ mu*(N : ℝ)) (cutRoom : mu*(N : ℝ) ≤ theta*(M : ℝ)/128)
    (targetRoom : mu*(N : ℝ) ≤ (3/32:ℝ)*M) :
    let want := candidates kappa M p
    let full := fullSize theta M p
    let m := targetSize mu N
    0 < want ∧ 1 ≤ m ∧ (mu/2)*(N : ℝ) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ (1/4:ℝ)*((3/8:ℝ)*(M : ℝ)) ∧
      (m : ℝ) ≤ (1-4*eps)*((3/8:ℝ)*(M : ℝ)) ∧
      (want : ℝ) ≤ ((theta-3*eps)*p)/2*((3/8:ℝ)*(M : ℝ)) ∧
      (full : ℝ) ≤ ((theta-eps)*p)/4*(M : ℝ) ∧
      4*p*(m : ℝ) < ((full-want : ℕ) : ℝ) ∧
      want+3*(⌈K/p⌉₊-1) ≤ full := by
  let want := candidates kappa M p
  let full := fullSize theta M p
  let m := targetSize mu N
  let Z := (M : ℝ)*p
  have Z0 : 0 ≤ Z := by dsimp [Z]; positivity
  have MP := Nat.cast_nonneg (α := ℝ) M
  have q0 : 0 < want := Nat.ceil_pos.mpr (zero_lt_one.trans_le candidateLarge)
  have qUpper : (want : ℝ) ≤ 2*kappa*Z := by
    have r := Nat.ceil_lt_add_one (zero_le_one.trans candidateLarge)
    change (want : ℝ) < kappa*(M : ℝ)*p+1 at r
    dsimp [Z]
    linarith only [r,candidateLarge]
  have fUp : (full : ℝ) ≤ theta*Z/8 := by
    simpa only [full,fullSize,Z,mul_assoc] using (Nat.floor_le (by positivity : 0 ≤ theta*(M : ℝ)*p/8))
  have fLow : theta*Z/8 < (full : ℝ)+1 := by
    simpa only [full,fullSize,Z,mul_assoc] using Nat.lt_floor_add_one (theta*(M : ℝ)*p/8)
  have qSmall := (mul_le_mul_of_nonneg_right kappaSmall Z0)
  have gap : theta*Z/16 ≤ (full : ℝ)-want := by
    have big : 64 ≤ theta*Z := by simpa only [Z,mul_assoc] using fullLarge
    linarith only [fLow,qUpper,qSmall,big]
  have fit : want ≤ full := by
    exact_mod_cast (show (want : ℝ) ≤ full by linarith only [gap,mul_nonneg theta0.le Z0])
  have charge : theta*Z/16 ≤ ((full-want : ℕ) : ℝ) := by rwa [Nat.cast_sub fit]
  have mUp : (m : ℝ) ≤ mu*N := Nat.floor_le (by positivity)
  have mLow : mu*(N:ℝ) < (m : ℝ)+1 := Nat.lt_floor_add_one _
  have half : (mu/2)*(N:ℝ) ≤ m := by linarith only [mLow,targetLarge]
  have m1 : 1 ≤ m := by
    exact_mod_cast (show (1 : ℝ) ≤ m by linarith only [mLow,targetLarge])
  refine ⟨q0,m1,half,?_,?_,?_,?_,?_,?_⟩
  · linarith only [mUp,targetRoom]
  · have margin := mul_le_mul_of_nonneg_right epsSmall MP
    linarith only [mUp,targetRoom,margin,MP]
  · have spend := mul_le_mul_of_nonneg_right epsTheta Z0
    dsimp [Z] at qUpper qSmall spend
    nlinarith only [qUpper,qSmall,spend,mul_nonneg theta0.le (mul_nonneg MP p0.le)]
  · have spend := mul_le_mul_of_nonneg_right epsTheta Z0
    dsimp [Z] at fUp spend
    nlinarith only [fUp,spend,mul_nonneg theta0.le (mul_nonneg MP p0.le)]
  · have cost := mul_le_mul_of_nonneg_left (mUp.trans cutRoom) (by positivity : 0 ≤ 4*p)
    have positive : 0 < theta*Z := by dsimp [Z]; linarith only [fullLarge]
    dsimp [Z] at positive charge
    have charged : 4*p*(m : ℝ) < theta*(M : ℝ)*p/16 := by nlinarith only [cost,positive]
    exact charged.trans_le (by simpa only [mul_assoc] using charge)
  · have reservePos : 1 ≤ ⌈K/p⌉₊ := Nat.ceil_pos.mpr (div_pos K0 p0)
    have trunc : ((⌈K/p⌉₊-1 : ℕ) : ℝ) ≤ K/p := by
      rw [Nat.cast_sub reservePos,Nat.cast_one]
      linarith only [Nat.ceil_lt_add_one (div_nonneg K0.le p0.le)]
    have affordable : K/p ≤ theta*Z/48 := (div_le_iff₀ p0).mpr (by dsimp [Z]; nlinarith only [spareScale])
    have card : (3 : ℝ)*((⌈K/p⌉₊-1 : ℕ) : ℝ) ≤ ((full-want : ℕ) : ℝ) := by
      linarith only [trunc,affordable,charge]
    have natCard : 3*(⌈K/p⌉₊-1) ≤ full-want := by exact_mod_cast card
    omega


/-- The slice proportion is half the unrounded allocation. -/
noncomputable def sliceProportion (l : ℕ) : ℝ :=
  1/(8*((l+l+1 : ℕ) : ℝ))

noncomputable def sliceSize (l want : ℕ) : ℕ :=
  ⌊(want : ℝ)/(4*((l+l+1 : ℕ) : ℝ))⌋₊

noncomputable def armCoefficient (theta kappa : ℝ) (l M N : ℕ) : ℝ :=
  theta*sliceProportion l*kappa/8*(M : ℝ)/N

set_option maxHeartbeats 650000 in
/-- Allocating the slices from the original cell order lets the inherited
accuracy depend on the density and arm length. -/
theorem finite_slices (l M N want : ℕ) {p theta d eps kappa : ℝ}
    (N0 : 0 < N) (M0 : 0 < M) (p0 : 0 < p) (theta0 : 0 < theta) (kappa0 : 0 < kappa)
    (epsSmall : eps ≤ (sliceProportion l/2)/16)
    (epsDensity : eps ≤ theta*(sliceProportion l/2)/64)
    (dense : theta*p/2 ≤ d-eps*p)
    (wantLarge : 8*(l+l+1) ≤ want)
    (wantLower : kappa*(M : ℝ)*p ≤ want)
    (wantUpper : (want : ℝ) ≤ 2*kappa*(M : ℝ)*p) :
    let α := sliceProportion l
    let β := α/2
    let w := sliceSize l want
    let ell := armCoefficient theta kappa l M N
    0 < w ∧ eps < α ∧ α ≤ 1/2 ∧ eps < β ∧ β ≤ 1/2 ∧
      α*(want : ℝ) ≤ w ∧ (l+l+1)*w ≤ want ∧
      2*(eps/α) ≤ 1/4 ∧ 0 < d-eps*p ∧ (eps/α)*p ≤ (d-eps*p)/4 ∧
      0 < ell ∧ ell*(N : ℝ)*p^2 ≤ (d-eps*p)/2*w ∧
      2*(eps/α)*(w : ℝ) ≤ ell*(N : ℝ)*p/2 ∧
      β*(want : ℝ) ≤ (1-2*(eps/α))*((3/4:ℝ)*w) ∧
      β*(want : ℝ) + ((l+l+1)*w : ℕ) ≤ want ∧
      2*(eps/β) ≤ 1/4 ∧ (eps/β)*p ≤ (d-eps*p)/4 := by
  let S := (l+l+1 : ℕ)
  let α := sliceProportion l
  let β := α/2
  let w := sliceSize l want
  let ell := armCoefficient theta kappa l M N
  change eps ≤ β/16 at epsSmall
  change eps ≤ theta*β/64 at epsDensity
  have βeq : β = α/2 := rfl
  have S1 : (1 : ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by dsimp [S]; omega)
  have S0 : (0 : ℝ) < S := zero_lt_one.trans_le S1
  have α0 : 0 < α := by dsimp [α,sliceProportion,S] at *; positivity
  have β0 : 0 < β := by dsimp [β]; positivity
  have αSmall : α ≤ 1/8 := by
    change 1/(8*(S:ℝ)) ≤ 1/8
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [S1]
  have αRatio : 2*α*(S:ℝ) = 1/4 := by
    change 2*(1/(8*(S:ℝ)))*(S:ℝ) = 1/4
    field_simp
    ring
  have αNat : (8:ℝ)*α*(S:ℝ) = 1 := by linarith only [αRatio]
  have fraction : (want:ℝ)/(4*(S:ℝ)) = 2*α*want := by
    apply (div_eq_iff (by positivity)).mpr
    linear_combination -(want:ℝ) * (4*αRatio)
  have αw1 : 1 ≤ α*(want:ℝ) := by
    have large : (8:ℝ)*(S:ℝ) ≤ want := by exact_mod_cast wantLarge
    have h := mul_le_mul_of_nonneg_left large α0.le
    linarith only [h,αNat]
  have wup : (w:ℝ) ≤ 2*α*want := by
    rw [←fraction]
    exact Nat.floor_le (by positivity)
  have wlow : α*(want:ℝ) ≤ w := by
    have h : (want:ℝ)/(4*(S:ℝ)) < (w:ℝ)+1 := Nat.lt_floor_add_one _
    rw [fraction] at h
    linarith only [h,αw1]
  have w1 : 1 ≤ (w:ℝ) := αw1.trans wlow
  have w0 : 0 < w := by exact_mod_cast (zero_lt_one.trans_le w1)
  have reserved : ((S*w : ℕ):ℝ) ≤ (want:ℝ)/4 := by
    rw [Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_left wup S0.le
    calc
      _ ≤ (S : ℝ)*(2*α*want) := h
      _ = _ := by linear_combination (want:ℝ)*αRatio
  have reserve : S*w ≤ want := by
    exact_mod_cast (reserved.trans (by linarith only [Nat.cast_nonneg (α := ℝ) want] :
      (want:ℝ)/4 ≤ want))
  have epsβ : eps < β := by linarith only [epsSmall,β0]
  have epsα : eps < α := by linarith only [epsβ,α0,βeq]
  have ratioβ : eps/β ≤ 1/16 := (div_le_iff₀ β0).mpr (by linarith only [epsSmall])
  have ratioα : eps/α ≤ 1/16 := (div_le_iff₀ α0).mpr (by linarith only [epsSmall,βeq,α0])
  have ratioβD : eps/β ≤ theta/64 := (div_le_iff₀ β0).mpr (by linarith only [epsDensity])
  have ratioαD : eps/α ≤ theta/128 := (div_le_iff₀ α0).mpr (by rw [βeq] at epsDensity; nlinarith only [epsDensity])
  have dense0 : 0 < d-eps*p := (by positivity : 0 < theta*p/2).trans_le dense
  have θp0 : 0 ≤ theta*p := by positivity
  have αLimit : (eps/α)*p ≤ (d-eps*p)/4 := by
    nlinarith only [mul_le_mul_of_nonneg_right ratioαD p0.le,dense,θp0]
  have βLimit : (eps/β)*p ≤ (d-eps*p)/4 := by
    nlinarith only [mul_le_mul_of_nonneg_right ratioβD p0.le,dense,θp0]
  have m0 : (0:ℝ) < M := by exact_mod_cast M0
  have n0 : (0:ℝ) < N := by exact_mod_cast N0
  have e0 : 0 < ell := by dsimp [ell,armCoefficient]; positivity
  have arm : ell*(N:ℝ) = theta*α*kappa/8*M := by
    exact div_mul_cancel₀ _ (ne_of_gt n0)
  have wL : α*(kappa*(M:ℝ)*p) ≤ w :=
    (mul_le_mul_of_nonneg_left wantLower α0.le).trans wlow
  have wH : (w:ℝ) ≤ (2*α)*(2*kappa*(M:ℝ)*p) :=
    wup.trans (mul_le_mul_of_nonneg_left wantUpper (by positivity))
  have degree : ell*(N : ℝ)*p^2 ≤ (d-eps*p)/2*w := by
    rw [arm]
    have h := mul_le_mul_of_nonneg_left wL (by positivity : 0 ≤ theta*p/4)
    have h' := mul_le_mul_of_nonneg_right (by linarith only [dense] :
      theta*p/4 ≤ (d-eps*p)/2) (Nat.cast_nonneg w)
    have slack : 0 ≤ theta*α*kappa*(M:ℝ)*p^2 := by positivity
    nlinarith only [h,h',slack]
  have exit : 2*(eps/α)*(w:ℝ) ≤ ell*(N:ℝ)*p/2 := by
    rw [arm]
    have h := mul_le_mul_of_nonneg_right
      (show 2*(eps/α) ≤ theta/64 by linarith only [ratioαD]) (Nat.cast_nonneg w)
    have h' := mul_le_mul_of_nonneg_left wH (by positivity : 0 ≤ theta/64)
    nlinarith only [h,h']
  have endRoom : β*(want:ℝ) ≤ (1-2*(eps/α))*((3/4:ℝ)*w) := by
    have h := mul_le_mul_of_nonneg_right (show (3/4 : ℝ) ≤ 1-2*(eps/α) by
      linarith only [ratioα]) (by positivity : 0 ≤ (3/4:ℝ)*(w:ℝ))
    rw [βeq]
    nlinarith only [h,wlow,w1]
  have midRoom : β*(want:ℝ) + ((S*w : ℕ):ℝ) ≤ want := by
    have h := mul_le_mul_of_nonneg_right (show β ≤ 1/16 by linarith only [αSmall,βeq]) (Nat.cast_nonneg want)
    linarith only [h,reserved,Nat.cast_nonneg (α := ℝ) want]
  have halfα : α ≤ 1/2 := by linarith only [αSmall]
  have halfβ : β ≤ 1/2 := by linarith only [αSmall,βeq]
  have smallα : 2*(eps/α) ≤ 1/4 := by linarith only [ratioα]
  have smallβ : 2*(eps/β) ≤ 1/4 := by linarith only [ratioβ]
  exact ⟨w0,epsα,halfα,epsβ,halfβ,wlow,reserve,smallα,dense0,αLimit,e0,degree,
    exit,endRoom,midRoom,smallβ,βLimit⟩


/-- The probability and growth budgets hold for every arm coefficient above
one positive lower bound. -/
theorem eventually_arm {delta ellMin : ℝ} {l : ℕ} (ellMin0 : 0 < ellMin)
    (l4 : 4 ≤ l) (exponent : SteinerArmBudget.gain (l-1)/2 ≤ delta) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ ∀ p : ℝ, SteinerMatchingRates.probability delta N ≤ p →
      ∀ ell : ℝ, ellMin ≤ ell →
      96*Real.log N ≤ ell*(N : ℝ)*p^2 ∧
        ell*(N : ℝ)*p/2 ≤
          (ell*(N : ℝ)*p^2/(48*Real.log N))^(l-2)*(ell*(N : ℝ)*p^2) := by
  have K3 : 3 ≤ l-1 := by omega
  have index : l-1-1 = l-2 := by omega
  filter_upwards [SteinerArmBudget.eventually_nat_budgets K3 ellMin0
    (show 0 < ellMin/2 by positivity)] with N bounds
  have n1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by have := bounds.1; omega)
  refine ⟨bounds.1,fun p pLower ell larger => ?_⟩
  have tail : (N : ℝ)^(-SteinerArmBudget.decay (l-1)) ≤ p := by
    apply le_trans _ pLower
    unfold SteinerMatchingRates.probability
    apply Real.rpow_le_rpow_of_exponent_le n1.le
    linarith only [SteinerArmBudget.single_exponent K3,exponent]
  obtain ⟨prob,growth⟩ := bounds.2 p tail
  rw [index] at growth
  let X := (N:ℝ)*p^2
  let D := 48*Real.log N
  have p0 : 0 < p := (show 0 < SteinerMatchingRates.probability delta N by
    unfold SteinerMatchingRates.probability; positivity).trans_le pLower
  have X0 : 0 ≤ X := by dsimp [X]; positivity
  have D0 : 0 ≤ D := by dsimp [D]; positivity
  have ell0 : 0 < ell := ellMin0.trans_le larger
  have scaled := mul_le_mul_of_nonneg_right larger X0
  have ratio := div_le_div_of_nonneg_right scaled D0
  have growth' : ellMin*((N : ℝ)*p/2) ≤ ellMin*((ellMin*X/D)^(l-2)*X) := by
    simpa only [X,D,mul_assoc,div_eq_mul_inv,mul_left_comm,mul_comm] using growth
  have base : (N : ℝ)*p/2 ≤ (ellMin*X/D)^(l-2)*X :=
    le_of_mul_le_mul_left growth' ellMin0
  have last : (N : ℝ)*p/2 ≤ (ell*X/D)^(l-2)*X := base.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by dsimp [D]; positivity) ratio _) X0)
  constructor
  · have threshold : 96*Real.log N ≤ ellMin*X := by simpa only [X,mul_assoc] using prob
    simpa only [X,mul_assoc] using threshold.trans scaled
  · have result := mul_le_mul_of_nonneg_left last ell0.le
    simpa only [X,D,mul_assoc,div_eq_mul_inv,mul_left_comm,mul_comm] using result


/-- The target and reserve conditions hold uniformly over all cells whose
original order is at least the fixed fraction of the host order. -/
theorem eventually_shell {delta gamma theta kappa mu K : ℝ}
    (delta0 : 0 < delta) (gamma0 : 0 < gamma) (theta0 : 0 < theta) (kappa0 : 0 < kappa)
    (mu0 : 0 < mu) (cutRoom : mu ≤ theta*gamma/128)
    (targetRoom : mu ≤ (3/32:ℝ)*gamma) (l : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ ∀ p : ℝ, SteinerMatchingRates.probability delta N ≤ p →
      ∀ M : ℕ, gamma*(N : ℝ) ≤ M →
      let want := candidates kappa M p
      0 < M ∧ 0 < p ∧ 1 ≤ kappa*(M : ℝ)*p ∧
        64 ≤ theta*(M : ℝ)*p ∧ 48*K ≤ theta*(M : ℝ)*p^2 ∧
        2 ≤ mu*(N : ℝ) ∧ mu*(N : ℝ) ≤ theta*(M : ℝ)/128 ∧
        mu*(N : ℝ) ≤ (3/32:ℝ)*(M : ℝ) ∧
        8*(l+l+1) ≤ want ∧ kappa*(M:ℝ)*p ≤ want ∧
        (want:ℝ) ≤ 2*kappa*(M:ℝ)*p := by
  let S := (l+l+1 : ℕ)
  let A := (8:ℝ)*(S:ℝ)
  let B := max (64/(theta*gamma)) (A/(kappa*gamma))
  have A1 : 1 ≤ A := by
    have H : (1:ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by dsimp [S]; omega)
    dsimp [A]
    linarith only [H]
  have atTopN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have main := (tendsto_rpow_atTop (show 0 < delta+1/2 by linarith)).comp atTopN
  have square := (tendsto_rpow_atTop (show 0 < 2*delta by positivity)).comp atTopN
  filter_upwards [eventually_ge_atTop (2:ℕ),atTopN.eventually_ge_atTop (2/mu),
    main.eventually_ge_atTop B,square.eventually_ge_atTop (48*K/(theta*gamma))]
    with N N2 targetLarge steady squares
  refine ⟨N2, ?_⟩
  intro p pLower M cell
  let want := candidates kappa M p
  have N0 : 0 < N := by omega
  have n0 : (0:ℝ) < N := by exact_mod_cast N0
  have m0 : 0 < M := by exact_mod_cast ((mul_pos gamma0 n0).trans_le cell)
  have p0 : 0 < p := (show 0 < SteinerMatchingRates.probability delta N by
    unfold SteinerMatchingRates.probability; positivity).trans_le pLower
  change B ≤ (N:ℝ)^(delta+1/2:ℝ) at steady
  change 48*K/(theta*gamma) ≤ (N:ℝ)^(2*delta:ℝ) at squares
  rw [←SteinerInheritanceLocalTail.scaled_probability N0] at steady
  have steadyP := steady.trans (mul_le_mul_of_nonneg_left pLower n0.le)
  have squareP := squares.trans (square_probability_le N0 pLower)
  have degree := (div_le_iff₀ (mul_pos theta0 gamma0)).mp ((le_max_left _ _).trans steadyP)
  have cand := (div_le_iff₀ (mul_pos kappa0 gamma0)).mp ((le_max_right _ _).trans steadyP)
  have deeper := (div_le_iff₀ (mul_pos theta0 gamma0)).mp squareP
  have aRoom : A ≤ kappa*(M:ℝ)*p := by
    nlinarith only [cand,mul_le_mul_of_nonneg_left cell (by positivity : 0 ≤ kappa*p)]
  have qLower : kappa*(M:ℝ)*p ≤ (want:ℝ) := Nat.le_ceil _
  have alarge : 8*(l+l+1) ≤ want := by
    have h : (8:ℝ)*((l+l+1:ℕ):ℝ) ≤ want := aRoom.trans qLower
    exact_mod_cast h
  have qlarge : 1 ≤ kappa*(M:ℝ)*p := A1.trans aRoom
  have qUpper : (want:ℝ) ≤ 2*kappa*(M:ℝ)*p := by
    have r := Nat.ceil_lt_add_one (zero_le_one.trans qlarge)
    change (want : ℝ) < kappa*(M : ℝ)*p+1 at r
    linarith only [r,qlarge]
  refine ⟨m0,p0,qlarge,?_,?_,?_,?_,?_,alarge,qLower,qUpper⟩
  · nlinarith only [degree,mul_le_mul_of_nonneg_left cell (by positivity : 0 ≤ theta*p)]
  · nlinarith only [deeper,mul_le_mul_of_nonneg_left cell (by positivity : 0 ≤ theta*p^2)]
  · have h := (div_le_iff₀ mu0).mp targetLarge
    linarith only [h]
  · nlinarith only [mul_le_mul_of_nonneg_right cutRoom n0.le,
      mul_le_mul_of_nonneg_left cell (by positivity : 0 ≤ theta/128)]
  · nlinarith only [mul_le_mul_of_nonneg_right targetRoom n0.le,
      mul_le_mul_of_nonneg_left cell (by norm_num : (0:ℝ) ≤ 3/32)]

/-- Scalar inequalities for the regular pairs before and after the
preparation removes the covered and low-degree vertices. -/
theorem finite_regular_parameters {theta eps p : ℝ}
    (theta0 : 0 < theta) (eps0 : 0 < eps) (p0 : 0 < p)
    (epsTheta : eps ≤ theta/32) (epsSmall : eps ≤ 1/160) :
    eps < 1/4 ∧ 0 ≤ (theta-eps)*p ∧
      2*eps*p ≤ ((theta-eps)*p)/4 ∧ 40*eps ≤ 1/4 ∧
      0 < 4*eps ∧ 4*eps ≤ 1/2 ∧ 0 ≤ (theta-3*eps)*p ∧
      (4*eps)*p ≤ ((theta-3*eps)*p)/4 := by
  have h := mul_le_mul_of_nonneg_right epsTheta p0.le
  have z : 0 ≤ theta*p := by positivity
  exact ⟨by linarith only [epsSmall],by nlinarith only [h,z],
    by nlinarith only [h,z],by linarith only [epsSmall],by positivity,
    by linarith only [epsSmall],by nlinarith only [h,z],by nlinarith only [h,z]⟩


noncomputable def bankSize (nu : ℝ) (N : ℕ) (p : ℝ) : ℕ :=
  ⌊nu*(N : ℝ)*p^2⌋₊

/-- The fixed bank order fits into endpoint neighbourhoods in every large
cell. Here beta is the chosen candidate-slice fraction. -/
theorem finite_bank_margin (N M want : ℕ) {nu theta beta kappa gamma p d eps : ℝ}
    (nu0 : 0 ≤ nu) (theta0 : 0 < theta) (beta0 : 0 < beta) (kappa0 : 0 < kappa)
    (p0 : 0 < p) (coef : nu ≤ theta*beta*kappa*gamma/4)
    (cell : gamma*(N:ℝ) ≤ M) (wantLower : kappa*(M:ℝ)*p ≤ want)
    (dense : theta*p/2 ≤ d-eps*p) :
    (bankSize nu N p : ℝ) ≤ (d-eps*p)/2*(beta*(want:ℝ)) := by
  have B : (bankSize nu N p : ℝ) ≤ nu*(N:ℝ)*p^2 := Nat.floor_le (by positivity)
  have c := mul_le_mul_of_nonneg_right coef (by positivity : 0 ≤ (N:ℝ)*p^2)
  have scale := mul_le_mul_of_nonneg_left cell (by positivity : 0 ≤ theta*beta*kappa*p^2/4)
  have cand := mul_le_mul_of_nonneg_left wantLower (by positivity : 0 ≤ theta*beta*p/4)
  have d2 := mul_le_mul_of_nonneg_right (show theta*p/4 ≤ (d-eps*p)/2 by linarith only [dense])
    (by positivity : 0 ≤ beta*(want:ℝ))
  nlinarith only [B,c,scale,cand,d2]

noncomputable def bankEta (nu : ℝ) (k : ℕ) : ℝ :=
  nu/(32*((k : ℝ)+1))

noncomputable def bankDelta (nu : ℝ) (k : ℕ) : ℝ :=
  bankEta nu k/4

set_option maxHeartbeats 850000 in
/-- The bank concentration and capacity conditions hold for all sufficiently
large hosts if the number of banks beats the common-neighbour exponent. -/
theorem eventually_banks {deltaLow deltaHigh nu c mu : ℝ} (k : ℕ)
    (delta0 : 0 < deltaLow) (deltaHalf : deltaHigh < 1/2)
    (bankPower : 1 < 2*deltaLow*(k:ℝ))
    (nu0 : 0 < nu) (c0 : 0 < c) (cLeOne : c ≤ 1) (mu0 : 0 < mu) (muC : mu ≤ c/2)
    (cSmall : c ≤ bankDelta nu k*(bankEta nu k-2*bankDelta nu k)/64) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ ∀ p : ℝ, SteinerMatchingRates.probability deltaLow N ≤ p →
      p ≤ SteinerMatchingRates.probability deltaHigh N →
      let L := bankSize nu N p
      let m := targetSize mu N
      let η := bankEta nu k
      let δ := bankDelta nu k
      0 < η ∧ 0 < δ ∧ p ≤ 1 ∧ 2*δ < η ∧
        8 ≤ (η-2*δ)*(N:ℝ)*p^2 ∧
        c*(8/(η-2*δ))+p^2 ≤ δ/4 ∧
        (m:ℝ) < c*(N:ℝ) ∧
        c*(N:ℝ)*(8/(η-2*δ)/((N:ℝ)*p^2))^k ≤ 1 ∧
        η*(N:ℝ)*p^2 ≤ (L:ℝ)/(8*((k:ℝ)+1)) ∧
        (m:ℝ)*((N:ℝ)+1)*((k:ℝ)+1)*(2*Real.exp (-(L:ℝ)/(96*((k:ℝ)+1)))) < 1 := by
  let η := bankEta nu k
  let δ := bankDelta nu k
  let J := (k:ℝ)+1
  let g := η-2*δ
  let B := max (8/g) (2/nu)
  have J0 : 0 < J := by dsimp [J]; positivity
  have η0 : 0 < η := by dsimp [η,bankEta]; positivity
  have δeq : δ = η/4 := rfl
  have δ0 : 0 < δ := by rw [δeq]; positivity
  have g0 : 0 < g := by dsimp [g]; linarith only [δeq,η0]
  have coeff : 0 < nu/(768*J) := by positivity
  have atTopN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have square := (tendsto_rpow_atTop (show 0 < 2*deltaLow by positivity)).comp atTopN
  have logGrowth := atTopN.eventually ((isLittleO_log_rpow_atTop
    (show 0 < 2*deltaLow by positivity)).bound coeff)
  have bankGrowth := (tendsto_rpow_atTop
    (show 0 < 2*deltaLow*(k:ℝ)-1 by linarith)).comp atTopN
  have pDecay : Tendsto (fun N : ℕ => (N:ℝ)^(-(1/2-deltaHigh) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr deltaHalf)).comp atTopN
  have pSmall := pDecay.eventually (eventually_lt_nhds (show (0:ℝ) < min 1 (δ/8) by positivity))
  filter_upwards [eventually_ge_atTop (2:ℕ),atTopN.eventually_ge_atTop (4*J),
    square.eventually_ge_atTop B,bankGrowth.eventually_ge_atTop (c*(8/g)^k),logGrowth,pSmall]
    with N N2 many enough last logarithm pTiny
  refine ⟨N2,fun p pLower pUpper => ?_⟩
  let L := bankSize nu N p
  let m := targetSize mu N
  let X := (N:ℝ)*p^2
  have N0 : 0 < N := by omega
  have n0 : (0:ℝ) < N := by exact_mod_cast N0
  have n2 : (2:ℝ) ≤ N := by exact_mod_cast N2
  have n1 : (1:ℝ) < N := by linarith only [n2]
  have p0 : 0 < p := (show 0 < SteinerMatchingRates.probability deltaLow N by
    unfold SteinerMatchingRates.probability; positivity).trans_le pLower
  have X0 : 0 < X := by dsimp [X]; positivity
  have Xlower : (N:ℝ)^(2*deltaLow : ℝ) ≤ X := square_probability_le N0 pLower
  change B ≤ (N:ℝ)^(2*deltaLow : ℝ) at enough
  have enoughP := enough.trans Xlower
  have bScale : 8 ≤ g*(N:ℝ)*p^2 := by
    have H := (div_le_iff₀ g0).mp ((le_max_left _ _).trans enoughP)
    dsimp [X] at H
    nlinarith only [H]
  have sizeable : 2 ≤ nu*X := by
    have H := (div_le_iff₀ nu0).mp ((le_max_right _ _).trans enoughP)
    nlinarith only [H]
  have low : nu*X/2 ≤ (L:ℝ) := by
    have almost : nu*(N:ℝ)*p^2 < (L:ℝ)+1 := Nat.lt_floor_add_one _
    dsimp [X] at sizeable ⊢
    nlinarith only [sizeable,almost]
  have pBound : p < min 1 (δ/8) := by
    change (N:ℝ)^(-(1/2-deltaHigh):ℝ) < min 1 (δ/8) at pTiny
    apply pUpper.trans_lt
    unfold SteinerMatchingRates.probability
    rwa [show deltaHigh-1/2 = -(1/2-deltaHigh) by ring]
  have p1 : p ≤ 1 := (pBound.trans_le (min_le_left _ _)).le
  have cost : c*(8/g) ≤ δ/8 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ g0).mpr
    change c ≤ δ*g/64 at cSmall
    linarith only [cSmall]
  have small : c*(8/g)+p^2 ≤ δ/4 := by
    have pSquare : p^2 ≤ p := by nlinarith only [mul_le_mul_of_nonneg_right p1 p0.le]
    have p8 := pBound.trans_le (min_le_right _ _)
    linarith only [cost,pSquare,p8]
  have mUp : (m:ℝ) ≤ mu*(N:ℝ) := Nat.floor_le (by positivity)
  have first : (m:ℝ) < c*(N:ℝ) := by
    have h := mul_le_mul_of_nonneg_right muC n0.le
    have hc : 0 < c*(N:ℝ) := by positivity
    linarith only [mUp,h,hc]
  have tail : c*(N:ℝ)*(8/g/X)^k ≤ 1 := by
    rw [div_pow,←mul_div_assoc]
    apply (div_le_iff₀ (pow_pos X0 _)).mpr
    change c*(8/g)^k ≤ (N:ℝ)^(2*deltaLow*(k:ℝ)-1) at last
    rw [one_mul]
    calc
      _ = c*(8/g)^k*(N:ℝ) := by ring
      _ ≤ (N:ℝ)^(2*deltaLow*(k:ℝ)-1)*(N:ℝ) := mul_le_mul_of_nonneg_right last n0.le
      _ = ((N:ℝ)^(2*deltaLow : ℝ))^k := by
        rw [←Real.rpow_natCast ((N:ℝ)^(2*deltaLow : ℝ)) k,←Real.rpow_mul n0.le]
        conv_lhs => rhs; rw [←Real.rpow_one (N:ℝ)]
        rw [←Real.rpow_add n0]
        congr 1
        ring
      _ ≤ X^k := pow_le_pow_left₀ (Real.rpow_nonneg n0.le _) Xlower _
  have supply : η*X ≤ (L:ℝ)/(8*J) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have E : η*(8*J) = nu/4 := by
      dsimp [η,bankEta,J]
      field_simp
      ring
    calc
      _ = η*(8*J)*X := by ring
      _ = nu*X/4 := by rw [E]; ring
      _ ≤ _ := by linarith only [low,le_of_lt (mul_pos nu0 X0)]
  have split : (m:ℝ)*((N:ℝ)+1)*J*(2*Real.exp (-(L:ℝ)/(96*J))) < 1 := by
    have log0 := Real.log_nonneg n1.le
    change ‖Real.log (N:ℝ)‖ ≤ nu/(768*J)*‖(N:ℝ)^(2*deltaLow : ℝ)‖ at logarithm
    rw [Real.norm_of_nonneg log0,Real.norm_of_nonneg (Real.rpow_nonneg n0.le _)] at logarithm
    have logP := logarithm.trans (mul_le_mul_of_nonneg_left Xlower coeff.le)
    have logL : 384*J*Real.log N ≤ (L:ℝ) := by
      have E := (le_div_iff₀ (show 0 < 768*J by positivity)).mp
        (show Real.log N ≤ nu*X/(768*J) by rwa [div_mul_eq_mul_div] at logP)
      nlinarith only [E,low]
    have eSmall : Real.exp (-(L:ℝ)/(96*J)) ≤ 1/(N:ℝ)^4 := by
      have h := (le_div_iff₀ (show 0 < 96*J by positivity)).mpr
        (show 4*Real.log N*(96*J) ≤ (L:ℝ) by nlinarith only [logL])
      calc
        _ ≤ Real.exp (-(4 * Real.log (N:ℝ))) := Real.exp_le_exp.mpr (by
          rw [neg_div]; linarith only [h])
        _ = _ := by rw [Real.exp_neg,show (4:ℝ) = (4:ℕ) by norm_num,
          Real.exp_nat_mul,Real.exp_log n0,one_div]
    have mN : (m:ℝ) ≤ N := first.le.trans
      (mul_le_of_le_one_left n0.le cLeOne)
    have edge : (m:ℝ)*((N:ℝ)+1)*J*2 ≤ (N:ℝ)^3 := by
      calc
        _ ≤ (N:ℝ)*(2*(N:ℝ))*J*2 := by gcongr; linarith only [n2]
        _ = (N:ℝ)^2*(4*J) := by ring
        _ ≤ (N:ℝ)^2*(N:ℝ) := by gcongr
        _ = _ := by ring
    calc
      _ ≤ (N:ℝ)^3 * (1/(N:ℝ)^4) := by
        rw [←mul_assoc]
        exact mul_le_mul edge eSmall (Real.exp_nonneg _) (by positivity)
      _ < _ := by
        rw [mul_one_div]
        apply (div_lt_iff₀ (by positivity)).mpr
        rw [one_mul]
        exact (pow_lt_pow_right₀ n1 (by decide : (3:ℕ)<4))
  have gap : 2*δ < η := sub_pos.mp g0
  have supply' : η*(N:ℝ)*p^2 ≤ (L:ℝ)/(8*J) := by simpa only [X,mul_assoc] using supply
  exact ⟨η0,δ0,p1,gap,bScale,small,first,tail,supply',split⟩


/-- The probability and growth budgets for the local arm coefficient
hold simultaneously for all admissible cell sizes. -/
theorem eventually_arms_on_cells {delta gamma theta kappa : ℝ} {l : ℕ}
    (gamma0 : 0 < gamma) (theta0 : 0 < theta) (kappa0 : 0 < kappa)
    (l4 : 4 ≤ l) (exponent : SteinerArmBudget.gain (l-1)/2 ≤ delta) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ ∀ p : ℝ, SteinerMatchingRates.probability delta N ≤ p →
      ∀ M : ℕ, gamma*(N:ℝ) ≤ M →
      let ell := armCoefficient theta kappa l M N
      0 < ell ∧ 96*Real.log N ≤ ell*(N:ℝ)*p^2 ∧
        ell*(N:ℝ)*p/2 ≤
          (ell*(N:ℝ)*p^2/(48*Real.log N))^(l-2)*(ell*(N:ℝ)*p^2) := by
  let A := theta*sliceProportion l*kappa/8
  have A0 : 0 < A := by dsimp [A,sliceProportion]; positivity
  have ellMin0 : 0 < A*gamma := mul_pos A0 gamma0
  filter_upwards [eventually_arm ellMin0 l4 exponent] with N bounds
  refine ⟨bounds.1,fun p pLower M cell => ?_⟩
  let ell := armCoefficient theta kappa l M N
  have n0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by have := bounds.1; omega)
  have dominates : A*gamma ≤ ell := by
    change A*gamma ≤ A*(M:ℝ)/N
    apply (le_div_iff₀ n0).mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left cell A0.le
  exact ⟨ellMin0.trans_le dominates,bounds.2 p pLower _ dominates⟩

open scoped Classical in
/-- A single sampled host controls the arm cuts at every admissible local
cell size, with a quadratic decay bound on the failure mass. -/
theorem arm_failure_mass {V : Type} [Fintype V] (E : Finset (Sym2 V))
    {p gamma theta kappa : ℝ} (l : ℕ)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (Ntwo : 2 ≤ Fintype.card V)
    (rates : ∀ M : ℕ, gamma*(Fintype.card V:ℝ) ≤ M → M ≤ Fintype.card V →
      let ell := armCoefficient theta kappa l M (Fintype.card V)
      0 ≤ ell ∧ 96*Real.log (Fintype.card V) ≤ ell*(Fintype.card V:ℝ)*p^2) :
    FiniteBernoulli.eventMass E p (fun A => ¬ ∀ M : ℕ,
      gamma*(Fintype.card V:ℝ) ≤ M → M ≤ Fintype.card V →
        SteinerArmExpansionEvent.Good p (armCoefficient theta kappa l M (Fintype.card V)) A)
      ≤ 3/(Fintype.card V:ℝ)^2 := by
  classical
  let N := Fintype.card V
  let sizes : Finset ℕ := (Finset.range (N+1)).filter (fun M => gamma*(N:ℝ) ≤ (M:ℝ))
  let bad (M : ℕ) (A : Finset (Sym2 V)) :=
    ¬ SteinerArmExpansionEvent.Good p (armCoefficient theta kappa l M N) A
  have convertBad (A : Finset (Sym2 V)) : (¬ ∀ M : ℕ, gamma*(N:ℝ) ≤ M →
      M ≤ N → SteinerArmExpansionEvent.Good p (armCoefficient theta kappa l M N) A) →
      ∃ M ∈ sizes, bad M A := by
    intro hn
    by_contra absent
    apply hn
    intro M cell cap
    by_contra h
    exact absent ⟨M,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le cap),cell⟩,h⟩
  have fixed (M : ℕ) (hM : M ∈ sizes) :
      FiniteBernoulli.eventMass E p (bad M) ≤ 2/(N:ℝ)^3 := by
    obtain ⟨cap,cell⟩ := Finset.mem_filter.mp hM
    have hc : M ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp cap)
    obtain ⟨e0,rate⟩ := rates M cell hc
    exact SteinerArmExpansionEvent.failure_mass E p0 p1 e0 Ntwo rate
  have sizeCap : (sizes.card:ℝ) ≤ (N:ℝ)+1 := by
    have h : sizes.card ≤ N+1 :=
      (Finset.card_le_card (Finset.filter_subset ..)).trans_eq (Finset.card_range _)
    exact_mod_cast h
  have n2 : (2:ℝ) ≤ N := by exact_mod_cast Ntwo
  have n0 : (0:ℝ) < N := by linarith only [n2]
  calc
    _ ≤ FiniteBernoulli.eventMass E p (fun A => ∃ M ∈ sizes, bad M A) :=
      FiniteBernoulli.event_mono E p0 p1 (fun A _ => convertBad A)
    _ ≤ ∑ M ∈ sizes, FiniteBernoulli.eventMass E p (bad M) :=
      FiniteBernoulli.union_bound E p0 p1 _ _
    _ ≤ ∑ _M ∈ sizes, 2/(N:ℝ)^3 := Finset.sum_le_sum fixed
    _ = (sizes.card:ℝ)*(2/(N:ℝ)^3) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (3*(N:ℝ)/2)*(2/(N:ℝ)^3) := by
      exact mul_le_mul_of_nonneg_right (by linarith only [sizeCap,n2]) (by positivity)
    _ = _ := by
      change (3*(N:ℝ)/2)*(2/(N:ℝ)^3) = 3/(N:ℝ)^2
      field_simp


/-- The deletion cover fits into half of each original cell. -/
theorem finite_cover_budget (M : ℕ) {xi : ℝ} (xi0 : 0 ≤ xi) (xiSmall : xi ≤ 1/1764) :
    (((Fintype.card SteinerPreparedInheritedCells.Cell)^2*(2*cellSize xi M) : ℕ):ℝ)
      ≤ (1/2:ℝ)*(M:ℝ) := by
  have cardinality : Fintype.card SteinerPreparedInheritedCells.Cell = 21 := by
    norm_num [SteinerPreparedInheritedCells.Cell,SteinerPreparedInheritedCells.Label,
      Fintype.card_option,Fintype.card_prod]
  have h : (cellSize xi M:ℝ) ≤ xi*(M:ℝ) := Nat.floor_le (by positivity)
  have size := mul_le_mul_of_nonneg_right xiSmall (Nat.cast_nonneg (α := ℝ) M)
  rw [cardinality]
  push_cast
  norm_num
  linarith only [h,size]

/-- Fixed choices of arm length and bank depth exist for every
positive exponent improvement. -/
theorem exists_arm_and_bank_lengths {delta : ℝ} (delta0 : 0 < delta) :
    ∃ l k : ℕ, 4 ≤ l ∧ SteinerArmBudget.gain (l-1)/2 ≤ delta ∧ 1 < 2*delta*(k:ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(2*delta))
  have bank : 1 < 2*delta*(k:ℝ) := by
    have H := (div_lt_iff₀ (show 0 < 2*delta by positivity)).mp hk
    nlinarith only [H]
  let l := k+4
  have l4 : 4 ≤ l := by dsimp [l]; omega
  have idx₃ : (3:ℝ) ≤ (l-1:ℕ) := by exact_mod_cast (show 3 ≤ l-1 by omega)
  have D0 : 0 < 2*((l-1:ℕ):ℝ)-3 := by linarith only [idx₃]
  refine ⟨l,k,l4,?_,bank⟩
  unfold SteinerArmBudget.gain
  rw [div_div]
  apply (div_le_iff₀ (show 0 < (2*((l-1:ℕ):ℝ)-3)*2 by positivity)).mpr
  rw [Nat.cast_sub (show 1 ≤ l by omega),Nat.cast_one]
  have L : (l:ℝ) = (k:ℝ)+4 := by dsimp [l]; push_cast; rfl
  rw [L]
  nlinarith only [bank, delta0, mul_nonneg delta0.le (Nat.cast_nonneg (α := ℝ) k)]

/-- The two common-neighbour concentration thresholds follow uniformly
from a positive lower power-law rate. -/
theorem eventually_common {delta tau : ℝ} (delta0 : 0 < delta) (tau0 : 0 < tau) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ ∀ p : ℝ, SteinerMatchingRates.probability delta N ≤ p →
      8 ≤ tau*(N:ℝ)*p^2 ∧ 192*Real.log N ≤ tau^2*(N:ℝ)*p^2 := by
  have atTopN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have d0 : 0 < 2*delta := by positivity
  have square := (tendsto_rpow_atTop d0).comp atTopN
  have coeff : 0 < tau^2/192 := by positivity
  have logGrowth := atTopN.eventually ((isLittleO_log_rpow_atTop d0).bound coeff)
  filter_upwards [eventually_ge_atTop (2:ℕ),square.eventually_ge_atTop (8/tau),logGrowth]
    with N N2 big logarithm
  have N0 : 0 < N := by omega
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  refine ⟨N2,fun p pLower => ?_⟩
  have squareLower := square_probability_le N0 pLower
  have log0 := Real.log_nonneg n1
  change 8/tau ≤ (N:ℝ)^(2*delta : ℝ) at big
  change ‖Real.log (N:ℝ)‖ ≤ tau^2/192*‖(N:ℝ)^(2*delta : ℝ)‖ at logarithm
  rw [Real.norm_of_nonneg log0,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    at logarithm
  have H := (div_le_iff₀ tau0).mp (big.trans squareLower)
  have J := logarithm.trans (mul_le_mul_of_nonneg_left squareLower coeff.le)
  exact ⟨by nlinarith only [H],by nlinarith only [J]⟩

end SteinerPreparedCellNumeric
