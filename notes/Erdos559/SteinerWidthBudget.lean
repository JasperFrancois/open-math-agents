import notes.Erdos559.SteinerBothColourExtraction
import notes.Erdos559.SteinerPreparedCellNumeric

/-!
# Width parameters for the two colour callbacks

The candidate and arm sizes use the original cell width. The target and
bank sizes use the common host order. The same constructor applies to
both sparse draws throughout their common power window.
-/

open Filter
open scoped Topology
open SteinerPreparedCellNumeric SteinerInheritanceCanonicalParameters

namespace SteinerWidthBudget

noncomputable def armScale (theta kappa : ℝ) (l : ℕ) : ℝ :=
  theta*sliceProportion l*kappa/8

theorem armScale_pos {theta kappa : ℝ} (theta0 : 0 < theta) (kappa0 : 0 < kappa) (l : ℕ) :
    0 < armScale theta kappa l := by
  unfold armScale sliceProportion
  positivity

theorem density_of_standard {theta eta p : ℝ} (p0 : 0 ≤ p) (e : eta ≤ theta/3) :
    theta*p/2 ≤ (theta-eta/2)*p-eta*p ∧
      (theta-eta/2)*p ≤ theta*p-eta*p/2 := by
  have H := mul_le_mul_of_nonneg_right e p0
  exact ⟨by nlinarith only [H],by ring_nf; rfl⟩

set_option maxHeartbeats 850000 in
/-- All numerical fields of the extraction record hold for every
eligible original width and every probability in the window. The
density inputs express exactly what the graph extraction must supply. -/
theorem eventually_width_budget (l k minimum : ℕ) {deltaLow deltaHigh gamma theta kappa
      eps eta xi nu c mu K : ℝ}
    (delta0 : 0 < deltaLow) (deltaHalf : deltaHigh < 1/2)
    (gamma0 : 0 < gamma) (theta0 : 0 < theta) (kappa0 : 0 < kappa)
    (kappaSmall : kappa ≤ theta/128) (eps0 : 0 < eps)
    (epsTheta : eps ≤ theta/32) (epsSmall : eps ≤ 1/160)
    (eta0 : 0 < eta) (etaSmall : eta ≤ (sliceProportion l/2)/16)
    (etaDensity : eta ≤ theta*(sliceProportion l/2)/64)
    (xi0 : 0 ≤ xi) (xiSmall : xi ≤ 1/1764) (K0 : 0 < K)
    (mu0 : 0 < mu) (cutRoom : mu ≤ theta*gamma/128)
    (targetRoom : mu ≤ (3/32:ℝ)*gamma) (muC : mu ≤ c/2)
    (l4 : 4 ≤ l) (lengthRoom : l+l < minimum)
    (armExponent : SteinerArmBudget.gain (l-1)/2 ≤ deltaLow)
    (bankExponent : 1 < 2*deltaLow*(k:ℝ))
    (nu0 : 0 < nu) (nuCap : nu ≤ theta*(sliceProportion l/2)*kappa*gamma/4)
    (c0 : 0 < c) (cLeOne : c ≤ 1)
    (cSmall : c ≤ bankDelta nu k*(bankEta nu k-2*bankDelta nu k)/64) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ ∀ p : ℝ, SteinerMatchingRates.probability deltaLow N ≤ p →
      p ≤ SteinerMatchingRates.probability deltaHigh N →
      ∀ b : ℕ, gamma*(N:ℝ) ≤ b →
      ∀ d₀ d : ℝ, theta*p ≤ d₀ → theta*p/2 ≤ d-eta*p → d ≤ d₀-eta*p/2 →
      let want := fun M => candidates kappa M p
      let covers := cellSize xi
      let m := targetSize mu N
      0 < p ∧ p ≤ 1 ∧ 0 < b ∧ 1 ≤ m ∧ 0 < bankDelta nu k ∧
        Nonempty (SteinerBothColourExtraction.WidthBudget N b m minimum p eps eta d₀ d
          K (mu/2) (bankDelta nu k) (armScale theta kappa l) want covers) := by
  have shell := eventually_shell (K := 5*K/2) delta0 gamma0 theta0 kappa0 mu0 cutRoom targetRoom l
  have arms := eventually_arms_on_cells gamma0 theta0 kappa0 l4 armExponent
  have banks := eventually_banks k delta0 deltaHalf bankExponent nu0 c0 cLeOne mu0 muC cSmall
  filter_upwards [shell,arms,banks] with N shellEvent armEvent bankEvent
  refine ⟨shellEvent.1, ?_⟩
  intro p pLower pUpper b cell d₀ d baseDense dense inheritedMargin
  obtain ⟨b0,p0,candidateLarge,largeWidth,spareScale,targetLg,cutFit,targetFit,
    wantLarge,wantLower,wantUpper⟩ := shellEvent.2 p pLower b cell
  have N0 : 0 < N := by have := shellEvent.1; omega
  have epsTheta8 : eps ≤ theta/8 := by linarith only [epsTheta,theta0]
  have finiteSpare : 48*K ≤ theta*(b:ℝ)*p^2 := by linarith only [spareScale,K0]
  obtain ⟨wantPos,m1,usedLinear,targetFits,_,_,_,_,_⟩ :=
    finite_shell N b p0 K0 theta0 epsTheta8 epsSmall kappaSmall candidateLarge
      largeWidth finiteSpare targetLg cutFit targetFit
  obtain ⟨_,_,_,trimBudget,_,_,_,_⟩ :=
    finite_regular_parameters theta0 eps0 p0 epsTheta epsSmall
  obtain ⟨wp,alpha,alphaHalf,beta,betaHalf,sliceSize,poolRoom,small,densePos,trimRoom,
    _,armDegree,armExit,endRoom,midRoom,smallMid,trimRoomMid⟩ :=
    finite_slices l b N (candidates kappa b p) N0 b0 p0 theta0 kappa0 etaSmall etaDensity
      dense wantLarge wantLower wantUpper
  obtain ⟨_,_,armGrowth⟩ := armEvent.2 p pLower b cell
  obtain ⟨bankEta0,slack0,p1,bankGap,bankScale,bankSmall,bankFirst,bankLast,
    bankSupply,bankSplit⟩ := bankEvent.2 p pLower pUpper
  have posBeta : 0 < sliceProportion l/2 := eta0.trans beta
  have linkMargin := finite_bank_margin N b (candidates kappa b p) nu0.le theta0 posBeta
    kappa0 p0 nuCap cell wantLower dense
  have epsCharge := mul_le_mul_of_nonneg_right epsTheta p0.le
  have thetaP : 0 ≤ theta*p := by positivity
  have trimDensity : 19*eps*p ≤ d₀ := by nlinarith only [epsCharge,baseDense,thetaP]
  have baseHalf : theta*p/2 ≤ d₀-eps*p := by nlinarith only [epsCharge,baseDense,thetaP]
  have bR : (0:ℝ) ≤ b := Nat.cast_nonneg b
  have widthHalf := mul_le_mul_of_nonneg_right baseHalf bR
  have wantRoom : (candidates kappa b p:ℝ) ≤ (d₀-eps*p)*(b:ℝ)/20 := by
    have H := mul_le_mul_of_nonneg_right kappaSmall (mul_nonneg bR p0.le)
    have z : 0 ≤ theta*(b:ℝ)*p := by positivity
    nlinarith only [H,z,wantUpper,widthHalf]
  have roundLarge : 20 ≤ (d₀-eps*p)*(b:ℝ) := by
    nlinarith only [widthHalf,largeWidth]
  have reserveCharge : 60*K ≤ p*((d₀-eps*p)*(b:ℝ)) := by
    have H := mul_le_mul_of_nonneg_left widthHalf p0.le
    nlinarith only [H,spareScale]
  have targetCharge : 40*p*(targetSize mu N:ℝ) ≤ (d₀-eps*p)*(b:ℝ) := by
    have h : (targetSize mu N:ℝ) ≤ mu*(N:ℝ) := Nat.floor_le (by positivity)
    have H := mul_le_mul_of_nonneg_left (h.trans cutFit) (by positivity : 0 ≤ 40*p)
    have z : 0 ≤ theta*(b:ℝ)*p := by positivity
    nlinarith only [H,z,widthHalf]
  have lp : 2 ≤ l := by omega
  refine ⟨p0,p1,b0,m1,slack0,?_⟩
  exact ⟨{
    η0 := eta0
    inheritedMargin := inheritedMargin
    wantPos := wantPos
    coverBudget := finite_cover_budget b xi0 xiSmall
    trimBudget := by nlinarith only [trimBudget]
    trimDensity := trimDensity
    K0 := K0
    usedLinear := usedLinear
    wantRoom := wantRoom
    roundLarge := roundLarge
    reserveCharge := reserveCharge
    targetCharge := targetCharge
    targetRoom := by linarith only [targetFits]
    l := l
    w := SteinerPreparedCellNumeric.sliceSize l (candidates kappa b p)
    lp := lp
    lengthRoom := lengthRoom
    wp := wp
    α := sliceProportion l
    β := sliceProportion l/2
    alpha := alpha
    alphaHalf := alphaHalf
    beta := beta
    betaHalf := betaHalf
    sliceSize := sliceSize
    poolRoom := poolRoom
    small := small
    densePos := densePos
    trimRoom := trimRoom
    armDegree := armDegree
    armExit := armExit
    armGrowth := armGrowth
    endRoom := endRoom
    midRoom := midRoom
    smallMid := smallMid
    trimRoomMid := trimRoomMid
    L := bankSize nu N p
    k := k
    bankEta := bankEta nu k
    bankEta0 := bankEta0
    c := c
    c0 := c0.le
    linkMargin := linkMargin
    bankGap := bankGap
    bankScale := bankScale
    bankSmall := bankSmall
    bankFirst := bankFirst
    bankLast := bankLast
    bankSupply := bankSupply
    bankSplit := bankSplit }⟩


/-- Once a lower bound for the cell fraction is fixed, the bank,
target and reserve constants can be chosen in that order. The extra
target cap can come from the quantitative core embedding. -/
theorem exists_late_constants (l k : ℕ) {theta kappa gamma cap : ℝ}
    (theta0 : 0 < theta) (kappa0 : 0 < kappa) (gamma0 : 0 < gamma) (cap0 : 0 < cap) :
    ∃ nu c mu K : ℝ,
      0 < nu ∧ nu ≤ theta*(sliceProportion l/2)*kappa*gamma/4 ∧
      0 < bankDelta nu k ∧ bankDelta nu k ≤ 1 ∧
      0 < c ∧ c ≤ 1 ∧ c ≤ bankDelta nu k*(bankEta nu k-2*bankDelta nu k)/64 ∧
      0 < mu ∧ mu ≤ theta*gamma/128 ∧ mu ≤ (3/32:ℝ)*gamma ∧ mu ≤ c/2 ∧ mu ≤ cap ∧
      0 < K ∧ 6*(Real.log 4+1) ≤ K*(mu/2) := by
  let β := sliceProportion l/2
  have β0 : 0 < β := by dsimp [β,sliceProportion]; positivity
  let ν := min 1 (theta*β*kappa*gamma/4)
  have ν0 : 0 < ν := by dsimp [ν]; positivity
  have ν1 : ν ≤ 1 := min_le_left _ _
  let η := bankEta ν k
  let δ := bankDelta ν k
  have η0 : 0 < η := by dsimp [η,bankEta]; positivity
  have δeq : δ = η/4 := rfl
  have δ0 : 0 < δ := by rw [δeq]; positivity
  have δ1 : δ ≤ 1 := by
    have E : δ = ν/(128*((k:ℝ)+1)) := by
      change ν/(32*((k:ℝ)+1))/4 = _
      rw [div_div,show 32*((k:ℝ)+1)*4 = 128*((k:ℝ)+1) by ring]
    rw [E]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [ν1,Nat.cast_nonneg (α := ℝ) k]
  have gap : 0 < η-2*δ := by linarith only [δeq,η0]
  let c := min 1 (δ*(η-2*δ)/64)
  have c0 : 0 < c := by dsimp [c]; positivity
  let μ := min cap (min (theta*gamma/128) (min ((3/32:ℝ)*gamma) (c/2)))
  have μ0 : 0 < μ := by dsimp [μ]; positivity
  have μrest : μ ≤ min (theta*gamma/128) (min ((3/32:ℝ)*gamma) (c/2)) := min_le_right _ _
  have μrest' := μrest.trans (min_le_right _ _)
  let K := 12*(Real.log 4+1)/μ
  have log0 : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
  have K0 : 0 < K := by dsimp [K]; positivity
  have reserve : 6*(Real.log 4+1) ≤ K*(μ/2) := by
    have E : K*(μ/2) = 6*(Real.log 4+1) := by
      dsimp only [K]
      field_simp [μ0.ne']
      ring
    exact E.ge
  exact ⟨ν,c,μ,K,ν0,min_le_right _ _,δ0,δ1,c0,min_le_left _ _,min_le_right _ _,
    μ0,μrest.trans (min_le_left _ _),μrest'.trans (min_le_left _ _),
    μrest'.trans (min_le_right _ _),min_le_left _ _,K0,reserve⟩


/-- The inherited accuracy used for the slices also permits the
standard choice of density below the original cell density. -/
theorem inherited_accuracy_le_third (l : ℕ) {theta eta : ℝ} (theta0 : 0 < theta)
    (accuracy : eta ≤ theta*(sliceProportion l/2)/64) :
    eta ≤ theta/3 := by
  let S : ℕ := l+l+1
  have large : (1:ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by dsimp [S]; omega)
  have betaCap : sliceProportion l/2 ≤ 1 := by
    change 1/(8*(S:ℝ))/2 ≤ 1
    rw [div_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [large]
  have H := mul_le_mul_of_nonneg_left betaCap theta0.le
  linarith only [H,accuracy,theta0]

/-- Passing to an ambient order above a fixed multiple of the
target size makes the rounded target budget cover that size. -/
theorem exists_order_multiplier {mu : ℝ} (mu0 : 0 < mu) :
    ∃ L : ℕ, 0 < L ∧ ∀ n N : ℕ, L*n ≤ N → n ≤ targetSize mu N := by
  obtain ⟨L,hL⟩ := exists_nat_gt (1/mu)
  have big : 1 ≤ mu*(L:ℝ) := by
    have H := (div_lt_iff₀ mu0).mp hL
    nlinarith only [H]
  have L0 : 0 < L := by
    by_contra absent
    have : L = 0 := by omega
    norm_num [this] at big
  refine ⟨L,L0,fun n N cap => ?_⟩
  have capR : (L:ℝ)*(n:ℝ) ≤ N := by exact_mod_cast cap
  have h := mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α := ℝ) n)
  have M := mul_le_mul_of_nonneg_left capR mu0.le
  apply Nat.le_floor
  nlinarith only [h,M]

end SteinerWidthBudget
