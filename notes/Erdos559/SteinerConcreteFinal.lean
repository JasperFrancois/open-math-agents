import notes.Erdos559.SteinerConcreteNumerics
import notes.Erdos559.SteinerAssembleAffine
import notes.Erdos559.SteinerCanonicalDeletionSelection
import notes.Erdos559.SteinerHostSizeThresholds

/-! Concrete parameters for the affine Ramsey host. -/
section SteinerAssembleAffineSelection

/-
# Selection from a canonical activation on an affine order

The affine base sequence stores the robust witness used to produce the
selected blocks. Transport the activation along that recorded equality.
-/

open Finset SimpleGraph
open SteinerAffineBaseInputs SteinerCanonicalHostPacking SteinerDeletionLayerRate
open SteinerHostColourAssembly SteinerSelectedLayerHost

namespace SteinerAssembleAffine

/-- Pack the canonical activation with the robust witness of the same selected blocks. -/
theorem Selection.of_canonical {C d m : ℕ} [Fact C.Prime] {δ ηMatch : ℝ}
    (P : CallbackData C (C^d) (layerCount C δ (C^d)) m δ ηMatch)
    {selected : Finset (Finset (Fin (C^d)))}
    (base : BaseWitness C d δ P.γBaseUpper ηMatch P.θ P.βBase P.ρ
      (fun E => ¬P.bothAmbient E) (fun E => ¬P.baseAmbient E))
    (same : selected = base.packing.selected)
    (R : Reindexed selected C (layerCount C δ (C^d)) δ ηMatch)
    (A : Finset (Fin (layerCount C δ (C^d)) × Finset (Finset (Fin (C^d)))))
    (supported : A ⊆ R.packing.activations)
    (good : GoodActivation R.packing δ P.γLayerUpper P.βLayer P.test
      (SteinerCanonicalDenseEvents.Good R P.γMono P.βMono P.βLayer P.μLayer
        (3 * coreWidth P.minimum + 2) (coreWidth P.minimum)) A)
    (draws : ∀ red : SimpleGraph (Fin (C^d)), red ≤ R.packing.host A →
      ∃ draw, Compatible R.packing A (layerThinning C (C^d)) P.εLayer
        (SteinerDensifierRed.paperTau P.groups (3 * P.βLayer) 1) P.μLayer P.layerAmbient red draw) :
    Nonempty (Selection P) := by
  subst selected
  exact ⟨⟨base, R, A, supported, good, draws⟩⟩

end SteinerAssembleAffine
end SteinerAssembleAffineSelection

section SteinerConcreteCallbackData

/- The numerical and ambient inputs to the fixed-host proof, at one order. -/

open Filter SimpleGraph
open SteinerAssembleAffine SteinerHostParameterChoices SteinerSharedHostWidths
open SteinerConcreteBaseRequirements SteinerConcreteAmbientWidths SteinerPreparedCellNumeric
open SteinerDeficientCallback SteinerFixedHostCallbacks SteinerDeficientExtraction
open SteinerMatchingRates SteinerDeletionLayerRate SteinerTaggedRateCalibration
open SteinerInheritanceCanonicalParameters SteinerInheritanceIntegerParameters SteinerWidthBudget
open scoped Classical Topology

namespace SteinerConcreteCallbackData

noncomputable abbrev coreSize (γ : ℝ) (N : ℕ) : ℕ := ⌈γ*(N:ℝ)⌉₊

structure Ready {minimum l k : ℕ} {ξ δlo δhi β δ : ℝ}
    (P : Choices minimum l ξ δlo δhi) (L : Late P k β) (N : ℕ) : Prop where
  targetPositive : 0 < targetSize L.μ N
  orderAtLeastTwo : 2 ≤ N
  regionFloor : P.α*(N:ℝ) ≤ largeSize P.α N
  layersLower : probability δ N*(N:ℝ)/(6*(P.C:ℝ)) ≤ layerCount P.C δ N
  coreRoom : P.γMono*(N:ℝ) ≤ coreSize P.γMono N
  orderRoom : (targetSize L.μ N:ℝ) ≤ β*N
  layerRequirements : LayerRequirements N (targetSize L.μ N) minimum P.C P.c P.groups P.tLayer
    P.α P.ρ P.βLayer P.εLayer P.γLayerUpper P.μLayer
  baseRequirements : BaseRequirements N P.C P.c P.ramsey P.tBase P.α P.ρ P.βBase P.εBase
    P.γBaseUpper P.μBase P.τ (probability δ N) (baseThinning P.C N δ)
  bothRequirements : BothRequirements N P.C (largeSize P.α N) (probability δ N) (baseThinning P.C N δ)
    P.γBaseUpper P.εBoth P.both.ε P.μBoth ((1/8)*baseThinning P.C N δ) (bothArm l P.both.κ)
  conditionalRoom : (1/2:ℝ)+441*(2*Real.exp (-(N:ℝ))) < 1
  layerWidths : ∀ b : ℕ, P.μLayer*(N:ℝ) ≤ b →
    ∃ s : SparseParameters (Fintype.card (Fin N)) b (targetSize L.μ N) minimum (coreSize P.γMono N)
        (sparseRate P.C N δ .layer) P.layer.ε (density P .layer*sparseRate P.C N δ .layer),
      s.μ = P.μLayer ∧ ∀ E, sampleGood (δ := δ) P L .layer N E → s.good E
  baseWidths : ∀ b : ℕ, P.μBase*(N:ℝ) ≤ b →
    ∃ s : SparseParameters (Fintype.card (Fin N)) b (targetSize L.μ N) minimum (coreSize P.γMono N)
        (baseThinning P.C N δ) P.base.ε ((P.τ/2)*baseThinning P.C N δ),
      ∀ E, sampleGood (δ := δ) P L .base N E → s.good E
  bothWidths : ∀ b : ℕ, P.μBoth*(N:ℝ) ≤ b →
    Nonempty (SteinerBothColourExtraction.WidthBudget N b (targetSize L.μ N) minimum
        (baseThinning P.C N δ) P.both.ε P.both.η ((1/8)*baseThinning P.C N δ)
        (((1/8)-P.both.η/2)*baseThinning P.C N δ) L.K (L.μ/2) (bankDelta (L.ν .both) k)
        (bothArm l P.both.κ) (fun M => candidates P.both.κ M (baseThinning P.C N δ)) (cellSize ξ))

set_option maxHeartbeats 850000 in
theorem eventually_ready {minimum l k : ℕ} {ξ δlo δhi β δ : ℝ}
    (P : Choices minimum l ξ δlo δhi) (L : Late P k β)
    (δlo0 : 0 < δlo) (lowerMargin : δlo < δ) (upperMargin : δ < δhi) (δhiHalf : δhi < 1/2)
    (ξ0 : 0 ≤ ξ) (ξSmall : ξ ≤ 1/1764) (l4 : 4 ≤ l) (lengthRoom : l+l < minimum)
    (armExponent : SteinerArmBudget.gain (l-1)/2 ≤ δlo) (bankExponent : 1 < 2*δlo*(k:ℝ)) :
    ∀ᶠ N : ℕ in atTop, Ready (δ := δ) P L N := by
  have numerical := eventually_requirements P δlo0 lowerMargin upperMargin δhiHalf
  have layer := eventually_layer_requirements P L.μ0 L.layerMass
  have core := eventually_core_size P
  have counts := eventually_count_bounds P.prime.two_le (δlo0.trans lowerMargin)
  have bothWidths := eventually_both_widths P L δlo0 lowerMargin upperMargin δhiHalf
    ξ0 ξSmall l4 lengthRoom armExponent bankExponent
  have widths := eventually_deficient_widths P L δlo0 lowerMargin upperMargin δhiHalf
    ξ0 ξSmall l4 lengthRoom armExponent bankExponent
  have expSmall := SteinerUniformExponent.exp_neg_nat_tendsto.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/1764 by norm_num))
  filter_upwards [numerical, layer, core, counts, bothWidths, widths .layer, widths .base,
    expSmall, eventually_ge_atTop (2:ℕ)] with N numerical layer core counts bothWidths
      layerWidths baseWidths expSmall N2
  have N0 : 0 < N := by omega
  have nR : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have powers : probability δ N*(N:ℝ) = (N:ℝ)^(1/2+δ:ℝ) := by
    simpa only [mul_comm,add_comm] using
      SteinerInheritanceLocalTail.scaled_probability (delta := δ) N0
  have targetUpper : (targetSize L.μ N:ℝ) ≤ L.μ*(N:ℝ) := Nat.floor_le (mul_nonneg L.μ0.le nR)
  refine ⟨layer.1,N2,numerical.1,by simpa only [powers] using counts.2.2.1,core.1,
    targetUpper.trans (mul_le_mul_of_nonneg_right L.monoRoom nR),layer.2,numerical.2.2,
    numerical.2.1,by linarith only [expSmall],?_,?_,bothWidths⟩
  · intro b large
    exact layerWidths _ b core.2.1 large
  · intro b large
    obtain ⟨s,_,good⟩ := baseWidths _ b core.2.2 large
    exact ⟨s,good⟩

noncomputable def callbackData {minimum l k N : ℕ} {ξ δlo δhi β δ : ℝ}
    (P : Choices minimum l ξ δlo δhi) (L : Late P k β) (h : Ready (δ := δ) P L N) :
    CallbackData P.C N (layerCount P.C δ N) (targetSize L.μ N) δ P.η :=
  let q := baseThinning P.C N δ
  let qL := sparseRate P.C N δ .layer
  { minimum := minimum
    coreSize := coreSize P.γMono N
    largeSize := largeSize P.α N
    cliqueSize := P.c
    groups := P.groups
    tLayer := P.tLayer
    ramsey := P.ramsey
    tBase := P.tBase
    rBoth := trialSize N q
    test := ⌈P.μLayer*(N:ℝ)⌉₊
    α := P.α
    ρ := P.ρ
    γMono := P.γMono
    βMono := β
    βLayer := P.βLayer
    εLayer := P.εLayer
    γLayerUpper := P.γLayerUpper
    μLayer := P.μLayer
    βBase := P.βBase
    εBase := P.εBase
    γBaseUpper := P.γBaseUpper
    μBase := P.μBase
    τ := P.τ
    εSparseLayer := P.layer.ε
    εSparseBase := P.base.ε
    dLayer := density P .layer*qL
    dBase := (P.τ/2)*q
    θ := 1/2
    εBoth := P.εBoth
    εSparseBoth := P.both.ε
    μBoth := P.μBoth
    ηBoth := P.both.η
    d₀Both := (1/8)*q
    dBoth := ((1/8)-P.both.η/2)*q
    KBoth := L.K
    reserveBoth := L.μ/2
    slackBoth := bankDelta (L.ν .both) k
    aBoth := bothArm l P.both.κ
    wantBoth := fun M => candidates P.both.κ M q
    coversBoth := cellSize ξ
    layerAmbient := sampleGood (δ := δ) P L .layer N
    baseAmbient := sampleGood (δ := δ) P L .base N
    targetPositive := h.targetPositive
    orderAtLeastTwo := h.orderAtLeastTwo
    cliqueAtLeastTwo := P.c2
    regionPositive := P.α0
    regionAtMostOne := P.α1
    trimNonnegative := P.ρ0.le
    regionFloor := h.regionFloor
    coverLoss := P.ηRegion
    layersLower := h.layersLower
    coreRoom := h.coreRoom
    orderRoom := h.orderRoom
    layerRequirements := h.layerRequirements
    baseRequirements := h.baseRequirements
    bothRequirements := h.bothRequirements
    conditionalRoom := h.conditionalRoom
    layerWidths := fun b _ wide _ => h.layerWidths b wide
    baseWidths := fun b _ wide _ => h.baseWidths b wide
    bothWidths := fun b _ wide _ => h.bothWidths b wide
    layerEps := P.εLayerTransfer
    layerDense := le_rfl
    baseEps := P.εBaseTransfer
    baseDense := le_rfl }

end SteinerConcreteCallbackData
end SteinerConcreteCallbackData

section SteinerConcreteAffineHosts

/- Assemble a single affine host for both colours and all bounded-degree targets. -/

open Filter SimpleGraph FiniteBernoulli
open SteinerAssembleAffine SteinerHostParameterChoices SteinerSharedHostWidths
open SteinerConcreteCallbackData SteinerConcreteAmbientWidths
open SteinerMatchingRates SteinerDeletionLayerRate SteinerTaggedRateCalibration SteinerHostColourAssembly
open scoped Classical Topology

namespace SteinerConcreteAffineHosts

private theorem upper_at_most_one {minimum l : ℕ} {ξ δlo δhi : ℝ}
    (P : Choices minimum l ξ δlo δhi) : P.γLayerUpper ≤ 1 := by
  let B := SparseRamseySlicing.cellBase P.εLayer P.tLayer
  have Bpos : 0 < B := by
    unfold B SparseRamseySlicing.cellBase
    apply lt_of_lt_of_le (show 0 < max 2 P.tLayer by omega)
    exact SparseRamseyScales.size_mono _ _ (Nat.zero_le _)
  have B1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have H := mul_le_mul_of_nonneg_left B1 P.μLayer0.le
  calc
    _ ≤ P.μLayer := P.γLayerWidth
    _ ≤ 8*P.μLayer*(B:ℝ) := by nlinarith only [H,P.μLayer0]
    _ ≤ P.α := P.widthLayer
    _ ≤ _ := P.α1

set_option maxHeartbeats 1500000 in
theorem on_choices {minimum l k : ℕ} {ξ δlo δhi β δ : ℝ}
    (P : Choices minimum l ξ δlo δhi) (L : Late P k β)
    (mono : SteinerCanonicalDenseEvents.MonoCertificate P.C (degreeBound minimum)
      (coreWidth minimum) P.γMono β)
    (δlo0 : 0 < δlo) (lowerMargin : δlo < δ) (upperMargin : δ < δhi)
    (δhiHalf : δhi < 1/2) (δSmall : δ < 1/10) (ξ0 : 0 ≤ ξ) (ξSmall : ξ ≤ 1/1764)
    (l4 : 4 ≤ l) (lengthRoom : l+l < minimum)
    (armExponent : SteinerArmBudget.gain (l-1)/2 ≤ δlo) (bankExponent : 1 < 2*δlo*(k:ℝ)) :
    SteinerAffineCubicHosts.OnAffineOrders P.C L.μ δ := by
  let _ : Fact P.C.Prime := ⟨P.prime⟩
  let n (d : ℕ) := P.C^d
  let ambient (b : Branch) (d : ℕ) := sampleGood (δ := δ) P L b (n d)
  have δ0 := δlo0.trans lowerMargin
  have δHalf := upperMargin.trans δhiHalf
  have grow : Tendsto n atTop atTop := SteinerAffineCubicHosts.affine_growth P.prime.two_le
  have tail (b : Branch) :=
    (failure_tendsto P L δlo0 lowerMargin upperMargin δhiHalf b).comp grow
  have baseSmall (b : Branch) (hb : b = .both ∨ b = .base) :
      ∀ᶠ d : ℕ in atTop, eventMass (⊤ : SimpleGraph (Fin (n d))).edgeFinset
        (baseThinning P.C (n d) δ) (fun E => ¬ambient b d E) ≤ (1/2:ℝ)/8 := by
    have threshold : (0:ℝ) < (1/2)/8 := by norm_num
    rcases hb with rfl | rfl
    · exact ((tail .both).eventually (gt_mem_nhds threshold)).mono fun _ h => le_of_lt h
    · exact ((tail .base).eventually (gt_mem_nhds threshold)).mono fun _ h => le_of_lt h
  obtain ⟨selected,witnesses,_,agrees⟩ :=
    SteinerAffineBaseInputs.eventually_inputs P.C (γ := P.γBaseUpper) (η := P.η)
      (θ := 1/2) δ0 δHalf P.γBaseUpper0 (P.γBaseHalf.trans (by norm_num))
      P.η0 P.ηHalf (by norm_num) (by norm_num) ⟨P.βBase0,P.βBase1⟩ P.ρ0.le P.ρCap
      (fun d E => ¬ambient .both d E) (fun d E => ¬ambient .base d E)
      (baseSmall .both (Or.inl rfl)) (baseSmall .base (Or.inr rfl))
  have available : ∀ᶠ d : ℕ in atTop,
      Nonempty (SteinerCanonicalHostPacking.Reindexed (selected d) P.C (layerCount P.C δ (n d)) δ P.η) :=
    agrees.mono (fun _ ⟨_,_,_,packed⟩ => packed)
  have ηQuarter : P.η < P.γMono/4 := by linarith only [P.ηMono]
  have lossRoom := grow.eventually (SteinerHostSizeThresholds.eventually_loss_room P.η0.le ηQuarter)
  let widthAt (d : ℕ) := ⌈P.μLayer*(n d:ℝ)⌉₊
  have widthFit : ∀ᶠ d : ℕ in atTop, P.μLayer*(n d:ℝ) ≤ widthAt d :=
    Eventually.of_forall fun _ => Nat.le_ceil _
  have activation := SteinerCanonicalDeletionSelection.eventually_choose_of_mono n selected P.C15
    δ0 δSmall P.μLayer0 P.εLayer0 P.εLayer1 P.εLayerGap P.γLayerUpper0 (upper_at_most_one P)
    P.γLayerWidth P.βLayer0 P.μLayer0 grow available mono lossRoom widthAt widthFit
    (ambient .layer) (tail .layer)
  have ready := grow.eventually (eventually_ready P L δlo0 lowerMargin upperMargin δhiHalf
    ξ0 ξSmall l4 lengthRoom armExponent bankExponent)
  apply SteinerAssembleAffine.on_affine_orders P.C (η := P.η) δHalf
  filter_upwards [agrees,activation,ready] with d baseAt activationAt readyAt
  obtain ⟨w,_,same,_⟩ := baseAt
  obtain ⟨R,A,supported,good,draws⟩ := activationAt
  let data := callbackData P L readyAt
  exact ⟨data,Selection.of_canonical data w same R A supported good draws⟩

set_option maxHeartbeats 1200000 in
theorem affine_family (δ : ℝ) (δ0 : 0 < δ) (δSmall : δ < 1/10) :
    ∃ (C : ℕ) (μ : ℝ), 2 ≤ C ∧ 0 < μ ∧ SteinerAffineCubicHosts.OnAffineOrders C μ δ := by
  let δlo : ℝ := δ/2
  let δhi : ℝ := 2*δ
  let ξ : ℝ := 1/1764
  have δlo0 : 0 < δlo := by dsimp [δlo]; positivity
  have lowerMargin : δlo < δ := by dsimp [δlo]; linarith only [δ0]
  have upperMargin : δ < δhi := by dsimp [δhi]; linarith only [δ0]
  have δhiHalf : δhi < 1/2 := by dsimp [δhi]; linarith only [δSmall]
  have ξ0 : 0 < ξ := by norm_num [ξ]
  obtain ⟨l,k,l4,armExponent,bankExponent⟩ :=
    SteinerPreparedCellNumeric.exists_arm_and_bank_lengths δlo0
  let minimum := l+l+1
  have lengthRoom : l+l < minimum := by dsimp [minimum]; omega
  obtain ⟨P⟩ := SteinerHostParameterChoices.choose minimum l ξ0 δlo0 δhiHalf
  have D0 : 0 < degreeBound minimum := by unfold degreeBound; omega
  have core0 : 0 < coreWidth minimum := by unfold coreWidth; positivity
  obtain ⟨β,β0,mono⟩ := SteinerCanonicalDenseEvents.exists_mono_certificate
    P.C (degreeBound minimum) (coreWidth minimum) P.tMono P.prime.pos D0 core0 P.tMono0
    P.γMono0 P.monoRoom P.blueRoom P.leftRoom P.rightRoom
  obtain ⟨L⟩ := SteinerSharedHostWidths.choose P k β0
  refine ⟨P.C,L.μ,P.prime.two_le,L.μ0,?_⟩
  exact on_choices P L mono δlo0 lowerMargin upperMargin δhiHalf δSmall ξ0.le le_rfl
    l4 lengthRoom armExponent bankExponent

theorem cubic_hosts (ε : ℝ) (ε0 : 0 < ε) : SteinerAffineCubicHosts.CubicHostBound ε :=
  SteinerAffineCubicHosts.cubic_hosts affine_family ε ε0

end SteinerConcreteAffineHosts
end SteinerConcreteAffineHosts

#print axioms SteinerConcreteAffineHosts.cubic_hosts
