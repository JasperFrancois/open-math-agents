import notes.Erdos559.SteinerSparseAmbientRates
import notes.Erdos559.SteinerDeficientExtraction
import notes.Erdos559.SteinerWidthBudget
import notes.Erdos559.SteinerInheritanceIntegerParameters
import notes.Erdos559.SteinerHostParameterChoices
import notes.Erdos559.SteinerSharedWidthBudget
import notes.Erdos559.SteinerDeletionLayerRate
import notes.Erdos559.SteinerBaseRateWindow
import notes.Erdos559.SteinerFixedHostCallbacks
import notes.Erdos559.SteinerRealWidthThinning
import notes.Erdos559.SteinerAffineExponentOrder

/-! Concrete parameters for the affine Ramsey host. -/
section SteinerBaseMass

open Filter SteinerMatchingRates

namespace SteinerHostCutMargins

/-- At the base sampling rate there is enough total mass for the deficient-colour callback. -/
theorem eventually_base_mass {δ α : ℝ} (δ0 : 0 < δ) (α0 : 0 < α) (C : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, probability δ N ≤ p → p ≤ 1 →
      768*(C:ℝ)^2 ≤ α*p*(N:ℝ)^2 := by
  have grows := SteinerSparseAmbientRates.eventually_degrees δ0
    (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 1 by norm_num) (768*(C:ℝ)^2/α)
  filter_upwards [grows] with N estimate
  intro p lower p1
  have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have N1 : (1:ℝ) ≤ N := by
    exact_mod_cast (show 1 ≤ N from le_trans (by decide : 1 ≤ 2) estimate.1)
  have p0 : 0 ≤ p := (Real.rpow_nonneg N0 _).trans lower
  have squareUpper : p^2 ≤ p*(N:ℝ) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (p1.trans N1) p0
  have growsEnough := (estimate.2 p lower).1.trans (mul_le_mul_of_nonneg_left squareUpper N0)
  calc
    _ ≤ ((N:ℝ)*(p*(N:ℝ)))*α := (div_le_iff₀ α0).mp growsEnough
    _ = _ := by ring

end SteinerHostCutMargins
end SteinerBaseMass

section SteinerSparseBranchWidths

/-
The width budget supplies the sparse extraction parameters on either
deficient-colour branch, with a predicate fixed before the cell is chosen.
-/

open Filter
open SteinerPreparedCellNumeric SteinerInheritanceCanonicalParameters
open SteinerInheritanceIntegerParameters SteinerMatchingRates SteinerWidthBudget
open scoped Topology

namespace SteinerSparseBranchWidths

set_option maxHeartbeats 850000 in
theorem eventually_parameters (l k minimum : ℕ)
    {δlo δhi γ θ κ ε η ξ ν c μ K : ℝ}
    (δlo0 : 0 < δlo) (δhiHalf : δhi < 1/2) (γ0 : 0 < γ) (θ0 : 0 < θ)
    (κ0 : 0 < κ) (κSmall : κ ≤ θ/128) (ε0 : 0 < ε)
    (εDensity : ε ≤ θ/32) (εSmall : ε ≤ 1/160)
    (η0 : 0 < η) (ηSmall : η ≤ (sliceProportion l/2)/16)
    (ηDensity : η ≤ θ*(sliceProportion l/2)/64)
    (ξ0 : 0 ≤ ξ) (ξSmall : ξ ≤ 1/1764) (K0 : 0 < K) (μ0 : 0 < μ)
    (cutRoom : μ ≤ θ*γ/128) (targetRoom : μ ≤ (3/32:ℝ)*γ) (μc : μ ≤ c/2)
    (l4 : 4 ≤ l) (lengthRoom : l+l < minimum)
    (armExponent : SteinerArmBudget.gain (l-1)/2 ≤ δlo)
    (bankExponent : 1 < 2*δlo*(k:ℝ))
    (ν0 : 0 < ν) (νCap : ν ≤ θ*(sliceProportion l/2)*κ*γ/4)
    (c0 : 0 < c) (c1 : c ≤ 1)
    (cSmall : c ≤ bankDelta ν k*(bankEta ν k-2*bankDelta ν k)/64) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, probability δlo N ≤ p → p ≤ probability δhi N →
      ∀ coreSize b : ℕ, (coreSize:ℝ) ≤ (3/8:ℝ)*(γ*(N:ℝ)) → γ*(N:ℝ) ≤ b →
        ∃ s : SteinerDeficientExtraction.SparseParameters (Fintype.card (Fin N)) b
            (targetSize μ N) minimum coreSize p ε (θ*p),
          s.μ = γ ∧ ∀ E : Finset (Sym2 (Fin N)),
            SteinerSparseAmbient.Good E (trialSize N p)
              (fun M => candidates κ M p) (cellSize ξ) γ ε η p K (μ/2)
              (bankDelta ν k) (armScale θ κ l) → s.good E := by
  have widths := eventually_width_budget l k minimum δlo0 δhiHalf γ0 θ0 κ0 κSmall
    ε0 εDensity εSmall η0 ηSmall ηDensity ξ0 ξSmall K0 μ0 cutRoom targetRoom μc
    l4 lengthRoom armExponent bankExponent ν0 νCap c0 c1 cSmall
  have ηThird := inherited_accuracy_le_third l θ0 ηDensity
  filter_upwards [widths] with N hwide
  intro p lower upper coreSize b reserve width
  have nonneg : 0 ≤ p := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans lower
  have hDensity := density_of_standard nonneg ηThird
  obtain ⟨p0,_,b0,_,_,⟨budget⟩⟩ :=
    hwide.2 p lower upper b width (θ*p) ((θ-η/2)*p) le_rfl hDensity.1 hDensity.2
  have reserve' : (coreSize:ℝ) ≤ (3/8:ℝ)*b :=
    reserve.trans (mul_le_mul_of_nonneg_left width (by norm_num))
  refine ⟨{
    r := trialSize N p
    want := fun M => candidates κ M p
    covers := cellSize ξ
    μ := γ
    η := η
    d := (θ-η/2)*p
    K := K
    reserveFraction := μ/2
    slack := bankDelta ν k
    a := armScale θ κ l
    p0 := p0
    ε0 := ε0
    a0 := armScale_pos θ0 κ0 l
    b0 := b0
    large := by simpa only [Fintype.card_fin] using width
    reserveSize := reserve'
    budget := by simpa only [Fintype.card_fin] using budget
  },rfl,?_⟩
  intro E good
  exact good

end SteinerSparseBranchWidths
end SteinerSparseBranchWidths

section SteinerSharedHostWidths

/- A common target fraction for the three sparse draws of the fixed host. -/

open SteinerHostParameterChoices SteinerPreparedCellNumeric

namespace SteinerSharedHostWidths

inductive Branch
  | both
  | layer
  | base
  deriving DecidableEq
instance : Fintype Branch where
  elems := {.both,.layer,.base}
  complete := by intro b; cases b <;> simp

instance : Nonempty Branch := ⟨.both⟩

noncomputable def density {minimum l : ℕ} {ξ δlo δhi : ℝ}
    (P : Choices minimum l ξ δlo δhi) : Branch → ℝ
  | .both => 1/8
  | .layer => SteinerDensifierRed.paperTau P.groups (3*P.βLayer) 1/2
  | .base => P.τ/2

def width {minimum l : ℕ} {ξ δlo δhi : ℝ}
    (P : Choices minimum l ξ δlo δhi) : Branch → ℝ
  | .both => P.μBoth
  | .layer => P.μLayer
  | .base => P.μBase

def early {minimum l : ℕ} {ξ δlo δhi : ℝ}
    (P : Choices minimum l ξ δlo δhi) (branch : Branch) :
    EarlySparse l (density P branch) ξ δlo δhi :=
  match branch with
  | .both => P.both
  | .layer => P.layer
  | .base => P.base

theorem density_pos {minimum l : ℕ} {ξ δlo δhi : ℝ}
    (P : Choices minimum l ξ δlo δhi) (branch : Branch) : 0 < density P branch := by
  cases branch
  · norm_num [density]
  · have groups0 : (0:ℝ) < P.groups := by exact_mod_cast (show 0 < P.groups by have := P.groups42; omega)
    have β0 := P.βLayer0
    simp only [density, SteinerDensifierRed.paperTau, SteinerDensifierRed.paperLambda]
    positivity
  · exact div_pos P.τ0 (by norm_num)

theorem width_pos {minimum l : ℕ} {ξ δlo δhi : ℝ}
    (P : Choices minimum l ξ δlo δhi) (branch : Branch) : 0 < width P branch := by
  cases branch
  · exact P.μBoth0
  · exact P.μLayer0
  · exact P.μBase0

structure Late {minimum l : ℕ} {ξ δlo δhi : ℝ}
    (P : Choices minimum l ξ δlo δhi) (k : ℕ) (β : ℝ) where
  ν : Branch → ℝ
  c : Branch → ℝ
  μ : ℝ
  K : ℝ
  μ0 : 0 < μ
  K0 : 0 < K
  reserve : 6*(Real.log 4+1) ≤ K*(μ/2)
  monoRoom : μ ≤ β
  layerMass : 160*μ*(degreeBound minimum:ℝ)^2*P.groups*P.c ≤ P.α*P.ρ
  bank : ∀ i, 0 < ν i ∧
    ν i ≤ density P i*(sliceProportion l/2)*(early P i).κ*width P i/4 ∧
    0 < bankDelta (ν i) k ∧ bankDelta (ν i) k ≤ 1 ∧
    0 < c i ∧ c i ≤ 1 ∧
    c i ≤ bankDelta (ν i) k*(bankEta (ν i) k-2*bankDelta (ν i) k)/64 ∧
    μ ≤ density P i*width P i/128 ∧ μ ≤ (3/32:ℝ)*width P i ∧ μ ≤ c i/2

theorem choose {minimum l : ℕ} {ξ δlo δhi : ℝ} (P : Choices minimum l ξ δlo δhi)
    (k : ℕ) {β : ℝ} (β0 : 0 < β) : Nonempty (Late P k β) := by
  have degree0 : (0:ℝ) < degreeBound minimum := by
    exact_mod_cast (show 0 < degreeBound minimum by unfold degreeBound; omega)
  have groups0 : (0:ℝ) < P.groups := by exact_mod_cast (show 0 < P.groups by have := P.groups42; omega)
  have clique0 : (0:ℝ) < P.c := by exact_mod_cast (show 0 < P.c by have := P.c2; omega)
  let D : ℝ := 160*(degreeBound minimum:ℝ)^2*P.groups*P.c
  have D0 : 0 < D := by dsimp [D]; positivity
  have α0 := P.α0
  have ρ0 := P.ρ0
  let cap := min β (P.α*P.ρ/D)
  have cap0 : 0 < cap := by dsimp [cap]; positivity
  obtain ⟨ν,c,μ,K,μ0,hcap,K0,reserve,bank⟩ :=
    SteinerSharedWidthBudget.exists_common_target l k (density P) (fun i => (early P i).κ)
      (width P) (density_pos P) (fun i => (early P i).κ0) (width_pos P) cap0
  have hβ : μ ≤ β := hcap.trans (min_le_left _ _)
  have hMass := (le_div_iff₀ D0).mp (hcap.trans (min_le_right _ _))
  have mass : 160*μ*(degreeBound minimum:ℝ)^2*P.groups*P.c ≤ P.α*P.ρ := by
    calc
      _ = μ*D := by dsimp [D]; ring
      _ ≤ _ := hMass
  exact ⟨⟨ν,c,μ,K,μ0,K0,reserve,hβ,mass,bank⟩⟩

end SteinerSharedHostWidths
end SteinerSharedHostWidths

section SteinerConcreteAmbientWidths

/- Width witnesses and ambient events at the two actual sampling rates. -/

open Filter SimpleGraph FiniteBernoulli
open SteinerHostParameterChoices SteinerSharedHostWidths SteinerWidthBudget
open SteinerPreparedCellNumeric SteinerInheritanceCanonicalParameters SteinerInheritanceIntegerParameters
open SteinerMatchingRates SteinerDeletionLayerRate SteinerTaggedRateCalibration SteinerLayerUniformRates
open SteinerUnionRate
open scoped Classical Topology

namespace SteinerConcreteAmbientWidths

noncomputable def sparseRate (C N : ℕ) (δ : ℝ) : Branch → ℝ
  | .layer => unionRate (layerCount C δ N) (tagRate (C^2) (rate N))
  | .both => tagRate (C.choose 2) (probability δ N)
  | .base => tagRate (C.choose 2) (probability δ N)

def sampleGood {minimum l k : ℕ} {ξ δlo δhi β δ : ℝ}
    (P : Choices minimum l ξ δlo δhi) (L : Late P k β)
    (branch : Branch) (N : ℕ) (E : Finset (Sym2 (Fin N))) : Prop :=
  let p := sparseRate P.C N δ branch
  let e := early P branch
  SteinerSparseAmbient.Good E (trialSize N p)
    (fun M => candidates e.κ M p) (cellSize ξ) (width P branch) e.ε e.η p
    L.K (L.μ/2) (bankDelta (L.ν branch) k) (armScale (density P branch) e.κ l)

theorem eventually_rate_window {C : ℕ} (C2 : 2 ≤ C) {δlo δ δhi : ℝ}
    (δlo0 : 0 < δlo) (lowerMargin : δlo < δ) (upperMargin : δ < δhi)
    (δhiHalf : δhi < 1/2) (branch : Branch) :
    ∀ᶠ N : ℕ in atTop, probability δlo N ≤ sparseRate C N δ branch ∧
      sparseRate C N δ branch ≤ probability δhi N := by
  have base := SteinerBaseRateWindow.eventually_rate_window (Nat.choose_pos C2) lowerMargin
    upperMargin δhiHalf
  cases branch
  · exact base
  · exact SteinerDeletionLayerRate.eventually_sparse_rate_window C2 δlo0 lowerMargin upperMargin δhiHalf
  · exact base

set_option maxHeartbeats 850000 in
theorem failure_tendsto {minimum l k : ℕ} {ξ δlo δhi β δ : ℝ}
    (P : Choices minimum l ξ δlo δhi) (L : Late P k β)
    (δlo0 : 0 < δlo) (lowerMargin : δlo < δ) (upperMargin : δ < δhi) (δhiHalf : δhi < 1/2)
    (branch : Branch) :
    Tendsto (fun N => eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset (sparseRate P.C N δ branch)
      (fun E => ¬sampleGood (δ := δ) P L branch N E)) atTop (𝓝 0) := by
  have window := eventually_rate_window P.prime.two_le δlo0 lowerMargin upperMargin δhiHalf branch
  have bank := L.bank branch
  have tail := (early P branch).tail (width_pos P branch)
    (armScale_pos (density_pos P branch) (early P branch).κ0 l)
    (half_pos L.μ0).le L.reserve bank.2.2.1 bank.2.2.2.1
  have upper : ∀ᶠ N : ℕ in atTop, eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset
      (sparseRate P.C N δ branch) (fun E => ¬sampleGood (δ := δ) P L branch N E) ≤
      SteinerSparseAmbientRates.error N := by
    filter_upwards [tail,window] with N estimate bounds
    exact estimate _ bounds.1 bounds.2
  have lower : ∀ᶠ N : ℕ in atTop, 0 ≤ eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset
      (sparseRate P.C N δ branch) (fun E => ¬sampleGood (δ := δ) P L branch N E) := by
    filter_upwards [window,eventually_ge_atTop (2:ℕ)] with N bounds N2
    have nonneg : 0 ≤ probability δlo N := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have probUpper := SteinerBaseRateWindow.probability_mem_open N2 δhiHalf
    exact FiniteBernoulli.event_nonneg _ (nonneg.trans bounds.1) (bounds.2.trans probUpper.2.le) _
  exact squeeze_zero' lower upper SteinerSparseAmbientRates.error_tendsto_zero

theorem eventually_deficient_widths {minimum l k : ℕ} {ξ δlo δhi β δ : ℝ}
    (P : Choices minimum l ξ δlo δhi) (L : Late P k β)
    (δlo0 : 0 < δlo) (lowerMargin : δlo < δ) (upperMargin : δ < δhi) (δhiHalf : δhi < 1/2)
    (ξ0 : 0 ≤ ξ) (ξSmall : ξ ≤ 1/1764) (l4 : 4 ≤ l) (lengthRoom : l+l < minimum)
    (armExponent : SteinerArmBudget.gain (l-1)/2 ≤ δlo) (bankExponent : 1 < 2*δlo*(k:ℝ))
    (branch : Branch) :
    ∀ᶠ N : ℕ in atTop, ∀ coreSize b : ℕ, (coreSize:ℝ) ≤ (3/8:ℝ)*(width P branch*(N:ℝ)) →
      width P branch*(N:ℝ) ≤ b →
      ∃ s : SteinerDeficientExtraction.SparseParameters (Fintype.card (Fin N)) b
          (targetSize L.μ N) minimum coreSize (sparseRate P.C N δ branch) (early P branch).ε
          (density P branch*sparseRate P.C N δ branch),
        s.μ = width P branch ∧ ∀ E, sampleGood (δ := δ) P L branch N E → s.good E := by
  obtain ⟨ν0,νCap,_,_,c0,c1,cCap,cutRoom,targetRoom,μc⟩ := L.bank branch
  let e := early P branch
  have widths := SteinerSparseBranchWidths.eventually_parameters l k minimum
    δlo0 δhiHalf (width_pos P branch) (density_pos P branch) e.κ0 e.κSmall e.ε0
    e.εDensity e.εSmall e.η0 e.ηSmall e.ηDensity ξ0 ξSmall L.K0 L.μ0 cutRoom targetRoom μc
    l4 lengthRoom armExponent bankExponent ν0 νCap c0 c1 cCap
  have window := eventually_rate_window P.prime.two_le δlo0 lowerMargin upperMargin δhiHalf branch
  filter_upwards [widths,window] with N widths window
  intro coreSize b reserve large
  exact widths _ window.1 window.2 coreSize b reserve large

theorem eventually_both_widths {minimum l k : ℕ} {ξ δlo δhi β δ : ℝ}
    (P : Choices minimum l ξ δlo δhi) (L : Late P k β)
    (δlo0 : 0 < δlo) (lowerMargin : δlo < δ) (upperMargin : δ < δhi) (δhiHalf : δhi < 1/2)
    (ξ0 : 0 ≤ ξ) (ξSmall : ξ ≤ 1/1764) (l4 : 4 ≤ l) (lengthRoom : l+l < minimum)
    (armExponent : SteinerArmBudget.gain (l-1)/2 ≤ δlo) (bankExponent : 1 < 2*δlo*(k:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      let q := sparseRate P.C N δ .both
      ∀ b : ℕ, P.μBoth*(N:ℝ) ≤ b →
        Nonempty (SteinerBothColourExtraction.WidthBudget N b (targetSize L.μ N)
            minimum q P.both.ε P.both.η ((1/8)*q) (((1/8)-P.both.η/2)*q)
            L.K (L.μ/2) (bankDelta (L.ν .both) k) (armScale (1/8) P.both.κ l)
            (fun M => candidates P.both.κ M q) (cellSize ξ)) := by
  let θ : ℝ := 1/8
  have θ0 : 0 < θ := by norm_num [θ]
  obtain ⟨ν0,νCap,_,_,c0,c1,cCap,cutRoom,targetRoom,μc⟩ := L.bank .both
  have widths := eventually_width_budget l k minimum (theta := θ) δlo0 δhiHalf P.μBoth0 θ0
    P.both.κ0 P.both.κSmall P.both.ε0 P.both.εDensity P.both.εSmall
    P.both.η0 P.both.ηSmall P.both.ηDensity ξ0 ξSmall L.K0 L.μ0 cutRoom targetRoom μc
    l4 lengthRoom armExponent bankExponent ν0 νCap c0 c1 cCap
  have window := eventually_rate_window P.prime.two_le δlo0 lowerMargin upperMargin δhiHalf Branch.both
  have ηThird := inherited_accuracy_le_third l θ0 P.both.ηDensity
  filter_upwards [widths,window] with N widths window
  dsimp only
  intro b large
  let q := sparseRate P.C N δ .both
  have nonneg : 0 ≤ probability δlo N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have margins := density_of_standard (nonneg.trans window.1) ηThird
  exact (widths.2 q window.1 window.2 b large (θ*q) ((θ-P.both.η/2)*q) le_rfl margins.1 margins.2).2.2.2.2.2

end SteinerConcreteAmbientWidths
end SteinerConcreteAmbientWidths

section SteinerConcreteBaseRequirements

/-
The two base-side callback records from fixed host parameter choices.
Only the room, rounded reserve size, mass and thinning estimates grow
with the ambient order.
-/

open Filter
open SteinerHostParameterChoices SteinerFixedHostCallbacks SteinerDeficientCallback
open SteinerMatchingRates SteinerTaggedRateCalibration

namespace SteinerConcreteBaseRequirements

noncomputable abbrev largeSize (α : ℝ) (N : ℕ) : ℕ := ⌈α*(N:ℝ)⌉₊

noncomputable abbrev bothArm (l : ℕ) (κ : ℝ) : ℝ :=
  SteinerWidthBudget.armScale (1/8) κ l

private theorem eventually_ceil_le_of_lt {a b : ℝ} (a0 : 0 ≤ a) (gap : a < b) :
    ∀ᶠ N : ℕ in atTop, (⌈a*(N:ℝ)⌉₊:ℝ) ≤ b*(N:ℝ) := by
  have grow : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have gap0 : 0 < b-a := sub_pos.mpr gap
  filter_upwards [grow.eventually_ge_atTop (1/(b-a))] with N hN
  have room := (div_le_iff₀ gap0).mp hN
  have round := (Nat.ceil_lt_add_one (mul_nonneg a0 (Nat.cast_nonneg N))).le
  nlinarith only [room,round]

/-- Choose both requirement records at every sufficiently large order.
The early sparse tolerances, block size, widths and density margins are
those of the same `Choices` witness. -/
theorem eventually_requirements {minimum l : ℕ} {ξ δlo δ δhi : ℝ}
    (P : Choices minimum l ξ δlo δhi) (δlo0 : 0 < δlo) (lowerMargin : δlo < δ)
    (upperMargin : δ < δhi) (δhiHalf : δhi < 1/2) :
    ∀ᶠ N : ℕ in atTop,
      let p := probability δ N
      let q := tagRate (P.C.choose 2) p
      P.α*(N:ℝ) ≤ largeSize P.α N ∧
      BothRequirements N P.C (largeSize P.α N) p q P.γBaseUpper
        P.εBoth P.both.ε P.μBoth ((1/8:ℝ)*q) (bothArm l P.both.κ) ∧
      BaseRequirements N P.C P.c P.ramsey P.tBase P.α P.ρ P.βBase P.εBase
        P.γBaseUpper P.μBase P.τ p q := by
  have C2 : 2 ≤ P.C := P.prime.two_le
  have δ0 : 0 < δ := δlo0.trans lowerMargin
  have δHalf : δ < 1/2 := upperMargin.trans δhiHalf
  have grow : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have bothRoom := grow.eventually_ge_atTop (8*(SparseRamseySlicing.cellBase P.εBoth bothCells:ℝ))
  have baseRoom := grow.eventually_ge_atTop
    (8*(SparseRamseySlicing.cellBase P.εBase P.tBase:ℝ)/P.α)
  have reserveRoom := eventually_ceil_le_of_lt P.α0.le P.reserveBoth
  have bothEps : 0 < P.εBoth+2*P.γBaseUpper := by
    linarith only [P.εBoth0,P.γBaseUpper0]
  have bothThin := SteinerHostCutMargins.eventually_base_thinning_at_width C2 δlo0
    lowerMargin upperMargin δhiHalf bothEps P.μBoth0
  have baseThin := SteinerHostCutMargins.eventually_base_thinning_at_width C2 δlo0
    lowerMargin upperMargin δhiHalf P.εBase0 P.μBase0
  have mass := SteinerHostCutMargins.eventually_base_mass δ0 P.α0 P.C
  filter_upwards [bothRoom,baseRoom,reserveRoom,bothThin,baseThin,mass] with N hBoth hBase
    hReserve hBothThin hBaseThin hMass
  have mass' := hMass (probability δ N) le_rfl (probability_mem δHalf N).2
  exact ⟨Nat.le_ceil _, {
    gammaPositive := P.γBaseUpper0
    gammaHalf := P.γBaseHalf
    epsilonPositive := P.εBoth0
    epsilonAtMostOne := P.εBoth1
    widthNonnegative := P.μBoth0.le
    room := hBoth
    upperThreshold := P.γBothThreshold
    width := P.widthBoth
    whereWindow := P.γBothWindow
    few := P.fewBoth
    transferMargin := P.bothTransfer
    widen := P.bothWiden
    thinning := hBothThin
    armPositive := SteinerWidthBudget.armScale_pos (by norm_num) P.both.κ0 l
    density := le_of_eq (by ring)
    reserveSize := by simpa only [mul_assoc] using hReserve }, {
    ramseyTwo := P.ramseyTwo
    ramseyBound := P.ramseyBound
    many := P.manyBase
    epsilonPositive := P.εBase0
    epsilonAtMostOne := P.εBase1
    widthPositive := P.μBase0
    betaNonnegative := P.βBase0.le
    betaCap := P.βBaseCap
    rhoCap := P.ρCap
    room := by simpa only [mul_comm] using (div_le_iff₀ P.α0).mp hBase
    threshold := P.γBaseThreshold
    width := P.widthBase
    irregularSmall := P.irregularSmall
    spread := P.spread
    blockRoom := P.blockRoom
    mass := mass'
    floorDensity := P.floorDensity
    gap := P.εBaseGap
    thinning := hBaseThin }⟩

theorem eventually_affine_requirements {minimum l : ℕ} {ξ δlo δ δhi : ℝ}
    (P : Choices minimum l ξ δlo δhi) (δlo0 : 0 < δlo) (lowerMargin : δlo < δ)
    (upperMargin : δ < δhi) (δhiHalf : δhi < 1/2) :
    ∀ᶠ d : ℕ in atTop,
      let N := P.C^d
      let p := probability δ N
      let q := tagRate (P.C.choose 2) p
      P.α*(N:ℝ) ≤ largeSize P.α N ∧
      BothRequirements N P.C (largeSize P.α N) p q P.γBaseUpper
        P.εBoth P.both.ε P.μBoth ((1/8:ℝ)*q) (bothArm l P.both.κ) ∧
      BaseRequirements N P.C P.c P.ramsey P.tBase P.α P.ρ P.βBase P.εBase
        P.γBaseUpper P.μBase P.τ p q :=
  (SteinerAffineCubicHosts.affine_growth P.prime.two_le).eventually
    (eventually_requirements P δlo0 lowerMargin upperMargin δhiHalf)

/-- A fixed target fraction below the incidence cap supplies the layered callback mass. -/
theorem eventually_layer_requirements {minimum l : ℕ} {ξ δlo δhi μ : ℝ}
    (P : Choices minimum l ξ δlo δhi) (μ0 : 0 < μ)
    (massCap : 160*μ*(degreeBound minimum:ℝ)^2*P.groups*P.c ≤ P.α*P.ρ) :
    ∀ᶠ N : ℕ in atTop,
      let m := SteinerPreparedCellNumeric.targetSize μ N
      0 < m ∧ LayerRequirements N m minimum P.C P.c P.groups P.tLayer
        P.α P.ρ P.βLayer P.εLayer P.γLayerUpper P.μLayer := by
  have grow : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [P.layerRoom,grow.eventually_ge_atTop (1/μ)] with N room large
  let m := SteinerPreparedCellNumeric.targetSize μ N
  have m0 : 0 < m := Nat.floor_pos.mpr (by simpa only [mul_comm] using (div_le_iff₀ μ0).mp large)
  have targetUpper : (m:ℝ) ≤ μ*(N:ℝ) := Nat.floor_le (mul_nonneg μ0.le (Nat.cast_nonneg N))
  have mass : 160*(m:ℝ)*(degreeBound minimum:ℝ)^2*P.groups*P.c ≤ P.α*P.ρ*N := calc
    _ ≤ 160*(μ*(N:ℝ))*(degreeBound minimum:ℝ)^2*P.groups*P.c :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left targetUpper (by norm_num))
            (sq_nonneg _)) (Nat.cast_nonneg P.groups)) (Nat.cast_nonneg P.c)
    _ = (160*μ*(degreeBound minimum:ℝ)^2*P.groups*P.c)*(N:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right massCap (Nat.cast_nonneg N)
  exact ⟨m0, {
    groups42 := P.groups42
    cellsPositive := P.tLayer0
    betaPositive := P.βLayer0
    epsilonPositive := P.εLayer0
    epsilonAtMostOne := P.εLayer1
    widthNonnegative := P.μLayer0.le
    cliqueRoom := P.cliqueRoom
    packRoom := P.packRoom
    mass := mass
    incidence := P.incidence
    room := room.1
    threshold := P.γLayerThreshold
    width := P.widthLayer
    lossRoom := room.2
    manyRoom := P.manyLayer
    hierarchy := P.hierarchy
    bicliqueRoom := P.bicliqueRoom }⟩

/-- The rounded core order fits the reserve on both deficient-colour branches. -/
theorem eventually_core_size {minimum l : ℕ} {ξ δlo δhi : ℝ}
    (P : Choices minimum l ξ δlo δhi) :
    ∀ᶠ N : ℕ in atTop,
      let coreSize := ⌈P.γMono*(N:ℝ)⌉₊
      P.γMono*(N:ℝ) ≤ coreSize ∧
        (coreSize:ℝ) ≤ (3/8:ℝ)*(P.μLayer*(N:ℝ)) ∧
        (coreSize:ℝ) ≤ (3/8:ℝ)*(P.μBase*(N:ℝ)) := by
  filter_upwards [eventually_ceil_le_of_lt P.γMono0.le P.γMonoLayer,
      eventually_ceil_le_of_lt P.γMono0.le P.γMonoBase] with N layer base
  exact ⟨Nat.le_ceil _,by simpa only [mul_assoc] using layer,by simpa only [mul_assoc] using base⟩

end SteinerConcreteBaseRequirements
end SteinerConcreteBaseRequirements

#print axioms SteinerConcreteAmbientWidths.failure_tendsto
#print axioms SteinerConcreteAmbientWidths.eventually_both_widths
#print axioms SteinerConcreteBaseRequirements.eventually_requirements
