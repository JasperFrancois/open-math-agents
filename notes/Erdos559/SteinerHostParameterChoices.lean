import notes.Erdos559.SteinerBaseGeometry
import notes.Erdos559.SteinerRegionGeometry
import notes.Erdos559.SteinerDeletionGeometry
import notes.Erdos559.SteinerHostBlockChoices
import notes.Erdos559.SteinerEarlySparseParameters
import notes.Erdos559.SteinerDensifierRed
import notes.Erdos559.SteinerTeamBaseEquipartition

/-!
# Parameter choices before the host activation

The activated-layer parent tolerance determines the clique size. The
clique size determines the deletion density and hence the deletion-side
tolerance. The cut fractions and the prime block size follow those choices.
-/

open Filter FiniteBernoulli SimpleGraph
open SteinerHostColourAssembly SteinerMatchingRates SteinerPreparedCellNumeric
open SteinerInheritanceCanonicalParameters SteinerInheritanceIntegerParameters
open scoped Classical

namespace SteinerHostParameterChoices

structure EarlySparse (l : ℕ) (density ξ δlo δhi : ℝ) where
  κ : ℝ
  η : ℝ
  ε : ℝ
  κ0 : 0 < κ
  κSmall : κ ≤ density/128
  η0 : 0 < η
  η1 : η ≤ 1
  ηSmall : η ≤ (sliceProportion l/2)/16
  ηDensity : η ≤ density*(sliceProportion l/2)/64
  ε0 : 0 < ε
  εDensity : ε ≤ density/32
  εSmall : ε ≤ 1/160
  tail : ∀ {γ a K α slack : ℝ}, 0 < γ → 0 < a → 0 ≤ α →
    6*(Real.log 4+1) ≤ K*α → 0 < slack → slack ≤ 1 →
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, probability δlo N ≤ p → p ≤ probability δhi N →
      eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset p
        (fun E => ¬SteinerSparseAmbient.Good E (trialSize N p)
          (fun M => candidates κ M p) (cellSize ξ) γ ε η p K α slack a) ≤
        SteinerSparseAmbientRates.error N

private theorem early_sparse (l : ℕ) {density ξ δlo δhi : ℝ}
    (density0 : 0 < density) (ξ0 : 0 < ξ) (δlo0 : 0 < δlo) (δhiHalf : δhi < 1/2) :
    Nonempty (EarlySparse l density ξ δlo δhi) := by
  obtain ⟨κ,η,ε,κ0,κSmall,η0,η1,ηSmall,ηDensity,ε0,εDensity,εSmall,_,tail⟩ :=
    SteinerEarlySparseParameters.exists_on_window l density0 ξ0 zero_lt_one δlo0 δhiHalf
  exact ⟨⟨κ,η,ε,κ0,κSmall,η0,η1,ηSmall,ηDensity,ε0,εDensity,εSmall,tail⟩⟩

private theorem cellBase_pos (ε : ℝ) (t : ℕ) : 0 < SparseRamseySlicing.cellBase ε t := by
  unfold SparseRamseySlicing.cellBase
  apply lt_of_lt_of_le (show 0 < max 2 t by omega)
  exact SparseRamseyScales.size_mono _ _ (Nat.zero_le _)

abbrev degreeBound (minimum : ℕ) := 3*coreWidth minimum+2
abbrev neededClique (minimum : ℕ) :=
  (degreeBound minimum+(degreeBound minimum)^2)*coreWidth minimum
abbrev bothCells := SteinerBothColourExtraction.ramseyOrder

structure Choices (minimum l : ℕ) (ξ δlo δhi : ℝ) where
  both : EarlySparse l (1/8) ξ δlo δhi
  εBoth : ℝ
  μBoth : ℝ
  α : ℝ
  εBoth0 : 0 < εBoth
  εBoth1 : εBoth ≤ 1
  μBoth0 : 0 < μBoth
  widthBoth : 8*μBoth*(SparseRamseySlicing.cellBase εBoth bothCells:ℝ) ≤ 1
  α0 : 0 < α
  α1 : α ≤ 1
  reserveBoth : α < (3/8:ℝ)*μBoth
  fewBoth : εBoth*(bothCells.choose 2:ℝ) < 2
  βBase : ℝ
  ρ : ℝ
  βBase0 : 0 < βBase
  βBase1 : βBase ≤ 1
  βBaseCap : βBase ≤ α/3072
  ρ0 : 0 < ρ
  ρCap : ρ ≤ βBase/16
  groups : ℕ
  groups42 : 42 ≤ groups
  βLayer : ℝ
  βLayer0 : 0 < βLayer
  incidence : 240*(degreeBound minimum:ℝ)^2*groups*βLayer ≤ α*ρ
  layer : EarlySparse l ((SteinerDensifierRed.paperTau groups (3*βLayer) 1)/2) ξ δlo δhi
  εLayer : ℝ
  μLayer : ℝ
  εLayer0 : 0 < εLayer
  εLayer1 : εLayer ≤ 1
  εLayerGap : εLayer < SteinerDensifierRed.paperTau groups (3*βLayer) 1
  εLayerTransfer : 4*εLayer ≤ layer.ε
  hierarchy : εLayer/4 ≤ (βLayer/2)^21/(2*(Nat.factorial 21:ℝ))
  tLayer : ℕ
  c : ℕ
  tLayer0 : 0 < tLayer
  manyLayer : 42 ≤ βLayer*(tLayer:ℝ)
  μLayer0 : 0 < μLayer
  widthLayer : 8*μLayer*(SparseRamseySlicing.cellBase εLayer tLayer:ℝ) ≤ α
  c2 : 2 ≤ c
  cliqueRoom : neededClique minimum ≤ c
  bicliqueRoom : 48*(SparseRamseySlicing.cellBase εLayer tLayer:ℝ)*
    (SteinerBicliqueDensity.threshold (neededClique minimum):ℝ) ≤ c
  layerRoom : ∀ᶠ N : ℕ in atTop,
    8*(SparseRamseySlicing.cellBase εLayer tLayer:ℝ) ≤ α*(N:ℝ) ∧
    4*(SparseRamseySlicing.cellBase εLayer tLayer:ℝ) ≤ βLayer*(N:ℝ)
  ramsey : ℕ
  tBase : ℕ
  ramseyTwo : 2 ≤ ramsey
  ramseyBound : (2*c+21).choose (2*c) ≤ ramsey
  tBase0 : 0 < tBase
  manyBase : 4*ramsey+4 ≤ tBase
  τ : ℝ
  τ0 : 0 < τ
  floorDensity : τ*((10^ramsey*(2*c-1):ℕ):ℝ) ≤ α*(1/24)/(32*400^2)
  base : EarlySparse l (τ/2) ξ δlo δhi
  εBase : ℝ
  μBase : ℝ
  εBase0 : 0 < εBase
  εBase1 : εBase ≤ 1
  εBaseGap : 2*εBase ≤ τ
  εBaseTransfer : 4*εBase ≤ base.ε
  irregularSmall : ((2^(ramsey+1)*ramsey.choose 2:ℕ):ℝ)*εBase ≤ 1
  μBase0 : 0 < μBase
  widthBase : 8*μBase*(SparseRamseySlicing.cellBase εBase tBase:ℝ) ≤ α
  γBaseUpper : ℝ
  γLayerUpper : ℝ
  γMono : ℝ
  η : ℝ
  γBaseUpper0 : 0 < γBaseUpper
  γBaseHalf : γBaseUpper ≤ 1/2
  γBothWindow : γBaseUpper ≤ εBoth*μBoth
  γBothThreshold : γBaseUpper ≤ 1/(2*(SparseRamseySlicing.cellBase εBoth bothCells:ℝ))
  bothTransfer : 2*(εBoth+2*γBaseUpper) ≤ 1/4
  bothWiden : 4*(εBoth+2*γBaseUpper) ≤ both.ε
  γBaseThreshold : γBaseUpper ≤ (1/(2*(SparseRamseySlicing.cellBase εBase tBase:ℝ)))*α
  γLayerUpper0 : 0 < γLayerUpper
  γLayerWidth : γLayerUpper ≤ μLayer
  γLayerThreshold : γLayerUpper ≤ (1/(2*(SparseRamseySlicing.cellBase εLayer tLayer:ℝ)))*α
  γMono0 : 0 < γMono
  γMonoLayer : γMono < (3/8:ℝ)*μLayer
  γMonoBase : γMono < (3/8:ℝ)*μBase
  η0 : 0 < η
  ηHalf : η ≤ 1/2
  ηRegion : η ≤ α/4
  ηMono : 4*η < γMono
  tMono : ℕ
  C : ℕ
  tMono0 : 0 < tMono
  blueRoom : neededClique minimum ≤ tMono
  leftRoom : let J := (degreeBound minimum+1)*coreWidth minimum
    2*(2*(16*J^2))^2*neededClique minimum ≤ tMono
  rightRoom : let J := (degreeBound minimum+1)*coreWidth minimum
    (2*(2*(16*J^2))*neededClique minimum)*2^(2*(2*(16*J^2))*neededClique minimum) < tMono
  prime : C.Prime
  C15 : 15 ≤ C
  packRoom : 2*(c:ℝ) ≤ ρ*(C:ℝ)
  spread : 16 ≤ βBase^2*(C:ℝ)*μBase
  blockRoom : 400 ≤ (C:ℝ)*μBase
  monoRoom : 4*((tMono+tMono).choose tMono:ℝ) ≤ γMono*(C:ℝ)

set_option maxHeartbeats 1500000 in
theorem choose (minimum l : ℕ) {ξ δlo δhi : ℝ}
    (ξ0 : 0 < ξ) (δlo0 : 0 < δlo) (δhiHalf : δhi < 1/2) :
    Nonempty (Choices minimum l ξ δlo δhi) := by
  obtain ⟨both⟩ := early_sparse l (show (0:ℝ) < 1/8 by norm_num) ξ0 δlo0 δhiHalf
  obtain ⟨εBoth,μBoth,α,cutBoth,εBoth0,εBoth1,μBoth0,widthBoth,α0,α1,
    reserveBoth,fewBoth,cutBoth0,bothBounds⟩ := SteinerBaseGeometry.choose
      (fun ε => SparseRamseySlicing.cellBase ε bothCells) bothCells both.ε0
      (fun ε _ => cellBase_pos ε bothCells)
  obtain ⟨βBase,ρ,βBase0,βBase1,βBaseCap,ρ0,ρCap⟩ :=
    SteinerDeletionGeometry.choose_robust_constants α0 α1
  let groups : ℕ := 42
  let charge : ℝ := 240*(degreeBound minimum:ℝ)^2*groups
  let βLayer := α*ρ/(charge+1)
  have charge0 : 0 ≤ charge := by dsimp [charge]; positivity
  have βLayer0 : 0 < βLayer := by dsimp [βLayer]; positivity
  have incidence : charge*βLayer ≤ α*ρ := by
    have eq : βLayer*(charge+1) = α*ρ := div_mul_cancel₀ _ (by positivity)
    nlinarith only [eq,βLayer0]
  let density := SteinerDensifierRed.paperTau groups (3*βLayer) 1
  have density0 : 0 < density := by
    unfold density SteinerDensifierRed.paperTau SteinerDensifierRed.paperLambda groups
    positivity
  obtain ⟨layer⟩ := early_sparse l (half_pos density0) ξ0 δlo0 δhiHalf
  let hier : ℝ := (βLayer/2)^21/(2*(Nat.factorial 21:ℝ))
  let εLayer := min 1 (min (layer.ε/4) (min (density/2) (4*hier)))
  have εLayer0 : 0 < εLayer := by dsimp [εLayer,hier]; positivity [layer.ε0]
  have εLayer1 : εLayer ≤ 1 := min_le_left _ _
  have εLayerRest : εLayer ≤ min (layer.ε/4) (min (density/2) (4*hier)) := min_le_right _ _
  have εLayerTransfer : 4*εLayer ≤ layer.ε := by
    linarith only [εLayerRest.trans (min_le_left (layer.ε/4) _)]
  have εLayerTail : εLayer ≤ min (density/2) (4*hier) :=
    εLayerRest.trans (min_le_right _ _)
  have εLayerGap : εLayer < density := by
    linarith only [εLayerTail.trans (min_le_left (density/2) _),density0]
  have hierarchy : εLayer/4 ≤ hier := by
    linarith only [εLayerTail.trans (min_le_right (density/2) (4*hier))]
  obtain ⟨tLayer,c,μLayer,cutLayer,tLayer0,manyLayer,μLayer0,widthLayer,
    cutLayer0,cutLayerBound,_,cNeed,bicliqueRoom,layerRoom⟩ := SteinerRegionGeometry.choose
      (SparseRamseySlicing.cellBase εLayer) (max 2 (neededClique minimum))
      (SteinerBicliqueDensity.threshold (neededClique minimum)) α0 βLayer0
      (fun t _ => cellBase_pos εLayer t)
  obtain ⟨ramsey,tBase,τ,ramseyTwo,ramseyBound,tBase0,manyBase,τ0,floorDensity⟩ :=
    SteinerDeletionGeometry.choose_density c α0
  obtain ⟨base⟩ := early_sparse l (half_pos τ0) ξ0 δlo0 δhiHalf
  obtain ⟨εBase,εBase0,εBase1,εBaseGap,εBaseTransfer,irregularSmall⟩ :=
    SteinerDeletionGeometry.choose_tolerance ramsey τ0 base.ε0
  let B : ℝ := SparseRamseySlicing.cellBase εBase tBase
  have B0 : 0 < B := by
    change (0:ℝ) < (SparseRamseySlicing.cellBase εBase tBase:ℝ)
    exact_mod_cast cellBase_pos εBase tBase
  let μBase := α/(8*(B+1))
  have μBase0 : 0 < μBase := by dsimp [μBase]; positivity
  have widthBase : 8*μBase*B ≤ α := by
    have eq : μBase*(8*(B+1)) = α := div_mul_cancel₀ _ (by positivity)
    nlinarith only [eq,μBase0]
  let cutBase := (1/(2*B))*α
  have cutBase0 : 0 < cutBase := by dsimp [cutBase]; positivity
  let γBaseUpper := min cutBoth cutBase
  have γBaseUpper0 := lt_min cutBoth0 cutBase0
  obtain ⟨γBaseHalf,γBothWindow,γBothThreshold,bothTransfer,bothWiden⟩ :=
    bothBounds γBaseUpper (min_le_left _ _)
  let γLayerUpper := min cutLayer μLayer
  have γLayerUpper0 := lt_min cutLayer0 μLayer0
  let γMono := min μLayer μBase/8
  have γMono0 : 0 < γMono := by dsimp [γMono]; positivity
  have γMonoLayer : γMono < (3/8:ℝ)*μLayer := by
    have H := min_le_left μLayer μBase
    dsimp [γMono]
    linarith only [H,μLayer0]
  have γMonoBase : γMono < (3/8:ℝ)*μBase := by
    have H := min_le_right μLayer μBase
    dsimp [γMono]
    linarith only [H,μBase0]
  obtain ⟨η,η0,ηHalf,ηRegion,ηMono⟩ := SteinerHostBlockChoices.choose_matching_loss α0 γMono0
  let J := (degreeBound minimum+1)*coreWidth minimum
  let blue := neededClique minimum
  let left := 2*(2*(16*J^2))^2*blue
  let right := (2*(2*(16*J^2))*blue)*2^(2*(2*(16*J^2))*blue)
  let tMono := blue+left+right+1
  have tMono0 : 0 < tMono := by dsimp only [tMono]; omega
  have blueRoom : blue ≤ tMono := by dsimp only [tMono]; omega
  have leftRoom : left ≤ tMono := by dsimp only [tMono]; omega
  have rightRoom : right < tMono := by dsimp only [tMono]; omega
  obtain ⟨C,prime,C15,packRoom,spread,blockRoom,monoRoom⟩ :=
    SteinerHostBlockChoices.choose_block_size c tMono ρ0 βBase0 μBase0 γMono0
  exact ⟨{
    both := both, εBoth := εBoth, μBoth := μBoth, α := α, εBoth0 := εBoth0, εBoth1 := εBoth1
    μBoth0 := μBoth0, widthBoth := widthBoth, α0 := α0, α1 := α1
    reserveBoth := reserveBoth, fewBoth := fewBoth
    βBase := βBase, ρ := ρ, βBase0 := βBase0, βBase1 := βBase1, βBaseCap := βBaseCap
    ρ0 := ρ0, ρCap := ρCap, groups := groups, groups42 := le_rfl, βLayer := βLayer
    βLayer0 := βLayer0, incidence := incidence, layer := layer, εLayer := εLayer, μLayer := μLayer
    εLayer0 := εLayer0, εLayer1 := εLayer1, εLayerGap := εLayerGap, εLayerTransfer := εLayerTransfer
    hierarchy := hierarchy, tLayer := tLayer, c := c, tLayer0 := tLayer0, manyLayer := manyLayer
    μLayer0 := μLayer0, widthLayer := widthLayer, c2 := (le_max_left _ _).trans cNeed
    cliqueRoom := (le_max_right _ _).trans cNeed, bicliqueRoom := bicliqueRoom, layerRoom := layerRoom
    ramsey := ramsey, tBase := tBase, ramseyTwo := ramseyTwo, ramseyBound := ramseyBound
    tBase0 := tBase0, manyBase := manyBase, τ := τ, τ0 := τ0, floorDensity := floorDensity
    base := base, εBase := εBase, μBase := μBase, εBase0 := εBase0, εBase1 := εBase1
    εBaseGap := εBaseGap, εBaseTransfer := εBaseTransfer, irregularSmall := irregularSmall
    μBase0 := μBase0, widthBase := widthBase, γBaseUpper := γBaseUpper, γLayerUpper := γLayerUpper
    γMono := γMono, η := η, γBaseUpper0 := γBaseUpper0, γBaseHalf := γBaseHalf
    γBothWindow := γBothWindow, γBothThreshold := γBothThreshold, bothTransfer := bothTransfer
    bothWiden := bothWiden, γBaseThreshold := min_le_right _ _, γLayerUpper0 := γLayerUpper0
    γLayerWidth := min_le_right _ _, γLayerThreshold := (min_le_left _ _).trans cutLayerBound
    γMono0 := γMono0, γMonoLayer := γMonoLayer, γMonoBase := γMonoBase
    η0 := η0, ηHalf := ηHalf, ηRegion := ηRegion, ηMono := ηMono, tMono := tMono, C := C
    tMono0 := tMono0, blueRoom := blueRoom, leftRoom := leftRoom, rightRoom := rightRoom
    prime := prime, C15 := C15, packRoom := packRoom, spread := spread, blockRoom := blockRoom
    monoRoom := monoRoom }⟩

end SteinerHostParameterChoices
