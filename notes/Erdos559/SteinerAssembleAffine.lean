import notes.Erdos559.SteinerAffineBaseInputs
import notes.Erdos559.SteinerAffineExponentOrder
import notes.Erdos559.SteinerFixedHostCallbacks
import notes.Erdos559.SteinerPreparedCellNumeric

/-!
Deterministic assembly of the Ramsey host on affine orders. The robust
base, its canonical matching layers, and the selected activation are
fixed before the target and the colouring are quantified.
-/

open Filter Finset SimpleGraph
open BlockThinning SteinerEdgePartition
open SteinerAffineBaseInputs SteinerDeletionLayerRate SteinerFixedHostCallbacks
open SteinerDeficientExtraction SteinerDeficientCallback SteinerBothColourExtraction
open SteinerHostColourAssembly SteinerSelectedLayerHost SteinerTaggedRateCalibration
open SteinerMatchingRates SteinerLayerUniformRates SteinerUnionRate
open scoped Classical

namespace SteinerAssembleAffine

noncomputable abbrev baseThinning (C N : ℕ) (δ : ℝ) : ℝ :=
  tagRate (C.choose 2) (probability δ N)

noncomputable abbrev layerThinning (C N : ℕ) : ℝ := tagRate (C^2) (rate N)

/-- Inputs shared by the selectors and the three fixed-host callbacks at this order. -/
structure CallbackData (C N z m : ℕ) (δ η : ℝ) where
  minimum : ℕ
  coreSize : ℕ
  largeSize : ℕ
  cliqueSize : ℕ
  groups : ℕ
  tLayer : ℕ
  ramsey : ℕ
  tBase : ℕ
  rBoth : ℕ
  test : ℕ
  α : ℝ
  ρ : ℝ
  γMono : ℝ
  βMono : ℝ
  βLayer : ℝ
  εLayer : ℝ
  γLayerUpper : ℝ
  μLayer : ℝ
  βBase : ℝ
  εBase : ℝ
  γBaseUpper : ℝ
  μBase : ℝ
  τ : ℝ
  εSparseLayer : ℝ
  εSparseBase : ℝ
  dLayer : ℝ
  dBase : ℝ
  θ : ℝ
  εBoth : ℝ
  εSparseBoth : ℝ
  μBoth : ℝ
  ηBoth : ℝ
  d₀Both : ℝ
  dBoth : ℝ
  KBoth : ℝ
  reserveBoth : ℝ
  slackBoth : ℝ
  aBoth : ℝ
  wantBoth : ℕ → ℕ
  coversBoth : ℕ → ℕ
  layerAmbient : Finset (Sym2 (Fin N)) → Prop
  baseAmbient : Finset (Sym2 (Fin N)) → Prop
  targetPositive : 0 < m
  orderAtLeastTwo : 2 ≤ N
  cliqueAtLeastTwo : 2 ≤ cliqueSize
  regionPositive : 0 < α
  regionAtMostOne : α ≤ 1
  trimNonnegative : 0 ≤ ρ
  regionFloor : α*(N:ℝ) ≤ largeSize
  coverLoss : η ≤ α/4
  layersLower : probability δ N*(N:ℝ)/(6*(C:ℝ)) ≤ z
  coreRoom : γMono*(N:ℝ) ≤ coreSize
  orderRoom : (m:ℝ) ≤ βMono*N
  layerRequirements : LayerRequirements N m minimum C cliqueSize groups tLayer
    α ρ βLayer εLayer γLayerUpper μLayer
  baseRequirements : BaseRequirements N C cliqueSize ramsey tBase
    α ρ βBase εBase γBaseUpper μBase τ (probability δ N) (baseThinning C N δ)
  bothRequirements : BothRequirements N C largeSize (probability δ N) (baseThinning C N δ)
    γBaseUpper εBoth εSparseBoth μBoth d₀Both aBoth
  conditionalRoom : θ+441*(2*Real.exp (-(N:ℝ))) < 1
  layerWidths : ∀ b : ℕ, 0 < b → μLayer*(N:ℝ) ≤ b → b ≤ N →
    ∃ s : SparseParameters (Fintype.card (Fin N)) b m minimum coreSize
        (unionRate z (layerThinning C N)) εSparseLayer dLayer,
      s.μ = μLayer ∧ ∀ E, layerAmbient E → s.good E
  baseWidths : ∀ b : ℕ, 0 < b → μBase*(N:ℝ) ≤ b → b ≤ N →
    ∃ s : SparseParameters (Fintype.card (Fin N)) b m minimum coreSize
        (baseThinning C N δ) εSparseBase dBase,
      ∀ E, baseAmbient E → s.good E
  bothWidths : ∀ b : ℕ, 0 < b → μBoth*(N:ℝ) ≤ b → b ≤ N →
    Nonempty (WidthBudget N b m minimum (baseThinning C N δ) εSparseBoth ηBoth d₀Both dBoth
      KBoth reserveBoth slackBoth aBoth wantBoth coversBoth)
  layerEps : 4*εLayer ≤ εSparseLayer
  layerDense : dLayer ≤ (SteinerDensifierRed.paperTau groups (3*βLayer) 1/2)*
    unionRate z (layerThinning C N)
  baseEps : 4*εBase ≤ εSparseBase
  baseDense : dBase ≤ (τ/2)*baseThinning C N δ

def CallbackData.bothAmbient {C N z m : ℕ} {δ η : ℝ} (P : CallbackData C N z m δ η)
    (E : Finset (Sym2 (Fin N))) : Prop :=
  SteinerSparseAmbient.Good E P.rBoth P.wantBoth P.coversBoth P.μBoth P.εSparseBoth P.ηBoth
    (baseThinning C N δ) P.KBoth P.reserveBoth P.slackBoth P.aBoth

/-- The two base events and the compatible tagged draws use the same selected blocks. -/
structure Selection {C d m : ℕ} [Fact C.Prime] {δ η : ℝ}
    (P : CallbackData C (C^d) (layerCount C δ (C^d)) m δ η) where
  base : BaseWitness C d δ P.γBaseUpper η P.θ P.βBase P.ρ
    (fun E => ¬P.bothAmbient E) (fun E => ¬P.baseAmbient E)
  canonical : SteinerCanonicalHostPacking.Reindexed base.packing.selected C
    (layerCount C δ (C^d)) δ η
  activation : Finset (Fin (layerCount C δ (C^d)) × Finset (Finset (Fin (C^d))))
  supported : activation ⊆ canonical.packing.activations
  good : GoodActivation canonical.packing δ P.γLayerUpper P.βLayer P.test
    (SteinerCanonicalDenseEvents.Good canonical P.γMono P.βMono P.βLayer P.μLayer
      (3*coreWidth P.minimum+2) (coreWidth P.minimum)) activation
  draws : ∀ red : SimpleGraph (Fin (C^d)), red ≤ canonical.packing.host activation →
    ∃ draw, Compatible canonical.packing activation (layerThinning C (C^d)) P.εLayer
      (SteinerDensifierRed.paperTau P.groups (3*P.βLayer) 1) P.μLayer P.layerAmbient red draw

set_option maxHeartbeats 850000 in
theorem ramsey_on_selected {C d m : ℕ} [Fact C.Prime] {δ η : ℝ}
    (P : CallbackData C (C^d) (layerCount C δ (C^d)) m δ η) (S : Selection P)
    (δHalf : δ < 1/2) :
    let F := S.canonical.packing.host S.activation
    (F.edgeSet.ncard:ℝ) ≤ ((C^d:ℕ):ℝ)^(3/2+2*δ:ℝ) ∧
      ∀ (V : Type) [Fintype V] (T : SimpleGraph V), Fintype.card V ≤ m →
        (∀ a, T.degree a ≤ 3) → ∀ red : SimpleGraph (Fin (C^d)), red ≤ F →
        T.IsContained red ∨ T.IsContained (F \ red) := by
  let N := C^d
  let z := layerCount C δ N
  let p := probability δ N
  let q := baseThinning C N δ
  have C2 : 2 ≤ C := (Fact.out : C.Prime).two_le
  have N2 : 2 ≤ N := P.orderAtLeastTwo
  have : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have pMem : p ∈ Set.Ioo 0 1 := SteinerBaseRateWindow.probability_mem_open N2 δHalf
  have qMem : q ∈ Set.Ioo 0 1 := SteinerBaseRateWindow.base_rate_mem
    (Nat.choose_pos C2) N2 δHalf
  have design := SteinerAffineFinDesign.prime_power_design C d
  have active (j) (hj : j ∈ SteinerAffineFinDesign.blocks C d) :
      p = activeProb (blockEdges id j) q :=
    SteinerBaseRateWindow.exact_block_activation id j C2 (design.2 j hj) pMem.2.le
  obtain ⟨bothConditional,baseConditional⟩ := S.base.conditional_bounds
    pMem.1 qMem.1.le qMem.2.le active
  have orderPositive : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have blockPositive : (0:ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have zPositive : (0:ℝ) < z :=
    (div_pos (mul_pos pMem.1 orderPositive) (mul_pos (by norm_num) blockPositive)).trans_le P.layersLower
  have z0 : 0 < z := by exact_mod_cast zPositive
  have layerWidths (b : ℕ) (b0 : 0 < b) (lo : P.μLayer*(N:ℝ) ≤ b) (hi : b ≤ N) :
      ∃ s : SparseParameters (Fintype.card (Fin N)) b m P.minimum P.coreSize
          (unionRate S.canonical.packing.layers.card (layerThinning C N)) P.εSparseLayer P.dLayer,
        s.μ = P.μLayer ∧ ∀ E, P.layerAmbient E → s.good E := by
    rw [S.canonical.tagCount]
    exact P.layerWidths b b0 lo hi
  have layerDense : P.dLayer ≤ (SteinerDensifierRed.paperTau P.groups (3*P.βLayer) 1/2)*
      unionRate S.canonical.packing.layers.card (layerThinning C N) := by
    rw [S.canonical.tagCount]
    exact P.layerDense
  have callbacks := SteinerFixedHostCallbacks.of_activation (qLayer := layerThinning C N)
    S.canonical S.activation S.supported (SteinerAffineFinDesign.blocks C d) design.1
    S.base.selected_sub design.2 m P.minimum P.coreSize P.largeSize P.cliqueSize P.groups
    P.tLayer P.ramsey P.tBase P.rBoth P.targetPositive C2 P.cliqueAtLeastTwo P.orderAtLeastTwo z0
    P.regionPositive P.regionAtMostOne P.trimNonnegative P.regionFloor P.coverLoss P.layersLower
    P.coreRoom P.orderRoom P.layerRequirements P.baseRequirements P.bothRequirements
    P.test S.good S.base.window S.base.robust pMem.1 qMem.1 qMem.2.le active
    P.layerAmbient P.baseAmbient baseConditional.le P.conditionalRoom layerWidths P.baseWidths
    P.layerEps layerDense P.baseEps P.baseDense P.wantBoth P.coversBoth bothConditional.le P.bothWidths
  refine ⟨?_,?_⟩
  · have edge := S.good.budget
    unfold SteinerFixedHostBudget.Packing.EdgeBound at edge
    simpa only [Fintype.card_fin] using edge
  · intro V _ T order degree
    exact ramsey_of_extractors T (S.canonical.packing.host S.activation) m P.minimum P.coreSize P.largeSize
      degree P.targetPositive order _ S.draws callbacks

theorem on_affine_orders (C : ℕ) [Fact C.Prime] {μ δ η : ℝ} (δHalf : δ < 1/2)
    (ready : ∀ᶠ d : ℕ in atTop,
      ∃ P : CallbackData C (C^d) (layerCount C δ (C^d))
          (SteinerPreparedCellNumeric.targetSize μ (C^d)) δ η,
        Nonempty (Selection P)) : SteinerAffineCubicHosts.OnAffineOrders C μ δ := by
  apply SteinerAffineCubicHosts.onAffineOrders_of_exponents (Fact.out : C.Prime).two_le
  filter_upwards [ready] with d hd
  obtain ⟨P,⟨S⟩⟩ := hd
  obtain ⟨edges,ramsey⟩ := ramsey_on_selected P S δHalf
  intro V _ T order degree
  exact ⟨S.canonical.packing.host S.activation,edges,ramsey V T (Nat.le_floor order) degree⟩

end SteinerAssembleAffine
