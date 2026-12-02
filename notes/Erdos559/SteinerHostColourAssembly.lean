import notes.Erdos559.SteinerUniversalColourCases
import notes.Erdos559.SteinerEqualCellRedCuts
import notes.Erdos559.SteinerPreparedCellEmbedding
import notes.Erdos559.SteinerCycleBudget

/-!
# The finite monochromatic host assembly

Each colour case must supply equal-size regular cells in an actual sparse
subgraph together with its ambient sample and finite bounds. The reserve
may be trimmed before the core is embedded.
-/

open Finset SimpleGraph
open SteinerPreparedInheritedCells SteinerUniversalColourCases
open scoped Classical

namespace SteinerHostColourAssembly

variable {V : Type*}

/-- The density used by the inheritance notes is the real cast of
Mathlib's rational edge density. -/
theorem density_eq_edgeDensity (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    SparsePairs.density G X Y = (G.edgeDensity X Y : ℝ) := by
  rw [SteinerSubcutTransfer.density_inst G inferInstance X Y, G.edgeDensity_def]
  push_cast
  rfl

/-- Convert the team regular-cell inequality to the inheritance API. -/
theorem regular_of_edgeDensity (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) (ε p : ℝ) (apart : Disjoint X Y)
    (regular : ∀ U ⊆ X, ∀ W ⊆ Y, ε*(X.card:ℝ) ≤ U.card → ε*(Y.card:ℝ) ≤ W.card →
      |(G.edgeDensity U W : ℝ) - (G.edgeDensity X Y : ℝ)| ≤ ε*p) :
    SparsePairs.Regular G ε p X Y := by
  refine ⟨apart,?_⟩
  intro U subU W subW sizeU sizeW
  rw [density_eq_edgeDensity, density_eq_edgeDensity]
  exact regular U subU W subW sizeU sizeW

abbrev coreWidth (minimum : ℕ) : ℕ :=
  let L := minimum-1
  (L/2+2)*3^(L/2+1)

/-- The graph and quantitative input that a cell-extraction argument
must actually produce in the selected colour. -/
structure ExtractedCells [Fintype V] (H : SimpleGraph V) (m minimum : ℕ) where
  graph : SimpleGraph V
  monochromatic : graph ≤ H
  sample : Finset (Sym2 V)
  supported : graph ≤ fromEdgeSet (sample : Set (Sym2 V))
  original : Cell → Finset V
  width : ℕ
  equal : ∀ i, (original i).card = width
  p : ℝ
  p0 : 0 < p
  ε : ℝ
  ε0 : 0 < ε
  η : ℝ
  η0 : 0 < η
  d₀ : ℝ
  d : ℝ
  regular : ∀ ⦃i j⦄, i ≠ j → SparsePairs.Regular graph ε p (original i) (original j)
  dense : ∀ ⦃i j⦄, i ≠ j → d₀ ≤ SparsePairs.density graph (original i) (original j)
  inheritedMargin : d ≤ d₀-η*p/2
  γ : ℝ
  r : ℕ
  q : ℕ → ℕ
  covers : ℕ → ℕ
  goodInheritance : SteinerEqualCutInheritance.Good sample r q covers γ ε η p
  large : γ*(Fintype.card V : ℝ) ≤ width
  wantPos : 0 < q width
  coverBudget : (((Fintype.card Cell)^2*(2*covers width) : ℕ) : ℝ) ≤ (1/2:ℝ)*width
  trimBudget : 20*(2*ε) ≤ 1/4
  trimDensity : 19*ε*p ≤ d₀
  K : ℝ
  K0 : 0 < K
  reserveFraction : ℝ
  goodCuts : SteinerReserveGraph.Good p K reserveFraction sample
  usedLinear : reserveFraction*(Fintype.card V : ℝ) ≤ m
  wantRoom : (q width : ℝ) ≤ (d₀-ε*p)*width/20
  roundLarge : 20 ≤ (d₀-ε*p)*width
  reserveCharge : 60*K ≤ p*((d₀-ε*p)*width)
  targetCharge : 40*p*m ≤ (d₀-ε*p)*width
  targetRoom : (m:ℝ) ≤ (3/32:ℝ)*width
  l : ℕ
  w : ℕ
  lp : 2 ≤ l
  lengthRoom : l+l < minimum
  wp : 0 < w
  α : ℝ
  β : ℝ
  alpha : η < α
  alphaHalf : α ≤ 1/2
  beta : η < β
  betaHalf : β ≤ 1/2
  sliceSize : α*(q width:ℝ) ≤ w
  poolRoom : (l+l+1)*w ≤ q width
  small : 2*(η/α) ≤ 1/4
  densePos : 0 < d-η*p
  trimRoom : (η/α)*p ≤ (d-η*p)/4
  ell : ℝ
  ell0 : 0 < ell
  goodArm : SteinerArmExpansionEvent.Good p ell sample
  armDegree : ell*(Fintype.card V : ℝ)*p^2 ≤ (d-η*p)/2*w
  armExit : 2*(η/α)*(w:ℝ) ≤ ell*(Fintype.card V : ℝ)*p/2
  armGrowth : ell*(Fintype.card V : ℝ)*p/2 ≤
    (ell*(Fintype.card V : ℝ)*p^2/(48*Real.log (Fintype.card V)))^(l-2)*
      (ell*(Fintype.card V : ℝ)*p^2)
  endRoom : β*(q width:ℝ) ≤ (1-2*(η/α))*((3/4:ℝ)*w)
  midRoom : β*(q width:ℝ) + ((l+l+1)*w : ℕ) ≤ q width
  smallMid : 2*(η/β) ≤ 1/4
  trimRoomMid : (η/β)*p ≤ (d-η*p)/4
  L : ℕ
  k : ℕ
  linkMargin : (L:ℝ) ≤ (d-η*p)/2*(β*q width)
  δ : ℝ
  bankEta : ℝ
  bankEta0 : 0 < bankEta
  c : ℝ
  c0 : 0 ≤ c
  goodCommon : SteinerCommonNeighborhoods.Uniform 2 p δ sample
  bankGap : 2*δ < bankEta
  bankScale : 8 ≤ (bankEta-2*δ)*(Fintype.card V : ℝ)*p^2
  bankSmall : c*(8/(bankEta-2*δ)) + p^2 ≤ δ/4
  bankFirst : (m:ℝ) < c*(Fintype.card V : ℝ)
  bankLast : c*(Fintype.card V : ℝ)*
    (8/(bankEta-2*δ)/((Fintype.card V : ℝ)*p^2))^k ≤ 1
  bankSupply : bankEta*(Fintype.card V : ℝ)*p^2 ≤ (L:ℝ)/(8*(k+1))
  bankSplit : (m:ℝ)*((Fintype.card V : ℝ)+1)*(k+1)*
    (2*Real.exp (-(L:ℝ)/(96*(k+1)))) < 1

set_option maxHeartbeats 850000 in
/-- Trim the original cells and apply the embedding with the core
universe on the retained reserve. -/
theorem embed_from_cells {F : Type} [Fintype F] [Fintype V] [Nonempty V]
    (T : SimpleGraph F) (H coreHost : SimpleGraph V) (m minimum threshold : ℕ)
    (degree : ∀ a, T.degree a ≤ 3) (m1 : 1 ≤ m) (order : Fintype.card F ≤ m)
    (data : ExtractedCells H m minimum)
    (reserveSize : (threshold:ℝ) ≤ (3/8:ℝ)*data.width)
    (core : ∀ S ⊆ data.original none, threshold ≤ S.card →
      SteinerMonochromaticTree.Universal (SteinerMatchingLayerMono.restrictTo coreHost S ⊓ H)
        m (3*coreWidth minimum+2) (coreWidth minimum)) :
    T.IsContained H := by
  let M := (data.d₀-data.ε*data.p)*(data.width:ℝ)
  let full := ⌊M/4⌋₊
  let want := data.q data.width
  have ep : 0 ≤ data.ε*data.p := mul_nonneg data.ε0.le data.p0.le
  have densityRoom := data.trimDensity
  have dense0 : 0 ≤ data.d₀-data.ε*data.p := by nlinarith only [densityRoom,ep]
  have trimLink : 2*data.ε*data.p ≤ (data.d₀-data.ε*data.p)/4 := by
    nlinarith only [densityRoom,ep]
  have reserveDensity : 0 ≤ data.d₀-3*data.ε*data.p := by
    nlinarith only [densityRoom,ep]
  have reserveLinks : (4*data.ε)*data.p ≤ (data.d₀-3*data.ε*data.p)/4 := by
    nlinarith only [densityRoom]
  have trimBudget := data.trimBudget
  have quarter : data.ε < 1/4 := by linarith only [trimBudget]
  have epsTrimPos : 0 < 4*data.ε := mul_pos (by norm_num) data.ε0
  have epsTrimHalf : 4*data.ε ≤ 1/2 := by linarith only [trimBudget]
  obtain ⟨_,_,fullUp,spareRaw,cutRaw⟩ := SteinerCyclePlacement.rounded_budget data.p data.K M m
    data.p0 data.K0 data.roundLarge data.reserveCharge data.targetCharge
  have wantLe : want ≤ ⌊M/20⌋₊ := Nat.le_floor data.wantRoom
  have fullFit : (full:ℝ) ≤ (data.d₀-data.ε*data.p)/4*data.width := by
    calc
      _ ≤ M/4 := fullUp
      _ = _ := by dsimp [M]; ring
  have spare : want+3*(⌈data.K/data.p⌉₊-1) ≤ full :=
    (Nat.add_le_add_right wantLe _).trans spareRaw
  have cutGap : 4*data.p*m < ((full-want : ℕ) : ℝ) :=
    cutRaw.trans_le (by exact_mod_cast Nat.sub_le_sub_left wantLe full)
  obtain ⟨ready⟩ := SteinerEqualCellRedCuts.prepare data.graph data.sample data.supported
    data.original data.r data.width full data.q data.covers data.goodInheritance
    data.equal data.large data.wantPos data.p0.le data.ε0 quarter dense0 trimLink
    data.trimBudget data.coverBudget fullFit (fun {_ _} ne => data.regular ne)
    (fun {_ _} ne => data.dense ne) data.inheritedMargin
  have readyReserve : threshold ≤ ready.reserve.card := by
    have bound : (threshold:ℝ) ≤ (ready.reserve.card:ℝ) := calc
      (threshold:ℝ) ≤ (3/8:ℝ)*data.width := reserveSize
      _ = (3/8:ℝ)*(data.original none).card := by rw [data.equal]
      _ ≤ _ := ready.reserveSize
    exact_mod_cast bound
  have targetRoom (i : Label) : (m:ℝ) ≤ (1/4:ℝ)*((3/8:ℝ)*(data.original (some i)).card) := by
    rw [data.equal]
    calc
      _ ≤ (3/32:ℝ)*data.width := data.targetRoom
      _ = _ := by ring
  have candidateRoom (i : Label) :
      (want:ℝ) ≤ (data.d₀-3*data.ε*data.p)/2*((3/8:ℝ)*(data.original (some i)).card) := by
    rw [data.equal]
    have coeff : (data.d₀-data.ε*data.p)/20 ≤ (data.d₀-3*data.ε*data.p)/2*(3/8:ℝ) := by
      nlinarith only [densityRoom,ep]
    calc
      _ ≤ M/20 := data.wantRoom
      _ = ((data.d₀-data.ε*data.p)/20)*(data.width:ℝ) := by dsimp [M]; ring
      _ ≤ ((data.d₀-3*data.ε*data.p)/2*(3/8:ℝ))*(data.width:ℝ) :=
        mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg _)
      _ = _ := by ring
  have reserveCapacity : (m:ℝ) ≤ (1-4*data.ε)*((3/8:ℝ)*(data.original none).card) := by
    rw [data.equal]
    have coeff : (3/32:ℝ) ≤ (1-4*data.ε)*(3/8:ℝ) := by linarith only [epsTrimHalf]
    calc
      _ ≤ (3/32:ℝ)*data.width := data.targetRoom
      _ ≤ ((1-4*data.ε)*(3/8:ℝ))*(data.width:ℝ) :=
        mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg _)
      _ = _ := by ring
  exact SteinerPreparedCellEmbedding.embed T data.graph H coreHost data.monochromatic
    degree minimum data.original m want full ready m1 order
    (core ready.reserve ready.reserveSub readyReserve) data.p0 data.K0 data.sample
    data.supported data.goodCuts data.goodCommon data.goodArm data.usedLinear cutGap spare
    epsTrimPos epsTrimHalf reserveDensity reserveLinks targetRoom candidateRoom reserveCapacity
    data.l data.w data.lp data.lengthRoom data.wp data.η0 data.alpha data.alphaHalf
    data.beta data.betaHalf data.sliceSize data.poolRoom data.small data.densePos data.trimRoom
    data.ell0 data.armDegree data.armExit data.armGrowth data.endRoom data.midRoom
    data.smallMid data.trimRoomMid data.L data.k data.linkMargin data.bankEta0 data.c0 data.bankGap
    data.bankScale data.bankSmall data.bankFirst data.bankLast data.bankSupply data.bankSplit


/-- The selected colour in a fixed dense host. -/
def colourHost (H red : SimpleGraph V) : Bool → SimpleGraph V
  | false => H \ red
  | true => red

private theorem reserve_colour_le (H red : SimpleGraph V) (S : Finset V) (colour : Bool) :
    colourGraph H red S colour ≤ SteinerMatchingLayerMono.restrictTo H S ⊓
      colourHost H red colour := by
  cases colour with
  | false =>
    intro x y e
    exact ⟨e.1,e.1.2.2,e.2⟩
  | true =>
    exact le_rfl

private theorem two_colour_result {F : Type} {T : SimpleGraph F} {H red : SimpleGraph V}
    (colour : Bool) (copy : T.IsContained (colourHost H red colour)) :
    T.IsContained red ∨ T.IsContained (H \ red) := by
  cases colour with
  | false => exact Or.inr copy
  | true => exact Or.inl copy

/-- The matching-layer dichotomy and the two actual cell extractions
for a fixed colouring and compatible draw. -/
structure ColourExtractors [Fintype V] {Draw : Type*} (H : SimpleGraph V)
    (m minimum coreSize largeSize : ℕ) (compatible : SimpleGraph V → Draw → Prop) : Prop where
  localUniversal : ∀ red : SimpleGraph V, red ≤ H → ∀ S : Finset V, coreSize ≤ S.card →
      SteinerMonochromaticTree.Universal (colourGraph H red S false)
        m (3*coreWidth minimum+2) (coreWidth minimum) ∨
      SteinerMonochromaticTree.Universal (colourGraph H red S true)
        m (3*coreWidth minimum+2) (coreWidth minimum)
  extractBoth : ∀ red : SimpleGraph V, red ≤ H → ∀ draw, compatible red draw →
      (∀ S : Finset V, largeSize ≤ S.card → ∀ colour,
        SteinerMonochromaticTree.Universal (colourGraph H red S colour)
          m (3*coreWidth minimum+2) (coreWidth minimum)) →
      ∃ colour, ∃ data : ExtractedCells (colourHost H red colour) m minimum,
        (largeSize:ℝ) ≤ (3/8:ℝ)*data.width
  extractOne : ∀ red : SimpleGraph V, red ≤ H → ∀ draw, compatible red draw →
      ∀ S : Finset V, largeSize ≤ S.card → ∀ colour,
      ¬SteinerMonochromaticTree.Universal (colourGraph H red S colour)
        m (3*coreWidth minimum+2) (coreWidth minimum) →
      (∀ U ⊆ S, coreSize ≤ U.card →
        SteinerMonochromaticTree.Universal (colourGraph H red U (!colour))
          m (3*coreWidth minimum+2) (coreWidth minimum)) →
      ∃ data : ExtractedCells (colourHost H red (!colour)) m minimum,
        (∀ i, data.original i ⊆ S) ∧ (coreSize:ℝ) ≤ (3/8:ℝ)*data.width

set_option maxHeartbeats 850000 in
/-- A fixed host is Ramsey for the target if the two cell extractors
give their regular cells and finite budgets. The compatible draws may
depend on the colouring, as in the dense-activation selection theorem. -/
theorem ramsey_of_extractors {F : Type} [Fintype F] [Fintype V] [Nonempty V] {Draw : Type*}
    (T : SimpleGraph F) (H : SimpleGraph V) (m minimum coreSize largeSize : ℕ)
    (degree : ∀ a, T.degree a ≤ 3) (m1 : 1 ≤ m) (order : Fintype.card F ≤ m)
    (compatible : SimpleGraph V → Draw → Prop)
    (existsDraw : ∀ red : SimpleGraph V, red ≤ H → ∃ draw, compatible red draw)
    (extractors : ColourExtractors H m minimum coreSize largeSize compatible) :
    ∀ red : SimpleGraph V, red ≤ H →
      T.IsContained red ∨ T.IsContained (H \ red) := by
  intro red bounds
  obtain ⟨draw,works⟩ := existsDraw red bounds
  refine SteinerUniversalColourCases.dispatch H red m (3*coreWidth minimum+2) (coreWidth minimum)
    coreSize largeSize (extractors.localUniversal red bounds) ?_ ?_
  · intro both
    obtain ⟨colour,data,room⟩ := extractors.extractBoth red bounds draw works both
    apply two_colour_result colour
    exact embed_from_cells T (colourHost H red colour) H m minimum largeSize degree m1 order
      data room (fun S _ large => universal_mono (reserve_colour_le H red S colour)
        (both S large colour))
  · intro S large colour absent opposite
    obtain ⟨data,inside,room⟩ := extractors.extractOne red bounds draw works S large colour absent opposite
    apply two_colour_result (!colour)
    exact embed_from_cells T (colourHost H red (!colour)) H m minimum coreSize degree m1 order
      data room (fun U sub enough => universal_mono (reserve_colour_le H red U (!colour))
        (opposite U (sub.trans (inside none)) enough))


/-- The dense activation and its compatible draws are chosen by the
selection input. The host can depend on that activation and is fixed
before the universal quantifier over colourings. -/
theorem ramsey_of_activation {F : Type} [Fintype F] [Fintype V] [Nonempty V]
    {Activation Draw : Type*} (T : SimpleGraph F) (host : Activation → SimpleGraph V)
    (m minimum coreSize largeSize : ℕ)
    (degree : ∀ a, T.degree a ≤ 3) (m1 : 1 ≤ m) (order : Fintype.card F ≤ m)
    (denseGood : Activation → Prop) (compatible : Activation → SimpleGraph V → Draw → Prop)
    (selected : ∃ A, denseGood A ∧ ∀ red : SimpleGraph V, red ≤ host A →
      ∃ draw, compatible A red draw)
    (extractors : ∀ A, denseGood A →
      ColourExtractors (host A) m minimum coreSize largeSize (compatible A)) :
    ∃ A, denseGood A ∧ ∀ red : SimpleGraph V, red ≤ host A →
      T.IsContained red ∨ T.IsContained (host A \ red) := by
  obtain ⟨A,good,draws⟩ := selected
  exact ⟨A,good,ramsey_of_extractors T (host A) m minimum coreSize largeSize degree m1 order
    (compatible A) draws (extractors A good)⟩

end SteinerHostColourAssembly

