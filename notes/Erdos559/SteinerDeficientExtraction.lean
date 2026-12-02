import notes.Erdos559.SteinerBothColourExtraction
import notes.Erdos559.SteinerDeficientColourRegion
import notes.Erdos559.SteinerDensifierRegularCells
import notes.Erdos559.SteinerDeletionRegularCells
import notes.Erdos559.SteinerLayerRegularityTransfer

/-!
# Cell extraction in a deficient-colour region

A missing tree blow-up selects the densifier or deletion alternative
inside the large region. The layered transfer uses the genuine
opposite colour and the full ambient sparse sample.
-/

open Finset SimpleGraph
open SteinerPreparedInheritedCells SteinerHostColourAssembly SteinerUniversalColourCases
open SteinerCut SteinerEdgePartition SteinerConditioning BlockThinning
open scoped Classical

namespace SteinerDeficientExtraction

variable {V I J : Type*}

def DenseFamily (G : SimpleGraph V) (region : Finset V) (b : ℕ) (ε p d : ℝ) : Prop :=
  ∃ S : Finset (Finset V), S.card = 21 ∧ (∀ X ∈ S, X ⊆ region ∧ X.card = b) ∧
    ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y →
      SparsePairs.Regular G ε p X Y ∧ d ≤ SparsePairs.density G X Y

def DeletionFamily [Fintype V] (B : SimpleGraph V) (W : I → J → Finset V)
    (layers : Finset I) (labels : I → Finset J) (region : Finset V)
    (γ ρ : ℝ) (C c : ℕ) : Prop :=
  ∃ G ⊆ layers, layers.card ≤ 2*G.card ∧ ∀ i ∈ G,
    ∃ K ⊆ SteinerRichMatchingLayer.rich (labels i) (W i) region γ C,
      γ*Fintype.card V ≤ 4*C*K.card ∧
      ∀ j ∈ K, ∃ Z ⊆ region ∩ W i j, (Z.card:ℝ) ≤ ρ*C ∧
        ¬∃ U ⊆ (region ∩ W i j) \ Z, U.card = c ∧ B.IsClique (U : Set V)

private theorem active_edge (W : I → J → Finset V) (A : Finset (I × Finset J))
    {i : I} {j k : J} (ne : j ≠ k) (picked : (i,{j,k}) ∈ A)
    {x y : V} (hx : x ∈ W i j) (hy : y ∈ W i k) (xy : x ≠ y) :
    (SteinerLayerCuts.graph W A).Adj x y := by
  refine ⟨Finset.mem_biUnion.mpr ⟨(i,{j,k}),picked,?_⟩,xy⟩
  rw [SteinerBipartiteCells.pool_pair _ ne]
  exact (CrossPairCount.mem_across ⊤ (W i j) (W i k) _).mpr ⟨x,hx,y,hy,xy,rfl⟩

set_option maxHeartbeats 850000 in
/-- Apply the checked matching-layer alternatives to a witness from the
failed colour universe. The dense output is already in the genuine
opposite colour, and the other output is the deletion-majority witness. -/
theorem dense_or_deletion [Fintype V] [Nonempty V] [Nonempty J]
    (H red : SimpleGraph V) (redSub : red ≤ H) (region : Finset V) (missingColour : Bool)
    (m minimum : ℕ) (m0 : 0 < m)
    (missing : ¬SteinerMonochromaticTree.Universal (colourGraph H red region missingColour)
      m (3*coreWidth minimum+2) (coreWidth minimum))
    (W : I → J → Finset V) (labels : I → Finset J) (L : Finset I) (L0 : L.Nonempty)
    (A : Finset (I × Finset J)) (subA : A ⊆ SteinerLayerCoupling.cells L labels)
    (layerSub : SteinerLayerCuts.graph W A ≤ H)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint (W i))
    (C c q b : ℕ) (C0 : 0 < C) (c0 : 0 < c) (q42 : 42 ≤ q)
    (size : ∀ i ∈ L, ∀ j ∈ labels i, (W i j).card = C)
    (cliqueRoom :
      ((3*coreWidth minimum+2)+(3*coreWidth minimum+2)^2)*coreWidth minimum ≤ c)
    {γ ρ β₀ εCount pBlock ε d : ℝ} (γ0 : 0 ≤ γ) (ρ0 : 0 ≤ ρ) (β0 : 0 < β₀)
    (epsCount0 : 0 ≤ εCount) (p0 : 0 ≤ pBlock) (p1 : pBlock ≤ 1) (packRoom : 2*c ≤ ρ*C)
    (layerLoss : ∀ i ∈ L,
      ((Finset.univ \ (labels i).biUnion (W i)).card:ℝ) ≤ γ*Fintype.card V/4)
    (regionSize : γ*(Fintype.card V:ℝ) ≤ region.card)
    (mass : 160*(m:ℝ)*((3*coreWidth minimum+2:ℕ):ℝ)^2*q*c ≤ γ*ρ*Fintype.card V)
    (T : Finset (Finset V)) (bad : Finset (Finset (Finset V)))
    (badPairs : bad ⊆ T.powersetCard 2)
    (cellApart : (T : Set (Finset V)).PairwiseDisjoint id)
    (cellSize : ∀ X ∈ T, X.card = b) (b0 : 0 < b)
    (inside : ∀ X ∈ T, X ⊆ region)
    (incidence : 240*((3*coreWidth minimum+2:ℕ):ℝ)^2*q*β₀ ≤ γ*ρ)
    (partitionLoss : ((region \ T.biUnion id).card:ℝ) ≤ β₀*Fintype.card V)
    (many : 42 ≤ β₀*T.card)
    (few : (bad.card:ℝ) ≤ εCount*(T.card:ℝ)^2)
    (hierarchy : εCount ≤ (β₀/2)^21 / (2*(Nat.factorial 21:ℝ)))
    (room :
      (SteinerBicliqueDensity.threshold
        (((3*coreWidth minimum+2)+(3*coreWidth minimum+2)^2)*coreWidth minimum):ℝ) ≤
        (c:ℝ)/(12*T.card))
    (sample : SteinerDensifierRedSampling.GoodOutcome W L labels pBlock β₀ b A)
    (regular : ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → ({X,Y}:Finset (Finset V)) ∉ bad →
      SparsePairs.Regular
        (SteinerConditionalRegular.baseGraph W A (colourHost H red (!missingColour)))
        ε (SteinerUnionRate.unionRate L.card pBlock) X Y)
    (density : d ≤ SteinerDensifierRed.paperTau q (3*β₀) 1 *
      SteinerUnionRate.unionRate L.card pBlock) :
    DenseFamily
      (SteinerConditionalRegular.baseGraph W A (colourHost H red (!missingColour)))
      region b ε (SteinerUnionRate.unionRate L.card pBlock) d ∨
    DeletionFamily (colourGraph H red region missingColour) W L labels region γ ρ C c := by
  let k := coreWidth minimum
  let D := 3*k+2
  let B := colourGraph H red region missingColour
  let R := H \ B
  have k0 : 0 < k := by dsimp [k,coreWidth]; positivity
  have D0 : 0 < D := by dsimp [D]; omega
  obtain ⟨X,finite,tree,root,treeOK,order,degree,excluded⟩ :=
    SteinerDeficientColourRegion.witness_tree B m D k missing
  let : Fintype X := finite
  have colored (i : I) (hi : i ∈ L) (U V₀ : Finset V)
      (j : J) (hj : j ∈ labels i) (l : J) (hl : l ∈ labels i)
      (u : U ⊆ W i j) (v : V₀ ⊆ W i l) (ne : j ≠ l) (act : (i,{j,l}) ∈ A)
      (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ V₀) : R.Adj x y ∨ B.Adj x y := by
    have different := ((matching i hi) hj hl ne).forall_ne_finset (u hx) (v hy)
    exact SteinerDeficientColourRegion.covered H red region missingColour
      (layerSub (active_edge W A ne act (u hx) (v hy) different))
  rcases SteinerDensifierRegularCells.from_matching tree treeOK root W labels L L0 A subA
    matching B R region C c k D m q b C0 c0 k0 D0 m0 q42 size degree order cliqueRoom
    γ0 ρ0 β0 epsCount0 p0 p1 packRoom layerLoss regionSize mass excluded
    T bad badPairs cellApart cellSize b0 incidence partitionLoss many few hierarchy room
    sample colored with dense | cuts
  · left
    obtain ⟨S,subS,count,quality⟩ := dense
    refine ⟨S,count,fun X hX => ⟨inside X (subS hX),cellSize X (subS hX)⟩,?_⟩
    intro X hX Y hY ne
    obtain ⟨clean,lower⟩ := quality X hX Y hY ne
    let P := SteinerUnionRate.unionRate L.card pBlock
    have reg := regular X (subS hX) Y (subS hY) ne clean
    have zero := SteinerDeficientColourRegion.cut_quality H red (SteinerLayerCuts.graph W A)
      redSub region X Y missingColour (inside X (subS hX)) (inside Y (subS hY)) ε P 0
    have complemented := (zero.mpr ⟨reg,SparsePairs.density_nonneg _ _ _⟩).1
    exact (SteinerDeficientColourRegion.cut_quality H red (SteinerLayerCuts.graph W A)
      redSub region X Y missingColour (inside X (subS hX)) (inside Y (subS hY)) ε P d).mp
      ⟨complemented,density.trans lower⟩
  · exact Or.inr cuts


/-- Convert the deletion-majority output via the checked robust
base-block extraction. The retained matching labels need only cover
a subfamily of the chosen base activation. -/
theorem deletion_dense [Fintype V] {t C c k r b minBlocks maxBad : ℕ}
    (H red : SimpleGraph V) (redSub : red ≤ H) (region : Finset V) (missingColour : Bool)
    (W : J → Finset V) (blocks A : Finset J) (design : PairDesign W blocks)
    (subA : A ⊆ blocks) (baseSub : blockGraph W A ≤ H)
    (L : Finset I) (labels : I → Finset J)
    (activeLabels : L.biUnion labels ⊆ A)
    (labelApart : (L : Set I).PairwiseDisjoint labels)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint W)
    (size : ∀ i ∈ L, ∀ j ∈ labels i, (W j).card = C)
    (C0 : 0 < C) (c2 : 2 ≤ c) (r2 : 2 ≤ r)
    {β γ ρ ε p τ : ℝ} (γ0 : 0 ≤ γ) (small : ρ ≤ γ/16)
    (deletions : DeletionFamily (colourGraph H red region missingColour) (fun _ => W)
      L labels region γ ρ C c)
    (P : SteinerRobustSampling.AdmissibleParts V (Fin t) C β)
    (T : Finset (Fin t)) (bad : Finset (Finset (Fin t)))
    (exceptional : (L.biUnion labels ∩
      SteinerRobustSampling.exceptional W blocks P ρ).card ≤ maxBad)
    (enough : ((minBlocks+maxBad:ℕ):ℝ) ≤ γ/8*(L.biUnion labels).card)
    (pos : 0 < minBlocks)
    (inside : T ⊆ P.cells) (insideRegion : ∀ j ∈ T, P.part j ⊆ region)
    (cellSize : ∀ j ∈ T, (P.part j).card = b) (b0 : 0 < b)
    (threshold : (k:ℝ) + β*P.cells.card ≤ T.card)
    (ramsey : (2*c+21).choose (2*c) ≤ r)
    (margin : T.card+r ≤ 2*k) (pairs : bad ⊆ T.powersetCard 2)
    (irregular : (2^(r+1)*r.choose 2)*bad.card ≤ T.card.choose 2)
    (s : ℕ) (sSize : (s:ℝ) ≤ (C:ℝ)/(200*P.cells.card))
    (rate : τ*p*((b:ℝ)*b)*((10^r*(2*c-1):ℕ):ℝ) ≤ (minBlocks:ℝ)*(s:ℝ)^2)
    (regular : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ({i,j}:Finset (Fin t)) ∉ bad →
      SparsePairs.Regular (colourHost H red (!missingColour) ⊓ blockGraph W A)
        ε p (P.part i) (P.part j)) :
    DenseFamily (colourHost H red (!missingColour) ⊓ blockGraph W A) region b ε p (τ*p) := by
  let B := colourGraph H red region missingColour
  let base := blockGraph W A
  let R := (H \ B) ⊓ base
  obtain ⟨G,subG,many,cuts⟩ := deletions
  have disjoint : (G : Set I).PairwiseDisjoint labels :=
    fun i hi j hj ne => labelApart (subG hi) (subG hj) ne
  have colored (i : I) (hi : i ∈ G) (j : J) (hj : j ∈ labels i)
      ⦃x y : V⦄ (hx : x ∈ W j) (hy : y ∈ W j) (ne : x ≠ y) : R.Adj x y ∨ B.Adj x y := by
    have active : j ∈ A := activeLabels (Finset.mem_biUnion.mpr ⟨i,subG hi,hj⟩)
    have edge : base.Adj x y := ⟨ne,j,active,hx,hy⟩
    exact (SteinerDeficientColourRegion.covered H red region missingColour (baseSub edge)).imp
      (fun opposite => ⟨opposite,edge⟩) id
  obtain ⟨S,subS,count,quality⟩ := SteinerDeletionRegularCells.from_matching
    P T bad region R B W blocks (L.biUnion labels) design (activeLabels.trans subA)
    L G labels subG many rfl disjoint matching size C0 γ0 small colored cuts
    exceptional enough pos inside insideRegion cellSize b0 threshold c2 r2 ramsey
    margin pairs irregular s sSize rate
  have injective : (S : Set (Fin t)).InjOn P.part := by
    intro i hi j hj same
    by_contra notEq
    have apart := P.disjoint (inside (subS hi)) (inside (subS hj)) notEq
    have nonempty : (P.part i).Nonempty :=
      Finset.card_pos.mp ((cellSize i (subS hi)).symm ▸ b0)
    obtain ⟨v,hv⟩ := nonempty
    exact Finset.disjoint_left.mp apart hv (same ▸ hv)
  refine ⟨S.image P.part,(Finset.card_image_of_injOn injective).trans count,?_,?_⟩
  · intro X hX
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hX
    exact ⟨insideRegion i (subS hi),cellSize i (subS hi)⟩
  · intro X hX Y hY ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hY
    have neq : i ≠ j := fun eq => ne (congrArg P.part eq)
    obtain ⟨clean,lower⟩ := quality i hi j hj neq
    have iRegion := insideRegion i (subS hi)
    have jRegion := insideRegion j (subS hj)
    have reg := regular i (subS hi) j (subS hj) neq clean
    have zero := SteinerDeficientColourRegion.cut_quality H red base redSub region
      (P.part i) (P.part j) missingColour iRegion jRegion ε p 0
    have complemented := (zero.mpr ⟨reg,SparsePairs.density_nonneg _ _ _⟩).1
    exact (SteinerDeficientColourRegion.cut_quality H red base redSub region
      (P.part i) (P.part j) missingColour iRegion jRegion ε p (τ*p)).mp
      ⟨complemented,lower⟩

/-- Apply the selected-layer transfer to the dense family of the
actual opposite colour. -/
theorem layer_family_after_transfer [Fintype V] (W : I → J → Finset V)
    (A : Finset (I × Finset J)) (R : SimpleGraph V) (D : Finset (I × Sym2 V))
    (region : Finset V) (b : ℕ) {ε γ μ P Q : ℝ} (large : μ*(Fintype.card V:ℝ) ≤ b)
    (actual : DenseFamily (SteinerConditionalRegular.baseGraph W A R) region b ε P (γ*P))
    (transfer : ¬SteinerLayerRegularityTransfer.BadPair W A R ε γ μ P Q D) :
    DenseFamily (SteinerConditionalRegular.thinGraph R D) region b (4*ε) Q ((γ/2)*Q) := by
  obtain ⟨S,count,inside,quality⟩ := actual
  refine ⟨S,count,inside,?_⟩
  intro X hX Y hY ne
  by_contra bad
  have left : μ*(Fintype.card V:ℝ) ≤ X.card := (inside X hX).2.symm ▸ large
  have right : μ*(Fintype.card V:ℝ) ≤ Y.card := (inside Y hY).2.symm ▸ large
  exact transfer ⟨X,Y,left,right,(quality X hX Y hY ne).1,(quality X hX Y hY ne).2,bad⟩

/-- Apply the fixed-activation base thinning to the deletion branch. -/
theorem base_family_after_thinning [Fintype V] (W : J → Finset V) (blocks A : Finset J)
    (design : PairDesign W blocks) (sub : A ⊆ blocks)
    (R : SimpleGraph V) (red : R ≤ blockGraph W A)
    (region : Finset V) (b C : ℕ) (b0 : 0 < b) (C2 : 2 ≤ C)
    (size : ∀ i ∈ A, (W i).card ≤ C)
    {p q ε γ θ : ℝ} (p0 : 0 < p) (q0 : 0 < q) (q1 : q ≤ 1)
    (active : ∀ i ∈ blocks, p = activeProb (blockEdges W i) q)
    (ε0 : 0 < ε) (ε1 : ε ≤ 1) (gap : 2*ε ≤ γ)
    (actual : DenseFamily R region b ε p (γ*p))
    (threshold : 6*(C.choose 2:ℝ)*(Fintype.card V:ℝ)*(Real.log 4+1) ≤ ε^4*p*q*(b:ℝ)*b)
    (ambientGood : Finset (Sym2 V) → Prop)
    (conditional : conditionalBad W blocks A q (fun E => ¬ambientGood E) ≤ θ)
    (room : θ+441*(2*Real.exp (-(Fintype.card V:ℝ))) < 1) :
    ∃ E ⊆ (⊤ : SimpleGraph V).edgeFinset, ambientGood E ∧
      DenseFamily (R ⊓ fromEdgeSet (E : Set (Sym2 V))) region b (4*ε) q ((γ/2)*q) := by
  obtain ⟨S,count,inside,quality⟩ := actual
  obtain ⟨E,subset,_,good,thinned⟩ := SteinerBaseCellThinning.thin_selected_cells
    W blocks A design sub R red S b C count b0 (fun X h => (inside X h).2)
    C2 size p0 q0 q1 active ε0 ε1 gap quality threshold
    (fun E => ¬ambientGood E) conditional room
  exact ⟨E,subset,not_not.mp good,S,count,inside,thinned⟩

/-- Widen the tolerance and reduce the density floor when passing the
transferred cells to the common sparse embedding parameters. -/
theorem widen_family (G : SimpleGraph V) (region : Finset V) (b : ℕ)
    {ε₁ ε₂ d₁ d₂ p : ℝ} (p0 : 0 ≤ p) (eps : ε₁ ≤ ε₂) (dense : d₂ ≤ d₁)
    (family : DenseFamily G region b ε₁ p d₁) : DenseFamily G region b ε₂ p d₂ := by
  obtain ⟨S,count,inside,quality⟩ := family
  refine ⟨S,count,inside,?_⟩
  intro X hX Y hY ne
  obtain ⟨reg,low⟩ := quality X hX Y hY ne
  refine ⟨⟨reg.1,?_⟩,dense.trans low⟩
  intro U uX W wY fitU fitW
  have fit (Z Z₀ : Finset V) (h : ε₂*(Z.card:ℝ) ≤ Z₀.card) : ε₁*(Z.card:ℝ) ≤ Z₀.card :=
    (mul_le_mul_of_nonneg_right eps (by positivity)).trans h
  exact (reg.2 U uX W wY (fit X U fitU) (fit Y W fitW)).trans
    (mul_le_mul_of_nonneg_right eps p0)

/-- Finish either sparse branch against the same ambient witness,
keeping all 21 cells inside the deficient region. -/
theorem finish_sparse [Fintype V] [Nonempty V] (R H : SimpleGraph V)
    (Rsub : R ≤ H) (sample : Finset (Sym2 V))
    (supported : R ≤ fromEdgeSet (sample : Set (Sym2 V)))
    (region : Finset V) (m minimum coreSize r b : ℕ) (want covers : ℕ → ℕ)
    {μ p ε η d₀ d K reserveFraction slack a : ℝ}
    (p0 : 0 < p) (ε0 : 0 < ε) (a0 : 0 < a) (b0 : 0 < b)
    (large : μ*(Fintype.card V:ℝ) ≤ b)
    (reserveSize : (coreSize:ℝ) ≤ (3/8:ℝ)*b)
    (actual : DenseFamily R region b ε p d₀)
    (ambient : SteinerSparseAmbient.Good sample r want covers μ ε η p K reserveFraction slack a)
    (budget : SteinerBothColourExtraction.WidthBudget (Fintype.card V) b m minimum p ε η d₀ d
      K reserveFraction slack a want covers) :
    ∃ data : ExtractedCells H m minimum,
      (∀ i, data.original i ⊆ region) ∧ (coreSize:ℝ) ≤ (3/8:ℝ)*data.width := by
  obtain ⟨S,count,inside,quality⟩ := actual
  have bCap : b ≤ Fintype.card V := by
    have nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨X,hX⟩ := nonempty
    exact (inside X hX).2.symm.trans_le (Finset.card_le_univ X)
  obtain ⟨original,equal,qual⟩ := SteinerRegularityAdapter.index_twenty_one R S b p ε d₀ count
    (fun X hX => (inside X hX).2) quality
  let data := SteinerBothColourExtraction.extracted R H Rsub sample supported original
    m minimum r b want covers p0 ε0 a0 b0 large bCap (fun i => (equal i).2)
    (fun {i j} e => (qual i j e).1) (fun {i j} e => (qual i j e).2) ambient budget
  exact ⟨data,fun i => (inside _ (equal i).1).1,reserveSize⟩


/-- Scalar budgets for one of the two sparse rates. -/
structure SparseParameters (N b m minimum coreSize : ℕ) (p ε d₀ : ℝ) where
  r : ℕ
  want : ℕ → ℕ
  covers : ℕ → ℕ
  μ : ℝ
  η : ℝ
  d : ℝ
  K : ℝ
  reserveFraction : ℝ
  slack : ℝ
  a : ℝ
  p0 : 0 < p
  ε0 : 0 < ε
  a0 : 0 < a
  b0 : 0 < b
  large : μ*(N:ℝ) ≤ b
  reserveSize : (coreSize:ℝ) ≤ (3/8:ℝ)*b
  budget : SteinerBothColourExtraction.WidthBudget N b m minimum p ε η d₀ d K
    reserveFraction slack a want covers

def SparseParameters.good [Fintype V] {b m minimum coreSize : ℕ} {p ε d₀ : ℝ}
    (params : SparseParameters (Fintype.card V) b m minimum coreSize p ε d₀)
    (sample : Finset (Sym2 V)) : Prop :=
  SteinerSparseAmbient.Good sample params.r params.want params.covers params.μ ε params.η p
    params.K params.reserveFraction params.slack params.a

private theorem finish_family [Fintype V] [Nonempty V] (R H : SimpleGraph V)
    (Rsub : R ≤ H) (sample : Finset (Sym2 V))
    (supported : R ≤ fromEdgeSet (sample : Set (Sym2 V))) (region : Finset V)
    {b m minimum coreSize : ℕ} {p ε d₀ : ℝ}
    (params : SparseParameters (Fintype.card V) b m minimum coreSize p ε d₀)
    (family : DenseFamily R region b ε p d₀) (ambient : params.good sample) :
    ∃ data : ExtractedCells H m minimum,
      (∀ i, data.original i ⊆ region) ∧ (coreSize:ℝ) ≤ (3/8:ℝ)*data.width :=
  finish_sparse R H Rsub sample supported region m minimum coreSize params.r b
    params.want params.covers params.p0 params.ε0 params.a0 params.b0 params.large
    params.reserveSize family ambient params.budget

set_option maxHeartbeats 850000 in
/-- Finish the deficient-colour callback. The layered branch uses the
chosen tagged draw and the full projected ambient graph. The deletion
branch uses the conditional base draw at its own rate. -/
theorem extract_deficient [Fintype V] [Nonempty V]
    (H red : SimpleGraph V) (region : Finset V) (missingColour : Bool)
    (W : J → Finset V) (blocks A₀ : Finset J) (design : PairDesign W blocks)
    (subA₀ : A₀ ⊆ blocks) (L : Finset I) (labels : I → Finset J)
    (A : Finset (I × Finset J)) (S : Finset (I × Sym2 V))
    {m minimum coreSize bLayer bBase C c : ℕ}
    {γRegion ρ pTag qTag εLayer γLayer εBase γBase pBase qBase
      εSparseLayer εSparseBase dLayer dBase θ : ℝ}
    (layer : SparseParameters (Fintype.card V) bLayer m minimum coreSize
      (SteinerUnionRate.unionRate L.card qTag) εSparseLayer dLayer)
    (base : SparseParameters (Fintype.card V) bBase m minimum coreSize qBase εSparseBase dBase)
    (alternative :
      DenseFamily
        (SteinerConditionalRegular.baseGraph (fun _ => W) A (colourHost H red (!missingColour)))
        region bLayer εLayer (SteinerUnionRate.unionRate L.card pTag)
          (γLayer*SteinerUnionRate.unionRate L.card pTag) ∨
      DeletionFamily (colourGraph H red region missingColour) (fun _ => W)
        L labels region γRegion ρ C c)
    (layerGood : layer.good (SteinerMultipleExposure.seen S))
    (transfer : ¬SteinerLayerRegularityTransfer.BadPair (fun _ => W) A
      (colourHost H red (!missingColour)) εLayer γLayer layer.μ
      (SteinerUnionRate.unionRate L.card pTag) (SteinerUnionRate.unionRate L.card qTag)
      (S ∩ SteinerLayerCoupling.eligible L labels (fun _ => W)))
    (layerEps : 4*εLayer ≤ εSparseLayer)
    (layerDense : dLayer ≤ (γLayer/2)*SteinerUnionRate.unionRate L.card qTag)
    (baseCells : DeletionFamily (colourGraph H red region missingColour) (fun _ => W)
      L labels region γRegion ρ C c →
      DenseFamily (colourHost H red (!missingColour) ⊓ blockGraph W A₀)
        region bBase εBase pBase (γBase*pBase))
    (C2 : 2 ≤ C) (blockSize : ∀ i ∈ A₀, (W i).card ≤ C)
    (pBase0 : 0 < pBase) (qBase1 : qBase ≤ 1)
    (active : ∀ i ∈ blocks, pBase = activeProb (blockEdges W i) qBase)
    (εBase0 : 0 < εBase) (εBase1 : εBase ≤ 1) (gap : 2*εBase ≤ γBase)
    (threshold : 6*(C.choose 2:ℝ)*(Fintype.card V:ℝ)*(Real.log 4+1) ≤ εBase^4*pBase*qBase*(bBase:ℝ)*bBase)
    (conditional : conditionalBad W blocks A₀ qBase (fun E => ¬base.good E) ≤ θ)
    (room : θ+441*(2*Real.exp (-(Fintype.card V:ℝ))) < 1)
    (baseEps : 4*εBase ≤ εSparseBase) (baseDense : dBase ≤ (γBase/2)*qBase) :
    ∃ data : ExtractedCells (colourHost H red (!missingColour)) m minimum,
      (∀ i, data.original i ⊆ region) ∧ (coreSize:ℝ) ≤ (3/8:ℝ)*data.width := by
  let R := colourHost H red (!missingColour)
  rcases alternative with dense | deletes
  · let D := S ∩ SteinerLayerCoupling.eligible L labels (fun _ => W)
    let E := SteinerMultipleExposure.seen S
    let G := SteinerConditionalRegular.thinGraph R D
    have thinned := layer_family_after_transfer (fun _ => W) A R D region bLayer
      layer.large dense transfer
    have supported : G ≤ fromEdgeSet (E : Set (Sym2 V)) :=
      inf_le_right.trans (SimpleGraph.fromEdgeSet_mono
        (fun _ edge => Finset.image_mono _ Finset.inter_subset_left edge))
    exact finish_family G R inf_le_left E supported region layer
      (widen_family G region bLayer layer.p0.le layerEps layerDense thinned) layerGood
  · let R₀ := R ⊓ blockGraph W A₀
    obtain ⟨E,_,good,thinned⟩ := base_family_after_thinning W blocks A₀
      design subA₀ R₀ inf_le_right region bBase C base.b0 C2 blockSize pBase0 base.p0 qBase1
      active εBase0 εBase1 gap (baseCells deletes) threshold base.good conditional room
    let G := R₀ ⊓ fromEdgeSet (E : Set (Sym2 V))
    exact finish_family G R (inf_le_left.trans inf_le_left) E inf_le_right region base
      (widen_family G region bBase base.p0.le baseEps baseDense thinned) good

end SteinerDeficientExtraction

