import notes.Erdos559.SteinerBaseSelection
import notes.Erdos559.SteinerBaseRegularCells
import notes.Erdos559.SteinerBaseCellThinning
import notes.Erdos559.SteinerRegularityAdapter
import notes.Erdos559.SteinerSparseAmbient

/-!
# The base-host extraction in the both-colours case

Choose the base activation before choosing a colouring. For each
colouring, find equal regular cells in one colour and thin those cells
using the same sparse outcome as all ambient events.
-/

open Finset SimpleGraph FiniteBernoulli
open SteinerCut SteinerEdgePartition SteinerConditioning BlockThinning
open SteinerPreparedInheritedCells SteinerHostColourAssembly
open scoped Classical

namespace SteinerBothColourExtraction

variable {V I : Type*} [Fintype V]

/-- A failure of the two-sided density interval for a large base cut. -/
def WindowFails (B : I → Finset V) (p γ : ℝ) (A : Finset I) : Prop :=
  ∃ X Y : Finset V, Disjoint X Y ∧
    γ*(Fintype.card V:ℝ) ≤ X.card ∧ γ*(Fintype.card V:ℝ) ≤ Y.card ∧
    (SteinerUpperUniform.LowerBadCut B p γ X Y A ∨ SteinerUpperUniform.BadCut B p γ X Y A)

/-- Use the base selection bound together with the lower-cut bound.
The chosen activation is independent of every later colouring. -/
theorem choose_base_with_window (B : I → Finset V) (blocks : Finset I)
    (design : PairDesign B blocks)
    {C : ℕ} (C2 : 2 ≤ C) (N2 : 2 ≤ Fintype.card V)
    (size : ∀ i ∈ blocks, (B i).card = C)
    {p q γ θ : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (γ0 : 0 < γ) (γ1 : γ ≤ 1) (θ0 : 0 < θ)
    (cuts : 6*(C:ℝ)^2*(Real.log 4+1)/γ^4 ≤ p*(Fintype.card V:ℝ))
    (edges : 24*(C.choose 2:ℝ)*Real.log (Fintype.card V:ℝ)/γ^2 ≤
      p*(Fintype.card V:ℝ)^2)
    (degrees : 12*Real.log (Fintype.card V:ℝ) ≤ γ^2*p*
      (SteinerDegreeConcentration.replication (Fintype.card V) C:ℝ))
    (active : ∀ i ∈ blocks, p = activeProb (blockEdges B i) q)
    (ambientBad : Finset (Sym2 V) → Prop)
    (room : 3*Real.exp (-(Fintype.card V:ℝ)) + 3/(Fintype.card V:ℝ) +
      eventMass (⊤ : SimpleGraph V).edgeFinset q ambientBad/θ < 1) :
    ∃ A ⊆ blocks, ¬WindowFails B p γ A ∧
      ¬SteinerBaseSelection.EdgesFail B p γ A ∧
      ¬SteinerBaseSelection.DegreesFail B C p γ A ∧
      conditionalBad B blocks A q ambientBad < θ := by
  let coreBad (A : Finset I) := SteinerBaseSelection.CutFails B p γ A ∨
    SteinerBaseSelection.EdgesFail B p γ A ∨ SteinerBaseSelection.DegreesFail B C p γ A
  let firstBad (A : Finset I) := WindowFails B p γ A ∨ coreBad A
  have twoSided : eventMass blocks p (WindowFails B p γ) ≤ 2*Real.exp (-(Fintype.card V:ℝ)) :=
    SteinerUpperUniform.two_sided_failure_mass_le B blocks design (by omega)
      (fun i hi => (size i hi).le) p0.le p1 γ0 γ1 cuts
  have initial := SteinerBaseSelection.base_error B blocks design C2 N2 size
    p0.le p1 γ0 γ1 cuts edges degrees
  have total : eventMass blocks p firstBad ≤
      3*Real.exp (-(Fintype.card V:ℝ)) + 3/(Fintype.card V:ℝ) := by
    calc
      _ ≤ eventMass blocks p (WindowFails B p γ) + eventMass blocks p coreBad :=
        SteinerBaseSelection.event_union blocks p0.le p1 _ _
      _ ≤ 2*Real.exp (-(Fintype.card V:ℝ)) +
          (Real.exp (-(Fintype.card V:ℝ)) + 3/(Fintype.card V:ℝ)) :=
        add_le_add twoSided initial
      _ = _ := by ring
  obtain ⟨A,hA,good,conditional⟩ := SteinerConditioning.fix_good_base B blocks design
    p0 p1 q0 q1 θ0 active firstBad ambientBad ((add_le_add total le_rfl).trans_lt room)
  exact ⟨A,hA,fun f => good (Or.inl f),fun f => good (Or.inr (Or.inr (Or.inl f))),
    fun f => good (Or.inr (Or.inr (Or.inr f))),conditional⟩

abbrev ramseyOrder := (21+21).choose 21

private theorem ramseyOrder_two : 2 ≤ ramseyOrder :=
  (show 2 ≤ 21+1 by omega).trans
    ((Nat.choose_succ_self_right 21).symm.le.trans (Nat.choose_le_choose 21 (by omega)))

/-- The equal-cell sparse equipartition input. Its ordered bad-pair
test and count are the ones provided by the team regularity theorem. -/
structure Equipartition (R : SimpleGraph V) [DecidableRel R.Adj] (ε p μ : ℝ) where
  t : ℕ
  width : ℕ
  cells : Fin t → Finset V
  bad : Finset (Fin t × Fin t)
  tLarge : ramseyOrder ≤ t
  widthPos : 0 < width
  widthLarge : μ*(Fintype.card V:ℝ) ≤ width
  equal : ∀ i, (cells i).card = width
  apart : ∀ i j, i ≠ j → Disjoint (cells i) (cells j)
  few : (bad.card:ℝ) ≤ (ε/2)*t*((t:ℝ)-1)/2
  regular : ∀ i j, i < j → (i,j) ∉ bad →
    ∀ X ⊆ cells i, ∀ Y ⊆ cells j, ε*((cells i).card:ℝ) ≤ X.card → ε*((cells j).card:ℝ) ≤ Y.card →
    |(R.edgeDensity X Y : ℝ)-(R.edgeDensity (cells i) (cells j):ℝ)| ≤ ε*p

omit [Fintype V] in
private theorem monotone_regular (G : SimpleGraph V) (X Y : Finset V)
    {ε₁ ε₂ p : ℝ} (p0 : 0 ≤ p) (less : ε₁ ≤ ε₂)
    (reg : SparsePairs.Regular G ε₁ p X Y) : SparsePairs.Regular G ε₂ p X Y := by
  refine ⟨reg.1,?_⟩
  intro U subU W subW sizeU sizeW
  have lowerX := (mul_le_mul_of_nonneg_right less (Nat.cast_nonneg X.card)).trans sizeU
  have lowerY := (mul_le_mul_of_nonneg_right less (Nat.cast_nonneg Y.card)).trans sizeW
  exact (reg.2 U subU W subW lowerX lowerY).trans (mul_le_mul_of_nonneg_right less p0)

omit [Fintype V] in
private theorem colour_le_base (G R : SimpleGraph V) (colour : Bool) :
    colourHost G (G ⊓ R) colour ≤ G := by
  cases colour with
  | false => exact fun _ _ e => e.1
  | true => exact inf_le_left

omit [Fintype V] in
private theorem colour_le_host (G H R : SimpleGraph V) (sub : G ≤ H) (colour : Bool) :
    colourHost G (G ⊓ R) colour ≤ colourHost H R colour := by
  cases colour with
  | false =>
    intro x y e
    exact ⟨sub e.1,fun contra => e.2 ⟨e.1,contra⟩⟩
  | true =>
    exact inf_le_right


abbrev thinColour (B : I → Finset V) (A : Finset I) (red : SimpleGraph V)
    (colour : Bool) (E : Finset (Sym2 V)) : SimpleGraph V :=
  colourHost (blockGraph B A) (blockGraph B A ⊓ red) colour ⊓
    fromEdgeSet (E : Set (Sym2 V))

set_option maxHeartbeats 850000 in
/-- The selected base activation and an equipartition give one colour
with 21 equal sparse cells on a successful ambient draw. -/
theorem sparse_cells [Nonempty V] (B : I → Finset V) (blocks A : Finset I)
    (design : PairDesign B blocks) (sub : A ⊆ blocks) (red : SimpleGraph V)
    {C : ℕ} (C2 : 2 ≤ C) (blockSize : ∀ i ∈ A, (B i).card ≤ C)
    {p q γ εDense εSparse μ θ : ℝ} (p0 : 0 < p) (q0 : 0 < q) (q1 : q ≤ 1)
    (active : ∀ i ∈ blocks, p = activeProb (blockEdges B i) q)
    (γ0 : 0 < γ) (γhalf : γ ≤ 1/2) (μ0 : 0 ≤ μ) (eps0 : 0 < εDense)
    (window : ¬ WindowFails B p γ A)
    (whereWindow : γ ≤ εDense*μ)
    (few : εDense*(ramseyOrder.choose 2:ℝ) < 2)
    (transferMargin : 2*(εDense+2*γ) ≤ 1/4)
    (widen : 4*(εDense+2*γ) ≤ εSparse)
    (threshold : 6*(C.choose 2:ℝ)*(Fintype.card V:ℝ)*(Real.log 4+1) ≤
      (εDense+2*γ)^4*p*q*(μ*(Fintype.card V:ℝ))^2)
    (partition : Equipartition (blockGraph B A ⊓ red) εDense p μ)
    (ambientGood : Finset (Sym2 V) → Prop)
    (conditional : conditionalBad B blocks A q (fun E => ¬ambientGood E) ≤ θ)
    (room : θ+441*(2*Real.exp (-(Fintype.card V:ℝ))) < 1) :
    ∃ colour, ∃ E ⊆ (⊤ : SimpleGraph V).edgeFinset, ambientGood E ∧
      0 < conditionalOutcome B blocks A E q ∧
      ∃ (b : ℕ) (original : Cell → Finset V),
        0 < b ∧ μ*(Fintype.card V:ℝ) ≤ b ∧ b ≤ Fintype.card V ∧
        (∀ i, (original i).card = b) ∧
        ∀ i j, i ≠ j →
          SparsePairs.Regular (thinColour B A red colour E) εSparse q (original i) (original j) ∧
            q/8 ≤ SparsePairs.density (thinColour B A red colour E) (original i) (original j) := by
  let G := blockGraph B A
  let R := G ⊓ red
  let e := εDense+2*γ
  let n := Fintype.card V
  have e0 : 0 < e := by dsimp [e]; linarith
  have e1 : e ≤ 1 := by dsimp [e]; linarith only [transferMargin]
  have dense1 : εDense ≤ 1 := by dsimp [e] at e1; linarith
  obtain ⟨badInside,badCount,regular⟩ :=
    SteinerRegularityAdapter.ordered_to_index R partition.cells partition.bad εDense p
      partition.apart partition.regular
  have initialRoom := SteinerBaseRegularCells.choose_room_of_team partition.t ramseyOrder
    partition.bad.card ramseyOrder_two partition.tLarge partition.few few
  have countRoom : (SteinerRegularityAdapter.indexBad partition.bad).card *
        ((Finset.univ : Finset (Fin partition.t)).card-2).choose (ramseyOrder-2) <
      (Finset.univ : Finset (Fin partition.t)).card.choose ramseyOrder := by
    simp only [Finset.card_univ,Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ badCount).trans_lt initialRoom
  have scale : γ*(n:ℝ) ≤ εDense*(partition.width:ℝ) := calc
    _ ≤ (εDense*μ)*(n:ℝ) := mul_le_mul_of_nonneg_right whereWindow (by positivity)
    _ = εDense*(μ*(n:ℝ)) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left partition.widthLarge eps0.le
  obtain ⟨colour,S,_,count,width,quality⟩ := SteinerBaseRegularCells.dense_cells G R
    inf_le_left partition.cells Finset.univ (SteinerRegularityAdapter.indexBad partition.bad)
    partition.width ramseyOrder p0.le dense1 γ0.le γhalf partition.widthPos partition.equal
    (fun _ _ h => partition.apart _ _ h) badInside countRoom le_rfl
    (fun i _ j _ ne clean => regular i j ne clean) scale
    (SteinerBaseRegularCells.block_window B A γ0 window)
  have cutThreshold :
      6*(C.choose 2:ℝ)*(n:ℝ)*(Real.log 4+1) ≤
        e^4*p*q*(partition.width:ℝ)*partition.width := calc
    _ ≤ e^4*p*q*(μ*(n:ℝ))^2 := threshold
    _ ≤ e^4*p*q*(partition.width:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) partition.widthLarge 2)
        (by positivity)
    _ = _ := by ring
  obtain ⟨E,supported,pos,ambient,thinned⟩ := SteinerBaseCellThinning.thin_selected_cells
    B blocks A design sub (colourHost G R colour) (colour_le_base G red colour)
    S partition.width C count partition.widthPos width C2 blockSize p0 q0 q1 active
    e0 e1 transferMargin (fun X hX Y hY ne => by
      simpa only [show (1/4:ℝ)*p = p/4 by ring] using quality X hX Y hY ne)
    cutThreshold (fun E => ¬ambientGood E) conditional room
  have partCap : partition.width ≤ n := by
    have nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨X,hX⟩ := nonempty
    exact (width X hX).symm.trans_le (Finset.card_le_univ X)
  have ready (X : Finset V) (hX : X ∈ S) (Y : Finset V) (hY : Y ∈ S) (ne : X ≠ Y) :
      SparsePairs.Regular (thinColour B A red colour E) εSparse q X Y ∧
        q/8 ≤ SparsePairs.density (thinColour B A red colour E) X Y := by
    obtain ⟨reg,dense⟩ := thinned X hX Y hY ne
    refine ⟨monotone_regular _ X Y q0.le widen reg,?_⟩
    simpa only [show ((1/4:ℝ)/2)*q = q/8 by ring] using dense
  obtain ⟨original,equal,reg⟩ := SteinerRegularityAdapter.index_twenty_one
    (thinColour B A red colour E) S partition.width q εSparse (q/8) count width ready
  exact ⟨colour,E,supported,not_not.mp ambient,pos,partition.width,original,partition.widthPos,
    partition.widthLarge,partCap,fun i => (equal i).2,reg⟩


/-- The outstanding inequalities depend only on the common cell width
and scalar parameters. The ambient event supplies every graph bound. -/
structure WidthBudget (N b m minimum : ℕ) (p ε η d₀ d K reserveFraction slack a : ℝ)
    (want covers : ℕ → ℕ) where
  η0 : 0 < η
  inheritedMargin : d ≤ d₀-η*p/2
  wantPos : 0 < want b
  coverBudget : (((Fintype.card Cell)^2*(2*covers b) : ℕ) : ℝ) ≤ (1/2:ℝ)*b
  trimBudget : 20*(2*ε) ≤ 1/4
  trimDensity : 19*ε*p ≤ d₀
  K0 : 0 < K
  usedLinear : reserveFraction*(N:ℝ) ≤ m
  wantRoom : (want b:ℝ) ≤ (d₀-ε*p)*b/20
  roundLarge : 20 ≤ (d₀-ε*p)*b
  reserveCharge : 60*K ≤ p*((d₀-ε*p)*b)
  targetCharge : 40*p*m ≤ (d₀-ε*p)*b
  targetRoom : (m:ℝ) ≤ (3/32:ℝ)*b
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
  sliceSize : α*(want b:ℝ) ≤ w
  poolRoom : (l+l+1)*w ≤ want b
  small : 2*(η/α) ≤ 1/4
  densePos : 0 < d-η*p
  trimRoom : (η/α)*p ≤ (d-η*p)/4
  armDegree : SteinerSparseAmbient.armCoefficient N b a*(N:ℝ)*p^2 ≤ (d-η*p)/2*w
  armExit : 2*(η/α)*(w:ℝ) ≤ SteinerSparseAmbient.armCoefficient N b a*(N:ℝ)*p/2
  armGrowth : SteinerSparseAmbient.armCoefficient N b a*(N:ℝ)*p/2 ≤
    (SteinerSparseAmbient.armCoefficient N b a*(N:ℝ)*p^2/(48*Real.log N))^(l-2)*
      (SteinerSparseAmbient.armCoefficient N b a*(N:ℝ)*p^2)
  endRoom : β*(want b:ℝ) ≤ (1-2*(η/α))*((3/4:ℝ)*w)
  midRoom : β*(want b:ℝ) + ((l+l+1)*w : ℕ) ≤ want b
  smallMid : 2*(η/β) ≤ 1/4
  trimRoomMid : (η/β)*p ≤ (d-η*p)/4
  L : ℕ
  k : ℕ
  linkMargin : (L:ℝ) ≤ (d-η*p)/2*(β*want b)
  bankEta : ℝ
  bankEta0 : 0 < bankEta
  c : ℝ
  c0 : 0 ≤ c
  bankGap : 2*slack < bankEta
  bankScale : 8 ≤ (bankEta-2*slack)*(N:ℝ)*p^2
  bankSmall : c*(8/(bankEta-2*slack)) + p^2 ≤ slack/4
  bankFirst : (m:ℝ) < c*(N:ℝ)
  bankLast : c*(N:ℝ)*(8/(bankEta-2*slack)/((N:ℝ)*p^2))^k ≤ 1
  bankSupply : bankEta*(N:ℝ)*p^2 ≤ (L:ℝ)/(8*(k+1))
  bankSplit : (m:ℝ)*((N:ℝ)+1)*(k+1)*(2*Real.exp (-(L:ℝ)/(96*(k+1)))) < 1

/-- Assemble the exact cell data consumed by the fixed-host proof, using
the same ambient sample for inheritance, reserve, arm, and bank events. -/
noncomputable def extracted [Nonempty V] (R H : SimpleGraph V)
    (Rsub : R ≤ H) (sample : Finset (Sym2 V))
    (inside : R ≤ fromEdgeSet (sample : Set (Sym2 V))) (original : Cell → Finset V)
    (m minimum r b : ℕ) (want covers : ℕ → ℕ) {μ p ε η d₀ d K reserveFraction slack a : ℝ}
    (p0 : 0 < p) (ε0 : 0 < ε) (a0 : 0 < a) (b0 : 0 < b)
    (large : μ*(Fintype.card V:ℝ) ≤ b) (bCap : b ≤ Fintype.card V)
    (equal : ∀ i, (original i).card = b)
    (regular : ∀ ⦃i j⦄, i ≠ j → SparsePairs.Regular R ε p (original i) (original j))
    (dense : ∀ ⦃i j⦄, i ≠ j → d₀ ≤ SparsePairs.density R (original i) (original j))
    (ambient : SteinerSparseAmbient.Good sample r want covers μ ε η p K reserveFraction slack a)
    (budget : WidthBudget (Fintype.card V) b m minimum p ε η d₀ d K reserveFraction slack a want covers) :
    ExtractedCells H m minimum where
  graph := R
  monochromatic := Rsub
  sample := sample
  supported := inside
  original := original
  width := b
  equal := equal
  p := p
  p0 := p0
  ε := ε
  ε0 := ε0
  η := η
  η0 := budget.η0
  d₀ := d₀
  d := d
  regular := regular
  dense := dense
  inheritedMargin := budget.inheritedMargin
  γ := μ
  r := r
  q := want
  covers := covers
  goodInheritance := ambient.inherited
  large := large
  wantPos := budget.wantPos
  coverBudget := budget.coverBudget
  trimBudget := budget.trimBudget
  trimDensity := budget.trimDensity
  K := K
  K0 := budget.K0
  reserveFraction := reserveFraction
  goodCuts := ambient.reserve
  usedLinear := budget.usedLinear
  wantRoom := budget.wantRoom
  roundLarge := budget.roundLarge
  reserveCharge := budget.reserveCharge
  targetCharge := budget.targetCharge
  targetRoom := budget.targetRoom
  l := budget.l
  w := budget.w
  lp := budget.lp
  lengthRoom := budget.lengthRoom
  wp := budget.wp
  α := budget.α
  β := budget.β
  alpha := budget.alpha
  alphaHalf := budget.alphaHalf
  beta := budget.beta
  betaHalf := budget.betaHalf
  sliceSize := budget.sliceSize
  poolRoom := budget.poolRoom
  small := budget.small
  densePos := budget.densePos
  trimRoom := budget.trimRoom
  ell := SteinerSparseAmbient.armCoefficient (Fintype.card V) b a
  ell0 := by
    have N0 : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have bPos : (0:ℝ) < b := by exact_mod_cast b0
    exact div_pos (mul_pos a0 bPos) N0
  goodArm := ambient.arms b large bCap
  armDegree := budget.armDegree
  armExit := budget.armExit
  armGrowth := budget.armGrowth
  endRoom := budget.endRoom
  midRoom := budget.midRoom
  smallMid := budget.smallMid
  trimRoomMid := budget.trimRoomMid
  L := budget.L
  k := budget.k
  linkMargin := budget.linkMargin
  δ := slack
  bankEta := budget.bankEta
  bankEta0 := budget.bankEta0
  c := budget.c
  c0 := budget.c0
  goodCommon := ambient.common
  bankGap := budget.bankGap
  bankScale := budget.bankScale
  bankSmall := budget.bankSmall
  bankFirst := budget.bankFirst
  bankLast := budget.bankLast
  bankSupply := budget.bankSupply
  bankSplit := budget.bankSplit

set_option maxHeartbeats 850000 in
/-- The actual cell callback for the case where both colours have the
core universe on large sets. The equipartition is the only remaining
graph extraction input. All other unproved conditions here are scalar. -/
theorem extract_both [Nonempty V] (B : I → Finset V) (blocks A : Finset I)
    (design : PairDesign B blocks) (sub : A ⊆ blocks) (H : SimpleGraph V)
    (baseSub : blockGraph B A ≤ H) (m minimum largeSize r : ℕ)
    (want covers : ℕ → ℕ)
    {C : ℕ} (C2 : 2 ≤ C) (blockSize : ∀ i ∈ A, (B i).card ≤ C)
    {p q γ εDense εSparse μ θ η d₀ d K reserveFraction slack a : ℝ}
    (p0 : 0 < p) (q0 : 0 < q) (q1 : q ≤ 1)
    (active : ∀ i ∈ blocks, p = activeProb (blockEdges B i) q)
    (γ0 : 0 < γ) (γhalf : γ ≤ 1/2) (μ0 : 0 ≤ μ) (eps0 : 0 < εDense)
    (window : ¬ WindowFails B p γ A)
    (whereWindow : γ ≤ εDense*μ)
    (few : εDense*(ramseyOrder.choose 2:ℝ) < 2)
    (transferMargin : 2*(εDense+2*γ) ≤ 1/4)
    (widen : 4*(εDense+2*γ) ≤ εSparse)
    (threshold : 6*(C.choose 2:ℝ)*(Fintype.card V:ℝ)*(Real.log 4+1) ≤
      (εDense+2*γ)^4*p*q*(μ*(Fintype.card V:ℝ))^2)
    (partition : ∀ red : SimpleGraph V, red ≤ H →
      Nonempty (Equipartition (blockGraph B A ⊓ red) εDense p μ))
    (conditional : conditionalBad B blocks A q (fun E =>
      ¬ SteinerSparseAmbient.Good E r want covers μ εSparse η q K reserveFraction slack a) ≤ θ)
    (room : θ+441*(2*Real.exp (-(Fintype.card V:ℝ))) < 1)
    (a0 : 0 < a) (density : d₀ ≤ q/8)
    (reserveSize : (largeSize:ℝ) ≤ (3/8:ℝ)*(μ*(Fintype.card V:ℝ)))
    (budget : ∀ b : ℕ, 0 < b → μ*(Fintype.card V:ℝ) ≤ b → b ≤ Fintype.card V →
      Nonempty (WidthBudget (Fintype.card V) b m minimum q εSparse η d₀ d K
        reserveFraction slack a want covers)) :
    ∀ red : SimpleGraph V, red ≤ H →
      ∃ colour, ∃ data : ExtractedCells (colourHost H red colour) m minimum,
        (largeSize:ℝ) ≤ (3/8:ℝ)*data.width := by
  intro red redSub
  obtain ⟨parts⟩ := partition red redSub
  obtain ⟨colour,E,_,ambient,_,b,original,b0,large,cap,equal,quality⟩ :=
    sparse_cells B blocks A design sub red C2 blockSize p0 q0 q1 active γ0 γhalf μ0 eps0
      window whereWindow few transferMargin widen threshold parts
      (fun E => SteinerSparseAmbient.Good E r want covers μ εSparse η q K reserveFraction slack a)
      conditional room
  have colourSub : thinColour B A red colour E ≤ colourHost H red colour :=
    inf_le_left.trans (colour_le_host (blockGraph B A) H red baseSub colour)
  have epsSparse0 : 0 < εSparse := by linarith only [eps0,γ0,widen]
  obtain ⟨numbers⟩ := budget b b0 large cap
  let data := extracted (thinColour B A red colour E) (colourHost H red colour)
    colourSub E inf_le_right original m minimum r b want covers q0 epsSparse0 a0 b0 large cap equal
    (fun {i j} ne => (quality i j ne).1) (fun {i j} ne => density.trans (quality i j ne).2)
    ambient numbers
  exact ⟨colour,data,reserveSize.trans (mul_le_mul_of_nonneg_left large (by norm_num))⟩

end SteinerBothColourExtraction

