import notes.Erdos559.SteinerFixedHostBudget
import notes.Erdos559.SteinerBothColourExtraction
import notes.Erdos559.SteinerBaseRateWindow

/-!
# Joint choice of the base activation and matching packing

The chosen base sample gives two-sided sparse cut control, a bounded
host base, covering matching layers, and a small conditional error
for the base thinning. All four properties use the same sample.
-/

open Filter FiniteBernoulli SimpleGraph
open SteinerCut SteinerFixedHostBudget SteinerConditioning
open SteinerMatchingRates SteinerBothColourExtraction SteinerTaggedRateCalibration
open scoped Classical Topology

namespace SteinerJointBasePacking

universe u

/-- All data for the first stage, fixed before the subsequent
layer activation and before either two-colour callback. -/
structure Witness {I : Type u} {N : ℕ} (B : I → Finset (Fin N))
    (blocks : Finset I) (C z : ℕ) (δ p q γ η θ : ℝ)
    (ambientBad : Finset (Sym2 (Fin N)) → Prop) where
  k : ℕ
  packing : Packing (Fin k) I (Fin N) C
  sameBlocks : packing.blocks = B
  selected_sub : packing.selected ⊆ blocks
  valid : packing.Valid δ
  tagCount : packing.layers.card = z
  separate : (packing.layers : Set (Fin k)).PairwiseDisjoint packing.labels
  coverage : ∀ i ∈ packing.layers,
    (1-η)*(N:ℝ) ≤ ((packing.labels i).biUnion packing.blocks).card
  window : ¬ WindowFails B p γ packing.selected
  edges : ¬ SteinerBaseSelection.EdgesFail B p γ packing.selected
  degrees : ¬ SteinerBaseSelection.DegreesFail B C p γ packing.selected
  conditional : conditionalBad B blocks packing.selected q ambientBad < θ

/-- Use one union of the finite base events before the conditional
Markov selection. The matching classes are extracted from that outcome. -/
theorem choose {I : Type u} {N : ℕ} (B : I → Finset (Fin N))
    (blocks : Finset I) (design : PairDesign B blocks)
    {C z : ℕ} (C2 : 2 ≤ C) (N2 : 2 ≤ Fintype.card (Fin N))
    (uniform : ∀ i ∈ blocks, (B i).card = C)
    {δ p q γ η θ t : ℝ} (rate : p = probability δ (Fintype.card (Fin N)))
    (p0 : 0 < p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (γ0 : 0 < γ) (γ1 : γ ≤ 1) (θ0 : 0 < θ)
    (cuts : 6*(C:ℝ)^2*(Real.log 4+1)/γ^4 ≤ p*(Fintype.card (Fin N):ℝ))
    (edges : 24*(C.choose 2:ℝ)*Real.log (Fintype.card (Fin N):ℝ)/γ^2 ≤
      p*(Fintype.card (Fin N):ℝ)^2)
    (degrees : 12*Real.log (Fintype.card (Fin N):ℝ) ≤ γ^2*p*
      (SteinerDegreeConcentration.replication (Fintype.card (Fin N)) C:ℝ))
    (tagFits : (z:ℝ) ≤ (1-η)*t) (tagCap : (z:ℝ) ≤ 2*(Fintype.card (Fin N):ℝ)*p/C)
    (active : ∀ i ∈ blocks, p = BlockThinning.activeProb (SteinerEdgePartition.blockEdges B i) q)
    (ambientBad : Finset (Sym2 (Fin N)) → Prop)
    (room : 3*Real.exp (-(Fintype.card (Fin N):ℝ)) + 3/(Fintype.card (Fin N):ℝ) +
      eventMass blocks p (fun A => ¬ SteinerAlmostPerfect.HasClasses B A t η) +
      eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset q ambientBad/θ < 1) :
    Nonempty (Witness B blocks C z δ p q γ η θ ambientBad) := by
  let coreBad (A : Finset I) := SteinerBaseSelection.CutFails B p γ A ∨
    SteinerBaseSelection.EdgesFail B p γ A ∨ SteinerBaseSelection.DegreesFail B C p γ A
  let matchBad (A : Finset I) := ¬ SteinerAlmostPerfect.HasClasses B A t η
  let denseBad (A : Finset I) := WindowFails B p γ A ∨ coreBad A
  let baseBad (A : Finset I) := denseBad A ∨ matchBad A
  have twoSided : eventMass blocks p (WindowFails B p γ) ≤ 2*Real.exp (-(Fintype.card (Fin N):ℝ)) :=
    SteinerUpperUniform.two_sided_failure_mass_le B blocks design (by omega)
      (fun i hi => (uniform i hi).le) p0.le p1 γ0 γ1 cuts
  have initial : eventMass blocks p coreBad ≤ Real.exp (-(Fintype.card (Fin N):ℝ)) + 3/(Fintype.card (Fin N):ℝ) :=
    SteinerBaseSelection.base_error B blocks design C2 N2 uniform p0.le p1 γ0 γ1 cuts edges degrees
  have denseTail : eventMass blocks p denseBad ≤
      3*Real.exp (-(Fintype.card (Fin N):ℝ)) + 3/(Fintype.card (Fin N):ℝ) := by
    calc
      _ ≤ eventMass blocks p (WindowFails B p γ) + eventMass blocks p coreBad :=
        SteinerBaseSelection.event_union blocks p0.le p1 _ _
      _ ≤ 2*Real.exp (-(Fintype.card (Fin N):ℝ)) +
          (Real.exp (-(Fintype.card (Fin N):ℝ)) + 3/(Fintype.card (Fin N):ℝ)) := add_le_add twoSided initial
      _ = _ := by ring
  have baseTail : eventMass blocks p baseBad ≤
      3*Real.exp (-(Fintype.card (Fin N):ℝ)) + 3/(Fintype.card (Fin N):ℝ) + eventMass blocks p matchBad :=
    (SteinerBaseSelection.event_union blocks p0.le p1 denseBad matchBad).trans
      (add_le_add denseTail le_rfl)
  have massEq :
      (letI := Classical.decEq (Fin N)
       eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset q ambientBad) =
      eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset q ambientBad :=
    congrArg (fun dec : DecidableEq (Fin N) => letI := dec
      eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset q ambientBad) (Subsingleton.elim _ _)
  have roomClassical : 3*Real.exp (-(Fintype.card (Fin N):ℝ)) + 3/(Fintype.card (Fin N):ℝ) +
      eventMass blocks p matchBad +
        (letI := Classical.decEq (Fin N)
         eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset q ambientBad)/θ < 1 := by
    rw [massEq]
    exact room
  obtain ⟨A,hA,hGood,hConditional⟩ := fix_good_base B blocks design p0 p1 q0 q1 θ0
    active baseBad ambientBad ((add_le_add baseTail le_rfl).trans_lt roomClassical)
  have goodDense : ¬ denseBad A := fun h => hGood (Or.inl h)
  have goodCore : ¬ coreBad A := fun h => goodDense (Or.inr h)
  have goodMatch : SteinerAlmostPerfect.HasClasses B A t η :=
    not_not.mp (fun h => hGood (Or.inr h))
  have goodWindow : ¬ WindowFails B p γ A := fun h => goodDense (Or.inl h)
  have goodEdges : ¬ SteinerBaseSelection.EdgesFail B p γ A := fun h => goodCore (Or.inr (Or.inl h))
  have goodDegrees : ¬ SteinerBaseSelection.DegreesFail B C p γ A := fun h => goodCore (Or.inr (Or.inr h))
  obtain ⟨k,L,labels,count,sel,separate,matching,sizes,covers⟩ :=
    SteinerTaggedLayerSelection.of_classes B A goodMatch (fun i hi => uniform i (hA hi)) tagFits
  let D : Packing (Fin k) I (Fin N) C := ⟨B,A,L,labels,sel,matching,sizes⟩
  have baseFit : (D.base.edgeSet.ncard:ℝ) ≤ (Fintype.card (Fin N):ℝ)^2*p :=
    (le_of_not_gt goodEdges).trans (SteinerLemma54.upper_budget (Fintype.card (Fin N)) p0.le γ1)
  have layersFit : (D.layers.card:ℝ) ≤ 2*(Fintype.card (Fin N):ℝ)*p/C := by
    simpa only [D,count] using tagCap
  have valid : D.Valid δ := by
    change (D.base.edgeSet.ncard:ℝ) ≤ _ ∧ (D.layers.card:ℝ) ≤ _
    rw [←rate]
    exact ⟨baseFit,layersFit⟩
  exact ⟨⟨k,D,rfl,hA,valid,count,separate,covers,
    goodWindow,goodEdges,goodDegrees,hConditional⟩⟩


/-- The three base concentration thresholds hold at the chosen
sampling probability when the host order grows. -/
theorem eventually_thresholds (C : ℕ) (C2 : 2 ≤ C) {δ γ : ℝ} (δ0 : 0 < δ) (γ0 : 0 < γ) :
    ∀ᶠ N : ℕ in atTop,
      let p := probability δ N
      6*(C:ℝ)^2*(Real.log 4+1)/γ^4 ≤ p*(N:ℝ) ∧
        24*(C.choose 2:ℝ)*Real.log N/γ^2 ≤ p*(N:ℝ)^2 ∧
          12*Real.log N ≤ γ^2*p*(SteinerDegreeConcentration.replication N C:ℝ) := by
  let cutCap := 6*(C:ℝ)^2*(Real.log 4+1)/γ^4
  let edgeCap := 24*(C.choose 2:ℝ)/γ^2
  have cap0 : 0 ≤ edgeCap := by dsimp [edgeCap]; positivity
  have power0 : 0 < δ+1/2 := by linarith only [δ0]
  have atTopN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have growth := ((tendsto_rpow_atTop power0).comp atTopN).eventually_ge_atTop (max cutCap edgeCap)
  filter_upwards [growth,threshold_eventually C2 power0 γ0,eventually_ge_atTop (2:ℕ)]
    with N wide deg N2
  let p := probability δ N
  have n0 : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  change max cutCap edgeCap ≤ (N:ℝ)^(δ+1/2:ℝ) at wide
  have scale : p*(N:ℝ) = (N:ℝ)^(δ+1/2:ℝ) := by
    unfold p probability
    rw [show δ+1/2 = (δ-1/2)+1 by ring,Real.rpow_add_one n0.ne']
  rw [←scale] at wide
  have edge := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans wide) n0.le
  have logLe : Real.log N ≤ N := by linarith only [Real.log_le_sub_one_of_pos n0]
  have e : edgeCap*Real.log N ≤ p*(N:ℝ)^2 :=
    (mul_le_mul_of_nonneg_left logLe cap0).trans (by nlinarith only [edge])
  refine ⟨(le_max_left _ _).trans wide,?_,deg⟩
  simpa only [edgeCap,div_mul_eq_mul_div,mul_comm (Real.log (N:ℝ))] using e

/-- For a growing family of designs, an eventual ambient failure mass of at
most a quarter of the allowed conditional mass suffices for joint selection. -/
theorem eventually_choose (C : ℕ) (C2 : 2 ≤ C) {δ γ η θ : ℝ}
    (δ0 : 0 < δ) (δHalf : δ < 1/2) (γ0 : 0 < γ) (γ1 : γ ≤ 1)
    (η0 : 0 < η) (η1 : η < 1) (θ0 : 0 < θ)
    {I : ℕ → Type u} (n : ℕ → ℕ) (B : ∀ j, I j → Finset (Fin (n j)))
    (blocks : ∀ j, Finset (I j)) (design : ∀ j, PairDesign (B j) (blocks j))
    (uniform : ∀ j i, i ∈ blocks j → ((B j) i).card = C) (grow : Tendsto n atTop atTop)
    (ambientBad : ∀ j, Finset (Sym2 (Fin (n j))) → Prop)
    (ambientSmall : ∀ᶠ j in atTop,
      eventMass (⊤ : SimpleGraph (Fin (n j))).edgeFinset
        (tagRate (C.choose 2) (probability δ (n j))) (ambientBad j) ≤ θ/4) :
    ∀ᶠ j in atTop,
      let p := probability δ (n j)
      let q := tagRate (C.choose 2) p
      let z := SteinerTaggedRateWindow.tagCount (C^2) p (SteinerLayerUniformRates.rate (n j))
      Nonempty (Witness (B j) (blocks j) C z δ p q γ η θ (ambientBad j)) := by
  have matching := SteinerMatchingVerified.lemma513 C C2 δ0 δHalf η0 n B blocks design uniform grow
  have matchingSmall := matching.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))
  have concentration := grow.eventually (eventually_thresholds C C2 δ0 γ0)
  have fits := grow.eventually (SteinerTaggedLayerSelection.eventually_count_fits C2
    (by linarith only [δ0] : 0 < δ+1/2) η1)
  have tags := grow.eventually (SteinerFixedHostBudget.eventually_tag_bound C C2 δ0)
  filter_upwards [matchingSmall,concentration,fits,tags,ambientSmall,grow.eventually_ge_atTop 24]
    with j matchTail thresholds fit cap ambient N24
  let p := probability δ (n j)
  let q := tagRate (C.choose 2) p
  let z := SteinerTaggedRateWindow.tagCount (C^2) p (SteinerLayerUniformRates.rate (n j))
  let t := expectedDegree C δ (n j)
  have n2 : 2 ≤ n j := by omega
  have pMem := SteinerBaseRateWindow.probability_mem_open n2 δHalf
  have qMem := SteinerBaseRateWindow.base_rate_mem (Nat.choose_pos C2) n2 δHalf
  have n24R : (24:ℝ) ≤ n j := by exact_mod_cast N24
  have n0 : (0:ℝ) < n j := by linarith only [n24R]
  have expLe : Real.exp (-(n j:ℝ)) ≤ 1/(n j:ℝ) := by
    have H : (n j:ℝ) ≤ Real.exp (n j:ℝ) := by linarith only [Real.add_one_le_exp (n j:ℝ)]
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le n0 H
  have inv : 1/(n j:ℝ) ≤ 1/24 := one_div_le_one_div_of_le (by norm_num) n24R
  have e1 : eventMass (⊤ : SimpleGraph (Fin (n j))).edgeFinset q (ambientBad j)/θ ≤ 1/4 := by
    apply (div_le_iff₀ θ0).mpr
    change eventMass (⊤ : SimpleGraph (Fin (n j))).edgeFinset q (ambientBad j) ≤ θ/4 at ambient
    linarith only [ambient]
  have e2 : eventMass (blocks j) p (fun A => ¬ SteinerAlmostPerfect.HasClasses (B j) A t η)
      < 1/4 := matchTail
  have room : 3*Real.exp (-(n j:ℝ)) + 3/(n j:ℝ) +
      eventMass (blocks j) p (fun A => ¬ SteinerAlmostPerfect.HasClasses (B j) A t η) +
      eventMass (⊤ : SimpleGraph (Fin (n j))).edgeFinset q (ambientBad j)/θ < 1 := by
    rw [show (3:ℝ)/(n j:ℝ) = 3*(1/(n j:ℝ)) by ring]
    linarith only [e1,e2,expLe,inv]
  obtain ⟨cuts,edges,degrees⟩ := thresholds
  simpa only [Fintype.card_fin] using choose (B j) (blocks j) (design j) C2
    (by simpa only [Fintype.card_fin] using n2) (uniform j) (z := z) (t := t)
    (by simp only [Fintype.card_fin]) pMem.1 pMem.2.le qMem.1.le qMem.2.le γ0 γ1 θ0
    (by simpa only [Fintype.card_fin] using cuts) (by simpa only [Fintype.card_fin] using edges)
    (by simpa only [Fintype.card_fin] using degrees) fit (by simpa only [Fintype.card_fin] using cap)
    (fun i hi => SteinerBaseRateWindow.exact_block_activation (B j) i C2 (uniform j i hi) pMem.2.le)
    (ambientBad j) (by simpa only [Fintype.card_fin] using room)

end SteinerJointBasePacking
