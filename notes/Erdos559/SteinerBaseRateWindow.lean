import notes.Erdos559.SteinerTaggedRateCalibration
import notes.Erdos559.SteinerMatchingRates

/-!
# The base block thinning rate

Independent thinning of the activated Steiner cliques has a probability
between fixed powers enclosing the original block sampling exponent.
-/

open Filter
open scoped Classical Topology
open SteinerMatchingRates SteinerTaggedRateCalibration SteinerUnionRate

namespace SteinerBaseRateWindow

/-- Finite comparison with the probability that a whole block is active. -/
theorem finite_bounds {b : ℕ} (b0 : 0 < b) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    p/(b:ℝ) ≤ tagRate b p ∧ tagRate b p ≤ p := by
  let q := tagRate b p
  have bR : (0:ℝ) < b := by exact_mod_cast b0
  have qMem := tagRate_mem b0 p0 p1
  have eq : unionRate b q = p := ambient_eq b0 p1.le
  have down := pow_le_pow_of_le_one (sub_nonneg.mpr qMem.2.le)
    (sub_le_self 1 qMem.1.le) (show 1 ≤ b from b0)
  rw [pow_one] at down
  unfold unionRate at eq
  refine ⟨?_,?_⟩
  · apply (div_le_iff₀ bR).mpr
    simpa only [mul_comm] using (mass_bounds b0 p0 p1).1
  · linarith only [down,eq]

theorem probability_mem_open {δ : ℝ} {N : ℕ} (N2 : 2 ≤ N) (δHalf : δ < 1/2) :
    probability δ N ∈ Set.Ioo 0 1 := by
  have N1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  unfold probability
  exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans N1) _,
    Real.rpow_lt_one_of_one_lt_of_neg N1 (sub_neg.mpr δHalf)⟩

theorem base_rate_mem {b N : ℕ} (b0 : 0 < b) (N2 : 2 ≤ N) {δ : ℝ} (δHalf : δ < 1/2) :
    tagRate b (probability δ N) ∈ Set.Ioo 0 1 :=
  tagRate_mem b0 (probability_mem_open N2 δHalf).1 (probability_mem_open N2 δHalf).2

/-- At the calibrated thinning rate each uniform block has the exact
activation probability used for sampling the base graph. -/
theorem exact_block_activation {I V : Type*} [Fintype V] (B : I → Finset V)
    (i : I) {C : ℕ} (C2 : 2 ≤ C) (size : (B i).card = C) {p : ℝ} (p1 : p ≤ 1) :
    p = BlockThinning.activeProb (SteinerEdgePartition.blockEdges B i)
      (tagRate (C.choose 2) p) := by
  have count : (SteinerEdgePartition.blockEdges B i).card = C.choose 2 := by
    have count' : (SteinerEdgePartition.blockEdges B i).card = (B i).card.choose 2 :=
      (Set.ncard_eq_toFinset_card' (SteinerEdgeBudget.cliqueOn (B i)).edgeSet).symm.trans
        (SteinerEdgeBudget.cliqueOn_count (B i))
    rwa [size] at count'
  have pos : 0 < C.choose 2 := Nat.choose_pos C2
  unfold BlockThinning.activeProb
  rw [count]
  exact (ambient_eq pos p1).symm

/-- For sufficiently large host order, the base thinning rate lies
between the prescribed strict exponent margins. -/
theorem eventually_rate_window {b : ℕ} (b0 : 0 < b) {δlow δ δhigh : ℝ}
    (lowerMargin : δlow < δ) (upperMargin : δ < δhigh) (highHalf : δhigh < 1/2) :
    ∀ᶠ N : ℕ in atTop,
      probability δlow N ≤ tagRate b (probability δ N) ∧
        tagRate b (probability δ N) ≤ probability δhigh N := by
  have atTopN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have grows := (tendsto_rpow_atTop (sub_pos.mpr lowerMargin)).comp atTopN
  filter_upwards [grows.eventually_ge_atTop (b:ℝ),eventually_ge_atTop (2:ℕ)] with N scale N2
  have N1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have N0 : (0:ℝ) < N := zero_lt_one.trans N1
  have bR : (0:ℝ) < b := by exact_mod_cast b0
  have baseMem := probability_mem_open N2 (upperMargin.trans highHalf)
  obtain ⟨lo,hi⟩ := finite_bounds b0 baseMem.1 baseMem.2
  change (b:ℝ) ≤ (N:ℝ)^(δ-δlow : ℝ) at scale
  have lower : probability δlow N ≤ probability δ N/(b:ℝ) := by
    apply (le_div_iff₀ bR).mpr
    have H := mul_le_mul_of_nonneg_left scale (Real.rpow_nonneg N0.le (δlow-1/2))
    unfold probability
    rw [←Real.rpow_add N0,show (δlow-1/2)+(δ-δlow) = δ-1/2 by ring] at H
    exact H
  have upper : probability δ N ≤ probability δhigh N := by
    unfold probability
    exact Real.rpow_le_rpow_of_exponent_le N1.le (sub_le_sub_right upperMargin.le _)
  exact ⟨lower.trans lo,hi.trans upper⟩

end SteinerBaseRateWindow
