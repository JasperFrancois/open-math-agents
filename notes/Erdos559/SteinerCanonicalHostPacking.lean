import notes.Erdos559.SteinerCanonicalLayerMonoEvent
import notes.Erdos559.SteinerJointBasePacking

/-!
# The canonical host packing from the joint base witness
-/

open Filter Finset SimpleGraph
open scoped Topology

namespace SteinerCanonicalHostPacking

/-- The reindexed matching layers over the very same selected base blocks. -/
structure Reindexed {N : ℕ} (selected : Finset (Finset (Fin N))) (C z : ℕ) (δ η : ℝ) where
  M : Fin z → Finset (Finset (Fin N))
  inside : ∀ i, M i ⊆ selected
  separate : Pairwise fun i j => Disjoint (M i) (M j)
  coverage : ∀ i, (1 - η) * (N : ℝ) ≤ ((M i).biUnion id).card
  layerSpec : ∀ i, (M i : Set (Finset (Fin N))).PairwiseDisjoint id ∧
    (∀ a ∈ M i, a.card = C) ∧ N ≤ ((M i).biUnion id).card + ⌈η * (N : ℝ)⌉₊
  valid : (SteinerCanonicalLayerMonoEvent.packing M selected inside
    (fun i => (layerSpec i).1) (fun i => (layerSpec i).2.1)).Valid δ

namespace Reindexed

variable {N C z : ℕ} {selected : Finset (Finset (Fin N))} {δ η : ℝ}

def packing (D : Reindexed selected C z δ η) :
    SteinerFixedHostBudget.Packing (Fin z) (Finset (Fin N)) (Fin N) C :=
  SteinerCanonicalLayerMonoEvent.packing D.M selected D.inside
    (fun i => (D.layerSpec i).1) (fun i => (D.layerSpec i).2.1)

theorem tagCount (D : Reindexed selected C z δ η) : D.packing.layers.card = z := by
  simp [packing, SteinerCanonicalLayerMonoEvent.packing]

theorem activations_eq (D : Reindexed selected C z δ η) :
    D.packing.activations = SteinerLayerCoupling.cells Finset.univ D.M := rfl

end Reindexed

/-- The change of layer indices preserves the selected base and its budget. -/
theorem of_witness {N C z : ℕ} {δ p q γ η θ : ℝ} {blocks : Finset (Finset (Fin N))}
    {ambientBad : Finset (Sym2 (Fin N)) → Prop}
    (w : SteinerJointBasePacking.Witness id blocks C z δ p q γ η θ ambientBad)
    (C2 : 2 ≤ C) (design : SteinerCut.PairDesign id blocks)
    (uniform : ∀ a ∈ blocks, a.card = C) :
    ∃ D : Reindexed w.packing.selected C z δ η, D.packing.base = w.packing.base := by
  have chosen : SteinerTaggedLayerSelection.HasTaggedLayers id w.packing.selected C z η := by
    refine ⟨w.k, w.packing.layers, w.packing.labels, w.tagCount, w.packing.selected_labels,
      w.separate, ?_, ?_, ?_⟩
    · simpa only [w.sameBlocks] using w.packing.matching
    · simpa only [w.sameBlocks] using w.packing.uniform
    · simpa only [w.sameBlocks] using w.coverage
  obtain ⟨M, hi, separate, coverage, layerSpec⟩ :=
    SteinerCanonicalMatchingLayers.reindex id blocks w.packing.selected C2 design
      w.selected_sub uniform chosen
  have inside : ∀ i, M i ⊆ w.packing.selected := by
    simpa only [Finset.image_id] using hi
  let P := SteinerCanonicalLayerMonoEvent.packing M w.packing.selected inside
    (fun i => (layerSpec i).1) (fun i => (layerSpec i).2.1)
  have baseEq : P.base = w.packing.base := by
    change SteinerCut.blockGraph id w.packing.selected =
      SteinerCut.blockGraph w.packing.blocks w.packing.selected
    rw [w.sameBlocks]
  have layersEq : P.layers.card = w.packing.layers.card := by
    rw [w.tagCount]
    simp [P, SteinerCanonicalLayerMonoEvent.packing]
  have valid : P.Valid δ := by
    unfold SteinerFixedHostBudget.Packing.Valid
    rw [baseEq, layersEq]
    exact w.valid
  exact ⟨⟨M, inside, separate, coverage, layerSpec, valid⟩, baseEq⟩

/-- The monochromatic-layer error vanishes uniformly over legal layer counts. -/
theorem eventually_mono_budget {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ z ≤ N, (z : ℝ) * Real.exp (-(N : ℝ)) < ε := by
  have grow : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp grow
  filter_upwards [small.eventually (gt_mem_nhds ε0)] with N hN z hz
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz) (Real.exp_pos _).le).trans_lt hN

end SteinerCanonicalHostPacking
