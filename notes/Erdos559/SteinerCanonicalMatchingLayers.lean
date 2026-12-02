import notes.Erdos559.SteinerTaggedLayerSelection
import notes.Erdos559.SteinerSampledCliqueMono
import notes.Erdos559.SteinerLayerCoupling

/-!
# Canonical reindexing of tagged matching layers

The layers are indexed by Fin z and their block labels are the vertex
sets themselves. This lets the monochromatic layer theorem and the
tagged selector use the same set of dense activation trials.
-/

open Finset SteinerCut SteinerTaggedLayerSelection
open scoped Classical BigOperators

namespace SteinerCanonicalMatchingLayers

/-- Two labelled blocks in a pair design cannot have the same vertex
set when their common size is at least two. -/
theorem blocks_injective {I V : Type*} (B : I → Finset V) (s : Finset I) {C : ℕ}
    (hC : 2 ≤ C) (design : PairDesign B s) (uniform : ∀ i ∈ s, (B i).card = C) :
    Set.InjOn B (s : Set I) := by
  intro i hi j hj eq
  have two : 1 < (B i).card := by rw [uniform i hi]; exact hC
  obtain ⟨x, y, hx, hy, ne⟩ := Finset.one_lt_card_iff.mp two
  exact (design x y ne).unique ⟨hi, hx, hy⟩ ⟨hj, eq ▸ hx, eq ▸ hy⟩

/-- Reindex the selected layers and replace their labels by blocks.
The final block of conditions is the exact layer hypothesis of
SteinerSampledCliqueMono.whp at loss ceil(ηN). -/
theorem reindex {I : Type*} {n C z : ℕ} (B : I → Finset (Fin n)) (s A : Finset I)
    (hC : 2 ≤ C) (design : PairDesign B s) (sample : A ⊆ s)
    (uniform : ∀ i ∈ s, (B i).card = C) {η : ℝ} (chosen : HasTaggedLayers B A C z η) :
    ∃ M : Fin z → Finset (Finset (Fin n)),
      (∀ j, M j ⊆ A.image B) ∧
      Pairwise (fun i j => Disjoint (M i) (M j)) ∧
      (∀ j, (1 - η) * (n : ℝ) ≤ ((M j).biUnion id).card) ∧
      ∀ j, (M j : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        (∀ W ∈ M j, W.card = C) ∧
        n ≤ ((M j).biUnion id).card + ⌈η * (n : ℝ)⌉₊ := by
  obtain ⟨k, L, labels, sizeL, inside, distinct, matching, sized, coverage⟩ := chosen
  let e : ↥L ≃ Fin z := Finset.equivFinOfCardEq sizeL
  let index (j : Fin z) : Fin k := (e.symm j).val
  let M (j : Fin z) : Finset (Finset (Fin n)) := (labels (index j)).image B
  have inL (j : Fin z) : index j ∈ L := (e.symm j).property
  have indexInj : Function.Injective index :=
    fun _ _ he => e.symm.injective (Subtype.ext he)
  have blocksInj := blocks_injective B s hC design uniform
  have union_eq (j : Fin z) : (M j).biUnion id = (labels (index j)).biUnion B := by
    change ((labels (index j)).image B).biUnion id = _
    rw [Finset.image_biUnion]
    rfl
  have cover (j : Fin z) : (1 - η) * (n : ℝ) ≤ ((M j).biUnion id).card := by
    rw [union_eq]
    exact coverage (index j) (inL j)
  refine ⟨M, ?_, ?_, cover, ?_⟩
  · intro j W hW
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hW
    exact Finset.mem_image_of_mem B (inside (index j) (inL j) hi)
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro W hi hj
    obtain ⟨a, ha, sameA⟩ := Finset.mem_image.mp hi
    obtain ⟨b, hb, sameB⟩ := Finset.mem_image.mp hj
    have eq : a = b := blocksInj (sample (inside (index i) (inL i) ha))
      (sample (inside (index j) (inL j) hb)) (sameA.trans sameB.symm)
    exact Finset.disjoint_left.mp (distinct (inL i) (inL j) (fun h => ne (indexInj h)))
      ha (eq.symm ▸ hb)
  · intro j
    refine ⟨?_, ?_, ?_⟩
    · intro W hW X hX ne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hW
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hX
      exact matching (index j) (inL j) ha hb (fun h => ne (congrArg B h))
    · intro W hW
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hW
      exact sized (index j) (inL j) a ha
    · have ceiling := Nat.le_ceil (η * (n : ℝ))
      have bound : (n : ℝ) ≤ (((M j).biUnion id).card : ℝ) + (⌈η * (n : ℝ)⌉₊ : ℝ) := by
        linarith only [cover j, ceiling]
      exact_mod_cast bound

/-- The layer theorem and the selector use the same tagged-pair set. -/
theorem ground_eq_cells {J : Type*} [DecidableEq J] {z : ℕ} (M : Fin z → Finset J) :
    SteinerLayerDegrees.ground M = SteinerLayerCoupling.cells Finset.univ M := by
  ext x
  rw [SteinerLayerCoupling.mem_cells]
  simp only [Finset.mem_univ, true_and]
  unfold SteinerLayerDegrees.ground
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, eq, h⟩
    simpa only [eq] using h
  · intro h
    exact ⟨x.1, rfl, h⟩

/-- A forbidden activation set has the same mass in the two interfaces. -/
theorem dense_failure_mass_eq {J : Type*} [DecidableEq J] {z : ℕ} (M : Fin z → Finset J)
    (bad : Finset (Finset (SteinerLayerDegrees.Tag z J)))
    (inside : bad ⊆ (SteinerLayerDegrees.ground M).powerset) (p : ℝ) :
    FiniteBernoulli.eventMass (SteinerLayerCoupling.cells Finset.univ M) p (fun A => A ∈ bad) =
      ∑ A ∈ bad, SteinerSampling.wt (SteinerLayerDegrees.ground M) A p := by
  rw [← ground_eq_cells M]
  unfold FiniteBernoulli.eventMass
  let weight (A : Finset (SteinerLayerDegrees.Tag z J)) : ℝ :=
    @ite ℝ (A ∈ bad) (Classical.propDecidable _) (FiniteBernoulli.mass
      (SteinerLayerDegrees.ground M) A p) 0
  change (∑ A ∈ (SteinerLayerDegrees.ground M).powerset, weight A) = _
  calc
    _ = ∑ A ∈ bad, weight A := (Finset.sum_subset inside (fun _ _ h => if_neg h)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A hA
      dsimp only [weight]
      rw [if_pos hA]
      rfl

end SteinerCanonicalMatchingLayers
