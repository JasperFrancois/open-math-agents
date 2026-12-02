import notes.Erdos559.SteinerEqualCellExtension
import notes.Erdos559.SteinerSubcutTransfer

/-!
# Indexing the original regularity exceptions after extension

The robust sampled-block estimates use a whole-host partition. Only
the original region cells and their exceptional pairs enter the
deletion extraction.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerRegularityExtension

variable {V : Type*} [Fintype V]

/-- Extend the region cells to admissible parts and carry their bad
pairs to the original-cell indices of the extended family. -/
theorem extend_and_index (R : SimpleGraph V) (region : Finset V)
    (initial : Finset (Finset V)) (bad : Finset (Finset (Finset V)))
    (b C : ℕ) (b0 : 0 < b) (initialNe : initial.Nonempty)
    (apart : (initial : Set (Finset V)).PairwiseDisjoint id)
    (size : ∀ X ∈ initial, X.card = b)
    (inside : ∀ X ∈ initial, X ⊆ region)
    (β ε p : ℝ) (spread : 16*((Fintype.card V / b : ℕ):ℝ) ≤ β^2*C)
    (regular : ∀ X ∈ initial, ∀ Y ∈ initial, X ≠ Y →
      ({X,Y}:Finset (Finset V)) ∉ bad → SparsePairs.Regular R ε p X Y) :
    ∃ t : ℕ, ∃ parts : SteinerRobustSampling.AdmissibleParts V (Fin t) C β,
      ∃ (old : Finset (Fin t)) (badIndex : Finset (Finset (Fin t))),
        parts.cells = Finset.univ ∧ old.image parts.part = initial ∧
        old.card = initial.card ∧ old ⊆ parts.cells ∧
        (∀ i ∈ old, parts.part i ⊆ region ∧ (parts.part i).card = b) ∧
        t ≤ Fintype.card V / b ∧ badIndex ⊆ old.powersetCard 2 ∧
        badIndex.card ≤ bad.card ∧
        ∀ i ∈ old, ∀ j ∈ old, i ≠ j → ({i,j}:Finset (Fin t)) ∉ badIndex →
          SparsePairs.Regular R ε p (parts.part i) (parts.part j) := by
  obtain ⟨t,parts,old,all,image,partSize,bound⟩ :=
    SteinerEqualCellExtension.admissible_extension initial b C b0 initialNe apart size β spread
  have membership (i : Fin t) (hi : i ∈ old) : parts.part i ∈ initial := by
    rw [← image]
    exact Finset.mem_image_of_mem parts.part hi
  have subset : old ⊆ parts.cells := by rw [all]; exact Finset.subset_univ _
  have injective : (old : Set (Fin t)).InjOn parts.part := by
    intro i hi j hj same
    by_contra ne
    obtain ⟨x,hx⟩ := Finset.card_pos.mp ((partSize i).symm ▸ b0)
    exact Finset.disjoint_left.mp (parts.disjoint (subset hi) (subset hj) ne) hx (same ▸ hx)
  let badIndex := (old.powersetCard 2).filter fun pair => pair.image parts.part ∈ bad
  have fromIndex (P : Finset (Fin t)) (h : P ∈ badIndex) : P ⊆ old :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).1
  have imageInj : (badIndex : Set (Finset (Fin t))).InjOn (fun P => P.image parts.part) := by
    intro P hP Q hQ same
    change P.image parts.part = Q.image parts.part at same
    ext x
    constructor
    · intro px
      have imageMem : parts.part x ∈ Q.image parts.part :=
        same ▸ Finset.mem_image_of_mem parts.part px
      obtain ⟨y,qy,eq⟩ := Finset.mem_image.mp imageMem
      exact injective (fromIndex Q hQ qy) (fromIndex P hP px) eq ▸ qy
    · intro qx
      have imageMem : parts.part x ∈ P.image parts.part :=
        same.symm ▸ Finset.mem_image_of_mem parts.part qx
      obtain ⟨y,py,eq⟩ := Finset.mem_image.mp imageMem
      exact injective (fromIndex P hP py) (fromIndex Q hQ qx) eq ▸ py
  have badCount : badIndex.card ≤ bad.card := by
    rw [← Finset.card_image_of_injOn imageInj]
    apply Finset.card_le_card
    intro P included
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp included
    exact (Finset.mem_filter.mp hQ).2
  have oldCount : old.card = initial.card :=
    (Finset.card_image_of_injOn injective).symm.trans (congrArg Finset.card image)
  refine ⟨t,parts,old,badIndex,all,image,oldCount,subset,
    fun i hi => ⟨inside _ (membership i hi),partSize i⟩,bound,
    Finset.filter_subset _ _,badCount,?_⟩
  intro i hi j hj ne good
  have different : parts.part i ≠ parts.part j := fun eq => ne (injective hi hj eq)
  apply regular _ (membership i hi) _ (membership j hj) different
  intro fails
  apply good
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj),by simp [ne]⟩,?_⟩
  simpa only [Finset.image_insert,Finset.image_singleton] using fails

end SteinerRegularityExtension

