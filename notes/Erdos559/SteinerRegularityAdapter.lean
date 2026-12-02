import notes.Erdos559.SteinerHostColourAssembly
import notes.Erdos559.SteinerRobustSampling

/-!
# From ordered regularity tests to regular cell families

The team sparse regularity theorem uses ordered index pairs and
Mathlib edge density. The cell-extraction theorems use unordered pairs
of indices or of the cell finsets themselves.
-/

open Finset SimpleGraph
open SteinerPreparedInheritedCells SteinerHostColourAssembly
open scoped Classical

namespace SteinerRegularityAdapter

variable {V : Type*}

noncomputable def indexBad {t : ℕ} (bad : Finset (Fin t × Fin t)) : Finset (Finset (Fin t)) :=
  (bad.filter fun ij => ij.1 < ij.2).image fun ij => {ij.1,ij.2}

/-- Convert the team regular pair test and its ordered exceptional set
to the index-pair representation used by the deletion argument. -/
theorem ordered_to_index {t : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Fin t → Finset V) (bad : Finset (Fin t × Fin t)) (ε p : ℝ)
    (apart : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (regular : ∀ i j, i < j → (i,j) ∉ bad →
      ∀ X ⊆ C i, ∀ Y ⊆ C j, ε*((C i).card:ℝ) ≤ X.card → ε*((C j).card:ℝ) ≤ Y.card →
      |(G.edgeDensity X Y : ℝ)-(G.edgeDensity (C i) (C j):ℝ)| ≤ ε*p) :
    indexBad bad ⊆ (Finset.univ : Finset (Fin t)).powersetCard 2 ∧
      (indexBad bad).card ≤ bad.card ∧
      (∀ i j, i ≠ j → ({i,j}:Finset (Fin t)) ∉ indexBad bad →
        SparsePairs.Regular G ε p (C i) (C j)) := by
  refine ⟨?_,?_,?_⟩
  · intro P inside
    obtain ⟨ij,hij,rfl⟩ := Finset.mem_image.mp inside
    have ne := (Finset.mem_filter.mp hij).2.ne
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp [ne]⟩
  · exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  · have forward (i j : Fin t) (lt : i < j) (good : ({i,j}:Finset (Fin t)) ∉ indexBad bad) :
        SparsePairs.Regular G ε p (C i) (C j) := by
      have outside : (i,j) ∉ bad := by
        intro h
        exact good (Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨h,lt⟩,rfl⟩)
      exact regular_of_edgeDensity G (C i) (C j) ε p (apart i j lt.ne)
        (regular i j lt outside)
    intro i j ne good
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact forward i j lt good
    · have good' : ({j,i}:Finset (Fin t)) ∉ indexBad bad := by
        rwa [Finset.pair_comm]
      exact SteinerCycleArms.regular_swap (forward j i gt good')

noncomputable def collection {t : ℕ} (C : Fin t → Finset V) : Finset (Finset V) :=
  Finset.univ.image C

noncomputable def cellBad {t : ℕ} (C : Fin t → Finset V)
    (bad : Finset (Fin t × Fin t)) : Finset (Finset (Finset V)) :=
  (indexBad bad).image fun pair => pair.image C

/-- A nonempty equal-size partition and its exceptional pairs, in the
representation expected by the densifier regular-cell theorem. -/
theorem ordered_to_cells {t b : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (region : Finset V) (C : Fin t → Finset V) (bad : Finset (Fin t × Fin t)) (ε p : ℝ)
    (b0 : 0 < b) (ε0 : 0 ≤ ε)
    (inRegion : ∀ i, C i ⊆ region) (size : ∀ i, (C i).card = b)
    (apart : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (few : (bad.card : ℝ) ≤ (ε/2)*t*((t:ℝ)-1)/2)
    (regular : ∀ i j, i < j → (i,j) ∉ bad →
      ∀ X ⊆ C i, ∀ Y ⊆ C j, ε*((C i).card:ℝ) ≤ X.card → ε*((C j).card:ℝ) ≤ Y.card →
      |(G.edgeDensity X Y : ℝ)-(G.edgeDensity (C i) (C j):ℝ)| ≤ ε*p) :
    (collection C).card = t ∧
      (∀ X ∈ collection C, X ⊆ region ∧ X.card = b) ∧
      ((collection C : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id ∧
      (collection C).biUnion id = (Finset.univ : Finset (Fin t)).biUnion C ∧
      cellBad C bad ⊆ (collection C).powersetCard 2 ∧
      ((cellBad C bad).card:ℝ) ≤ (ε/4)*((collection C).card:ℝ)^2 ∧
      ∀ X ∈ collection C, ∀ Y ∈ collection C, X ≠ Y →
        ({X,Y}:Finset (Finset V)) ∉ cellBad C bad → SparsePairs.Regular G ε p X Y := by
  have inj : Function.Injective C := by
    intro i j eq
    by_contra ne
    obtain ⟨x,hx⟩ := Finset.card_pos.mp ((size i).symm ▸ b0)
    exact Finset.disjoint_left.mp (apart i j ne) hx (eq ▸ hx)
  have count : (collection C).card = t := by
    simpa [collection] using Finset.card_image_of_injective (Finset.univ : Finset (Fin t)) inj
  obtain ⟨inPairs,badCount,passed⟩ := ordered_to_index G C bad ε p apart regular
  refine ⟨count,?_,?_,?_,?_,?_,?_⟩
  · intro X hX
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hX
    exact ⟨inRegion i,size i⟩
  · intro X hX Y hY ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hY
    exact apart i j (fun eq => ne (congrArg C eq))
  · ext v
    constructor
    · intro h
      obtain ⟨X,hX,hv⟩ := Finset.mem_biUnion.mp h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hX
      exact Finset.mem_biUnion.mpr ⟨i,hi,hv⟩
    · intro h
      obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨C i,Finset.mem_image_of_mem C hi,hv⟩
  · intro B hB
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp (inPairs hP)
    exact Finset.mem_powersetCard.mpr ⟨Finset.image_mono C sub,
      (Finset.card_image_of_injective P inj).trans sz⟩
  · have cap : ((cellBad C bad).card:ℝ) ≤ bad.card := by
      exact_mod_cast (Finset.card_image_le.trans badCount :
        (cellBad C bad).card ≤ bad.card)
    rw [count]
    exact cap.trans (few.trans (by nlinarith only [mul_nonneg ε0 (Nat.cast_nonneg t)]))
  · intro X hX Y hY ne good
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hY
    apply passed i j (fun eq => ne (congrArg C eq))
    intro badIndex
    exact good (Finset.mem_image.mpr ⟨{i,j},badIndex,by simp⟩)

/-- The whole-host equal-size partition has the shape used by
the robust sampled-block estimates when its numerical balance holds. -/
def admissible {t b c : ℕ} [Fintype V] (C : Fin t → Finset V) (β : ℝ)
    (t0 : 0 < t) (size : ∀ i, (C i).card = b)
    (apart : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (balanced : (Fintype.card V:ℝ) ≤ 2*t*b) (parameters : 16*(t:ℝ) ≤ β^2*c) :
    SteinerRobustSampling.AdmissibleParts V (Fin t) c β where
  cells := Finset.univ
  part := C
  disjoint := fun i _ j _ ne => apart i j ne
  positive := by simpa using t0
  balanced := fun i _ => by simpa [size i] using balanced
  parameters := by simpa using parameters

/-- Reindex the 21 selected cells by one reserve and twenty cycle labels. -/
theorem index_twenty_one (G : SimpleGraph V) (S : Finset (Finset V)) (b : ℕ)
    (p ε d : ℝ) (count : S.card = 21)
    (size : ∀ X ∈ S, X.card = b)
    (regular : ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y →
      SparsePairs.Regular G ε p X Y ∧ d ≤ SparsePairs.density G X Y) :
    ∃ C : Cell → Finset V,
      (∀ i, C i ∈ S ∧ (C i).card = b) ∧
      ∀ i j, i ≠ j → SparsePairs.Regular G ε p (C i) (C j) ∧
        d ≤ SparsePairs.density G (C i) (C j) := by
  have cardinal : Fintype.card Cell = Fintype.card ↥S := by
    simp [Cell,Label,Fintype.card_option,Fintype.card_prod,count]
  let e : Cell ≃ ↥S := Fintype.equivOfCardEq cardinal
  refine ⟨fun i => (e i).val,fun i => ⟨(e i).property,size _ (e i).property⟩,?_⟩
  intro i j ne
  exact regular _ (e i).property _ (e j).property
    (fun eq => ne (e.injective (Subtype.ext eq)))

end SteinerRegularityAdapter

