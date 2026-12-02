import notes.Erdos559.SteinerRobustSampling

/-!
# Extending a family of equal cells

Fill the uncovered vertices with more cells of the same size, leaving
fewer than one cell's worth of vertices. The old cells stay in the
larger family and can retain their own regularity conclusions.
-/

open Finset
open scoped Classical

namespace SteinerEqualCellExtension

variable {V : Type*} [Fintype V]

/-- Every disjoint family of nonempty equal cells extends to a family
with fewer than one cell's worth of uncovered vertices. -/
theorem extend (initial : Finset (Finset V)) (b : ℕ) (b0 : 0 < b)
    (apart : (initial : Set (Finset V)).PairwiseDisjoint id)
    (size : ∀ X ∈ initial, X.card = b) :
    ∃ P : Finset (Finset V), initial ⊆ P ∧
      (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ X ∈ P, X.card = b) ∧
      (Finset.univ \ P.biUnion id).card < b := by
  let allowed := (Finset.univ : Finset V).powersetCard b
  let families := allowed.powerset.filter fun P =>
    initial ⊆ P ∧ (P : Set (Finset V)).PairwiseDisjoint id
  have start : initial ∈ families := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (fun X h => Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,size X h⟩),Subset.refl _,apart⟩
  obtain ⟨P,hP,maximal⟩ := Finset.exists_max_image families Finset.card ⟨initial,start⟩
  obtain ⟨valid,keep,disjoint⟩ := Finset.mem_filter.mp hP
  have inside : P ⊆ allowed := Finset.mem_powerset.mp valid
  refine ⟨P,keep,disjoint,fun X h => (Finset.mem_powersetCard.mp (inside h)).2,?_⟩
  by_contra! wide
  obtain ⟨W,unused,wSize⟩ := Finset.exists_subset_card_eq wide
  have disjointW (X : Finset V) (xP : X ∈ P) : Disjoint W X := by
    refine Finset.disjoint_left.mpr fun x xW xX => ?_
    exact (Finset.mem_sdiff.mp (unused xW)).2 (Finset.mem_biUnion.mpr ⟨X,xP,xX⟩)
  have noW : W ∉ P := by
    intro wP
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (wSize.symm ▸ b0)
    exact Finset.disjoint_left.mp (disjointW W wP) hx hx
  have nextApart : ((insert W P : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
    intro X hX Y hY ne
    rcases Finset.mem_insert.mp hX with rfl | oldX
    · rcases Finset.mem_insert.mp hY with rfl | oldY
      · exact (ne rfl).elim
      · exact disjointW Y oldY
    · rcases Finset.mem_insert.mp hY with rfl | oldY
      · exact (disjointW X oldX).symm
      · exact disjoint oldX oldY ne
  have nextInside : insert W P ⊆ allowed :=
    Finset.insert_subset (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,wSize⟩) inside
  have next : insert W P ∈ families := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr nextInside,keep.trans (Finset.subset_insert _ _),nextApart⟩
  have count := maximal (insert W P) next
  rw [Finset.card_insert_of_notMem noW] at count
  omega

/-- Turn the extended family into whole-host admissible parts, with
an explicit subfamily of indices for the original cells. -/
theorem admissible_extension (initial : Finset (Finset V))
    (b C : ℕ) (b0 : 0 < b) (initialNe : initial.Nonempty)
    (apart : (initial : Set (Finset V)).PairwiseDisjoint id)
    (size : ∀ X ∈ initial, X.card = b)
    (β : ℝ) (spread : 16*((Fintype.card V / b : ℕ):ℝ) ≤ β^2*C) :
    ∃ t : ℕ, ∃ parts : SteinerRobustSampling.AdmissibleParts V (Fin t) C β,
      ∃ old : Finset (Fin t), parts.cells = Finset.univ ∧
        old.image parts.part = initial ∧
        (∀ i, (parts.part i).card = b) ∧ t ≤ Fintype.card V / b := by
  obtain ⟨P,keep,disjoint,pSize,leftover⟩ := extend initial b b0 apart size
  have pNe : P.Nonempty := initialNe.mono keep
  have p0 : 0 < P.card := Finset.card_pos.mpr pNe
  let U := P.biUnion id
  have tally : U.card = P.card*b := by
    rw [Finset.card_biUnion disjoint]
    exact Finset.sum_const_nat pSize
  have fit : P.card*b ≤ Fintype.card V := tally ▸ Finset.card_le_univ U
  have bound : P.card ≤ Fintype.card V / b := (Nat.le_div_iff_mul_le b0).mpr fit
  have balance : Fintype.card V ≤ 2*P.card*b := by
    have split := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    rw [Finset.card_univ,tally] at split
    have width : b ≤ P.card*b := by
      simpa only [one_mul] using Nat.mul_le_mul_right b (show 1 ≤ P.card by omega)
    change (Finset.univ \ U).card < b at leftover
    rw [mul_assoc]
    omega
  let e : Fin P.card ≃ ↥P := Fintype.equivOfCardEq (by simp)
  let cells (i : Fin P.card) := (e i).val
  have eqSize (i : Fin P.card) : (cells i).card = b := pSize _ (e i).property
  have sep : Pairwise fun i j => Disjoint (cells i) (cells j) := by
    intro i j ne
    have diff : cells i ≠ cells j := fun eq => ne (e.injective (Subtype.ext eq))
    exact disjoint (e i).property (e j).property diff
  let parts : SteinerRobustSampling.AdmissibleParts V (Fin P.card) C β := {
    cells := Finset.univ
    part := cells
    disjoint := fun _ _ _ _ ne => sep ne
    positive := by simpa using p0
    balanced := fun i _ => by
      simp only [eqSize i,Finset.card_univ,Fintype.card_fin]
      exact_mod_cast balance
    parameters := by
      simp only [Finset.card_univ,Fintype.card_fin]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast bound) (by norm_num)).trans spread }
  let old := (Finset.univ : Finset (Fin P.card)).filter fun i => cells i ∈ initial
  refine ⟨P.card,parts,old,rfl,?_,eqSize,bound⟩
  ext X
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hi).2
  · intro hx
    let idx := e.symm ⟨X,keep hx⟩
    have image : cells idx = X := by simp [cells,idx]
    exact Finset.mem_image.mpr ⟨idx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,image.symm ▸ hx⟩,image⟩

end SteinerEqualCellExtension

