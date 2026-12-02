import notes.Erdos559.SteinerEqualCutInheritance
import notes.Erdos559.SteinerInheritedRedCuts
import notes.Erdos559.SteinerPreparedInheritedCells

/-!
# Prepared red cells from equal-size cuts

Use the common original cell size to choose the candidate order and
the cover budget from the localized inheritance event.
-/

open Finset SimpleGraph
open SteinerInheritanceConditioning SteinerInheritanceSampling
open SteinerPreparedInheritedCells SteinerInheritedRedCuts
open scoped Classical

namespace SteinerEqualCellRedCuts

variable {V I : Type*}

theorem cover_small [Fintype V] (R : SimpleGraph V) (D : Finset (Sym2 V))
    (host : R ≤ fromEdgeSet (D : Set (Sym2 V))) (r : ℕ) (q m : ℕ → ℕ)
    (γ ε η p : ℝ) (good : SteinerEqualCutInheritance.Good D r q m γ ε η p)
    (U W : Finset V) (same : U.card = W.card)
    (large : γ*(Fintype.card V : ℝ) ≤ U.card) (base : SparsePairs.Regular R ε p U W) :
    ¬ largeCover U W (badCut R U W (q U.card) η p) (m U.card) (D \ cut U W) := by
  have cutReg := ((SteinerInheritancePruning.quality_onCut R U W U W ε p
    (SparsePairs.density R U W) Finset.Subset.rfl Finset.Subset.rfl).mpr ⟨base,le_rfl⟩).1
  exact good.2 U W ⟨base.1,same,large⟩ (cutEdges R U W) (cutEdges_subset host U W) cutReg

/-- On an equal-size cell family the listed bad samples detect all
failures, and each original pair has a small cover of its bad anchors. -/
theorem red_cut_inputs [Fintype V] (R : SimpleGraph V) (D : Finset (Sym2 V))
    (host : R ≤ fromEdgeSet (D : Set (Sym2 V))) (cells : I → Finset V)
    (r b : ℕ) (q m : ℕ → ℕ) {γ ε η p d : ℝ}
    (good : SteinerEqualCutInheritance.Good D r q m γ ε η p)
    (size : ∀ i, (cells i).card = b) (large : γ*(Fintype.card V : ℝ) ≤ b)
    (regular : ∀ ⦃i j⦄, i ≠ j → SparsePairs.Regular R ε p (cells i) (cells j))
    (margin : ∀ ⦃i j⦄, i ≠ j → d ≤ SparsePairs.density R (cells i) (cells j)-η*p/2) :
    let bad : I → I → Finset (Finset V × Finset V) :=
      fun i j => badCut R (cells i) (cells j) (q b) η p
    (∀ i j, i ≠ j → ∀ X ⊆ cells i, ∀ Y ⊆ cells j,
      X.card = q b → Y.card = q b →
      ¬ (SparsePairs.Regular R η p X Y ∧ d ≤ SparsePairs.density R X Y) →
      (X,Y) ∈ bad i j) ∧
    ∀ i j, i ≠ j → ¬ largeCover (cells i) (cells j) (bad i j) (m b)
      (D \ cut (cells i) (cells j)) := by
  dsimp only
  constructor
  · intro i j ne X hx Y hy sx sy fails
    exact bad_detect R (cells i) (cells j) (q b) ε η p d (regular ne) (margin ne)
      X Y hx hy sx sy fails
  · intro i j ne
    have same := (size i).trans (size j).symm
    have enough : γ*(Fintype.card V : ℝ) ≤ (cells i).card := (size i).symm ▸ large
    simpa only [size i] using
      cover_small R D host r q m γ ε η p good (cells i) (cells j) same enough (regular ne)

/-- Feed the localized cut event directly to the preparation theorem
using one common original cell size. -/
theorem prepare [Fintype V] (R : SimpleGraph V) (D : Finset (Sym2 V))
    (host : R ≤ fromEdgeSet (D : Set (Sym2 V))) (original : Cell → Finset V)
    (r b full : ℕ) (q m : ℕ → ℕ) {γ ε η p d₀ d : ℝ}
    (good : SteinerEqualCutInheritance.Good D r q m γ ε η p)
    (size : ∀ i, (original i).card = b) (large : γ*(Fintype.card V : ℝ) ≤ b)
    (want : 0 < q b)
    (p0 : 0 ≤ p) (ε0 : 0 < ε) (εquarter : ε < 1/4) (dense0 : 0 ≤ d₀-ε*p)
    (linkRoom : 2*ε*p ≤ (d₀-ε*p)/4) (trimBudget : 20*(2*ε) ≤ 1/4)
    (coverBudget : (((Fintype.card Cell)^2*(2*m b) : ℕ) : ℝ) ≤ (1/2:ℝ)*b)
    (fullFit : (full:ℝ) ≤ (d₀-ε*p)/4*b)
    (regular : ∀ ⦃i j⦄, i ≠ j → SparsePairs.Regular R ε p (original i) (original j))
    (dense : ∀ ⦃i j⦄, i ≠ j → d₀ ≤ SparsePairs.density R (original i) (original j))
    (margin : d ≤ d₀-η*p/2) :
    Nonempty (Prepared R original p (4*ε) (d₀-3*ε*p) η d (q b) full) := by
  have densityMargin ⦃i j : Cell⦄ (e : i ≠ j) :
      d ≤ SparsePairs.density R (original i) (original j)-η*p/2 :=
    margin.trans (sub_le_sub_right (dense e) _)
  obtain ⟨detect,small⟩ := red_cut_inputs R D host original r b q m good size large
    (fun {_ _} e => regular e) (fun {_ _} e => densityMargin e)
  exact SteinerPreparedInheritedCells.prepare R D host original
    (fun i j => badCut R (original i) (original j) (q b) η p)
    (m b) (q b) full want p0 ε0 εquarter dense0 linkRoom trimBudget
    (fun i => (size i).symm ▸ coverBudget)
    (fun i => (size (some i)).symm ▸ fullFit)
    (fun {_ _} e => regular e) (fun {_ _} e => dense e) detect small

end SteinerEqualCellRedCuts

