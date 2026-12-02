import notes.Erdos559.SteinerRandomInheritance
import notes.Erdos559.SteinerInheritancePruning

/-!
# Inherited cuts in a red subgraph

Expose only the red edges across the original pair of cells. On any
smaller pair inside those cells the cut graph has exactly the red
adjacencies. The good host event supplies small covers for all the
bad red sample pairs.
-/

open Finset SimpleGraph
open SteinerInheritanceConditioning SteinerInheritanceSampling
open scoped Classical

namespace SteinerInheritedRedCuts

variable {V I : Type*}

noncomputable def cutEdges [Fintype V] (R : SimpleGraph V) (U W : Finset V) : Finset (Sym2 V) :=
  R.edgeFinset ∩ cut U W

noncomputable def badCut [Fintype V] (R : SimpleGraph V) (U W : Finset V) (q : ℕ)
    (eta p : ℝ) : Finset (Finset V × Finset V) :=
  SteinerRandomInheritance.badSamples U W (cutEdges R U W) q eta p

theorem cutEdges_subset [Fintype V] {R : SimpleGraph V} {D : Finset (Sym2 V)}
    (host : R ≤ fromEdgeSet (D : Set (Sym2 V))) (U W : Finset V) :
    cutEdges R U W ⊆ D ∩ cut U W := by
  intro e he
  obtain ⟨inR,inCut⟩ := Finset.mem_inter.mp he
  refine Finset.mem_inter.mpr ⟨?_,inCut⟩
  induction e using Sym2.ind with
  | h x y =>
    exact (host (SimpleGraph.mem_edgeFinset.mp inR)).1

/-- A sample that fails the desired red quality must be listed among
the bad samples of the exposed pair. -/
theorem bad_detect [Fintype V] (R : SimpleGraph V) (U W : Finset V) (q : ℕ)
    (eps eta p d : ℝ) (base : SparsePairs.Regular R eps p U W)
    (margin : d ≤ SparsePairs.density R U W - eta*p/2)
    (X Y : Finset V) (xU : X ⊆ U) (yW : Y ⊆ W) (xCard : X.card = q) (yCard : Y.card = q)
    (fail : ¬ (SparsePairs.Regular R eta p X Y ∧ d ≤ SparsePairs.density R X Y)) :
    (X,Y) ∈ badCut R U W q eta p := by
  let F := cutEdges R U W
  let H := fromEdgeSet (F : Set (Sym2 V))
  have baseLower : SparsePairs.density R U W ≤ SparsePairs.density H U W :=
    ((SteinerInheritancePruning.quality_onCut R U W U W eps p (SparsePairs.density R U W)
      Finset.Subset.rfl Finset.Subset.rfl).mpr ⟨base, le_rfl⟩).2
  change (X,Y) ∈ SteinerInheritanceSmallSets.badPairs H U W q eta p (eta*p/8)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨xU,xCard⟩,
    Finset.mem_powersetCard.mpr ⟨yW,yCard⟩⟩, ?_⟩
  rintro ⟨reg,dense⟩
  apply fail
  apply (SteinerInheritancePruning.quality_onCut R U W X Y eta p d xU yW).mp
  refine ⟨reg, ?_⟩
  have lower := (abs_le.mp dense).1
  change d ≤ SparsePairs.density H X Y
  linarith only [lower,baseLower,margin]

theorem cover_small [Fintype V] (R : SimpleGraph V) (D : Finset (Sym2 V))
    (host : R ≤ fromEdgeSet (D : Set (Sym2 V))) (r q m : ℕ) (gamma eps eta p : ℝ)
    (good : SteinerRandomInheritance.Good D r q m gamma eps eta p)
    (U W : Finset V) (apart : Disjoint U W)
    (uLarge : gamma*(Fintype.card V : ℝ) ≤ U.card)
    (wLarge : gamma*(Fintype.card V : ℝ) ≤ W.card)
    (base : SparsePairs.Regular R eps p U W) :
    ¬ largeCover U W (badCut R U W q eta p) m (D \ cut U W) := by
  have cutReg := ((SteinerInheritancePruning.quality_onCut R U W U W eps p
    (SparsePairs.density R U W) Finset.Subset.rfl Finset.Subset.rfl).mpr ⟨base,le_rfl⟩).1
  exact good.2 U W apart uLarge wLarge (cutEdges R U W) (cutEdges_subset host U W) cutReg

/-- Assemble the exact two inputs to the deterministic pruning theorem. -/
theorem red_cut_inputs [Fintype V] (R : SimpleGraph V) (D : Finset (Sym2 V))
    (host : R ≤ fromEdgeSet (D : Set (Sym2 V))) (cells : I → Finset V)
    (apart : Pairwise fun i j => Disjoint (cells i) (cells j))
    (r q m : ℕ) (gamma eps eta p d : ℝ)
    (good : SteinerRandomInheritance.Good D r q m gamma eps eta p)
    (large : ∀ i, gamma*(Fintype.card V : ℝ) ≤ (cells i).card)
    (regular : ∀ i j, i ≠ j → SparsePairs.Regular R eps p (cells i) (cells j))
    (density : ∀ i j, i ≠ j → d ≤ SparsePairs.density R (cells i) (cells j)-eta*p/2) :
    let bad := fun i j => badCut R (cells i) (cells j) q eta p
    (∀ i j, i ≠ j → ∀ X ⊆ cells i, ∀ Y ⊆ cells j,
      X.card = q → Y.card = q →
      ¬ (SparsePairs.Regular R eta p X Y ∧ d ≤ SparsePairs.density R X Y) →
      (X,Y) ∈ bad i j) ∧
    (∀ i j, i ≠ j → ¬ largeCover (cells i) (cells j) (bad i j) m (D \ cut (cells i) (cells j))) := by
  refine ⟨?_,?_⟩
  · intro i j ne X xU Y yW xc yc fail
    exact bad_detect R (cells i) (cells j) q eps eta p d (regular i j ne) (density i j ne)
      X Y xU yW xc yc fail
  · intro i j ne
    exact cover_small R D host r q m gamma eps eta p good (cells i) (cells j)
      (apart ne) (large i) (large j) (regular i j ne)

/-- For the good host event, deleting ambient edges preserves every
medium cut bound and removes possible anchor witnesses. -/
theorem good_subset [Fintype V] {E D : Finset (Sym2 V)} (sub : E ⊆ D)
    {r q m : ℕ} {gamma eps eta p : ℝ}
    (good : SteinerRandomInheritance.Good D r q m gamma eps eta p) :
    SteinerRandomInheritance.Good E r q m gamma eps eta p := by
  constructor
  · intro U W apart enoughU enoughW
    have graphs : fromEdgeSet (E : Set (Sym2 V)) ≤ fromEdgeSet (D : Set (Sym2 V)) :=
      SimpleGraph.fromEdgeSet_mono (fun _ hx => sub hx)
    have cut : (((fromEdgeSet (E : Set (Sym2 V))).interedges U W).card : ℝ) ≤
        (((fromEdgeSet (D : Set (Sym2 V))).interedges U W).card : ℝ) := by
      exact_mod_cast SteinerArmExpansionEvent.interedges_le graphs U W
    exact cut.trans (good.1 U W apart enoughU enoughW)
  · intro U W apart uLarge wLarge F inside reg failed
    have nested : F ⊆ D ∩ cut U W := by
      intro e he
      obtain ⟨inE,inCut⟩ := Finset.mem_inter.mp (inside he)
      exact Finset.mem_inter.mpr ⟨sub inE,inCut⟩
    refine good.2 U W apart uLarge wLarge F nested reg ?_
    intro C included cap
    obtain ⟨i,hi,⟨B,hB,requirements⟩,no⟩ := failed C included cap
    refine ⟨i,hi,⟨B,hB,?_⟩,no⟩
    intro e he
    obtain ⟨inE,out⟩ := Finset.mem_sdiff.mp (requirements he)
    exact Finset.mem_sdiff.mpr ⟨sub inE,out⟩

/-- The good host event supplies pruning for every red subgraph. -/
theorem inherit_after_covers_of_good [Fintype V] [Fintype I] (R : SimpleGraph V)
    (D : Finset (Sym2 V)) (host : R ≤ fromEdgeSet (D : Set (Sym2 V))) (cells : I → Finset V)
    (apart : Pairwise fun i j => Disjoint (cells i) (cells j))
    (r q m : ℕ) (q0 : 0 < q) (gamma eps eta p d : ℝ)
    (good : SteinerRandomInheritance.Good D r q m gamma eps eta p)
    (large : ∀ i, gamma*(Fintype.card V : ℝ) ≤ (cells i).card)
    (regular : ∀ i j, i ≠ j → SparsePairs.Regular R eps p (cells i) (cells j))
    (density : ∀ i j, i ≠ j → d ≤ SparsePairs.density R (cells i) (cells j)-eta*p/2) :
    ∃ C : Finset V, C.card ≤ (Fintype.card I)^2*(2*m) ∧
      ∀ trimmed : I → Finset V,
        (∀ i, trimmed i ⊆ cells i) → (∀ i, Disjoint (trimmed i) C) →
      ∃ active : Finset V, Disjoint active C ∧
        (∀ i, trimmed i = cells i ∩ active) ∧
        (∀ v, (∀ i, v ∉ cells i) → v ∉ C → v ∈ active) ∧
        ∀ i j, i ≠ j → ∀ X ⊆ trimmed i, ∀ Y ⊆ trimmed j,
          X.card = q → Y.card = q → ∀ x y : V,
          x ∉ trimmed i → x ∉ trimmed j → y ∉ trimmed i → y ∉ trimmed j →
          (∀ u ∈ X, (SteinerInheritancePruning.onActive R active).Adj u x) →
          (∀ v ∈ Y, (SteinerInheritancePruning.onActive R active).Adj v y) →
          SparsePairs.Regular (SteinerInheritancePruning.onActive R active) eta p X Y ∧
            d ≤ SparsePairs.density (SteinerInheritancePruning.onActive R active) X Y := by
  obtain ⟨detect,small⟩ := red_cut_inputs R D host cells apart r q m gamma eps eta p d
    good large regular density
  exact SteinerInheritancePruning.inherit_after_covers R D host cells apart
    (fun i j => badCut R (cells i) (cells j) q eta p) m q q0 eta p d detect small

end SteinerInheritedRedCuts
