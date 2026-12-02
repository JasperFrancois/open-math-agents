import notes.Erdos559.SteinerHostColourAssembly

/-!
# The deficient colour in a large region

Failure of universality supplies a particular rooted tree. Its missing
colour is restricted to the region for the densifier argument. The
complement in the whole host agrees with the genuine opposite colour
on every cut inside the region.
-/

open Finset SimpleGraph
open SteinerUniversalColourCases SteinerHostColourAssembly
open scoped Classical

namespace SteinerDeficientColourRegion

variable {V : Type*}

/-- Pick a rooted bounded-degree tree whose clique blow-up is missing
from the deficient colour. -/
theorem witness_tree (B : SimpleGraph V) (m D k : ℕ)
    (missing : ¬SteinerMonochromaticTree.Universal B m D k) :
    ∃ (A : Type) (_ : Fintype A) (T : SimpleGraph A) (_ : A),
      T.IsTree ∧ Fintype.card A ≤ m ∧ (∀ x, T.degree x ≤ D) ∧
        ¬ (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained B := by
  by_contra absent
  apply missing
  intro A finite T tree order degree
  by_contra failed
  let root : A := tree.connected.nonempty.some
  exact absent ⟨A,finite,T,root,tree,order,degree,failed⟩

/-- All host edges belong to the restricted deficient colour or to its
complement in the host, including edges outside the region. -/
theorem covered (H red : SimpleGraph V) (region : Finset V) (colour : Bool)
    {x y : V} (edge : H.Adj x y) :
    (H \ colourGraph H red region colour).Adj x y ∨
      (colourGraph H red region colour).Adj x y := by
  by_cases deficient : (colourGraph H red region colour).Adj x y
  · exact Or.inr deficient
  · exact Or.inl ⟨edge,deficient⟩

/-- Inside the region the complemented graph has exactly the genuine
opposite-colour edges. -/
theorem complement_adj (H red : SimpleGraph V) (sub : red ≤ H)
    (region : Finset V) (colour : Bool) {x y : V} (hx : x ∈ region) (hy : y ∈ region) :
    (H \ colourGraph H red region colour).Adj x y ↔
      (colourHost H red (!colour)).Adj x y := by
  cases colour with
  | false =>
    change H.Adj x y ∧
        ¬ ((x ∈ region ∧ y ∈ region ∧ H.Adj x y) ∧ ¬red.Adj x y) ↔ red.Adj x y
    constructor
    · rintro ⟨edge,no⟩
      by_contra absent
      exact no ⟨⟨hx,hy,edge⟩,absent⟩
    · intro edge
      exact ⟨sub edge,fun contrary => contrary.2 edge⟩
  | true =>
    change H.Adj x y ∧
        ¬ ((x ∈ region ∧ y ∈ region ∧ H.Adj x y) ∧ red.Adj x y) ↔
      H.Adj x y ∧ ¬red.Adj x y
    constructor
    · rintro ⟨edge,no⟩
      exact ⟨edge,fun contrary => no ⟨⟨hx,hy,edge⟩,contrary⟩⟩
    · rintro ⟨edge,no⟩
      exact ⟨edge,fun contrary => no contrary.2⟩

/-- Transfer the regularity and density of an extracted cut back to the
true opposite colour, with or without a further host-edge restriction. -/
theorem cut_quality (H red layer : SimpleGraph V) (sub : red ≤ H)
    (region X Y : Finset V) (colour : Bool) (xRegion : X ⊆ region) (yRegion : Y ⊆ region)
    (ε p d : ℝ) :
    (SparsePairs.Regular ((H \ colourGraph H red region colour) ⊓ layer) ε p X Y ∧
      d ≤ SparsePairs.density ((H \ colourGraph H red region colour) ⊓ layer) X Y) ↔
    (SparsePairs.Regular (colourHost H red (!colour) ⊓ layer) ε p X Y ∧
      d ≤ SparsePairs.density (colourHost H red (!colour) ⊓ layer) X Y) := by
  apply SteinerInheritancePruning.quality_congr_on
  intro x hx y hy
  exact and_congr (complement_adj H red sub region colour (xRegion hx) (yRegion hy)) Iff.rfl

end SteinerDeficientColourRegion

