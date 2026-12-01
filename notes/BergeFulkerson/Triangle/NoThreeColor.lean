import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.EquivFin

/-!
# Colour classes of a proper line-graph colouring

For ordinary matching subgraphs, retain just the vertices that meet an edge
of the given colour. Then the colour classes form a matching cover on any
simple graph. When the graph is finite and cubic and there are three colours,
each vertex meets all three colours, so the cover is perfect.

The incident-edge argument is also used in the accepted class-1 Berge proof,
`proofs/BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.berge.R1.H1.lean`
in lefttosolve2/open-math-agents (Git blob 9f27e0c2c95916721b3263ea779fe611eddb1e8b).
-/

open SimpleGraph

namespace BergeNoThreeColor

variable {V κ : Type*}

def HasColour (G : SimpleGraph V) (c : G.lineGraph.Coloring κ) (i : κ) (x y : V) : Prop :=
  ∃ h : G.Adj x y, c ⟨s(x,y),h⟩ = i

def colourClass (G : SimpleGraph V) (c : G.lineGraph.Coloring κ) (i : κ) : G.Subgraph where
  verts := {x | ∃ y, HasColour G c i x y}
  Adj := HasColour G c i
  adj_sub := fun h => h.1
  edge_vert := fun {x y} h => ⟨y,h⟩
  symm := ⟨by
    rintro x y ⟨h,col⟩
    refine ⟨h.symm,?_⟩
    have swap : (⟨s(y,x),h.symm⟩ : G.edgeSet) = ⟨s(x,y),h⟩ := Subtype.ext Sym2.eq_swap
    rwa [swap]⟩

theorem incident_unique (G : SimpleGraph V) (c : G.lineGraph.Coloring κ) {x y z : V}
    (hy : G.Adj x y) (hz : G.Adj x z)
    (same : c ⟨s(x,y),hy⟩ = c ⟨s(x,z),hz⟩) : y = z := by
  by_contra ne
  have edges : (⟨s(x,y),hy⟩ : G.edgeSet) ≠ ⟨s(x,z),hz⟩ := by
    intro eq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val eq) with ⟨_,yz⟩ | ⟨xz,_⟩
    · exact ne yz
    · exact hz.ne xz
  apply c.valid _ same
  exact SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨edges,x,by simp,by simp⟩

theorem colourClass_matching (G : SimpleGraph V) (c : G.lineGraph.Coloring κ) (i : κ) :
    (colourClass G c i).IsMatching := by
  rintro x ⟨y,hy⟩
  refine ⟨y,hy,?_⟩
  rintro z ⟨hz,zcol⟩
  obtain ⟨h,ycol⟩ := hy
  exact incident_unique G c hz h (zcol.trans ycol.symm)

theorem colourClasses_cover (G : SimpleGraph V) (c : G.lineGraph.Coloring κ) :
    ∀ e ∈ G.edgeSet, ∃ i, e ∈ (colourClass G c i).edgeSet := by
  intro e he
  refine ⟨c ⟨e,he⟩,?_⟩
  induction e using Sym2.inductionOn with
  | _ x y => exact ⟨he,rfl⟩

/-- No finiteness, decidability or degree bound is needed for an ordinary cover. -/
theorem ordinary_cover_of_colorable (G : SimpleGraph V) {k : ℕ} (h : G.lineGraph.Colorable k) :
    ∃ M : Fin k → G.Subgraph, (∀ i, (M i).IsMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet := by
  obtain ⟨c⟩ := h
  exact ⟨colourClass G c, colourClass_matching G c, colourClasses_cover G c⟩

theorem not_colorable_of_no_three_cover (G : SimpleGraph V)
    (no : ¬ ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet) : ¬ G.lineGraph.Colorable 3 :=
  fun col => no (ordinary_cover_of_colorable G col)

/-- Every colour in a proper three-colouring appears at every cubic vertex. -/
theorem perfect_cover_of_cubic_colorable [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cubic : ∀ x, G.degree x = 3) (col : G.lineGraph.Colorable 3) :
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet := by
  obtain ⟨c⟩ := col
  refine ⟨colourClass G c,?_,colourClasses_cover G c⟩
  intro i
  refine ⟨colourClass_matching G c i,?_⟩
  intro x
  let f (y : G.neighborFinset x) : Fin 3 := c ⟨s(x,y.val),(G.mem_neighborFinset x y.val).mp y.prop⟩
  have inj : Function.Injective f :=
    fun a b eq => Subtype.ext (incident_unique G c ((G.mem_neighborFinset x a.val).mp a.prop)
      ((G.mem_neighborFinset x b.val).mp b.prop) eq)
  have card : Fintype.card (G.neighborFinset x) = Fintype.card (Fin 3) := by
    rw [Fintype.card_coe,G.card_neighborFinset_eq_degree,cubic,Fintype.card_fin]
  obtain ⟨y,hy⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩).2 i
  exact ⟨y.val,(G.mem_neighborFinset x y.val).mp y.prop,hy⟩

end BergeNoThreeColor
