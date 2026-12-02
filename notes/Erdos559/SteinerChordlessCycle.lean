import notes.Erdos559.SteinerChordlessSeparator
import notes.Erdos559.SteinerCycleDecomposition
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Chordless walks and induced cycle graphs

The finite decomposition uses an induced graph isomorphism to a cycle
graph. The layering argument uses chordless walks. This connects the
two forms of the chordality assumption.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerChordlessSeparator

variable {V W : Type*}

theorem iso_of_copy [Fintype V] [Fintype W] {H : SimpleGraph V} {G : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : H.Copy G) (vertices : Fintype.card V = Fintype.card W)
    (edges : G.edgeFinset.card ≤ H.edgeFinset.card) : Nonempty (H ≃g G) := by
  let transported := H.edgeFinset.image (Sym2.map f)
  have incl : transported ⊆ G.edgeFinset := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    induction e using Sym2.ind with
    | h a b =>
      exact G.mem_edgeFinset.mpr (f.toHom.map_adj (H.mem_edgeFinset.mp he))
  have card : transported.card = H.edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective f.injective)
  have same : transported = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le incl (edges.trans_eq card.symm)
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective,vertices⟩
  refine ⟨⟨Equiv.ofBijective f bij, ?_⟩⟩
  intro u v
  change G.Adj (f u) (f v) ↔ H.Adj u v
  refine ⟨?_,fun e => f.toHom.map_adj e⟩
  intro e
  have inside : s(f u,f v) ∈ transported := same.symm ▸ G.mem_edgeFinset.mpr e
  obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp inside
  have sameEdge : x = s(u,v) := Sym2.map.injective f.injective eq
  exact H.mem_edgeFinset.mp (sameEdge ▸ hx)

theorem cycle_edges (n : ℕ) (large : 3 ≤ n) : (cycleGraph n).edgeFinset.card = n := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j+3 := ⟨n-3, by omega⟩
  have count := (cycleGraph (j+3)).sum_degrees_eq_twice_card_edges
  have each : (∑ i : Fin (j+3), (cycleGraph (j+3)).degree i) = (j+3) * 2 := by
    simp [cycleGraph_degree_three_le]
  omega

theorem support_card {G : SimpleGraph V} {u : V} (p : G.Walk u u) (cycle : p.IsCycle) :
    p.support.toFinset.card = p.length := by
  have same : p.support.toFinset = p.support.tail.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    refine ⟨?_,fun h => List.mem_of_mem_tail h⟩
    intro hx
    rcases List.mem_cons.mp (p.cons_tail_support.symm ▸ hx) with eq | inside
    · exact eq.symm ▸ Walk.end_mem_tail_support cycle.not_nil
    · exact inside
  rw [same, List.toFinset_card_of_nodup cycle.support_nodup, List.length_tail, p.length_support]
  omega

theorem induced_of_walk [Fintype V] {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (cycle : p.IsCycle) (chordless : p.IsChordless) :
    Nonempty ((G.induce (p.support.toFinset : Set V)) ≃g cycleGraph p.length) := by
  let S := p.support.toFinset
  let H := G.induce (S : Set V)
  have stays : ∀ x ∈ p.support, x ∈ (S : Set V) := fun _ h => List.mem_toFinset.mpr h
  let q := p.induce (S : Set V) stays
  let drop : H ↪g G := SimpleGraph.Embedding.induce (S : Set V)
  have mapped : q.map drop.toHom = p := Walk.map_induce p stays
  have qCycle : q.IsCycle :=
    (Walk.isCycle_map_iff_of_injective drop.injective).mp (mapped.symm ▸ cycle)
  have length : q.length = p.length :=
    (Walk.length_map drop.toHom q).symm.trans (congrArg (fun w : G.Walk u u => w.length) mapped)
  obtain ⟨copy⟩ := (cycleGraph_isContained_iff cycle.three_le_length).mpr ⟨_,q,qCycle,length⟩
  have vertexCount : Fintype.card (Fin p.length) = Fintype.card ↥S := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact (support_card p cycle).symm
  let edges := H.edgeFinset.image (Sym2.map (Subtype.val : ↥S → V))
  have full : edges ⊆ p.edges.toFinset := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    induction a using Sym2.ind with
    | h a b =>
      exact List.mem_toFinset.mpr (chordless.mem_edges
        (List.mem_toFinset.mp a.property) (List.mem_toFinset.mp b.property) (H.mem_edgeFinset.mp ha))
  have edgeCount : H.edgeFinset.card ≤ (cycleGraph p.length).edgeFinset.card := by
    rw [cycle_edges _ cycle.three_le_length]
    calc
      _ = edges.card := (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
      _ ≤ p.edges.toFinset.card := Finset.card_le_card full
      _ ≤ p.edges.length := List.toFinset_card_le _
      _ = _ := p.length_edges
  obtain ⟨iso⟩ := iso_of_copy copy vertexCount edgeCount
  exact ⟨iso.symm⟩

theorem chordality_of_no_long [Fintype V] (G : SimpleGraph V) (minimum : ℕ)
    (none : ∀ S : Finset V, ¬ SteinerCycleDecomposition.LongCycle G minimum S) :
    ChordalityBound G (minimum-1) := by
  intro u p cycle chordless
  by_contra! long
  have three := cycle.three_le_length
  exact none p.support.toFinset ⟨p.length,by omega,three,induced_of_walk p cycle chordless⟩

end SteinerChordlessSeparator
