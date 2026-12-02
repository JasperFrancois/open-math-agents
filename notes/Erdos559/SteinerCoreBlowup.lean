import notes.Erdos559.SteinerComponentJoin
import notes.Erdos559.SteinerChordlessCycle

/-!
# Tree blow-ups for cores without long induced cycles

The layering construction, the separator bound, and the tree join give
a direct form of the core embedding in Lemma 4.4. The constants here
depend only on degree and chordality. Connected components and empty
cores are included.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerLayeringTree

universe u

variable {F : Type u}

theorem induce_degree_le [Fintype F] (G : SimpleGraph F) (A : Set F) [Fintype A] (x : A) :
    (G.induce A).degree x ≤ G.degree x.val := by
  let forget : A ↪ F := Function.Embedding.subtype _
  have sub : ((G.induce A).neighborFinset x).map forget ⊆ G.neighborFinset x.val := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    have e := ((G.induce A).mem_neighborFinset x z).mp hz
    exact (G.mem_neighborFinset x.val z.val).mpr e
  have count := Finset.card_le_card sub
  rw [Finset.card_map] at count
  exact count

theorem induce_chordality (G : SimpleGraph F) (A : Set F) {L : ℕ}
    (bound : SteinerChordlessSeparator.ChordalityBound G L) :
    SteinerChordlessSeparator.ChordalityBound (G.induce A) L := by
  intro x p cycle noChord
  let f : G.induce A ↪g G := SimpleGraph.Embedding.induce A
  have proof := bound x.val (p.map f.toHom)
    ((Walk.isCycle_map_iff_of_injective f.injective).mpr cycle)
    (SteinerChordlessSeparator.chordless_in_induce p noChord)
  exact (Walk.length_map f.toHom p).symm.le.trans proof

set_option maxHeartbeats 850000 in
theorem pieces_blowup [Fintype F] (G : SimpleGraph F) {n : ℕ} (tag : F → Fin (n+1))
    (tagged : ∀ ⦃u v⦄, G.Adj u v → tag u = tag v)
    (connected : ∀ i, (G.induce {v | tag v=i}).Connected)
    (D L : ℕ) (hD : 0 < D) (hL : 2 ≤ L)
    (degree : ∀ v, G.degree v ≤ D)
    (chordality : SteinerChordlessSeparator.ChordalityBound G L) :
    let C := (L/2+2)*D^(L/2+1)
    ∃ (A : Type u) (_ : Fintype A) (T : SimpleGraph A), T.IsTree ∧
      Fintype.card A ≤ Fintype.card F ∧ (∀ a, T.degree a ≤ D*C+2) ∧
        G.IsContained (SteinerCubeTransfer.cliqueBlowup T (Fin C)) := by
  let C := (L/2+2)*D^(L/2+1)
  let piece (i : Fin (n+1)) := {v : F // tag v = i}
  let graph (i : Fin (n+1)) := G.induce {v | tag v=i}
  let root (i : Fin (n+1)) : piece i := (connected i).nonempty.some
  let W (i : Fin (n+1)) := Node (graph i) ((graph i).dist (root i))
  have each (i : Fin (n+1)) :
      ∃ T : SimpleGraph (W i), T.IsTree ∧ Fintype.card (W i) ≤ Fintype.card (piece i) ∧
        (∀ a, T.degree a ≤ D*C) ∧ (graph i).IsContained (SteinerCubeTransfer.cliqueBlowup T (Fin C)) :=
    connected_of_chordality (graph i) (connected i) (root i) D L hD hL
      (fun x => (induce_degree_le G {v | tag v=i} x).trans (degree x.val))
      (induce_chordality G {v | tag v=i} chordality)
  choose T tree count maxDeg copies using each
  obtain ⟨U, ht, deg, embed⟩ := SteinerTreeJoin.join_copies G tag tagged T tree (D*C) C maxDeg copies
  have size : Fintype.card (Σ i,W i) ≤ Fintype.card F := calc
    _ = ∑ i, Fintype.card (W i) := Fintype.card_sigma
    _ ≤ ∑ i, Fintype.card (piece i) := Finset.sum_le_sum fun i _ => count i
    _ = Fintype.card (Σ i,piece i) := Fintype.card_sigma.symm
    _ = _ := Fintype.card_congr (Equiv.sigmaFiberEquiv tag)
  exact ⟨Σ i,W i,inferInstance,U,ht,size,deg,embed⟩

set_option maxHeartbeats 850000 in
/-- Every finite graph of bounded degree with no long induced cycle
embeds into a bounded clique blow-up of a tree. -/
theorem of_no_long_cycles [Fintype F] (G : SimpleGraph F) (D minimum : ℕ)
    (hD : 0 < D) (minimumThree : 3 ≤ minimum) (degree : ∀ v, G.degree v ≤ D)
    (large : ∀ S : Finset F, ¬ SteinerCycleDecomposition.LongCycle G minimum S) :
    let L := minimum-1
    let C := (L/2+2)*D^(L/2+1)
    ∃ (A : Type u) (_ : Fintype A) (T : SimpleGraph A), T.IsTree ∧
      Fintype.card A ≤ max 1 (Fintype.card F) ∧ (∀ a, T.degree a ≤ D*C+2) ∧
        G.IsContained (SteinerCubeTransfer.cliqueBlowup T (Fin C)) := by
  classical
  let L := minimum-1
  let C := (L/2+2)*D^(L/2+1)
  by_cases empty : IsEmpty F
  · let A : Type u := ULift (Fin 1)
    let T : SimpleGraph A := SteinerParentGraph.graph id
    let r : A := ULift.up 0
    have tree : T.IsTree := SteinerParentGraph.isTree id r (fun _ => 0) rfl
      (fun v different => (different (Subsingleton.elim v r)).elim)
    have degreeT (x : A) : T.degree x ≤ D*C+2 := by
      have noNeighbors : T.neighborFinset x = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y h
        obtain ⟨ne, eq | eq⟩ := (T.mem_neighborFinset x y).mp h
        · exact ne eq
        · exact ne eq.symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree, noNeighbors]
      exact Nat.zero_le _
    let hom : G →g SteinerCubeTransfer.cliqueBlowup T (Fin C) :=
      ⟨fun v => (empty.false v).elim,fun {u _} _ => (empty.false u).elim⟩
    refine ⟨A,inferInstance,T,tree,?_,degreeT,⟨hom.toCopy (fun {u _} _ => (empty.false u).elim)⟩⟩
    simp
  · have inhabited : Nonempty F := not_isEmpty_iff.mp empty
    let _ := Fintype.ofFinite G.ConnectedComponent
    have pos : 0 < Fintype.card G.ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk inhabited.some⟩
    obtain ⟨n,number⟩ : ∃ n, Fintype.card G.ConnectedComponent = n+1 :=
      ⟨Fintype.card G.ConnectedComponent-1,by omega⟩
    let e : G.ConnectedComponent ≃ Fin (n+1) :=
      (Fintype.equivFin G.ConnectedComponent).trans (finCongr number)
    let tag (v : F) := e (G.connectedComponentMk v)
    have consistent : ∀ ⦃v w⦄, G.Adj v w → tag v = tag w :=
      fun {_ _} a => congrArg e (SimpleGraph.ConnectedComponent.sound a.reachable)
    have conn (i : Fin (n+1)) : (G.induce {v | tag v=i}).Connected := by
      have eq : {v | tag v=i} = (e.symm i).supp := by
        ext v
        change e (G.connectedComponentMk v) = i ↔ G.connectedComponentMk v = e.symm i
        exact e.eq_symm_apply.symm
      rw [eq]
      exact (e.symm i).connected_toSimpleGraph
    have hL : 2 ≤ L := by change 2 ≤ minimum-1; omega
    obtain ⟨A,inst,T,tree,order,deg,copy⟩ := pieces_blowup G tag consistent conn D L hD hL degree
      (SteinerChordlessSeparator.chordality_of_no_long G minimum large)
    exact ⟨A,inst,T,tree,order.trans (le_max_right ..),deg,copy⟩

end SteinerLayeringTree
