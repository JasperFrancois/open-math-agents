import notes.Erdos559.SteinerLayeringTree
import notes.Erdos559.SteinerCubeTransfer

/-!
# From a bounded layering partition to a bounded tree blow-up

All original adjacencies stay within one breadth-first part or go to its
parent. Edges of the quotient tree each have an actual edge witness.
This lets the number of vertices per part bound the quotient degree.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerLayeringTree

variable {V A : Type*}

theorem dist_levels (G : SimpleGraph V) (connected : G.Connected) (r : V) :
    Levels G (G.dist r) r := by
  have near ⦃v w : V⦄ (e : G.Adj v w) : G.dist r v ≤ G.dist r w+1 ∧
      G.dist r w ≤ G.dist r v+1 := by
    rcases e.diff_dist_adj (u := r) with h | h | h <;> omega
  refine ⟨G.dist_self, fun v h => (connected.dist_eq_zero_iff.mp h).symm, near, ?_⟩
  intro v ne
  obtain ⟨p,hp⟩ := connected.exists_walk_length_eq_dist v r
  cases p with
  | nil => exact (ne rfl).elim
  | @cons _ w _ edge walk =>
    have l : G.dist r w ≤ walk.length := (G.dist_comm).trans_le (SimpleGraph.dist_le walk)
    have whole : walk.length + 1 = G.dist v r := hp
    have eq : G.dist r v = G.dist v r := G.dist_comm
    exact ⟨w,edge,by have lower := (near edge).1; omega⟩

/-- Edges map to either one common part or an edge of the quotient tree,
and every quotient edge comes from an original edge. -/
theorem quotient_tree [Fintype V] (G : SimpleGraph V) (h : V → ℕ) (root : V)
    (levels : Levels G h root) :
    ∃ T : SimpleGraph (Node G h), T.IsTree ∧
      (∀ ⦃u v⦄, G.Adj u v → index G h u = index G h v ∨ T.Adj (index G h u) (index G h v)) ∧
      ∀ ⦃a b⦄, T.Adj a b → ∃ u v, G.Adj u v ∧ index G h u = a ∧ index G h v = b := by
  obtain ⟨parent, rootEq, lower, down, witness⟩ := parents G h root levels
  let T := SteinerParentGraph.graph parent
  have tree : T.IsTree :=
    SteinerParentGraph.isTree parent (index G h root) rank rootEq (fun a ne => by
      have l := lower a ne
      omega)
  refine ⟨T,tree,?_ ,?_⟩
  · intro u v edge
    by_cases same : h u = h v
    · exact Or.inl (index_eq_iff.mpr ⟨same,reachAt.edge edge le_rfl same.le⟩)
    · have diff : index G h u ≠ index G h v := fun eq => same (congrArg rank eq)
      obtain ⟨uv, vu⟩ := levels.nearby edge
      by_cases up : h v < h u
      · exact Or.inr ⟨diff,Or.inl (down edge (by omega))⟩
      · exact Or.inr ⟨diff,Or.inr (down edge.symm (by omega))⟩
  · intro a b edge
    obtain ⟨ne, ab | ba⟩ := edge
    · have ar : a ≠ index G h root := by
        intro aroot
        exact ne (by rw [←ab, aroot, rootEq])
      obtain ⟨u,v,e,ua,vp⟩ := witness a ar
      exact ⟨u,v,e,ua,vp.trans ab⟩
    · have br : b ≠ index G h root := by
        intro broot
        exact ne (by rw [←ba, broot, rootEq])
      obtain ⟨u,v,e,ub,vp⟩ := witness b br
      exact ⟨v,u,e.symm,vp.trans ba,ub⟩

noncomputable def bag [Fintype V] (part : V → A) (a : A) : Finset V :=
  Finset.univ.filter fun v => part v = a

theorem mem_bag [Fintype V] {part : V → A} {a : A} {v : V} :
    v ∈ bag part a ↔ part v = a := by simp [bag]

theorem quotient_degree [Fintype V] [Fintype A] (G : SimpleGraph V) (T : SimpleGraph A)
    (part : V → A) {D C : ℕ} (degree : ∀ v, G.degree v ≤ D)
    (sizes : ∀ a, (bag part a).card ≤ C)
    (witness : ∀ ⦃a b⦄, T.Adj a b → ∃ u v, G.Adj u v ∧ part u = a ∧ part v = b) :
    ∀ a, T.degree a ≤ D*C := by
  intro a
  let touched := (bag part a).biUnion fun u => (G.neighborFinset u).image part
  have cover : T.neighborFinset a ⊆ touched := by
    intro b hb
    obtain ⟨u,v,e,ua,vb⟩ := witness ((T.mem_neighborFinset a b).mp hb)
    exact Finset.mem_biUnion.mpr ⟨u,mem_bag.mpr ua,
      Finset.mem_image.mpr ⟨v,(G.mem_neighborFinset u v).mpr e,vb⟩⟩
  calc
    T.degree a ≤ touched.card := Finset.card_le_card cover
    _ ≤ ∑ u ∈ bag part a, ((G.neighborFinset u).image part).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ bag part a,D :=
      Finset.sum_le_sum fun u _ => Finset.card_image_le.trans (degree u)
    _ = D*(bag part a).card := by simp [Nat.mul_comm]
    _ ≤ D*C := Nat.mul_le_mul_left _ (sizes a)

/-- Distinct slots in each part give an actual copy in the clique blow-up. -/
theorem contained_of_parts [Fintype V] (G : SimpleGraph V) (T : SimpleGraph A)
    (part : V → A) (C : ℕ) (sizes : ∀ a, (bag part a).card ≤ C)
    (compatible : ∀ ⦃u v⦄, G.Adj u v → part u = part v ∨ T.Adj (part u) (part v)) :
    G.IsContained (SteinerCubeTransfer.cliqueBlowup T (Fin C)) := by
  let slot (a : A) : ↥(bag part a) ↪ Fin C :=
    (Fintype.equivFin ↥(bag part a)).toEmbedding.trans (Fin.castLEEmb
      (by rw [Fintype.card_coe]; exact sizes a))
  let vToBag (v : V) : (Σ a, ↥(bag part a)) := ⟨part v,⟨v,mem_bag.mpr rfl⟩⟩
  let embedBag (x : Σ a, ↥(bag part a)) : A × Fin C := (x.1,slot x.1 x.2)
  have injectiveBag : Function.Injective embedBag := by
    rintro ⟨a,u⟩ ⟨b,v⟩ eq
    have ab : a = b := congrArg Prod.fst eq
    subst b
    congr 1
    exact (slot a).injective (congrArg Prod.snd eq)
  have injectivePart : Function.Injective vToBag :=
    fun _ _ e => congrArg (fun x : Σ a, ↥(bag part a) => x.2.val) e
  have inj := injectiveBag.comp injectivePart
  let f : G →g SteinerCubeTransfer.cliqueBlowup T (Fin C) :=
    ⟨embedBag ∘ vToBag, ?_⟩
  · exact ⟨f.toCopy inj⟩
  · intro u v e
    rcases compatible e with same | edge
    · refine Or.inl ⟨same,?_⟩
      intro slots
      exact (G.ne_of_adj e) (inj (Prod.ext same slots))
    · exact Or.inr edge

/-- A bound on the breadth-first parts produces the tree, its order and
degree bounds, and the required graph embedding together. -/
theorem connected_blowup [Fintype V] (G : SimpleGraph V) (connected : G.Connected)
    (root : V) (D C : ℕ) (degree : ∀ v, G.degree v ≤ D)
    (sizes : ∀ a : Node G (G.dist root), (bag (index G (G.dist root)) a).card ≤ C) :
    ∃ T : SimpleGraph (Node G (G.dist root)), T.IsTree ∧
      Fintype.card (Node G (G.dist root)) ≤ Fintype.card V ∧
      (∀ a, T.degree a ≤ D*C) ∧ G.IsContained (SteinerCubeTransfer.cliqueBlowup T (Fin C)) := by
  let part := index G (G.dist root)
  obtain ⟨T,tree,compatible,witness⟩ := quotient_tree G (G.dist root) root (dist_levels G connected root)
  have count : Fintype.card (Node G (G.dist root)) ≤ Fintype.card V := by
    rw [Fintype.card_coe]
    calc
      _ ≤ (Finset.univ : Finset V).card := Finset.card_image_le
      _ = _ := Finset.card_univ
  exact ⟨T,tree,count,quotient_degree G T part degree sizes witness,
    contained_of_parts G T part C sizes compatible⟩

end SteinerLayeringTree
