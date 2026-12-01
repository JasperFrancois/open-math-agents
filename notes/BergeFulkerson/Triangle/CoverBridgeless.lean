import FormalConjectures.Wikipedia.BergeFulkersonConjecture

/-!
# Exact perfect-matching covers exclude bridges

If one perfect matching contains an edge and another omits it, their symmetric
difference contains a cycle through that edge. The cycle supplies a path
between the endpoints after the edge is removed. Thus a cover in which every
edge occurs strictly between zero and all of the matchings is bridgeless,
including a Berge–Fulkerson double cover by six perfect matchings.
-/

open SimpleGraph
open scoped symmDiff

namespace CoverBridgeless
variable {V : Type*} [Finite V]

theorem not_bridge_of_disagreement (G : SimpleGraph V) (M N : G.Subgraph)
    (pm : M.IsPerfectMatching) (pn : N.IsPerfectMatching)
    (e : Sym2 V) (yes : e ∈ M.edgeSet) (no : e ∉ N.edgeSet) : ¬ G.IsBridge e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    let F := M.spanningCoe ∆ N.spanningCoe
    have cycles : F.IsCycles := pm.symmDiff_isCycles pn
    have edge : F.Adj x y := by
      change (M.spanningCoe ∆ N.spanningCoe).Adj x y
      rw [symmDiff_def]
      exact Or.inl ⟨yes,no⟩
    have sub : F ≤ G := (show F ≤ M.spanningCoe ⊔ N.spanningCoe from symmDiff_le_sup).trans
      (sup_le M.spanningCoe_le N.spanningCoe_le)
    intro bridge
    exact (SimpleGraph.isBridge_iff.mp bridge)
      ((cycles.reachable_deleteEdges edge).mono (SimpleGraph.deleteEdges_mono sub))

/-- The matchings that cover and avoid an edge may depend on the edge. -/
theorem of_split_cover {I : Type*} (G : SimpleGraph V) (M : I → G.Subgraph)
    (perfect : ∀ i, (M i).IsPerfectMatching)
    (both : ∀ e ∈ G.edgeSet, (∃ i, e ∈ (M i).edgeSet) ∧ (∃ j, e ∉ (M j).edgeSet)) :
    G.IsBridgeless := by
  intro e he
  obtain ⟨⟨i,hi⟩,j,hj⟩ := both e he
  exact not_bridge_of_disagreement G (M i) (M j) (perfect i) (perfect j) e hi hj

theorem of_exact_cover (G : SimpleGraph V) {k r : ℕ} (M : Fin k → G.Subgraph)
    (positive : 0 < r) (proper : r < k)
    (cover : BergeFulkersonConjecture.IsPerfectMatchingCover G k r M) : G.IsBridgeless := by
  classical
  refine of_split_cover G M cover.1 ?_
  intro e he
  have count := cover.2 e he
  have nonempty := Finset.card_pos.mp (positive.trans_eq count.symm)
  obtain ⟨i,hi⟩ := nonempty
  refine ⟨⟨i,(Finset.mem_filter.mp hi).2⟩,?_⟩
  by_contra! all
  have full : (Finset.univ.filter fun i => e ∈ (M i).edgeSet) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ => all i
  rw [full,Finset.card_univ,Fintype.card_fin] at count
  omega

theorem six_two (G : SimpleGraph V) (M : Fin 6 → G.Subgraph)
    (cover : BergeFulkersonConjecture.IsPerfectMatchingCover G 6 2 M) :
    G.IsBridgeless := of_exact_cover G M (by decide) (by decide) cover

end CoverBridgeless
