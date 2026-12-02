import notes.Erdos559.SteinerTruncationTree
import contributions.Erdos559.TreeRamseyDichotomy

/-!
# The blue tree blow-up or red multipartite alternative

This combines the truncation and its blue lift with Brennan McEachran's
checked proof of the tree-versus-multipartite dichotomy in Appendix A.4.
It proves the intermediate alternative used in Theorems 6.3 and 6.6 of
Draganić–Petrova, https://arxiv.org/abs/2207.05048.

The auxiliary graph links two classes exactly when they contain a large
blue biclique. Its missing edges are the red edges in the reduced graph.
-/

open SimpleGraph Finset
open scoped Classical

namespace SteinerBlueOrMultipartite
open SteinerBlueTruncation

theorem dichotomy {A : Type} {V I : Type*} [Fintype A]
    (T : SimpleGraph A) (tree : T.IsTree) (r : A)
    (B : SimpleGraph V) (W : I → Finset V) (U : Finset I)
    (apart : Pairwise (fun i j => Disjoint (W i) (W j)))
    (clique : ∀ i ⦃u v⦄, u∈W i → v∈W i → u ≠ v → B.Adj u v)
    (k D n q : ℕ) (hD : 0 < D) (hn : 0 < n) (hq : 0 < q)
    (degree : ∀ a, T.degree a ≤ D) (order : Fintype.card A ≤ n)
    (room : ∀ i, (D+D^2)*k ≤ (W i).card)
    (many : 20*n*D^2*q ≤ U.card) :
    (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained B ∨
      ∃ P : Fin q → Finset I, (∀ i, P i ⊆ U ∧ U.card ≤ 5*D^2*q*(P i).card) ∧
        ∀ i j, i ≠ j → Disjoint (P i) (P j) ∧
          ∀ a∈P i, ∀ b∈P j, ¬ (auxiliary B W ((D+D^2)*k)).Adj a b := by
  let data := SteinerTreeRoot.ofTree T tree r
  let H := truncation r data.parent data.odd
  let G := auxiliary B W ((D+D^2)*k)
  rcases TreeRamseyDichotomy.dichotomy G U n (D^2) q (by positivity) hq hn many with blue | red
  · have sizeH : Fintype.card (Kept r data.odd) ≤ n :=
      (SteinerTruncationTree.order_le data).trans order
    obtain ⟨f,_,edge⟩ := blue (Kept r data.odd) H sizeH
      (SteinerTruncationTree.isTree data) (SteinerTruncationTree.degree_le data hD degree)
    let hom : H →g G := ⟨f,fun {a b} h => edge a b h⟩
    exact Or.inl (SteinerBlueTree.contains T tree r B W apart clique k D hD degree room
      ⟨hom.toCopy f.injective⟩)
  · exact Or.inr red

end SteinerBlueOrMultipartite
