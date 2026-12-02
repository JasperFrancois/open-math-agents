import notes.Erdos559.SteinerTreeRoot
import notes.Erdos559.SteinerBlueTruncation

/-!
# Blue lift for rooted Mathlib trees

The original tree determines the orientation and the truncation by distance
from its root. A blue auxiliary copy of this truncation lifts to a blue
copy of the clique blow-up of the original tree.
-/

open SimpleGraph Finset
open scoped Classical

namespace SteinerBlueTree
variable {A I V : Type*}

theorem contains [Fintype A] (T : SimpleGraph A) (tree : T.IsTree) (r : A)
    (B : SimpleGraph V) (W : I → Finset V)
    (apart : Pairwise (fun i j => Disjoint (W i) (W j)))
    (clique : ∀ i ⦃u v⦄, u∈W i → v∈W i → u ≠ v → B.Adj u v)
    (k D : ℕ) (hD : 0 < D) (degree : ∀ a, T.degree a ≤ D)
    (room : ∀ i, (D+D^2)*k ≤ (W i).card)
    (reduced : let data := SteinerTreeRoot.ofTree T tree r
      (SteinerBlueTruncation.truncation r data.parent data.odd).IsContained
        (SteinerBlueTruncation.auxiliary B W ((D+D^2)*k))) :
    (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained B := by
  let data := SteinerTreeRoot.ofTree T tree r
  exact SteinerBlueTruncation.contains T B W r data.parent data.odd data.rank data.rootFixed
    data.rootEven data.alternates data.decreases data.parentEdge data.edges apart clique k D hD
    degree room reduced

end SteinerBlueTree
