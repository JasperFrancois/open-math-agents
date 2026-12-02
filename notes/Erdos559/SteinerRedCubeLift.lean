import notes.Erdos559.SteinerDenseTransfer
import notes.Erdos559.SteinerBicliqueDensity
import notes.Erdos559.SteinerCubeTransfer

/-!
# Lifting a reduced red copy to a monochromatic copy in Theorem 6.3

For the supported reduced edges, absence of an s-by-s rectangle of
nonred pairs implies a small enough bound on missing red edges. The
disjoint clique fibers then admit an actual red copy by greedy selection.
The explicit size threshold is larger than the one in Lemma A.6, and only
depends on the fixed parameters (the maximum degree and the biclique size).
-/

open SimpleGraph Finset
open scoped Classical

namespace SteinerRedCubeLift

/-- Turn the red reduced graph copy into a copy in the actual red host. For
complete pairs in a two-coloured host, the nonred pairs are precisely blue. -/
theorem contains {A V Z I : Type*} [Fintype A] (T : SimpleGraph A)
    (G : SimpleGraph V) (part : V → I) (R : SimpleGraph Z) (W : V → Finset Z)
    (disj : Pairwise (fun i j => Disjoint (W i) (W j)))
    {D t s : ℕ} (hD : 0 < D) (hs : 0 < s) (ht : 0 < t)
    (degree : ∀ a, T.degree a ≤ D) (sizes : ∀ i, (W i).card = t)
    (leftRoom : 2*(2*(16*D^2))^2*s ≤ t)
    (rightRoom : (2*(2*(16*D^2))*s)*2^(2*(2*(16*D^2))*s) < t)
    (noBlue : ∀ ⦃i j⦄, (CubeBlowup.cube G).Adj i j → part i ≠ part j →
      SteinerBicliqueDensity.NoBlueBiclique R.Adj (W i) (W j) s)
    (reduced : T.IsContained (CubeBlowup.cube G ⊓ SteinerCubeTransfer.differentParts part)) :
    T.IsContained R := by
  obtain ⟨c⟩ := reduced
  obtain ⟨f, _⟩ := SteinerDenseTransfer.contains T R (fun a => W (c a))
    (fun _ _ h => disj (fun e => h (c.injective e))) hD ht degree
    (fun a => (sizes (c a)).ge) (by
      intro a b edge
      obtain ⟨cube,apart⟩ := c.toHom.map_adj edge
      have few := SteinerBicliqueDensity.few_missing_pairs R.Adj (W (c a)) (W (c b))
        (16*D^2) s (by positivity) hs
        (by rwa [sizes]) (by rwa [sizes]) (noBlue cube apart)
      simpa only [sizes,pow_two] using few)
  exact ⟨f⟩

end SteinerRedCubeLift
