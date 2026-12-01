import notes.Erdos559.SteinerCommonMatches
import notes.Erdos559.SteinerCubeTransfer

/-!
# Common matchings and the cube embedding in the red case of Theorem 6.3

The hypothesis 'treeCopy' abstracts the preceding expansion theorem:
every sufficiently large subset of the base class contains the target.
The result gives the copy in the cube and in the multipartite reduced graph
simultaneously. The final conversion of reduced red edges to a monochromatic
copy in the original host requires the dense-pair argument.
-/

open SimpleGraph Finset
open scoped Classical

namespace SteinerMultipartiteCube

theorem contains {A V : Type*} (G : SimpleGraph V) (T : SimpleGraph A)
    (U : Finset V) (k s : ℕ) (W : (Bool × Fin k) → Finset V)
    (big : 2^(2*k)*s ≤ U.card)
    (part : V → Bool × Fin k) (located : ∀ j ⦃x⦄, x ∈ W j → part x=j)
    (parts : ∀ j, U.card ≤ (W j).card)
    (joint : ∀ j, ∀ X ⊆ U, ∀ Y ⊆ W j, s ≤ X.card → s ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (χ : A → Bool) (different : ∀ ⦃x y⦄, T.Adj x y → χ x ≠ χ y)
    (treeCopy : ∀ S : Finset V, S ⊆ U → U.card ≤ 2^(2*k)*S.card →
      T.IsContained (G.induce (S : Set V))) :
    (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained
      (CubeBlowup.cube G ⊓ SteinerCubeTransfer.differentParts part) := by
  let e : (Bool × Fin k) ≃ Fin (2*k) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])
  obtain ⟨S,sub,large,each⟩ := SteinerCommonMatches.simultaneous G.Adj U s
    (fun j => W (e.symm j)) big (fun j => parts (e.symm j))
    (fun j => joint (e.symm j))
  obtain ⟨inside⟩ := treeCopy S sub large
  let emb : A ↪ ↥S := ⟨inside,inside.injective⟩
  let base : T →g G := (SimpleGraph.Embedding.induce (S : Set V)).toHom.comp inside.toHom
  have indexed (j : Bool × Fin k) :
      ∃ f : ↥S ↪ V, ∀ x : ↥S, f x ∈ W j ∧ G.Adj x.val (f x) := by
    simpa only [e.symm_apply_apply] using each (e j)
  choose maps good using indexed
  exact ⟨SteinerCubeTransfer.embed G T base k χ different
    (fun j => emb.trans (maps j)) (fun j x => (good j (emb x)).2)
    part (fun j x => located j (good j (emb x)).1)⟩

end SteinerMultipartiteCube
