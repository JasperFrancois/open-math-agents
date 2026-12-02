import notes.Erdos559.SteinerMultipartiteCube
import notes.Erdos559.SteinerRedCubeLift
import notes.Erdos559.SteinerBlueTruncation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Red embedding from the parts of the reduced graph

The starting class and the indexed satellite classes are already chosen.
On their common matchable vertices, a properly two-coloured tree copy
selects a clique blow-up inside the cube. Lack of blue bicliques between
distinct satellite classes implies that the copy lifts to the red host.
-/

open SimpleGraph Finset
open scoped Classical

namespace SteinerRedFromParts

private theorem blowupDegree {A : Type*} [Fintype A] (T : SimpleGraph A)
    (k D : ℕ) (degree : ∀ a, T.degree a ≤ D) (v : A × Fin k) :
    (SteinerCubeTransfer.cliqueBlowup T (Fin k)).degree v ≤ (D+1)*k := by
  let L := SteinerCubeTransfer.cliqueBlowup T (Fin k)
  have sub : L.neighborFinset v ⊆
      insert v.1 (T.neighborFinset v.1) ×ˢ (Finset.univ : Finset (Fin k)) := by
    intro w hw
    have adj := (L.mem_neighborFinset v w).mp hw
    refine Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩
    rcases adj with ⟨eq,_⟩ | edge
    · exact Finset.mem_insert.mpr (Or.inl eq.symm)
    · exact Finset.mem_insert_of_mem ((T.mem_neighborFinset _ _).mpr edge)
  have bound : (insert v.1 (T.neighborFinset v.1)).card ≤ D+1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (degree _) 1)
  exact (Finset.card_le_card sub).trans (by
    simpa only [Finset.card_product,Finset.card_univ,Fintype.card_fin] using
      Nat.mul_le_mul_right k bound)

theorem contains {A I V : Type*} [Fintype A] (T : SimpleGraph A) (G : SimpleGraph I)
    (R B : SimpleGraph V) (W : I → Finset V) (U : Finset I)
    (k D s b t : ℕ) (hk : 0<k) (hs : 0<b) (ht : 0<t)
    (P : (Bool × Fin k) → Finset I) (parts : Pairwise (fun i j => Disjoint (P i) (P j)))
    (classes : Pairwise (fun i j => Disjoint (W i) (W j)))
    (big : 2^(2*k)*s ≤ U.card) (sizes : ∀ i, U.card ≤ (P i).card)
    (joint : ∀ i, ∀ X ⊆ U, ∀ Y ⊆ P i, s ≤ X.card → s ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (χ : A → Bool) (different : ∀ ⦃x y⦄, T.Adj x y → χ x ≠ χ y)
    (target : ∀ S : Finset I, S ⊆ U → U.card ≤ 2^(2*k)*S.card →
      T.IsContained (G.induce (S : Set I)))
    (degree : ∀ a, T.degree a ≤ D) (blocks : ∀ i, (W i).card = t)
    (complete : ∀ ⦃i j⦄, (CubeBlowup.cube G).Adj i j →
      ∀ u∈W i, ∀ v∈W j, R.Adj u v ∨ B.Adj u v)
    (red : ∀ i j, i ≠ j → ∀ u∈P i, ∀ v∈P j, ¬ (SteinerBlueTruncation.auxiliary B W b).Adj u v)
    (leftRoom : let M := (D+1)*k; 2*(2*(16*M^2))^2*b ≤ t)
    (rightRoom : let M := (D+1)*k; (2*(2*(16*M^2))*b)*2^(2*(2*(16*M^2))*b) < t) :
    (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained R := by
  let e : (Bool × Fin k) ≃ Fin (2*k) := Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])
  obtain ⟨S,sub,large,each⟩ := SteinerCommonMatches.simultaneous G.Adj U s
    (fun j => P (e.symm j)) big (fun j => sizes (e.symm j)) (fun j => joint (e.symm j))
  obtain ⟨tree⟩ := target S sub large
  let emb : A ↪ ↥S := ⟨tree,tree.injective⟩
  let base : T →g G := (SimpleGraph.Embedding.induce (S : Set I)).toHom.comp tree.toHom
  have indexed (j : Bool × Fin k) : ∃ f : ↥S ↪ I, ∀ x : ↥S, f x ∈ P j ∧ G.Adj x.val (f x) := by
    simpa only [e.symm_apply_apply] using each (e j)
  choose maps good using indexed
  let loc (v : I) : Bool × Fin k :=
    if h : ∃ i, v ∈ P i then h.choose else (false,⟨0,hk⟩)
  have correct {v} (i) (hi : v∈P i) : loc v=i := by
    have h : ∃ j, v∈P j := ⟨i,hi⟩
    dsimp only [loc]
    rw [dif_pos h]
    by_contra ne
    exact Finset.disjoint_left.mp (parts ne) h.choose_spec hi
  let F := SteinerCubeTransfer.cliqueBlowup T (Fin k)
  let f := SteinerCubeTransfer.embed G T base k χ different
    (fun j => emb.trans (maps j)) (fun j x => (good j (emb x)).2)
    loc (fun j x => correct j (good j (emb x)).1)
  have fits (a : A × Fin k) : f a ∈ P (χ a.1,a.2) := good _ (emb a.1) |>.1
  let M := (D+1)*k
  obtain ⟨copy,_⟩ := SteinerDenseTransfer.contains F R (fun a => W (f a))
    (fun _ _ h => classes (fun eq => h (f.injective eq))) (D:=M) (t:=t) (by dsimp [M]; positivity) ht
    (blowupDegree T k D degree) (fun a => (blocks (f a)).ge) (by
      intro a z edge
      obtain ⟨cube,apart⟩ := f.toHom.map_adj edge
      have neq : (χ a.1,a.2) ≠ (χ z.1,z.2) := by
        intro same
        exact apart ((correct _ (fits a)).trans (same.trans (correct _ (fits z)).symm))
      have free : SteinerBicliqueDensity.NoBlueBiclique R.Adj (W (f a)) (W (f z)) b := by
        rintro ⟨X,xs,Y,ys,nx,ny,missing⟩
        exact red _ _ neq _ (fits a) _ (fits z)
          ⟨cube.1,X,xs,Y,ys,nx.ge,ny.ge,fun x hx y hy =>
            (complete cube x (xs hx) y (ys hy)).resolve_left (missing x hx y hy)⟩
      have few := SteinerBicliqueDensity.few_missing_pairs R.Adj (W (f a)) (W (f z))
        (16*M^2) b (by dsimp [M]; positivity) hs
        (by rwa [blocks]) (by rwa [blocks]) free
      simpa only [blocks,pow_two] using few)
  exact ⟨copy⟩

end SteinerRedFromParts
