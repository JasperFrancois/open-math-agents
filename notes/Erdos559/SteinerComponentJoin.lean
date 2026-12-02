import notes.Erdos559.SteinerTreeJoin
import notes.Erdos559.SteinerLayeringWidth
import notes.Erdos559.SteinerTreeRoot

/-!
# Joining the tree blow-ups of connected pieces

Copies from different pieces use disjoint parts of the joined tree.
Connecting the roots preserves the copies and raises the degree
bound by at most two.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerTreeJoin

variable {F A : Type*}

theorem graph_of_data {T : SimpleGraph A} {r : A} (d : SteinerTreeRoot.Data T r) :
    SteinerParentGraph.graph d.parent = T := by
  ext u v
  constructor
  · intro edge
    obtain ⟨ne, uv | vu⟩ := edge
    · have un : u ≠ r := by
        intro eq
        subst u
        exact ne (d.rootFixed.symm.trans uv)
      simpa only [uv] using (d.edges u un).symm
    · have vn : v ≠ r := by
        intro eq
        subst v
        exact ne (vu.symm.trans d.rootFixed)
      simpa only [vu] using d.edges v vn
  · intro edge
    obtain eq | eq := d.parentEdge edge
    · exact ⟨T.ne_of_adj edge, Or.inr eq.symm⟩
    · exact ⟨T.ne_of_adj edge, Or.inl eq.symm⟩

theorem join_copies {n : ℕ} (G : SimpleGraph F) (tag : F → Fin (n+1))
    (tagged : ∀ ⦃u v⦄, G.Adj u v → tag u = tag v)
    {W : Fin (n+1) → Type*} [∀ i,Fintype (W i)]
    (trees : ∀ i, SimpleGraph (W i)) (isTree : ∀ i, (trees i).IsTree)
    (D C : ℕ) (degree : ∀ i x, (trees i).degree x ≤ D)
    (copies : ∀ i, (G.induce {v | tag v = i}).IsContained
      (SteinerCubeTransfer.cliqueBlowup (trees i) (Fin C))) :
    ∃ T : SimpleGraph (Σ i,W i), T.IsTree ∧ (∀ x, T.degree x ≤ D+2) ∧
      G.IsContained (SteinerCubeTransfer.cliqueBlowup T (Fin C)) := by
  let root (i : Fin (n+1)) : W i := (isTree i).connected.nonempty.some
  let d (i : Fin (n+1)) := SteinerTreeRoot.ofTree (trees i) (isTree i) (root i)
  let p (i : Fin (n+1)) := (d i).parent
  let T := graph root p
  have fixed (i : Fin (n+1)) : p i (root i) = root i := (d i).rootFixed
  have localTree (i : Fin (n+1)) : SteinerParentGraph.graph (p i) = trees i := graph_of_data (d i)
  have joined : T.IsTree := SteinerTreeJoin.isTree root p (fun i => (d i).rank)
    (fun i => by change (trees i).dist (root i) (root i) = 0; exact SimpleGraph.dist_self)
    (fun i => (d i).decreases)
  have deg : ∀ x, T.degree x ≤ D+2 := by
    rintro ⟨i,v⟩
    have upto := degree_le root p fixed i v
    rw [localTree i] at upto
    exact upto.trans (Nat.add_le_add_right (degree i v) _)
  let f (i : Fin (n+1)) := (copies i).some
  let fibre (i : Fin (n+1)) := {v : F // tag v = i}
  let toFibre (x : F) : Σ i, fibre i := ⟨tag x,⟨x,rfl⟩⟩
  let embed (x : Σ i, fibre i) : (Σ i,W i) × Fin C :=
    let y := f x.1 x.2
    (⟨x.1,y.1⟩,y.2)
  have injective : Function.Injective embed := by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    have ij : i = j := congrArg (fun z : (Σ i,W i) × Fin C => z.1.1) eq
    subst j
    have he : f i u = f i v := by
      apply Prod.ext
      · exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst eq)).2
      · exact congrArg (fun z : (Σ i,W i) × Fin C => z.2) eq
    rw [(f i).injective he]
  have preserves (u v : Σ i, fibre i) (adj : G.Adj u.2.val v.2.val) :
      (SteinerCubeTransfer.cliqueBlowup T (Fin C)).Adj (embed u) (embed v) := by
    rcases u with ⟨i,u⟩
    rcases v with ⟨j,v⟩
    have ij : i = j := (u.property.symm.trans (tagged adj)).trans v.property
    subst j
    have hit := (f i).toHom.map_adj (show (G.induce {x | tag x = i}).Adj u v from adj)
    rcases hit with ⟨same,slots⟩ | across
    · exact Or.inl ⟨congrArg (Sigma.mk i) same,slots⟩
    · apply Or.inr
      apply (same_part root p fixed i _ _).mpr
      rwa [localTree i]
  let hom : G →g SteinerCubeTransfer.cliqueBlowup T (Fin C) :=
    ⟨embed ∘ toFibre,fun e => preserves _ _ e⟩
  have fibreInj : Function.Injective toFibre :=
    fun _ _ e => congrArg (fun x : Σ i,fibre i => x.2.val) e
  exact ⟨T,joined,deg,⟨hom.toCopy (injective.comp fibreInj)⟩⟩

end SteinerTreeJoin
