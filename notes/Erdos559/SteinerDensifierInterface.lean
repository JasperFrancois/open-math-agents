import notes.Erdos559.SteinerDensifierAlternative
import notes.Erdos559.SteinerDensifierNiceLayer

/-!
# Connecting the Proposition 6.7 densifier to Lemma 5.22

Every piece in the blue packing lies in a genuine matching block.
After trimming the multipartite groups to a common number of pieces,
their covered sets have equal mass. Pairs from different groups give
the blue exclusions in the red sampling argument whenever the
corresponding matching blocks are joined.
-/

open SimpleGraph Finset
open scoped Classical

namespace SteinerDensifierInterface
open SteinerDensifierAlternative SteinerDensifierNiceLayer

variable {V J I : Type*}

theorem covered_disjoint {B : SimpleGraph V} {S : Finset V} {c s q : ℕ}
    (d : Densifier B S c s q) :
    Pairwise (fun i j => Disjoint ((d.groups i).biUnion id) ((d.groups j).biUnion id)) := by
  intro i j ij
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨A,a,ax⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨D,b,bx⟩ := Finset.mem_biUnion.mp hy
  exact Finset.disjoint_left.mp (SteinerDensifierAlternative.pieces_disjoint d ij a b) ax bx

noncomputable def toClass [Nonempty J] {B : SimpleGraph V} {S : Finset V} {c s q : ℕ}
    (d : Densifier B S c s q) (W : J → Finset V) (labels : Finset J) (i : Fin q) : Class V J where
  members := d.groups i
  parent A := if h : ∃ j∈labels, A ⊆ W j then h.choose else Classical.choice inferInstance

theorem toClass_valid [Nonempty J] {B : SimpleGraph V} {S : Finset V} {c s q : ℕ}
    (d : Densifier B S c s q) (W : J → Finset V) (labels : Finset J)
    (parents : ∀ A∈d.pool, ∃ j∈labels, A ⊆ W j)
    (i : Fin q) {m n : ℕ} {γ : ℝ} (count : (d.groups i).card=m)
    (mass : (m:ℝ)*c = γ*n) :
    (toClass d W labels i).Valid W labels n c γ := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha b hb ne
    exact d.packed.2 (d.sub i ha) (d.sub i hb) ne
  · exact fun a ha => SteinerDensifierAlternative.member_card d i ha
  · change (((d.groups i).biUnion id).card:ℝ) = _
    rw [SteinerDensifierAlternative.group_union_card d i,count,Nat.cast_mul,mass]
  · intro a ha
    have h := parents a (d.sub i ha)
    simpa only [toClass,dif_pos h] using h.choose_spec

/-- A pair of frequent cells in distinct trimmed groups gives exactly
the witness consumed by the checked lower-tail and red-density modules. -/
theorem niceLayer [Nonempty J] {B : SimpleGraph V} {S : Finset V} {c s q : ℕ}
    (d : Densifier B S c s q) (W : I → J → Finset V) (labels : I → Finset J)
    (A : Finset (I × Finset J)) (layer : I)
    (parents : ∀ a∈d.pool, ∃ j∈labels layer, a ⊆ W layer j)
    (R : SimpleGraph V) (X Y : Finset V) (i j : Fin q) (ij : i≠j)
    {r n m : ℕ} {β γ : ℝ}
    (size : ∀ a, (d.groups a).card=r) (mass : (r:ℝ)*c = γ*n)
    (freqX : β*m ≤ ((X∩(d.groups i).biUnion id).card:ℝ))
    (freqY : β*m ≤ ((Y∩(d.groups j).biUnion id).card:ℝ))
    (colored : ∀ a b : Finset V, ∀ h∈labels layer, ∀ l∈labels layer,
      a ⊆ W layer h → b ⊆ W layer l → h≠l → (layer,{h,l})∈A →
      ∀ x∈a,∀ y∈b,R.Adj x y ∨ B.Adj x y) :
    NiceLayer W labels A layer R X Y n m c s β γ := by
  let D := toClass d (W layer) (labels layer) i
  let E := toClass d (W layer) (labels layer) j
  have goodD : D.Valid (W layer) (labels layer) n c γ :=
    toClass_valid d (W layer) (labels layer) parents i (size i) mass
  have goodE : E.Valid (W layer) (labels layer) n c γ :=
    toClass_valid d (W layer) (labels layer) parents j (size j) mass
  refine ⟨D,E,goodD,goodE,freqX,freqY,?_⟩
  intro a ha b hb ne selected
  obtain ⟨p,hp⟩ := goodD.parent_mem a ha
  obtain ⟨q,hq⟩ := goodE.parent_mem b hb
  exact blueFree_to_red (colored a b _ p _ q hp hq ne selected)
    ((d.across i j ij).2 a ha b hb)

end SteinerDensifierInterface
