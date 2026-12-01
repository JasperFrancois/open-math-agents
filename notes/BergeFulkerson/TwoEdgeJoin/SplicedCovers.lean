import TwoEdgeJoin
import CoverAlignment
import DiamondPalette
import FormalConjectures.Wikipedia.BergeFulkersonConjecture

/-!
# Joining perfect-matching covers along a two-edge cut

Delete one distinguished edge from each graph and join the matching
endpoints across the cut. Equal multiplicity at the two distinguished
edges lets us align the families by a permutation. Each resulting edge
has the multiplicity of an edge of one of the inputs.
-/

open SimpleGraph Finset TwoEdgeJoin CoverAlignment
open scoped Classical

namespace SplicedCovers
variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
variable (a b : V) (c d : W)

theorem origin (hab : G.Adj a b) (e : Sym2 (V ⊕ W))
    (he : e ∈ (join G H a b c d).edgeSet) :
    (∃ f ∈ G.edgeSet, ∀ (M : G.Subgraph) (N : H.Subgraph),
      e ∈ (glue G H a b c d M N).edgeSet ↔ f ∈ M.edgeSet) ∨
    (∃ f ∈ H.edgeSet, ∀ (M : G.Subgraph) (N : H.Subgraph),
      e ∈ (glue G H a b c d M N).edgeSet ↔ f ∈ N.edgeSet) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rcases x with x|x <;> rcases y with y|y
    · obtain ⟨adj,ne⟩ := (join_inl_inl G H a b c d x y).mp he
      refine Or.inl ⟨s(x,y),adj,fun M N => ?_⟩
      exact (glue_inl_inl G H a b c d M N x y).trans (and_iff_left ne)
    · have cross := (join_inl_inr G H a b c d x y).mp he
      refine Or.inl ⟨s(a,b),hab,fun M N => ?_⟩
      exact (glue_inl_inr G H a b c d M N x y).trans (and_iff_right cross)
    · have cross := (join_inr_inl G H a b c d y x).mp he
      refine Or.inl ⟨s(a,b),hab,fun M N => ?_⟩
      exact (glue_inr_inl G H a b c d M N y x).trans (and_iff_right cross)
    · obtain ⟨adj,ne⟩ := (join_inr_inr G H a b c d x y).mp he
      refine Or.inr ⟨s(x,y),adj,fun M N => ?_⟩
      exact (glue_inr_inr G H a b c d M N x y).trans (and_iff_left ne)

theorem combine {k : ℕ} (hab : G.Adj a b) (M : Fin k → G.Subgraph) (N : Fin k → H.Subgraph)
    (pm : ∀ i, (M i).IsPerfectMatching) (pn : ∀ i, (N i).IsPerfectMatching)
    (same : (indices M s(a,b)).card = (indices N s(c,d)).card) :
    ∃ K : Fin k → (join G H a b c d).Subgraph, (∀ i, (K i).IsPerfectMatching) ∧
      ∀ e ∈ (join G H a b c d).edgeSet,
        (∃ f ∈ G.edgeSet, (indices K e).card = (indices M f).card) ∨
        (∃ f ∈ H.edgeSet, (indices K e).card = (indices N f).card) := by
  obtain ⟨π,perm⟩ := align _ _ same
  let K (i : Fin k) := glue G H a b c d (M i) (N (π i))
  refine ⟨K,fun i => glue_perfect G H a b c d _ _ (pm i) (pn _) ?_,?_⟩
  · simpa only [mem_indices,SimpleGraph.Subgraph.mem_edgeSet] using perm i
  · intro e he
    rcases origin G H a b c d hab e he with ⟨f,hf,eq⟩ | ⟨f,hf,eq⟩
    · refine Or.inl ⟨f,hf,congrArg Finset.card ?_⟩
      ext i
      simpa only [mem_indices,K] using eq (M i) (N (π i))
    · refine Or.inr ⟨f,hf,Eq.trans ?_ (reindexed_card N π f)⟩
      apply congrArg Finset.card
      ext i
      simpa only [mem_indices,K] using eq (M i) (N (π i))

theorem splice_cover {k : ℕ} (hab : G.Adj a b) (M : Fin k → G.Subgraph) (N : Fin k → H.Subgraph)
    (pm : ∀ i, (M i).IsPerfectMatching) (pn : ∀ i, (N i).IsPerfectMatching)
    (left : ∀ f ∈ G.edgeSet, ∃ i, f ∈ (M i).edgeSet)
    (right : ∀ f ∈ H.edgeSet, ∃ i, f ∈ (N i).edgeSet)
    (same : (indices M s(a,b)).card = (indices N s(c,d)).card) :
    ∃ K : Fin k → (join G H a b c d).Subgraph, (∀ i, (K i).IsPerfectMatching) ∧
      ∀ e ∈ (join G H a b c d).edgeSet, ∃ i, e ∈ (K i).edgeSet := by
  obtain ⟨K,perfect,all⟩ := combine G H a b c d hab M N pm pn same
  refine ⟨K,perfect,fun e he => ?_⟩
  have pos : 0 < (indices K e).card := by
    rcases all e he with ⟨f,hf,eq⟩ | ⟨f,hf,eq⟩
    · obtain ⟨i,hi⟩ := left f hf
      rw [eq]; exact Finset.card_pos.mpr ⟨i,(mem_indices M f i).mpr hi⟩
    · obtain ⟨i,hi⟩ := right f hf
      rw [eq]; exact Finset.card_pos.mpr ⟨i,(mem_indices N f i).mpr hi⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  exact ⟨i,(mem_indices K e i).mp hi⟩

theorem splice_exact {k m : ℕ} (hab : G.Adj a b) (hcd : H.Adj c d)
    (M : Fin k → G.Subgraph) (N : Fin k → H.Subgraph)
    (left : BergeFulkersonConjecture.IsPerfectMatchingCover G k m M)
    (right : BergeFulkersonConjecture.IsPerfectMatchingCover H k m N) :
    ∃ K : Fin k → (join G H a b c d).Subgraph,
      BergeFulkersonConjecture.IsPerfectMatchingCover (join G H a b c d) k m K := by
  have lc (f) (hf : f∈G.edgeSet) : (indices M f).card=m := left.2 f hf
  have rc (f) (hf : f∈H.edgeSet) : (indices N f).card=m := right.2 f hf
  obtain ⟨K,pm,all⟩ := combine G H a b c d hab M N left.1 right.1 ((lc _ hab).trans (rc _ hcd).symm)
  refine ⟨K,pm,?_⟩
  intro e he
  change (indices K e).card = m
  rcases all e he with ⟨f,hf,eq⟩ | ⟨f,hf,eq⟩
  · exact eq.trans (lc f hf)
  · exact eq.trans (rc f hf)

/-- Replacing one edge by a diamond is the two-edge join with K4. For a
cubic base, every covering family has at least two matchings avoiding the
chosen edge, which is exactly the room needed for the two other K4 factors. -/
theorem insert_diamond {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cubic : ∀ v, G.degree v=3) {a b : V} (hab : G.Adj a b)
    {k : ℕ} (M : Fin k → G.Subgraph) (pm : ∀ i, (M i).IsPerfectMatching)
    (cover : ∀ f ∈ G.edgeSet, ∃ i, f∈(M i).edgeSet) :
    ∃ K : Fin k → (join G DiamondPalette.K4 a b 0 1).Subgraph,
      (∀ i, (K i).IsPerfectMatching) ∧
        ∀ e ∈ (join G DiamondPalette.K4 a b 0 1).edgeSet, ∃ i, e∈(K i).edgeSet := by
  let S := indices M s(a,b)
  obtain ⟨used,two⟩ := DiamondPalette.cover_palette G cubic M pm cover s(a,b) hab
  obtain ⟨N,pn,cov,selected⟩ := DiamondPalette.aligned_k4 S used two
  apply splice_cover G DiamondPalette.K4 a b 0 1 hab M N pm pn cover cov
  apply congrArg Finset.card
  ext i
  exact ((mem_indices N s((0 : Fin 4),1) i).trans (selected i)).symm

def copyIndex (i : Fin 6) : Fin 3 := ⟨i.val%3,Nat.mod_lt _ (by decide)⟩

theorem k4_double : BergeFulkersonConjecture.IsPerfectMatchingCover DiamondPalette.K4 6 2
    (fun i => DiamondPalette.factor (copyIndex i)) := by
  refine ⟨fun i => DiamondPalette.factor_perfect _,?_⟩
  have computed : ∀ x y : Fin 4, x ≠ y →
      (Finset.univ.filter (fun i : Fin 6 => DiamondPalette.mate (copyIndex i) x=y)).card=2 := by decide +kernel
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    have same : (Finset.univ.filter (fun i : Fin 6 => s(x,y) ∈ (DiamondPalette.factor (copyIndex i)).edgeSet)) =
        Finset.univ.filter (fun i : Fin 6 => DiamondPalette.mate (copyIndex i) x=y) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    exact (congrArg Finset.card same).trans (computed x y he)

theorem insert_diamond_double {V : Type*} (G : SimpleGraph V) {a b : V} (hab : G.Adj a b)
    (M : Fin 6 → G.Subgraph) (base : BergeFulkersonConjecture.IsPerfectMatchingCover G 6 2 M) :
    ∃ K : Fin 6 → (join G DiamondPalette.K4 a b 0 1).Subgraph,
      BergeFulkersonConjecture.IsPerfectMatchingCover (join G DiamondPalette.K4 a b 0 1) 6 2 K :=
  splice_exact G DiamondPalette.K4 a b 0 1 hab (by decide : (0 : Fin 4) ≠ 1)
    M (fun i => DiamondPalette.factor (copyIndex i)) base k4_double

end SplicedCovers
