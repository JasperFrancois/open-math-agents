import SplicedCovers
import CutParity
import CutProjection

/-!
# When a perfect-matching cover descends through a two-edge cut

On a finite side of even order, a perfect matching crosses the cut twice
or not at all. Restoring the two deleted edges on precisely those indices
recovers covering families on both original graphs.
-/

open SimpleGraph Finset TwoEdgeJoin CoverAlignment CutProjection
open scoped Classical

namespace CutCoverCriterion
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {a b : V} {c d : W}

theorem left_origin (ab : G.Adj a b) (f : Sym2 V) (hf : f∈G.edgeSet) :
    ∃ e ∈ (join G H a b c d).edgeSet, ∀ P : (join G H a b c d).Subgraph,
      f ∈ (left ab P).edgeSet ↔ e ∈ P.edgeSet := by
  induction f using Sym2.inductionOn with
  | _ x y =>
    by_cases h : s(x,y) = s(a,b)
    · refine ⟨s(Sum.inl a,Sum.inr c),(join_inl_inr G H a b c d a c).mpr (Or.inl ⟨rfl,rfl⟩),?_⟩
      intro P
      rw [h]
      exact left_marked ab P
    · exact ⟨s(Sum.inl x,Sum.inl y),(join_inl_inl G H a b c d x y).mpr ⟨hf,h⟩,
        fun P => left_keep ab P h⟩

theorem right_origin (cd : H.Adj c d) (f : Sym2 W) (hf : f∈H.edgeSet) :
    ∃ e ∈ (join G H a b c d).edgeSet, ∀ P : (join G H a b c d).Subgraph,
      f ∈ (right cd P).edgeSet ↔ e ∈ P.edgeSet := by
  induction f using Sym2.inductionOn with
  | _ x y =>
    by_cases h : s(x,y) = s(c,d)
    · refine ⟨s(Sum.inl a,Sum.inr c),(join_inl_inr G H a b c d a c).mpr (Or.inl ⟨rfl,rfl⟩),?_⟩
      intro P
      rw [h]
      exact right_marked cd P
    · exact ⟨s(Sum.inr x,Sum.inr y),(join_inr_inr G H a b c d x y).mpr ⟨hf,h⟩,
        fun P => right_keep cd P h⟩

theorem active_indices [Fintype V] (even : Even (Fintype.card V)) {k : ℕ}
    (P : Fin k → (join G H a b c d).Subgraph) (perfect : ∀ i, (P i).IsPerfectMatching) :
    indices P s(Sum.inl a,Sum.inr c) = indices P s(Sum.inl b,Sum.inr d) := by
  ext i
  simp only [mem_indices,SimpleGraph.Subgraph.mem_edgeSet]
  exact CutParity.links_iff G H a b c d (P i) (perfect i) even

def HasCover {U : Type*} (K : SimpleGraph U) (k : ℕ) : Prop :=
  ∃ M : Fin k → K.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧ ∀ e∈K.edgeSet, ∃ i, e∈(M i).edgeSet

theorem cover_iff [Fintype V] (even : Even (Fintype.card V)) (ab : G.Adj a b) (cd : H.Adj c d) (k : ℕ) :
    HasCover (join G H a b c d) k ↔
      ∃ (M : Fin k → G.Subgraph) (N : Fin k → H.Subgraph),
        (∀ i, (M i).IsPerfectMatching) ∧ (∀ i, (N i).IsPerfectMatching) ∧
        (∀ e∈G.edgeSet, ∃ i, e∈(M i).edgeSet) ∧ (∀ e∈H.edgeSet, ∃ i, e∈(N i).edgeSet) ∧
        (indices M s(a,b)).card = (indices N s(c,d)).card := by
  constructor
  · rintro ⟨P,hp,all⟩
    have agree (i) := CutParity.links_iff G H a b c d (P i) (hp i) even
    refine ⟨fun i => left ab (P i), fun i => right cd (P i),
      fun i => left_perfect ab (P i) (hp i) (agree i),
      fun i => right_perfect cd (P i) (hp i) (agree i),?_,?_,?_⟩
    · intro f hf
      obtain ⟨e,he,eq⟩ := left_origin (H:=H) (c:=c) (d:=d) ab f hf
      obtain ⟨i,hi⟩ := all e he
      exact ⟨i,(eq (P i)).mpr hi⟩
    · intro f hf
      obtain ⟨e,he,eq⟩ := right_origin (G:=G) (a:=a) (b:=b) cd f hf
      obtain ⟨i,hi⟩ := all e he
      exact ⟨i,(eq (P i)).mpr hi⟩
    · apply congrArg Finset.card
      ext i
      simp only [mem_indices,SimpleGraph.Subgraph.mem_edgeSet]
      exact (left_marked ab (P i)).trans (right_marked cd (P i)).symm
  · rintro ⟨M,N,pm,pn,lc,rc,same⟩
    exact SplicedCovers.splice_cover G H a b c d ab M N pm pn lc rc same

def Exact {U : Type*} (K : SimpleGraph U) (k r : ℕ) : Prop :=
  ∃ M : Fin k → K.Subgraph, BergeFulkersonConjecture.IsPerfectMatchingCover K k r M

theorem exact_iff [Fintype V] (even : Even (Fintype.card V)) (ab : G.Adj a b) (cd : H.Adj c d)
    (k r : ℕ) : Exact (join G H a b c d) k r ↔ Exact G k r ∧ Exact H k r := by
  constructor
  · rintro ⟨P,perfect,counts⟩
    have agree (i) := CutParity.links_iff G H a b c d (P i) (perfect i) even
    constructor
    · refine ⟨fun i => left ab (P i),fun i => left_perfect ab (P i) (perfect i) (agree i),?_⟩
      intro f hf
      obtain ⟨e,he,eq⟩ := left_origin (H:=H) (c:=c) (d:=d) ab f hf
      refine Eq.trans ?_ (counts e he)
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact eq (P i)
    · refine ⟨fun i => right cd (P i),fun i => right_perfect cd (P i) (perfect i) (agree i),?_⟩
      intro f hf
      obtain ⟨e,he,eq⟩ := right_origin (G:=G) (a:=a) (b:=b) cd f hf
      refine Eq.trans ?_ (counts e he)
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact eq (P i)
  · rintro ⟨⟨M,hm⟩,⟨N,hn⟩⟩
    exact SplicedCovers.splice_exact G H a b c d ab cd M N hm hn

end CutCoverCriterion
