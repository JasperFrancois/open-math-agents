import TwoEdgeJoin

/-!
# Projection of a perfect matching across a two-edge cut

Each side keeps its internal matching edges and restores its marked edge
when the first cross-link is used. If the matching uses both cross-links
or neither, these projections are perfect on their respective sides.
-/

open SimpleGraph TwoEdgeJoin
namespace CutProjection

variable {V W U : Type*}

private def side {K : SimpleGraph U} (G : SimpleGraph V) (P : K.Subgraph)
    (f : V → U) {a b : V} (ab : G.Adj a b) (use : Prop)
    (inside : ∀ {x y}, P.Adj (f x) (f y) → G.Adj x y) : G.Subgraph where
  verts := Set.univ
  Adj x y := P.Adj (f x) (f y) ∨ (s(x,y) = s(a,b) ∧ use)
  adj_sub := by
    rintro x y (old | ⟨eq,_⟩)
    · exact inside old
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ab
      · exact ab.symm
  symm := ⟨fun _ _ h => h.elim (fun old => Or.inl (P.adj_symm old))
    (fun h => Or.inr ⟨Sym2.eq_swap.trans h.1,h.2⟩)⟩
  edge_vert := fun _ => Set.mem_univ _

variable {G : SimpleGraph V} {H : SimpleGraph W} {a b : V} {c d : W}

def left (ab : G.Adj a b) (P : (join G H a b c d).Subgraph) : G.Subgraph :=
  side G P Sum.inl ab (P.Adj (.inl a) (.inr c)) (fun h => (P.adj_sub h).1)

def right (cd : H.Adj c d) (P : (join G H a b c d).Subgraph) : H.Subgraph :=
  side H P Sum.inr cd (P.Adj (.inl a) (.inr c)) (fun h => (P.adj_sub h).1)

theorem left_marked (ab : G.Adj a b) (P : (join G H a b c d).Subgraph) :
    (left ab P).Adj a b ↔ P.Adj (.inl a) (.inr c) :=
  ⟨fun h => h.elim (fun old => ((P.adj_sub old).2 rfl).elim) And.right,fun used => Or.inr ⟨rfl,used⟩⟩

theorem right_marked (cd : H.Adj c d) (P : (join G H a b c d).Subgraph) :
    (right cd P).Adj c d ↔ P.Adj (.inl a) (.inr c) :=
  ⟨fun h => h.elim (fun old => ((P.adj_sub old).2 rfl).elim) And.right,fun used => Or.inr ⟨rfl,used⟩⟩

theorem left_keep (ab : G.Adj a b) (P : (join G H a b c d).Subgraph) {x y : V}
    (ne : s(x,y) ≠ s(a,b)) : (left ab P).Adj x y ↔ P.Adj (.inl x) (.inl y) :=
  ⟨fun h => h.elim id (fun back => (ne back.1).elim),Or.inl⟩

theorem right_keep (cd : H.Adj c d) (P : (join G H a b c d).Subgraph) {x y : W}
    (ne : s(x,y) ≠ s(c,d)) : (right cd P).Adj x y ↔ P.Adj (.inr x) (.inr y) :=
  ⟨fun h => h.elim id (fun back => (ne back.1).elim),Or.inl⟩

private theorem side_perfect {K : SimpleGraph U} (G : SimpleGraph V) (P : K.Subgraph)
    (f : V ↪ U) {a b : V} (ab : G.Adj a b) (use : Prop)
    (inside : ∀ {x y}, P.Adj (f x) (f y) → G.Adj x y)
    (perfect : P.IsPerfectMatching) (c d : U)
    (outC : ∀ y, f y ≠ c) (outD : ∀ y, f y ≠ d)
    (first : P.Adj (f a) c ↔ use) (second : P.Adj (f b) d ↔ use)
    (row : ∀ x w, P.Adj (f x) w →
      (∃ y, f y = w) ∨ (x=a ∧ w=c) ∨ (x=b ∧ w=d)) :
    (side G P f ab use inside).IsPerfectMatching := by
  apply Subgraph.isPerfectMatching_iff.mpr
  intro x
  by_cases atA : x=a ∧ use
  · obtain ⟨rfl,on⟩ := atA
    refine ⟨b,Or.inr ⟨rfl,on⟩,?_⟩
    rintro y (old | ⟨eq,_⟩)
    · exact (outC y (perfect.1.eq_of_adj_left old (first.mpr on))).elim
    · rcases Sym2.eq_iff.mp eq with h | h
      · exact h.2
      · exact (ab.ne h.1).elim
  by_cases atB : x=b ∧ use
  · obtain ⟨rfl,on⟩ := atB
    refine ⟨a,Or.inr ⟨Sym2.eq_swap,on⟩,?_⟩
    rintro y (old | ⟨eq,_⟩)
    · exact (outD y (perfect.1.eq_of_adj_left old (second.mpr on))).elim
    · rcases Sym2.eq_iff.mp eq with h | h
      · exact (ab.ne h.1.symm).elim
      · exact h.2
  obtain ⟨w,edge,_⟩ := Subgraph.isPerfectMatching_iff.mp perfect (f x)
  rcases row x w edge with ⟨y,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨y,Or.inl edge,?_⟩
    rintro z (old | ⟨eq,on⟩)
    · exact f.injective (perfect.1.eq_of_adj_left old edge)
    · rcases Sym2.eq_iff.mp eq with h | h
      · exact (atA ⟨h.1,on⟩).elim
      · exact (atB ⟨h.1,on⟩).elim
  · exact (atA ⟨rfl,first.mp edge⟩).elim
  · exact (atB ⟨rfl,second.mp edge⟩).elim

theorem left_perfect (ab : G.Adj a b) (P : (join G H a b c d).Subgraph)
    (perfect : P.IsPerfectMatching) (agree : P.Adj (.inl a) (.inr c) ↔ P.Adj (.inl b) (.inr d)) :
    (left ab P).IsPerfectMatching := by
  apply side_perfect G P Function.Embedding.inl ab _ (fun h => (P.adj_sub h).1) perfect (.inr c) (.inr d)
    (fun _ => Sum.inl_ne_inr) (fun _ => Sum.inl_ne_inr) Iff.rfl agree.symm
  rintro x (y|y) h
  · exact Or.inl ⟨y,rfl⟩
  · rcases P.adj_sub h with h | h
    · exact Or.inr (Or.inl ⟨h.1,by rw [h.2]⟩)
    · exact Or.inr (Or.inr ⟨h.1,by rw [h.2]⟩)

theorem right_perfect (cd : H.Adj c d) (P : (join G H a b c d).Subgraph)
    (perfect : P.IsPerfectMatching) (agree : P.Adj (.inl a) (.inr c) ↔ P.Adj (.inl b) (.inr d)) :
    (right cd P).IsPerfectMatching := by
  apply side_perfect H P Function.Embedding.inr cd _ (fun h => (P.adj_sub h).1) perfect (.inl a) (.inl b)
    (fun _ => Sum.inr_ne_inl) (fun _ => Sum.inr_ne_inl) (P.adj_comm _ _) ((P.adj_comm _ _).trans agree.symm)
  rintro x (y|y) h
  · rcases P.adj_sub h with h | h
    · exact Or.inr (Or.inl ⟨h.2,by rw [h.1]⟩)
    · exact Or.inr (Or.inr ⟨h.2,by rw [h.1]⟩)
  · exact Or.inl ⟨y,rfl⟩

end CutProjection