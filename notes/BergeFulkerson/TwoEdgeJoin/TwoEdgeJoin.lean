import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Gluing perfect matchings across a two-edge cut

Delete one marked edge from each of two disjoint graphs, then connect their
corresponding endpoints. Two perfect matchings that agree on use of the marked
edges glue to a perfect matching of this join. Its restriction to each side
keeps precisely the unremoved matching edges.
-/

open SimpleGraph

namespace TwoEdgeJoin

variable {V W : Type*}

def links (a b : V) (c d : W) (x : V) (y : W) : Prop :=
  (x = a ∧ y = c) ∨ (x = b ∧ y = d)

def spliceRel (P : V → V → Prop) (Q : W → W → Prop)
    (a b : V) (c d : W) (cross : V → W → Prop) : V ⊕ W → V ⊕ W → Prop
  | .inl x, .inl y => P x y ∧ s(x,y) ≠ s(a,b)
  | .inr x, .inr y => Q x y ∧ s(x,y) ≠ s(c,d)
  | .inl x, .inr y => cross x y
  | .inr y, .inl x => cross x y

private theorem splice_symm {P : V → V → Prop} {Q : W → W → Prop}
    (hP : Std.Symm P) (hQ : Std.Symm Q) (a b : V) (c d : W) (cross : V → W → Prop) :
    Std.Symm (spliceRel P Q a b c d cross) := by
  constructor
  rintro (x|x) (y|y) h
  · exact ⟨hP.symm _ _ h.1, fun eq => h.2 (Sym2.eq_swap.trans eq)⟩
  · exact h
  · exact h
  · exact ⟨hQ.symm _ _ h.1, fun eq => h.2 (Sym2.eq_swap.trans eq)⟩

variable (G : SimpleGraph V) (H : SimpleGraph W) (a b : V) (c d : W)

def join : SimpleGraph (V ⊕ W) where
  Adj := spliceRel G.Adj H.Adj a b c d (links a b c d)
  symm := splice_symm G.symm H.symm a b c d (links a b c d)
  loopless := ⟨by
    rintro (x|x) h
    · exact G.loopless.irrefl x h.1
    · exact H.loopless.irrefl x h.1⟩

@[simp] theorem join_inl_inl (x y : V) :
    (join G H a b c d).Adj (.inl x) (.inl y) ↔ G.Adj x y ∧ s(x,y) ≠ s(a,b) := Iff.rfl

@[simp] theorem join_inr_inr (x y : W) :
    (join G H a b c d).Adj (.inr x) (.inr y) ↔ H.Adj x y ∧ s(x,y) ≠ s(c,d) := Iff.rfl

@[simp] theorem join_inl_inr (x : V) (y : W) :
    (join G H a b c d).Adj (.inl x) (.inr y) ↔ (x = a ∧ y = c) ∨ (x = b ∧ y = d) :=
  Iff.rfl

@[simp] theorem join_inr_inl (x : V) (y : W) :
    (join G H a b c d).Adj (.inr y) (.inl x) ↔ (x = a ∧ y = c) ∨ (x = b ∧ y = d) :=
  Iff.rfl

variable (M : G.Subgraph) (N : H.Subgraph)

def glue : (join G H a b c d).Subgraph where
  verts := Set.univ
  Adj := spliceRel M.Adj N.Adj a b c d (fun x y => links a b c d x y ∧ M.Adj a b)
  adj_sub := by
    rintro (x|x) (y|y) h
    · exact ⟨(show M.Adj x y from h.1).adj_sub, h.2⟩
    · exact h.1
    · exact h.1
    · exact ⟨(show N.Adj x y from h.1).adj_sub, h.2⟩
  edge_vert := fun _ => Set.mem_univ _
  symm := splice_symm M.symm N.symm a b c d _

@[simp] theorem glue_inl_inl (x y : V) :
    (glue G H a b c d M N).Adj (.inl x) (.inl y) ↔
      M.Adj x y ∧ s(x,y) ≠ s(a,b) := Iff.rfl

@[simp] theorem glue_inr_inr (x y : W) :
    (glue G H a b c d M N).Adj (.inr x) (.inr y) ↔
      N.Adj x y ∧ s(x,y) ≠ s(c,d) := Iff.rfl

@[simp] theorem glue_inl_inr (x : V) (y : W) :
    (glue G H a b c d M N).Adj (.inl x) (.inr y) ↔
      ((x = a ∧ y = c) ∨ (x = b ∧ y = d)) ∧ M.Adj a b := Iff.rfl

@[simp] theorem glue_inr_inl (x : V) (y : W) :
    (glue G H a b c d M N).Adj (.inr y) (.inl x) ↔
      ((x = a ∧ y = c) ∨ (x = b ∧ y = d)) ∧ M.Adj a b := Iff.rfl

theorem glue_ac :
    (glue G H a b c d M N).Adj (.inl a) (.inr c) ↔ M.Adj a b := by simp

theorem glue_bd :
    (glue G H a b c d M N).Adj (.inl b) (.inr d) ↔ M.Adj a b := by simp

/-- Adjacency from a vertex on one side, with candidates on either side of the cut. -/
private def row {G : SimpleGraph V} (M : G.Subgraph) (a b : V) (c d : W)
    (x : V) : V ⊕ W → Prop
  | .inl y => M.Adj x y ∧ s(x,y) ≠ s(a,b)
  | .inr y => links a b c d x y ∧ M.Adj a b

private theorem row_unique {G : SimpleGraph V} (M : G.Subgraph) (perfect : M.IsPerfectMatching)
    (a b : V) (c d : W) (x : V) : ∃! z, row M a b c d x z := by
  by_cases first : x = a ∧ M.Adj a b
  · obtain ⟨rfl, used⟩ := first
    refine ⟨.inr c, ⟨Or.inl ⟨rfl, rfl⟩, used⟩, ?_⟩
    rintro (y|y) h
    · have eq := perfect.1.eq_of_adj_left h.1 used
      exact (h.2 (by rw [eq])).elim
    · rcases h.1 with h | h
      · exact congrArg Sum.inr h.2
      · exact (used.ne h.1).elim
  by_cases second : x = b ∧ M.Adj a b
  · obtain ⟨rfl, used⟩ := second
    refine ⟨.inr d, ⟨Or.inr ⟨rfl, rfl⟩, used⟩, ?_⟩
    rintro (y|y) h
    · have eq := perfect.1.eq_of_adj_left h.1 used.symm
      exact (h.2 (by rw [eq]; exact Sym2.eq_swap)).elim
    · rcases h.1 with h | h
      · exact (used.ne h.1.symm).elim
      · exact congrArg Sum.inr h.2
  obtain ⟨y, edge, unique⟩ := Subgraph.isPerfectMatching_iff.mp perfect x
  have keep : s(x,y) ≠ s(a,b) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact first ⟨rfl, edge⟩
    · exact second ⟨rfl, edge.symm⟩
  refine ⟨.inl y, ⟨edge, keep⟩, ?_⟩
  rintro (z|z) other
  · exact congrArg Sum.inl (unique z other.1)
  · rcases other.1 with h | h
    · exact (first ⟨h.1, other.2⟩).elim
    · exact (second ⟨h.1, other.2⟩).elim

theorem glue_perfect (hM : M.IsPerfectMatching) (hN : N.IsPerfectMatching)
    (agree : M.Adj a b ↔ N.Adj c d) : (glue G H a b c d M N).IsPerfectMatching := by
  apply Subgraph.isPerfectMatching_iff.mpr
  rintro (x|x)
  · obtain ⟨z, hz, only⟩ := row_unique M hM a b c d x
    have same (w : V ⊕ W) : (glue G H a b c d M N).Adj (.inl x) w ↔
        row M a b c d x w := by cases w <;> rfl
    exact ⟨z, (same z).mpr hz, fun w hw => only w ((same w).mp hw)⟩
  · obtain ⟨z, hz, only⟩ := row_unique N hN c d a b x
    have swapRow (w : W ⊕ V) : (glue G H a b c d M N).Adj (.inr x) w.swap ↔
        row N c d a b x w := by
      cases w with
      | inl y => rfl
      | inr y =>
        change (((y = a ∧ x = c) ∨ (y = b ∧ x = d)) ∧ M.Adj a b) ↔
          (((x = c ∧ y = a) ∨ (x = d ∧ y = b)) ∧ N.Adj c d)
        rw [agree, and_comm (a := y = a), and_comm (a := y = b)]
    refine ⟨z.swap, (swapRow z).mpr hz, ?_⟩
    intro w hw
    have h := only w.swap ((swapRow w.swap).mp (by simpa using hw))
    simpa using congrArg Sum.swap h

end TwoEdgeJoin
