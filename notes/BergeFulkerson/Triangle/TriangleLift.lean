import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fin.Basic

/-!
# Lifting perfect matchings through a triangle expansion

Replace a vertex with a triangle, attaching its three distinct neighbours to
three labelled ports. A matching using the original incident edge of port
`i` uses that spoke and the edge between the other two ports. Consequently
every expanded edge has a fixed original edge with the same membership in
every lifted matching.
-/

open SimpleGraph

namespace TriangleLift

abbrev Outside {V : Type*} (v : V) := {x : V // x ≠ v}
abbrev Vertex {V : Type*} (v : V) := Outside v ⊕ Fin 3

def expandRel {V : Type*} (G : SimpleGraph V) (v : V) (port : Fin 3 ↪ Outside v) :
    Vertex v → Vertex v → Prop
  | .inl x,.inl y => G.Adj x.val y.val
  | .inl x,.inr i => port i = x
  | .inr i,.inl x => port i = x
  | .inr i,.inr j => i ≠ j

def expand {V : Type*} (G : SimpleGraph V) (v : V) (port : Fin 3 ↪ Outside v) :
    SimpleGraph (Vertex v) where
  Adj := expandRel G v port
  symm := ⟨by
    rintro (x|i) (y|j) h <;> simp only [expandRel] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x|i)
    · exact G.loopless.irrefl _
    · exact fun h => h rfl⟩

variable {V : Type*}

def liftRel (G : SimpleGraph V) (v : V) (port : Fin 3 ↪ Outside v) (M : G.Subgraph) :
    Vertex v → Vertex v → Prop
  | .inl x,.inl y => M.Adj x.val y.val
  | .inl x,.inr i => port i = x ∧ M.Adj v x.val
  | .inr i,.inl x => port i = x ∧ M.Adj v x.val
  | .inr i,.inr j => i ≠ j ∧ ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ M.Adj v (port k).val

/-- At each internal edge, use the predicate on the unique opposite base port. -/
def lift (G : SimpleGraph V) (v : V) (port : Fin 3 ↪ Outside v) (M : G.Subgraph) :
    (expand G v port).Subgraph where
  verts := Set.univ
  Adj := liftRel G v port M
  adj_sub := by
    rintro (x|i) (y|j) h
    · exact (show M.Adj x.val y.val from h).adj_sub
    · exact h.1
    · exact h.1
    · exact h.1
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨by
    rintro (x|i) (y|j) h <;> simp only [liftRel] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · obtain ⟨ne,k,ki,kj,matchPort⟩ := h
      exact ⟨ne.symm,k,kj,ki,matchPort⟩⟩

theorem third_port : ∀ i j : Fin 3, i ≠ j → ∃! k : Fin 3, k ≠ i ∧ k ≠ j := by
  unfold ExistsUnique
  decide

theorem selected_port (G : SimpleGraph V) (v : V) (port : Fin 3 ↪ Outside v)
    (ports_ok : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i : Fin 3, port i = x)
    (M : G.Subgraph) (perfect : M.IsPerfectMatching) :
    ∃! i : Fin 3, M.Adj v (port i).val := by
  obtain ⟨y,edge,unique⟩ := Subgraph.isPerfectMatching_iff.mp perfect v
  let x : Outside v := ⟨y,edge.ne.symm⟩
  obtain ⟨i,hi⟩ := (ports_ok x).mp edge.adj_sub
  refine ⟨i,by change M.Adj v (port i).val; rw [hi]; exact edge,?_⟩
  intro j hj
  apply port.injective
  rw [hi]
  exact Subtype.ext (unique _ hj)

theorem lift_perfect (G : SimpleGraph V) (v : V) (port : Fin 3 ↪ Outside v)
    (ports_ok : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i : Fin 3, port i = x)
    (M : G.Subgraph) (perfect : M.IsPerfectMatching) : (lift G v port M).IsPerfectMatching := by
  apply Subgraph.isPerfectMatching_iff.mpr
  rintro (x|i)
  · obtain ⟨y,xy,unique⟩ := Subgraph.isPerfectMatching_iff.mp perfect x.val
    by_cases atV : y = v
    · subst y
      obtain ⟨i,hi⟩ := (ports_ok x).mp xy.adj_sub.symm
      refine ⟨.inr i,⟨hi,xy.symm⟩,?_⟩
      rintro (z|j) other
      · exact (z.property (unique z.val other)).elim
      · exact congrArg Sum.inr (port.injective (other.1.trans hi.symm))
    · let y' : Outside v := ⟨y,atV⟩
      refine ⟨.inl y',xy,?_⟩
      rintro (z|j) other
      · exact congrArg Sum.inl (Subtype.ext (unique z.val other))
      · exact (atV (unique v other.2.symm).symm).elim
  · obtain ⟨k,used,only⟩ := selected_port G v port ports_ok M perfect
    by_cases own : i=k
    · subst i
      refine ⟨.inl (port k),⟨rfl,used⟩,?_⟩
      rintro (z|j) other
      · exact congrArg Sum.inl other.1.symm
      · obtain ⟨_,l,lk,_,hl⟩ := other
        exact (lk (only l hl)).elim
    · obtain ⟨j,⟨ji,jk⟩,last⟩ := third_port i k own
      refine ⟨.inr j,⟨Ne.symm ji,k,Ne.symm own,Ne.symm jk,used⟩,?_⟩
      rintro (z|l) other
      · have matchI : M.Adj v (port i).val := by rw [other.1]; exact other.2
        exact (own (only i matchI)).elim
      · obtain ⟨il,m,_,ml,hm⟩ := other
        have mk := only m hm
        exact congrArg Sum.inr (last l ⟨il.symm,fun eq => ml (mk.trans eq.symm)⟩)

/-- The base edge for an expanded adjacency works simultaneously for every base subgraph. -/
theorem project_adj (G : SimpleGraph V) (v : V) (port : Fin 3 ↪ Outside v)
    (ports_ok : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i : Fin 3, port i = x)
    (a b : Vertex v) (edge : (expand G v port).Adj a b) :
    ∃ x y : V, G.Adj x y ∧ ∀ M : G.Subgraph, (lift G v port M).Adj a b ↔ M.Adj x y := by
  rcases a with x|i <;> rcases b with y|j
  · exact ⟨x.val,y.val,edge,fun _ => Iff.rfl⟩
  · have link : port j = x := edge
    refine ⟨v,x.val,(ports_ok x).mpr ⟨j,link⟩,?_⟩
    exact fun _ => ⟨And.right,fun h => ⟨link,h⟩⟩
  · have link : port i = y := edge
    refine ⟨v,y.val,(ports_ok y).mpr ⟨i,link⟩,?_⟩
    exact fun _ => ⟨And.right,fun h => ⟨link,h⟩⟩
  · have ne : i ≠ j := edge
    obtain ⟨k,⟨ki,kj⟩,only⟩ := third_port i j ne
    refine ⟨v,(port k).val,(ports_ok (port k)).mpr ⟨k,rfl⟩,?_⟩
    intro M
    constructor
    · rintro ⟨_,l,li,lj,used⟩
      have eq := only l ⟨li,lj⟩
      exact eq ▸ used
    · exact fun h => ⟨ne,k,ki,kj,h⟩

theorem project_edge (G : SimpleGraph V) (v : V) (port : Fin 3 ↪ Outside v)
    (ports_ok : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i : Fin 3, port i = x)
    (e : Sym2 (Vertex v)) (edge : e ∈ (expand G v port).edgeSet) :
    ∃ t ∈ G.edgeSet, ∀ M : G.Subgraph, e ∈ (lift G v port M).edgeSet ↔ t ∈ M.edgeSet := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨x,y,h,all⟩ := project_adj G v port ports_ok a b edge
    exact ⟨s(x,y),h,all⟩

end TriangleLift
