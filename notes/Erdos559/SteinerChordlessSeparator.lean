import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

/-!
# Chordless paths through the sides of a separator

If two boundary vertices can be joined through either of two disjoint
connected sides, shortest paths through the two sides form a chordless
cycle unless the boundary vertices are already adjacent.
-/

open SimpleGraph
open scoped Classical

namespace SteinerChordlessSeparator

variable {V : Type*} {G : SimpleGraph V}

theorem head_edge {u v w : V} {p : G.Walk v w} (e : G.Adj u v)
    (short : (p.cons e).length = G.dist u w) {x : V} (hx : x ∈ p.support)
    (edge : G.Adj u x) : s(u,x) ∈ (p.cons e).edges := by
  let q := (p.cons e).takeUntil x (List.mem_of_mem_tail hx)
  have length : q.length = 1 :=
    (SimpleGraph.length_eq_dist_of_subwalk short (Walk.isSubwalk_takeUntil _ _)).trans
      (G.dist_eq_one_iff_adj.mpr edge)
  have first : q = (p.takeUntil x hx).cons e := Walk.takeUntil_cons hx edge.ne e
  have zero : (p.takeUntil x hx).length = 0 := by
    rw [first, Walk.length_cons] at length
    omega
  have same : v = x := Walk.exists_length_eq_zero_iff.mp ⟨p.takeUntil x hx,zero⟩
  subst x
  simp

/-- A geodesic in a simple graph is chordless. -/
theorem shortest_chordless {u v : V} (p : G.Walk u v) (short : p.length = G.dist u v) :
    p.IsChordless := by
  induction p with
  | nil =>
    apply Walk.isChordless_iff_forall_mem_edges.mpr
    intro x y hx hy e
    simp only [Walk.support_nil, List.mem_singleton] at hx hy
    exact (e.ne (hx.trans hy.symm)).elim
  | @cons u w v e p ih =>
    have shortTail := SimpleGraph.length_eq_dist_of_subwalk short (Walk.isSubwalk_cons p e)
    have chordlessTail := ih shortTail
    apply Walk.isChordless_iff_forall_mem_edges.mpr
    intro x y hx hy edge
    simp only [Walk.support_cons, List.mem_cons] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (edge.ne (hx.trans hy.symm)).elim
    · subst x
      exact head_edge e short hy edge
    · subst y
      rw [Sym2.eq_swap]
      exact head_edge e short hx edge.symm
    · rw [Walk.edges_cons]
      exact List.mem_cons_of_mem _ (chordlessTail.mem_edges hx hy edge)

theorem chordless_in_induce {S : Set V} {u v : S}
    (p : (G.induce S).Walk u v) (h : p.IsChordless) :
    (p.map (⟨Subtype.val, fun e => e⟩ : G.induce S →g G)).IsChordless := by
  let f : G.induce S →g G := ⟨Subtype.val, fun e => e⟩
  apply Walk.isChordless_iff_forall_mem_edges.mpr
  intro x y hx hy e
  change x ∈ (p.map f).support at hx
  change y ∈ (p.map f).support at hy
  rw [Walk.support_map] at hx hy
  obtain ⟨x',hx',eqx⟩ := List.mem_map.mp hx
  obtain ⟨y',hy',eqy⟩ := List.mem_map.mp hy
  have adj : (G.induce S).Adj x' y' := by
    change G.Adj (f x') (f y')
    rwa [eqx,eqy]
  change s(x,y) ∈ (p.map f).edges
  rw [Walk.edges_map]
  refine List.mem_map.mpr ⟨s(x',y'),h.mem_edges hx' hy' adj,?_⟩
  change s(f x',f y') = s(x,y)
  rw [eqx,eqy]

/-- Attach both endpoints to one connected side and take a shortest path
in the graph induced by that side and the endpoints. -/
theorem path_through (A : Set V) (connected : (G.induce A).Connected) {u v : V}
    (left : ∃ a ∈ A, G.Adj u a) (right : ∃ b ∈ A, G.Adj v b) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.IsChordless ∧
      ∀ x ∈ p.support, x ≠ u → x ≠ v → x ∈ A := by
  let S := A ∪ ({u,v} : Set V)
  let x : S := ⟨u,Or.inr (Set.mem_insert u _)⟩
  let y : S := ⟨v,Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  let i : G.induce A →g G.induce S := ⟨fun z => ⟨z.val,Or.inl z.property⟩,fun e => e⟩
  obtain ⟨a,ha,ua⟩ := left
  obtain ⟨b,hb,vb⟩ := right
  have reach : (G.induce S).Reachable x y := by
    obtain ⟨p⟩ := connected ⟨a,ha⟩ ⟨b,hb⟩
    have xa : (G.induce S).Adj x (i ⟨a,ha⟩) := ua
    have by' : (G.induce S).Adj (i ⟨b,hb⟩) y := vb.symm
    exact ⟨((p.map i).concat by').cons xa⟩
  obtain ⟨p,path,short⟩ := reach.exists_path_of_dist
  let f : G.induce S →g G := ⟨Subtype.val, fun e => e⟩
  refine ⟨p.map f, (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr path,
    chordless_in_induce p (shortest_chordless p short), ?_⟩
  intro z hz hzu hzv
  rw [Walk.support_map] at hz
  obtain ⟨w,_,eq⟩ := List.mem_map.mp hz
  have hzS : z ∈ S := by
    change w.val = z at eq
    exact eq ▸ w.property
  rcases hzS with inside | endpoints
  · exact inside
  · rcases Set.mem_insert_iff.mp endpoints with eq | hv
    · exact (hzu eq).elim
    · exact (hzv (Set.mem_singleton_iff.mp hv)).elim

theorem append_cycle (A B : Set V) (apart : Disjoint A B)
    (noEdges : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    {u v : V} {p : G.Walk u v} {q : G.Walk v u}
    (uv : u ≠ v) (nonedge : ¬ G.Adj u v)
    (pp : p.IsPath) (pq : q.IsPath) (cp : p.IsChordless) (cq : q.IsChordless)
    (insideA : ∀ x ∈ p.support, x ≠ u → x ≠ v → x ∈ A)
    (insideB : ∀ x ∈ q.support, x ≠ u → x ≠ v → x ∈ B) :
    (p.append q).IsCycle ∧ (p.append q).IsChordless := by
  have tails : p.support.tail.Disjoint q.support.tail := by
    intro z hzp hzq
    have awayP : z ≠ u := by
      intro same
      subst z
      have nd := pp.support_nodup
      rw [← p.cons_tail_support, List.nodup_cons] at nd
      exact nd.1 hzp
    have awayQ : z ≠ v := by
      intro same
      subst z
      have nd := pq.support_nodup
      rw [← q.cons_tail_support, List.nodup_cons] at nd
      exact nd.1 hzq
    exact Set.disjoint_left.mp apart
      (insideA z (List.mem_of_mem_tail hzp) awayP awayQ)
      (insideB z (List.mem_of_mem_tail hzq) awayP awayQ)
  have enough : 1 < p.length :=
    (p.reachable.one_lt_dist_of_ne_of_not_adj uv nonedge).trans_le (SimpleGraph.dist_le p)
  refine ⟨pp.isCycle_append pq tails (Or.inl enough), ?_⟩
  apply Walk.isChordless_iff_forall_mem_edges.mpr
  intro x y hx hy e
  rw [Walk.edges_append, List.mem_append]
  rcases (p.mem_support_append_iff q).mp hx with xp | xq <;>
    rcases (p.mem_support_append_iff q).mp hy with yp | yq
  · exact Or.inl (cp.mem_edges xp yp e)
  · by_cases xu : x = u
    · subst x
      exact Or.inr (cq.mem_edges q.end_mem_support yq e)
    by_cases xv : x = v
    · subst x
      exact Or.inr (cq.mem_edges q.start_mem_support yq e)
    by_cases yu : y = u
    · subst y
      exact Or.inl (cp.mem_edges xp p.start_mem_support e)
    by_cases yv : y = v
    · subst y
      exact Or.inl (cp.mem_edges xp p.end_mem_support e)
    exact (noEdges x (insideA x xp xu xv) y (insideB y yq yu yv) e).elim
  · by_cases xu : x = u
    · subst x
      exact Or.inl (cp.mem_edges p.start_mem_support yp e)
    by_cases xv : x = v
    · subst x
      exact Or.inl (cp.mem_edges p.end_mem_support yp e)
    by_cases yu : y = u
    · subst y
      exact Or.inr (cq.mem_edges xq q.end_mem_support e)
    by_cases yv : y = v
    · subst y
      exact Or.inr (cq.mem_edges xq q.start_mem_support e)
    exact (noEdges y (insideA y yp yu yv) x (insideB x xq xu xv) e.symm).elim
  · exact Or.inr (cq.mem_edges xq yq e)

def ChordalityBound (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ v (p : G.Walk v v), p.IsCycle → p.IsChordless → p.length ≤ L

/-- A separator with two full connected sides has diameter at most
half the chordality bound, measured in the original graph. -/
theorem separator_distance (A B : Set V)
    (connA : (G.induce A).Connected) (connB : (G.induce B).Connected)
    (apart : Disjoint A B) (noEdges : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    {L : ℕ} (hL : 2 ≤ L) (bound : ChordalityBound G L) {u v : V}
    (ua : ∃ a ∈ A, G.Adj u a) (va : ∃ a ∈ A, G.Adj v a)
    (ub : ∃ b ∈ B, G.Adj u b) (vb : ∃ b ∈ B, G.Adj v b) :
    G.dist u v ≤ L/2 := by
  by_cases same : u = v
  · simp [same]
  by_cases edge : G.Adj u v
  · rw [G.dist_eq_one_iff_adj.mpr edge]
    omega
  obtain ⟨p,pp,cp,tp⟩ := path_through A connA ua va
  obtain ⟨q,pq,cq,tq⟩ := path_through B connB vb ub
  have double := append_cycle A B apart noEdges same edge pp pq cp cq tp
    (fun x hx nu nv => tq x hx nv nu)
  have cycle := bound u (p.append q) double.1 double.2
  rw [Walk.length_append] at cycle
  have dp := SimpleGraph.dist_le p
  have dq : G.dist u v ≤ q.length := (G.dist_comm).trans_le (SimpleGraph.dist_le q)
  omega

end SteinerChordlessSeparator
