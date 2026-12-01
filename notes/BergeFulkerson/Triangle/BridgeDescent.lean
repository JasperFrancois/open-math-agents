import TriangleLift
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Cycle

/-!
# Bridgelessness descends under contraction of an expanded triangle

Each original edge has exactly one non-triangle lift, as an unordered edge.
After deleting that lift, walks project to reachability after deleting the
original edge: a triangle step becomes equality and all other steps survive.
No finiteness or cubicity assumption is needed.
-/

open SimpleGraph TriangleLift

namespace BridgeDescent

variable {V : Type*}

def contract (v : V) : Vertex v → V := Sum.elim Subtype.val (fun _ => v)

theorem lift_edge {G : SimpleGraph V} {v : V} (port : Fin 3 ↪ Outside v)
    (ports_ok : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i : Fin 3, port i = x)
    {x y : V} (edge : G.Adj x y) :
    ∃ a b : Vertex v, (expand G v port).Adj a b ∧ contract v a = x ∧ contract v b = y := by
  by_cases xv : x = v
  · subst x
    let y' : Outside v := ⟨y,edge.ne.symm⟩
    obtain ⟨i,hi⟩ := (ports_ok y').mp edge
    exact ⟨.inr i,.inl y',hi,rfl,rfl⟩
  · by_cases yv : y = v
    · subst y
      let x' : Outside v := ⟨x,xv⟩
      obtain ⟨i,hi⟩ := (ports_ok x').mp edge.symm
      exact ⟨.inl x',.inr i,hi,rfl,rfl⟩
    · exact ⟨.inl ⟨x,xv⟩,.inl ⟨y,yv⟩,edge,rfl,rfl⟩

theorem surviving_adj {G : SimpleGraph V} {v : V} (port : Fin 3 ↪ Outside v)
    (ports_ok : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i : Fin 3, port i = x)
    {a b : Vertex v} (edge : (expand G v port).Adj a b) (ne : contract v a ≠ contract v b) :
    G.Adj (contract v a) (contract v b) := by
  cases a with
  | inl x =>
    cases b with
    | inl y => exact edge
    | inr j => exact ((ports_ok x).mpr ⟨j,edge⟩).symm
  | inr i =>
    cases b with
    | inl y => exact (ports_ok y).mpr ⟨i,edge⟩
    | inr j => exact (ne rfl).elim

private theorem first_endpoint {G : SimpleGraph V} {v : V} {port : Fin 3 ↪ Outside v}
    {a b c d : Vertex v} (ab : (expand G v port).Adj a b) (cd : (expand G v port).Adj c d)
    (ne : contract v a ≠ contract v b)
    (ac : contract v a = contract v c) (bd : contract v b = contract v d) : a = c := by
  cases a with
  | inl x =>
    cases c with
    | inl y => exact congrArg Sum.inl (Subtype.ext ac)
    | inr j => exact (x.property ac).elim
  | inr i =>
    cases c with
    | inl y => exact (y.property ac.symm).elim
    | inr j =>
      cases b with
      | inr k => exact (ne rfl).elim
      | inl x =>
        cases d with
        | inr k => exact (x.property bd).elim
        | inl y =>
          have xy : x = y := Subtype.ext bd
          have pi : port i = x := ab
          have pj : port j = y := cd
          exact congrArg Sum.inr (port.injective (pi.trans (xy.trans pj.symm)))

theorem unique_edge_lift {G : SimpleGraph V} {v : V} {port : Fin 3 ↪ Outside v}
    {a b c d : Vertex v} (ab : (expand G v port).Adj a b) (cd : (expand G v port).Adj c d)
    (ne : contract v a ≠ contract v b)
    (same : s(contract v a, contract v b) = s(contract v c, contract v d)) :
    s(a,b) = s(c,d) := by
  apply Sym2.eq_iff.mpr
  rcases Sym2.eq_iff.mp same with ⟨ac,bd⟩ | ⟨ad,bc⟩
  · exact Or.inl ⟨first_endpoint ab cd ne ac bd,first_endpoint ab.symm cd.symm ne.symm bd ac⟩
  · exact Or.inr ⟨first_endpoint ab cd.symm ne ad bc,first_endpoint ab.symm cd ne.symm bc ad⟩

theorem project_deleted_reachable {G : SimpleGraph V} {v : V} (port : Fin 3 ↪ Outside v)
    (ports_ok : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i : Fin 3, port i = x)
    {a b : Vertex v} (ab : (expand G v port).Adj a b) {u w : Vertex v}
    (path : ((expand G v port).deleteEdges {s(a,b)}).Reachable u w) :
    (G.deleteEdges {s(contract v a,contract v b)}).Reachable (contract v u) (contract v w) := by
  have step {c d : Vertex v} (h : ((expand G v port).deleteEdges {s(a,b)}).Adj c d) :
      (G.deleteEdges {s(contract v a,contract v b)}).Reachable (contract v c) (contract v d) := by
    obtain ⟨cd,notRemoved⟩ := SimpleGraph.deleteEdges_adj.mp h
    by_cases same : contract v c = contract v d
    · rw [same]
    · apply SimpleGraph.Adj.reachable
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨surviving_adj port ports_ok cd same,?_⟩
      intro spoiled
      exact notRemoved (Set.mem_singleton_iff.mpr (unique_edge_lift cd ab same (Set.mem_singleton_iff.mp spoiled)))
  obtain ⟨walk⟩ := path
  induction walk with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons h _ ih => exact (step h).trans ih

theorem bridgeless_descends {V : Type*} (G : SimpleGraph V) (v : V) (port : Fin 3 ↪ Outside v)
    (ports_ok : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i : Fin 3, port i = x)
    (up : (expand G v port).IsBridgeless) : G.IsBridgeless := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨a,b,ab,hx,hy⟩ := lift_edge port ports_ok (show G.Adj x y from he)
    have no := up s(a,b) ab
    have path : ((expand G v port).deleteEdges {s(a,b)}).Reachable a b := by
      by_contra broken
      exact no (SimpleGraph.isBridge_iff.mpr broken)
    have downstairs := project_deleted_reachable port ports_ok ab path
    rw [hx,hy] at downstairs
    exact fun bridge => (SimpleGraph.isBridge_iff.mp bridge) downstairs

/-- Transport bridgelessness back along any graph isomorphism. -/
theorem bridgeless_of_iso {X Y : Type*} {H : SimpleGraph X} {K : SimpleGraph Y}
    (e : H ≃g K) (hk : K.IsBridgeless) : H.IsBridgeless := by
  intro f hf
  induction f using Sym2.inductionOn with
  | _ x y =>
    have xy : H.Adj x y := hf
    have eAdj : K.Adj (e x) (e y) := e.toHom.map_rel' xy
    have reach : (K.deleteEdges {s(e x,e y)}).Reachable (e x) (e y) := by
      by_contra unreached
      exact hk s(e x,e y) eAdj (SimpleGraph.isBridge_iff.mpr unreached)
    let back : (K.deleteEdges {s(e x,e y)}) →g (H.deleteEdges {s(x,y)}) :=
      { toFun := e.symm
        map_rel' := by
          intro a b h
          obtain ⟨ab,kept⟩ := SimpleGraph.deleteEdges_adj.mp h
          apply SimpleGraph.deleteEdges_adj.mpr
          refine ⟨e.symm.toHom.map_rel' ab,?_⟩
          intro deleted
          apply kept
          apply Set.mem_singleton_iff.mpr
          have bad := congrArg (Sym2.map e) (Set.mem_singleton_iff.mp deleted)
          simpa using bad }
    have projected := reach.map back
    change (H.deleteEdges {s(x,y)}).Reachable (e.symm (e x)) (e.symm (e y)) at projected
    have path : (H.deleteEdges {s(x,y)}).Reachable x y := by simpa using projected
    exact fun bridge => (SimpleGraph.isBridge_iff.mp bridge) path

end BridgeDescent
