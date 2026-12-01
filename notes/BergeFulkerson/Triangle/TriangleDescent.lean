import TriangleLift
import Mathlib.Data.Fintype.EquivFin

/-!
# Descending a three-matching cover through a triangle

Covering the three internal triangle edges by three matchings forces each
matching to contain an internal edge. The two endpoints it uses cannot meet
a spoke, so at most one spoke in that matching survives at the contracted
vertex. This proves descent for ordinary matchings. On a cubic base, every
member of a three-matching cover is automatically perfect.
-/

open SimpleGraph TriangleLift

namespace TriangleDescent

variable {V : Type*}

def collapse (v : V) : Vertex v → V := Sum.elim Subtype.val (fun _ => v)

private theorem edge_projects {G : SimpleGraph V} {v : V} (port : Fin 3 ↪ Outside v)
    (ports_ok : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i : Fin 3, port i = x)
    {a b : Vertex v} (h : (expand G v port).Adj a b) (ne : collapse v a ≠ collapse v b) :
    G.Adj (collapse v a) (collapse v b) := by
  cases a with
  | inl x =>
    cases b with
    | inl y => exact h
    | inr j => exact ((ports_ok x).mpr ⟨j,h⟩).symm
  | inr i =>
    cases b with
    | inl y => exact (ports_ok y).mpr ⟨i,h⟩
    | inr j => exact (ne rfl).elim

private theorem edge_lifts {G : SimpleGraph V} {v : V} (port : Fin 3 ↪ Outside v)
    (ports_ok : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i : Fin 3, port i = x)
    {x y : V} (hxy : G.Adj x y) :
    ∃ a b : Vertex v, (expand G v port).Adj a b ∧ collapse v a = x ∧ collapse v b = y := by
  by_cases xv : x = v
  · subst x
    let y' : Outside v := ⟨y,hxy.ne.symm⟩
    obtain ⟨i,hi⟩ := (ports_ok y').mp hxy
    exact ⟨.inr i,.inl y',hi,rfl,rfl⟩
  · by_cases yv : y = v
    · subst y
      let x' : Outside v := ⟨x,xv⟩
      obtain ⟨i,hi⟩ := (ports_ok x').mp hxy.symm
      exact ⟨.inl x',.inr i,hi,rfl,rfl⟩
    · exact ⟨.inl ⟨x,xv⟩,.inl ⟨y,yv⟩,hxy,rfl,rfl⟩

def Projects {G : SimpleGraph V} {v : V} {port : Fin 3 ↪ Outside v}
    (N : (expand G v port).Subgraph) (x y : V) : Prop :=
  x ≠ y ∧ ∃ a b : Vertex v, N.Adj a b ∧ collapse v a = x ∧ collapse v b = y

def project {G : SimpleGraph V} {v : V} (port : Fin 3 ↪ Outside v)
    (ports_ok : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i : Fin 3, port i = x)
    (N : (expand G v port).Subgraph) : G.Subgraph where
  verts := {x | ∃ y, Projects N x y}
  Adj := Projects N
  adj_sub := by
    rintro x y ⟨ne,a,b,ab,rfl,rfl⟩
    exact edge_projects port ports_ok (N.adj_sub ab) ne
  edge_vert := fun {x y} h => ⟨y,h⟩
  symm := ⟨by
    rintro x y ⟨ne,a,b,ab,hx,hy⟩
    exact ⟨ne.symm,b,a,N.adj_symm ab,hy,hx⟩⟩

/-- Each matching contains a triangle edge, since distinct triangle edges
cannot occur together in the same matching. -/
theorem triangle_edge_for_each {G : SimpleGraph V} {v : V} {port : Fin 3 ↪ Outside v}
    (M : Fin 3 → (expand G v port).Subgraph) (hm : ∀ i, (M i).IsMatching)
    (cover : ∀ e ∈ (expand G v port).edgeSet, ∃ i, e ∈ (M i).edgeSet)
    (k : Fin 3) : ∃ a b : Fin 3, (M k).Adj (.inr a) (.inr b) := by
  have get (a b : Fin 3) (hne : a ≠ b) : ∃ j, (M j).Adj (.inr a) (.inr b) :=
    cover s(Sum.inr a,Sum.inr b) hne
  obtain ⟨i,e01⟩ := get 0 1 (by decide)
  obtain ⟨j,e02⟩ := get 0 2 (by decide)
  obtain ⟨l,e12⟩ := get 1 2 (by decide)
  have ij : i ≠ j := by
    rintro rfl
    exact (by decide : (1:Fin 3) ≠ 2) (Sum.inr.inj ((hm i).eq_of_adj_left e01 e02))
  have il : i ≠ l := by
    rintro rfl
    exact (by decide : (0:Fin 3) ≠ 2) (Sum.inr.inj ((hm i).eq_of_adj_left ((M i).adj_symm e01) e12))
  have jl : j ≠ l := by
    rintro rfl
    exact (by decide : (0:Fin 3) ≠ 1) (Sum.inr.inj ((hm j).eq_of_adj_right e02 e12))
  have exhaust : ∀ x y z k : Fin 3, x ≠ y → x ≠ z → y ≠ z → k=x ∨ k=y ∨ k=z := by decide
  rcases exhaust i j l k ij il jl with rfl | rfl | rfl
  · exact ⟨0,1,e01⟩
  · exact ⟨0,2,e02⟩
  · exact ⟨1,2,e12⟩

/-- Collapsing the triangle is injective on the matched vertices that have
a matched edge with distinct images. -/
private theorem collapse_injective_on_surviving {G : SimpleGraph V} {v : V} {port : Fin 3 ↪ Outside v}
    {N : (expand G v port).Subgraph} (hm : N.IsMatching) {i j : Fin 3} (ij : N.Adj (.inr i) (.inr j))
    {a b c d : Vertex v} (ab : N.Adj a b) (cd : N.Adj c d)
    (nb : collapse v a ≠ collapse v b) (nd : collapse v c ≠ collapse v d)
    (same : collapse v a = collapse v c) : a = c := by
  have apart (k : Fin 3) (u : Vertex v) (ku : N.Adj (.inr k) u)
      (ne : collapse v (.inr k) ≠ collapse v u) : k ≠ i ∧ k ≠ j := by
    constructor
    · rintro rfl
      have h := hm.eq_of_adj_left ij ku
      have projected := congrArg (collapse v) h
      exact ne projected
    · rintro rfl
      have h := hm.eq_of_adj_left (N.adj_symm ij) ku
      have projected := congrArg (collapse v) h
      exact ne projected
  cases a with
  | inl x =>
    cases c with
    | inl y => exact congrArg Sum.inl (Subtype.ext same)
    | inr k => exact (x.property same).elim
  | inr k =>
    cases c with
    | inl y => exact (y.property same.symm).elim
    | inr l =>
      have third : ∀ i j k l : Fin 3, i≠j → k≠i → k≠j → l≠i → l≠j → k=l := by decide
      have ak := apart k b ab nb
      have al := apart l d cd nd
      exact congrArg Sum.inr (third i j k l (N.adj_sub ij) ak.1 ak.2 al.1 al.2)

theorem project_isMatching {G : SimpleGraph V} {v : V} (port : Fin 3 ↪ Outside v)
    (ports_ok : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i : Fin 3, port i = x)
    {N : (expand G v port).Subgraph} (hm : N.IsMatching)
    (internal : ∃ i j : Fin 3, N.Adj (.inr i) (.inr j)) : (project port ports_ok N).IsMatching := by
  obtain ⟨i,j,ij⟩ := internal
  rintro x ⟨y,hy⟩
  refine ⟨y,hy,?_⟩
  rintro z ⟨xz,c,d,cd,hc,hd⟩
  obtain ⟨xy,a,b,ab,ha,hb⟩ := hy
  have ac := collapse_injective_on_surviving hm ij ab cd
    (by simpa only [ha,hb] using xy) (by simpa only [hc,hd] using xz) (ha.trans hc.symm)
  subst c
  exact hd.symm.trans ((congrArg (collapse v) (hm.eq_of_adj_left cd ab)).trans hb)

theorem three_cover_descends {G : SimpleGraph V} {v : V} (port : Fin 3 ↪ Outside v)
    (ports_ok : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i : Fin 3, port i = x)
    (M : Fin 3 → (expand G v port).Subgraph) (hm : ∀ i, (M i).IsMatching)
    (cover : ∀ e ∈ (expand G v port).edgeSet, ∃ i, e ∈ (M i).edgeSet) :
    ∃ T : Fin 3 → G.Subgraph, (∀ i, (T i).IsMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (T i).edgeSet := by
  refine ⟨fun i => project port ports_ok (M i),
    fun i => project_isMatching port ports_ok (hm i) (triangle_edge_for_each M hm cover i),?_⟩
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨a,b,ab,ha,hb⟩ := edge_lifts port ports_ok (show G.Adj x y from he)
    obtain ⟨i,hi⟩ := cover s(a,b) ab
    exact ⟨i,(show G.Adj x y from he).ne,a,b,hi,ha,hb⟩

/-- In a cubic graph, all three matchings of an ordinary three-cover span. -/
theorem perfect_of_cubic_cover [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cubic : ∀ v, G.degree v = 3) (M : Fin 3 → G.Subgraph) (hm : ∀ i, (M i).IsMatching)
    (cover : ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet) (i : Fin 3) :
    (M i).IsPerfectMatching := by
  classical
  refine ⟨hm i,?_⟩
  intro x
  let c (y : G.neighborFinset x) : Fin 3 :=
    (cover s(x,y.val) ((G.mem_neighborFinset x y.val).mp y.prop)).choose
  have edge (y : G.neighborFinset x) : (M (c y)).Adj x y.val :=
    (cover s(x,y.val) ((G.mem_neighborFinset x y.val).mp y.prop)).choose_spec
  have inj : Function.Injective c := by
    intro a b eq
    have right : (M (c a)).Adj x b.val := eq ▸ edge b
    exact Subtype.ext ((hm (c a)).eq_of_adj_left (edge a) right)
  have card : Fintype.card (G.neighborFinset x) = Fintype.card (Fin 3) := by
    rw [Fintype.card_coe, G.card_neighborFinset_eq_degree, cubic x, Fintype.card_fin]
  obtain ⟨y,hy⟩ := ((Fintype.bijective_iff_injective_and_card c).mpr ⟨inj,card⟩).2 i
  have h := edge y
  rw [hy] at h
  exact (M i).edge_vert h

theorem three_perfect_cover_descends {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {v : V} (cubic : ∀ x, G.degree x = 3) (port : Fin 3 ↪ Outside v)
    (ports_ok : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i : Fin 3, port i = x)
    (M : Fin 3 → (expand G v port).Subgraph) (hm : ∀ i, (M i).IsMatching)
    (cover : ∀ e ∈ (expand G v port).edgeSet, ∃ i, e ∈ (M i).edgeSet) :
    ∃ T : Fin 3 → G.Subgraph, (∀ i, (T i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (T i).edgeSet := by
  obtain ⟨T,matchings,allEdges⟩ := three_cover_descends port ports_ok M hm cover
  exact ⟨T,perfect_of_cubic_cover G cubic T matchings allEdges,allEdges⟩

end TriangleDescent
