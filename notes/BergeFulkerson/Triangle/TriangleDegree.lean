import TriangleLift
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Order and degrees under vertex-to-triangle expansion

Labelling the three neighbours of a vertex produces the expansion used for
the matching lift. It adds two vertices, preserves each outside degree,
and gives all three vertices of the new triangle degree three.
-/

open SimpleGraph TriangleLift
open scoped Classical

namespace TriangleDegree
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)

theorem ports_of_degree (degree : G.degree v = 3) :
    ∃ port : Fin 3 ↪ Outside v, ∀ x : Outside v, G.Adj v x.val ↔ ∃ i, port i = x := by
  let e : G.neighborSet v ≃ Fin 3 :=
    Fintype.equivFinOfCardEq ((G.card_neighborSet_eq_degree v).trans degree)
  let port : Fin 3 ↪ Outside v := {
    toFun := fun i => ⟨(e.symm i).val,(e.symm i).property.ne.symm⟩
    inj' := by
      intro i j h
      exact e.symm.injective (Subtype.ext (congrArg (fun z : Outside v => z.val) h)) }
  refine ⟨port,fun x => ⟨?_,?_⟩⟩
  · intro hx
    refine ⟨e ⟨x.val,hx⟩,Subtype.ext ?_⟩
    change (e.symm (e ⟨x.val,hx⟩)).val = x.val
    rw [e.symm_apply_apply]
  · rintro ⟨i,rfl⟩
    exact (e.symm i).property

theorem order : Fintype.card (Vertex v) = Fintype.card V + 2 := by
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have one : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
  have outside : Fintype.card (Outside v) = Fintype.card V-1 := by
    simpa only [one] using Fintype.card_subtype_compl (fun x : V => x=v)
  change Fintype.card (Outside v ⊕ Fin 3) = _
  rw [Fintype.card_sum,outside,Fintype.card_fin]
  omega

variable (port : Fin 3 ↪ Outside v)
variable (ports : ∀ x : Outside v, G.Adj v x.val ↔ ∃ i, port i = x)

noncomputable def outsideNeighbors (x : Outside v) :
    (expand G v port).neighborSet (.inl x) ≃ G.neighborSet x.val := by
  let f (z : (expand G v port).neighborSet (.inl x)) : G.neighborSet x.val := by
    rcases z with ⟨y|i,hy⟩
    · exact ⟨y.val,hy⟩
    · exact ⟨v,((ports x).mpr ⟨i,hy⟩).symm⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨y|i,hy⟩ ⟨w|j,hw⟩ eq
    · have h : y.val=w.val := congrArg (fun z : G.neighborSet x.val => z.val) eq
      exact Subtype.ext (congrArg Sum.inl (Subtype.ext h))
    · exact (y.property (congrArg (fun z : G.neighborSet x.val => z.val) eq)).elim
    · exact (w.property (congrArg (fun z : G.neighborSet x.val => z.val) eq.symm)).elim
    · have h := port.injective ((show port i=x from hy).trans (show port j=x from hw).symm)
      subst j
      rfl
  · rintro ⟨y,hy⟩
    by_cases h : y=v
    · subst y
      obtain ⟨i,hi⟩ := (ports x).mp (G.adj_symm hy)
      exact ⟨⟨.inr i,hi⟩,rfl⟩
    · exact ⟨⟨.inl ⟨y,h⟩,hy⟩,rfl⟩

noncomputable def portNeighbors (i : Fin 3) :
    (expand G v port).neighborSet (.inr i) ≃ Fin 3 := by
  let f (z : (expand G v port).neighborSet (.inr i)) : Fin 3 :=
    match z.val with | .inl _ => i | .inr j => j
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨x|a,hx⟩ ⟨y|b,hy⟩ eq
    · have h : x=y := (show port i=x from hx).symm.trans (show port i=y from hy)
      exact Subtype.ext (congrArg Sum.inl h)
    · exact (hy (show i=b from eq)).elim
    · exact (hx (show a=i from eq).symm).elim
    · have h : a=b := eq
      subst b
      rfl
  · intro j
    by_cases h : i=j
    · subst j
      exact ⟨⟨.inl (port i),rfl⟩,rfl⟩
    · exact ⟨⟨.inr j,h⟩,rfl⟩

include ports in
theorem cubic (base : ∀ x, G.degree x = 3) : ∀ x, (expand G v port).degree x = 3 := by
  rintro (x|i)
  · rw [←SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr (outsideNeighbors G v port ports x),
      G.card_neighborSet_eq_degree,base]
  · rw [←SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr (portNeighbors G v port i),Fintype.card_fin]

end TriangleDegree
