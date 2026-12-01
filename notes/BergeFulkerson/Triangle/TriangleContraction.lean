import TriangleDegree

/-!
# Contracting a triangle with three distinct attachments

Contract a labelled triangle to a vertex, leaving its three distinct outside neighbours
as ports. Expanding that vertex gives a graph isomorphic to the original graph.
For finite graphs the contraction removes two vertices and preserves cubicity.
-/

open SimpleGraph TriangleLift
open scoped Classical

namespace TriangleContraction

variable {V : Type*}

abbrev OutsideTriangle (t : Fin 3 ↪ V) := {x : V // x ∉ Set.range t}

/-- The vertices other than the contracted root are the original outside vertices. -/
def awayEquiv (α : Type*) : Outside (none : Option α) ≃ α where
  toFun
    | ⟨none, h⟩ => (h rfl).elim
    | ⟨some x, _⟩ => x
  invFun x := ⟨some x, Option.some_ne_none x⟩
  left_inv := by
    rintro ⟨_|x, h⟩
    · exact (h rfl).elim
    · rfl
  right_inv _ := rfl

variable (H : SimpleGraph V) (t : Fin 3 ↪ V) (port : Fin 3 ↪ OutsideTriangle t)

def ports : Fin 3 ↪ Outside (none : Option (OutsideTriangle t)) :=
  port.trans (awayEquiv (OutsideTriangle t)).symm.toEmbedding

def contractRel : Option (OutsideTriangle t) → Option (OutsideTriangle t) → Prop
  | none, none => False
  | none, some x => ∃ i, port i = x
  | some x, none => ∃ i, port i = x
  | some x, some y => H.Adj x.val y.val

def contract : SimpleGraph (Option (OutsideTriangle t)) where
  Adj := contractRel H t port
  symm := ⟨by
    rintro (_|x) (_|y) h
    · exact h
    · exact h
    · exact h
    · exact H.adj_symm h⟩
  loopless := ⟨by
    rintro (_|x)
    · exact id
    · exact H.loopless.irrefl x.val⟩

theorem ports_ok (x : Outside (none : Option (OutsideTriangle t))) :
    (contract H t port).Adj none x.val ↔ ∃ i, ports t port i = x := by
  obtain ⟨y, rfl⟩ := (awayEquiv (OutsideTriangle t)).symm.surjective x
  change (∃ i, port i = y) ↔ ∃ i, (awayEquiv _).symm (port i) = (awayEquiv _).symm y
  simp only [EmbeddingLike.apply_eq_iff_eq]

def vertexMap : Vertex (none : Option (OutsideTriangle t)) → V :=
  Sum.elim (fun x => ((awayEquiv _ x).val)) t

noncomputable def vertexEquiv : Vertex (none : Option (OutsideTriangle t)) ≃ V := by
  apply Equiv.ofBijective (vertexMap t)
  constructor
  · rintro (x|i) (y|j) eq
    · exact congrArg Sum.inl ((awayEquiv _).injective (Subtype.ext eq))
    · exact ((awayEquiv _ x).property ⟨j, eq.symm⟩).elim
    · exact ((awayEquiv _ y).property ⟨i, eq⟩).elim
    · exact congrArg Sum.inr (t.injective eq)
  · intro x
    by_cases hx : x ∈ Set.range t
    · obtain ⟨i, rfl⟩ := hx
      exact ⟨.inr i, rfl⟩
    · exact ⟨.inl ((awayEquiv _).symm ⟨x, hx⟩), rfl⟩

variable (triangle : ∀ i j, i ≠ j → H.Adj (t i) (t j))
variable (attachment : ∀ i (x : OutsideTriangle t), H.Adj (t i) x.val ↔ port i = x)

/-- Expanding the contracted vertex reconstructs both the labelled triangle and its attachments. -/
noncomputable def expandIso :
    expand (contract H t port) none (ports t port) ≃g H where
  __ := vertexEquiv t
  map_rel_iff' := by
    rintro (a|i) (b|j)
    · obtain ⟨x, rfl⟩ := (awayEquiv (OutsideTriangle t)).symm.surjective a
      obtain ⟨y, rfl⟩ := (awayEquiv (OutsideTriangle t)).symm.surjective b
      rfl
    · obtain ⟨x, rfl⟩ := (awayEquiv (OutsideTriangle t)).symm.surjective a
      change H.Adj x.val (t j) ↔ (awayEquiv _).symm (port j) = (awayEquiv _).symm x
      rw [H.adj_comm, attachment, EmbeddingLike.apply_eq_iff_eq]
    · obtain ⟨y, rfl⟩ := (awayEquiv (OutsideTriangle t)).symm.surjective b
      change H.Adj (t i) y.val ↔ (awayEquiv _).symm (port i) = (awayEquiv _).symm y
      rw [attachment, EmbeddingLike.apply_eq_iff_eq]
    · change H.Adj (t i) (t j) ↔ i ≠ j
      exact ⟨fun h hij => h.ne (congrArg t hij), triangle i j⟩

theorem order [Fintype V] :
    Fintype.card (Option (OutsideTriangle t)) + 2 = Fintype.card V := by
  have a := TriangleDegree.order (none : Option (OutsideTriangle t))
  have b := Fintype.card_congr (vertexEquiv t)
  simp only [← Nat.card_eq_fintype_card] at a b ⊢
  exact a.symm.trans b

/-- The three ports enumerate the neighbours of the contracted vertex. -/
noncomputable def rootNeighbors : Fin 3 ≃ (contract H t port).neighborSet none := by
  let f (i : Fin 3) : (contract H t port).neighborSet none := ⟨some (port i), ⟨i, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    exact port.injective (Option.some.inj (congrArg Subtype.val h))
  · rintro ⟨_|x, h⟩
    · exact (show False from h).elim
    · obtain ⟨i, rfl⟩ := (show ∃ i, port i = x from h)
      exact ⟨i, rfl⟩

theorem root_degree [Fintype V] : (contract H t port).degree none = 3 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_congr (rootNeighbors H t port).symm, Fintype.card_fin]

include triangle attachment in
theorem cubic [Fintype V] [DecidableRel H.Adj] (hH : ∀ x, H.degree x = 3) :
    ∀ x, (contract H t port).degree x = 3 := by
  rintro (_|x)
  · exact root_degree H t port
  · let z := (awayEquiv (OutsideTriangle t)).symm x
    let e := expandIso H t port triangle attachment
    have d := Fintype.card_congr
      ((TriangleDegree.outsideNeighbors (contract H t port) none (ports t port)
        (ports_ok H t port) z).symm.trans (e.mapNeighborSet (.inl z)))
    change Fintype.card ((contract H t port).neighborSet (some x)) =
      Fintype.card (H.neighborSet (e (.inl z))) at d
    simpa only [SimpleGraph.card_neighborSet_eq_degree, hH] using d

end TriangleContraction
