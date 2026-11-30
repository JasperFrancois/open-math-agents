import notes.Erdos559.SteinerLayerCuts

/-!
# Multiplicity of an ambient edge across unthinned matching layers

For each unordered edge, project the selected tagged cells that contain it
to their layer indices. Disjoint blocks make this projection injective: an
edge can belong to at most one bipartite pool in any one layer. Edges shared
by different layers contribute once for each such layer.

This is the deterministic input to the repeated-edge estimate of
Draganić–Petrova, *Size-Ramsey numbers of graphs with maximum degree three*,
Lemma 5.20, https://arxiv.org/abs/2207.05048.
-/

open Finset SimpleGraph SteinerBipartiteCells SteinerLayerCoupling
open scoped Classical

namespace SteinerLayerMultiplicity

variable {I J V : Type*}

noncomputable def candidates (W : I → J → Finset V) (L : Finset I)
    (labels : I → Finset J) (e : Sym2 V) : Finset (I × Finset J) :=
  (cells L labels).filter fun z => e ∈ pool (W z.1) z.2

noncomputable def layerGraph (W : I → J → Finset V) (A : Finset (I × Finset J)) (i : I) :
    SimpleGraph V :=
  SteinerLayerCuts.graph W (A.filter fun z => z.1 = i)

noncomputable def hits [Fintype V] (W : I → J → Finset V) (L : Finset I)
    (A : Finset (I × Finset J)) (e : Sym2 V) : Finset I :=
  L.filter fun i => e ∈ (layerGraph W A i).edgeFinset

/-- Edges present in at least two unthinned layer graphs. -/
noncomputable def repeatedEdges [Fintype V] (W : I → J → Finset V) (L : Finset I)
    (A : Finset (I × Finset J)) : Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset.filter fun e => 2 ≤ (hits W L A e).card

theorem candidates_injective (W : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint (W i))
    (e : Sym2 V) : Set.InjOn Prod.fst (candidates W L labels e : Set (I × Finset J)) := by
  rintro ⟨i,P⟩ hi ⟨j,Q⟩ hj eq
  change i=j at eq
  subst j
  obtain ⟨ci,ep⟩ := Finset.mem_filter.mp hi
  obtain ⟨cj,eq⟩ := Finset.mem_filter.mp hj
  obtain ⟨mem,hp⟩ := (mem_cells L labels (i,P)).mp ci
  obtain ⟨_,hq⟩ := (mem_cells L labels (i,Q)).mp cj
  have pq : P = Q := by
    by_contra ne
    exact Finset.disjoint_left.mp (pairwise_disjoint (W i) (labels i) (matching i mem) hp hq ne) ep eq
  exact congrArg (Prod.mk i) pq

theorem candidates_card_le (W : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint (W i))
    (e : Sym2 V) : (candidates W L labels e).card ≤ L.card := by
  apply Finset.card_le_card_of_injOn Prod.fst _ (candidates_injective W L labels matching e)
  intro z hz
  exact ((mem_cells L labels z).mp (Finset.mem_filter.mp hz).1).1

theorem mem_layer [Fintype V] (W : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (A : Finset (I × Finset J)) (sub : A ⊆ cells L labels) (i : I) (e : Sym2 V) :
    e ∈ (layerGraph W A i).edgeFinset ↔
      ∃ z ∈ A, z.1 = i ∧ e ∈ pool (W z.1) z.2 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    constructor
    · intro he
      obtain ⟨selected,_⟩ := (layerGraph W A i).mem_edgeFinset.mp he
      obtain ⟨z,hz,hxy⟩ := Finset.mem_biUnion.mp selected
      obtain ⟨ha,zi⟩ := Finset.mem_filter.mp hz
      exact ⟨z,ha,zi,hxy⟩
    · rintro ⟨z,ha,zi,hxy⟩
      obtain ⟨_,pair⟩ := (mem_cells L labels z).mp (sub ha)
      have good : s(x,y) ∈ (eligibleGraph (W z.1) (labels z.1)).edgeFinset := by
        rw [←union_eq_eligible]
        exact Finset.mem_biUnion.mpr ⟨z.2,pair,hxy⟩
      have adjacent : (eligibleGraph (W z.1) (labels z.1)).Adj x y :=
        (eligibleGraph (W z.1) (labels z.1)).mem_edgeFinset.mp good
      have ne := adjacent.ne
      refine (layerGraph W A i).mem_edgeFinset.mpr ⟨?_,ne⟩
      exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_filter.mpr ⟨ha,zi⟩,hxy⟩

/-- Forgetting the block-pair coordinate produces exactly the layers whose
ambient graph contains the given edge. -/
theorem hit_image [Fintype V] (W : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (A : Finset (I × Finset J)) (sub : A ⊆ cells L labels) (e : Sym2 V) :
    (A ∩ candidates W L labels e).image Prod.fst = hits W L A e := by
  ext i
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ha,hc⟩ := Finset.mem_inter.mp hz
    obtain ⟨valid,pe⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨((mem_cells L labels z).mp valid).1,
      (mem_layer W L labels A sub z.1 e).mpr ⟨z,ha,rfl,pe⟩⟩
  · intro h
    obtain ⟨_,edge⟩ := Finset.mem_filter.mp h
    obtain ⟨z,ha,zi,pe⟩ := (mem_layer W L labels A sub i e).mp edge
    exact Finset.mem_image.mpr ⟨z,Finset.mem_inter.mpr
      ⟨ha,Finset.mem_filter.mpr ⟨sub ha,pe⟩⟩,zi⟩

theorem hits_card [Fintype V] (W : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint (W i))
    (A : Finset (I × Finset J)) (sub : A ⊆ cells L labels) (e : Sym2 V) :
    (hits W L A e).card = (A ∩ candidates W L labels e).card := by
  rw [←hit_image W L labels A sub e]
  exact Finset.card_image_of_injOn ((candidates_injective W L labels matching e).mono
    (fun z hz => (Finset.mem_inter.mp hz).2))

theorem mem_repeated_iff [Fintype V] (W : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint (W i))
    (A : Finset (I × Finset J)) (sub : A ⊆ cells L labels) (e : Sym2 V)
    (edge : e ∈ (⊤ : SimpleGraph V).edgeFinset) :
    e ∈ repeatedEdges W L A ↔ 2 ≤ (A ∩ candidates W L labels e).card := by
  simp only [repeatedEdges, Finset.mem_filter, edge, true_and, hits_card W L labels matching A sub e]

end SteinerLayerMultiplicity