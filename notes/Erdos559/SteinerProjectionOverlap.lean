import notes.Erdos559.SteinerLayerMultiplicity
import notes.Erdos559.SteinerSubcutTransfer

/-!
# Projection of edges shared by several matching layers

The tagged outcome records one copy of an ambient edge for each layer in
which it survives. Projection keeps one copy in the simple graph. If every
ambient edge belongs to at most `d` active layers, projection discards at
most `(d-1) * |repeatedEdges|` marked copies. The bound holds simultaneously
for every suboutcome of the active pool and every set of marks.

This is the deterministic overlap count in Claim 7 of the proof of Lemma
5.23 in Draganić–Petrova, *Size-Ramsey numbers of graphs with maximum degree
three*, https://arxiv.org/abs/2207.05048.
-/

open SimpleGraph Finset SteinerLayerCoupling SteinerLayerMultiplicity SteinerMultipleExposure
open scoped Classical BigOperators

namespace SteinerProjectionOverlap

variable {V I J Q : Type*} [DecidableEq Q]

noncomputable def activePool (B : I → J → Finset V) (A : Finset (I × Finset J)) :
    Finset (I × Sym2 V) := A.biUnion (taggedPool B)

noncomputable def marked (D : Finset (I × Q)) (K : Finset Q) : Finset (I × Q) :=
  D.filter fun z => z.2 ∈ K

theorem seen_marked (D : Finset (I × Q)) (K : Finset Q) :
    seen (marked D K) = seen D ∩ K := by
  ext e
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨inD,inK⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨z,inD,rfl⟩,inK⟩
  · intro h
    obtain ⟨inD,inK⟩ := Finset.mem_inter.mp h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp inD
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,inK⟩,rfl⟩

theorem seen_activePool (B : I → J → Finset V) (A : Finset (I × Finset J)) :
    seen (activePool B A) = SteinerLayerCuts.selectedEdges B A := by
  ext e
  constructor
  · intro he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,hj,hz⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨j,hj,((mem_tagged _ _ z).mp hz).2⟩
  · intro he
    obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp he
    refine Finset.mem_image.mpr ⟨(j.1,e),Finset.mem_biUnion.mpr ⟨j,hj,?_⟩,rfl⟩
    exact (mem_tagged _ _ _).mpr ⟨rfl,h⟩

/-- Summing the fibre sizes charges at most `d-1` extra copies to each
exceptional edge. The lemma also applies for `d=0`. -/
theorem projection_bound (E : Finset (I × Q)) (repeated : Finset Q) (d : ℕ)
    (bound : ∀ e ∈ seen E, (E.filter (fun z => z.2=e)).card ≤ if e∈repeated then d else 1) :
    E.card ≤ (seen E).card + (d-1)*repeated.card := by
  let S := seen E
  have full : (E.filter fun z => z.2 ∈ S) = E :=
    Finset.filter_eq_self.mpr fun z hz => Finset.mem_image.mpr ⟨z,hz,rfl⟩
  have count : ∑ e∈S, (E.filter (fun z => z.2=e)).card = E.card := by
    exact (Finset.sum_card_fiberwise_eq_card_filter E S Prod.snd).trans (congrArg Finset.card full)
  have bonus : (∑ e∈S, if e∈repeated then d-1 else 0) = (S ∩ repeated).card*(d-1) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    simp
  calc
    _ = _ := count.symm
    _ ≤ ∑ e∈S, (1 + if e∈repeated then d-1 else 0) := by
      refine Finset.sum_le_sum fun e he => ?_
      have cap := bound e he
      by_cases hr : e∈repeated <;> simp only [hr,if_true,if_false] at cap ⊢ <;> omega
    _ = S.card + (S ∩ repeated).card*(d-1) := by rw [Finset.sum_add_distrib,bonus]; simp
    _ ≤ S.card + repeated.card*(d-1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)) _
    _ = _ := by rw [Nat.mul_comm repeated.card]

theorem tag_hits [Fintype V] (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (A : Finset (I × Finset J)) (sub : A ⊆ cells L labels) {z : I × Sym2 V}
    (inside : z ∈ activePool B A) : z.1 ∈ hits B L A z.2 := by
  obtain ⟨j,hj,part⟩ := Finset.mem_biUnion.mp inside
  obtain ⟨loc,edge⟩ := (mem_tagged _ _ z).mp part
  have used := ((mem_cells L labels j).mp (sub hj)).1
  exact Finset.mem_filter.mpr ⟨loc ▸ used, (mem_layer B L labels A sub _ _).mpr ⟨j,hj,loc.symm,edge⟩⟩

theorem fibre_le_hits [Fintype V] (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (A : Finset (I × Finset J)) (sub : A ⊆ cells L labels) (E : Finset (I × Sym2 V))
    (inside : E ⊆ activePool B A) (e : Sym2 V) :
    (E.filter fun z => z.2=e).card ≤ (hits B L A e).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨inE,loc⟩ := Finset.mem_filter.mp hz
    exact loc ▸ tag_hits B L labels A sub (inside inE)
  · intro z hz y hy eq
    exact Prod.ext eq ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hy).2.symm)

theorem marked_bounds [Fintype V] (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (A : Finset (I × Finset J)) (sub : A ⊆ cells L labels) (D : Finset (I × Sym2 V))
    (inside : D ⊆ activePool B A) (K : Finset (Sym2 V)) {d : ℕ}
    (cap : ∀ e : Sym2 V, (hits B L A e).card ≤ d) :
    (seen (marked D K)).card ≤ (marked D K).card ∧
    (marked D K).card ≤ (seen (marked D K)).card + (d-1)*(repeatedEdges B L A).card := by
  refine ⟨Finset.card_image_le, projection_bound _ _ _ ?_⟩
  intro e he
  have h := fibre_le_hits B L labels A sub (marked D K) ((Finset.filter_subset ..).trans inside) e
  by_cases repeated : e ∈ repeatedEdges B L A
  · simpa only [if_pos repeated] using h.trans (cap e)
  · rw [if_neg repeated]
    apply h.trans
    by_contra! twice
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < (hits B L A e).card)
    have edge : e ∈ (⊤ : SimpleGraph V).edgeFinset :=
      (SimpleGraph.edgeFinset_mono (show layerGraph B A i ≤ ⊤ from le_top)) (Finset.mem_filter.mp hi).2
    exact repeated (Finset.mem_filter.mpr ⟨edge,twice⟩)

theorem marked_cut_count [Fintype V] (D : Finset (I × Sym2 V)) (R : SimpleGraph V)
    (U W : Finset V) (disj : Disjoint U W) :
    (seen (marked D (CrossPairCount.across R U W))).card =
      ((R ⊓ fromEdgeSet (seen D : Set (Sym2 V))).interedges U W).card := by
  rw [seen_marked, RedCutStatistic.interedge_count R U W disj (seen D)]

theorem full_cut_count [Fintype V] (B : I → J → Finset V) (A : Finset (I × Finset J))
    (R : SimpleGraph V) (U W : Finset V) (disj : Disjoint U W) :
    (seen (marked (activePool B A) (CrossPairCount.across R U W))).card =
      ((R ⊓ SteinerLayerCuts.graph B A).interedges U W).card := by
  rw [marked_cut_count _ _ _ _ disj, seen_activePool]
  apply congrArg Finset.card
  exact congrArg (fun d => @SimpleGraph.interedges V (R ⊓ SteinerLayerCuts.graph B A) d U W) (Subsingleton.elim _ _)

end SteinerProjectionOverlap