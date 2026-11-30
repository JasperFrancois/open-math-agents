import notes.Erdos559.SteinerLayerCoupling

/-!
# Cuts in the unthinned union of bipartite layers

The deterministic cut count for Lemma 5.19 of Draganić and Petrova,
*Size-Ramsey numbers of graphs with maximum degree three*
(https://arxiv.org/abs/2207.05048). Selecting a cell inserts its entire
complete bipartite edge pool into the ambient simple graph.

For disjoint vertex sets `U,W`, the ambient cut size is bounded by the sum of
the selected cell weights. Two layers can contribute the same ambient edge.
Counting with layer tags gives the deterministic total-weight cap
`|layers| * |U| * |W|`; the number of ambient edges from an individual
cell is at most `C²` for uniform block size `C`.
-/

open Finset SimpleGraph CrossPairCount SteinerBipartiteCells
open scoped BigOperators Classical

namespace SteinerLayerCuts

variable {I J V : Type*}

noncomputable def selectedEdges (B : I → J → Finset V) (A : Finset (I × Finset J)) :
    Finset (Sym2 V) :=
  A.biUnion fun z => pool (B z.1) z.2

noncomputable def graph (B : I → J → Finset V) (A : Finset (I × Finset J)) : SimpleGraph V :=
  fromEdgeSet (selectedEdges B A : Set (Sym2 V))

noncomputable def weight (B : I → J → Finset V) (U W : Finset V) (z : I × Finset J) : ℕ :=
  (pool (B z.1) z.2 ∩ across ⊤ U W).card

/-- The selected graph contains exactly the selected pool edges that lie in the cut. -/
theorem cut_edges (B : I → J → Finset V) (A : Finset (I × Finset J)) (U W : Finset V) :
    across (graph B A) U W = selectedEdges B A ∩ across ⊤ U W := by
  ext e
  constructor
  · intro he
    obtain ⟨x,hx,y,hy,red,rfl⟩ := (mem_across _ _ _ _).mp he
    obtain ⟨inside,ne⟩ := red
    exact Finset.mem_inter.mpr ⟨inside,(mem_across ⊤ U W _).mpr ⟨x,hx,y,hy,ne,rfl⟩⟩
  · intro he
    obtain ⟨inside,edge⟩ := Finset.mem_inter.mp he
    obtain ⟨x,hx,y,hy,ne,rfl⟩ := (mem_across ⊤ U W _).mp edge
    exact (mem_across _ _ _ _).mpr ⟨x,hx,y,hy,⟨inside,ne⟩,rfl⟩

theorem selected_cut_le (B : I → J → Finset V) (A : Finset (I × Finset J)) (U W : Finset V)
    (disj : Disjoint U W) :
    ((graph B A).interedges U W).card ≤ ∑ z ∈ A, weight B U W z := by
  calc
    _ = (across (graph B A) U W).card := (across_card_inst _ _ _ _ disj).symm
    _ = (A.biUnion (fun z => pool (B z.1) z.2 ∩ across ⊤ U W)).card :=
      congrArg Finset.card ((cut_edges B A U W).trans (Finset.biUnion_inter ..))
    _ ≤ _ := Finset.card_biUnion_le

theorem weight_le (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint (B i))
    {C : ℕ} (size : ∀ i ∈ L, ∀ j ∈ labels i, (B i j).card = C)
    (U W : Finset V) {z : I × Finset J} (hz : z ∈ SteinerLayerCoupling.cells L labels) :
    weight B U W z ≤ C^2 := by
  obtain ⟨hi,hp⟩ := (SteinerLayerCoupling.mem_cells L labels z).mp hz
  exact (Finset.card_le_card Finset.inter_subset_left).trans_eq
    (pool_card (B z.1) (labels z.1) (matching _ hi) (size _ hi) hp)

theorem total_weight_le (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint (B i))
    (U W : Finset V) (disj : Disjoint U W) :
    ∑ z ∈ SteinerLayerCoupling.cells L labels, weight B U W z ≤ L.card*U.card*W.card := by
  let T := across (⊤ : SimpleGraph V) U W
  let allCells := SteinerLayerCoupling.cells L labels
  let marked (z : I × Finset J) := SteinerLayerCoupling.tagged z.1 (pool (B z.1) z.2 ∩ T)
  have incl (z : I × Finset J) : marked z ⊆ SteinerLayerCoupling.taggedPool B z := by
    intro x hx
    have h := (SteinerLayerCoupling.mem_tagged _ _ x).mp hx
    exact (SteinerLayerCoupling.mem_tagged _ _ x).mpr ⟨h.1,(Finset.mem_inter.mp h.2).1⟩
  have separate : (allCells : Set (I × Finset J)).PairwiseDisjoint marked :=
    fun a ha b hb ne => ((SteinerLayerCoupling.pool_partition L labels B matching) ha hb ne).mono (incl a) (incl b)
  have cap : allCells.biUnion marked ⊆ L ×ˢ T := by
    intro x hx
    obtain ⟨z,hz,hxz⟩ := Finset.mem_biUnion.mp hx
    have tags := (SteinerLayerCoupling.mem_tagged _ _ x).mp hxz
    have used := ((SteinerLayerCoupling.mem_cells L labels z).mp hz).1
    exact Finset.mem_product.mpr ⟨tags.1 ▸ used, (Finset.mem_inter.mp tags.2).2⟩
  have tc : T.card ≤ U.card*W.card := (across_card_inst ⊤ _ U W disj).trans_le
    ((⊤ : SimpleGraph V).card_interedges_le_mul U W)
  calc
    _ = ∑ z ∈ allCells,(marked z).card := Finset.sum_congr rfl fun z _ =>
      (SteinerLayerCoupling.card_tagged z.1 (pool (B z.1) z.2 ∩ T)).symm
    _ = (allCells.biUnion marked).card := (Finset.card_biUnion separate).symm
    _ ≤ (L ×ˢ T).card := Finset.card_le_card cap
    _ = L.card * T.card := Finset.card_product _ _
    _ ≤ L.card * (U.card*W.card) := Nat.mul_le_mul_left _ tc
    _ = _ := (Nat.mul_assoc ..).symm

end SteinerLayerCuts