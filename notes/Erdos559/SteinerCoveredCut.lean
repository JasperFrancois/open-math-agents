import notes.Erdos559.SteinerLayerMultiplicity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cuts covered by one matching of vertex blocks

Deterministic estimates used with the bipartite graph layers in
Draganić–Petrova, *Size-Ramsey numbers of graphs with maximum degree three*,
https://arxiv.org/abs/2207.05048.

Within one matching, the pools for different block pairs are disjoint, so
the cut in a selected union is exactly the sum of its cell weights. If
`U` and `V` are covered by the matching and its blocks have at most `C`
vertices, each vertex of `U` has at most `C` ineligible partners in `V`.
-/

open SimpleGraph Finset CrossPairCount SteinerBipartiteCells
open scoped BigOperators Classical

namespace SteinerCoveredCut

variable {α J : Type*}

noncomputable def selectedGraph (W : J → Finset α) (selected : Finset (Finset J)) : SimpleGraph α :=
  fromEdgeSet (selected.biUnion (pool W) : Set (Sym2 α))

noncomputable def weight (W : J → Finset α) (U V : Finset α) (P : Finset J) : ℕ :=
  (pool W P ∩ across ⊤ U V).card

/-- This is the single-layer specialization of the unthinned layer cut weight. -/
theorem tagged_weight {I : Type*} (B : I → J → Finset α) (i : I) (P : Finset J) (U V : Finset α) :
    SteinerLayerCuts.weight B U V (i,P) = weight (B i) U V P := rfl

theorem selected_cut_eq (W : J → Finset α) (labels : Finset J)
    (matching : (labels : Set J).PairwiseDisjoint W)
    (selected : Finset (Finset J)) (sub : selected ⊆ labels.powersetCard 2)
    (U V : Finset α) (disj : Disjoint U V) :
    ((selectedGraph W selected).interedges U V).card = ∑ P ∈ selected, weight W U V P := by
  let T := across (⊤ : SimpleGraph α) U V
  have slice : across (selectedGraph W selected) U V = (selected.biUnion (pool W)) ∩ T := by
    ext e
    constructor
    · intro he
      obtain ⟨x,hx,y,hy,red,rfl⟩ := (mem_across _ _ _ _).mp he
      obtain ⟨sel,ne⟩ := red
      exact Finset.mem_inter.mpr ⟨sel,(mem_across ⊤ U V _).mpr ⟨x,hx,y,hy,ne,rfl⟩⟩
    · intro he
      obtain ⟨sel,keep⟩ := Finset.mem_inter.mp he
      obtain ⟨x,hx,y,hy,ne,rfl⟩ := (mem_across ⊤ U V _).mp keep
      exact (mem_across _ U V _).mpr ⟨x,hx,y,hy,⟨sel,ne⟩,rfl⟩
  have apart : (selected : Set (Finset J)).PairwiseDisjoint (fun P => pool W P ∩ T) :=
    fun a ha b hb ne => (pairwise_disjoint W labels matching (sub ha) (sub hb) ne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  calc
    _ = (across (selectedGraph W selected) U V).card := (across_card_inst _ _ _ _ disj).symm
    _ = (selected.biUnion (fun P => pool W P ∩ T)).card :=
      congrArg Finset.card (slice.trans (Finset.biUnion_inter ..))
    _ = _ := Finset.card_biUnion apart

theorem all_pairs_graph [Fintype α] (W : J → Finset α) (labels : Finset J) :
    selectedGraph W (labels.powersetCard 2) = eligibleGraph W labels := by
  rw [selectedGraph, union_eq_eligible, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]

/-- At most one block can contain a given covered vertex. Vertices of the
other blocks supply eligible partners in the second side of the cut. -/
theorem eligible_cut_lower (W : J → Finset α) (labels : Finset J)
    (matching : (labels : Set J).PairwiseDisjoint W) {C : ℕ}
    (sizes : ∀ i ∈ labels, (W i).card ≤ C) (U V : Finset α)
    (coverU : U ⊆ labels.biUnion W) (coverV : V ⊆ labels.biUnion W) :
    U.card * (V.card - C) ≤ ((eligibleGraph W labels).interedges U V).card := by
  let G := eligibleGraph W labels
  have row (x : α) (hx : x ∈ U) :
      V.card - C ≤ (V.filter (G.Adj x)).card := by
    obtain ⟨a,ha,xa⟩ := Finset.mem_biUnion.mp (coverU hx)
    have missed : (V.filter fun y => ¬G.Adj x y) ⊆ W a := by
      intro y hy
      obtain ⟨yv,no⟩ := Finset.mem_filter.mp hy
      obtain ⟨b,hb,yb⟩ := Finset.mem_biUnion.mp (coverV yv)
      by_cases eq : a = b
      · exact eq ▸ yb
      · exact (no ⟨(matching ha hb eq).forall_ne_finset xa yb,a,ha,b,hb,eq,xa,yb⟩).elim
    have cap := (Finset.card_le_card missed).trans (sizes a ha)
    have split := Finset.card_filter_add_card_filter_not (s := V) (G.Adj x)
    omega
  calc
    _ = ∑ _x ∈ U, (V.card-C) := by simp
    _ ≤ ∑ x ∈ U, (V.filter (G.Adj x)).card := Finset.sum_le_sum row
    _ = (G.interedges U V).card := by simp only [SimpleGraph.interedges_def, Finset.card_filter,
      Finset.sum_product]

/-- The selected pairs are unordered; `Disjoint U V` gives each crossing
edge exactly one orientation from `U` to `V`. -/
theorem half_weight [Fintype α] (W : J → Finset α) (labels : Finset J)
    (matching : (labels : Set J).PairwiseDisjoint W) {C : ℕ}
    (sizes : ∀ i ∈ labels, (W i).card ≤ C) (U V : Finset α) (disj : Disjoint U V)
    (coverU : U ⊆ labels.biUnion W) (coverV : V ⊆ labels.biUnion W) (large : 2*C ≤ V.card) :
    U.card*V.card ≤ 2*∑ P ∈ labels.powersetCard 2, weight W U V P := by
  have lb := eligible_cut_lower W labels matching sizes U V coverU coverV
  have eq := selected_cut_eq W labels matching (labels.powersetCard 2) Finset.Subset.rfl U V disj
  rw [all_pairs_graph] at eq
  calc
    _ ≤ U.card*(2*(V.card-C)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(U.card*(V.card-C)) := by ring
    _ ≤ 2*((eligibleGraph W labels).interedges U V).card := Nat.mul_le_mul_left _ lb
    _ = _ := congrArg (2*·) eq

section Tagged

open SteinerLayerCoupling SteinerLayerMultiplicity
variable {I : Type*}

noncomputable def layerWeight (B : I → J → Finset α) (i : I) (U V : Finset α)
    (z : I × Finset J) : ℕ :=
  if z.1 = i then SteinerLayerCuts.weight B U V z else 0

noncomputable def selectedPairs (A : Finset (I × Finset J)) (i : I) : Finset (Finset J) :=
  (A.filter fun z => z.1 = i).image Prod.snd

theorem mem_selectedPairs (A : Finset (I × Finset J)) (i : I) (P : Finset J) :
    P ∈ selectedPairs A i ↔ (i,P) ∈ A := by
  constructor
  · intro h
    obtain ⟨⟨j,Q⟩,hz,hq⟩ := Finset.mem_image.mp h
    obtain ⟨inA,hi⟩ := Finset.mem_filter.mp hz
    change j=i at hi
    change Q=P at hq
    simpa only [←hi,←hq] using inA
  · exact fun h => Finset.mem_image.mpr ⟨(i,P),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem actual_layer_graph (B : I → J → Finset α) (A : Finset (I × Finset J)) (i : I) :
    layerGraph B A i = selectedGraph (B i) (selectedPairs A i) := by
  apply congrArg (fun S : Finset (Sym2 α) => fromEdgeSet (S : Set (Sym2 α)))
  ext e
  constructor
  · intro h
    obtain ⟨⟨j,P⟩,hz,he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨inA,hi⟩ := Finset.mem_filter.mp hz
    change j=i at hi
    subst j
    exact Finset.mem_biUnion.mpr ⟨P,(mem_selectedPairs A i P).mpr inA,he⟩
  · intro h
    obtain ⟨P,hp,he⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨(i,P),Finset.mem_filter.mpr ⟨(mem_selectedPairs A i P).mp hp,rfl⟩,he⟩

theorem layer_weight_sum (B : I → J → Finset α) (i : I) (A : Finset (I × Finset J)) (U V : Finset α) :
    ∑ z ∈ A, layerWeight B i U V z = ∑ P ∈ selectedPairs A i, weight (B i) U V P := by
  simp only [layerWeight, ← Finset.sum_filter, selectedPairs]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    rintro ⟨j,P⟩ hz
    have eq : j=i := (Finset.mem_filter.mp hz).2
    subst j
    rfl
  · intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy

/-- A common outcome on all layers counts the cut of this particular layer exactly. -/
theorem layer_cut_eq (B : I → J → Finset α) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint (B i)) (i : I)
    (A : Finset (I × Finset J)) (sub : A ⊆ cells L labels) (U V : Finset α) (disj : Disjoint U V) :
    ((layerGraph B A i).interedges U V).card = ∑ z ∈ A, layerWeight B i U V z := by
  have selected (P : Finset J) (hP : P ∈ selectedPairs A i) :
      i ∈ L ∧ P ∈ (labels i).powersetCard 2 :=
    (mem_cells L labels (i,P)).mp (sub ((mem_selectedPairs A i P).mp hP))
  rw [actual_layer_graph, layer_weight_sum]
  by_cases hi : i ∈ L
  · exact selected_cut_eq (B i) (labels i) (matching i hi) _ (fun P hP => (selected P hP).2) U V disj
  · have empty : selectedPairs A i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun P hP => hi (selected P hP).1
    rw [empty, Finset.sum_empty]
    simp [selectedGraph, SimpleGraph.interedges_def]

/-- Every valid pair in the chosen layer contributes its weight once to the
sum over all tagged trials of the common sample. -/
theorem layer_half_weight [Fintype α] (B : I → J → Finset α) (L : Finset I)
    (labels : I → Finset J) (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint (B i))
    (i : I) (hi : i ∈ L) {C : ℕ} (sizes : ∀ j ∈ labels i, (B i j).card ≤ C)
    (U V : Finset α) (disj : Disjoint U V) (coverU : U ⊆ (labels i).biUnion (B i))
    (coverV : V ⊆ (labels i).biUnion (B i)) (large : 2*C ≤ V.card) :
    U.card * V.card ≤ 2 * ∑ z ∈ cells L labels, layerWeight B i U V z := by
  have allPairs : selectedPairs (cells L labels) i = (labels i).powersetCard 2 := by
    ext P
    simp only [mem_selectedPairs, mem_cells, hi, true_and]
  rw [layer_weight_sum,allPairs]
  exact half_weight (B i) (labels i) (matching i hi) sizes U V disj coverU coverV large

end Tagged
end SteinerCoveredCut