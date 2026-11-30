import notes.Erdos559.SteinerMultipleExposure
import notes.Erdos559.SteinerBipartiteCells
import notes.Erdos559.SteinerLayerThinning

/-!
# Coupling the union of thinned bipartite layers

Lemmas 5.17 and 5.18 in N. Draganić and K. Petrova, *Size-Ramsey numbers of
graphs with maximum degree three*, https://arxiv.org/abs/2207.05048.

Every vertex block in a layer has C vertices and the blocks in that layer
are pairwise disjoint. A block pair therefore contributes C² possible edges.
An active pair chooses a nonempty edge set according to the conditional
Bernoulli law. The common probability of activation is p = 1 − (1−q)^(C²).

The coupling uses independent Bernoulli(q) trials indexed by layer and ambient
edge. Keeping all trials gives the binomial graph at 1−(1−q)^z, where z is
the number of layers. Keeping only eligible trials gives precisely the law of
the union of the two-stage layers. For each outcome the second graph is a
subgraph of the first, even when different layers have overlapping blocks.
-/

open Finset SimpleGraph FiniteBernoulli BlockThinning
open SteinerBipartiteCells SteinerLayerThinning SteinerMultipleExposure
open scoped Classical
namespace SteinerLayerCoupling

variable {I J E V : Type*}

noncomputable def tagged (i : I) (s : Finset E) : Finset (I × E) :=
  s.image (Prod.mk i)

theorem mem_tagged (i : I) (s : Finset E) (x : I × E) :
    x ∈ tagged i s ↔ x.1=i ∧ x.2∈s := by
  rcases x with ⟨j,e⟩
  simp [tagged, eq_comm, and_comm]

theorem card_tagged (i : I) (s : Finset E) : (tagged i s).card = s.card :=
  Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

noncomputable def cells (L : Finset I) (labels : I → Finset J) : Finset (I × Finset J) :=
  L.biUnion fun i => tagged i ((labels i).powersetCard 2)

theorem mem_cells (L : Finset I) (labels : I → Finset J) (z : I × Finset J) :
    z ∈ cells L labels ↔ z.1∈L ∧ z.2∈(labels z.1).powersetCard 2 := by
  rcases z with ⟨j,P⟩
  simp [cells,mem_tagged]

noncomputable def taggedPool (W : I → J → Finset V) (z : I × Finset J) : Finset (I × Sym2 V) :=
  tagged z.1 (pool (W z.1) z.2)

noncomputable def eligible (L : Finset I) (labels : I → Finset J) (W : I → J → Finset V) :=
  (cells L labels).biUnion (taggedPool W)

theorem pool_partition (L : Finset I) (labels : I → Finset J) (W : I → J → Finset V)
    (matching : ∀ i∈L, ((labels i : Finset J) : Set J).PairwiseDisjoint (W i)) :
    ((cells L labels : Finset (I × Finset J)) : Set (I × Finset J)).PairwiseDisjoint (taggedPool W) := by
  intro a ha b hb ne
  apply Finset.disjoint_left.mpr
  intro x xa xb
  obtain ⟨ai,ap⟩ := (mem_cells L labels a).mp ha
  obtain ⟨bi,bp⟩ := (mem_cells L labels b).mp hb
  obtain ⟨i,pa⟩ := a
  obtain ⟨j,pb⟩ := b
  have left := (mem_tagged _ _ x).mp xa
  have right := (mem_tagged _ _ x).mp xb
  have ij : i=j := left.1.symm.trans right.1
  subst j
  have np : pa≠pb := fun eq => ne (Prod.ext rfl eq)
  exact Finset.disjoint_left.mp (pairwise_disjoint (W i) (labels i) (matching i ai) ap bp np) left.2 right.2

theorem mem_eligible [Fintype V] (L : Finset I) (labels : I → Finset J) (W : I → J → Finset V)
    (x : I × Sym2 V) :
    x ∈ eligible L labels W ↔ x.1 ∈ L ∧ x.2 ∈ (eligibleGraph (W x.1) (labels x.1)).edgeFinset := by
  constructor
  · intro hx
    obtain ⟨⟨j,P⟩,hp,h⟩ := Finset.mem_biUnion.mp hx
    rcases (mem_cells L labels _).mp hp with ⟨jl,pc⟩
    obtain ⟨eq,ed⟩ := (mem_tagged _ _ x).mp h
    change x.1=j at eq
    rw [eq,←union_eq_eligible]
    exact ⟨jl,Finset.mem_biUnion.mpr ⟨P,pc,ed⟩⟩
  · rintro ⟨hl,he⟩
    rw [←union_eq_eligible] at he
    obtain ⟨P,hP,pair⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨(x.1,P),(mem_cells L labels _).mpr ⟨hl,hP⟩,(mem_tagged _ _ x).mpr ⟨rfl,pair⟩⟩

theorem edge_marginal (W : J → Finset V) (ls : Finset J) (matching : (ls : Set J).PairwiseDisjoint W)
    {C : ℕ} (size : ∀ j∈ls,(W j).card=C) (P : Finset J) (pair : P ∈ ls.powersetCard 2)
    (e : Sym2 V) (he : e ∈ pool W P) {q p : ℝ} (hp : 0 < p) (law : p=1-(1-q)^(C^2)) :
    ∑ S ∈ (pool W P).powerset, (if e∈S then condMass (pool W P) S q else 0) = q/p := by
  have h : activeProb (pool W P) q = p := by
    rw [activeProb, pool_card W ls matching size pair, law]
  simpa only [h] using cond_marginal (pool W P) q he (h ▸ hp)

theorem coupling [Fintype V] (L : Finset I) (labels : I → Finset J) (W : I → J → Finset V)
    (matching : ∀ i∈L, ((labels i : Finset J) : Set J).PairwiseDisjoint (W i))
    {C : ℕ} (size : ∀ i∈L, ∀ j∈labels i, (W i j).card=C) {p q : ℝ} (hp : 0<p)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (law : p=1-(1-q)^(C^2)) :
    let U := (⊤ : SimpleGraph V).edgeFinset
    let supported := eligible L labels W
    let thin := fun (S : Finset (I × Sym2 V)) => seen (S ∩ supported)
    (∀ S, thin S ⊆ seen S) ∧
    (∀ H ⊆ U, eventMass (L ×ˢ U) q (fun S => seen S=H) = mass U H (1-(1-q)^L.card)) ∧
    (∀ H : Finset (Sym2 V), eventMass (L ×ˢ U) q (fun S => thin S=H) =
      ∑ D ∈ supported.powerset, if seen D=H then pieceMass (cells L labels) (taggedPool W) D p q else 0) ∧
    (∀ S, (0:ℝ) ≤ mass (L ×ˢ U) S q) ∧ (∑ S ∈ (L ×ˢ U).powerset, mass (L ×ˢ U) S q = 1) := by
  dsimp only
  have inside : eligible L labels W ⊆ L ×ˢ (⊤ : SimpleGraph V).edgeFinset := by
    intro x hx
    have parts := (mem_eligible L labels W x).mp hx
    exact Finset.mem_product.mpr ⟨parts.1, SimpleGraph.edgeFinset_mono le_top parts.2⟩
  have act (z) (hz : z ∈ cells L labels) : activeProb (taggedPool W z) q = p := by
    obtain ⟨layer,pair⟩ := (mem_cells L labels z).mp hz
    rw [activeProb, taggedPool, card_tagged, pool_card (W z.1) (labels z.1) (matching _ layer) (size _ layer) pair, law]
  refine ⟨fun S => Finset.image_mono Prod.snd Finset.inter_subset_left, fun H hH => union_law L _ H hH q, ?_,
    fun S => mass_nonneg _ S hq hq1, mass_sum _ q⟩
  intro H
  have restrict := restrict_pushforward _ _ _ inside (pool_partition L labels W matching)
    (fun D => seen D=H) hp act
  apply restrict.trans
  apply Finset.sum_congr rfl
  intro D _
  by_cases hit : seen D=H <;> simp only [hit,if_true,if_false]


/-- The conditional retention ratio for a C-by-C piece tends to 1/C² at low density. -/
theorem marginal_limit (C : ℕ) (hC : 0 < C) :
    Filter.Tendsto (fun q : ℝ => q/(1-(1-q)^(C^2))) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1/(C:ℝ)^2)) := by
  simpa only [Nat.cast_pow] using RamseyBlockActivation.ratio_limit (C^2) (pow_pos hC 2)

theorem graphs_nested (L : Finset I) (labels : I → Finset J) (W : I → J → Finset V)
    (S : Finset (I × Sym2 V)) :
    fromEdgeSet (seen (S ∩ eligible L labels W) : Set (Sym2 V)) ≤
      fromEdgeSet (seen S : Set (Sym2 V)) := by
  have sub : seen (S ∩ eligible L labels W) ⊆ seen S := Finset.image_mono Prod.snd Finset.inter_subset_left
  exact SimpleGraph.fromEdgeSet_mono (fun _ he => sub he)

end SteinerLayerCoupling
