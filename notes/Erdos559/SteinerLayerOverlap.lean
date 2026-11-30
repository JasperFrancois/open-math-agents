import notes.Erdos559.SteinerLayerMultiplicity
import notes.Erdos559.SteinerOverlapProbability
import notes.Erdos559.SteinerOverlapRates

/-!
# Edges that occur in several unthinned bipartite layers

Lemma 5.20 of Draganić and Petrova, *Size-Ramsey numbers of graphs with maximum
degree three*, https://arxiv.org/abs/2207.05048.

A layer contains pairwise disjoint vertex blocks. For each unordered pair of
blocks its entire bipartite edge set is activated by a single independent
trial. An ambient edge can be activated by at most one trial per layer. Its
multiplicity is counted in the actual layer graphs. First-moment bounds
suffice for both conclusions, even though different edges may share trials.

At p=log(n)/n and z=O(n^(1/2+δ)) with δ<1/10, the probability tends to zero
that more than n^(3/2) edges occur at least twice, or that any edge occurs in
at least five layers.
-/

open Finset SimpleGraph FiniteBernoulli SteinerLayerCoupling SteinerLayerMultiplicity
open scoped Classical Topology
namespace SteinerLayerOverlap
variable {I J V : Type*} [Fintype V]

def Bad (W : I → J → Finset V) (L : Finset I) (A : Finset (I × Finset J)) : Prop :=
  (Fintype.card V:ℝ)^(3/2:ℝ) < ((repeatedEdges W L A).card:ℝ) ∨
    ∃ e : Sym2 V, 5 ≤ (hits W L A e).card

/-- Finite failure probability for the two overlap assertions. -/
theorem finite_failure (W : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i∈L, ((labels i : Finset J) : Set J).PairwiseDisjoint (W i))
    (hn : 0 < Fintype.card V) {p : ℝ} (hp : 0≤p) (hp1 : p≤1) :
    let n : ℝ := Fintype.card V
    let x := (L.card:ℝ)*p
    eventMass (cells L labels) p (Bad W L) ≤ n^2*x^2/n^(3/2:ℝ)+n^2*x^5 := by
  let U := (⊤ : SimpleGraph V).edgeFinset
  let T := candidates W L labels
  let n := Fintype.card V
  have cap (e) (_ : e∈U) : (T e).card ≤ L.card := candidates_card_le W L labels matching e
  have sub (e) (_ : e∈U) : T e ⊆ cells L labels := Finset.filter_subset ..
  have bound := SteinerOverlapProbability.overlap_failure (cells L labels) U T L.card n hn hp hp1 sub cap
  have failure := event_mono (cells L labels) hp hp1 (P:=Bad W L) (Q:=fun A =>
    (n:ℝ)^(3/2:ℝ) < (SteinerOverlapProbability.count U T 2 A:ℝ) ∨
      SteinerOverlapProbability.count U T 5 A ≠ 0) (by
    intro A hA bad
    rcases bad with many | ⟨e,he⟩
    · left
      have same : repeatedEdges W L A = U.filter (fun a => 2 ≤ (A ∩ T a).card) := by
        ext a
        simp only [repeatedEdges,Finset.mem_filter,hits_card W L labels matching A hA]
        rfl
      simpa only [same, SteinerOverlapProbability.count] using many
    · right
      have pos : 0 < (hits W L A e).card := by omega
      obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
      have ambient : e∈U := SimpleGraph.edgeFinset_mono le_top (Finset.mem_filter.mp hi).2
      have high : 5 ≤ (A ∩ T e).card := (hits_card W L labels matching A hA e) ▸ he
      exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨ambient,high⟩⟩))
  have card : (U.card:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (show U.card ≤ n^2 by
      rw [show U.card = n.choose 2 from SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      exact Nat.choose_le_pow n 2)
  have xpos : 0 ≤ (L.card:ℝ)*p := mul_nonneg (Nat.cast_nonneg _) hp
  refine (failure.trans bound).trans ?_
  exact add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right card (sq_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (mul_le_mul_of_nonneg_right card (pow_nonneg xpos 5))

/-- Both overlap conclusions hold simultaneously with probability tending to one
for any fixed sequence of matching families satisfying the paper's layer bound. -/
theorem lemma520 {S : Type*} {l : Filter S} (I J V : S → Type*) [∀ a, Fintype (V a)]
    (W : ∀ a, I a → J a → Finset (V a)) (L : ∀ a, Finset (I a)) (labels : ∀ a, I a → Finset (J a))
    (matching : ∀ a i, i∈L a → ((labels a i : Finset (J a)) : Set (J a)).PairwiseDisjoint (W a i))
    (grow : Filter.Tendsto (fun a => Fintype.card (V a)) l Filter.atTop)
    {K δ : ℝ} (hδ : δ<1/10)
    (layers : ∀ᶠ a in l, ((L a).card:ℝ) ≤ K*(Fintype.card (V a):ℝ)^(1/2+δ:ℝ)) :
    Filter.Tendsto (fun a => eventMass (cells (L a) (labels a))
      (SteinerLayerUniformRates.rate (Fintype.card (V a))) (Bad (W a) (L a))) l (𝓝 0) := by
  let n := fun a => Fintype.card (V a)
  have decay := SteinerOverlapRates.moment_rates n (fun a => (L a).card) grow hδ layers
  apply squeeze_zero' (Filter.Eventually.of_forall (fun a =>
    event_nonneg _ (SteinerLayerUniformRates.rate_mem (n a)).1 (SteinerLayerUniformRates.rate_mem (n a)).2 _)) _ decay
  filter_upwards [grow.eventually_ge_atTop 1] with a ha
  exact finite_failure (W a) (L a) (labels a) (matching a) ha
    (SteinerLayerUniformRates.rate_mem (n a)).1 (SteinerLayerUniformRates.rate_mem (n a)).2

end SteinerLayerOverlap
