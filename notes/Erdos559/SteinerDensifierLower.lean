import notes.Erdos559.SteinerCoveredCut
import notes.Erdos559.SteinerDensifierLowerRates

/-!
# Simultaneous lower bounds for the covered cuts of bipartite layers

This is the concentration step following Claim 6 in Lemma 5.22 of
N. Draganić and K. Petrova, *Size-Ramsey numbers of graphs with maximum
degree three*, https://arxiv.org/abs/2207.05048.

Fix the first-stage matchings. After the random bipartite layers are sampled,
one may choose a layer and two disjoint vertex subsets in its covered vertices.
For both sets of size at least βm/2, with βm≥4C, the only missing pairs are
between vertices in the same block. Each distinct block-pair activation has
cut contribution at most C². A single event controls all such choices at once.
This estimates uncoloured edges. Counting red edges also requires the
blue-biclique-free property of the densifier.
-/
open Finset SimpleGraph FiniteBernoulli SteinerLayerCoupling SteinerLayerMultiplicity SteinerCoveredCut
open scoped Classical Topology
namespace SteinerDensifierLower
variable {I J V : Type*} [Fintype V]

def Qualifies (B : I → J → Finset V) (labels : I → Finset J) (i : I) (β : ℝ) (m : ℕ)
    (U W : Finset V) : Prop :=
  U ⊆ (labels i).biUnion (B i) ∧ W ⊆ (labels i).biUnion (B i) ∧
    β*m/2 ≤ (U.card:ℝ) ∧ β*m/2 ≤ (W.card:ℝ)

def Bad (B : I → J → Finset V) (p β : ℝ) (m : ℕ)
    (i : I) (U W : Finset V) (A : Finset (I × Finset J)) : Prop :=
  (((layerGraph B A i).interedges U W).card:ℝ) < β^2*(m:ℝ)^2*p/16

theorem single_cut (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i∈L, ((labels i : Finset J):Set J).PairwiseDisjoint (B i))
    {C : ℕ} (hC : 0 < C) (size : ∀ i∈L, ∀ j∈labels i, (B i j).card=C)
    {p β : ℝ} (hp : 0≤p) (hp1 : p≤1) (hβ : 0≤β) (m : ℕ) (large : 4*(C:ℝ) ≤ β*m)
    (i : I) (hi : i∈L) (U W : Finset V) (disj : Disjoint U W)
    (qual : Qualifies B labels i β m U W) :
    eventMass (cells L labels) p (Bad B p β m i U W) ≤
      Real.exp (-(p*β^2*(m:ℝ)^2)/(128*(C:ℝ)^2)) := by
  obtain ⟨coverU,coverW,lu,lw⟩ := qual
  let w := fun z => ((layerWeight B i U W z):ℝ)
  let total := ∑ z∈cells L labels,w z
  have largeW : 2*C ≤ W.card := by
    exact_mod_cast (show 2*(C:ℝ) ≤ W.card by linarith)
  have tw := layer_half_weight B L labels matching i hi (fun j hj => (size i hi j hj).le)
    U W disj coverU coverW largeW
  have area : (U.card:ℝ)*W.card ≤ 2*total := by dsimp [total,w]; exact_mod_cast tw
  have minSide : 0 ≤ β*(m:ℝ)/2 := by positivity
  have both := mul_le_mul lu lw minSide (Nat.cast_nonneg U.card)
  have meanSize : β^2*(m:ℝ)^2 / 8 ≤ total := by nlinarith only [both,area]
  have bounded (z) (hz : z∈cells L labels) : 0 ≤ w z ∧ w z ≤ (C:ℝ)^2 := by
    refine ⟨Nat.cast_nonneg _,?_⟩
    dsimp [w,layerWeight]
    split_ifs
    · exact_mod_cast SteinerLayerCuts.weight_le B L labels matching size U W hz
    · simpa only [Nat.cast_zero] using (sq_nonneg (C:ℝ))
  have compare := event_mono (cells L labels) hp hp1
    (P:=Bad B p β m i U W) (Q:=fun A => (∑ z∈A,w z) ≤ (1-(1/2:ℝ))*p*total) (by
      intro A sub missing
      have count : (((layerGraph B A i).interedges U W).card:ℝ) = ∑ z∈A,w z := by
        dsimp [w]; exact_mod_cast layer_cut_eq B L labels matching i A sub U W disj
      rw [←count]
      unfold Bad at missing
      nlinarith only [missing,mul_le_mul_of_nonneg_left meanSize hp])
  have tail := RamseyWeightedChernoff.bernoulli_lower_tail (cells L labels) w
    hp hp1 (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (by positivity : 0<(C:ℝ)^2) bounded
  refine (compare.trans tail).trans (Real.exp_le_exp.mpr ?_)
  change -((1/2:ℝ)^2*p*total)/(4*(C:ℝ)^2) ≤ _
  have smaller := mul_le_mul_of_nonneg_left meanSize hp
  have pos : 0 < (C:ℝ)^2 := by positivity
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right smaller pos.le]

/-- The probability that some qualifying ordered pair of covered sets in some
selected layer misses its lower edge target. The pair and layer may be chosen
after observing all the random trials. -/
noncomputable def failureMass (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (p β : ℝ) (m : ℕ) : ℝ :=
  eventMass (cells L labels) p (fun A => ∃ i ∈ L, ∃ U W : Finset V,
    Disjoint U W ∧ Qualifies B labels i β m U W ∧ Bad B p β m i U W A)

theorem family_failure (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i∈L, ((labels i : Finset J):Set J).PairwiseDisjoint (B i))
    {C : ℕ} (hC : 0 < C) (size : ∀ i∈L, ∀ j∈labels i, (B i j).card=C)
    {p β : ℝ} (hp : 0≤p) (hp1 : p≤1) (hβ : 0≤β) (m : ℕ) (large : 4*(C:ℝ) ≤ β*m) :
    failureMass B L labels p β m ≤ (L.card:ℝ)*(4:ℝ)^Fintype.card V *
      Real.exp (-(p*β^2*(m:ℝ)^2)/(128*(C:ℝ)^2)) := by
  apply SteinerDensifierLowerRates.union_lower_tail (cells L labels) p hp hp1 L
    (fun i => Qualifies B labels i β m) (Bad B p β m) p β m C
  intro i hi U W disj qual
  exact single_cut B L labels matching hC size hp hp1 hβ m large i hi U W disj qual

open Filter SteinerLayerUniformRates

/-- At `p=log(n)/n`, the probability of any qualifying layer or cut violating the lower
edge count tends to zero along every growing sequence of admissible hosts. -/
theorem large_cuts_whp {D : Type*} {l : Filter D} (I J V : D → Type*) [∀ a, Fintype (V a)]
    (B : ∀ a, I a → J a → Finset (V a)) (L : ∀ a, Finset (I a)) (labels : ∀ a, I a → Finset (J a))
    (matching : ∀ a, ∀ i∈L a, ((labels a i : Finset (J a)):Set (J a)).PairwiseDisjoint (B a i))
    {C : ℕ} (hC : 0 < C) (size : ∀ a, ∀ i∈L a, ∀ j∈labels a i, (B a i j).card=C)
    (grow : Tendsto (fun a => Fintype.card (V a)) l atTop)
    (m : D → ℕ) {β μ K δ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hK : 0 ≤ K) (hδ : δ < 1/2)
    (sizes : ∀ᶠ a in l, μ*(Fintype.card (V a):ℝ) ≤ m a)
    (layers : ∀ᶠ a in l, ((L a).card:ℝ) ≤ K*(Fintype.card (V a):ℝ)^(1/2+δ:ℝ)) :
    Tendsto (fun a => failureMass (B a) (L a) (labels a)
      (rate (Fintype.card (V a))) β (m a)) l (𝓝 0) := by
  let n := fun a => Fintype.card (V a)
  have combined := SteinerDensifierLowerRates.eventual_power_failure_bound n (fun a => (L a).card)
    m grow hC hβ hμ hK hδ sizes layers
  have nreal : Tendsto (fun a => (n a:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp grow
  have decay : Tendsto (fun a => Real.exp (-(n a:ℝ))) l (𝓝 0) :=
    SteinerUniformExponent.exp_neg_nat_tendsto.comp grow
  apply squeeze_zero' (Eventually.of_forall (fun a => event_nonneg (cells (L a) (labels a))
    (rate_mem _).1 (rate_mem _).2 _)) _ decay
  filter_upwards [combined,sizes,nreal.eventually_ge_atTop (4*(C:ℝ)/(β*μ))] with a bound big threshold
  have sep : 4*(C:ℝ) ≤ β*m a := calc
    _ ≤ (n a:ℝ)*(β*μ) := (div_le_iff₀ (mul_pos hβ hμ)).mp threshold
    _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left big hβ.le
  exact (family_failure (B a) (L a) (labels a) (matching a) hC (size a)
    (rate_mem _).1 (rate_mem _).2 hβ.le (m a) sep).trans bound

end SteinerDensifierLower
