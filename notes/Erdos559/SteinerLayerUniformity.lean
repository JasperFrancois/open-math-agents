import notes.Erdos559.SteinerLayerCuts
import notes.Erdos559.SteinerCappedTail
import notes.Erdos559.SteinerLayerUniformRates

/-!
# Upper uniformity for the union of unthinned bipartite layers

Lemma 5.19 of Draganić and Petrova, *Size-Ramsey numbers of graphs with
maximum degree three*, https://arxiv.org/abs/2207.05048. Independently
activating a block pair adds its entire bipartite edge set. For a fixed cut
we bound the union edge count by the sum of the selected cell contributions.
A capped-mean Chernoff bound permits missing pairs and counts overlaps across
layers only in the upper bound. The reference density is 1−(1−p)^z.
-/

open Finset SimpleGraph FiniteBernoulli SteinerLayerCoupling SteinerLayerCuts SteinerUnionRate
open scoped Classical
namespace SteinerLayerUniformity

variable {I J V : Type*}

def Bad (B : I → J → Finset V) (L : Finset I) (p γ : ℝ)
    (U W : Finset V) (A : Finset (I × Finset J)) : Prop :=
  (1+γ)*unionRate L.card p*((U.card:ℝ)*W.card) < ((graph B A).interedges U W).card

theorem single_cut (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i∈L, ((labels i : Finset J) : Set J).PairwiseDisjoint (B i))
    {C : ℕ} (hC : 0<C) (sizes : ∀ i∈L, ∀ j∈labels i, (B i j).card=C)
    (U W : Finset V) (disj : Disjoint U W) {p γ : ℝ}
    (hp : 0≤p) (hp1 : p≤1) (hg : 0<γ) (hg1 : γ≤1)
    (sparse : (1+γ/2)*((L.card:ℝ)*p) ≤ (1+γ)*unionRate L.card p) :
    eventMass (cells L labels) p (Bad B L p γ U W) ≤
      Real.exp (-(γ^2*p*(U.card:ℝ)*W.card)/(6*((2*C:ℕ):ℝ)^2)) := by
  by_cases empty : L.card=0
  · have eq : L=∅ := Finset.card_eq_zero.mp empty
    subst L
    have none : ¬Bad B (∅ : Finset I) p γ U W ∅ := by
      have count := selected_cut_le B (∅ : Finset (I × Finset J)) U W disj
      simp only [Finset.sum_empty, Nat.le_zero] at count
      simp [Bad,unionRate,count]
    simpa [cells, eventMass, none] using (Real.exp_pos (-(γ^2*p*(U.card:ℝ)*W.card)/(6*((2*C:ℕ):ℝ)^2))).le
  let area : ℝ := U.card*W.card
  let M := (L.card:ℝ)*area
  let w := fun z => ((weight B U W z):ℝ)
  have nonneg : 0 ≤ area := by dsimp [area]; positivity
  have cap : ∑ i ∈ cells L labels, w i ≤ M := by
    dsimp [w,M,area]
    have h := total_weight_le B L labels matching U W disj
    rw [Nat.mul_assoc] at h
    exact_mod_cast h
  have hB : 0 < (C:ℝ)^2 := by positivity
  have piece (i) (hi : i∈cells L labels) : 0 ≤ w i ∧ w i ≤ (C:ℝ)^2 := by
    exact ⟨Nat.cast_nonneg _,by dsimp [w]; exact_mod_cast weight_le B L labels matching sizes U W hi⟩
  have comp : (1+γ/2)*p*M ≤ (1+γ)*unionRate L.card p*area := by
    calc
      _ = ((1+γ/2)*((L.card:ℝ)*p))*area := by dsimp [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right sparse nonneg
  have event := event_mono (cells L labels) hp hp1
    (P := Bad B L p γ U W) (Q := fun A => (1+γ/2)*p*M ≤ ∑ i∈A,w i) (by
      intro A _ bad
      have selected : (((graph B A).interedges U W).card:ℝ) ≤ ∑ i∈A,w i := by
        dsimp [w]; exact_mod_cast selected_cut_le B A U W disj
      exact (comp.trans bad.le).trans selected)
  rw [event_upperMass] at event
  have tail := SteinerCappedTail.upper_tail_of_cap (cells L labels) w hp hp1
    (show 0≤γ/2 by linarith) (show γ/2≤1 by linarith) hB piece cap
  have one : (1:ℝ) ≤ L.card := by exact_mod_cast Nat.pos_of_ne_zero empty
  have larger : area ≤ M := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right one nonneg
  refine (event.trans tail).trans (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ -((γ/2)^2*p*area)/(6*(C:ℝ)^2) :=
      div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left larger (by positivity))) (by positivity)
    _ = _ := by dsimp [area]; push_cast; field_simp

noncomputable def failureMass [Fintype V] (B : I → J → Finset V) (L : Finset I)
    (labels : I → Finset J) (p γ : ℝ) : ℝ :=
  eventMass (cells L labels) p (fun A => ∃ U W : Finset V, Disjoint U W ∧
    γ*(Fintype.card V:ℝ) ≤ U.card ∧ γ*(Fintype.card V:ℝ) ≤ W.card ∧ Bad B L p γ U W A)

theorem failure_mass_le [Fintype V] (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i∈L, ((labels i : Finset J) : Set J).PairwiseDisjoint (B i))
    {C : ℕ} (hC : 0<C) (sizes : ∀ i∈L, ∀ j∈labels i, (B i j).card=C)
    {p γ : ℝ} (hp : 0≤p) (hp1 : p≤1) (hg : 0<γ) (hg1 : γ≤1)
    (sparse : (1+γ/2)*((L.card:ℝ)*p) ≤ (1+γ)*unionRate L.card p)
    (threshold : 24*(C:ℝ)^2*(Real.log 4+1)/γ^4 ≤ p*(Fintype.card V:ℝ)) :
    failureMass B L labels p γ ≤ Real.exp (-(Fintype.card V:ℝ)) := by
  apply SteinerUpperUniform.allCuts_mass_le (cells L labels) (Bad B L p γ) (C:=2*C)
    (by omega) hp hp1 hg _ (fun U W d => single_cut B L labels matching hC sizes U W d hp hp1 hg hg1 sparse)
  convert threshold using 1
  push_cast
  ring

open Filter
open scoped Topology

/-- Lemma 5.19 at p = log n/n. On any growing sequence of given matching
families with at most K n^(1/2+δ) layers, δ < 1/2, the probability of violating
upper uniformity at the exact union rate tends to zero. -/
theorem lemma519 {S : Type*} {l : Filter S} (I J V : S → Type*) [∀ a, Fintype (V a)]
    (B : ∀ a, I a → J a → Finset (V a)) (L : ∀ a, Finset (I a)) (labels : ∀ a, I a → Finset (J a))
    (matching : ∀ a i, i∈L a → ((labels a i : Finset (J a)) : Set (J a)).PairwiseDisjoint (B a i))
    {C : ℕ} (hC : 0<C) (sizes : ∀ a i, i∈L a → ∀ j∈labels a i, (B a i j).card=C)
    (grow : Tendsto (fun a => Fintype.card (V a)) l atTop)
    {K δ γ : ℝ} (hK : 0≤K) (hδ : δ<1/2) (hg : 0<γ) (hg1 : γ≤1)
    (layers : ∀ᶠ a in l, ((L a).card:ℝ) ≤ K*(Fintype.card (V a):ℝ)^(1/2+δ:ℝ)) :
    Tendsto (fun a => failureMass (B a) (L a) (labels a)
      (SteinerLayerUniformRates.rate (Fintype.card (V a))) γ) l (𝓝 0) := by
  let n := fun a => Fintype.card (V a)
  obtain ⟨prob,_,sufficient⟩ := SteinerLayerUniformRates.along n (fun a => (L a).card) grow hK hδ hg C layers
  apply squeeze_zero' (Eventually.of_forall (fun a => event_nonneg _ (prob a).1 (prob a).2 _)) ?_
    (SteinerUniformExponent.exp_neg_nat_tendsto.comp grow)
  filter_upwards [sufficient] with a ha
  exact failure_mass_le (B a) (L a) (labels a) (matching a) hC (sizes a)
    (prob a).1 (prob a).2 hg hg1 ha.2 ha.1

end SteinerLayerUniformity
