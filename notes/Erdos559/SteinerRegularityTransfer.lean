import notes.Erdos559.SteinerAdditivePair
import notes.Erdos559.SteinerThinningRates

/-!
# Regular pairs survive conditional block thinning

This module formalizes the conclusion of Lemma 5.10 in N. Draganić and K.
Petrova, *Size-Ramsey numbers of graphs with maximum degree three*,
https://arxiv.org/abs/2207.05048.

Fix a first-stage graph, its red colouring, and a finite family of disjoint
parent pairs. Positive relative red density and regularity ensure enough red
edges on each eligible cut for an additive estimate. At the paper's sampling
rate, npq tends to infinity for δ > 0. This permits a union bound over all
eligible subcuts of linear-sized parents. The conclusion holds without an
upper bound on the parent densities or an upper-uniformity hypothesis.
-/

open Filter Finset SimpleGraph SteinerCut SteinerEdgePartition SteinerConditioning BlockThinning SparsePairs
open scoped Classical Topology
namespace SteinerRegularityTransfer

theorem finite_family {I V J : Type*} [Fintype V] (B : I → Finset V) (blocks A : Finset I)
    (design : PairDesign B blocks) (sub : A ⊆ blocks) (R : SimpleGraph V) (hR : R ≤ blockGraph B A)
    (js : Finset J) (X Y : J → Finset V) {C : ℕ} (hC : 2 ≤ C) (size : ∀ i∈A, (B i).card ≤ C)
    {p q ε γ : ℝ} (hp : 0 < p) (hq : 0 < q) (hq1 : q ≤ 1)
    (active : ∀ i∈A, activeProb (blockEdges B i) q=p) (he : 0<ε) (he1 : ε≤1) (gap : 2*ε≤γ)
    (inputs : ∀ j∈js, Regular R ε p (X j) (Y j) ∧ γ*p ≤ density R (X j) (Y j) ∧
      0 < (X j).card ∧ 0 < (Y j).card ∧
      6*(C.choose 2:ℝ)*(Fintype.card V:ℝ)*(Real.log 4+1) ≤ ε^4*p*q*((X j).card:ℝ)*(Y j).card) :
    conditionalBad B blocks A q (fun E => ∃ j∈js,
      let F := R ⊓ fromEdgeSet (E : Set (Sym2 V))
      ¬ (Regular F (4*ε) q (X j) (Y j) ∧ (γ/2)*q ≤ density F (X j) (Y j))) ≤
      (js.card:ℝ)*(2*Real.exp (-(Fintype.card V:ℝ))) := by
  classical
  let P := fun j (E : Finset (Sym2 V)) =>
    let F := R ⊓ fromEdgeSet (E : Set (Sym2 V))
    ¬ (Regular F (4*ε) q (X j) (Y j) ∧ (γ/2)*q ≤ density F (X j) (Y j))
  have pos (E : Finset (Sym2 V)) (_ : E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset) :
      0 ≤ conditionalOutcome B blocks A E q := by
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i hi => cond_nonneg _ _ hq.le hq1 ((active i hi).symm ▸ hp))
    · exact Finset.prod_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have combined : conditionalBad B blocks A q (fun E => ∃ j∈js, P j E) ≤
      ∑ j∈js, conditionalBad B blocks A q (P j) := by
    unfold conditionalBad
    refine le_trans (le_of_eq ?_) (RedCutStatistic.sum_union _ _ pos js P)
    apply Finset.sum_congr rfl
    intro E _
    by_cases hit : ∃ j∈js, P j E <;> simp only [hit, if_true, if_false]
  calc
    _ ≤ _ := combined
    _ ≤ ∑ _j∈js, 2*Real.exp (-(Fintype.card V:ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨reg,lo,nx,ny,test⟩ := inputs j hj
      exact SteinerAdditivePair.regular_failure B blocks A design sub R hR (X j) (Y j)
        hC size hp hq hq1 active he he1 gap reg lo nx ny test
    _ = _ := by simp

/-- At p=n^(δ−1/2), the conditional failure probability tends to zero for all
prescribed pairs simultaneously. The paper's range is 0 < δ < 1/2. -/
theorem lemma510 {S J : Type*} {l : Filter S} (I V : S → Type*) [∀ j, Fintype (V j)]
    (B : ∀ j, I j → Finset (V j)) (blocks A : ∀ j, Finset (I j))
    (design : ∀ j, PairDesign (B j) (blocks j)) (sub : ∀ j, A j ⊆ blocks j)
    (R : ∀ j, SimpleGraph (V j)) (hR : ∀ j, R j ≤ blockGraph (B j) (A j))
    (js : Finset J) (X Y : ∀ j, J → Finset (V j)) {C : ℕ} (hC : 2 ≤ C)
    (uniform : ∀ j i, i ∈ blocks j → (B j i).card = C)
    (p q : S → ℝ) (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (hq1 : ∀ j, q j ≤ 1)
    (grow : Tendsto (fun j => Fintype.card (V j)) l atTop)
    {δ μ ε γ : ℝ} (hd : 0 < δ) (densityRate : ∀ j, p j = (Fintype.card (V j):ℝ)^(δ-1/2:ℝ))
    (activation : ∀ j, p j = 1-(1-q j)^(C.choose 2))
    (linear : 0 < μ) (he : 0 < ε) (he1 : ε ≤ 1) (gap : 2*ε ≤ γ)
    (data : ∀ j k, k∈js → Regular (R j) ε (p j) (X j k) (Y j k) ∧
      γ*p j ≤ density (R j) (X j k) (Y j k) ∧
      μ*(Fintype.card (V j):ℝ) ≤ (X j k).card ∧ μ*(Fintype.card (V j):ℝ) ≤ (Y j k).card) :
    Tendsto (fun j => conditionalBad (B j) (blocks j) (A j) (q j) (fun E => ∃ k∈js,
      let F := R j ⊓ fromEdgeSet (E : Set (Sym2 (V j)))
      ¬ (Regular F (4*ε) (q j) (X j k) (Y j k) ∧ (γ/2)*q j ≤ density F (X j k) (Y j k)))) l (𝓝 0) := by
  let n := fun j => Fintype.card (V j)
  let d := ε^4*μ^2
  have dpos : 0 < d := by dsimp [d]; positivity
  have high := SteinerThinningRates.growth n grow p q (fun j => (hq j).le) hq1
    (Nat.choose_pos hC) hd densityRate activation
  have enough := high.eventually_ge_atTop ((6*(C.choose 2:ℝ)*(Real.log 4+1))/d)
  have fade : Tendsto (fun j => (js.card:ℝ)*(2*Real.exp (-(n j:ℝ)))) l (𝓝 0) := by
    simpa [Function.comp_def, mul_assoc] using
      (tendsto_const_nhds (x := (js.card:ℝ)*2)).mul (SteinerUniformExponent.exp_neg_nat_tendsto.comp grow)
  have active (j) (i) (hi : i ∈ blocks j) : activeProb (blockEdges (B j) i) (q j)=p j := by
    have sz : (blockEdges (B j) i).card = (B j i).card.choose 2 :=
      (Set.ncard_eq_toFinset_card' (SteinerEdgeBudget.cliqueOn (B j i)).edgeSet).symm.trans
        (SteinerEdgeBudget.cliqueOn_count (B j i))
    rw [activeProb, sz, uniform j i hi, activation j]
  apply squeeze_zero' (Eventually.of_forall fun j => conditional_nonneg (B j) (blocks j) (A j) (sub j)
    (hp j) (hq j).le (hq1 j) (fun i hi => (active j i hi).symm) _) _ fade
  filter_upwards [enough, grow.eventually_ge_atTop 1] with j rate hn
  apply finite_family (B j) (blocks j) (A j) (design j) (sub j) (R j) (hR j) js (X j) (Y j)
    hC (fun i hi => (uniform j i (sub j hi)).le) (hp j) (hq j) (hq1 j)
    (fun i hi => active j i (sub j hi)) he he1 gap
  intro k hk
  obtain ⟨reg,lo,x,y⟩ := data j k hk
  have np : (0:ℝ) < n j := by exact_mod_cast hn
  refine ⟨reg,lo,by exact_mod_cast (mul_pos linear np).trans_le x,
    by exact_mod_cast (mul_pos linear np).trans_le y,?_⟩
  apply SteinerThinningRates.parent_threshold _ _ _ _ linear.le (hp j).le (hq j).le x y
  simpa only [d,mul_comm (ε^4*μ^2)] using (div_le_iff₀ dpos).mp rate

end SteinerRegularityTransfer
