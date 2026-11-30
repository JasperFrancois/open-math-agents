import notes.Erdos559.SteinerSubcutTransfer

/-!
# Conditional concentration for disjoint finite edge pools

Inside an active pool, each potential edge is drawn independently at rate
`q` conditioned on the outcome being nonempty. If the pools are disjoint,
the probability of a particular global edge set is the product of those
conditional laws on its restrictions.

This is the conditional-cut input for Draganić and Petrova, *Size-Ramsey
numbers of graphs with maximum degree three*, Lemma 5.23, Claim 7
(https://arxiv.org/abs/2207.05048). In any set `T` of marked edges covered
by the active pools, the expected surviving count is `μ=(q/p)*|T|` when
the unconditioned activation probability is the common value `p`. If
no pool contains more than `K` marked edges, the total conditional mass
at or outside the relative band of radius `ν*μ` is at most
`2 exp(-ν²μ/(6K))`. The finite-pool theorem does not require the pools
to form a global pair design.
-/

open Finset BlockThinning
open scoped BigOperators Classical

namespace SteinerConditionalPieces

variable {J E : Type*} [DecidableEq E]

noncomputable def outcomeMass (part : J → Finset E) (A : Finset J) (q : ℝ) (D : Finset E) : ℝ :=
  ∏ j∈A, condMass (part j) (D ∩ part j) q

noncomputable def eventMass (part : J → Finset E) (A : Finset J) (q : ℝ)
    (P : Finset E → Prop) : ℝ :=
  ∑ D∈(A.biUnion part).powerset, if P D then outcomeMass part A q D else 0

theorem normalized (part : J → Finset E) (A : Finset J) (dis : (A:Set J).PairwiseDisjoint part)
    (q : ℝ) (pos : ∀ j∈A, 0 < activeProb (part j) q) :
    ∑ D∈(A.biUnion part).powerset, outcomeMass part A q D = 1 := by
  classical
  unfold outcomeMass
  rw [BlockPartition.partition_function A part (fun j D => condMass (part j) D q) dis]
  exact Finset.prod_eq_one (fun j hj => cond_sum (part j) q (pos j hj))

/-- The moment of the total marked count factors across active pools. -/
theorem marked_product (part : J → Finset E) (A : Finset J) (dis : (A:Set J).PairwiseDisjoint part)
    (T : Finset E) (q u : ℝ) :
    (∑ D∈(A.biUnion part).powerset, outcomeMass part A q D * Real.exp (u*((D∩T).card:ℝ))) =
      ∏ j∈A, ∑ X∈(part j).powerset, condMass (part j) X q * Real.exp (u*((X∩T).card:ℝ)) := by
  classical
  have statistic (D : Finset E) (sub : D ⊆ A.biUnion part) :
      ((D∩T).card:ℝ) = ∑ j∈A, (((D ∩ part j) ∩ T).card:ℝ) := by
    have eq := FiniteBernoulli.sum_inter_card A part dis (D ∩ T) (Finset.inter_subset_left.trans sub)
    simp only [Finset.inter_right_comm D T] at eq
    exact_mod_cast eq.symm
  let w := fun j (X : Finset E) => condMass (part j) X q * Real.exp (u*((X∩T).card:ℝ))
  calc
    _ = ∑ D∈(A.biUnion part).powerset, ∏ j∈A,w j (D∩part j) := by
      refine Finset.sum_congr rfl fun D hD => ?_
      rw [statistic D (Finset.mem_powerset.mp hD), Finset.mul_sum, Real.exp_sum,
        outcomeMass, ←Finset.prod_mul_distrib]
    _ = _ := BlockPartition.partition_function A part w dis

theorem marked_envelope (part : J → Finset E) (A : Finset J) (dis : (A:Set J).PairwiseDisjoint part)
    (T : Finset E) (inside : T ⊆ A.biUnion part) {p q : ℝ} (hp : 0 < p)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (active : ∀ j∈A, activeProb (part j) q = p)
    {K : ℝ} (hK : 0 < K) (cap : ∀ j∈A, ((part j ∩ T).card:ℝ) ≤ K) (t : ℝ) :
    (∑ D∈(A.biUnion part).powerset, outcomeMass part A q D * Real.exp ((t/K)*((D∩T).card:ℝ))) ≤
      Real.exp ((Real.exp t-1)*((q/p)*(T.card:ℝ))/K) := by
  classical
  let m := fun j => (q/p)*((part j ∩ T).card:ℝ)
  have total : ∑ j∈A,m j = (q/p)*(T.card:ℝ) := by
    dsimp only [m]
    rw [←Finset.mul_sum]
    congr 1
    calc
      _ = ∑ j∈A, ((T ∩ part j).card:ℝ) := Finset.sum_congr rfl fun j _ => by rw [Finset.inter_comm]
      _ = _ := by exact_mod_cast FiniteBernoulli.sum_inter_card A part dis T inside
  rw [marked_product part A dis T q (t/K)]
  calc
    _ ≤ ∏ j∈A, Real.exp ((Real.exp t-1)*m j/K) := by
      apply Finset.prod_le_prod
      · intro j hj
        exact Finset.sum_nonneg fun D _ =>
          mul_nonneg (cond_nonneg _ _ hq hq1 ((active j hj).symm ▸ hp)) (Real.exp_pos _).le
      · intro j hj
        simpa only [m,active j hj] using
          ConditionalCutTail.bounded_marked_mgf (part j) T q hq hq1 ((active j hj).symm ▸ hp) K hK (cap j hj) t
    _ = Real.exp (∑ j∈A, (Real.exp t-1)*m j/K) := (Real.exp_sum ..).symm
    _ = _ := by rw [←total]; congr 1; simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]

theorem event_as_subtype (part : J → Finset E) (A : Finset J) (q : ℝ) (P : Finset E → Prop) :
    eventMass part A q P = FiniteBlockChernoff.eventMass
      (fun D : ↥(A.biUnion part).powerset => outcomeMass part A q D.val) (fun D => P D.val) := by
  classical
  unfold eventMass FiniteBlockChernoff.eventMass
  rw [← Finset.sum_coe_sort (s := (A.biUnion part).powerset)
    (f := fun D => if P D then outcomeMass part A q D else 0)]

theorem marked_edges_tail (part : J → Finset E) (A : Finset J) (dis : (A:Set J).PairwiseDisjoint part)
    (T : Finset E) (inside : T ⊆ A.biUnion part) {p q K ν : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q ≤ 1) (active : ∀ j∈A, activeProb (part j) q = p)
    (hK : 0 < K) (cap : ∀ j∈A, ((part j ∩ T).card:ℝ) ≤ K) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    let μ := (q/p)*(T.card:ℝ)
    eventMass part A q (fun D => ((D∩T).card:ℝ) ≤ (1-ν)*μ ∨ (1+ν)*μ ≤ ((D∩T).card:ℝ)) ≤
      2*Real.exp (-(ν^2*μ)/(6*K)) := by
  classical
  dsimp only
  let space := (A.biUnion part).powerset
  let P := fun D : ↥space => outcomeMass part A q D.val
  let X := fun D : ↥space => ((D.val∩T).card:ℝ)
  let μ := (q/p)*(T.card:ℝ)
  have hμ : 0 ≤ μ := mul_nonneg (div_nonneg hq hp.le) (Nat.cast_nonneg _)
  have positive (D : ↥space) : 0 ≤ P D :=
    Finset.prod_nonneg fun j hj => cond_nonneg _ _ hq hq1 ((active j hj).symm ▸ hp)
  have bound t : FiniteBlockChernoff.mgf P X K t ≤ Real.exp ((Real.exp t-1)*μ/K) := by
    dsimp only [FiniteBlockChernoff.mgf,P,X]
    rw [Finset.sum_coe_sort (s := space) (f := fun D => outcomeMass part A q D * Real.exp (t*(((D∩T).card:ℝ)/K)))]
    apply le_trans _ (marked_envelope part A dis T inside hp hq hq1 active hK cap t)
    apply le_of_eq
    refine Finset.sum_congr rfl (fun D _ => ?_)
    rw [show t*(((D∩T).card:ℝ)/K) = (t/K)*((D∩T).card:ℝ) by ring]
  rw [event_as_subtype]
  exact FiniteBlockChernoff.relative_tail P X positive hμ hK hν hν1 bound

end SteinerConditionalPieces
