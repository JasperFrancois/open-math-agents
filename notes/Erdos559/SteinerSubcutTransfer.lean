import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import notes.Erdos559.SteinerConditionalLaw
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import notes.Erdos559.SteinerDensePair


/-!
# Conditional regularity transfer under a parent density bound

This module formalizes the bounded-density case of Lemma 5.10 and its cut
estimate in Draganić and Petrova, *Size-Ramsey numbers of graphs with maximum
degree three*, https://arxiv.org/abs/2207.05048.

Fix the first-stage clique blocks and the red graph before thinning. For
a family of M prescribed regular parent pairs with red densities between
γp and 2p, the explicit finite threshold gives conditional failure probability
at most 2M exp(−n). Along growing designs at the prescribed sampling rate,
`SteinerSubcutTransfer.family_whp` proves that this probability tends to zero
for a fixed finite family of linear-sized pairs. The upper density bound is
available on parent cuts covered by the upper-uniformity hypothesis.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace FiniteBlockChernoff
variable {Ω : Type*} [Fintype Ω]

noncomputable def eventMass (p : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  ∑ a, if P a then p a else 0

noncomputable def mean (p X : Ω → ℝ) : ℝ := ∑ a, p a * X a

noncomputable def mgf (p X : Ω → ℝ) (B t : ℝ) : ℝ :=
  ∑ a, p a * Real.exp (t * (X a / B))

theorem event_or_le (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (P Q : Ω → Prop) :
    eventMass p (fun a => P a ∨ Q a) ≤ eventMass p P + eventMass p Q := by
  classical
  unfold eventMass
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases first : P a <;> by_cases second : Q a <;> simp [first,second,hp]

theorem exponential_markov (p X : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (P : Ω → Prop) (t a B : ℝ)
    (onEvent : ∀ ω, P ω → a ≤ t*(X ω/B)) :
    eventMass p P ≤ Real.exp (-a) * mgf p X B t := by
  classical
  unfold eventMass mgf
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hit : P ω
  · rw [if_pos hit]
    have scale : 1 ≤ Real.exp (-a)*Real.exp (t*(X ω/B)) := by
      rw [←Real.exp_add]
      exact (Real.exp_zero.symm).trans_le (Real.exp_le_exp.mpr (by linarith [onEvent ω hit]))
    calc
      _ = p ω * 1 := (mul_one _).symm
      _ ≤ p ω * (Real.exp (-a)*Real.exp (t*(X ω/B))) := mul_le_mul_of_nonneg_left scale (hp ω)
      _ = _ := by ring
  · rw [if_neg hit]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hp ω) (Real.exp_pos _).le)

/-- A global MGF envelope implies a multiplicative tail around `μ`.
Both endpoint events are included. -/
theorem relative_tail (p X : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    {μ B ν : ℝ} (hμ : 0 ≤ μ) (hB : 0 < B) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (envelope : ∀ t : ℝ, mgf p X B t ≤ Real.exp ((Real.exp t-1)*μ/B)) :
    eventMass p (fun a => X a ≤ (1-ν)*μ ∨ (1+ν)*μ ≤ X a) ≤
      2*Real.exp (-(ν^2*μ)/(6*B)) := by
  classical
  have tail (P : Ω → Prop) (t a : ℝ) (onEvent : ∀ ω, P ω → a ≤ t*(X ω/B)) :
      eventMass p P ≤ Real.exp (-a + (Real.exp t-1)*μ/B) := by
    calc
      _ ≤ _ := exponential_markov p X hp P t a B onEvent
      _ ≤ Real.exp (-a)*Real.exp ((Real.exp t-1)*μ/B) :=
        mul_le_mul_of_nonneg_left (envelope t) (Real.exp_pos _).le
      _ = _ := (Real.exp_add ..).symm
  have upper : eventMass p (fun a => (1+ν)*μ ≤ X a) ≤ Real.exp (-(ν^2*μ)/(6*B)) := by
    let t := Real.log (1+ν/2)
    have ht : 0 ≤ t := Real.log_nonneg (by linarith)
    have expt : Real.exp t = 1+ν/2 := Real.exp_log (by linarith)
    have h := tail (fun a => (1+ν)*μ ≤ X a) t (t*((1+ν)*μ/B))
      (fun ω hit => mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hit hB.le) ht)
    rw [expt] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have gap := mul_le_mul_of_nonpos_left (RamseyWeightedChernoff.tilt_gap hν.le hν1)
      (neg_nonpos.mpr (div_nonneg hμ hB.le))
    change -(μ/B)*(ν^2/6) ≥ -(μ/B)*((1+ν)*t-ν/2) at gap
    convert gap using 1 <;> ring
  have lower : eventMass p (fun a => X a ≤ (1-ν)*μ) ≤ Real.exp (-(ν^2*μ)/(6*B)) := by
    let t := Real.log (1-ν/2)
    have ht : t ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have expt : Real.exp t = 1-ν/2 := Real.exp_log (by linarith)
    have h := tail (fun a => X a ≤ (1-ν)*μ) t (t*((1-ν)*μ/B))
      (fun ω hit => mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hit hB.le) ht)
    rw [expt] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have gap : ν^2/6 ≤ (1-ν)*t+ν/2 :=
      le_trans (by nlinarith only [sq_nonneg ν] : ν^2/6 ≤ ν^2/4)
        (RamseyWeightedChernoff.lower_tilt_gap hν.le hν1)
    have mult := mul_le_mul_of_nonpos_left gap (neg_nonpos.mpr (div_nonneg hμ hB.le))
    calc
      _ = -(μ/B)*((1-ν)*t+ν/2) := by ring
      _ ≤ -(μ/B)*(ν^2/6) := mult
      _ = _ := by ring
  exact (event_or_le p hp _ _).trans ((add_le_add lower upper).trans_eq (by ring))

/-- One-block bound valid at positive and negative tilts. -/
theorem bounded_block_mgf (p X : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (total : ∑ a,p a = 1)
    {B : ℝ} (hB : 0 < B) (bounded : ∀ a, 0 ≤ X a ∧ X a ≤ B) (t : ℝ) :
    mgf p X B t ≤ Real.exp ((Real.exp t-1) * mean p X / B) := by
  have term (ω : Ω) :
      p ω * Real.exp (t*(X ω/B)) ≤ p ω + ((Real.exp t-1)/B)*(p ω*X ω) := by
    let u := X ω / B
    have zero : 0 ≤ u := div_nonneg (bounded ω).1 hB.le
    have one : u ≤ 1 := (div_le_one hB).mpr (bounded ω).2
    have cv := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
      (sub_nonneg.mpr one) zero (by ring : (1-u)+u=1)
    have chord : Real.exp (t*u) ≤ (1-u)+u*Real.exp t := by
      simpa only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one,mul_comm u t] using cv
    calc
      _ ≤ p ω*((1-u)+u*Real.exp t) := mul_le_mul_of_nonneg_left chord (hp ω)
      _ = _ := by dsimp [u]; ring
  calc
    _ ≤ ∑ ω, (p ω + ((Real.exp t-1)/B)*(p ω*X ω)) :=
      Finset.sum_le_sum fun ω _ => term ω
    _ = ((Real.exp t-1)*mean p X/B)+1 := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,total,mean]; ring
    _ ≤ _ := Real.add_one_le_exp _

end FiniteBlockChernoff

namespace ConditionalCutMoment

open SteinerCut SteinerEdgePartition SteinerConditioning BlockPartition BlockThinning FiniteBernoulli
variable {I V : Type*} [Fintype V]

noncomputable def blockLaw (B : I → Finset V) (A : Finset I) (q : ℝ)
    (i : I) (D : Finset (Sym2 V)) : ℝ :=
  if i ∈ A then condMass (blockEdges B i) D q else if D = ∅ then 1 else 0

theorem outcome_product (B : I → Finset V) (s A : Finset I) (sub : A ⊆ s)
    (E : Finset (Sym2 V)) (q : ℝ) :
    conditionalOutcome B s A E q = ∏ i ∈ s, blockLaw B A q i (E ∩ blockEdges B i) := by
  rw [conditionalOutcome, ← Finset.prod_sdiff (f := fun i => blockLaw B A q i (E ∩ blockEdges B i)) sub,
    mul_comm]
  apply congrArg₂ (·*·)
  · exact Finset.prod_congr rfl fun i hi => by simp only [blockLaw,if_neg (Finset.mem_sdiff.mp hi).2]
  · exact Finset.prod_congr rfl fun i hi => by simp only [blockLaw,if_pos hi]

theorem block_normalized (B : I → Finset V) (A : Finset I) (i : I) (q : ℝ)
    (pos : ∀ j ∈ A, 0 < activeProb (blockEdges B j) q) :
    ∑ D ∈ (blockEdges B i).powerset, blockLaw B A q i D = 1 := by
  by_cases hi : i ∈ A
  · simpa only [blockLaw, if_pos hi] using cond_sum _ q (pos i hi)
  · simp [blockLaw,hi]

/-- Product observables on the individual edge blocks factor under the conditional law. -/
theorem independent_observables (B : I → Finset V) (s A : Finset I) (design : PairDesign B s)
    (sub : A ⊆ s) (q : ℝ) (g : I → Finset (Sym2 V) → ℝ) :
    (∑ E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset,
        conditionalOutcome B s A E q * ∏ i ∈ s, g i (E ∩ blockEdges B i)) =
      ∏ i ∈ s, ∑ D ∈ (blockEdges B i).powerset, blockLaw B A q i D * g i D := by
  rw [←union_edges B s design]
  simp_rw [outcome_product B s A sub, ← Finset.prod_mul_distrib]
  exact partition_function s (blockEdges B) (fun i D => blockLaw B A q i D * g i D)
    (disjoint_edges B s design)

theorem one_block_expectation (B : I → Finset V) (s A : Finset I) (design : PairDesign B s)
    (sub : A ⊆ s) (q : ℝ) (pos : ∀ j ∈ A, 0 < activeProb (blockEdges B j) q)
    {i : I} (hi : i ∈ s) (f : Finset (Sym2 V) → ℝ) :
    (∑ E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset,
        conditionalOutcome B s A E q * f (E ∩ blockEdges B i)) =
      ∑ D ∈ (blockEdges B i).powerset, blockLaw B A q i D * f D := by
  let g (j : I) (D : Finset (Sym2 V)) := if j = i then f D else 1
  have atE (E : Finset (Sym2 V)) : (∏ j ∈ s, g j (E ∩ blockEdges B j)) = f (E ∩ blockEdges B i) := by
    rw [Finset.prod_eq_single_of_mem i hi (fun j _ hji => by simp [g,hji])]
    simp [g]
  have eqn := independent_observables B s A design sub q g
  simp_rw [atE] at eqn
  rw [eqn, Finset.prod_eq_single_of_mem i hi]
  · simp [g]
  · intro j _ hji
    simpa only [g, if_neg hji, mul_one] using block_normalized B A j q pos

theorem statistic_sum (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    (E T : Finset (Sym2 V)) (sub : E ⊆ (⊤ : SimpleGraph V).edgeFinset) :
    (E ∩ T).card = ∑ i ∈ s, ((E ∩ blockEdges B i) ∩ T).card := by
  have h : E ∩ T ⊆ s.biUnion (blockEdges B) := by
    rw [union_edges B s design]
    exact Finset.inter_subset_left.trans sub
  have eqn := sum_inter_card s (blockEdges B) (disjoint_edges B s design) (E ∩ T) h
  simpa only [Finset.inter_right_comm E T] using eqn.symm

theorem statistic_bound {α : Type*} [DecidableEq α] (S D T : Finset α) (sub : D ⊆ S) :
    (D ∩ T).card ≤ (S ∩ T).card :=
  Finset.card_le_card (Finset.inter_subset_inter_right sub)

theorem block_marked_mean {α : Type*} [DecidableEq α] (S T : Finset α) (q : ℝ)
    (pos : 0 < activeProb S q) :
    (∑ D ∈ S.powerset, condMass S D q * ((D ∩ T).card : ℝ)) =
      (q / activeProb S q) * (S ∩ T).card := by
  have count (D : Finset α) (hD : D ∈ S.powerset) :
      ((D ∩ T).card : ℝ) = ∑ e ∈ S ∩ T, if e ∈ D then (1:ℝ) else 0 := by
    have get : (S ∩ T).filter (· ∈ D) = D ∩ T := by
      ext e
      have incl := Finset.mem_powerset.mp hD
      simp only [Finset.mem_filter, Finset.mem_inter]
      aesop
    simp only [Finset.sum_boole,get]
  calc
    _ = ∑ D ∈ S.powerset, ∑ e ∈ S ∩ T, if e ∈ D then condMass S D q else 0 := by
      apply Finset.sum_congr rfl
      intro D hD
      rw [count D hD, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    _ = ∑ e ∈ S ∩ T, ∑ D ∈ S.powerset, if e ∈ D then condMass S D q else 0 := Finset.sum_comm
    _ = ∑ _e ∈ S ∩ T, q / activeProb S q :=
      Finset.sum_congr rfl fun e he => cond_marginal S q (Finset.mem_inter.mp he).1 pos
    _ = _ := by simp [mul_comm]

/-- The conditional moment generating function is the product of the moments
of the bounded marked counts in the active blocks. -/
theorem block_mgf (B : I → Finset V) (s A : Finset I) (design : PairDesign B s)
    (sub : A ⊆ s) (T : Finset (Sym2 V)) (q t : ℝ) :
    (∑ E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset,
        conditionalOutcome B s A E q * Real.exp (t * ((E ∩ T).card : ℝ))) =
      ∏ i ∈ A, ∑ D ∈ (blockEdges B i).powerset,
        condMass (blockEdges B i) D q * Real.exp (t * ((D ∩ T).card : ℝ)) := by
  let g (_ : I) (D : Finset (Sym2 V)) := Real.exp (t * ((D ∩ T).card : ℝ))
  have factor (E : Finset (Sym2 V)) (he : E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset) :
      Real.exp (t * ((E ∩ T).card : ℝ)) = ∏ i ∈ s, g i (E ∩ blockEdges B i) := by
    rw [statistic_sum B s design E T (Finset.mem_powerset.mp he), Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
  calc
    _ = ∑ E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset,
       conditionalOutcome B s A E q * ∏ i ∈ s, g i (E ∩ blockEdges B i) :=
      Finset.sum_congr rfl fun E he => congrArg (conditionalOutcome B s A E q * ·) (factor E he)
    _ = ∏ i ∈ s, ∑ D ∈ (blockEdges B i).powerset, blockLaw B A q i D * g i D :=
      independent_observables B s A design sub q g
    _ = ∏ i ∈ A, ∑ D ∈ (blockEdges B i).powerset, blockLaw B A q i D * g i D := by
      symm
      apply Finset.prod_subset sub
      intro i _ inactive
      simp [blockLaw,inactive,g,ite_mul]
    _ = _ := Finset.prod_congr rfl fun i hi => by simp only [blockLaw,if_pos hi,g]

/-- For marked edges in active blocks with common activation probability `p`,
the expected total number surviving is exactly `(q/p) * |T|`. -/
theorem expected_marked (B : I → Finset V) (s A : Finset I) (design : PairDesign B s)
    (sub : A ⊆ s) (T : Finset (Sym2 V)) (inside : T ⊆ A.biUnion (blockEdges B))
    {p q : ℝ} (hp : 0 < p) (rate : ∀ i ∈ A, activeProb (blockEdges B i) q = p) :
    (∑ E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset, conditionalOutcome B s A E q * ((E ∩ T).card : ℝ)) =
      (q/p) * T.card := by
  have pos (i) (hi : i ∈ A) : 0 < activeProb (blockEdges B i) q := (rate i hi).symm ▸ hp
  let g (i : I) (E : Finset (Sym2 V)) := (((E ∩ blockEdges B i) ∩ T).card : ℝ)
  have atE (E : Finset (Sym2 V)) (he : E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset) :
      ((E ∩ T).card : ℝ) = ∑ i ∈ s, g i E := by
    dsimp only [g]
    exact_mod_cast statistic_sum B s design E T (Finset.mem_powerset.mp he)
  have terms (i : I) (hi : i ∈ s) :
      (∑ E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset, conditionalOutcome B s A E q * g i E) =
        if i ∈ A then (q/p)*((T ∩ blockEdges B i).card:ℝ) else 0 := by
    rw [one_block_expectation B s A design sub q pos hi (fun D => ((D ∩ T).card:ℝ))]
    by_cases ha : i ∈ A
    · simp only [blockLaw,if_pos ha,block_marked_mean _ T q (pos i ha),rate i ha,Finset.inter_comm T]
    · simp [blockLaw,ha,ite_mul]
  have pw : (A : Set I).PairwiseDisjoint (blockEdges B) :=
    fun i hi j hj ne => disjoint_edges B s design (sub hi) (sub hj) ne
  calc
    _ = ∑ E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset,
        ∑ i ∈ s, conditionalOutcome B s A E q * g i E :=
      Finset.sum_congr rfl fun E he => by rw [atE E he, Finset.mul_sum]
    _ = ∑ i ∈ s, ∑ E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset, conditionalOutcome B s A E q * g i E := Finset.sum_comm
    _ = ∑ i ∈ s, if i ∈ A then (q/p)*((T ∩ blockEdges B i).card:ℝ) else 0 := Finset.sum_congr rfl terms
    _ = (q/p)*T.card := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub, ← Finset.mul_sum]
      congr 1
      exact_mod_cast sum_inter_card A (blockEdges B) pw T inside

end ConditionalCutMoment

namespace ConditionalCutTail

open SteinerCut SteinerEdgePartition SteinerConditioning BlockThinning ConditionalCutMoment
variable {I V : Type*} [Fintype V]

theorem bounded_marked_mgf {α : Type*} [DecidableEq α] (S T : Finset α) (q : ℝ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (pos : 0 < activeProb S q)
    (K : ℝ) (hK : 0 < K) (cap : ((S ∩ T).card:ℝ) ≤ K) (t : ℝ) :
    (∑ D ∈ S.powerset, condMass S D q * Real.exp ((t/K)*((D ∩ T).card:ℝ))) ≤
      Real.exp ((Real.exp t-1) * ((q/activeProb S q)*((S ∩ T).card:ℝ))/K) := by
  classical
  let pD := fun D : ↥S.powerset => condMass S D.val q
  let X := fun D : ↥S.powerset => (((D.val ∩ T).card):ℝ)
  have norm : ∑ D, pD D = 1 := by
    dsimp only [pD]
    rw [Finset.sum_coe_sort (s := S.powerset) (f := fun D : Finset α => condMass S D q)]
    exact cond_sum S q pos
  have bounded (D : ↥S.powerset) : 0 ≤ X D ∧ X D ≤ K := by
    refine ⟨Nat.cast_nonneg _, le_trans ?_ cap⟩
    dsimp only [X]
    exact_mod_cast statistic_bound S D.val T (Finset.mem_powerset.mp D.property)
  have h := FiniteBlockChernoff.bounded_block_mgf pD X
    (fun D => cond_nonneg S D.val hq hq1 pos) norm hK bounded t
  dsimp only [FiniteBlockChernoff.mgf,FiniteBlockChernoff.mean,pD,X] at h
  rw [Finset.sum_coe_sort (s := S.powerset) (f := fun D : Finset α => condMass S D q * Real.exp (t*(((D∩T).card:ℝ)/K))),
    Finset.sum_coe_sort (s := S.powerset) (f := fun D : Finset α => condMass S D q * ((D∩T).card:ℝ)), block_marked_mean S T q pos] at h
  apply le_trans _ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro D _
  rw [show t/K*((D ∩ T).card:ℝ) = t*(((D ∩ T).card:ℝ)/K) by ring]

theorem conditional_mgf_bound (F : I → Finset V) (s A : Finset I) (design : PairDesign F s)
    (sub : A ⊆ s) (T : Finset (Sym2 V)) (inside : T ⊆ A.biUnion (blockEdges F))
    {p q K : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (active : ∀ i ∈ A, activeProb (blockEdges F i) q = p)
    (hK : 0 < K) (cap : ∀ i ∈ A, ((blockEdges F i ∩ T).card:ℝ) ≤ K) (t : ℝ) :
    (∑ E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset, conditionalOutcome F s A E q *
      Real.exp ((t/K)*((E∩T).card:ℝ))) ≤
      Real.exp ((Real.exp t-1)*((q/p)*T.card)/K) := by
  classical
  let m := fun i => (q/p)*((blockEdges F i ∩ T).card:ℝ)
  have pos (i) (hi : i ∈ A) : 0 < activeProb (blockEdges F i) q := (active i hi).symm ▸ hp
  have dis : (A : Set I).PairwiseDisjoint (blockEdges F) :=
    fun i hi j hj ne => disjoint_edges F s design (sub hi) (sub hj) ne
  have tot : ∑ i ∈ A,m i = (q/p)*T.card := by
    dsimp only [m]
    rw [←Finset.mul_sum]
    congr 1
    calc
      _ = ∑ i ∈ A, ((T ∩ blockEdges F i).card:ℝ) :=
        Finset.sum_congr rfl fun i _ => by rw [Finset.inter_comm]
      _ = _ := by exact_mod_cast FiniteBernoulli.sum_inter_card A (blockEdges F) dis T inside
  rw [block_mgf F s A design sub T q (t/K)]
  calc
    _ ≤ ∏ i ∈ A,Real.exp ((Real.exp t-1)*m i/K) := by
      apply Finset.prod_le_prod
      · intro i hi
        exact Finset.sum_nonneg fun D _ => mul_nonneg (cond_nonneg _ _ hq hq1 (pos i hi)) (Real.exp_pos _).le
      · intro i hi
        simpa only [m, active i hi] using
          bounded_marked_mgf (blockEdges F i) T q hq hq1 (pos i hi) K hK (cap i hi) t
    _ = Real.exp (∑ i ∈ A, (Real.exp t-1)*m i/K) := (Real.exp_sum ..).symm
    _ = _ := by rw [←tot]; congr 1; simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]

theorem conditional_event_as_subtype (F : I → Finset V) (s A : Finset I) (q : ℝ)
    (bad : Finset (Sym2 V) → Prop) :
    conditionalBad F s A q bad = FiniteBlockChernoff.eventMass
      (fun E : ↥(⊤ : SimpleGraph V).edgeFinset.powerset => conditionalOutcome F s A E.val q)
      (fun E => bad E.val) := by
  classical
  unfold conditionalBad FiniteBlockChernoff.eventMass
  rw [← Finset.sum_coe_sort (s := (⊤ : SimpleGraph V).edgeFinset.powerset)
    (f := fun E => if bad E then conditionalOutcome F s A E q else 0)]

/-- A two-sided tail for the number of marked red edges surviving a fixed first-stage sample. -/
theorem marked_edges_tail (F : I → Finset V) (s A : Finset I) (design : PairDesign F s)
    (sub : A ⊆ s) (T : Finset (Sym2 V)) (inside : T ⊆ A.biUnion (blockEdges F))
    {p q K ν : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (active : ∀ i ∈ A, activeProb (blockEdges F i) q = p)
    (hK : 0 < K) (cap : ∀ i ∈ A, ((blockEdges F i ∩ T).card:ℝ) ≤ K)
    (hν : 0 < ν) (hν1 : ν ≤ 1) :
    let μ := (q/p)*(T.card:ℝ)
    conditionalBad F s A q (fun E =>
      ((E∩T).card:ℝ) ≤ (1-ν)*μ ∨ (1+ν)*μ ≤ ((E∩T).card:ℝ)) ≤
        2*Real.exp (-(ν^2*μ)/(6*K)) := by
  classical
  dsimp only
  let space := (⊤ : SimpleGraph V).edgeFinset.powerset
  let P := fun E : ↥space => conditionalOutcome F s A E.val q
  let X := fun E : ↥space => ((E.val ∩ T).card:ℝ)
  let μ := (q/p)*(T.card:ℝ)
  have hμ : 0 ≤ μ := mul_nonneg (div_nonneg hq hp.le) (Nat.cast_nonneg _)
  have nonneg (E : ↥space) : 0 ≤ P E := by
    unfold P conditionalOutcome
    apply mul_nonneg
    · exact Finset.prod_nonneg fun i hi => cond_nonneg _ _ hq hq1 ((active i hi).symm ▸ hp)
    · exact Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
  have env (t : ℝ) : FiniteBlockChernoff.mgf P X K t ≤ Real.exp ((Real.exp t-1)*μ/K) := by
    dsimp only [FiniteBlockChernoff.mgf, P, X]
    rw [Finset.sum_coe_sort (s := space) (f := fun E => conditionalOutcome F s A E q * Real.exp (t*(((E∩T).card:ℝ)/K)))]
    apply le_trans _ (conditional_mgf_bound F s A design sub T inside hp hq hq1 active hK cap t)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro E _
    rw [show t*(((E ∩ T).card:ℝ)/K) = (t/K)*((E∩T).card:ℝ) by ring]
  have tail := FiniteBlockChernoff.relative_tail P X nonneg hμ hK hν hν1 env
  rw [conditional_event_as_subtype]
  exact tail

end ConditionalCutTail

/-! A red cut in the thinned graph is the marked-edge count in an ordinary outcome. -/
open Finset SimpleGraph CrossPairCount
open scoped Classical
namespace RedCutStatistic
variable {V : Type*}

theorem across_outcome (R : SimpleGraph V) (U W : Finset V) (E : Finset (Sym2 V)) :
    across (R ⊓ fromEdgeSet (E : Set (Sym2 V))) U W = E ∩ across R U W := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := Finset.mem_image.mp h
    simp only [SimpleGraph.mk_mem_interedges_iff] at hm
    obtain ⟨hx,hy,edge⟩ := hm
    refine Finset.mem_inter.mpr ⟨edge.2.1, Finset.mem_image.mpr ⟨(x,y),?_,rfl⟩⟩
    simp only [SimpleGraph.mk_mem_interedges_iff]
    exact ⟨hx,hy,edge.1⟩
  · intro h
    obtain ⟨ein,er⟩ := Finset.mem_inter.mp h
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := Finset.mem_image.mp er
    simp only [SimpleGraph.mk_mem_interedges_iff] at hm
    obtain ⟨hx,hy,edge⟩ := hm
    refine Finset.mem_image.mpr ⟨(x,y),?_,rfl⟩
    simp only [SimpleGraph.mk_mem_interedges_iff]
    exact ⟨hx,hy,edge,ein,R.ne_of_adj edge⟩

theorem interedge_count (R : SimpleGraph V) (U W : Finset V) (disj : Disjoint U W)
    (E : Finset (Sym2 V)) :
    ((R ⊓ fromEdgeSet (E : Set (Sym2 V))).interedges U W).card = (E ∩ across R U W).card := by
  exact (across_card_inst _ _ U W disj).symm.trans (congrArg Finset.card (across_outcome R U W E))

end RedCutStatistic

namespace RedCutStatistic
open BlockThinning SteinerCut SteinerEdgeBudget SteinerEdgePartition SteinerConditioning CrossPairCount
open scoped Classical
variable {I V : Type*} [Fintype V]

theorem inside_active (B : I → Finset V) (A : Finset I) (R : SimpleGraph V)
    (hR : R ≤ blockGraph B A) (U W : Finset V) : across R U W ⊆ A.biUnion (blockEdges B) := by
  classical
  rintro e he
  obtain ⟨⟨x,y⟩,hm,rfl⟩ := Finset.mem_image.mp he
  have red := (R.mk_mem_interedges_iff.mp hm).2.2
  obtain ⟨ne,i,hi,hx,hy⟩ := hR red
  refine Finset.mem_biUnion.mpr ⟨i,hi,?_⟩
  change s(x,y) ∈ (cliqueOn (B i)).edgeFinset
  apply SimpleGraph.mem_edgeFinset.mpr
  exact (cliqueOn_adj _ _ _).mpr ⟨ne,hx,hy⟩

theorem conditional_cut_count (B : I → Finset V) (blocks A : Finset I) (design : PairDesign B blocks)
    (sub : A ⊆ blocks) (R : SimpleGraph V) (hR : R ≤ blockGraph B A)
    (U W : Finset V) (disj : Disjoint U W) {C : ℕ} (hC : 2 ≤ C)
    (size : ∀ i ∈ A, (B i).card ≤ C) {p q ν : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (active : ∀ i ∈ A, activeProb (blockEdges B i) q = p) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    let μ := (q/p)*((R.interedges U W).card:ℝ)
    conditionalBad B blocks A q (fun E =>
      let red : SimpleGraph V := R ⊓ fromEdgeSet (E : Set (Sym2 V))
      ((red.interedges U W).card:ℝ) ≤ (1-ν)*μ ∨ (1+ν)*μ ≤ ((red.interedges U W).card:ℝ)) ≤
        2*Real.exp (-(ν^2*μ)/(6*(C.choose 2:ℝ))) := by
  let T := across R U W
  have cap (i) (hi : i ∈ A) : ((blockEdges B i ∩ T).card:ℝ) ≤ (C.choose 2:ℝ) := by
    have sz : (blockEdges B i).card = (B i).card.choose 2 :=
      (Set.ncard_eq_toFinset_card' (cliqueOn (B i)).edgeSet).symm.trans (cliqueOn_count (B i))
    have natural := (Finset.card_le_card (Finset.inter_subset_left : blockEdges B i ∩ T ⊆ blockEdges B i)).trans
      (sz.trans_le (Nat.choose_le_choose 2 (size i hi)))
    exact_mod_cast natural
  have pos : 0 < (C.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos hC
  have bound := ConditionalCutTail.marked_edges_tail B blocks A design sub T (inside_active B A R hR U W)
    hp hq hq1 active pos cap hν hν1
  dsimp only
  simpa only [T, across_card_inst R _ U W disj, interedge_count R U W disj] using bound

end RedCutStatistic

namespace RedCutStatistic
open Finset SteinerConditioning SteinerCut SteinerEdgePartition BlockThinning
open scoped Classical

theorem sum_union {X J : Type*} (Ω : Finset X) (v : X → ℝ) (positive : ∀ x ∈ Ω, 0 ≤ v x)
    (js : Finset J) (P : J → X → Prop) :
    (∑ x ∈ Ω, if ∃ j ∈ js, P j x then v x else 0) ≤
      ∑ j ∈ js, ∑ x ∈ Ω, if P j x then v x else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  have pos (j) (_ : j ∈ js) : 0 ≤ (if P j x then v x else 0) := by
    split_ifs <;> simp [positive x hx]
  by_cases hit : ∃ j ∈ js, P j x
  · obtain ⟨j,hj,yes⟩ := hit
    rw [if_pos ⟨j,hj,yes⟩]
    simpa only [if_pos yes] using Finset.single_le_sum (f:=fun i => if P i x then v x else 0) pos hj
  · rw [if_neg hit]
    exact Finset.sum_nonneg pos

theorem family_tail {I V J : Type*} [Fintype V] (B : I → Finset V) (blocks A : Finset I)
    (design : PairDesign B blocks) (sub : A⊆blocks) (R : SimpleGraph V) (hR : R ≤ blockGraph B A)
    (js : Finset J) (U W : J → Finset V) (disj : ∀ j∈js, Disjoint (U j) (W j))
    {C : ℕ} (hC : 2 ≤ C) (size : ∀ i∈A, (B i).card≤C)
    {p q ν m : ℝ} (hp : 0<p) (hq : 0≤q) (hq1 : q≤1)
    (active : ∀ i∈A, activeProb (blockEdges B i) q=p) (hν : 0<ν) (hν1 : ν≤1)
    (lower : ∀ j∈js, m ≤ (q/p)*((R.interedges (U j) (W j)).card:ℝ)) :
    let μ := fun j => (q/p)*((R.interedges (U j) (W j)).card:ℝ)
    let failed := fun j (E : Finset (Sym2 V)) =>
      let x : ℝ := ((R ⊓ fromEdgeSet (E : Set (Sym2 V))).interedges (U j) (W j)).card
      x ≤ (1-ν)*μ j ∨ (1+ν)*μ j ≤ x
    conditionalBad B blocks A q (fun E => ∃ j∈js, failed j E) ≤
      (js.card:ℝ) * (2*Real.exp (-(ν^2*m)/(6*(C.choose 2:ℝ)))) := by
  dsimp only
  let P := fun j (E : Finset (Sym2 V)) =>
    let μ := (q/p)*((R.interedges (U j) (W j)).card:ℝ)
    let x : ℝ := ((R ⊓ fromEdgeSet (E : Set (Sym2 V))).interedges (U j) (W j)).card
    x ≤ (1-ν)*μ ∨ (1+ν)*μ ≤ x
  change conditionalBad B blocks A q (fun E => ∃ j∈js, P j E) ≤ _
  have posK : 0 < (C.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos hC
  have prob (E : Finset (Sym2 V)) (_ : E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset) :
      0 ≤ conditionalOutcome B blocks A E q := by
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i hi => cond_nonneg _ _ hq hq1 ((active i hi) ▸ hp))
    · apply Finset.prod_nonneg
      intro i _
      split_ifs <;> norm_num
  have fixed (j) (hj : j∈js) : conditionalBad B blocks A q (P j) ≤ 2*Real.exp (-(ν^2*m)/(6*(C.choose 2:ℝ))) := by
    have h := conditional_cut_count B blocks A design sub R hR (U j) (W j) (disj j hj) hC size hp hq hq1 active hν hν1
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact neg_le_neg (mul_le_mul_of_nonneg_left (lower j hj) (sq_nonneg _))
  calc
    _ ≤ ∑ j∈js, conditionalBad B blocks A q (P j) := by
      unfold conditionalBad
      refine le_trans (le_of_eq ?_) (sum_union _ _ prob js P)
      apply Finset.sum_congr rfl
      intro E _
      by_cases hit : ∃ j∈js, P j E <;> simp only [hit, if_true, if_false]
    _ ≤ ∑ _j∈js, 2*Real.exp (-(ν^2*m)/(6*(C.choose 2:ℝ))) := Finset.sum_le_sum fixed
    _ = _ := by simp

end RedCutStatistic

namespace RedCutStatistic
open Finset SteinerConditioning SteinerCut SteinerEdgePartition BlockThinning
open scoped Classical
variable {I V J : Type*} [Fintype V]

theorem exponentially_small_family {k n : ℕ} {ν m B : ℝ} (hB : 0<B)
    (count : k≤4^n) (threshold : 6*B*(n:ℝ)*(Real.log 4+1) ≤ ν^2*m) :
    (k:ℝ)*(2*Real.exp (-(ν^2*m)/(6*B))) ≤ 2*Real.exp (-(n:ℝ)) := by
  have hc : (k:ℝ) ≤ (4:ℝ)^n := by exact_mod_cast count
  have he : (n:ℝ)*(Real.log 4+1) ≤ ν^2*m/(6*B) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith only [threshold])
  have p4 : (4:ℝ)^n = Real.exp ((n:ℝ)*Real.log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<4)]
  calc
    _ ≤ (4:ℝ)^n*(2*Real.exp (-(ν^2*m)/(6*B))) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 2*Real.exp ((n:ℝ)*Real.log 4-ν^2*m/(6*B)) := by
      rw [p4, sub_eq_add_neg, Real.exp_add, neg_div]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

end RedCutStatistic

namespace RedCutStatistic
open Finset SteinerConditioning SteinerCut SteinerEdgePartition BlockThinning
open scoped Classical
theorem family_small {I V J : Type*} [Fintype V] (B : I → Finset V) (blocks A : Finset I)
    (design : PairDesign B blocks) (sub : A⊆blocks) (R : SimpleGraph V) (hR : R ≤ blockGraph B A)
    (js : Finset J) (U W : J → Finset V) (disj : ∀ j∈js, Disjoint (U j) (W j))
    {C : ℕ} (hC : 2 ≤ C) (size : ∀ i∈A, (B i).card≤C)
    {p q ν m : ℝ} (hp : 0<p) (hq : 0≤q) (hq1 : q≤1)
    (active : ∀ i∈A, activeProb (blockEdges B i) q=p) (hν : 0<ν) (hν1 : ν≤1)
    (lower : ∀ j∈js, m ≤ (q/p)*((R.interedges (U j) (W j)).card:ℝ))
    {n : ℕ} (tests : js.card≤4^n)
    (threshold : 6*(C.choose 2:ℝ)*(n:ℝ)*(Real.log 4+1) ≤ ν^2*m) :
    let μ := fun j => (q/p)*((R.interedges (U j) (W j)).card:ℝ)
    let failed := fun j (E : Finset (Sym2 V)) =>
      let x : ℝ := ((R ⊓ fromEdgeSet (E : Set (Sym2 V))).interedges (U j) (W j)).card
      x ≤ (1-ν)*μ j ∨ (1+ν)*μ j ≤ x
    conditionalBad B blocks A q (fun E => ∃ j∈js, failed j E) ≤
      2*Real.exp (-(n:ℝ)) := by
  have K : 0 < (C.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos hC
  exact (family_tail B blocks A design sub R hR js U W disj hC size hp hq hq1 active hν hν1 lower).trans
    (exponentially_small_family K tests threshold)
end RedCutStatistic

open Finset SimpleGraph
open scoped Classical
namespace SparsePairs

noncomputable def density {V : Type*} (G : SimpleGraph V) (X Y : Finset V) : ℝ :=
  ((G.interedges X Y).card:ℝ) / ((X.card:ℝ)*Y.card)

theorem density_nonneg {V : Type*} (G : SimpleGraph V) (X Y : Finset V) :
    0 ≤ density G X Y := by unfold density; positivity

def Regular {V : Type*} (G : SimpleGraph V) (ε p : ℝ) (X Y : Finset V) : Prop :=
  Disjoint X Y ∧ ∀ U ⊆ X, ∀ W ⊆ Y, ε*(X.card:ℝ) ≤ U.card → ε*(Y.card:ℝ) ≤ W.card →
    |density G U W - density G X Y| ≤ ε*p

theorem slicing {V : Type*} (G : SimpleGraph V) {X Y A B : Finset V} {ε α p : ℝ}
    (he : 0 < ε) (lt : ε < α) (half : α ≤ 1/2) (hp : 0 ≤ p) (reg : Regular G ε p X Y)
    (ax : A ⊆ X) (by' : B ⊆ Y) (largeA : α*(X.card:ℝ) ≤ A.card) (largeB : α*(Y.card:ℝ) ≤ B.card) :
    Regular G (ε/α) p A B ∧ |density G A B-density G X Y| ≤ ε*p := by
  have ap : 0 < α := he.trans lt
  have atA := (mul_le_mul_of_nonneg_right lt.le (Nat.cast_nonneg X.card)).trans largeA
  have atB := (mul_le_mul_of_nonneg_right lt.le (Nat.cast_nonneg Y.card)).trans largeB
  have parent := reg.2 A ax B by' atA atB
  refine ⟨⟨reg.1.mono ax by',?_⟩,parent⟩
  intro U hu W hw hU hW
  have threshold (a b c : ℝ) (large : α*a ≤ b) (sub : ε/α*b ≤ c) : ε*a ≤ c := calc
    ε*a = (ε/α)*(α*a) := by field_simp
    _ ≤ (ε/α)*b := mul_le_mul_of_nonneg_left large (by positivity)
    _ ≤ c := sub
  have small := reg.2 U (hu.trans ax) W (hw.trans by')
    (threshold _ _ _ largeA hU) (threshold _ _ _ largeB hW)
  have ehalf : 2*ε ≤ ε/α := (le_div_iff₀ ap).mpr (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr half)])
  calc
    _ ≤ |density G U W-density G X Y| + |density G X Y-density G A B| := abs_sub_le ..
    _ ≤ ε*p + ε*p := add_le_add small (by simpa only [abs_sub_comm (density G X Y)] using parent)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ehalf hp]

theorem thin_regular {V : Type*} (G F : SimpleGraph V) (X Y : Finset V)
    {ε p r ν γ : ℝ} (he : 0 ≤ ε) (he1 : ε ≤ 1) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hn : 0 ≤ ν) (hnε : ν ≤ ε/2) (hg : 0 ≤ γ)
    (reg : Regular G ε p X Y) (baseUpper : density G X Y ≤ 2*p) (baseLower : γ*p ≤ density G X Y)
    (thin : ∀ U ⊆ X, ∀ W ⊆ Y, ε*(X.card:ℝ) ≤ U.card → ε*(Y.card:ℝ) ≤ W.card →
      |density F U W-r*density G U W| ≤ ν*r*density G U W) :
    Regular F (4*ε) (r*p) X Y ∧ (γ/2)*(r*p) ≤ density F X Y := by
  have full := thin X Finset.Subset.rfl Y Finset.Subset.rfl
    (by nlinarith [mul_nonneg (sub_nonneg.mpr he1) (Nat.cast_nonneg (α:=ℝ) X.card)])
    (by nlinarith [mul_nonneg (sub_nonneg.mpr he1) (Nat.cast_nonneg (α:=ℝ) Y.card)])
  have half : ν ≤ 1/2 := by linarith
  constructor
  · refine ⟨reg.1,?_⟩
    intro U hU W hW u w
    have xu : ε*(X.card:ℝ) ≤ U.card :=
      (mul_le_mul_of_nonneg_right (by linarith : ε≤4*ε) (Nat.cast_nonneg X.card)).trans u
    have yw : ε*(Y.card:ℝ) ≤ W.card :=
      (mul_le_mul_of_nonneg_right (by linarith : ε≤4*ε) (Nat.cast_nonneg Y.card)).trans w
    have sub := reg.2 U hU W hW xu yw
    have sampled := thin U hU W hW xu yw
    have upper : density G U W ≤ 3*p := by
      linarith [(abs_le.mp sub).2, mul_le_mul_of_nonneg_right he1 hp]
    have e1 := mul_le_mul_of_nonneg_left upper (mul_nonneg hn hr)
    have e2 := mul_le_mul_of_nonneg_left baseUpper (mul_nonneg hn hr)
    have center : |r*density G U W-r*density G X Y| ≤ r*(ε*p) := by
      rw [← mul_sub,abs_mul,abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left sub hr
    have triangle := abs_sub_le (density F U W) (r*density G U W) (density F X Y)
    have inner := abs_sub_le (r*density G U W) (r*density G X Y) (density F X Y)
    rw [abs_sub_comm (r*density G X Y) (density F X Y)] at inner
    have slack := mul_le_mul_of_nonneg_right hnε (mul_nonneg hr hp)
    have bound : |density F U W-density F X Y| ≤ 5*ν*(r*p)+ε*(r*p) := calc
      _ ≤ |density F U W-r*density G U W| +
          (|r*density G U W-r*density G X Y| + |density F X Y-r*density G X Y|) :=
        triangle.trans (add_le_add le_rfl inner)
      _ ≤ ν*r*density G U W + (r*(ε*p)+ν*r*density G X Y) :=
        add_le_add sampled (add_le_add center full)
      _ ≤ ν*r*(3*p) + (r*(ε*p)+ν*r*(2*p)) := add_le_add e1 (add_le_add le_rfl e2)
      _ = _ := by ring
    nlinarith only [bound,slack,mul_nonneg he (mul_nonneg hr hp)]
  · have lower := (abs_le.mp full).1
    have factor : γ/2*(r*p) ≤ (1-ν)*r*density G X Y := calc
      _ ≤ (1-ν)*r*(γ*p) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr half) (mul_nonneg hr (mul_nonneg hg hp))]
      _ ≤ _ := mul_le_mul_of_nonneg_left baseLower (mul_nonneg (by linarith) hr)
    nlinarith

end SparsePairs


namespace SparsePairs

theorem marked_cut_lower {V : Type*} (G : SimpleGraph V) {X Y U W : Finset V} {ε γ p : ℝ}
    (he : 0 < ε) (reg : Regular G ε p X Y)
    (d : γ*p ≤ density G X Y) (nx : 0 < X.card) (ny : 0 < Y.card)
    (ux : U ⊆ X) (wy : W ⊆ Y) (u : ε*(X.card:ℝ) ≤ U.card) (w : ε*(Y.card:ℝ) ≤ W.card) :
    (γ-ε)*p*ε^2*(X.card:ℝ)*Y.card ≤ ((G.interedges U W).card:ℝ) := by
  have positiveU : 0 < (U.card:ℝ) := (mul_pos he (by exact_mod_cast nx)).trans_le u
  have positiveW : 0 < (W.card:ℝ) := (mul_pos he (by exact_mod_cast ny)).trans_le w
  have low : (γ-ε)*p ≤ density G U W := by linarith [(abs_le.mp (reg.2 U ux W wy u w)).1]
  have sizes : (ε*(X.card:ℝ))*(ε*(Y.card:ℝ)) ≤ (U.card:ℝ)*W.card :=
    mul_le_mul u w (mul_nonneg he.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  calc
    _ = ((γ-ε)*p)*((ε*X.card)*(ε*Y.card)) := by ring
    _ ≤ density G U W*((U.card:ℝ)*W.card) :=
      mul_le_mul low sizes (by positivity) (density_nonneg ..)
    _ = _ := by unfold density; exact div_mul_cancel₀ _ (mul_pos positiveU positiveW).ne'

end SparsePairs


/-!
## Simultaneous conditional regularity transfer

For one fixed red regular pair, test all subcuts on at least an `ε` fraction
of each side. The explicit finite sufficient threshold below makes their
combined failure mass at most `2 exp(-n)`. This specializes the argument in
Claim 3 and Lemma 5.10 of Draganić and Petrova, https://arxiv.org/abs/2207.05048.
-/

namespace SteinerSubcutTransfer
open Finset SimpleGraph SteinerCut SteinerEdgePartition SteinerConditioning BlockThinning SparsePairs
open scoped Classical

variable {I V : Type*} [Fintype V]

omit [Fintype V] in
noncomputable def tests (ε : ℝ) (X Y : Finset V) : Finset (Finset V × Finset V) :=
  (X.powerset ×ˢ Y.powerset).filter fun j =>
    ε*(X.card:ℝ) ≤ j.1.card ∧ ε*(Y.card:ℝ) ≤ j.2.card

omit [Fintype V] in
theorem mem_tests {ε : ℝ} {X Y U W : Finset V} :
    (U,W) ∈ tests ε X Y ↔ U ⊆ X ∧ W ⊆ Y ∧ ε*(X.card:ℝ) ≤ U.card ∧ ε*(Y.card:ℝ) ≤ W.card := by
  simp only [tests, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, and_assoc]

theorem test_count (ε : ℝ) (X Y : Finset V) : (tests ε X Y).card ≤ 4^(Fintype.card V) := calc
  _ ≤ (Finset.univ : Finset (Finset V × Finset V)).card := Finset.card_le_card (Finset.subset_univ _)
  _ = _ := by simp [Fintype.card_prod, Fintype.card_finset, ← mul_pow]

omit [Fintype V] in
def CutFails (R : SimpleGraph V) (E : Finset (Sym2 V)) (U W : Finset V) (r ν : ℝ) : Prop :=
  let μ := r*((R.interedges U W).card:ℝ)
  let x : ℝ := ((R ⊓ fromEdgeSet (E : Set (Sym2 V))).interedges U W).card
  x ≤ (1-ν)*μ ∨ (1+ν)*μ ≤ x

/-- All eligible subcuts are covered by one probability bound. -/
theorem subcut_count_failure (B : I → Finset V) (blocks A : Finset I) (design : PairDesign B blocks)
    (sub : A ⊆ blocks) (R : SimpleGraph V) (hR : R ≤ blockGraph B A) (X Y : Finset V)
    {C : ℕ} (hC : 2 ≤ C) (size : ∀ i∈A, (B i).card ≤ C)
    {p q ν ε γ : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (active : ∀ i∈A, activeProb (blockEdges B i) q=p) (hν : 0<ν) (hν1 : ν≤1)
    (he : 0 < ε) (reg : Regular R ε p X Y) (baseLower : γ*p ≤ density R X Y)
    (nx : 0 < X.card) (ny : 0 < Y.card)
    (threshold : 6*(C.choose 2:ℝ)*(Fintype.card V:ℝ)*(Real.log 4+1) ≤
      ν^2*((γ-ε)*q*ε^2*(X.card:ℝ)*Y.card)) :
    conditionalBad B blocks A q (fun E => ∃ j∈tests ε X Y, CutFails R E j.1 j.2 (q/p) ν) ≤
      2*Real.exp (-(Fintype.card V:ℝ)) := by
  let m := (γ-ε)*q*ε^2*(X.card:ℝ)*Y.card
  have everyDisjoint (j : Finset V × Finset V) (hj : j ∈ tests ε X Y) : Disjoint j.1 j.2 := by
    rcases j with ⟨U,W⟩
    obtain ⟨ux,wy,_,_⟩ := mem_tests.mp hj
    exact reg.1.mono ux wy
  have each (j : Finset V × Finset V) (hj : j ∈ tests ε X Y) :
      m ≤ (q/p)*((R.interedges j.1 j.2).card:ℝ) := by
    rcases j with ⟨U,W⟩
    obtain ⟨ux,wy,u,w⟩ := mem_tests.mp hj
    have low := marked_cut_lower R he reg baseLower nx ny ux wy u w
    calc
      m = (q/p)*((γ-ε)*p*ε^2*(X.card:ℝ)*Y.card) := by dsimp [m]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left low (div_nonneg hq hp.le)
  exact RedCutStatistic.family_small B blocks A design sub R hR (tests ε X Y) Prod.fst Prod.snd
    everyDisjoint hC size hp hq hq1 active hν hν1 each (test_count ε X Y) threshold

omit [Fintype V] in
theorem density_inst (G : SimpleGraph V) (d : DecidableRel G.Adj) (U W : Finset V) :
    density G U W = ((@SimpleGraph.interedges V G d U W).card:ℝ) / ((U.card:ℝ)*W.card) := by
  unfold density
  rw [Subsingleton.elim (fun a b => Classical.propDecidable (G.Adj a b)) d]

omit [Fintype V] in
theorem density_control (R : SimpleGraph V) (E : Finset (Sym2 V)) (U W : Finset V)
    (r ν : ℝ) (survives : ¬ CutFails R E U W r ν) :
    |density (R ⊓ fromEdgeSet (E : Set (Sym2 V))) U W - r*density R U W| ≤ ν*r*density R U W := by
  let x : ℝ := ((R ⊓ fromEdgeSet (E : Set (Sym2 V))).interedges U W).card
  let e : ℝ := (R.interedges U W).card
  let d : ℝ := (U.card:ℝ)*W.card
  have low : (1-ν)*(r*e) < x := lt_of_not_ge (not_or.mp survives).1
  have high : x < (1+ν)*(r*e) := lt_of_not_ge (not_or.mp survives).2
  have count : |x-r*e| ≤ ν*r*e := abs_le.mpr ⟨by linarith only [low],by linarith only [high]⟩
  have sampled : density (R ⊓ fromEdgeSet (E : Set (Sym2 V))) U W = x/d :=
    density_inst _ _ U W
  have old : density R U W = e/d := density_inst _ _ U W
  have dn : 0 ≤ d := by dsimp [d]; positivity
  calc
    _ = |x-r*e|/d := by rw [sampled,old,←mul_div_assoc,←sub_div,abs_div,abs_of_nonneg dn]
    _ ≤ (ν*r*e)/d := div_le_div_of_nonneg_right count dn
    _ = _ := by rw [old]; ring

theorem bad_mono (B : I → Finset V) (blocks A : Finset I) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (pos : ∀ i∈A, 0 < activeProb (blockEdges B i) q)
    {P Q : Finset (Sym2 V) → Prop} (impl : ∀ E, P E → Q E) :
    conditionalBad B blocks A q P ≤ conditionalBad B blocks A q Q := by
  unfold conditionalBad
  apply Finset.sum_le_sum
  intro E _
  have nonneg : 0 ≤ conditionalOutcome B blocks A E q := by
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i hi => cond_nonneg _ _ hq hq1 (pos i hi))
    · exact Finset.prod_nonneg (fun _ _ => by split_ifs <;> norm_num)
  by_cases a : P E
  · simp [a, impl E a]
  · by_cases b : Q E <;> simp [a,b,nonneg]

/-- The thinned red pair has parameter `4ε` and density at least `γq/2` outside
an event of mass at most `2 exp(-n)`. -/
theorem regular_failure (B : I → Finset V) (blocks A : Finset I) (design : PairDesign B blocks)
    (sub : A ⊆ blocks) (R : SimpleGraph V) (hR : R ≤ blockGraph B A) (X Y : Finset V)
    {C : ℕ} (hC : 2 ≤ C) (size : ∀ i∈A, (B i).card ≤ C)
    {p q ν ε γ : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (active : ∀ i∈A, activeProb (blockEdges B i) q=p) (hν : 0<ν) (hν1 : ν≤1)
    (he : 0 < ε) (he1 : ε ≤ 1) (slack : ν ≤ ε/2) (hg : 0 ≤ γ)
    (reg : Regular R ε p X Y) (baseUpper : density R X Y ≤ 2*p) (baseLower : γ*p ≤ density R X Y)
    (nx : 0 < X.card) (ny : 0 < Y.card)
    (threshold : 6*(C.choose 2:ℝ)*(Fintype.card V:ℝ)*(Real.log 4+1) ≤
      ν^2*((γ-ε)*q*ε^2*(X.card:ℝ)*Y.card)) :
    conditionalBad B blocks A q (fun E =>
      let F := R ⊓ fromEdgeSet (E : Set (Sym2 V))
      ¬ (Regular F (4*ε) q X Y ∧ (γ/2)*q ≤ density F X Y)) ≤
      2*Real.exp (-(Fintype.card V:ℝ)) := by
  apply le_trans _ (subcut_count_failure B blocks A design sub R hR X Y hC size hp hq hq1
    active hν hν1 he reg baseLower nx ny threshold)
  apply bad_mono B blocks A hq hq1 (fun i hi => (active i hi).symm ▸ hp)
  intro E bad
  by_contra clean
  have cuts (U : Finset V) (ux : U ⊆ X) (W : Finset V) (wy : W ⊆ Y)
      (largeU : ε*(X.card:ℝ) ≤ U.card) (largeW : ε*(Y.card:ℝ) ≤ W.card) :
      |density (R ⊓ fromEdgeSet (E : Set (Sym2 V))) U W - (q/p)*density R U W| ≤
        ν*(q/p)*density R U W := by
    exact density_control R E U W _ _ (fun fail => clean ⟨(U,W),mem_tests.mpr ⟨ux,wy,largeU,largeW⟩,fail⟩)
  have works := thin_regular R (R ⊓ fromEdgeSet (E : Set (Sym2 V))) X Y he.le he1 hp.le
    (div_nonneg hq hp.le) hν.le slack hg reg baseUpper baseLower cuts
  exact bad (by simpa only [div_mul_cancel₀ _ hp.ne'] using works)

end SteinerSubcutTransfer

namespace SteinerSubcutTransfer
open Finset SimpleGraph SteinerCut SteinerEdgePartition SteinerConditioning BlockThinning SparsePairs
open scoped Classical
variable {I V : Type*} [Fintype V]

omit [Fintype V] in
/-- A non-exceptional upper-uniform host cut supplies the base red-density cap. -/
theorem parent_upper (B : I → Finset V) (A : Finset I) (R : SimpleGraph V)
    (hR : R ≤ blockGraph B A) (X Y : Finset V) {p η : ℝ} (hp : 0 ≤ p) (hη : η ≤ 1)
    (nx : 0 < X.card) (ny : 0 < Y.card) (uniform : ¬ SteinerUpperUniform.BadCut B p η X Y A) :
    density R X Y ≤ 2*p := by
  classical
  have monotone : R.interedges X Y ⊆ (blockGraph B A).interedges X Y := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,red⟩ := R.mk_mem_interedges_iff.mp h
    exact (blockGraph B A).mk_mem_interedges_iff.mpr ⟨hx,hy,hR red⟩
  have count : ((R.interedges X Y).card:ℝ) ≤ (((blockGraph B A).interedges X Y).card:ℝ) := by
    exact_mod_cast Finset.card_le_card monotone
  have cap := le_of_not_gt uniform
  change (((blockGraph B A).interedges X Y).card:ℝ) ≤ (1+η)*p*((X.card:ℝ)*Y.card) at cap
  have dpos : 0 < (X.card:ℝ)*(Y.card:ℝ) :=
    mul_pos (by exact_mod_cast nx) (by exact_mod_cast ny)
  unfold density
  apply (div_le_iff₀ dpos).mpr
  exact (count.trans cap).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : 1+η ≤ 2) hp) dpos.le)

/-- The finite cut threshold for classes of linear size follows from an explicit lower bound on `n*q`. -/
theorem linear_threshold (n x y C : ℕ) {μ ν ε γ q : ℝ} (hμ : 0 ≤ μ) (hq : 0 ≤ q)
    (gap : ε ≤ γ) (hx : μ*(n:ℝ) ≤ x) (hy : μ*(n:ℝ) ≤ y)
    (enough : 6*(C.choose 2:ℝ)*(Real.log 4+1) ≤ ν^2*(γ-ε)*ε^2*μ^2*((n:ℝ)*q)) :
    6*(C.choose 2:ℝ)*(n:ℝ)*(Real.log 4+1) ≤ ν^2*((γ-ε)*q*ε^2*(x:ℝ)*y) := by
  have nn : 0 ≤ μ*(n:ℝ) := mul_nonneg hμ (Nat.cast_nonneg _)
  have area := mul_le_mul hx hy nn (nn.trans hx)
  have cpos : 0 ≤ ν^2*((γ-ε)*q*ε^2) := mul_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr gap) hq) (sq_nonneg _))
  calc
    _ = (6*(C.choose 2:ℝ)*(Real.log 4+1))*n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg n)
    _ = (ν^2*((γ-ε)*q*ε^2))*((μ*n)*(μ*n)) := by ring
    _ ≤ (ν^2*((γ-ε)*q*ε^2))*((x:ℝ)*y) := mul_le_mul_of_nonneg_left area cpos
    _ = _ := by ring

/-- Combining fixed-pair failure bounds also allows the failed parent pair to be selected after thinning. -/
theorem parent_family_failure {J : Type*} (B : I → Finset V) (blocks A : Finset I)
    (design : PairDesign B blocks) (sub : A ⊆ blocks) (R : SimpleGraph V) (hR : R ≤ blockGraph B A)
    (js : Finset J) (X Y : J → Finset V) {C : ℕ} (hC : 2 ≤ C) (size : ∀ i∈A, (B i).card ≤ C)
    {p q ν ε γ : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (active : ∀ i∈A, activeProb (blockEdges B i) q=p) (hν : 0<ν) (hν1 : ν≤1)
    (he : 0 < ε) (he1 : ε ≤ 1) (slack : ν ≤ ε/2) (hg : 0 ≤ γ)
    (inputs : ∀ j∈js, Regular R ε p (X j) (Y j) ∧ density R (X j) (Y j) ≤ 2*p ∧
      γ*p ≤ density R (X j) (Y j) ∧ 0 < (X j).card ∧ 0 < (Y j).card ∧
      6*(C.choose 2:ℝ)*(Fintype.card V:ℝ)*(Real.log 4+1) ≤
          ν^2*((γ-ε)*q*ε^2*((X j).card:ℝ)*(Y j).card)) :
    conditionalBad B blocks A q (fun E => ∃ j∈js,
      let F := R ⊓ fromEdgeSet (E : Set (Sym2 V))
      ¬ (Regular F (4*ε) q (X j) (Y j) ∧ (γ/2)*q ≤ density F (X j) (Y j))) ≤
      (js.card:ℝ)*(2*Real.exp (-(Fintype.card V:ℝ))) := by
  classical
  let P := fun j (E : Finset (Sym2 V)) =>
    let F := R ⊓ fromEdgeSet (E : Set (Sym2 V))
    ¬ (Regular F (4*ε) q (X j) (Y j) ∧ (γ/2)*q ≤ density F (X j) (Y j))
  have nonneg (E : Finset (Sym2 V)) (_ : E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset) :
      0 ≤ conditionalOutcome B blocks A E q := by
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i hi => cond_nonneg _ _ hq hq1 ((active i hi).symm ▸ hp))
    · exact Finset.prod_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have combined : conditionalBad B blocks A q (fun E => ∃ j∈js, P j E) ≤
      ∑ j∈js, conditionalBad B blocks A q (P j) := by
    unfold conditionalBad
    refine le_trans (le_of_eq ?_) (RedCutStatistic.sum_union _ _ nonneg js P)
    apply Finset.sum_congr rfl
    intro E _
    by_cases hit : ∃ j∈js, P j E <;> simp only [hit, if_true, if_false]
  calc
    _ ≤ _ := combined
    _ ≤ ∑ _j∈js, 2*Real.exp (-(Fintype.card V:ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨reg,up,lo,nx,ny,test⟩ := inputs j hj
      exact regular_failure B blocks A design sub R hR (X j) (Y j) hC size hp hq hq1 active
        hν hν1 he he1 slack hg reg up lo nx ny test
    _ = _ := by simp

end SteinerSubcutTransfer

namespace SteinerSubcutTransfer
open Filter Real SteinerCut SteinerEdgePartition BlockThinning SteinerConditioning SparsePairs SimpleGraph
open scoped Classical Topology

/-- At the paper's sparse rate the thinned edge probability times `n` grows without bound. -/
theorem thinned_rate_growth {S : Type*} {l : Filter S} (n : S → ℕ) (grow : Tendsto n l atTop)
    (q : S → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1) {b : ℕ} (hb : 0 < b)
    {δ : ℝ} (power : 0 < δ+1/2)
    (rate : ∀ j, ((n j):ℝ)^(δ-1/2:ℝ) = 1-(1-q j)^b) :
    Tendsto (fun j => ((n j):ℝ)*q j) l atTop := by
  have high : Tendsto (fun j => (n j:ℝ)^(δ+1/2:ℝ)) l atTop :=
    (tendsto_rpow_atTop power).comp (tendsto_natCast_atTop_atTop.comp grow)
  have geom (j) : RamseyBlockActivation.geom b (q j) ≤ (b:ℝ) := calc
    _ ≤ ∑ _i ∈ Finset.range b,(1:ℝ) := Finset.sum_le_sum
      (fun i _ => pow_le_one₀ (sub_nonneg.mpr (hq1 j)) (by linarith [hq j]))
    _ = _ := by simp
  have prob (j) : (n j:ℝ)^(δ-1/2:ℝ) ≤ q j * b := by
    rw [rate j, RamseyBlockActivation.activation_eq]
    exact mul_le_mul_of_nonneg_left (geom j) (hq j)
  apply Filter.tendsto_atTop.2
  intro target
  filter_upwards [high.eventually_ge_atTop ((b:ℝ)*target), grow.eventually_ge_atTop 1] with j highj nj
  have np : 0 < (n j:ℝ) := by exact_mod_cast nj
  have scale : (n j:ℝ)^(δ+1/2:ℝ) ≤ (b:ℝ)*((n j:ℝ)*q j) := calc
    _ = (n j:ℝ)^(δ-1/2:ℝ)*n j := by
      rw [show δ+1/2 = (δ-1/2)+1 by ring, Real.rpow_add_one np.ne']
    _ ≤ (q j*b)*n j := mul_le_mul_of_nonneg_right (prob j) np.le
    _ = _ := by ring
  exact le_of_mul_le_mul_left (highj.trans scale) (by exact_mod_cast hb : (0:ℝ) < b)

/-- Uniform conditional regularity transfer for a fixed finite collection of parent pairs
along growing designs. The stated density cap is supplied by `parent_upper` under the
parent graph's upper-uniformity hypothesis and linear-sized classes. -/
theorem family_whp {S J : Type*} {l : Filter S} (I V : S → Type*) [∀ j, Fintype (V j)]
    (B : ∀ j, I j → Finset (V j)) (blocks A : ∀ j, Finset (I j))
    (design : ∀ j, PairDesign (B j) (blocks j)) (sub : ∀ j, A j ⊆ blocks j)
    (R : ∀ j, SimpleGraph (V j)) (hR : ∀ j, R j ≤ blockGraph (B j) (A j))
    (js : Finset J) (X Y : ∀ j, J → Finset (V j)) {C : ℕ} (hC : 2 ≤ C)
    (size : ∀ j, ∀ i∈A j, (B j i).card ≤ C)
    (p q : S → ℝ) (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (active : ∀ j, ∀ i ∈ blocks j, activeProb (blockEdges (B j) i) (q j)=p j)
    (grow : Tendsto (fun j => Fintype.card (V j)) l atTop)
    {δ μ ν ε γ : ℝ} (power : 0 < δ+1/2)
    (rate : ∀ j, (Fintype.card (V j):ℝ)^(δ-1/2:ℝ)=1-(1-q j)^(C.choose 2))
    (linear : 0 < μ) (hν : 0<ν) (hν1 : ν≤1) (he : 0<ε) (he1 : ε≤1)
    (slack : ν≤ε/2) (gap : ε<γ)
    (data : ∀ j k, k∈js → Regular (R j) ε (p j) (X j k) (Y j k) ∧
      density (R j) (X j k) (Y j k) ≤ 2*p j ∧ γ*p j ≤ density (R j) (X j k) (Y j k) ∧
      μ*(Fintype.card (V j):ℝ) ≤ (X j k).card ∧ μ*(Fintype.card (V j):ℝ) ≤ (Y j k).card) :
    Tendsto (fun j => conditionalBad (B j) (blocks j) (A j) (q j) (fun E => ∃ k∈js,
      let F := R j ⊓ fromEdgeSet (E : Set (Sym2 (V j)))
      ¬ (Regular F (4*ε) (q j) (X j k) (Y j k) ∧ (γ/2)*q j ≤ density F (X j k) (Y j k)))) l (𝓝 0) := by
  let n := fun j => Fintype.card (V j)
  let d := ν^2*(γ-ε)*ε^2*μ^2
  have factor : 0 < d := by dsimp [d]; positivity
  have nq := thinned_rate_growth n grow q hq hq1 (Nat.choose_pos hC) power rate
  have enough := nq.eventually_ge_atTop ((6*(C.choose 2:ℝ)*(Real.log 4+1))/d)
  have fade : Tendsto (fun j => (js.card:ℝ)*(2*Real.exp (-(n j:ℝ)))) l (𝓝 0) := by
    simpa [Function.comp_def, mul_assoc] using
      (tendsto_const_nhds (x := (js.card:ℝ)*2)).mul (SteinerUniformExponent.exp_neg_nat_tendsto.comp grow)
  apply squeeze_zero' (Eventually.of_forall fun j => conditional_nonneg (B j) (blocks j) (A j)
    (sub j) (hp j) (hq j) (hq1 j) (fun i hi => (active j i hi).symm) _) _ fade
  filter_upwards [enough, grow.eventually_ge_atTop 1] with j step hn
  apply parent_family_failure (B j) (blocks j) (A j) (design j) (sub j) (R j) (hR j)
    js (X j) (Y j) hC (size j) (hp j) (hq j) (hq1 j) (fun i hi => active j i (sub j hi))
    hν hν1 he he1 slack (he.trans gap).le
  intro k hk
  obtain ⟨reg,up,lo,x,y⟩ := data j k hk
  have np : (0:ℝ) < n j := by exact_mod_cast hn
  have xpos : 0 < (X j k).card := by exact_mod_cast (mul_pos linear np).trans_le x
  have ypos : 0 < (Y j k).card := by exact_mod_cast (mul_pos linear np).trans_le y
  refine ⟨reg,up,lo,xpos,ypos,linear_threshold _ _ _ _ linear.le (hq j) gap.le x y ?_⟩
  simpa only [d,mul_comm d] using (div_le_iff₀ factor).mp step

end SteinerSubcutTransfer
