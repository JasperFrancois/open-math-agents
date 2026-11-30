import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum

/-!
# Two-sided uniformity of cuts in Bernoulli clique-block graphs

Draganić and Petrova prove upper uniformity for their random Steiner clique-block
model in Lemma 5.3 of *Size-Ramsey numbers of graphs with maximum degree three*
(https://arxiv.org/abs/2207.05048). This file proves a quantitative finite form
and adds a lower-tail estimate. Blocks are selected independently with probability
`p`; the deterministic design assumption is that every pair of distinct vertices
lies in exactly one block, and every block has at most `C` vertices.

For `n` vertices and `0 < γ ≤ 1`, suppose
`p*n ≥ 6*C²*(log 4 + 1)/γ⁴`. Except on a set of mass at most `2*exp(-n)`,
every cut between disjoint sets `U,W` of size at least `γ*n` has between
`(1-γ)*p*|U|*|W|` and `(1+γ)*p*|U|*|W|` edges, inclusive. The final
theorem is `SteinerUpperUniform.two_sided_failure_mass_le`.
-/

open scoped BigOperators

namespace FiniteBernoulli
variable {ι : Type*} [DecidableEq ι]

/-- The probability of selecting precisely `A` from `s`, for `A ⊆ s`. -/
noncomputable def mass (s A : Finset ι) (p : ℝ) : ℝ :=
  p ^ A.card * (1 - p) ^ (s \ A).card

theorem mass_nonneg (s A : Finset ι) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ mass s A p :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

theorem mass_sum (s : Finset ι) (p : ℝ) :
    ∑ A ∈ s.powerset, mass s A p = 1 := by
  have hs := (Finset.prod_add (fun _ : ι => p) (fun _ : ι => 1-p) s).symm
  simpa [mass, show p + (1-p) = 1 by ring] using hs

theorem mgf_eq (s : Finset ι) (p t : ℝ) (w : ι → ℝ) :
    ∑ A ∈ s.powerset, mass s A p * Real.exp (t * ∑ i ∈ A, w i) =
      ∏ i ∈ s, (p * Real.exp (t * w i) + (1-p)) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [mass, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
  simp only [Finset.prod_const]
  ring

/-- Probability that the sum of the weights of selected indices is at least `a`. -/
noncomputable def upperMass (s : Finset ι) (p : ℝ) (w : ι → ℝ) (a : ℝ) : ℝ :=
  ∑ A ∈ s.powerset, if a ≤ ∑ i ∈ A, w i then mass s A p else 0

theorem upperMass_le (s : Finset ι) {p t : ℝ} (w : ι → ℝ) (a : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) :
    upperMass s p w a ≤
      Real.exp (-t*a) * ∏ i ∈ s, (p * Real.exp (t*w i) + (1-p)) := by
  unfold upperMass
  rw [← mgf_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro A _
  have hm := mass_nonneg s A hp hp'
  split_ifs with ha
  · have one : 1 ≤ Real.exp (-t*a) * Real.exp (t*∑ i ∈ A, w i) := by
      rw [← Real.exp_add]
      calc
        1 = Real.exp 0 := Real.exp_zero.symm
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (sub_nonneg.mpr ha)])
    calc
      mass s A p = mass s A p * 1 := (mul_one _).symm
      _ ≤ mass s A p * (Real.exp (-t*a) * Real.exp (t*∑ i ∈ A, w i)) :=
        mul_le_mul_of_nonneg_left one hm
      _ = _ := by ring
  · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hm (Real.exp_pos _).le)

end FiniteBernoulli

open Real

namespace RamseyWeightedChernoff

theorem moment_bound {I : Type*} (s : Finset I) (w : I → ℝ) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (t : ℝ) :
    (∏ i ∈ s, (p*Real.exp (t*w i)+(1-p))) ≤ Real.exp ((p*(Real.exp t-1)) * ∑ i ∈ s, w i) := by
  have single (i : I) (hi : i ∈ s) :
      p*Real.exp (t*w i)+(1-p) ≤ Real.exp ((p*(Real.exp t-1))*w i) := by
    obtain ⟨zero,one⟩ := hw i hi
    have cv := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
      (sub_nonneg.mpr one) zero (by ring : (1-w i) + w i = 1)
    have chord : Real.exp (t*w i) ≤ (1-w i)+w i*Real.exp t := by
      simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm (w i) t] using cv
    calc
      _ ≤ p*((1-w i)+w i*Real.exp t)+(1-p) := by gcongr
      _ = (p*(Real.exp t-1))*w i+1 := by ring
      _ ≤ _ := Real.add_one_le_exp _
  calc
    _ ≤ ∏ i ∈ s, Real.exp ((p*(Real.exp t-1))*w i) :=
      Finset.prod_le_prod (fun i _ => add_nonneg (mul_nonneg hp (Real.exp_pos _).le) (sub_nonneg.mpr hp1)) single
    _ = Real.exp (∑ i ∈ s, (p*(Real.exp t-1))*w i) := (Real.exp_sum ..).symm
    _ = _ := by rw [Finset.mul_sum]

theorem tilt_gap {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    g^2/6 ≤ (1+g)*Real.log (1+g/2)-g/2 := by
  have p : 0 < 1+g/2 := by linarith
  have q : 0 < 2+g := by linarith
  have identity : g/(2+g) = 1-(1+g/2)⁻¹ := by field_simp; ring
  have loglower : g/(2+g) ≤ Real.log (1+g/2) := identity.trans_le (Real.one_sub_inv_le_log_of_pos p)
  calc
    _ ≤ g^2/(2*(2+g)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    _ = (1+g)*(g/(2+g))-g/2 := by field_simp; ring
    _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_left loglower (by linarith)) _

theorem tilted_product {I : Type*} (s : Finset I) (w : I → ℝ) {p g : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    let t := Real.log (1+g/2)
    let W := ∑ i ∈ s, w i
    Real.exp (-t*((1+g)*p*W)) * (∏ i ∈ s, (p*Real.exp (t*w i)+(1-p))) ≤
      Real.exp (-(p*W)*(g^2/6)) := by
  dsimp only
  let t := Real.log (1+g/2)
  let W := ∑ i ∈ s, w i
  have Wpos : 0 ≤ W := Finset.sum_nonneg (fun i hi => (hw i hi).1)
  have expt : Real.exp t = 1+g/2 := Real.exp_log (by linarith)
  calc
    _ ≤ Real.exp (-t*((1+g)*p*W)) * Real.exp ((p*(Real.exp t-1))*W) :=
      mul_le_mul_of_nonneg_left (moment_bound s w hp hp1 hw t) (Real.exp_pos _).le
    _ = Real.exp (-(p*W)*((1+g)*t-g/2)) := by rw [← Real.exp_add, expt]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (tilt_gap hg hg1) (neg_nonpos.mpr (mul_nonneg hp Wpos)))

end RamseyWeightedChernoff

open Finset SimpleGraph
open scoped Classical

namespace SteinerCut

variable {V I : Type*}

/-- The graph on V obtained by retaining the clique on each selected block. -/
def blockGraph (B : I → Finset V) (selected : Finset I) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i ∈ selected, u ∈ B i ∧ v ∈ B i
  symm := ⟨by
    rintro u v ⟨hne,i,hi,hu,hv⟩
    exact ⟨hne.symm,i,hi,hv,hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def PairDesign (B : I → Finset V) (blocks : Finset I) : Prop :=
  ∀ u v : V, u ≠ v → ∃! i : I, i ∈ blocks ∧ u ∈ B i ∧ v ∈ B i

noncomputable def weight (B : I → Finset V) (U W : Finset V) (i : I) : ℕ :=
  (U ∩ B i).card * (W ∩ B i).card

theorem cut_rectangles (B : I → Finset V) (selected : Finset I) (U W : Finset V)
    (disj : Disjoint U W) :
    (blockGraph B selected).interedges U W =
      selected.biUnion (fun i => (U ∩ B i) ×ˢ (W ∩ B i)) := by
  ext ⟨x,y⟩
  rw [SimpleGraph.mk_mem_interedges_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hx,hy,_,i,hi,hxi,hyi⟩
    exact ⟨i,hi,Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hx,hxi⟩, Finset.mem_inter.mpr ⟨hy,hyi⟩⟩⟩
  · rintro ⟨i,hi,hxy⟩
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨hx,hxi⟩ := Finset.mem_inter.mp hx
    obtain ⟨hy,hyi⟩ := Finset.mem_inter.mp hy
    exact ⟨hx,hy,disj.forall_ne_finset hx hy,i,hi,hxi,hyi⟩

theorem selected_cut (B : I → Finset V) (blocks selected : Finset I)
    (design : PairDesign B blocks) (sel : selected ⊆ blocks)
    (U W : Finset V) (disj : Disjoint U W) :
    ((blockGraph B selected).interedges U W).card = ∑ i ∈ selected, weight B U W i := by
  have pairwise : (selected : Set I).PairwiseDisjoint (fun i => (U ∩ B i) ×ˢ (W ∩ B i)) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ h1 h2
    obtain ⟨hx1,hy1⟩ := Finset.mem_product.mp h1
    obtain ⟨hx2,hy2⟩ := Finset.mem_product.mp h2
    have hx := Finset.mem_inter.mp hx1
    have hy := Finset.mem_inter.mp hy1
    have unique := design x y (disj.forall_ne_finset hx.1 hy.1)
    exact hij (unique.unique ⟨sel hi,hx.2,hy.2⟩
      ⟨sel hj,(Finset.mem_inter.mp hx2).2,(Finset.mem_inter.mp hy2).2⟩)
  rw [cut_rectangles _ _ _ _ disj, Finset.card_biUnion pairwise]
  simp only [Finset.card_product, weight]

theorem total_weight (B : I → Finset V) (blocks : Finset I) (design : PairDesign B blocks)
    (U W : Finset V) (disj : Disjoint U W) :
    ∑ i ∈ blocks, weight B U W i = U.card * W.card := by
  have allPairs : (blockGraph B blocks).interedges U W = U ×ˢ W := by
    ext ⟨x,y⟩
    rw [SimpleGraph.mk_mem_interedges_iff, Finset.mem_product]
    constructor
    · exact fun h => ⟨h.1,h.2.1⟩
    · rintro ⟨hx,hy⟩
      have hxy := disj.forall_ne_finset hx hy
      exact ⟨hx,hy,hxy,(design x y hxy).exists⟩
  rw [← selected_cut B blocks blocks design (fun _ h => h) U W disj,
    allPairs, Finset.card_product]

theorem weight_le_square (B : I → Finset V) (U W : Finset V) (i : I) {C : ℕ}
    (blockSize : (B i).card ≤ C) : weight B U W i ≤ C^2 := by
  rw [weight, pow_two]
  exact Nat.mul_le_mul ((Finset.card_le_card Finset.inter_subset_right).trans blockSize)
    ((Finset.card_le_card Finset.inter_subset_right).trans blockSize)

theorem weight_le_choose_two (B : I → Finset V) (U W : Finset V) (disj : Disjoint U W)
    (i : I) {C : ℕ} (blockSize : (B i).card ≤ C) : weight B U W i ≤ C.choose 2 := by
  have coeff (a b : ℕ) : a*b ≤ (a+b).choose 2 := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, Nat.add_succ, Nat.choose_succ_succ, Nat.choose_one_right]
      change a*b + a ≤ a+b + (a+b).choose 2
      omega
  have d : Disjoint (U ∩ B i) (W ∩ B i) :=
    disj.mono Finset.inter_subset_left Finset.inter_subset_left
  apply (coeff _ _).trans (Nat.choose_le_choose 2 ?_)
  rw [← Finset.card_union_of_disjoint d]
  exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans blockSize

end SteinerCut

namespace RamseyWeightedChernoff
open FiniteBernoulli

theorem bernoulli_upper_tail {I : Type*} [DecidableEq I] (s : Finset I) (w : I → ℝ)
    {p g B : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hB : 0 < B)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ B) :
    upperMass s p w ((1+g)*p*(∑ i ∈ s, w i)) ≤
      Real.exp (-(g^2*p*(∑ i ∈ s, w i))/(6*B)) := by
  let u := fun i => w i / B
  have unit : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1 := fun i hi =>
    ⟨div_nonneg (hw i hi).1 hB.le, (div_le_one hB).mpr (hw i hi).2⟩
  have scale (T : Finset I) : (∑ i ∈ T, u i) = (∑ i ∈ T, w i)/B :=
    by simp only [u, div_eq_mul_inv, Finset.sum_mul]
  have same : upperMass s p w ((1+g)*p*(∑ i ∈ s, w i)) =
      upperMass s p u ((1+g)*p*(∑ i ∈ s, u i)) := by
    unfold upperMass
    apply Finset.sum_congr rfl
    intro A _
    simp only [scale, ← mul_div_assoc, div_le_div_iff_of_pos_right hB]
  rw [same]
  let t := Real.log (1+g/2)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have bound := (upperMass_le s u ((1+g)*p*∑ i ∈ s,u i) hp hp1 ht).trans
    (tilted_product s u hp hp1 hg hg1 unit)
  refine bound.trans_eq ?_
  rw [scale]
  congr 1
  ring

end RamseyWeightedChernoff

namespace FiniteBernoulli
variable {ι κ : Type*} [DecidableEq ι]
noncomputable def eventMass (s : Finset ι) (p : ℝ) (P : Finset ι → Prop) : ℝ := by
  classical
  exact ∑ A ∈ s.powerset, if P A then mass s A p else 0

theorem event_nonneg (s : Finset ι) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (P : Finset ι → Prop) : 0 ≤ eventMass s p P := by
  classical
  unfold eventMass
  exact Finset.sum_nonneg fun A _ => by split_ifs <;> simp [mass_nonneg s A hp hp']

theorem event_mono (s : Finset ι) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {P Q : Finset ι → Prop} (h : ∀ A ⊆ s, P A → Q A) :
    eventMass s p P ≤ eventMass s p Q := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro A hA
  by_cases ha : P A
  · simp [ha, h A (Finset.mem_powerset.mp hA) ha]
  · by_cases hb : Q A <;> simp [ha, hb, mass_nonneg s A hp hp']

theorem event_upperMass (s : Finset ι) (p : ℝ) (w : ι → ℝ) (a : ℝ) :
    eventMass s p (fun A => a ≤ ∑ i ∈ A, w i) = upperMass s p w a := by
  classical
  unfold eventMass upperMass
  apply Finset.sum_congr rfl
  intro A _
  by_cases ha : a ≤ ∑ i ∈ A, w i <;> simp [ha]

theorem union_bound (s : Finset ι) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (J : Finset κ) (P : κ → Finset ι → Prop) :
    eventMass s p (fun A => ∃ j ∈ J, P j A) ≤ ∑ j ∈ J, eventMass s p (P j) := by
  classical
  unfold eventMass
  calc
    _ ≤ ∑ A ∈ s.powerset, ∑ j ∈ J, if P j A then mass s A p else 0 := by
      apply Finset.sum_le_sum
      intro A _
      have term (j : κ) : 0 ≤ (if P j A then mass s A p else 0) := by
        split_ifs <;> simp [mass_nonneg s A hp hp']
      by_cases ha : ∃ j ∈ J, P j A
      · rw [if_pos ha]
        obtain ⟨j, hj, hjA⟩ := ha
        have bound := Finset.single_le_sum (f := fun b => if P b A then mass s A p else 0)
          (fun b _ => term b) hj
        simpa only [if_pos hjA] using bound
      · rw [if_neg ha]
        exact Finset.sum_nonneg (fun b _ => term b)
    _ = _ := Finset.sum_comm

/-- The mass of the union of two events is at most the sum of their masses. -/
theorem event_or_le (s : Finset ι) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q : Finset ι → Prop) :
    eventMass s p (fun A => P A ∨ Q A) ≤ eventMass s p P + eventMass s p Q := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A _
  by_cases hP : P A <;> by_cases hQ : Q A <;> simp [hP,hQ,mass_nonneg s A hp hp1]

end FiniteBernoulli

open Filter Real
open scoped Topology

namespace RamseyWeightedChernoff
open FiniteBernoulli

theorem lower_tilt_gap {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    g^2/4 ≤ (1-g)*Real.log (1-g/2)+g/2 := by
  have positive : 0 < 1-g/2 := by linarith
  have denom : 0 < 2-g := by linarith
  have identity : -(g/(2-g)) = 1-(1-g/2)⁻¹ := by field_simp; ring
  have loglower := identity.trans_le (Real.one_sub_inv_le_log_of_pos positive)
  calc
    _ ≤ g^2/(2*(2-g)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    _ = (1-g)*(-(g/(2-g)))+g/2 := by field_simp; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left loglower (sub_nonneg.mpr hg1)) le_rfl

theorem bernoulli_lower_tail {I : Type*} [DecidableEq I] (s : Finset I) (w : I → ℝ)
    {p g B : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hB : 0 < B)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ B) :
    eventMass s p (fun A => (∑ i ∈ A, w i) ≤ (1-g)*p*(∑ i ∈ s,w i)) ≤
      Real.exp (-(g^2*p*(∑ i ∈ s, w i))/(4*B)) := by
  let u := fun i => w i / B
  let W := ∑ i ∈ s, u i
  let t := Real.log (1-g/2)
  let a := (1-g)*p*W
  have unit : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1 := fun i hi =>
    ⟨div_nonneg (hw i hi).1 hB.le, (div_le_one hB).mpr (hw i hi).2⟩
  have Wpos : 0 ≤ W := Finset.sum_nonneg fun i hi => (unit i hi).1
  have scale (A : Finset I) : (∑ i ∈ A, u i) = (∑ i ∈ A, w i)/B :=
    by simp only [u, div_eq_mul_inv, Finset.sum_mul]
  have same : eventMass s p (fun A => (∑ i ∈ A, w i) ≤ (1-g)*p*(∑ i ∈ s,w i)) =
      upperMass s p (fun i => -u i) (-a) := by
    rw [←event_upperMass]
    apply congrArg (eventMass s p)
    funext A
    apply propext
    simp only [a, W, Finset.sum_neg_distrib, neg_le_neg_iff, scale,
      ←mul_div_assoc, div_le_div_iff_of_pos_right hB]
  have ht : t ≤ 0 := Real.log_nonpos (by linarith : 0 ≤ 1-g/2) (by linarith)
  have expt : Real.exp t = 1-g/2 := Real.exp_log (by linarith)
  have mb := upperMass_le s (fun i => -u i) (-a) hp hp1 (neg_nonneg.mpr ht)
  rw [same]
  calc
    _ ≤ Real.exp (t * -a) * ∏ i ∈ s, (p*Real.exp (t*u i)+(1-p)) := by
      simpa only [neg_neg,neg_mul_neg] using mb
    _ ≤ Real.exp (t * -a) * Real.exp ((p*(Real.exp t-1))*W) :=
      mul_le_mul_of_nonneg_left (moment_bound s u hp hp1 unit t) (Real.exp_pos _).le
    _ = Real.exp (-(p*W)*((1-g)*t+g/2)) := by rw [←Real.exp_add, expt]; congr 1; dsimp [a]; ring
    _ ≤ Real.exp (-(p*W)*(g^2/4)) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (lower_tilt_gap hg hg1) (neg_nonpos.mpr (mul_nonneg hp Wpos)))
    _ = _ := by dsimp only [W]; rw [scale]; congr 1; ring

end RamseyWeightedChernoff

namespace SteinerUniformExponent

theorem union_bound {B γ p : ℝ} (n : ℕ) (hB : 0 < B) (hγ : 0 < γ)
    (threshold : 6*B*(Real.log 4 + 1)/γ^4 ≤ p*(n:ℝ)) :
    (4:ℝ)^n * Real.exp (-(γ^4*p*(n:ℝ)^2)/(6*B)) ≤ Real.exp (-(n:ℝ)) := by
  have h := (div_le_iff₀ (pow_pos hγ 4)).mp threshold
  have scaled : (n:ℝ)*(Real.log 4 + 1) ≤ γ^4*p*(n:ℝ)^2/(6*B) := by
    apply (le_div_iff₀ (by positivity : 0 < 6*B)).mpr
    calc
      _ = (n:ℝ)*(6*B*(Real.log 4 + 1)) := by ring
      _ ≤ (n:ℝ)*(p*(n:ℝ)*γ^4) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = _ := by ring
  have hp : (4:ℝ)^n = Real.exp ((n:ℝ)*Real.log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 4)]
  rw [hp, ← Real.exp_add, Real.exp_le_exp]
  rw [neg_div]
  linarith only [scaled]

theorem exp_neg_nat_tendsto : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem cut_bound {B γ p u w : ℝ} (n : ℕ) (hB : 0 < B) (hγ : 0 ≤ γ) (hp : 0 ≤ p)
    (hu : γ*(n:ℝ) ≤ u) (hw : γ*(n:ℝ) ≤ w) :
    Real.exp (-(γ^2*p*u*w)/(6*B)) ≤ Real.exp (-(γ^4*p*(n:ℝ)^2)/(6*B)) := by
  have hn : 0 ≤ γ*(n:ℝ) := mul_nonneg hγ (Nat.cast_nonneg _)
  have prod := mul_le_mul hu hw hn (hn.trans hu)
  have weighted := mul_le_mul_of_nonneg_left prod (mul_nonneg (sq_nonneg γ) hp)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [weighted]

end SteinerUniformExponent

namespace SteinerUpperUniform
open FiniteBernoulli SteinerCut

def BadCut {I V : Type*} (B : I → Finset V) (p γ : ℝ)
    (U W : Finset V) (selected : Finset I) : Prop :=
  (1+γ)*p*((U.card:ℝ)*W.card) < ((blockGraph B selected).interedges U W).card

theorem cut_tail {I V : Type*} [DecidableEq I] (B : I → Finset V)
    (blocks : Finset I) (design : PairDesign B blocks) (U W : Finset V) (disj : Disjoint U W)
    {C : ℕ} (hC : 0 < C) (size : ∀ i ∈ blocks, (B i).card ≤ C)
    {p γ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    eventMass blocks p (BadCut B p γ U W) ≤
      Real.exp (-(γ^2*p*(U.card:ℝ)*W.card)/(6*(C:ℝ)^2)) := by
  classical
  let w : I → ℝ := fun i => (weight B U W i : ℝ)
  have total : ∑ i ∈ blocks, w i = (U.card:ℝ)*W.card := by
    dsimp [w]; exact_mod_cast total_weight B blocks design U W disj
  have fit : ∀ i ∈ blocks, 0 ≤ w i ∧ w i ≤ (C:ℝ)^2 := by
    intro i hi
    dsimp [w]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast weight_le_square B U W i (size i hi)⟩
  have hpos : 0 < (C:ℝ)^2 := by positivity
  have to_tail : eventMass blocks p (BadCut B p γ U W) ≤
      eventMass blocks p (fun A => (1+γ)*p*(∑ i ∈ blocks,w i) ≤ ∑ i ∈ A,w i) := by
    apply event_mono blocks hp hp1
    intro A hA bad
    have selected : (((blockGraph B A).interedges U W).card:ℝ) = ∑ i ∈ A,w i := by
      dsimp [w]; exact_mod_cast selected_cut B blocks A design hA U W disj
    rw [total, ← selected]
    exact bad.le
  rw [event_upperMass] at to_tail
  have bound := to_tail.trans (RamseyWeightedChernoff.bernoulli_upper_tail blocks w hp hp1 hγ.le hγ1 hpos fit)
  rw [total] at bound
  exact bound.trans_eq (congrArg Real.exp (by ring))

/-- Union bound over the disjoint cuts with both sides at least `γ*n`. -/
theorem allCuts_mass_le {I V : Type*} [DecidableEq I] [Fintype V] (blocks : Finset I)
    (badCut : Finset V → Finset V → Finset I → Prop)
    {C : ℕ} (hC : 0 < C) {p γ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 < γ)
    (threshold : 6*(C:ℝ)^2*(Real.log 4+1)/γ^4 ≤ p*(Fintype.card V:ℝ))
    (single : ∀ U W : Finset V, Disjoint U W →
      eventMass blocks p (badCut U W) ≤ Real.exp (-(γ^2*p*(U.card:ℝ)*W.card)/(6*(C:ℝ)^2))) :
    eventMass blocks p (fun A => ∃ U W : Finset V, Disjoint U W ∧
      γ*(Fintype.card V:ℝ) ≤ U.card ∧ γ*(Fintype.card V:ℝ) ≤ W.card ∧ badCut U W A)
      ≤ Real.exp (-(Fintype.card V:ℝ)) := by
  classical
  let n := Fintype.card V
  let qualifies := fun j : Finset V × Finset V =>
    Disjoint j.1 j.2 ∧ γ*(n:ℝ) ≤ j.1.card ∧ γ*(n:ℝ) ≤ j.2.card
  let J := Finset.univ.filter qualifies
  let P := fun (j : Finset V × Finset V) => badCut j.1 j.2
  let E := Real.exp (-(γ^4*p*(n:ℝ)^2)/(6*(C:ℝ)^2))
  have posC : 0 < (C:ℝ)^2 := by positivity
  have start : eventMass blocks p (fun A => ∃ U W : Finset V, Disjoint U W ∧
      γ*(Fintype.card V:ℝ) ≤ U.card ∧ γ*(Fintype.card V:ℝ) ≤ W.card ∧ badCut U W A)
      ≤ eventMass blocks p (fun A => ∃ j ∈ J, P j A) := by
    refine event_mono blocks hp hp1 ?_
    rintro A _ ⟨U,W,d,hu,hw,bad⟩
    exact ⟨(U,W), Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,hu,hw⟩, bad⟩
  have every (j) (hj : j ∈ J) : eventMass blocks p (P j) ≤ E := by
    obtain ⟨d,hu,hw⟩ : qualifies j := (Finset.mem_filter.mp hj).2
    exact (single j.1 j.2 d).trans
      (SteinerUniformExponent.cut_bound n posC hγ.le hp hu hw)
  have count : J.card ≤ 4^n := by
    calc
      _ ≤ (Finset.univ : Finset (Finset V × Finset V)).card := Finset.card_le_card (Finset.filter_subset ..)
      _ = 4^n := by simp [Fintype.card_prod, Fintype.card_finset, n, ← mul_pow]
  calc
    _ ≤ _ := start
    _ ≤ ∑ j ∈ J, eventMass blocks p (P j) := FiniteBernoulli.union_bound blocks hp hp1 J P
    _ ≤ ∑ _j ∈ J, E := Finset.sum_le_sum every
    _ = (J.card:ℝ)*E := by simp
    _ ≤ (4:ℝ)^n*E := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (Real.exp_pos _).le
    _ ≤ _ := SteinerUniformExponent.union_bound n posC hγ threshold

theorem failure_mass_le {I V : Type*} [DecidableEq I] [Fintype V] (B : I → Finset V)
    (blocks : Finset I) (design : PairDesign B blocks)
    {C : ℕ} (hC : 0 < C) (size : ∀ i ∈ blocks, (B i).card ≤ C)
    {p γ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (threshold : 6*(C:ℝ)^2*(Real.log 4+1)/γ^4 ≤ p*(Fintype.card V:ℝ)) :
    eventMass blocks p (fun A => ∃ U W : Finset V, Disjoint U W ∧
      γ*(Fintype.card V:ℝ) ≤ U.card ∧ γ*(Fintype.card V:ℝ) ≤ W.card ∧ BadCut B p γ U W A)
      ≤ Real.exp (-(Fintype.card V:ℝ)) := by
  exact allCuts_mass_le blocks (BadCut B p γ) hC hp hp1 hγ threshold
    (fun U W d => cut_tail B blocks design U W d hC size hp hp1 hγ hγ1)

end SteinerUpperUniform

namespace SteinerUpperUniform
open Filter FiniteBernoulli SteinerCut

/-- Failure probability for the upper-uniformity inequality of a random union of clique blocks. -/
noncomputable def failureMass {I V : Type*} [DecidableEq I] [Fintype V]
    (B : I → Finset V) (blocks : Finset I) (p γ : ℝ) : ℝ :=
  eventMass blocks p (fun A => ∃ U W : Finset V, Disjoint U W ∧
    γ*(Fintype.card V:ℝ) ≤ U.card ∧ γ*(Fintype.card V:ℝ) ≤ W.card ∧ BadCut B p γ U W A)

/-- Along any growing sequence of eligible designs, the failure probability tends to zero. -/
theorem failure_tends_to_zero {I V : ℕ → Type*} [∀ j, DecidableEq (I j)] [∀ j, Fintype (V j)]
    (B : ∀ j, I j → Finset (V j)) (blocks : ∀ j, Finset (I j))
    (design : ∀ j, PairDesign (B j) (blocks j))
    {C : ℕ} (hC : 0 < C) (size : ∀ j i, i ∈ blocks j → ((B j) i).card ≤ C)
    (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (grow : Tendsto (fun j => Fintype.card (V j)) atTop atTop)
    (threshold : ∀ᶠ j in atTop, 6*(C:ℝ)^2*(Real.log 4+1)/γ^4 ≤ p j*(Fintype.card (V j):ℝ)) :
    Tendsto (fun j => failureMass (B j) (blocks j) (p j) γ) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun j => event_nonneg _ (hp j) (hp1 j) _)) ?_
    (SteinerUniformExponent.exp_neg_nat_tendsto.comp grow)
  filter_upwards [threshold] with j hj
  exact failure_mass_le (B j) (blocks j) (design j) hC (size j) (hp j) (hp1 j) hγ hγ1 hj

end SteinerUpperUniform

namespace SteinerUpperUniform
open FiniteBernoulli SteinerCut

/-- A cut has strictly fewer edges than the lower multiplicative bound. -/
def LowerBadCut {I V : Type*} (B : I → Finset V) (p γ : ℝ)
    (U W : Finset V) (selected : Finset I) : Prop :=
  (((blockGraph B selected).interedges U W).card : ℝ) < (1-γ)*p*((U.card:ℝ)*W.card)

theorem lower_cut_tail {I V : Type*} [DecidableEq I] (B : I → Finset V)
    (blocks : Finset I) (design : PairDesign B blocks) (U W : Finset V) (disj : Disjoint U W)
    {C : ℕ} (hC : 0 < C) (size : ∀ i ∈ blocks, (B i).card ≤ C)
    {p γ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    eventMass blocks p (LowerBadCut B p γ U W) ≤
      Real.exp (-(γ^2*p*(U.card:ℝ)*W.card)/(4*(C:ℝ)^2)) := by
  classical
  let w : I → ℝ := fun i => (weight B U W i : ℝ)
  have total : ∑ i ∈ blocks, w i = (U.card:ℝ)*W.card := by
    dsimp [w]; exact_mod_cast total_weight B blocks design U W disj
  have fit : ∀ i ∈ blocks, 0 ≤ w i ∧ w i ≤ (C:ℝ)^2 := by
    intro i hi
    dsimp [w]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast weight_le_square B U W i (size i hi)⟩
  have to_tail : eventMass blocks p (LowerBadCut B p γ U W) ≤
      eventMass blocks p (fun A => (∑ i ∈ A,w i) ≤ (1-γ)*p*(∑ i ∈ blocks,w i)) := by
    apply event_mono blocks hp hp1
    intro A hA bad
    have count : (((blockGraph B A).interedges U W).card:ℝ) = ∑ i ∈ A,w i := by
      dsimp [w]; exact_mod_cast selected_cut B blocks A design hA U W disj
    rw [total, ←count]
    exact bad.le
  have tail := RamseyWeightedChernoff.bernoulli_lower_tail blocks w hp hp1 hγ.le hγ1
      (by positivity : 0 < (C:ℝ)^2) fit
  have bound := to_tail.trans tail
  rw [total] at bound
  exact bound.trans_eq (congrArg Real.exp (by ring))

/-- Mass of selections with at least one qualifying cut outside the closed two-sided interval. -/
noncomputable def twoSidedFailureMass {I V : Type*} [DecidableEq I] [Fintype V]
    (B : I → Finset V) (blocks : Finset I) (p γ : ℝ) : ℝ :=
  eventMass blocks p (fun A => ∃ U W : Finset V, Disjoint U W ∧
    γ*(Fintype.card V:ℝ) ≤ U.card ∧ γ*(Fintype.card V:ℝ) ≤ W.card ∧
    (LowerBadCut B p γ U W A ∨ BadCut B p γ U W A))

theorem two_sided_failure_mass_le {I V : Type*} [DecidableEq I] [Fintype V]
    (B : I → Finset V) (blocks : Finset I) (design : PairDesign B blocks)
    {C : ℕ} (hC : 0 < C) (size : ∀ i ∈ blocks, (B i).card ≤ C)
    {p γ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (threshold : 6*(C:ℝ)^2*(Real.log 4+1)/γ^4 ≤ p*(Fintype.card V:ℝ)) :
    twoSidedFailureMass B blocks p γ ≤ 2*Real.exp (-(Fintype.card V:ℝ)) := by
  classical
  let lowers := fun A => ∃ U W : Finset V, Disjoint U W ∧
    γ*(Fintype.card V:ℝ) ≤ U.card ∧ γ*(Fintype.card V:ℝ) ≤ W.card ∧ LowerBadCut B p γ U W A
  let uppers := fun A => ∃ U W : Finset V, Disjoint U W ∧
    γ*(Fintype.card V:ℝ) ≤ U.card ∧ γ*(Fintype.card V:ℝ) ≤ W.card ∧ BadCut B p γ U W A
  have lower : eventMass blocks p lowers ≤ Real.exp (-(Fintype.card V:ℝ)) := by
    apply allCuts_mass_le blocks (LowerBadCut B p γ) hC hp hp1 hγ threshold
    intro U W disj
    apply (lower_cut_tail B blocks design U W disj hC size hp hp1 hγ hγ1).trans
    apply Real.exp_le_exp.mpr
    have hnum : 0 ≤ γ^2*p*(U.card:ℝ)*W.card := by positivity
    have hden : (4:ℝ)*(C:ℝ)^2 ≤ 6*(C:ℝ)^2 := by nlinarith [sq_nonneg (C:ℝ)]
    have hdiv := div_le_div_of_nonneg_left hnum (by positivity : 0 < 4*(C:ℝ)^2) hden
    simpa only [neg_div] using neg_le_neg hdiv
  have upper : eventMass blocks p uppers ≤ Real.exp (-(Fintype.card V:ℝ)) :=
    failure_mass_le B blocks design hC size hp hp1 hγ hγ1 threshold
  have both : twoSidedFailureMass B blocks p γ ≤ eventMass blocks p (fun A => lowers A ∨ uppers A) := by
    apply event_mono blocks hp hp1
    rintro A _ ⟨U,W,d,hu,hw,lo | hi⟩
    · exact Or.inl ⟨U,W,d,hu,hw,lo⟩
    · exact Or.inr ⟨U,W,d,hu,hw,hi⟩
  calc
    _ ≤ _ := both
    _ ≤ _ := event_or_le blocks hp hp1 lowers uppers
    _ ≤ _ := add_le_add lower upper
    _ = _ := by ring

end SteinerUpperUniform
