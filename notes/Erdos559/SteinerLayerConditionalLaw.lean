import notes.Erdos559.SteinerLayerThinning
import notes.Erdos559.SteinerLayerCoupling

/-!
# Conditioning on the first-stage biclique activations

For disjoint finite edge pools, the summand of the two-stage law with fixed
activation set factors as its Bernoulli probability times the product of the
nonempty thinnings of its active pools. This identifies the conditional kernel
used for Claim 7 in Draganić and Petrova, *Size-Ramsey numbers of graphs with
maximum degree three*, https://arxiv.org/abs/2207.05048.
-/

open Finset FiniteBernoulli BlockThinning SteinerLayerThinning
open scoped Classical BigOperators

namespace SteinerLayerConditionalLaw

variable {J E : Type*}

theorem split_point (L A : Finset J) (part : J → Finset E)
    (disj : (L : Set J).PairwiseDisjoint part) (sub : A ⊆ L)
    (D : Finset E) (inside : D ⊆ L.biUnion part) (p q : ℝ) :
    (∏ i ∈ A, p * condMass (part i) (D ∩ part i) q) *
      ∏ i ∈ L \ A, (if D ∩ part i = ∅ then 1-p else 0) =
    mass L A p * (if D ⊆ A.biUnion part then
      ∏ i ∈ A, condMass (part i) (D ∩ part i) q else 0) := by
  by_cases supported : D ⊆ A.biUnion part
  · have empty (i) (hi : i ∈ L \ A) : D ∩ part i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨de,ie⟩ := Finset.mem_inter.mp he
      obtain ⟨j,hj,je⟩ := Finset.mem_biUnion.mp (supported de)
      have ne : i ≠ j := fun eq => (Finset.mem_sdiff.mp hi).2 (eq ▸ hj)
      exact Finset.disjoint_left.mp (disj (Finset.mem_sdiff.mp hi).1 (sub hj) ne) ie je
    rw [if_pos supported, Finset.prod_congr rfl (fun i hi => if_pos (empty i hi)),
      Finset.prod_mul_distrib]
    simp only [mass,Finset.prod_const]
    ring
  · obtain ⟨e,ed,missing⟩ := Finset.not_subset.mp supported
    obtain ⟨i,hi,ei⟩ := Finset.mem_biUnion.mp (inside ed)
    have notA : i ∉ A := fun ha => missing (Finset.mem_biUnion.mpr ⟨i,ha,ei⟩)
    have nonempty : D ∩ part i ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨e,Finset.mem_inter.mpr ⟨ed,ei⟩⟩
    have zero : (∏ j ∈ L \ A, (if D ∩ part j = ∅ then 1-p else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hi,notA⟩) (if_neg nonempty)
    simp only [zero,if_neg supported,mul_zero]

theorem mixture (L : Finset J) (part : J → Finset E)
    (disj : (L : Set J).PairwiseDisjoint part) (D : Finset E) (p q : ℝ) :
    pieceMass L part D p q = ∑ A ∈ L.powerset, mass L A p *
      (if D ⊆ A.biUnion part then ∏ i ∈ A, condMass (part i) (D ∩ part i) q else 0) := by
  by_cases hd : D ⊆ L.biUnion part
  · rw [pieceMass,if_pos hd]
    exact Finset.sum_congr rfl fun A ha =>
      split_point L A part disj (Finset.mem_powerset.mp ha) D hd p q
  · rw [pieceMass,if_neg hd,eq_comm]
    apply Finset.sum_eq_zero
    intro A ha
    have incl : A.biUnion part ⊆ L.biUnion part := by
      intro e he
      obtain ⟨i,hi,ie⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_powerset.mp ha hi,ie⟩
    have miss : ¬ D ⊆ A.biUnion part := fun h => hd (h.trans incl)
    simp only [if_neg miss,mul_zero]

/-- Losing at most M duplicate tags in each graph costs at most 2M in the
two-sided deviation estimate when retention and tolerance are at most one. -/
theorem projection_error {b t y x M r ν : ℝ} (M0 : 0 ≤ M) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (ν0 : 0 ≤ ν) (ν1 : ν ≤ 1) (bt : b ≤ t) (tb : t ≤ b+M)
    (yx : y ≤ x) (xy : x ≤ y+M)
    (lo : (1-ν)*r*t ≤ x) (up : x ≤ (1+ν)*r*t) :
    |y-r*b| ≤ ν*r*b+2*M := by
  have small := mul_le_mul_of_nonneg_left bt (mul_nonneg (sub_nonneg.mpr ν1) r0)
  have large := mul_le_mul_of_nonneg_left tb (mul_nonneg (by linarith : 0 ≤ 1+ν) r0)
  have coeff : (1+ν)*r ≤ 2 := calc
    _ ≤ (1+ν)*1 := mul_le_mul_of_nonneg_left r1 (by linarith)
    _ ≤ _ := by linarith
  have loss := mul_le_mul_of_nonneg_right coeff M0
  apply abs_le.mpr
  constructor <;> linarith only [small,large,lo,up,yx,xy,M0,loss]

end SteinerLayerConditionalLaw
