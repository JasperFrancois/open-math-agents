import notes.Erdos559.SteinerConditioning
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Normalization of the conditional thinning law

For a fixed set of active blocks in the two-stage Steiner graph construction of
Draganić and Petrova (https://arxiv.org/abs/2207.05048, Definition 5.5), sum
the conditional outcome weights over all simple graphs on the vertex set.
The sum is one. Each active block independently chooses a nonempty subset with
its normalized conditional law, and each inactive block chooses the empty set.

The finite product identity `BlockPartition.partition_function` applies to
arbitrary disjoint finite sets and arbitrary real-valued local weights.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace BlockPartition

variable {I E : Type*} [DecidableEq E]

private theorem recover_left {S T A D : Finset E} (dis : Disjoint S T) (a : A ⊆ S) (d : D ⊆ T) :
    (A ∪ D) ∩ S = A := by
  ext x
  simp only [Finset.mem_inter,Finset.mem_union]
  exact ⟨fun h => h.1.elim id (fun hd => False.elim ((Finset.disjoint_left.mp dis) h.2 (d hd))),
    fun ha => ⟨Or.inl ha,a ha⟩⟩

/-- Taking a subset of a disjoint union is equivalent to taking a subset of each side. -/
theorem powerset_sum_union (S T : Finset E) (dis : Disjoint S T) (g : Finset E → ℝ) :
    ∑ U ∈ (S ∪ T).powerset,g U = ∑ A ∈ S.powerset, ∑ D ∈ T.powerset,g (A ∪ D) := by
  classical
  symm
  rw [←Finset.sum_product']
  apply Finset.sum_bij (fun p _ => p.1 ∪ p.2)
  · intro p hp
    obtain ⟨ha,hd⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hd))
  · rintro ⟨A,D⟩ had ⟨A',D'⟩ had' eq
    obtain ⟨ha,hd⟩ := Finset.mem_product.mp had
    obtain ⟨ha',hd'⟩ := Finset.mem_product.mp had'
    have e : A ∪ D = A' ∪ D' := eq
    apply Prod.ext
    · exact (recover_left dis (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hd)).symm.trans
        ((congrArg (fun X => X ∩ S) e).trans (recover_left dis (Finset.mem_powerset.mp ha') (Finset.mem_powerset.mp hd')))
    · have swapped : D ∪ A = D' ∪ A' := (Finset.union_comm ..).trans (e.trans (Finset.union_comm ..))
      exact (recover_left dis.symm (Finset.mem_powerset.mp hd) (Finset.mem_powerset.mp ha)).symm.trans
        ((congrArg (fun X => X ∩ T) swapped).trans (recover_left dis.symm (Finset.mem_powerset.mp hd') (Finset.mem_powerset.mp ha')))
  · intro U hU
    refine ⟨(U ∩ S,U ∩ T),Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩,?_⟩
    exact (Finset.inter_union_distrib_left ..).symm.trans (Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hU))
  · intro _ _
    rfl

theorem partition_function (s : Finset I) (part : I → Finset E) (f : I → Finset E → ℝ)
    (pw : (s : Set I).PairwiseDisjoint part) :
    ∑ U ∈ (s.biUnion part).powerset, (∏ i ∈ s, f i (U ∩ part i)) =
      ∏ i ∈ s, (∑ A ∈ (part i).powerset, f i A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have rest : (s : Set I).PairwiseDisjoint part :=
      fun j hj k hk ne => pw (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) ne
    have sep (j : I) (hj : j ∈ s) : Disjoint (part i) (part j) :=
      pw (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (fun eq => hi (eq ▸ hj))
    have allSep : Disjoint (part i) (s.biUnion part) := by
      apply Finset.disjoint_left.mpr
      intro e heI heS
      obtain ⟨j,hj,heJ⟩ := Finset.mem_biUnion.mp heS
      exact Finset.disjoint_left.mp (sep j hj) heI heJ
    have term (A D : Finset E) (hA : A ⊆ part i) (hD : D ⊆ s.biUnion part) :
        (∏ j ∈ insert i s, f j ((A ∪ D) ∩ part j)) = f i A * ∏ j ∈ s, f j (D ∩ part j) := by
      rw [Finset.prod_insert hi, recover_left allSep hA hD]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      congr 1
      ext e
      simp only [Finset.mem_inter,Finset.mem_union]
      have exc := Finset.disjoint_left.mp (sep j hj)
      constructor
      · rintro ⟨a | d,h⟩
        · exact (exc (hA a) h).elim
        · exact ⟨d,h⟩
      · exact fun h => ⟨Or.inr h.1,h.2⟩
    rw [Finset.biUnion_insert, powerset_sum_union _ _ allSep]
    calc
      _ = ∑ A ∈ (part i).powerset, f i A *
          (∑ D ∈ (s.biUnion part).powerset, ∏ j ∈ s, f j (D ∩ part j)) := by
        refine Finset.sum_congr rfl (fun A hA => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun D hD => term A D (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hD))
      _ = (∑ A ∈ (part i).powerset, f i A) *
          (∑ D ∈ (s.biUnion part).powerset, ∏ j ∈ s, f j (D ∩ part j)) := (Finset.sum_mul ..).symm
      _ = _ := by rw [ih rest, Finset.prod_insert hi]

end BlockPartition

namespace SteinerConditionalLaw
open BlockThinning SteinerCut SteinerEdgePartition SteinerConditioning

variable {I V : Type*} [Fintype V]

/-- Only active blocks need a nonzero normalizing constant. -/
theorem conditional_sum (B : I → Finset V) (s A : Finset I) (design : PairDesign B s)
    (hA : A ⊆ s) (q : ℝ) (positive : ∀ i ∈ A, 0 < activeProb (blockEdges B i) q) :
    ∑ E ∈ (⊤ : SimpleGraph V).edgeFinset.powerset, conditionalOutcome B s A E q = 1 := by
  classical
  let localWeight (i : I) (D : Finset (Sym2 V)) : ℝ :=
    if i ∈ A then condMass (blockEdges B i) D q else if D = ∅ then 1 else 0
  have factor (E : Finset (Sym2 V)) :
      conditionalOutcome B s A E q = ∏ i ∈ s, localWeight i (E ∩ blockEdges B i) := by
    rw [conditionalOutcome, ← Finset.prod_sdiff (f := fun i => localWeight i (E ∩ blockEdges B i)) hA,
      mul_comm]
    apply congrArg₂ (·*·)
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      simp only [localWeight,if_neg (Finset.mem_sdiff.mp hi).2]
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      simp only [localWeight,if_pos hi]
  rw [←union_edges B s design]
  calc
    _ = ∑ E ∈ (s.biUnion (blockEdges B)).powerset, ∏ i ∈ s, localWeight i (E ∩ blockEdges B i) :=
      Finset.sum_congr rfl (fun E _ => factor E)
    _ = ∏ i ∈ s, ∑ D ∈ (blockEdges B i).powerset, localWeight i D :=
      BlockPartition.partition_function s (blockEdges B) localWeight (disjoint_edges B s design)
    _ = 1 := by
      apply Finset.prod_eq_one
      intro i _
      by_cases active : i ∈ A
      · simpa only [localWeight,if_pos active] using cond_sum (blockEdges B i) q (positive i active)
      · simp [localWeight,active]

theorem conditionalBad_le_one (B : I → Finset V) (s A : Finset I) (design : PairDesign B s)
    (sub : A ⊆ s) {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (active : ∀ i ∈ s, p = activeProb (blockEdges B i) q) (bad : Finset (Sym2 V) → Prop) :
    conditionalBad B s A q bad ≤ 1 := by
  classical
  have sum := conditional_sum B s A design sub q (fun i hi => (active i (sub hi)).symm ▸ hp)
  rw [conditionalBad, ←sum]
  apply Finset.sum_le_sum
  intro E _
  by_cases hit : bad E
  · simp [hit]
  · simp only [if_neg hit]
    unfold conditionalOutcome
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i hi => cond_nonneg _ _ hq hq1 ((active i (sub hi)).symm ▸ hp))
    · exact Finset.prod_nonneg (fun _ _ => by split_ifs <;> norm_num)

theorem conditional_probability (B : I → Finset V) (s A : Finset I) (design : PairDesign B s)
    (sub : A ⊆ s) {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (active : ∀ i ∈ s, p = activeProb (blockEdges B i) q) (bad : Finset (Sym2 V) → Prop) :
    0 ≤ conditionalBad B s A q bad ∧ conditionalBad B s A q bad ≤ 1 :=
  ⟨conditional_nonneg B s A sub hp hq hq1 active bad,
    conditionalBad_le_one B s A design sub hp hq hq1 active bad⟩

end SteinerConditionalLaw
