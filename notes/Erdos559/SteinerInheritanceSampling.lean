import notes.Erdos559.SteinerInheritancePairs

/-!
# A finite bound for the bad-anchor cover

For a fixed cut and fixed list of bad witness pairs, extract disjoint
anchor pairs if a small cover does not exist. There are at most
`n^(2j)` possible families of size `j`. The bound below combines this
count with independent exposure of the witnesses.
-/

open Finset SimpleGraph FiniteBernoulli
open SteinerInheritancePairs SteinerInheritanceWitnesses
open scoped BigOperators Classical

namespace SteinerInheritanceSampling

variable {V : Type*}

noncomputable def exterior [Fintype V] (U W : Finset V) : Finset V :=
  Finset.univ \ (U ∪ W)

noncomputable def allPairs [Fintype V] (U W : Finset V) : Finset (V × V) :=
  exterior U W ×ˢ exterior U W

def realizes (bad : Finset (Finset V × Finset V)) (i : V × V) (D : Finset (Sym2 V)) : Prop :=
  ∃ X ∈ bad, requirements Prod.fst Prod.snd i X ⊆ D

def largeCover [Fintype V] (U W : Finset V) (bad : Finset (Finset V × Finset V))
    (m : ℕ) (D : Finset (Sym2 V)) : Prop :=
  ∀ C ⊆ exterior U W, C.card ≤ 2*m →
    ∃ i ∈ allPairs U W, realizes bad i D ∧ Disjoint (anchors Prod.fst Prod.snd i) C

theorem pair_outside [Fintype V] {U W : Finset V} {i : V × V} (hi : i ∈ allPairs U W) :
    anchors Prod.fst Prod.snd i ⊆ exterior U W := by
  intro x hx
  have two := Finset.mem_product.mp hi
  rcases Finset.mem_insert.mp hx with first | second
  · exact first.symm ▸ two.1
  · exact (Finset.mem_singleton.mp second).symm ▸ two.2

theorem outside_disjoint [Fintype V] {U W : Finset V} {i : V × V} (hi : i ∈ allPairs U W) :
    Disjoint (anchors Prod.fst Prod.snd i) (U ∪ W) :=
  Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp (pair_outside hi h)).2 h'

theorem extract_bad_pairs [Fintype V] (U W : Finset V) (bad : Finset (Finset V × Finset V))
    (m : ℕ) (D : Finset (Sym2 V)) (noSmall : largeCover U W bad m D) :
    ∃ J ⊆ allPairs U W, J.card=m+1 ∧ (J : Set (V × V)).PairwiseDisjoint (anchors Prod.fst Prod.snd) ∧
      ∀ i ∈ J, realizes bad i D := by
  let S := (allPairs U W).filter fun i => realizes bad i D
  have inside (i : V × V) (hi : i ∈ S) : anchors Prod.fst Prod.snd i ⊆ exterior U W :=
    pair_outside (Finset.mem_filter.mp hi).1
  have nonempty (i : V × V) (_ : i ∈ S) : (anchors Prod.fst Prod.snd i).Nonempty :=
    ⟨i.1,Finset.mem_insert_self _ _⟩
  have two (i : V × V) (_ : i ∈ S) : (anchors Prod.fst Prod.snd i).card ≤ 2 := by
    simpa only [anchors,Finset.card_singleton] using (Finset.card_insert_le i.1 ({i.2} : Finset V))
  have noCover (C : Finset V) (Csub : C ⊆ exterior U W) (cap : C.card ≤ 2*m) :
      ∃ i ∈ S, Disjoint (anchors Prod.fst Prod.snd i) C := by
    obtain ⟨i,hi,yes,apart⟩ := noSmall C Csub cap
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,yes⟩,apart⟩
  obtain ⟨J,sub,size,apart⟩ := extract_family S (anchors Prod.fst Prod.snd) (exterior U W) 2 m
    inside nonempty two noCover
  exact ⟨J,sub.trans (Finset.filter_subset ..),size,apart,fun _ hi => (Finset.mem_filter.mp (sub hi)).2⟩

set_option maxHeartbeats 850000 in
theorem large_cover_tail [Fintype V] (E : Finset (Sym2 V)) (U W : Finset V) (disj : Disjoint U W)
    (supported : ∀ i ∈ allPairs U W, exposure Prod.fst Prod.snd U W i ⊆ E)
    (bad : Finset (Finset V × Finset V)) (k l m : ℕ)
    (size : ∀ X ∈ bad, X.1 ⊆ U ∧ X.2 ⊆ W ∧ X.1.card = k ∧ X.2.card = l)
    {p ρ : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (rate : (bad.card : ℝ)*p^(k+l) ≤ ρ) :
    eventMass E p (largeCover U W bad m) ≤ (((Fintype.card V : ℝ)^2)*ρ)^(m+1) := by
  let families := (allPairs U W).powersetCard (m+1)
  let test (J : Finset (V × V)) (D : Finset (Sym2 V)) :=
    (J : Set (V × V)).PairwiseDisjoint (anchors Prod.fst Prod.snd) ∧
      ∀ i ∈ J, realizes bad i D
  have project : eventMass E p (largeCover U W bad m) ≤
      eventMass E p (fun D => ∃ J ∈ families, test J D) := by
    apply event_mono E p0 p1
    intro D _ fail
    obtain ⟨J,sub,card,apart,yes⟩ := extract_bad_pairs U W bad m D fail
    exact ⟨J,Finset.mem_powersetCard.mpr ⟨sub,card⟩,apart,yes⟩
  have r0 : 0 ≤ ρ := le_trans (by positivity) rate
  have every (J : Finset (V × V)) (hJ : J ∈ families) : eventMass E p (test J) ≤ ρ^(m+1) := by
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hJ
    by_cases apart : (J : Set (V × V)).PairwiseDisjoint (anchors Prod.fst Prod.snd)
    · have contained : J.biUnion (exposure Prod.fst Prod.snd U W) ⊆ E :=
        Finset.biUnion_subset.mpr fun i hi => supported i (sub hi)
      have projection : eventMass E p (test J) ≤ eventMass E p (fun D => ∀ i ∈ J, realizes bad i D) :=
        event_mono E p0 p1 (fun _ _ h => h.2)
      have prob := witness_probability E J Prod.fst Prod.snd U W disj apart
        (fun i hi => outside_disjoint (sub hi)) contained bad k l size p0 p1
      refine projection.trans (prob.trans ?_)
      rw [card]
      exact pow_le_pow_left₀ (by positivity) rate _
    · unfold eventMass
      simp only [test, apart, false_and, if_false, Finset.sum_const_zero]
      exact pow_nonneg r0 _
  have pairBound : (allPairs U W).card ≤ (Fintype.card V)^2 := by
    unfold allPairs
    rw [Finset.card_product,pow_two]
    exact Nat.mul_le_mul (Finset.card_le_univ _) (Finset.card_le_univ _)
  have familyBound : families.card ≤ ((Fintype.card V)^2)^(m+1) := by
    dsimp [families]
    rw [Finset.card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left pairBound _)
  calc
    _ ≤ _ := project
    _ ≤ ∑ J ∈ families, eventMass E p (test J) := FiniteBernoulli.union_bound E p0 p1 _ _
    _ ≤ ∑ _J ∈ families, ρ^(m+1) := Finset.sum_le_sum every
    _ = (families.card : ℝ)*ρ^(m+1) := by simp
    _ ≤ (((Fintype.card V : ℝ)^2)^(m+1))*ρ^(m+1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast familyBound) (pow_nonneg r0 _)
    _ = _ := (mul_pow ..).symm

end SteinerInheritanceSampling
