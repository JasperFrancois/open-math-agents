import notes.Erdos559.SteinerConditionalPieces
import notes.Erdos559.SteinerLayerConditionalLaw

/-!
# The conditional law given the observed active bicliques

Conditioning an independent edge sample on which disjoint pools it meets
gives exactly the product of their nonempty thinning laws. The event identity
below includes arbitrary observations of the resulting edge set.
-/

open Finset FiniteBernoulli BlockThinning
open scoped Classical BigOperators

namespace SteinerObservedActivations

variable {J E : Type*}

noncomputable def pattern (L : Finset J) (part : J → Finset E) (D : Finset E) : Finset J :=
  L.filter fun i => (D ∩ part i).Nonempty

theorem covers (L : Finset J) (part : J → Finset E) (D : Finset E) (sub : D ⊆ L.biUnion part) :
    D ⊆ (pattern L part D).biUnion part := by
  intro e he
  obtain ⟨i,hi,inside⟩ := Finset.mem_biUnion.mp (sub he)
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,e,Finset.mem_inter.mpr ⟨he,inside⟩⟩,inside⟩

theorem joint_point (L A : Finset J) (part : J → Finset E) (disj : (L:Set J).PairwiseDisjoint part)
    (sub : A ⊆ L) (D : Finset E) (inA : D ⊆ A.biUnion part) {p q : ℝ} (hp : 0 < p)
    (act : ∀ i∈L, activeProb (part i) q = p) :
    (if pattern L part D = A then mass (L.biUnion part) D q else 0) =
      mass L A p * SteinerConditionalPieces.outcomeMass part A q D := by
  have inside : D ⊆ L.biUnion part :=
    fun e he => by obtain ⟨i,hi,ie⟩ := Finset.mem_biUnion.mp (inA he)
                   exact Finset.mem_biUnion.mpr ⟨i,sub hi,ie⟩
  have onlyA : pattern L part D ⊆ A := by
    intro i hi
    obtain ⟨hl, e,ed⟩ := Finset.mem_filter.mp hi
    obtain ⟨de,ie⟩ := Finset.mem_inter.mp ed
    obtain ⟨j,hj,je⟩ := Finset.mem_biUnion.mp (inA de)
    by_contra miss
    exact Finset.disjoint_left.mp (disj hl (sub hj) (fun eq => miss (eq ▸ hj))) ie je
  by_cases eq : pattern L part D = A
  · rw [if_pos eq]
    have split := SteinerLayerConditionalLaw.split_point L A part disj sub D inside p q
    rw [if_pos inA] at split
    refine Eq.trans ?_ split
    rw [← mass_block_product L part disj D inside q,
      ←Finset.prod_sdiff (f:=fun i => mass (part i) (D ∩ part i) q) sub,mul_comm]
    apply congrArg₂ (·*·)
    · apply Finset.prod_congr rfl
      intro i hi
      have ne := Finset.nonempty_iff_ne_empty.mp ((Finset.mem_filter.mp (eq ▸ hi : i∈pattern L part D)).2)
      simpa only [if_neg ne, zero_add, act i (sub hi)] using
        (mix_recovers (part i) (D∩part i) q ((act i (sub hi)).symm ▸ hp)).symm
    · apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hl,miss⟩ := Finset.mem_sdiff.mp hi
      have empty : D∩part i=∅ := by
        by_contra ne
        exact miss (onlyA (Finset.mem_filter.mpr ⟨hl,Finset.nonempty_iff_ne_empty.mpr ne⟩))
      simpa only [if_pos empty,act i hl,empty,condMass,if_true,mul_zero,add_zero] using
        (mix_recovers (part i) (D∩part i) q ((act i hl).symm ▸ hp)).symm
  · have lack : ¬ A ⊆ pattern L part D := fun h => eq (Finset.Subset.antisymm onlyA h)
    obtain ⟨i,hi,miss⟩ := Finset.not_subset.mp lack
    have empty : D∩part i=∅ := by
      by_contra ne
      exact miss (Finset.mem_filter.mpr ⟨sub hi,Finset.nonempty_iff_ne_empty.mpr ne⟩)
    have zero : SteinerConditionalPieces.outcomeMass part A q D=0 :=
      Finset.prod_eq_zero hi (by simp only [empty,condMass,if_true])
    simp [eq,zero]

/-- Joint probability of a specified activation pattern and a property of the
retained edges equals the activation mass times its conditional event mass. -/
theorem joint_event (L A : Finset J) (part : J → Finset E) (disj : (L:Set J).PairwiseDisjoint part)
    (sub : A ⊆ L) {p q : ℝ} (hp : 0 < p) (act : ∀ i∈L, activeProb (part i) q = p)
    (P : Finset E → Prop) :
    FiniteBernoulli.eventMass (L.biUnion part) q (fun D => pattern L part D = A ∧ P D) =
      mass L A p * SteinerConditionalPieces.eventMass part A q P := by
  let whole := (L.biUnion part).powerset
  let small := (A.biUnion part).powerset
  let f (D : Finset E) := if pattern L part D = A ∧ P D then mass (L.biUnion part) D q else 0
  have subset : small ⊆ whole := by
    intro D hD
    apply Finset.mem_powerset.mpr
    intro e he
    obtain ⟨i,hi,ie⟩ := Finset.mem_biUnion.mp (Finset.mem_powerset.mp hD he)
    exact Finset.mem_biUnion.mpr ⟨i,sub hi,ie⟩
  have restrict : ∑ D∈small,f D = ∑ D∈whole,f D := by
    apply Finset.sum_subset subset
    intro D hD miss
    have ne : pattern L part D ≠ A := by
      intro eq
      have incl := covers L part D (Finset.mem_powerset.mp hD)
      exact miss (Finset.mem_powerset.mpr (eq ▸ incl))
    simp [f,ne]
  have start : FiniteBernoulli.eventMass (L.biUnion part) q (fun D => pattern L part D = A ∧ P D) =
      ∑ D∈whole,f D := by
    unfold FiniteBernoulli.eventMass
    apply Finset.sum_congr rfl
    intro D _
    by_cases hit : pattern L part D = A ∧ P D <;> simp only [f,hit,if_false]
  rw [start]
  rw [←restrict,SteinerConditionalPieces.eventMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D hD
  by_cases yes : P D
  · simpa only [f,yes,and_true,if_true] using
      joint_point L A part disj sub D (Finset.mem_powerset.mp hD) hp act
  · simp [f,yes]

end SteinerObservedActivations
