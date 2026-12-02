import notes.Erdos559.SteinerSparseAmbient
import notes.Erdos559.SteinerConditioning

/-!
# Ambient events for nested cell-width thresholds

Raising the minimum cell width only restricts the cuts and arm
coefficients that are tested. The same thinning draw and the same
conditional failure budget can be used at every larger threshold.
-/

open FiniteBernoulli SimpleGraph
open SteinerConditioning BlockThinning SteinerEdgePartition
open scoped Classical BigOperators

namespace SteinerNestedCellAmbient

variable {V : Type*} [Fintype V]

/-- Every sample good at one cell fraction is good at all larger
cell fractions with the same remaining parameters. -/
theorem good_mono {D : Finset (Sym2 V)} {r : ℕ} {want covers : ℕ → ℕ}
    {γ γ' ε η p K α slack a : ℝ} (width : γ ≤ γ')
    (good : SteinerSparseAmbient.Good D r want covers γ ε η p K α slack a) :
    SteinerSparseAmbient.Good D r want covers γ' ε η p K α slack a := by
  have scaled := mul_le_mul_of_nonneg_right width (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  refine ⟨⟨good.inherited.1,?_⟩,good.reserve,good.common,?_⟩
  · intro X Y eligible F support regular
    exact good.inherited.2 X Y
      ⟨eligible.1,eligible.2.1,scaled.trans eligible.2.2⟩ F support regular
  · intro M lower upper
    exact good.arms M (scaled.trans lower) upper

theorem failure_antitone (E : Finset (Sym2 V)) {r : ℕ} {want covers : ℕ → ℕ}
    {γ γ' ε η p K α slack a : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (width : γ ≤ γ') :
    eventMass E p (fun D => ¬SteinerSparseAmbient.Good D r want covers γ' ε η p K α slack a) ≤
      eventMass E p (fun D => ¬SteinerSparseAmbient.Good D r want covers γ ε η p K α slack a) := by
  exact event_mono E p0 p1 (fun _ _ bad good => bad (good_mono width good))

/-- The nonnegative conditional thinning kernel is monotone in its
event. Only selected blocks need positive activation probability. -/
theorem conditional_mono {I : Type*} (B : I → Finset V) (blocks A : Finset I)
    {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (positive : ∀ i ∈ A, 0 < activeProb (blockEdges B i) p)
    {P Q : Finset (Sym2 V) → Prop} (included : ∀ D, P D → Q D) :
    conditionalBad B blocks A p P ≤ conditionalBad B blocks A p Q := by
  unfold conditionalBad
  apply Finset.sum_le_sum
  intro D _
  by_cases h : P D
  · rw [if_pos h,if_pos (included D h)]
  · rw [if_neg h]
    split_ifs with hit
    · unfold conditionalOutcome
      exact mul_nonneg (Finset.prod_nonneg (fun i hi => cond_nonneg _ _ p0 p1 (positive i hi)))
        (Finset.prod_nonneg (fun _ _ => by split_ifs <;> norm_num))
    · exact le_rfl

/-- A bound for the smaller threshold bounds the conditional error
on any larger threshold for the same base activation. -/
theorem conditional_failure_antitone {I : Type*} (B : I → Finset V) (blocks A : Finset I)
    (supported : A ⊆ blocks) {r : ℕ} {want covers : ℕ → ℕ}
    {t γ γ' ε η p K α slack a : ℝ} (t0 : 0 < t) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (active : ∀ i ∈ blocks, t = activeProb (blockEdges B i) p) (width : γ ≤ γ') :
    conditionalBad B blocks A p (fun D => ¬SteinerSparseAmbient.Good D r want covers γ' ε η p K α slack a) ≤
      conditionalBad B blocks A p (fun D => ¬SteinerSparseAmbient.Good D r want covers γ ε η p K α slack a) :=
  conditional_mono B blocks A p0 p1 (fun i hi => (active i (supported hi)).symm ▸ t0)
    (fun _ bad good => bad (good_mono width good))

end SteinerNestedCellAmbient
