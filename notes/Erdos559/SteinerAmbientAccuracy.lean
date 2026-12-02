import notes.Erdos559.SteinerSparseAmbient

/-!
# Monotonicity in the input regularity tolerance

A pair satisfying a smaller tolerance also satisfies any larger one.
Consequently a sample that controls the larger class of input pairs
also controls the pairs with the smaller tolerance.
-/

open FiniteBernoulli
open scoped Classical

namespace SteinerAmbientAccuracy

variable {V : Type*}

theorem regular_mono {G : SimpleGraph V} {X Y : Finset V} {ε ε' p : ℝ}
    (p0 : 0 ≤ p) (accuracy : ε ≤ ε') (regular : SparsePairs.Regular G ε p X Y) :
    SparsePairs.Regular G ε' p X Y := by
  refine ⟨regular.1,?_⟩
  intro U subU W subW sizeU sizeW
  have lowerX := (mul_le_mul_of_nonneg_right accuracy (Nat.cast_nonneg X.card)).trans sizeU
  have lowerY := (mul_le_mul_of_nonneg_right accuracy (Nat.cast_nonneg Y.card)).trans sizeW
  exact (regular.2 U subU W subW lowerX lowerY).trans (mul_le_mul_of_nonneg_right accuracy p0)

variable [Fintype V]

/-- Any eligible input cut at the smaller tolerance is among the cuts
controlled by inheritance at the larger tolerance. -/
theorem equalCut_good_of_le {D : Finset (Sym2 V)} {r : ℕ} {want covers : ℕ → ℕ}
    {γ ε ε' η p : ℝ} (p0 : 0 ≤ p) (accuracy : ε ≤ ε')
    (good : SteinerEqualCutInheritance.Good D r want covers γ ε' η p) :
    SteinerEqualCutInheritance.Good D r want covers γ ε η p := by
  refine ⟨good.1,?_⟩
  intro X Y eligible F supported regular
  exact good.2 X Y eligible F supported (regular_mono p0 accuracy regular)

/-- The sparse ambient event permits decreasing its input tolerance. -/
theorem good_of_le {D : Finset (Sym2 V)} {r : ℕ} {want covers : ℕ → ℕ}
    {γ ε ε' η p K α slack a : ℝ} (p0 : 0 ≤ p) (accuracy : ε ≤ ε')
    (good : SteinerSparseAmbient.Good D r want covers γ ε' η p K α slack a) :
    SteinerSparseAmbient.Good D r want covers γ ε η p K α slack a :=
  ⟨equalCut_good_of_le p0 accuracy good.inherited,good.reserve,good.common,good.arms⟩

theorem equalCut_failure_le (E : Finset (Sym2 V)) {r : ℕ} {want covers : ℕ → ℕ}
    {γ ε ε' η p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (accuracy : ε ≤ ε') :
    eventMass E p (fun D => ¬SteinerEqualCutInheritance.Good D r want covers γ ε η p) ≤
      eventMass E p (fun D => ¬SteinerEqualCutInheritance.Good D r want covers γ ε' η p) :=
  event_mono E p0 p1 (fun _ _ bad good => bad (equalCut_good_of_le p0 accuracy good))

theorem failure_le (E : Finset (Sym2 V)) {r : ℕ} {want covers : ℕ → ℕ}
    {γ ε ε' η p K α slack a : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (accuracy : ε ≤ ε') :
    eventMass E p (fun D => ¬SteinerSparseAmbient.Good D r want covers γ ε η p K α slack a) ≤
      eventMass E p (fun D => ¬SteinerSparseAmbient.Good D r want covers γ ε' η p K α slack a) :=
  event_mono E p0 p1 (fun _ _ bad good => bad (good_of_le p0 accuracy good))

end SteinerAmbientAccuracy
