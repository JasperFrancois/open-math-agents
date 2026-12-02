import notes.Erdos559.SteinerInheritanceLocalAtScale
import notes.Erdos559.SteinerReserveGraph
import notes.Erdos559.SteinerCommonUniform
import notes.Erdos559.SteinerArmExpansionEvent

/-!
The four ambient conditions needed by the colour embedding may be imposed
on one Bernoulli graph. The arm rate is proportional to the common cell
size. All eligible cell sizes are covered in the same ambient sample.
-/

open Finset SimpleGraph FiniteBernoulli
open scoped BigOperators Classical

namespace SteinerSparseAmbient

variable {V : Type*} [Fintype V]

noncomputable def armCoefficient (N M : ℕ) (a : ℝ) : ℝ := a*(M:ℝ)/(N:ℝ)

def Arms (D : Finset (Sym2 V)) (γ a p : ℝ) : Prop :=
  ∀ M : ℕ, γ*(Fintype.card V : ℝ) ≤ M → M ≤ Fintype.card V →
    SteinerArmExpansionEvent.Good p (armCoefficient (Fintype.card V) M a) D

structure Good (D : Finset (Sym2 V)) (r : ℕ) (q cover : ℕ → ℕ)
    (γ ε η p K α slack a : ℝ) : Prop where
  inherited : SteinerEqualCutInheritance.Good D r q cover γ ε η p
  reserve : SteinerReserveGraph.Good p K α D
  common : SteinerCommonNeighborhoods.Uniform 2 p slack D
  arms : Arms D γ a p

theorem arm_failure (E : Finset (Sym2 V)) {γ a p : ℝ}
    (γ0 : 0 < γ) (a0 : 0 ≤ a) (p0 : 0 ≤ p) (p1 : p ≤ 1) (N2 : 2 ≤ Fintype.card V)
    (rate : 96*Real.log (Fintype.card V) ≤ (a*γ)*(Fintype.card V : ℝ)*p^2) :
    eventMass E p (fun D => ¬Arms D γ a p) ≤ 2/(Fintype.card V : ℝ)^2 := by
  let N := Fintype.card V
  let J := (Icc 1 N).filter fun M : ℕ => γ*(N:ℝ) ≤ M
  let failure (M : ℕ) (D : Finset (Sym2 V)) :=
    ¬SteinerArmExpansionEvent.Good p (armCoefficient N M a) D
  have N0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have project : eventMass E p (fun D => ¬Arms D γ a p) ≤
      eventMass E p (fun D => ∃ j ∈ J, failure j D) := by
    apply event_mono E p0 p1
    intro D _ failed
    by_contra absent
    apply failed
    intro M lower upper
    by_contra h
    have mp : (0:ℝ) < M := (mul_pos γ0 N0).trans_le lower
    have M1 : 1 ≤ M := by exact_mod_cast mp
    exact absent ⟨M,mem_filter.mpr ⟨mem_Icc.mpr ⟨M1,upper⟩,lower⟩,h⟩
  have each (M : ℕ) (hM : M ∈ J) : eventMass E p (failure M) ≤ 2/(N:ℝ)^3 := by
    have lower := (mem_filter.mp hM).2
    have scale : a*γ ≤ armCoefficient N M a := by
      apply (le_div_iff₀ N0).mpr
      have prod := mul_le_mul_of_nonneg_left lower a0
      linarith only [prod]
    have scaledRate := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right scale N0.le) (sq_nonneg p))
    exact SteinerArmExpansionEvent.failure_mass E p0 p1
      (div_nonneg (by positivity) N0.le) N2 (rate.trans scaledRate)
  have count : J.card ≤ N := by
    refine (card_filter_le _ _).trans_eq ?_
    simp
  calc
    _ ≤ _ := project
    _ ≤ ∑ j ∈ J, eventMass E p (failure j) := FiniteBernoulli.union_bound E p0 p1 _ _
    _ ≤ ∑ _j ∈ J, 2/(N:ℝ)^3 := sum_le_sum each
    _ = (J.card:ℝ)*(2/(N:ℝ)^3) := by simp
    _ ≤ (N:ℝ)*(2/(N:ℝ)^3) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
    _ = _ := by
      change (N:ℝ)*(2/(N:ℝ)^3) = 2/(N:ℝ)^2
      field_simp [N0.ne']

set_option maxHeartbeats 1300000 in
theorem failure_mass (r : ℕ) (q cover : ℕ → ℕ) {γ ε η p K α slack a bound : ℝ}
    (γ0 : 0 < γ) (a0 : 0 ≤ a) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (N2 : 2 ≤ Fintype.card V) (α0 : 0 ≤ α) (reserveBudget : 6*(Real.log 4+1) ≤ K*α)
    (slack0 : 0 ≤ slack) (slack1 : slack ≤ 1)
    (commonDegree : 8 ≤ slack*(Fintype.card V:ℝ)*p^2)
    (commonLog : 192*Real.log (Fintype.card V) ≤ slack^2*(Fintype.card V:ℝ)*p^2)
    (armLog : 96*Real.log (Fintype.card V) ≤ (a*γ)*(Fintype.card V:ℝ)*p^2)
    (inherited : eventMass (⊤ : SimpleGraph V).edgeFinset p
      (fun D => ¬SteinerEqualCutInheritance.Good D r q cover γ ε η p) ≤ bound) :
    eventMass (⊤ : SimpleGraph V).edgeFinset p
      (fun D => ¬Good D r q cover γ ε η p K α slack a) ≤
        bound+Real.exp (-(Fintype.card V:ℝ))+2/(Fintype.card V:ℝ)+2/(Fintype.card V:ℝ)^2 := by
  let N := Fintype.card V
  let E := (⊤ : SimpleGraph V).edgeFinset
  let I (D : Finset (Sym2 V)) := ¬SteinerEqualCutInheritance.Good D r q cover γ ε η p
  let R (D : Finset (Sym2 V)) := ¬SteinerReserveGraph.Good p K α D
  let C (D : Finset (Sym2 V)) := ¬SteinerCommonNeighborhoods.Uniform 2 p slack D
  let A (D : Finset (Sym2 V)) := ¬Arms D γ a p
  have split : eventMass E p (fun D => ¬Good D r q cover γ ε η p K α slack a) ≤
      eventMass E p (fun D => I D ∨ (R D ∨ (C D ∨ A D))) := by
    apply event_mono E p0 p1
    intro D _ notGood
    by_contra! h
    exact notGood ⟨by simpa only [I,not_not] using h.1,
      by simpa only [R,not_not] using h.2.1,
      by simpa only [C,not_not] using h.2.2.1,
      by simpa only [A,not_not] using h.2.2.2⟩
  have reserve := SteinerReserveGraph.failure_mass E p0 p1 α0 reserveBudget
  have common := SteinerCommonNeighborhoods.uniform_failure (V := V) 2 (by decide)
    p0 p1 slack0 slack1 N2 (by norm_num; exact commonDegree) (by norm_num; exact commonLog)
  have arms := arm_failure E γ0 a0 p0 p1 N2 armLog
  have endPair := (event_or_le E p0 p1 C A).trans (add_le_add common arms)
  have later := (event_or_le E p0 p1 R (fun D => C D ∨ A D)).trans (add_le_add reserve endPair)
  have all := (split.trans (event_or_le E p0 p1 I (fun D => R D ∨ (C D ∨ A D)))).trans
    (add_le_add inherited later)
  simpa only [add_assoc] using all

end SteinerSparseAmbient
