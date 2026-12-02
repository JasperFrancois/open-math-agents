import notes.Erdos559.SteinerDeletionPresent
import Mathlib.Tactic.Ring

/-!
The covering matching family of the chosen base supplies both the
present-block density and the relative bound on exceptional blocks.
-/

open Finset
open scoped Classical

namespace SteinerDeletionPresentBudget

theorem of_matching {I J V : Type*} (L : Finset I) (labels : I → Finset J)
    (W : J → Finset V) (N C : ℕ) {p α β η z blocks : ℝ}
    (C0 : 0 < C) (p0 : 0 ≤ p) (α0 : 0 ≤ α) (β0 : 0 ≤ β)
    (ηHalf : η ≤ 1/2)
    (layerCount : p*(N:ℝ)/(6*(C:ℝ)) ≤ z) (majority : z/2 ≤ (L.card:ℝ))
    (disjoint : (L : Set I).PairwiseDisjoint labels)
    (matching : ∀ i ∈ L, (labels i : Set J).PairwiseDisjoint W)
    (size : ∀ i ∈ L, ∀ j ∈ labels i, (W j).card = C)
    (coverage : ∀ i ∈ L, (1-η)*(N:ℝ) ≤ ((labels i).biUnion W).card)
    (designBlocks : blocks*(C:ℝ)^2 ≤ 2*(N:ℝ)^2)
    (βcap : β ≤ α/3072) (room : 768*(C:ℝ)^2 ≤ α*p*(N:ℝ)^2) :
    (1/24:ℝ)*p*(N:ℝ)^2 ≤ ((L.biUnion labels).card:ℝ)*(C:ℝ)^2 ∧
      1 ≤ α*((L.biUnion labels).card:ℝ)/32 ∧
      ∀ bad : ℝ, bad ≤ 2*p*β*blocks → bad ≤ α*((L.biUnion labels).card:ℝ)/32 := by
  let present := L.biUnion labels
  have cpos : (0:ℝ) < C := by exact_mod_cast C0
  have each (i : I) (hi : i ∈ L) : (1/2:ℝ)*(N:ℝ) ≤ (C:ℝ)*((labels i).card:ℝ) := by
    have count : ((labels i).biUnion W).card = (labels i).card*C := by
      rw [Finset.card_biUnion (matching i hi)]
      exact Finset.sum_const_nat (size i hi)
    have cover := coverage i hi
    rw [count,Nat.cast_mul] at cover
    have half : (1/2:ℝ) ≤ 1-η := by linarith only [ηHalf]
    exact (mul_le_mul_of_nonneg_right half (Nat.cast_nonneg N)).trans
      (by simpa only [mul_comm (C:ℝ)] using cover)
  have supply := SteinerDeletionPresent.retained_blocks L labels disjoint
    (Nat.cast_nonneg N) cpos (by norm_num : (0:ℝ) ≤ 1/2) layerCount majority each
  have retained : (1/24:ℝ)*p*(N:ℝ)^2 ≤ (present.card:ℝ)*(C:ℝ)^2 := by
    calc
      _ = (1/2:ℝ)*p*(N:ℝ)^2/12 := by ring
      _ ≤ _ := supply
  have presentRoom : 1 ≤ α*(present.card:ℝ)/32 := by
    have mass := mul_le_mul_of_nonneg_left retained α0
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos cpos)
    nlinarith only [mass,room]
  refine ⟨retained,presentRoom,?_⟩
  intro bad badCount
  have scaled : (1/24:ℝ)*(p*(N:ℝ)^2) ≤ (present.card:ℝ)*(C:ℝ)^2 := by
    simpa only [mul_assoc] using retained
  have βsmall : 4*β ≤ (α/32)*(1/24:ℝ) := by linarith only [βcap]
  have exceptional := SteinerDeletionPresent.exceptional_relative p0 cpos β0 α0
    designBlocks scaled badCount βsmall
  simpa only [present, div_mul_eq_mul_div] using exceptional

end SteinerDeletionPresentBudget
