import notes.Erdos559.SteinerRegularTrimming

/-!
# Regular cells after deleting a common cover

Remove a common discarded set, slice the surviving pairs, and trim all
needed pairs simultaneously. The final density and degree bounds are
expressed in terms of the original cell sizes.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerInheritanceTrim

variable {V I : Type*}

private theorem half_after_deleting (U C : Finset V)
    (budget : (C.card : ℝ) ≤ (1/2:ℝ)*U.card) :
    (1/2:ℝ)*U.card ≤ ((U \ C).card : ℝ) := by
  have split : ((U ∩ C).card : ℝ) + ((U \ C).card : ℝ) = U.card := by
    exact_mod_cast Finset.card_inter_add_card_sdiff U C
  have cap : ((U ∩ C).card : ℝ) ≤ C.card := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  linarith only [split,cap,budget]

/-- Removing a small common cover and trimming simultaneously preserves
linear cell size, a degree bound into every required neighboring cell,
and a regular pair with quantitative density on each required cut. -/
theorem trim_after_cover [Fintype I] (R : SimpleGraph V) (required : SimpleGraph I)
    (cells : I → Finset V) (C : Finset V) (D : ℕ) {ε p d : ℝ}
    (p0 : 0 ≤ p) (εpos : 0 < ε) (εquarter : ε < 1/4) (dense0 : 0 ≤ d-ε*p)
    (linkRoom : 2*ε*p ≤ (d-ε*p)/4) (trimBudget : (D:ℝ)*(2*ε) ≤ 1/4)
    (coverBudget : ∀ i, (C.card : ℝ) ≤ (1/2:ℝ)*(cells i).card)
    (degree : ∀ i, required.degree i ≤ D)
    (regular : ∀ ⦃i j⦄, required.Adj i j → SparsePairs.Regular R ε p (cells i) (cells j))
    (dense : ∀ ⦃i j⦄, required.Adj i j → d ≤ SparsePairs.density R (cells i) (cells j)) :
    ∃ trimmed : I → Finset V,
      (∀ i, trimmed i ⊆ cells i ∧ Disjoint (trimmed i) C ∧
        (3/8:ℝ)*(cells i).card ≤ (trimmed i).card) ∧
      (∀ ⦃i j⦄, required.Adj i j → ∀ x ∈ trimmed i,
        (d-ε*p)/4*(cells j).card ≤ ((SteinerRegularTrimming.links R x (trimmed j)).card : ℝ)) ∧
      ∀ ⦃i j⦄, required.Adj i j →
        SparsePairs.Regular R (4*ε) p (trimmed i) (trimmed j) ∧
          d-3*ε*p ≤ SparsePairs.density R (trimmed i) (trimmed j) := by
  let clean (i : I) := cells i \ C
  have halfClean (i : I) : (1/2:ℝ)*(cells i).card ≤ (clean i).card :=
    half_after_deleting (cells i) C (coverBudget i)
  have cutClean ⦃i j : I⦄ (e : required.Adj i j) :
      SparsePairs.Regular R (2*ε) p (clean i) (clean j) ∧
        d-ε*p ≤ SparsePairs.density R (clean i) (clean j) := by
    obtain ⟨reg,close⟩ := SparsePairs.slicing R εpos
      (show ε < 1/2 by linarith) (show (1/2:ℝ) ≤ 1/2 by rfl) p0 (regular e)
      (show clean i ⊆ cells i from Finset.sdiff_subset)
      (show clean j ⊆ cells j from Finset.sdiff_subset) (halfClean i) (halfClean j)
    rw [show ε/(1/2:ℝ) = 2*ε by ring] at reg
    exact ⟨reg,by linarith only [(abs_le.mp close).1,dense e]⟩
  have εtwoPos : 0 < 2*ε := by positivity
  have εtwoHalf : 2*ε < 1/2 := by linarith
  obtain ⟨trimmed, retained, linked⟩ := SteinerRegularTrimming.trim required R clean D
    εtwoPos εtwoHalf.le dense0 linkRoom trimBudget degree
    (fun {_ _} e => (cutClean e).1) (fun {_ _} e => (cutClean e).2)
  have keep (i : I) : (3/4:ℝ)*(clean i).card ≤ (trimmed i).card := by
    exact (mul_le_mul_of_nonneg_right (by linarith only [trimBudget])
      (Nat.cast_nonneg (clean i).card)).trans (retained i).2
  have sub (i : I) : trimmed i ⊆ clean i := (retained i).1
  refine ⟨trimmed,?_,?_,?_⟩
  · intro i
    refine ⟨(sub i).trans Finset.sdiff_subset, Finset.sdiff_disjoint.mono_left (sub i),?_⟩
    calc
      _ = (3/4:ℝ)*((1/2:ℝ)*(cells i).card) := by ring
      _ ≤ (3/4:ℝ)*(clean i).card := mul_le_mul_of_nonneg_left (halfClean i) (by norm_num)
      _ ≤ _ := keep i
  · intro i j e x hx
    calc
      _ = ((d-ε*p)/2)*((1/2:ℝ)*(cells j).card) := by ring
      _ ≤ ((d-ε*p)/2)*(clean j).card :=
        mul_le_mul_of_nonneg_left (halfClean j) (by positivity)
      _ ≤ _ := linked e x hx
  · intro i j e
    have retainHalf (a : I) : (1/2:ℝ)*(clean a).card ≤ (trimmed a).card :=
      (mul_le_mul_of_nonneg_right (by norm_num : (1/2:ℝ) ≤ 3/4)
        (Nat.cast_nonneg (clean a).card)).trans (keep a)
    obtain ⟨reg,close⟩ := SparsePairs.slicing R εtwoPos εtwoHalf
      (show (1/2:ℝ) ≤ 1/2 by rfl) p0 (cutClean e).1 (sub i) (sub j)
      (retainHalf i) (retainHalf j)
    rw [show (2*ε)/(1/2:ℝ) = 4*ε by ring] at reg
    exact ⟨reg,by linarith only [(abs_le.mp close).1,(cutClean e).2]⟩

/-- All distinct pairs can be trimmed together. On the 21-cell index
used by the embedding, the degree budget is 20. -/
theorem trim_complete_after_cover [Fintype I] (R : SimpleGraph V)
    (cells : I → Finset V) (C : Finset V) (D : ℕ) (size : Fintype.card I ≤ D+1)
    {ε p d : ℝ} (p0 : 0 ≤ p) (εpos : 0 < ε) (εquarter : ε < 1/4) (dense0 : 0 ≤ d-ε*p)
    (linkRoom : 2*ε*p ≤ (d-ε*p)/4) (trimBudget : (D:ℝ)*(2*ε) ≤ 1/4)
    (coverBudget : ∀ i, (C.card : ℝ) ≤ (1/2:ℝ)*(cells i).card)
    (regular : ∀ ⦃i j⦄, i ≠ j → SparsePairs.Regular R ε p (cells i) (cells j))
    (dense : ∀ ⦃i j⦄, i ≠ j → d ≤ SparsePairs.density R (cells i) (cells j)) :
    ∃ trimmed : I → Finset V,
      (∀ i, trimmed i ⊆ cells i ∧ Disjoint (trimmed i) C ∧
        (3/8:ℝ)*(cells i).card ≤ (trimmed i).card) ∧
      (∀ ⦃i j⦄, i ≠ j → ∀ x ∈ trimmed i,
        (d-ε*p)/4*(cells j).card ≤ ((SteinerRegularTrimming.links R x (trimmed j)).card : ℝ)) ∧
      ∀ ⦃i j⦄, i ≠ j →
        SparsePairs.Regular R (4*ε) p (trimmed i) (trimmed j) ∧
          d-3*ε*p ≤ SparsePairs.density R (trimmed i) (trimmed j) := by
  have degree (H : SimpleGraph I) (i : I) : H.degree i ≤ D := by
    have bound := H.degree_lt_card_verts i
    omega
  exact trim_after_cover R ⊤ cells C D p0 εpos εquarter dense0 linkRoom trimBudget
    coverBudget (degree ⊤) (fun {_ _} e => regular e) (fun {_ _} e => dense e)

end SteinerInheritanceTrim

