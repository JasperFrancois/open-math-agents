import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Disjoint anchor sets and the loss in their neighborhood union

A bounded-incidence collection has a large pairwise disjoint subfamily.
If each selected common neighborhood contributes many occupied
vertices, concentration of their union yields a lower bound on
the number of occupied vertices in the previous bank.
-/

open Finset
open scoped BigOperators Classical

namespace SteinerAnchorPacking

variable {I V : Type*}

theorem disjoint_subfamily (S : Finset I) (anchor : I → Finset V) (d Δ : ℕ)
    (size : ∀ i ∈ S, (anchor i).card ≤ d)
    (nonempty : ∀ i ∈ S, (anchor i).Nonempty)
    (incidence : ∀ x : V, (S.filter fun i => x ∈ anchor i).card ≤ Δ) :
    ∃ J ⊆ S, (J : Set I).PairwiseDisjoint anchor ∧ S.card ≤ d*Δ*J.card := by
  let allowed (J : Finset I) := (J : Set I).PairwiseDisjoint anchor
  let good := S.powerset.filter allowed
  have empty : ∅ ∈ good := by simp [good,allowed,Set.PairwiseDisjoint,Set.Pairwise]
  obtain ⟨J,hJ,maximal⟩ := Finset.exists_max_image good Finset.card ⟨∅,empty⟩
  obtain ⟨inside,apart⟩ := Finset.mem_filter.mp hJ
  have sub : J ⊆ S := Finset.mem_powerset.mp inside
  let near (j : I) := (anchor j).biUnion fun x => S.filter fun i => x ∈ anchor i
  have cover : S ⊆ J.biUnion near := by
    intro i hi
    by_cases inJ : i ∈ J
    · obtain ⟨x,hx⟩ := nonempty i hi
      exact Finset.mem_biUnion.mpr ⟨i,inJ,Finset.mem_biUnion.mpr ⟨x,hx,
        Finset.mem_filter.mpr ⟨hi,hx⟩⟩⟩
    · by_contra missing
      have sep (j : I) (hj : j ∈ J) : Disjoint (anchor i) (anchor j) := by
        apply Finset.disjoint_left.mpr
        intro x xi xj
        exact missing (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_biUnion.mpr ⟨x,xj,
          Finset.mem_filter.mpr ⟨hi,xi⟩⟩⟩)
      have newer : insert i J ∈ good := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi sub),?_⟩
        intro u hu v hv ne
        change u ∈ insert i J at hu
        change v ∈ insert i J at hv
        rcases Finset.mem_insert.mp hu with left | left <;> rcases Finset.mem_insert.mp hv with right | right
        · exact (ne (left.trans right.symm)).elim
        · subst u; exact sep v right
        · subst v; exact (sep u left).symm
        · exact apart left right ne
      have le := maximal (insert i J) newer
      rw [Finset.card_insert_of_notMem inJ] at le
      omega
  have nearCap (j : I) (hj : j ∈ J) : (near j).card ≤ d*Δ :=
    (Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => incidence x)).trans
      (Nat.mul_le_mul_right _ (size j (sub hj)))
  refine ⟨J,sub,apart,?_⟩
  calc
    _ ≤ (J.biUnion near).card := Finset.card_le_card cover
    _ ≤ J.card*(d*Δ) := Finset.card_biUnion_le_card_mul _ _ _ nearCap
    _ = _ := Nat.mul_comm ..

/-- Removing at most `upper - lower` per neighborhood controls the
union of all contributions into a fixed occupied set. -/
theorem occupied_bound (J : Finset I) (common placed : I → Finset V) (occupied : Finset V)
    {lower upper unionLower : ℝ}
    (inCommon : ∀ j ∈ J, placed j ⊆ common j) (inOccupied : ∀ j ∈ J, placed j ⊆ occupied)
    (enough : ∀ j ∈ J, lower ≤ ((placed j).card : ℝ))
    (cap : ∀ j ∈ J, ((common j).card : ℝ) ≤ upper)
    (union : (J.card : ℝ)*unionLower ≤ ((J.biUnion common).card : ℝ)) :
    (J.card : ℝ)*(unionLower+lower-upper) ≤ (occupied.card : ℝ) := by
  let omitted (j : I) := common j \ placed j
  have all : J.biUnion common ⊆ occupied ∪ J.biUnion omitted := by
    intro x hx
    obtain ⟨j,hj,inC⟩ := Finset.mem_biUnion.mp hx
    by_cases inP : x ∈ placed j
    · exact Finset.mem_union.mpr (Or.inl (inOccupied j hj inP))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_sdiff.mpr ⟨inC,inP⟩⟩))
  have card : ((J.biUnion common).card : ℝ) ≤ (occupied.card : ℝ) + (J.biUnion omitted).card := by
    exact_mod_cast (Finset.card_le_card all).trans (Finset.card_union_le ..)
  have drops (j : I) (hj : j ∈ J) : ((omitted j).card : ℝ) ≤ upper-lower := by
    have split : ((omitted j).card : ℝ) + (placed j).card = (common j).card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (inCommon j hj)
    linarith only [split, enough j hj, cap j hj]
  have drop : ((J.biUnion omitted).card : ℝ) ≤ (J.card : ℝ)*(upper-lower) := calc
    _ ≤ ∑ j ∈ J, ((omitted j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ J, (upper-lower) := Finset.sum_le_sum drops
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  linarith only [union,card,drop]

end SteinerAnchorPacking
