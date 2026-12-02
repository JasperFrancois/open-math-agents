import notes.Erdos559.SteinerRegularTrimming

/-!
# Bounding the use of reserve cells in the cycle embedding

This verifies the deterministic counting argument in Theorem 3.11 of
Draganić and Petrova, *Size-Ramsey numbers of graphs with maximum degree
three* (https://arxiv.org/abs/2207.05048). The upper bound on cuts is a
hypothesis on the host. A vertex assigned to a reserve cell certifies
that its anchor has too many neighbors in the occupied primary cells.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerCycleReserve
open SteinerRegularTrimming

variable {V A : Type*}

theorem primary_overload (G : SimpleGraph V) (x : V)
    (primary used : Finset V) {full want : ℕ} (want_le : want ≤ full)
    (within : ∀ y ∈ primary, G.Adj x y)
    (size : full ≤ primary.card) (short : (primary \ used).card < want) :
    full - want < (links G x used).card := by
  have sub : primary ∩ used ⊆ links G x used := by
    intro y hy
    obtain ⟨hp, hu⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_filter.mpr ⟨hu, within y hp⟩
  have split := Finset.card_inter_add_card_sdiff primary used
  have count := Finset.card_le_card sub
  omega

/-- Few anchors can have too many links to the occupied primary vertices.
Counting the preimage of every surviving anchor controls the total number
of vertices assigned to reserve cells. -/
theorem fallback_bound (G : SimpleGraph V) (used : Finset V)
    (fallback : Finset A) (anchor : A → V) (maxAnchors copies : ℕ)
    (positive : 0 < maxAnchors) {perAnchor cutCap : ℝ} (strict : cutCap < perAnchor)
    (cut : ∀ U : Finset V, maxAnchors ≤ U.card →
      ((G.interedges U used).card : ℝ) ≤ cutCap * U.card)
    (overload : ∀ a ∈ fallback, perAnchor ≤ ((links G (anchor a) used).card : ℝ))
    (fiber : ∀ x ∈ fallback.image anchor, (fallback.filter fun a => anchor a = x).card ≤ copies) :
    (fallback.image anchor).card < maxAnchors ∧ fallback.card ≤ copies * (maxAnchors - 1) := by
  let U := fallback.image anchor
  have few : U.card < maxAnchors := by
    by_contra! many
    have low : (U.card : ℝ) * perAnchor ≤ ((G.interedges U used).card : ℝ) := calc
      _ = ∑ x ∈ U, perAnchor := by simp
      _ ≤ ∑ x ∈ U, ((links G x used).card : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        exact overload a ha
      _ = _ := by rw [← Nat.cast_sum, sum_links]
    have up := cut U many
    have upos : (0 : ℝ) < U.card := by exact_mod_cast positive.trans_le many
    exact (not_lt_of_ge low) (up.trans_lt (by
      simpa only [mul_comm perAnchor] using mul_lt_mul_of_pos_right strict upos))
  refine ⟨few, ?_⟩
  calc
    _ = ∑ x ∈ U, (fallback.filter fun a => anchor a = x).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ => Finset.mem_image_of_mem anchor)
    _ ≤ ∑ _x ∈ U, copies := Finset.sum_le_sum fiber
    _ = copies * U.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- A bound on the total reserve use leaves a prescribed number of
unoccupied candidates in any one reserve cell. -/
theorem reserve_available (pool occupied : Finset V) {want bound : ℕ}
    (size : want + bound ≤ pool.card) (used : occupied.card ≤ bound) :
    ∃ S ⊆ pool \ occupied, S.card = want := by
  apply Finset.exists_subset_card_eq
  have cap : (pool ∩ occupied).card ≤ bound :=
    (Finset.card_le_card Finset.inter_subset_right).trans used
  have split := Finset.card_inter_add_card_sdiff pool occupied
  omega

end SteinerCycleReserve
