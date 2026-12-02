import notes.Erdos559.SteinerSubcutTransfer

/-!
# Disjoint candidate slices for bounded-length cycles

The short-cycle case in Lemma 4.2 of Conlon, Nenadov and Trujić,
*The size-Ramsey number of cubic graphs* (https://arxiv.org/abs/2110.01897),
starts by shrinking overlapping neighborhoods to pairwise disjoint
sets. Relative slicing retains regularity on every prescribed pair.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerCycleCandidates

variable {V I : Type*}

theorem disjoint_subsets (J : Finset I) (pool : I → Finset V) (w : ℕ)
    (size : ∀ i ∈ J, J.card*w ≤ (pool i).card) :
    ∃ chosen : I → Finset V, (J : Set I).PairwiseDisjoint chosen ∧
      ∀ i ∈ J, chosen i ⊆ pool i ∧ (chosen i).card = w := by
  induction J using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp [Set.PairwiseDisjoint, Set.Pairwise], by simp⟩
  | @insert a J ha ih =>
    have subJ : J ⊆ insert a J := Finset.subset_insert a J
    have oldSize (i : I) (hi : i ∈ J) : J.card*w ≤ (pool i).card :=
      (Nat.mul_le_mul_right w (Finset.card_le_card subJ)).trans (size i (subJ hi))
    obtain ⟨old, apart, good⟩ := ih oldSize
    let used := J.biUnion old
    have filled : used.card = J.card*w := by
      rw [Finset.card_biUnion apart]
      exact Finset.sum_const_nat fun i hi => (good i hi).2
    have enough : w ≤ (pool a \ used).card := by
      have total := size a (Finset.mem_insert_self _ _)
      rw [Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul] at total
      have consumed : (pool a ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
      have split := Finset.card_inter_add_card_sdiff (pool a) used
      omega
    obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq enough
    let f := Function.update old a S
    have atNew : f a = S := Function.update_self ..
    have atOld {i : I} (hi : i ∈ J) : f i = old i :=
      Function.update_of_ne (show i ≠ a from fun eq => ha (eq ▸ hi)) ..
    have separate (i : I) (hi : i ∈ J) : Disjoint S (old i) := by
      apply Finset.disjoint_left.mpr
      intro v hS hv
      exact (Finset.mem_sdiff.mp (sub hS)).2 (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩)
    refine ⟨f, ?_, ?_⟩
    · intro i hi j hj ne
      change Disjoint (f i) (f j)
      change i ∈ insert a J at hi
      change j ∈ insert a J at hj
      rcases Finset.mem_insert.mp hi with iEq | hi <;> rcases Finset.mem_insert.mp hj with jEq | hj
      · exact (ne (iEq.trans jEq.symm)).elim
      · subst i
        simpa only [id_eq, atNew, atOld hj] using separate j hj
      · subst j
        simpa only [id_eq, atNew, atOld hi] using (separate i hi).symm
      · simpa only [id_eq, atOld hi, atOld hj] using apart hi hj ne
    · intro i hi
      rcases Finset.mem_insert.mp hi with eq | inside
      · subst i
        rw [atNew]
        exact ⟨sub.trans Finset.sdiff_subset, card⟩
      · rw [atOld inside]
        exact good i inside

/-- Uniform disjoint slices keep the regular-pair graph and its density
bounds. The existence of a transversal cycle is a separate input. -/
theorem disjoint_regular (H : SimpleGraph I) (G : SimpleGraph V)
    (J : Finset I) (pool : I → Finset V) (m w : ℕ)
    (size : ∀ i ∈ J, (pool i).card = m) (room : J.card*w ≤ m)
    {ε α p d : ℝ} (he : 0 < ε) (lt : ε < α) (half : α ≤ 1/2) (hp : 0 ≤ p)
    (scale : α*(m : ℝ) ≤ w)
    (reg : ∀ i ∈ J, ∀ j ∈ J, H.Adj i j → SparsePairs.Regular G ε p (pool i) (pool j))
    (dense : ∀ i ∈ J, ∀ j ∈ J, H.Adj i j → d ≤ SparsePairs.density G (pool i) (pool j)) :
    ∃ chosen : I → Finset V, (J : Set I).PairwiseDisjoint chosen ∧
      (∀ i ∈ J, chosen i ⊆ pool i ∧ (chosen i).card = w) ∧
      ∀ i ∈ J, ∀ j ∈ J, H.Adj i j → SparsePairs.Regular G (ε/α) p (chosen i) (chosen j) ∧
        d-ε*p ≤ SparsePairs.density G (chosen i) (chosen j) := by
  obtain ⟨chosen, apart, inside⟩ := disjoint_subsets J pool w (fun i hi => (size i hi).symm ▸ room)
  refine ⟨chosen, apart, inside, fun i hi j hj edge => ?_⟩
  have large (a : I) (ha : a ∈ J) : α*((pool a).card : ℝ) ≤ (chosen a).card := by
    rwa [size a ha, (inside a ha).2]
  obtain ⟨hreg, close⟩ := SparsePairs.slicing G he lt half hp (reg i hi j hj edge)
    (inside i hi).1 (inside j hj).1 (large i hi) (large j hj)
  refine ⟨hreg, ?_⟩
  have delta := (abs_le.mp close).1
  linarith only [delta, dense i hi j hj edge]

end SteinerCycleCandidates
