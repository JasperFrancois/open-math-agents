import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Finding regular cells shared by many blocks

This is the finite counting assertion in Claim 1 of Lemma 5.9 in N. Draganić
and K. Petrova, *Size-Ramsey numbers of graphs with maximum degree three*,
https://arxiv.org/abs/2207.05048. A cell pair designated as bad represents an
irregular pair. A block calls a cell nice if its intersection is sufficiently
large. The counting argument depends only on this finite incidence data.

When each block has at least k nice cells and the explicit margin and
irregular-pair bounds in `claim_one` hold, the chosen r-set has only regular
pairs, and at least a 1/10^r fraction of the blocks are nice on every one of
its cells. The cross-multiplied integer inequality includes rounding exactly.
-/


/-!
# Selecting a regular collection of cells

The finite double count in Draganić and Petrova, *Size-Ramsey numbers of graphs
with maximum degree three*, Lemma 5.9, Claim 1 (https://arxiv.org/abs/2207.05048).
Bad unordered pairs are two-element subsets. A block is nice on a candidate
collection when all its cells belong to that block's specified nice set.
-/

open Finset
open scoped Classical BigOperators

namespace RegularCollection

variable {V I : Type*}

noncomputable def irregular (T : Finset V) (bad : Finset (Finset V)) (r : ℕ) : Finset (Finset V) :=
  (T.powersetCard r).filter fun S => ∃ P ∈ bad, P ⊆ S

theorem irregular_count (T : Finset V) (bad : Finset (Finset V)) {r : ℕ}
    (hr : 2 ≤ r) (pairs : bad ⊆ T.powersetCard 2) :
    (irregular T bad r).card ≤ bad.card * (T.card-2).choose (r-2) := by
  let extns (P : Finset V) := (T.powersetCard r).filter (P ⊆ ·)
  have union : irregular T bad r = bad.biUnion extns := by
    ext S
    simp only [irregular, extns, Finset.mem_filter, Finset.mem_biUnion]
    aesop
  rw [union]
  apply Finset.card_biUnion_le_card_mul
  intro P hp
  obtain ⟨hP, hsize⟩ := Finset.mem_powersetCard.mp (pairs hp)
  exact le_of_eq (by
    change ((T.powersetCard r).filter (P ⊆ ·)).card = _
    rw [Finset.card_filter_powersetCard_subset P T r hP (hsize ▸ hr), hsize])

theorem regular_nice_collection (T : Finset V) (bad : Finset (Finset V))
    (blocks : Finset I) (nice : I → Finset V) {r k : ℕ}
    (hr : 2 ≤ r) (pairs : bad ⊆ T.powersetCard 2) (populated : blocks.Nonempty)
    (inside : ∀ i ∈ blocks, nice i ⊆ T) (many : ∀ i ∈ blocks, k ≤ (nice i).card)
    (room : bad.card * (T.card-2).choose (r-2) < k.choose r) :
    ∃ S ∈ T.powersetCard r, (∀ P ∈ bad, ¬P ⊆ S) ∧
      blocks.card * (k.choose r - bad.card * (T.card-2).choose (r-2)) ≤
        (T.card.choose r) * (blocks.filter fun i => S ⊆ nice i).card := by
  let D := irregular T bad r
  let G := T.powersetCard r \ D
  let L := k.choose r - bad.card * (T.card-2).choose (r-2)
  let score (S : Finset V) := (blocks.filter fun i => S ⊆ nice i).card
  have hD : D.card ≤ bad.card * (T.card-2).choose (r-2) := irregular_count T bad hr pairs
  have hL : 0 < L := Nat.sub_pos_of_lt room
  have lower (i : I) (hi : i ∈ blocks) : L ≤ (G.filter fun S => S ⊆ nice i).card := by
    have incl : (nice i).powersetCard r ⊆ (G.filter fun S => S ⊆ nice i) ∪ D := by
      intro S hs
      obtain ⟨small, count⟩ := Finset.mem_powersetCard.mp hs
      by_cases hd : S ∈ D
      · exact Finset.mem_union_right _ hd
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨small.trans (inside i hi),count⟩,hd⟩,small⟩)
    have card := (Finset.card_le_card incl).trans (Finset.card_union_le ..)
    rw [Finset.card_powersetCard] at card
    have kth := Nat.choose_le_choose r (many i hi)
    dsimp only [L]
    omega
  have gn : G.Nonempty := by
    obtain ⟨i,hi⟩ := populated
    exact (Finset.card_pos.mp (hL.trans_le (lower i hi))).mono (Finset.filter_subset ..)
  obtain ⟨best,hbest,maximal⟩ := G.exists_max_image score gn
  have gc : G.card ≤ T.card.choose r := by
    rw [← Finset.card_powersetCard]
    exact Finset.card_le_card Finset.sdiff_subset
  have transpose : ∑ i ∈ blocks, (G.filter fun S => S ⊆ nice i).card =
      ∑ S ∈ G, score S := by
    simp only [score, Finset.card_filter]
    rw [Finset.sum_comm]
  have inG := Finset.mem_sdiff.mp hbest
  refine ⟨best,inG.1,?_,?_⟩
  · intro P hp hsub
    exact inG.2 (Finset.mem_filter.mpr ⟨inG.1,P,hp,hsub⟩)
  · change blocks.card * L ≤ T.card.choose r * score best
    calc
      _ = ∑ _i ∈ blocks, L := by simp
      _ ≤ ∑ i ∈ blocks, (G.filter fun S => S ⊆ nice i).card := Finset.sum_le_sum lower
      _ = ∑ S ∈ G, score S := transpose
      _ ≤ ∑ _S ∈ G, score best := Finset.sum_le_sum maximal
      _ = G.card * score best := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ gc

end RegularCollection


namespace RegularCollectionConstants

theorem choose_fraction (n k r : ℕ) (kn : k ≤ n) (margin : n+r ≤ 2*k) :
    n.choose r ≤ 2^r*k.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ih' := ih (by omega)
    have gap : n-r ≤ 2*(k-r) := by omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
    calc
      _ = n.choose r * (n-r) := Nat.choose_succ_right_eq n r
      _ ≤ (2^r*k.choose r) * (2*(k-r)) := Nat.mul_le_mul ih' gap
      _ = 2^(r+1)*(k.choose r*(k-r)) := by rw [pow_succ]; ring
      _ = _ := by rw [←Nat.choose_succ_right_eq k r]; exact (Nat.mul_assoc _ _ _).symm

theorem irregular_fraction {t r e : ℕ} (hr : 2 ≤ r)
    (small : (2^(r+1)*r.choose 2)*e ≤ t.choose 2) :
    2^(r+1)*(e*((t-2).choose (r-2))) ≤ t.choose r := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hr)
  calc
    _ = ((2^(r+1)*r.choose 2)*e)*((t-2).choose (r-2)) := by ring
    _ ≤ t.choose 2 * ((t-2).choose (r-2)) := Nat.mul_le_mul_right _ small
    _ = _ := (Nat.choose_mul hr).symm

theorem survivors {t k r e : ℕ} (hr : 2 ≤ r) (kn : k ≤ t) (margin : t+r ≤ 2*k)
    (small : (2^(r+1)*r.choose 2)*e ≤ t.choose 2) :
    t.choose r ≤ 2^(r+1)*(k.choose r - e*((t-2).choose (r-2))) := by
  have covered := irregular_fraction hr small
  have base := choose_fraction t k r kn margin
  have twice : 2*(2^r*k.choose r) = 2^(r+1)*k.choose r := by rw [pow_succ]; ring
  rw [Nat.mul_sub]
  omega

end RegularCollectionConstants

namespace RegularCollection
open Finset
open scoped Classical

theorem claim_one {V I : Type*} (T : Finset V) (bad : Finset (Finset V))
    (blocks : Finset I) (nice : I → Finset V) {r k : ℕ}
    (hr : 2 ≤ r) (pairs : bad ⊆ T.powersetCard 2) (populated : blocks.Nonempty)
    (inside : ∀ i ∈ blocks, nice i ⊆ T) (many : ∀ i ∈ blocks, k ≤ (nice i).card)
    (room : T.card+r ≤ 2*k)
    (irregular : (2^(r+1) * r.choose 2) * bad.card ≤ T.card.choose 2) :
    ∃ S ∈ T.powersetCard r, (∀ P ∈ bad, ¬P ⊆ S) ∧
      blocks.card ≤ 10^r * (blocks.filter fun i => S ⊆ nice i).card := by
  classical
  obtain ⟨b,mem⟩ := populated
  have kt := (many b mem).trans (Finset.card_le_card (inside b mem))
  have rt : r ≤ T.card := by omega
  have positive := Nat.choose_pos rt
  have survives := RegularCollectionConstants.survivors hr kt room irregular
  let L := k.choose r - bad.card * (T.card-2).choose (r-2)
  have gap : bad.card * (T.card-2).choose (r-2) < k.choose r := by
    by_contra! neg
    rw [Nat.sub_eq_zero_of_le neg, Nat.mul_zero] at survives
    omega
  obtain ⟨S,hS,reg,hits⟩ := regular_nice_collection T bad blocks nice hr pairs ⟨b,mem⟩ inside many gap
  refine ⟨S,hS,reg,?_⟩
  let count := (blocks.filter fun i => S ⊆ nice i).card
  have cancel : blocks.card ≤ 2^(r+1)*count := by
    apply Nat.le_of_mul_le_mul_right _ positive
    calc
      blocks.card * T.card.choose r ≤ blocks.card*(2^(r+1)*L) := Nat.mul_le_mul_left _ survives
      _ = 2^(r+1)*(blocks.card*L) := by ring
      _ ≤ 2^(r+1)*(T.card.choose r*count) := Nat.mul_le_mul_left _ hits
      _ = _ := by ring
  have powle : (2:ℕ)^(r+1) ≤ 10^r := calc
    _ ≤ 2^(2*r) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4^r := pow_mul 2 2 r
    _ ≤ _ := Nat.pow_le_pow_left (by decide) r
  exact cancel.trans (Nat.mul_le_mul_right _ powle)
end RegularCollection
