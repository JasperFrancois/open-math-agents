import notes.Erdos559.SteinerRegularCollection
import notes.Erdos559.SteinerDensePair
import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal

/-!
# Dense regular cells from blue-clique-free Steiner blocks

This deterministic statement assembles Claims 1 and 2 from Lemma 5.9 of
N. Draganić and K. Petrova, *Size-Ramsey numbers of graphs with maximum degree
three* (https://arxiv.org/abs/2207.05048). The input specifies the regularity
exceptions, the blue-clique-free blocks, and the cells that each block
intersects in at least s vertices. The conclusion gives 21 pairwise regular
cells with an explicit red edge count in each pair. Obtaining the input
partition from the sparse regularity lemma is a separate step.
-/

namespace RegularCollection
open Finset
open scoped Classical

/-- The final finite Ramsey extraction. A heavy pair represents a pair of cells
with sufficiently many red edges. -/
theorem regular_dense_cells {t h b : ℕ} (T : Finset (Fin t))
    (heavy regular : Finset (Fin t) → Prop) (enough : (b+h).choose b ≤ T.card)
    (allRegular : ∀ e ⊆ T, e.card = 2 → regular e)
    (forced : ∀ U ⊆ T, U.card = b → ∃ e ⊆ U, e.card=2 ∧ heavy e) :
    ∃ S ⊆ T, S.card = h ∧ ∀ e ⊆ S, e.card=2 → regular e ∧ heavy e := by
  classical
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose b h (fun e => decide (heavy e)) T enough with low | high
  · obtain ⟨U,hUT,hb,blue⟩ := low
    obtain ⟨e,he,htwo,hred⟩ := forced U hUT hb
    have contra := blue e he htwo
    simp [hred] at contra
  · obtain ⟨S,hST,hs,hred⟩ := high
    exact ⟨S,hST,hs,fun e he htwo => ⟨allRegular e (he.trans hST) htwo,
      of_decide_eq_true (hred e he htwo)⟩⟩

theorem regular_dense_21 {I : Type*} {t b k : ℕ} (T : Finset (Fin t))
    (bad : Finset (Finset (Fin t))) (blocks : Finset I) (nice : I → Finset (Fin t))
    (heavy : Finset (Fin t) → Prop) (r : ℕ) (ramsey : (b+21).choose b ≤ r)
    (hr : 2 ≤ r) (pairs : bad ⊆ T.powersetCard 2) (populated : blocks.Nonempty)
    (inside : ∀ i ∈ blocks, nice i ⊆ T) (many : ∀ i ∈ blocks, k ≤ (nice i).card)
    (margin : T.card+r ≤ 2*k) (irregular : (2^(r+1)*r.choose 2)*bad.card ≤ T.card.choose 2)
    (force : ∀ S ∈ T.powersetCard r, blocks.card ≤ 10^r*(blocks.filter fun i => S⊆nice i).card →
      ∀ U ⊆ S, U.card=b → ∃ e ⊆ U, e.card=2 ∧ heavy e) :
    ∃ S ⊆ T, S.card = 21 ∧ ∀ e ⊆ S, e.card=2 → e ∉ bad ∧ heavy e := by
  obtain ⟨R,hR,reg,shared⟩ := claim_one T bad blocks nice hr pairs populated inside many margin irregular
  have valid := Finset.mem_powersetCard.mp hR
  obtain ⟨S,hSR,hS,all⟩ := regular_dense_cells (b:=b) R heavy (fun e => e ∉ bad)
    (valid.2 ▸ ramsey) (fun e he _ hb => reg e hb he) (force R hR (by
      convert! shared using 2
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter]))
  exact ⟨S,hSR.trans valid.1,hS,all⟩

end RegularCollection

namespace SteinerDenseRegular
open SimpleGraph Finset SteinerCut CrossPairCount
open scoped Classical

theorem extract {I V : Type*} [Fintype V] {t h s k r : ℕ}
    (hh : 2 ≤ h) (T : Finset (Fin t)) (bad : Finset (Finset (Fin t)))
    (B core : I → Finset V) (designBlocks blocks : Finset I)
    (design : PairDesign B designBlocks) (admissible : blocks ⊆ designBlocks)
    (W : Fin t → Finset V) (disjointCells : (T : Set (Fin t)).PairwiseDisjoint W)
    (R : SimpleGraph V) (nice : I → Finset (Fin t))
    (inBlock : ∀ i ∈ blocks, core i ⊆ B i)
    (blueFree : ∀ i ∈ blocks, Rᶜ.CliqueFreeOn (core i : Set V) h)
    (cellSize : ∀ i ∈ blocks, ∀ j ∈ nice i, s ≤ (core i ∩ W j).card)
    (ramsey : (2*h+21).choose (2*h) ≤ r) (hr : 2 ≤ r)
    (pairs : bad ⊆ T.powersetCard 2) (populated : blocks.Nonempty)
    (inside : ∀ i ∈ blocks, nice i ⊆ T) (many : ∀ i ∈ blocks, k ≤ (nice i).card)
    (margin : T.card+r ≤ 2*k) (irregular : (2^(r+1)*r.choose 2)*bad.card ≤ T.card.choose 2) :
    ∃ S ⊆ T, S.card = 21 ∧ ∀ e ⊆ S, e.card = 2 →
      e ∉ bad ∧ blocks.card*s^2 ≤ 10^r*(2*h-1)*(pairEdges R W e).card := by
  classical
  apply RegularCollection.regular_dense_21 T bad blocks nice
    (fun e => blocks.card*s^2 ≤ 10^r*(2*h-1)*(pairEdges R W e).card)
    r ramsey hr pairs populated inside many margin irregular
  intro A hA shared U hUA hU
  let selected := blocks.filter fun i => A ⊆ nice i
  have sub : selected ⊆ blocks := Finset.filter_subset ..
  have subT : U ⊆ T := hUA.trans (Finset.mem_powersetCard.mp hA).1
  have disjointU : (U : Set (Fin t)).PairwiseDisjoint W :=
    fun _ ha _ hb ne => disjointCells (subT ha) (subT hb) ne
  obtain ⟨a,ha,b,hb,ne,count⟩ := SteinerDensePair.many_blocks_dense_pair
    (s:=s) hh B designBlocks selected design (sub.trans admissible)
    U hU W disjointU R core (fun i hi => inBlock i (sub hi)) (fun i hi => blueFree i (sub hi))
    (fun i hi j hj => cellSize i (sub hi) j ((Finset.mem_filter.mp hi).2 (hUA hj)))
  refine ⟨{a,b}, Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb), by simp [ne], ?_⟩
  have sh : blocks.card ≤ 10^r*selected.card := by
    convert! shared using 2
  calc
    _ ≤ (10^r*selected.card)*s^2 := Nat.mul_le_mul_right _ sh
    _ = 10^r*(selected.card*s^2) := Nat.mul_assoc ..
    _ ≤ 10^r*((2*h-1)*(pairEdges R W {a,b}).card) := by
      apply Nat.mul_le_mul_left
      convert! count using 3
      congr! 3
    _ = _ := (Nat.mul_assoc ..).symm

end SteinerDenseRegular
