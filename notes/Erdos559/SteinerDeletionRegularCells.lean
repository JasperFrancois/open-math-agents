import notes.Erdos559.SteinerRobustSampling
import notes.Erdos559.SteinerDenseRegularCollection
import notes.Erdos559.SteinerMatchingLayerAlternatives
import notes.Erdos559.SteinerSubcutTransfer

/-!
# Regular red cells from the deletion alternative

This combines the exceptional-block event and the finite red extraction
in Lemma 5.9 of Draganić and Petrova, *Size-Ramsey numbers of graphs with
maximum degree three* (https://arxiv.org/abs/2207.05048).
-/

open Finset SimpleGraph SteinerCut CrossPairCount
open scoped BigOperators Classical

namespace SteinerDeletionRegularCells

variable {V I : Type*}

set_option maxHeartbeats 650000 in
/-- Removing the exceptional blocks leaves enough blue-clique-free cores
for the finite extraction. The partition and the trims can depend on the
sample since the exceptional event bounds all admissible trims. -/
theorem regular_cells [Fintype V] {t c h k r minBlocks maxBad : ℕ} {β ρ : ℝ}
    (P : SteinerRobustSampling.AdmissibleParts V (Fin t) c β)
    (T : Finset (Fin t)) (bad : Finset (Finset (Fin t)))
    (region : Finset V) (R : SimpleGraph V)
    (W trim : I → Finset V) (blocks present eligible : Finset I)
    (design : PairDesign W blocks) (presentSub : present ⊆ blocks) (eligibleSub : eligible ⊆ present)
    (trimmed : ∀ i ∈ eligible, trim i ⊆ W i ∧ (((W i) \ trim i).card : ℝ) ≤ ρ * c)
    (blueFree : ∀ i ∈ eligible, Rᶜ.CliqueFreeOn (↑(region ∩ trim i) : Set V) h)
    (exceptional : (present ∩ SteinerRobustSampling.exceptional W blocks P ρ).card ≤ maxBad)
    (enough : minBlocks + maxBad ≤ eligible.card) (pos : 0 < minBlocks)
    (inside : T ⊆ P.cells) (insideRegion : ∀ j ∈ T, P.part j ⊆ region)
    (threshold : (k : ℝ) + β * P.cells.card ≤ T.card)
    (hh : 2 ≤ h) (hr : 2 ≤ r) (ramsey : (2*h+21).choose (2*h) ≤ r)
    (margin : T.card + r ≤ 2*k) (pairs : bad ⊆ T.powersetCard 2)
    (irregular : (2^(r+1)*r.choose 2)*bad.card ≤ T.card.choose 2)
    (s : ℕ) (size : (s : ℝ) ≤ (c : ℝ) / (200 * P.cells.card)) :
    ∃ S ⊆ T, S.card = 21 ∧ ∀ e ⊆ S, e.card = 2 →
      e ∉ bad ∧ minBlocks * s^2 ≤ 10^r * (2*h-1) * (pairEdges R P.part e).card := by
  let except := SteinerRobustSampling.exceptional W blocks P ρ
  let kept := eligible \ except
  have keptSub : kept ⊆ eligible := Finset.sdiff_subset
  have smaller : eligible ∩ except ⊆ present ∩ except := by
    intro i hi
    obtain ⟨hin, hex⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_inter.mpr ⟨eligibleSub hin, hex⟩
  have discarded : (eligible ∩ except).card ≤ maxBad :=
    (Finset.card_le_card smaller).trans exceptional
  have count : minBlocks ≤ kept.card := by
    have split : (eligible ∩ except).card + kept.card = eligible.card :=
      Finset.card_inter_add_card_sdiff _ _
    omega
  have coreSub (i : I) (hi : i ∈ kept) : region ∩ trim i ⊆ W i :=
    Finset.inter_subset_right.trans (trimmed i (keptSub hi)).1
  have trimGood (i : I) (hi : i ∈ kept) : SteinerRobustSampling.GoodTrim P (trim i) := by
    by_contra ht
    apply (Finset.mem_sdiff.mp hi).2
    exact Finset.mem_filter.mpr ⟨presentSub (eligibleSub (keptSub hi)), trim i,
      (trimmed i (keptSub hi)).1, (trimmed i (keptSub hi)).2, ht⟩
  let level := (c : ℝ) / (200 * (P.cells.card : ℝ))
  let nice (i : I) := T.filter fun j => level ≤ (((trim i) ∩ P.part j).card : ℝ)
  have niceSize (i : I) (hi : i ∈ kept) : k ≤ (nice i).card := by
    let allNice := P.cells.filter fun j => level ≤ (((trim i) ∩ P.part j).card : ℝ)
    have allNiceSub : allNice ⊆ P.cells := Finset.filter_subset ..
    have part : (P.cells \ allNice).card + allNice.card = P.cells.card :=
      Finset.card_sdiff_add_card_eq_card allNiceSub
    have partR : ((P.cells \ allNice).card : ℝ) + allNice.card = P.cells.card := by exact_mod_cast part
    have enoughNice : (1-β) * (P.cells.card : ℝ) ≤ allNice.card := trimGood i hi
    have miss : T \ nice i ⊆ P.cells \ allNice := by
      intro j hj
      obtain ⟨inT, hn⟩ := Finset.mem_sdiff.mp hj
      exact Finset.mem_sdiff.mpr ⟨inside inT,
        fun ha => hn (Finset.mem_filter.mpr ⟨inT, (Finset.mem_filter.mp ha).2⟩)⟩
    have missR : ((T \ nice i).card : ℝ) ≤ ((P.cells \ allNice).card : ℝ) := by
      exact_mod_cast Finset.card_le_card miss
    have split : ((T \ nice i).card : ℝ) + (nice i).card = T.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset .. : nice i ⊆ T)
    have h : (k : ℝ) ≤ (nice i).card := by linarith only [partR, enoughNice, missR, split, threshold]
    exact_mod_cast h
  have meets (i : I) (_ : i ∈ kept) (j : Fin t) (hj : j ∈ nice i) :
      s ≤ ((region ∩ trim i) ∩ P.part j).card := by
    obtain ⟨hT, hlevel⟩ := Finset.mem_filter.mp hj
    have same : (region ∩ trim i) ∩ P.part j = (trim i) ∩ P.part j := by
      ext x
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨insideRegion j hT h.2, h.1⟩, h.2⟩⟩
    rw [same]
    exact_mod_cast size.trans hlevel
  obtain ⟨S, sub, card, red⟩ := SteinerDenseRegular.extract (s := s) hh T bad W
    (fun i => region ∩ trim i) blocks kept design (keptSub.trans (eligibleSub.trans presentSub))
    P.part (fun a ha b hb ne => P.disjoint (inside ha) (inside hb) ne) R nice coreSub
    (fun i hi => blueFree i (keptSub hi)) meets ramsey hr pairs
    (Finset.card_pos.mp (pos.trans_le count)) (fun _ _ => Finset.filter_subset ..)
    niceSize margin irregular
  refine ⟨S, sub, card, fun e he sz => ?_⟩
  obtain ⟨ok, bound⟩ := red e he sz
  exact ⟨ok, (Nat.mul_le_mul_right _ count).trans bound⟩

set_option maxHeartbeats 650000 in
/-- The deletion majority directly supplies the sampled-block input to
Lemma 5.9. The conclusion is stated as a red edge density. -/
theorem from_matching [Fintype V] {t c h k r m minBlocks maxBad : ℕ}
    {β ρ γ p τ : ℝ} (P : SteinerRobustSampling.AdmissibleParts V (Fin t) c β)
    (T : Finset (Fin t)) (bad : Finset (Finset (Fin t)))
    (region : Finset V) (R B : SimpleGraph V) (W : I → Finset V)
    (blocks present : Finset I) (design : PairDesign W blocks) (presentSub : present ⊆ blocks)
    {L : Type*} (layers majority : Finset L) (labels : L → Finset I)
    (sub : majority ⊆ layers) (many : layers.card ≤ 2 * majority.card)
    (cover : present = layers.biUnion labels)
    (apart : (majority : Set L).PairwiseDisjoint labels)
    (matching : ∀ i ∈ layers, ((labels i : Finset I) : Set I).PairwiseDisjoint W)
    (size : ∀ i ∈ layers, ∀ j ∈ labels i, (W j).card = c)
    (hc : 0 < c) (hγ : 0 ≤ γ) (small : ρ ≤ γ / 16)
    (colored : ∀ i ∈ majority, ∀ j ∈ labels i, ∀ ⦃x y⦄, x ∈ W j → y ∈ W j →
      x ≠ y → R.Adj x y ∨ B.Adj x y)
    (cuts : ∀ i ∈ majority, ∃ K ⊆ SteinerRichMatchingLayer.rich (labels i) W region γ c,
      γ * Fintype.card V ≤ 4 * c * K.card ∧
        ∀ j ∈ K, ∃ Z ⊆ region ∩ W j, (Z.card : ℝ) ≤ ρ * c ∧
          ¬∃ U ⊆ (region ∩ W j) \ Z, U.card = h ∧ B.IsClique (U : Set V))
    (exceptional : (present ∩ SteinerRobustSampling.exceptional W blocks P ρ).card ≤ maxBad)
    (enough : ((minBlocks + maxBad : ℕ) : ℝ) ≤ γ / 8 * present.card) (pos : 0 < minBlocks)
    (inside : T ⊆ P.cells) (insideRegion : ∀ j ∈ T, P.part j ⊆ region)
    (cellSize : ∀ j ∈ T, (P.part j).card = m) (hm : 0 < m)
    (threshold : (k : ℝ) + β * P.cells.card ≤ T.card)
    (hh : 2 ≤ h) (hr : 2 ≤ r) (ramsey : (2*h+21).choose (2*h) ≤ r)
    (margin : T.card + r ≤ 2*k) (pairs : bad ⊆ T.powersetCard 2)
    (irregular : (2^(r+1)*r.choose 2)*bad.card ≤ T.card.choose 2)
    (s : ℕ) (sSize : (s : ℝ) ≤ (c : ℝ) / (200 * P.cells.card))
    (rate : τ * p * ((m : ℝ) * m) * ((10^r * (2*h-1) : ℕ) : ℝ) ≤ (minBlocks : ℝ) * (s : ℝ)^2) :
    ∃ S ⊆ T, S.card = 21 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      {x,y} ∉ bad ∧ τ * p ≤ SparsePairs.density R (P.part x) (P.part y) := by
  obtain ⟨eligible, subE, count, trim, props⟩ :=
    SteinerMatchingLayerAlternatives.deletion_trims B R majority labels W region γ ρ c h apart small colored cuts
  have eligibleSub : eligible ⊆ present := by
    rw [cover]
    exact subE.trans (Finset.biUnion_subset.mpr fun i hi ⦃j⦄ hj =>
      Finset.mem_biUnion.mpr ⟨i, sub hi, hj⟩)
  have fraction := SteinerMatchingLayerAlternatives.deletion_fraction layers majority labels W
    present eligible γ c hc hγ many cover.le matching size count
  have need : minBlocks + maxBad ≤ eligible.card := by exact_mod_cast enough.trans fraction
  obtain ⟨S, subS, sCard, density⟩ := regular_cells P T bad region R W trim blocks present eligible
    design presentSub eligibleSub (fun i hi => ⟨(props i hi).1,(props i hi).2.1⟩)
    (fun i hi => (props i hi).2.2.2) exceptional need pos inside insideRegion threshold
    hh hr ramsey margin pairs irregular s sSize
  refine ⟨S, subS, sCard, fun x hx y hy ne => ?_⟩
  have two : ({x,y} : Finset (Fin t)).card = 2 := by simp [ne]
  obtain ⟨regular, edges⟩ := density {x,y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) two
  have disjoint : Disjoint (P.part x) (P.part y) :=
    P.disjoint (inside (subS hx)) (inside (subS hy)) ne
  have pair_eq : pairEdges R P.part ({x,y} : Finset (Fin t)) = across R (P.part x) (P.part y) := by
    convert pairEdges_pair R P.part ne using 2
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [pair_eq, across_card_inst R (fun a b => Classical.propDecidable (R.Adj a b)) _ _ disjoint] at edges
  refine ⟨regular, ?_⟩
  rw [SteinerSubcutTransfer.density_inst R (fun a b => Classical.propDecidable (R.Adj a b)),
    cellSize x (subS hx), cellSize y (subS hy)]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  apply (le_div_iff₀ (mul_pos hm' hm')).2
  have const : (0 : ℝ) < ((10^r * (2*h-1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  apply le_of_mul_le_mul_right _ const
  have countR : (minBlocks : ℝ) * (s : ℝ)^2 ≤
      ((10^r * (2*h-1) : ℕ) : ℝ) * ((R.interedges (P.part x) (P.part y)).card : ℝ) := by
    exact_mod_cast edges
  exact (rate.trans countR).trans_eq (mul_comm ..)

end SteinerDeletionRegularCells
