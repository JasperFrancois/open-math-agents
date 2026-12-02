import notes.Erdos559.SteinerInheritanceBadSamples

/-!
Sample-count form of regularity inheritance. Sparse upper bounds control
degrees on exceptional sets, while fixed smaller test samples compress
each possible source obstruction.
-/

open Finset SimpleGraph
open scoped BigOperators Classical
open SteinerInheritanceCompression SteinerInheritanceBadSamples

namespace SteinerInheritanceSmallSets

variable {V : Type*}

local notation "links" => SteinerRegularTrimming.links

noncomputable def badPairs (G : SimpleGraph V) (X Y : Finset V) (q : ℕ)
    (η p a : ℝ) : Finset (Finset V × Finset V) :=
  ((X.powersetCard q) ×ˢ (Y.powersetCard q)).filter fun pair =>
    ¬ (SparsePairs.Regular G η p pair.1 pair.2 ∧
      |SparsePairs.density G pair.1 pair.2 - SparsePairs.density G X Y| ≤ 4*a)

set_option maxHeartbeats 1500000 in
theorem count_bad_pairs (G : SimpleGraph V) (X Y : Finset V)
    (tests : Finset (Finset V)) {r h q D : ℕ}
    (qx : q ≤ X.card) (qy : q ≤ Y.card) (q1 : 1 ≤ q)
    (threshold : r ≤ h) (fits : h+1 ≤ q) (large : q ≤ D*(h+1))
    {ε η p a b C α β : ℝ}
    (εpos : 0 < ε) (ηpos : 0 < η) (η1 : η ≤ 1) (αpos : 0 < α)
    (a0 : 0 ≤ a) (β0 : 0 ≤ β) (β1 : β ≤ 1)
    (εsmall : 2*ε ≤ (β/16)^D) (αsmall : 2*α ≤ (β/16)^D)
    (smallEps : ε ≤ α) (slack : ε*p+b ≤ a) (margin : 8*a ≤ η*p)
    (room : (h:ℝ) ≤ η*q) (gap : C*h ≤ a*(η*q))
    (reg : SparsePairs.Regular G ε p X Y)
    (apartXY : Disjoint X Y) (densityCap : SparsePairs.density G X Y ≤ C)
    (testsCap : tests.card ≤ 2^q)
    (testsRange : ∀ T ∈ tests, T ⊆ Y ∧ r ≤ T.card)
    (cut : ∀ U W : Finset V, (U ⊆ X ∧ W ⊆ Y ∨ U ⊆ Y ∧ W ⊆ X) →
      r ≤ U.card → r ≤ W.card → ((G.interedges U W).card : ℝ) ≤ C*U.card*W.card)
    (hasTest : ∀ W ⊆ Y, α*(Y.card : ℝ) ≤ W.card →
      ∃ T ∈ tests, T ⊆ W ∧ T.Nonempty ∧ ∀ x ∈ X,
        |((links G x W).card : ℝ)/W.card - SparsePairs.density G X Y| ≤ ε*p →
        |((links G x T).card : ℝ)/T.card - ((links G x W).card : ℝ)/W.card| ≤ b) :
    ((badPairs G X Y q η p a).card : ℝ) ≤
      (X.card.choose q : ℝ)*(Y.card.choose q : ℝ)*β^q := by
  let d := SparsePairs.density G X Y
  let leftEx (T : Finset V) := exceptional G X T d a
  let rightEx (_A U : Finset V) := exceptional G Y U d (2*a)
  let goodTests := tests.filter fun T => ((leftEx T).card : ℝ) ≤ 2*ε*X.card
  let targetTests (A : Finset V) := A.powerset.filter fun U => η*(q:ℝ) ≤ U.card
  let rare := hits X goodTests leftEx q (h+1)
  have d0 : 0 ≤ d := by
    unfold d SparsePairs.density
    positivity
  have yp : Y.Nonempty := card_pos.mp (by omega)
  have ap {A : Finset V} (ha : A ∈ X.powersetCard q) : A.Nonempty := by
    have := (mem_powersetCard.mp ha).2
    exact card_pos.mp (by omega)
  have bp {B : Finset V} (hb : B ∈ Y.powersetCard q) : B.Nonempty := by
    have := (mem_powersetCard.mp hb).2
    exact card_pos.mp (by omega)
  have leftCap : ((goodTests.card : ℕ) : ℝ) ≤ (2:ℝ)^q := by
    exact_mod_cast (card_filter_le _ _).trans testsCap
  have targetCap (A : Finset V) (ha : A ∈ X.powersetCard q) :
      (targetTests A).card ≤ 2^(q+1) := by
    have bound := card_filter_le A.powerset (fun U : Finset V => η*(q:ℝ) ≤ U.card)
    rw [card_powerset, (mem_powersetCard.mp ha).2] at bound
    exact bound.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have smallL (T : Finset V) (mem : T ∈ goodTests) :
      ((X ∩ leftEx T).card : ℝ) ≤ (2*ε)*X.card := by
    have smaller : ((X ∩ leftEx T).card : ℝ) ≤ (leftEx T).card := by
      exact_mod_cast card_le_card (inter_subset_right (s₁ := X) (s₂ := leftEx T))
    exact smaller.trans (mem_filter.mp mem).2
  have smallR (A : Finset V) (ha : A ∈ X.powersetCard q) (notrare : A ∉ rare)
      (U : Finset V) (hu : U ∈ targetTests A) :
      ((Y ∩ rightEx A U).card : ℝ) ≤ (2*α)*Y.card := by
    obtain ⟨sub, largeU⟩ := mem_filter.mp hu
    have uA := mem_powerset.mp sub
    have aX := (mem_powersetCard.mp ha).1
    have uq : 0 < (U.card : ℝ) := (mul_pos ηpos (by exact_mod_cast (show 0 < q by omega))).trans_le largeU
    have uPos : U.Nonempty := card_pos.mp (by exact_mod_cast uq)
    have fit : h ≤ U.card := by exact_mod_cast room.trans largeU
    have gapU : C*h ≤ a*U.card := gap.trans (mul_le_mul_of_nonneg_left largeU a0)
    have bound := small_target_of_no_source_witness G X Y A U tests h εpos a0 αpos
      uPos yp uA aX fit gapU slack smallEps reg densityCap
      (by
        intro T hT Z zU hz
        obtain ⟨subT,fitT⟩ := testsRange T hT
        have cut' := cut Z T (Or.inl ⟨zU.trans (uA.trans aX),subT⟩) (by omega) fitT
        simpa [hz] using cut')
      hasTest
      (by
        intro T hT low
        have notHit : ¬ h+1 ≤ (A ∩ leftEx T).card := fun hit =>
          notrare (mem_hits.mpr ⟨ha,T,mem_filter.mpr ⟨hT,low⟩,hit⟩)
        change (A ∩ leftEx T).card ≤ h
        omega)
    have smaller : ((Y ∩ rightEx A U).card : ℝ) ≤ (rightEx A U).card := by
      exact_mod_cast card_le_card (inter_subset_right (s₁ := Y) (s₂ := rightEx A U))
    exact smaller.trans bound
  have classify (Z : Finset V × Finset V) (mem : Z ∈ badPairs G X Y q η p a) :
      Z.1 ∈ X.powersetCard q ∧ Z.2 ∈ Y.powersetCard q ∧
        (Z.1 ∈ rare ∨ Z.2 ∈ hits Y (targetTests Z.1) (rightEx Z.1) q (h+1)) := by
    obtain ⟨sample, fails⟩ := mem_filter.mp mem
    obtain ⟨ha,hb⟩ := mem_product.mp sample
    refine ⟨ha,hb,?_⟩
    by_cases notrare : Z.1 ∈ rare
    · exact Or.inl notrare
    · right
      by_contra miss
      obtain ⟨aX,aSize⟩ := mem_powersetCard.mp ha
      obtain ⟨bY,bSize⟩ := mem_powersetCard.mp hb
      have disj := Disjoint.mono aX bY apartXY
      have fit : (h:ℝ) ≤ η*Z.2.card := by simpa [bSize] using room
      have gain : C*h ≤ 2*a*(η*Z.2.card) := by
        rw [bSize]
        exact gap.trans (by nlinarith only [a0,ηpos,show 0 ≤ a*(η*(q:ℝ)) by positivity])
      apply fails
      apply regular_of_few_target_exceptions G Z.1 Z.2 Y h ηpos η1 d0 a0 margin densityCap
        (ap ha) (bp hb) bY disj fit gain
      · intro U uA largeU K kB ksize
        have hU : h ≤ U.card := by
          have largeU' : η*(q:ℝ) ≤ U.card := by simpa [aSize] using largeU
          exact_mod_cast room.trans largeU'
        have upper := cut K U (Or.inr ⟨kB.trans bY,uA.trans aX⟩)
          (by omega) (threshold.trans hU)
        simpa [ksize] using upper
      · intro U uA largeU
        have hU : U ∈ targetTests Z.1 :=
          mem_filter.mpr ⟨mem_powerset.mpr uA,by simpa [aSize] using largeU⟩
        have notHit : ¬ h+1 ≤ (Z.2 ∩ rightEx Z.1 U).card := fun hit =>
          miss (mem_hits.mpr ⟨hb,U,hU,hit⟩)
        change (Z.2 ∩ rightEx Z.1 U).card ≤ h
        omega
  have estimate := pair_count X Y goodTests leftEx targetTests rightEx
    (badPairs G X Y q η p a) fits qx qy
    (show 0 ≤ 2*ε by positivity) (show 0 ≤ 2*α by positivity)
    smallL smallR leftCap targetCap classify
  refine estimate.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact SteinerInheritanceRates.bad_fraction q1 large (by rfl)
    (by positivity) (by positivity) β0 β1 εsmall αsmall

end SteinerInheritanceSmallSets
