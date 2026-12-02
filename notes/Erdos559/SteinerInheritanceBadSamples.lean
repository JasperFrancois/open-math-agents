import notes.Erdos559.SteinerInheritanceRates
import notes.Erdos559.SteinerInheritanceCompression

/-!
Count two-stage bad samples. A bad pair either hits a fixed exceptional
source set or, after the source sample is fixed, hits one of the exceptional
target sets indexed by its large subsets.
-/

open Finset
open scoped BigOperators Classical

namespace SteinerInheritanceBadSamples

variable {V I J : Type*}

noncomputable def hits (X : Finset V) (tests : Finset I) (exceptional : I → Finset V)
    (q t : ℕ) : Finset (Finset V) :=
  tests.biUnion fun i => SteinerSubsetEntropy.bad X (exceptional i) q t

theorem mem_hits {X : Finset V} {tests : Finset I} {exceptional : I → Finset V}
    {q t : ℕ} {A : Finset V} :
    A ∈ hits X tests exceptional q t ↔
      A ∈ X.powersetCard q ∧ ∃ i ∈ tests, t ≤ (A ∩ exceptional i).card := by
  simp only [hits, mem_biUnion, SteinerSubsetEntropy.bad, mem_filter]
  constructor
  · rintro ⟨i,hi,hA,hin⟩
    exact ⟨hA,i,hi,hin⟩
  · rintro ⟨hA,i,hi,hin⟩
    exact ⟨i,hi,hA,hin⟩

theorem hits_card (X : Finset V) (tests : Finset I) (exceptional : I → Finset V)
    {q t : ℕ} (htq : t ≤ q) (hqX : q ≤ X.card) {η : ℝ} (η0 : 0 ≤ η)
    (density : ∀ i ∈ tests, ((X ∩ exceptional i).card : ℝ) ≤ η*X.card) :
    ((hits X tests exceptional q t).card : ℝ) ≤
      (X.card.choose q : ℝ)*(tests.card:ℝ)*(q.choose t : ℝ)*η^t := by
  have count : (hits X tests exceptional q t).card ≤
    ∑ i ∈ tests, (SteinerSubsetEntropy.bad X (exceptional i) q t).card := by
    exact card_biUnion_le
  calc
    _ ≤ ∑ i ∈ tests, ((SteinerSubsetEntropy.bad X (exceptional i) q t).card : ℝ) := by
      exact_mod_cast count
    _ ≤ ∑ _i ∈ tests, ((X.card.choose q : ℝ)*(q.choose t : ℝ)*η^t) :=
      sum_le_sum fun i hi => SteinerSubsetEntropy.card_bad_bound_choose X (exceptional i)
        htq hqX η0 (density i hi)
    _ = _ := by simp; ring

set_option maxHeartbeats 850000 in
theorem pair_count (X Y : Finset V) (tests : Finset I) (exceptional : I → Finset V)
    (targetTests : Finset V → Finset J) (targetExceptional : Finset V → J → Finset V)
    (bad : Finset (Finset V × Finset V)) {q t : ℕ} (htq : t ≤ q)
    (hqX : q ≤ X.card) (hqY : q ≤ Y.card)
    {η θ w : ℝ} (η0 : 0 ≤ η) (θ0 : 0 ≤ θ)
    (smallSource : ∀ i ∈ tests, ((X ∩ exceptional i).card:ℝ) ≤ η*X.card)
    (smallTarget : ∀ A ∈ X.powersetCard q, A ∉ hits X tests exceptional q t →
      ∀ j ∈ targetTests A, ((Y ∩ targetExceptional A j).card:ℝ) ≤ θ*Y.card)
    (capSource : (tests.card:ℝ) ≤ w)
    (capTarget : ∀ A ∈ X.powersetCard q, (targetTests A).card ≤ 2^(q+1))
    (classified : ∀ Z ∈ bad, Z.1 ∈ X.powersetCard q ∧ Z.2 ∈ Y.powersetCard q ∧
      (Z.1 ∈ hits X tests exceptional q t ∨
       Z.2 ∈ hits Y (targetTests Z.1) (targetExceptional Z.1) q t)) :
    (bad.card : ℝ) ≤ (X.card.choose q : ℝ)*(Y.card.choose q : ℝ) *
      (w*(q.choose t : ℝ)*η^t + (2:ℝ)^(q+1)*(q.choose t : ℝ)*θ^t) := by
  let rare := hits X tests exceptional q t
  let clean := (X.powersetCard q).filter (· ∉ rare)
  let right (A : Finset V) := hits Y (targetTests A) (targetExceptional A) q t
  let fiber (A : Finset V) := ({A} : Finset (Finset V)).product (right A)
  have covers : bad ⊆ (rare.product (Y.powersetCard q)) ∪ clean.biUnion fiber := by
    intro Z hZ
    obtain ⟨hX,hY,h⟩ := classified Z hZ
    by_cases hRare : Z.1 ∈ rare
    · exact mem_union_left _ (mem_product.mpr ⟨hRare,hY⟩)
    · apply mem_union_right
      exact mem_biUnion.mpr ⟨Z.1,mem_filter.mpr ⟨hX,hRare⟩,
        mem_product.mpr ⟨mem_singleton_self _,h.resolve_left hRare⟩⟩
  have lcount := hits_card X tests exceptional htq hqX η0 smallSource
  have cleanCap : (clean.card : ℝ) ≤ (X.card.choose q : ℝ) := by
    have le := card_filter_le (s := X.powersetCard q) (p := (· ∉ rare))
    rw [card_powersetCard] at le
    exact_mod_cast le
  have each (A : Finset V) (hA : A ∈ clean) :
      ((fiber A).card : ℝ) ≤
        (Y.card.choose q : ℝ)*(2:ℝ)^(q+1)*(q.choose t : ℝ)*θ^t := by
    have ⟨hx,hn⟩ := mem_filter.mp hA
    have upper := hits_card Y (targetTests A) (targetExceptional A)
      htq hqY θ0 (smallTarget A hx hn)
    have cap : ((targetTests A).card:ℝ) ≤ (2:ℝ)^(q+1) := by exact_mod_cast capTarget A hx
    dsimp [fiber]
    rw [card_product, card_singleton, one_mul]
    exact upper.trans (by gcongr)
  have eachSum : ((clean.biUnion fiber).card : ℝ) ≤
      (X.card.choose q : ℝ)*((Y.card.choose q : ℝ)*(2:ℝ)^(q+1)*(q.choose t : ℝ)*θ^t) := by
    have cSum : (clean.biUnion fiber).card ≤ ∑ A ∈ clean, (fiber A).card := card_biUnion_le
    calc
      _ ≤ ∑ A ∈ clean, ((fiber A).card : ℝ) := by exact_mod_cast cSum
      _ ≤ ∑ _A ∈ clean, ((Y.card.choose q : ℝ)*(2:ℝ)^(q+1)*(q.choose t : ℝ)*θ^t) :=
        sum_le_sum each
      _ = (clean.card : ℝ)*((Y.card.choose q : ℝ)*(2:ℝ)^(q+1)*(q.choose t : ℝ)*θ^t) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right cleanCap (by positivity)
  have lsum : ((rare.product (Y.powersetCard q)).card : ℝ) ≤
      (X.card.choose q : ℝ)*w*(q.choose t : ℝ)*η^t*(Y.card.choose q : ℝ) := by
    change ((rare ×ˢ Y.powersetCard q).card : ℝ) ≤ _
    rw [card_product, card_powersetCard, Nat.cast_mul]
    have lcount' : (rare.card:ℝ) ≤ (X.card.choose q : ℝ)*w*(q.choose t : ℝ)*η^t :=
      lcount.trans (by gcongr)
    exact mul_le_mul_of_nonneg_right lcount' (by positivity)
  have combined : (bad.card : ℝ) ≤
      ((rare.product (Y.powersetCard q)).card : ℝ) + ((clean.biUnion fiber).card : ℝ) := by
    exact_mod_cast (card_le_card covers).trans (card_union_le _ _)
  exact (combined.trans (add_le_add lsum eachSum)).trans_eq (by ring)

end SteinerInheritanceBadSamples
