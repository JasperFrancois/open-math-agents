import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Counting irregular supports from irregular pairs

For Claim 6 in Lemma 5.22, an irregular support contains an irregular
pair. Deleting that pair injects all such supersets into sets with two
fewer cells, giving the required polynomial exceptional-set bound.
-/

open Finset
open scoped Classical BigOperators

namespace SteinerRegularSupports
variable {V : Type*}

noncomputable def good (T : Finset V) (bad : Finset (Finset V)) (r : ℕ) :
    Finset (Finset V) := (T.powersetCard r).filter fun S => ∀ p∈bad, ¬p⊆S

theorem bad_count (T : Finset V) (bad : Finset (Finset V)) {r : ℕ}
    (pairs : bad ⊆ T.powersetCard 2) :
    (T.powersetCard r \ good T bad r).card ≤ bad.card*T.card.choose (r-2) := by
  let containing (p : Finset V) := (T.powersetCard r).filter fun S => p⊆S
  have covers : T.powersetCard r \ good T bad r ⊆ bad.biUnion containing := by
    intro S h
    obtain ⟨inT,err⟩ := Finset.mem_sdiff.mp h
    by_contra absent
    have regular : ∀ p∈bad, ¬p⊆S := by
      intro p hp has
      exact absent (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨inT,has⟩⟩)
    exact err (Finset.mem_filter.mpr ⟨inT,regular⟩)
  have each (p : Finset V) (hp : p∈bad) : (containing p).card ≤ T.card.choose (r-2) := by
    have size : p.card=2 := (Finset.mem_powersetCard.mp (pairs hp)).2
    rw [← Finset.card_powersetCard]
    apply Finset.card_le_card_of_injOn (fun S => S \ p)
    · intro S hS
      obtain ⟨inT,has⟩ := Finset.mem_filter.mp hS
      obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp inT
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans sub,by
        rw [Finset.card_sdiff_of_subset has,sz,size]⟩
    · intro S hS U hU eq
      have Ss := Finset.mem_filter.mp hS |>.2
      have Us := Finset.mem_filter.mp hU |>.2
      change S \ p = U \ p at eq
      calc
        S = (S \ p) ∪ p := (Finset.sdiff_union_of_subset Ss).symm
        _ = (U \ p) ∪ p := congrArg (· ∪ p) eq
        _ = U := Finset.sdiff_union_of_subset Us
  exact (Finset.card_le_card covers).trans (Finset.card_biUnion_le_card_mul _ _ _ each)

/-- The parameter hierarchy may be expressed directly by an upper bound
on the proportion of irregular pairs. -/
theorem claim6_miss (T : Finset V) (bad : Finset (Finset V))
    (pairs : bad⊆T.powersetCard 2) {ε β : ℝ} (_ε0 : 0≤ε) (_β0 : 0≤β)
    (few : (bad.card:ℝ)≤ε*(T.card:ℝ)^2)
    (hierarchy : ε≤(β/2)^21/(2*(Nat.factorial 21:ℝ))) :
    (((T.powersetCard 21 \ good T bad 21).card):ℝ) ≤
      (β*T.card/2)^21/(2*(Nat.factorial 21:ℝ)) := by
  have count : (((T.powersetCard 21 \ good T bad 21).card):ℝ) ≤
      (bad.card:ℝ)*(T.card.choose 19:ℝ) := by
    exact_mod_cast (bad_count (r:=21) T bad pairs)
  have choose : (T.card.choose 19:ℝ) ≤ (T.card:ℝ)^19 := by
    exact_mod_cast Nat.choose_le_pow T.card 19
  calc
    _ ≤ _ := count
    _ ≤ (ε*(T.card:ℝ)^2)*(T.card:ℝ)^19 := mul_le_mul few choose (by positivity) (by positivity)
    _ = ε*(T.card:ℝ)^21 := by ring
    _ ≤ ((β/2)^21/(2*(Nat.factorial 21:ℝ)))*(T.card:ℝ)^21 :=
      mul_le_mul_of_nonneg_right hierarchy (by positivity)
    _ = _ := by ring

/-- Under the quantitative exceptional-set hypothesis there is at least
one regular support, before averaging over the layers. -/
theorem good_nonempty (T : Finset V) (bad : Finset (Finset V)) {β : ℝ}
    (β0 : 0≤β) (β1 : β≤1) (many : 42≤T.card)
    (miss : (((T.powersetCard 21 \ good T bad 21).card):ℝ) ≤
      (β*T.card/2)^21/(2*(Nat.factorial 21:ℝ))) :
    (good T bad 21).Nonempty := by
  by_contra empty
  have eq := Finset.not_nonempty_iff_eq_empty.mp empty
  rw [eq,Finset.sdiff_empty,Finset.card_powersetCard] at miss
  let F : ℝ := Nat.factorial 21
  let t : ℝ := T.card
  have Fp : 0<F := by dsimp [F]; positivity
  have big : 42≤t := by dsimp only [t]; exact_mod_cast many
  have floor : t/2 ≤ ((T.card+1-21:ℕ):ℝ) := by
    have le : 21 ≤ T.card+1 := by omega
    rw [Nat.cast_sub le,Nat.cast_add]
    norm_num
    change t/2 ≤ t+1-21
    linarith
  have lower : (t/2)^21/F ≤ (T.card.choose 21:ℝ) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) floor 21) Fp.le).trans (Nat.pow_le_choose 21 _)
  have short : (β*t/2)^21/(2*F) < (t/2)^21/F := calc
    _ ≤ (t/2)^21/(2*F) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      simpa only [one_mul] using div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right β1 (by positivity : 0≤t)) (by norm_num : (0:ℝ)≤2)
    _ < _ := div_lt_div_of_pos_left (by positivity) Fp (by linarith)
  exact (not_lt_of_ge lower) (miss.trans_lt short)

end SteinerRegularSupports
