import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Entropy bound for sampling without replacement

A uniform `k`-subset of a finite set meets a fixed exceptional set of
density at most `eta` in at least `t` points with probability at most
`2^k * eta^t`. Count a `t`-subset of the exceptional intersection as a
witness, then compare the two falling factorials.
-/

open Finset
open scoped BigOperators Classical

namespace SteinerSubsetEntropy

variable {V : Type*}

noncomputable def bad (X Z : Finset V) (k t : ℕ) : Finset (Finset V) :=
  (X.powersetCard k).filter fun U => t ≤ (U ∩ Z).card

/-- Count a witness inside each bad intersection. For a fixed witness,
the rest of the sample is a subset of its complement. -/
theorem card_bad_witnesses (X Z : Finset V) (k t : ℕ) :
    (bad X Z k t).card ≤ (X ∩ Z).card.choose t * (X.card-t).choose (k-t) := by
  let witnesses := (X ∩ Z).powersetCard t
  let supersets (T : Finset V) := (X.powersetCard k).filter fun U => T ⊆ U
  have covers : bad X Z k t ⊆ witnesses.biUnion supersets := by
    intro U hU
    obtain ⟨inX,large⟩ := Finset.mem_filter.mp hU
    have Us : U ⊆ X := (Finset.mem_powersetCard.mp inX).1
    obtain ⟨T,sub,card⟩ := Finset.exists_subset_card_eq large
    have Tx : T ⊆ X ∩ Z := by
      intro x hx
      obtain ⟨u,z⟩ := Finset.mem_inter.mp (sub hx)
      exact Finset.mem_inter.mpr ⟨Us u,z⟩
    exact Finset.mem_biUnion.mpr ⟨T,Finset.mem_powersetCard.mpr ⟨Tx,card⟩,
      Finset.mem_filter.mpr ⟨inX,sub.trans Finset.inter_subset_left⟩⟩
  have extend (T : Finset V) (hT : T ∈ witnesses) :
      (supersets T).card ≤ (X.card-t).choose (k-t) := by
    obtain ⟨Tsub,Tcard⟩ := Finset.mem_powersetCard.mp hT
    have Tx : T ⊆ X := Tsub.trans Finset.inter_subset_left
    have toRest : (supersets T).card ≤ ((X \ T).powersetCard (k-t)).card := by
      apply Finset.card_le_card_of_injOn (fun U => U \ T)
      · intro U hU
        obtain ⟨Uin,Tin⟩ := Finset.mem_filter.mp hU
        obtain ⟨Usub,Ucard⟩ := Finset.mem_powersetCard.mp Uin
        apply Finset.mem_powersetCard.mpr
        refine ⟨?_, ?_⟩
        · intro x hx
          obtain ⟨u,out⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨Usub u,out⟩
        · rw [Finset.card_sdiff_of_subset Tin,Ucard,Tcard]
      · intro A hA B hB eq
        have ta : T ⊆ A := (Finset.mem_filter.mp hA).2
        have tb : T ⊆ B := (Finset.mem_filter.mp hB).2
        calc
          A = (A \ T) ∪ T := (Finset.sdiff_union_of_subset ta).symm
          _ = (B \ T) ∪ T := congrArg (fun U : Finset V => U ∪ T) eq
          _ = B := Finset.sdiff_union_of_subset tb
    exact toRest.trans_eq (by rw [Finset.card_powersetCard,Finset.card_sdiff_of_subset Tx,Tcard])
  calc
    _ ≤ (witnesses.biUnion supersets).card := Finset.card_le_card covers
    _ ≤ witnesses.card*(X.card-t).choose (k-t) := Finset.card_biUnion_le_card_mul _ _ _ extend
    _ = _ := by rw [Finset.card_powersetCard]

/-- Every factor of the falling factorial for the exceptional count
is at most eta times the matching factor for the ambient count. -/
theorem choose_le_density_pow (N m t : ℕ) (ht : t ≤ N)
    {eta : ℝ} (eta0 : 0 ≤ eta) (eta1 : eta ≤ 1) (density : (m : ℝ) ≤ eta*N) :
    (m.choose t : ℝ) ≤ eta^t*(N.choose t : ℝ) := by
  have factor (i : ℕ) (hi : i ∈ Finset.range t) :
      ((m-i : ℕ) : ℝ) ≤ eta*((N-i : ℕ) : ℝ) := by
    by_cases small : i ≤ m
    · have leN : i ≤ N := (Nat.le_of_lt (Finset.mem_range.mp hi)).trans ht
      rw [Nat.cast_sub small,Nat.cast_sub leN]
      have scaled := mul_le_mul_of_nonneg_right eta1 (Nat.cast_nonneg (α := ℝ) i)
      linarith only [density,scaled]
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge small),Nat.cast_zero]
      exact mul_nonneg eta0 (Nat.cast_nonneg _)
  have falling : (m.descFactorial t : ℝ) ≤ eta^t*(N.descFactorial t : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_prod_range,Nat.cast_prod,Nat.cast_prod]
    calc
      _ ≤ ∏ i ∈ Finset.range t, eta*((N-i : ℕ) : ℝ) :=
        Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) factor
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
  have pos : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  apply le_of_mul_le_mul_left _ pos
  have comparison (s : ℕ) : (s.descFactorial t : ℝ) = (t.factorial : ℝ)*(s.choose t : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose s t
  rw [comparison m,comparison N] at falling
  calc
    _ ≤ eta^t*((t.factorial : ℝ)*(N.choose t : ℝ)) := falling
    _ = _ := by ring

/-- The counting version. The exceptional set need not already be
restricted to the sampling set. -/
theorem card_bad_bound_choose (X Z : Finset V) {k t : ℕ} (htk : t ≤ k) (hk : k ≤ X.card)
    {eta : ℝ} (eta0 : 0 ≤ eta)
    (density : ((X ∩ Z).card : ℝ) ≤ eta*(X.card : ℝ)) :
    ((bad X Z k t).card : ℝ) ≤ (X.card.choose k : ℝ)*(k.choose t : ℝ)*eta^t := by
  by_cases eta1 : eta ≤ 1
  · have witness : ((bad X Z k t).card : ℝ) ≤
        ((X ∩ Z).card.choose t : ℝ)*((X.card-t).choose (k-t) : ℝ) := by
      exact_mod_cast card_bad_witnesses X Z k t
    have ratio := choose_le_density_pow X.card (X ∩ Z).card t (htk.trans hk) eta0 eta1 density
    have choose : (X.card.choose t : ℝ)*((X.card-t).choose (k-t) : ℝ) =
        (X.card.choose k : ℝ)*(k.choose t : ℝ) := by
      exact_mod_cast (Nat.choose_mul htk (n := X.card)).symm
    calc
      _ ≤ _ := witness
      _ ≤ (eta^t*(X.card.choose t : ℝ))*((X.card-t).choose (k-t) : ℝ) :=
        mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg _)
      _ = _ := by
        rw [← choose]
        ring
  · have etaGe : (1 : ℝ) ≤ eta := le_of_lt (lt_of_not_ge eta1)
    have cap : ((bad X Z k t).card : ℝ) ≤ (X.card.choose k : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset ..)).trans_eq (Finset.card_powersetCard _ _)
    have powerE : 1 ≤ eta^t := one_le_pow₀ etaGe
    have powerK : (1 : ℝ) ≤ k.choose t := by
      exact_mod_cast (show 1 ≤ k.choose t from Nat.choose_pos htk)
    calc
      _ ≤ _ := cap
      _ = (X.card.choose k : ℝ)*1*1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left powerK (Nat.cast_nonneg _))
        powerE zero_le_one (by positivity)

/-- Replace the witness count by the simpler bound `2^k`. -/
theorem card_bad_bound (X Z : Finset V) {k t : ℕ} (htk : t ≤ k) (hk : k ≤ X.card)
    {eta : ℝ} (eta0 : 0 ≤ eta)
    (density : ((X ∩ Z).card : ℝ) ≤ eta*(X.card : ℝ)) :
    ((bad X Z k t).card : ℝ) ≤ (X.card.choose k : ℝ)*2^k*eta^t := by
  have bound : (k.choose t : ℝ) ≤ 2^k := by exact_mod_cast Nat.choose_le_two_pow k t
  exact (card_bad_bound_choose X Z htk hk eta0 density).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
      (pow_nonneg eta0 _))

/-- The normalized mass for choosing a uniform `k`-subset. -/
theorem bad_mass (X Z : Finset V) {k t : ℕ} (htk : t ≤ k) (hk : k ≤ X.card)
    {eta : ℝ} (eta0 : 0 ≤ eta)
    (density : ((X ∩ Z).card : ℝ) ≤ eta*(X.card : ℝ)) :
    ((bad X Z k t).card : ℝ)/(X.card.choose k : ℝ) ≤ 2^k*eta^t := by
  have pos : (0 : ℝ) < X.card.choose k := by exact_mod_cast Nat.choose_pos hk
  apply (div_le_iff₀ pos).mpr
  calc
    _ ≤ (X.card.choose k : ℝ)*2^k*eta^t := card_bad_bound X Z htk hk eta0 density
    _ = _ := by ring

/-- Density written as a ratio, with the positive sample assumption
ensuring a nonzero ambient denominator. -/
theorem bad_mass_ratio (X Z : Finset V) {k t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hk : k ≤ X.card) {eta : ℝ}
    (density : ((X ∩ Z).card : ℝ)/(X.card : ℝ) ≤ eta) :
    ((bad X Z k t).card : ℝ)/(X.card.choose k : ℝ) ≤ 2^k*eta^t := by
  have pos : (0 : ℝ) < X.card := by
    exact_mod_cast (show 0 < X.card from zero_lt_one.trans_le (ht.trans (htk.trans hk)))
  have eta0 : 0 ≤ eta := (div_nonneg (Nat.cast_nonneg _) pos.le).trans density
  exact bad_mass X Z htk hk eta0 ((div_le_iff₀ pos).mp density)

end SteinerSubsetEntropy
