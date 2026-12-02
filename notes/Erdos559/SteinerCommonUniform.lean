import notes.Erdos559.SteinerCommonConcentration

/-!
# Uniform concentration for common neighborhoods

Union over all sizes of a disjoint anchor family. At each size `m`
there are at most `n^(d*m)` families, so an exponent proportional
to `m n p^d` covers the entire family count at the logarithmic scale.
-/

open Finset SimpleGraph FiniteBernoulli
open scoped BigOperators Classical

namespace SteinerCommonNeighborhoods

variable {V : Type*}

def Uniform [Fintype V] (d : ℕ) (p δ : ℝ) (A : Finset (Sym2 V)) : Prop :=
  ∀ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id →
    (∀ S ∈ P, S.card = d) → (P.card : ℝ)*p^d ≤ δ/4 → ¬ BadTotal P d p δ A

theorem count_exponential (N d m : ℕ) {q δ : ℝ} (Ntwo : 2 ≤ N) (hm : 1 ≤ m)
    (threshold : 48*((d : ℝ)+2)*Real.log N ≤ δ^2*N*q) :
    ((N : ℝ)^d)^m * (2*Real.exp (-(δ^2 * ((m : ℝ)*N*q))/48)) ≤ 2/(N : ℝ)^2 := by
  have Npos : (0 : ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have log0 := Real.log_nonneg N1
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have powered : ((N : ℝ)^d)^m = Real.exp ((d : ℝ)*(m : ℝ)*Real.log N) := by
    rw [← pow_mul, show (d : ℝ)*(m : ℝ) = ((d*m : ℕ) : ℝ) from (Nat.cast_mul ..).symm]
    rw [Real.exp_nat_mul, Real.exp_log Npos]
  have budget := mul_le_mul_of_nonneg_right threshold (Nat.cast_nonneg (α := ℝ) m)
  have two := mul_le_mul_of_nonneg_right m1 (show 0 ≤ 2*Real.log N by positivity)
  have exponent :
      (d : ℝ)*(m : ℝ)*Real.log N - δ^2*((m : ℝ)*N*q)/48 ≤ -2*Real.log N := by
    nlinarith only [budget,two]
  calc
    _ = 2*(Real.exp ((d : ℝ)*(m : ℝ)*Real.log N) *
        Real.exp (-(δ^2 * ((m : ℝ)*N*q))/48)) := by rw [powered]; ring
    _ = 2*Real.exp ((d : ℝ)*(m : ℝ)*Real.log N - δ^2*((m : ℝ)*N*q)/48) := by
      rw [← Real.exp_add]
      apply congrArg (fun t : ℝ => 2 * Real.exp t)
      ring
    _ ≤ 2*Real.exp (-2*Real.log N) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (by norm_num)
    _ = _ := by
      rw [show -2*Real.log N = -((2 : ℕ)*Real.log N) by ring, Real.exp_neg,
        Real.exp_nat_mul, Real.exp_log Npos, div_eq_mul_inv]

set_option maxHeartbeats 850000 in
/-- Uniform two-sided concentration over all eligible disjoint families,
with explicit finite failure probability `2/n`. -/
theorem uniform_failure [Fintype V] (d : ℕ) (hd : 0 < d) {p δ : ℝ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    (Ntwo : 2 ≤ Fintype.card V)
    (scale : 4*(d : ℝ) ≤ δ*Fintype.card V*p^d)
    (threshold : 48*((d : ℝ)+2)*Real.log (Fintype.card V) ≤ δ^2*Fintype.card V*p^d) :
    eventMass (⊤ : SimpleGraph V).edgeFinset p (fun A => ¬ Uniform d p δ A) ≤
      2/(Fintype.card V : ℝ) := by
  let N := Fintype.card V
  let E := (⊤ : SimpleGraph V).edgeFinset
  let sizes := Finset.Icc 1 N
  let atoms := (Finset.univ : Finset V).powersetCard d
  let family (m : ℕ) := atoms.powersetCard m
  let fits (P : Finset (Finset V)) := (P : Set (Finset V)).PairwiseDisjoint id ∧
    (P.card : ℝ)*p^d ≤ δ/4
  let bad (P : Finset (Finset V)) (A : Finset (Sym2 V)) := fits P ∧ BadTotal P d p δ A
  let fail (m : ℕ) (A : Finset (Sym2 V)) := ∃ P ∈ family m, bad P A
  have projected : eventMass E p (fun A => ¬ Uniform d p δ A) ≤
      eventMass E p (fun A => ∃ m ∈ sizes, fail m A) := by
    apply event_mono E p0 p1
    intro A _ missing
    by_contra absent
    apply missing
    intro P disj uniform small bad
    have nonempty : P.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at bad
      simp [BadTotal,total] at bad
    have union : (P.biUnion id).card = P.card*d := by
      rw [Finset.card_biUnion disj]
      exact Finset.sum_const_nat uniform
    have atMost : P.card ≤ N := by
      have count : (P.biUnion id).card ≤ N := Finset.card_le_univ _
      have le := Nat.mul_le_mul_left P.card (show 1≤d from hd)
      rw [Nat.mul_one, ← union] at le
      exact le.trans count
    have included : P ⊆ atoms := fun S hS =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S,uniform S hS⟩
    exact absent ⟨P.card,Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr nonempty,atMost⟩,
      P,Finset.mem_powersetCard.mpr ⟨included,rfl⟩,⟨disj,small⟩,bad⟩
  let tail (m : ℕ) := 2*Real.exp (-(δ^2*((m : ℝ)*N*p^d))/48)
  have fixed (m : ℕ) (P : Finset (Finset V)) (hP : P ∈ family m) :
      eventMass E p (bad P) ≤ tail m := by
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hP
    have uniform (S : Finset V) (hs : S ∈ P) : S.card = d :=
      (Finset.mem_powersetCard.mp (sub hs)).2
    by_cases h : fits P
    · have mono : eventMass E p (bad P) ≤ eventMass E p (BadTotal P d p δ) :=
        event_mono E p0 p1 (fun _ _ h => h.2)
      have bounded := family_tail P h.1 d uniform p0 p1 δ0 δ1 h.2 scale
      exact mono.trans (by simpa only [tail, N, card] using bounded)
    · unfold eventMass
      simp only [bad,h,false_and,if_false,Finset.sum_const_zero]
      dsimp [tail]
      positivity
  have perSize (m : ℕ) (hm : m ∈ sizes) : eventMass E p (fail m) ≤ 2/(N : ℝ)^2 := by
    have count : (family m).card ≤ (N^d)^m := by
      simp only [family,atoms,Finset.card_powersetCard,Finset.card_univ]
      exact (Nat.choose_le_pow (N.choose d) m).trans
        (Nat.pow_le_pow_left (Nat.choose_le_pow N d) m)
    calc
      _ ≤ ∑ P ∈ family m, eventMass E p (bad P) := FiniteBernoulli.union_bound E p0 p1 _ _
      _ ≤ ∑ _P ∈ family m, tail m := Finset.sum_le_sum (fixed m)
      _ = ((family m).card : ℝ)*tail m := by simp
      _ ≤ ((N : ℝ)^d)^m * tail m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by dsimp [tail]; positivity)
      _ ≤ _ := count_exponential N d m Ntwo (Finset.mem_Icc.mp hm).1 threshold
  calc
    _ ≤ _ := projected
    _ ≤ ∑ m ∈ sizes, eventMass E p (fail m) := FiniteBernoulli.union_bound E p0 p1 _ _
    _ ≤ ∑ _m ∈ sizes, 2/(N : ℝ)^2 := Finset.sum_le_sum perSize
    _ = _ := by
      change (∑ _m ∈ sizes, 2/(N : ℝ)^2) = 2/(N : ℝ)
      have Npos : 0 < (N : ℝ) := by exact_mod_cast (show 0<N by omega)
      have cardSizes : sizes.card = N := by simp [sizes, Nat.card_Icc]
      rw [Finset.sum_const, nsmul_eq_mul,cardSizes]
      field_simp

end SteinerCommonNeighborhoods
