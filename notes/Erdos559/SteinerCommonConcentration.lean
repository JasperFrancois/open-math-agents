import notes.Erdos559.SteinerCommonNeighborhoods
import notes.Erdos559.SteinerUnionRate

/-!
# Concentration for a fixed family of common neighborhoods

The exact outside count is binomial. The vertices in the anchor sets
can contribute at most the total size of those sets, so their effect
can be included in the error bound.
-/

open Finset SimpleGraph FiniteBernoulli
open scoped BigOperators Classical

namespace SteinerCommonNeighborhoods

theorem mean_bounds (N m d : ℕ) {q δ : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (fit : m*d ≤ N)
    (small : (m : ℝ)*q ≤ δ/4) (scale : 4*(d : ℝ) ≤ δ*N*q) :
    let μ := (m : ℝ)*N*q
    let μ' := SteinerUnionRate.unionRate m q * (↑(N-m*d : ℕ) : ℝ)
    (1-δ/2)*μ ≤ μ' ∧ μ' ≤ μ ∧ (m : ℝ)*d ≤ δ/4*μ := by
  let μ := (m : ℝ)*N*q
  let r := SteinerUnionRate.unionRate m q
  let o := (↑(N-m*d : ℕ) : ℝ)
  have μ0 : 0 ≤ μ := by positivity
  have r0 : 0 ≤ r := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q1) (by linarith))
  have o0 : 0 ≤ o := Nat.cast_nonneg _
  have split : o + (m : ℝ)*d = N := by
    dsimp [o]
    rw [Nat.cast_sub fit,Nat.cast_mul]
    ring
  obtain ⟨rUp, err⟩ := SteinerUnionRate.error_bounds m q0 q1
  have rcap : r ≤ (m : ℝ)*q := sub_nonneg.mp rUp
  have oCap : o ≤ N := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) d)]
  have up : r*o ≤ μ := by
    refine (mul_le_mul rcap oCap o0 (by positivity)).trans_eq ?_
    dsimp [μ]
    ring
  have hitCost : (m : ℝ)*d ≤ δ/4*μ := by
    have := mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg (α := ℝ) m)
    dsimp [μ]
    linarith
  have μcap : μ ≤ N := by
    have sq := mul_le_mul_of_nonneg_right (show (m : ℝ)*q ≤ 1 by linarith) (Nat.cast_nonneg (α := ℝ) N)
    dsimp [μ]
    linarith
  have lowerO : (1-δ/4)*(N : ℝ) ≤ o := by
    have capLoss := mul_le_mul_of_nonneg_left μcap (show 0 ≤ δ/4 by positivity)
    linarith only [split, hitCost, capLoss]
  have chooseCap : (m.choose 2 : ℝ) ≤ (m : ℝ)^2 := by exact_mod_cast Nat.choose_le_pow m 2
  have square := mul_le_mul_of_nonneg_right chooseCap (sq_nonneg q)
  have scaleSq := mul_le_mul_of_nonneg_right small (show 0 ≤ (m : ℝ)*q by positivity)
  have lowerR : (1-δ/4)*((m : ℝ)*q) ≤ r := by
    change (m : ℝ)*q-r ≤ (m.choose 2 : ℝ)*q^2 at err
    nlinarith only [err, square, scaleSq]
  have oPos : 0 ≤ (1-δ/4)*(N : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have k := mul_le_mul lowerR lowerO oPos r0
  have fraction : 1-δ/2 ≤ (1-δ/4)^2 := by nlinarith only [sq_nonneg δ]
  refine ⟨?_,up,hitCost⟩
  calc
    _ ≤ (1-δ/4)^2*μ := mul_le_mul_of_nonneg_right fraction μ0
    _ = _ := by dsimp [μ]; ring
    _ ≤ _ := k

variable {V : Type*}

noncomputable def total [Fintype V] (G : SimpleGraph V) (P : Finset (Finset V)) : Finset V :=
  Finset.univ.filter fun x => ∃ S ∈ P, ∀ y ∈ S, G.Adj x y

theorem total_iff [Fintype V] (G : SimpleGraph V) (P : Finset (Finset V)) {v : V} :
    v ∈ total G P ↔ ∃ S ∈ P, ∀ y ∈ S, G.Adj v y := by simp [total]

theorem covered_diff [Fintype V] (G : SimpleGraph V) (P : Finset (Finset V)) :
    covered G P = total G P \ P.biUnion id := by
  ext x
  simp only [covered_iff, outside, Finset.mem_sdiff, Finset.mem_univ, true_and, total_iff]
  tauto

theorem total_vs_covered [Fintype V] (G : SimpleGraph V) (P : Finset (Finset V))
    (disj : (P : Set (Finset V)).PairwiseDisjoint id)
    (d : ℕ) (size : ∀ S ∈ P, S.card = d) :
    (covered G P).card ≤ (total G P).card ∧
      (total G P).card ≤ (covered G P).card + P.card*d := by
  have split := Finset.card_inter_add_card_sdiff (total G P) (P.biUnion id)
  have union : (P.biUnion id).card = P.card*d := by
    rw [Finset.card_biUnion disj]
    exact Finset.sum_const_nat size
  have cap : (total G P ∩ P.biUnion id).card ≤ P.card*d :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq union
  rw [covered_diff]
  omega

def BadTotal [Fintype V] (P : Finset (Finset V)) (d : ℕ) (p δ : ℝ) (A : Finset (Sym2 V)) : Prop :=
  let μ := (P.card : ℝ)*Fintype.card V*p^d
  let count := (total (fromEdgeSet (A : Set (Sym2 V))) P).card
  (count : ℝ) < (1-δ)*μ ∨ (1+δ)*μ < (count : ℝ)

/-- The finite two-sided estimate for the full union of common
neighborhoods of a prescribed disjoint family. -/
theorem family_tail [Fintype V] (P : Finset (Finset V))
    (disj : (P : Set (Finset V)).PairwiseDisjoint id)
    (d : ℕ) (size : ∀ S ∈ P, S.card = d) {p δ : ℝ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    (small : (P.card : ℝ)*p^d ≤ δ/4)
    (scale : 4*(d : ℝ) ≤ δ*Fintype.card V*p^d) :
    eventMass (⊤ : SimpleGraph V).edgeFinset p (BadTotal P d p δ) ≤
      2 * Real.exp (-(δ^2 * ((P.card : ℝ)*Fintype.card V*p^d))/48) := by
  let r := SteinerUnionRate.unionRate P.card (p^d)
  let μ := (P.card : ℝ)*Fintype.card V*p^d
  let μ' := r*(outside P).card
  have q0 : 0 ≤ p^d := pow_nonneg p0 _
  have q1 : p^d ≤ 1 := pow_le_one₀ p0 p1
  have r0 : 0 ≤ r := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q1) (by linarith))
  have r1 : r ≤ 1 := sub_le_self _ (pow_nonneg (sub_nonneg.mpr q1) _)
  have setSize : (P.biUnion id).card = P.card*d := by
    rw [Finset.card_biUnion disj]
    exact Finset.sum_const_nat size
  have fit : P.card*d ≤ Fintype.card V := setSize ▸ Finset.card_le_univ _
  have bounds : (1-δ/2)*μ ≤ μ' ∧ μ' ≤ μ ∧ (P.card : ℝ)*d ≤ δ/4*μ := by
    dsimp only [μ']
    rw [outside_card P disj d size]
    exact mean_bounds (Fintype.card V) P.card d q0 q1 δ0 δ1 fit small scale
  let Q : Finset V → Prop := fun X => SteinerDegreeConcentration.Irregular X.card (outside P).card r (δ/2)
  have projection : eventMass (⊤ : SimpleGraph V).edgeFinset p (BadTotal P d p δ) ≤
      eventMass (⊤ : SimpleGraph V).edgeFinset p (fun A => Q (covered (fromEdgeSet (A : Set (Sym2 V))) P)) := by
    apply event_mono _ p0 p1
    intro A _ bad
    by_contra clean
    have ok : ¬ (((covered (fromEdgeSet (A : Set (Sym2 V))) P).card : ℝ) < (1-δ/2)*μ' ∨
        (1+δ/2)*μ' < ((covered (fromEdgeSet (A : Set (Sym2 V))) P).card : ℝ)) := by
      rwa [show (((covered (fromEdgeSet (A : Set (Sym2 V))) P).card : ℝ) < (1-δ/2)*μ' ∨
        (1+δ/2)*μ' < ((covered (fromEdgeSet (A : Set (Sym2 V))) P).card : ℝ)) ↔
        Q (covered (fromEdgeSet (A : Set (Sym2 V))) P) by
          unfold Q SteinerDegreeConcentration.Irregular; dsimp [μ']; ring_nf]
    have spread := not_or.mp ok
    have ⟨sub, extra⟩ := total_vs_covered (fromEdgeSet (A : Set (Sym2 V))) P disj d size
    have subR : ((covered (fromEdgeSet (A : Set (Sym2 V))) P).card : ℝ) ≤ (total (fromEdgeSet (A : Set (Sym2 V))) P).card := by exact_mod_cast sub
    have extraR : ((total (fromEdgeSet (A : Set (Sym2 V))) P).card : ℝ) ≤
        (covered (fromEdgeSet (A : Set (Sym2 V))) P).card + (P.card : ℝ)*d := by exact_mod_cast extra
    have lower := mul_le_mul_of_nonneg_left bounds.1 (show 0 ≤ 1-δ/2 by linarith)
    have upper := mul_le_mul_of_nonneg_left bounds.2.1 (show 0 ≤ 1+δ/2 by linarith)
    have zero : 0 ≤ μ := by dsimp [μ]; positivity
    rcases bad with bad | bad
    · change ((total (fromEdgeSet (A : Set (Sym2 V))) P).card : ℝ) < (1-δ)*μ at bad
      nlinarith only [bad,subR,spread.1,lower,mul_nonneg (sq_nonneg δ) zero]
    · change (1+δ)*μ < ((total (fromEdgeSet (A : Set (Sym2 V))) P).card : ℝ) at bad
      nlinarith only [bad,extraR,spread.2,upper,bounds.2.2,mul_nonneg δ0 zero]
  rw [covered_law P disj d size p Q] at projection
  have tail : eventMass (outside P) r Q ≤ 2*Real.exp (-((δ/2)^2*μ')/6) := by
    simpa only [Q,μ',← mul_assoc] using
      SteinerDegreeConcentration.count_tail (outside P) r0 r1
        (show 0 ≤ δ/2 by positivity) (show δ/2 ≤ 1 by linarith)
  apply projection.trans (tail.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have zero : 0 ≤ μ := by dsimp [μ]; positivity
  have half : μ/2 ≤ μ' := by
    have h := mul_le_mul_of_nonneg_right (show (1/2 : ℝ) ≤ 1-δ/2 by linarith) zero
    linarith only [h, bounds.1]
  have gain := mul_le_mul_of_nonneg_left half (sq_nonneg δ)
  nlinarith only [gain]

end SteinerCommonNeighborhoods
