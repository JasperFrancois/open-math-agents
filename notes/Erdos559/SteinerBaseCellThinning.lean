import notes.Erdos559.SteinerConditionalLaw
import notes.Erdos559.SteinerRegularityTransfer

/-!
# Thinning the base-host regular cells

For each fixed colouring of the chosen block activation, one
conditional edge draw preserves the selected regular cells and
satisfies the ambient sparse event.
-/

open Finset SimpleGraph
open SteinerCut SteinerEdgePartition SteinerConditioning BlockThinning
open scoped Classical BigOperators

namespace SteinerBaseCellThinning

variable {I V : Type*} [Fintype V]

/-- Two conditional failures with total mass below one leave an outcome
of positive conditional mass outside both failures. -/
theorem conditional_exists (B : I → Finset V) (blocks A : Finset I)
    (design : PairDesign B blocks) (sub : A ⊆ blocks) {p q : ℝ}
    (p0 : 0 < p) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (active : ∀ i ∈ blocks, p = activeProb (blockEdges B i) q)
    (P Q : Finset (Sym2 V) → Prop)
    (room : conditionalBad B blocks A q P + conditionalBad B blocks A q Q < 1) :
    ∃ E ⊆ (⊤ : SimpleGraph V).edgeFinset, ¬P E ∧ ¬Q E ∧
      0 < conditionalOutcome B blocks A E q := by
  let U := (⊤ : SimpleGraph V).edgeFinset
  have normalized : ∑ E ∈ U.powerset, conditionalOutcome B blocks A E q = 1 :=
    SteinerConditionalLaw.conditional_sum B blocks A design sub q
      (fun i hi => (active i (sub hi)).symm ▸ p0)
  have nonneg (E : Finset (Sym2 V)) : 0 ≤ conditionalOutcome B blocks A E q := by
    unfold conditionalOutcome
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i hi =>
        cond_nonneg _ _ q0 q1 ((active i (sub hi)).symm ▸ p0))
    · exact Finset.prod_nonneg (fun _ _ => by split_ifs <;> norm_num)
  by_contra absent
  have bound : (∑ E ∈ U.powerset, conditionalOutcome B blocks A E q) ≤
      conditionalBad B blocks A q P + conditionalBad B blocks A q Q := by
    unfold conditionalBad
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro E hE
    by_cases testP : P E
    · by_cases testQ : Q E
      · simp only [testP,testQ,if_true]
        exact le_add_of_nonneg_right (nonneg E)
      · simp [testP,testQ]
    · by_cases testQ : Q E
      · simp [testP,testQ]
      · simp only [testP,testQ,if_false,add_zero]
        exact le_of_not_gt fun pos =>
          absent ⟨E,Finset.mem_powerset.mp hE,testP,testQ,pos⟩
  rw [normalized] at bound
  exact (not_lt_of_ge bound) room

set_option maxHeartbeats 850000 in
/-- Preserve all distinct pairs of a selected 21-cell family while
retaining the ambient event on the same conditional edge draw. -/
theorem thin_selected_cells (B : I → Finset V) (blocks A : Finset I)
    (design : PairDesign B blocks) (sub : A ⊆ blocks)
    (R : SimpleGraph V) (red : R ≤ blockGraph B A)
    (S : Finset (Finset V)) (b C : ℕ) (count : S.card = 21)
    (b0 : 0 < b) (cells : ∀ X ∈ S, X.card = b)
    (C2 : 2 ≤ C) (blockSize : ∀ i ∈ A, (B i).card ≤ C)
    {p q ε γ θ : ℝ} (p0 : 0 < p) (q0 : 0 < q) (q1 : q ≤ 1)
    (active : ∀ i ∈ blocks, p = activeProb (blockEdges B i) q)
    (eps : 0 < ε) (eps1 : ε ≤ 1) (gap : 2*ε ≤ γ)
    (regular : ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y →
      SparsePairs.Regular R ε p X Y ∧ γ*p ≤ SparsePairs.density R X Y)
    (threshold : 6*(C.choose 2:ℝ)*(Fintype.card V:ℝ)*(Real.log 4+1) ≤ ε^4*p*q*(b:ℝ)*b)
    (ambientBad : Finset (Sym2 V) → Prop)
    (ambient : conditionalBad B blocks A q ambientBad ≤ θ)
    (room : θ+441*(2*Real.exp (-(Fintype.card V:ℝ))) < 1) :
    ∃ E ⊆ (⊤ : SimpleGraph V).edgeFinset,
      0 < conditionalOutcome B blocks A E q ∧ ¬ambientBad E ∧
      ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y →
        let G := R ⊓ fromEdgeSet (E : Set (Sym2 V))
        SparsePairs.Regular G (4*ε) q X Y ∧ (γ/2)*q ≤ SparsePairs.density G X Y := by
  let tests := (S ×ˢ S).filter fun z => z.1 ≠ z.2
  let transferBad (E : Finset (Sym2 V)) :=
    ∃ j ∈ tests, let G := R ⊓ fromEdgeSet (E : Set (Sym2 V))
      ¬ (SparsePairs.Regular G (4*ε) q j.1 j.2 ∧
        (γ/2)*q ≤ SparsePairs.density G j.1 j.2)
  have inputs (j : Finset V × Finset V) (hj : j ∈ tests) :
      SparsePairs.Regular R ε p j.1 j.2 ∧ γ*p ≤ SparsePairs.density R j.1 j.2 ∧
      0 < j.1.card ∧ 0 < j.2.card ∧
      6*(C.choose 2:ℝ)*(Fintype.card V:ℝ)*(Real.log 4+1) ≤ ε^4*p*q*(j.1.card:ℝ)*j.2.card := by
    obtain ⟨pair,ne⟩ := Finset.mem_filter.mp hj
    obtain ⟨left,right⟩ := Finset.mem_product.mp pair
    obtain ⟨reg,dense⟩ := regular j.1 left j.2 right ne
    exact ⟨reg,dense,(cells _ left).symm ▸ b0,(cells _ right).symm ▸ b0,
      by rw [cells _ left,cells _ right]; exact threshold⟩
  have number : tests.card ≤ 441 := by
    calc
      _ ≤ (S ×ˢ S).card := Finset.card_filter_le _ _
      _ = 441 := by norm_num [Finset.card_product,count]
  have transfer : conditionalBad B blocks A q transferBad ≤
      (tests.card:ℝ)*(2*Real.exp (-(Fintype.card V:ℝ))) :=
    SteinerRegularityTransfer.finite_family B blocks A design sub R red tests Prod.fst Prod.snd
      C2 blockSize p0 q0 q1 (fun i hi => (active i (sub hi)).symm) eps eps1 gap inputs
  have cap := transfer.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast number : (tests.card:ℝ) ≤ 441) (by positivity))
  obtain ⟨E,eU,noAmbient,noTransfer,pos⟩ := conditional_exists B blocks A design sub p0 q0.le q1
    active ambientBad transferBad ((add_le_add ambient cap).trans_lt room)
  refine ⟨E,eU,pos,noAmbient,?_⟩
  intro X hx Y hy ne
  by_contra fail
  exact noTransfer ⟨(X,Y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,ne⟩,fail⟩

end SteinerBaseCellThinning

