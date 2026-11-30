import notes.Erdos559.SteinerDegreeConcentration
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Almost-spanning matching classes in a sampled block design

This module formalizes the deterministic extraction in Draganić and Petrova,
*Size-Ramsey numbers of graphs with maximum degree three*, Lemma 5.13
(https://arxiv.org/abs/2207.05048). The input is a colouring of the selected
blocks such that each colour class is a matching. The hypergraph colouring
theorem (Theorem 3.15 of the paper) is an assumption at this step.

If each vertex belongs to at least `(1-γ)t` selected blocks and there are at
most `(1+γ)t` classes, `extract` finds between `(1-η)t` and `(1+η)t` classes
covering at least `(1-η)n` vertices each, for `0 < η ≤ 1/2` and `2γ ≤ η²`.
The choice `γ = η³` satisfies this condition. The final estimate bounds the
blocks left out of the extracted classes when the total block count is bounded.
-/

open Finset SteinerDegreeConcentration
open scoped Classical BigOperators

namespace SteinerMatchingExtraction

variable {I J V : Type*}

noncomputable def classBlocks (selected : Finset I) (colour : I → J) (j : J) : Finset I :=
  selected.filter fun i => colour i = j

noncomputable def covered (B : I → Finset V) (selected : Finset I) (colour : I → J) (j : J) :
    Finset V :=
  (classBlocks selected colour j).biUnion B

noncomputable def spanningClasses [Fintype V] (B : I → Finset V) (selected : Finset I)
    (colour : I → J) (labels : Finset J) (η : ℝ) : Finset J :=
  labels.filter fun j => (1-η)*(Fintype.card V : ℝ) ≤ (covered B selected colour j).card

/-- In a matching class a vertex occurs in at most one selected block.
Thus its incident blocks and the classes covering it have the same cardinality. -/
theorem vertex_coverage (B : I → Finset V) (selected : Finset I) (colour : I → J)
    (labels : Finset J) (assigned : ∀ i ∈ selected, colour i ∈ labels)
    (matching : ∀ j ∈ labels, ((classBlocks selected colour j : Finset I) : Set I).PairwiseDisjoint B)
    (v : V) :
    (through B selected v).card = (labels.filter fun j => v ∈ covered B selected colour j).card := by
  let links := through B selected v
  have inj : Set.InjOn colour (links : Set I) := by
    intro i hi k hk same
    obtain ⟨imem,iv⟩ := Finset.mem_filter.mp hi
    obtain ⟨kmem,kv⟩ := Finset.mem_filter.mp hk
    by_contra ne
    have dis := matching (colour i) (assigned i imem)
      (show i ∈ classBlocks selected colour (colour i) from Finset.mem_filter.mpr ⟨imem,rfl⟩)
      (show k ∈ classBlocks selected colour (colour i) from Finset.mem_filter.mpr ⟨kmem,same.symm⟩) ne
    exact Finset.disjoint_left.mp dis iv kv
  have eqn : links.image colour = labels.filter (fun j => v ∈ covered B selected colour j) := by
    ext j
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨imem,iv⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨assigned i imem, Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_filter.mpr ⟨imem,rfl⟩,iv⟩⟩
    · intro h
      obtain ⟨_,hv⟩ := Finset.mem_filter.mp h
      obtain ⟨i,hi,iv⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨imem,ci⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨imem,iv⟩,ci⟩
  rw [←eqn, Finset.card_image_of_injOn inj]

theorem coverage_sum [Fintype V] (B : I → Finset V) (selected : Finset I)
    (colour : I → J) (labels : Finset J)
    (assigned : ∀ i ∈ selected, colour i ∈ labels)
    (matching : ∀ j ∈ labels, ((classBlocks selected colour j : Finset I) : Set I).PairwiseDisjoint B) :
    (∑ v : V, ((through B selected v).card : ℝ)) =
      ∑ j ∈ labels, ((covered B selected colour j).card : ℝ) := by
  simp_rw [vertex_coverage B selected colour labels assigned matching]
  calc
    _ = ∑ v : V, ∑ j ∈ labels, if v ∈ covered B selected colour j then (1:ℝ) else 0 := by
      simp only [Finset.sum_boole]
    _ = ∑ j ∈ labels, ∑ v : V, if v ∈ covered B selected colour j then (1:ℝ) else 0 := Finset.sum_comm
    _ = _ := by simp

theorem eta_cube {η : ℝ} (half : η ≤ 1/2) : 2*η^3 ≤ η^2 := by
  nlinarith only [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr half)]

/-- Extract the actual matching classes satisfying the required coverage.
A nonempty ground set prevents all degree conditions from being vacuous. -/
theorem extract [Fintype V] [Nonempty V] (B : I → Finset V) (selected : Finset I)
    (colour : I → J) (labels : Finset J) (assigned : ∀ i ∈ selected, colour i ∈ labels)
    (matching : ∀ j ∈ labels, ((classBlocks selected colour j : Finset I) : Set I).PairwiseDisjoint B)
    {t γ η : ℝ} (ht : 0 ≤ t) (hγ : 0 ≤ γ) (hη : 0 < η) (half : η ≤ 1/2) (small : 2*γ ≤ η^2)
    (degree : ∀ v : V, (1-γ)*t ≤ (through B selected v).card)
    (zbound : (labels.card : ℝ) ≤ (1+γ)*t) :
    let good := spanningClasses B selected colour labels η
    (1-η)*t ≤ (good.card : ℝ) ∧ (good.card : ℝ) ≤ (1+η)*t ∧
      ∀ j ∈ good, (1-η)*(Fintype.card V : ℝ) ≤ (covered B selected colour j).card := by
  let n : ℝ := Fintype.card V
  let good := spanningClasses B selected colour labels η
  change _ ≤ (good.card : ℝ) ∧ _ ∧ _
  have npos : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have eta1 : 0 ≤ 1-η := by linarith
  have sub : good ⊆ labels := Finset.filter_subset ..
  have incidence : n*((1-γ)*t) ≤ ∑ j ∈ labels, ((covered B selected colour j).card : ℝ) := calc
    _ = ∑ _v : V, (1-γ)*t := by simp [n]
    _ ≤ ∑ v : V, ((through B selected v).card : ℝ) := Finset.sum_le_sum fun v _ => degree v
    _ = _ := coverage_sum B selected colour labels assigned matching
  have each (j) (hj : j ∈ labels) : ((covered B selected colour j).card : ℝ) ≤
      (if j ∈ good then η*n else 0) + (1-η)*n := by
    by_cases hg : j ∈ good
    · rw [if_pos hg]
      have hn : ((covered B selected colour j).card : ℝ) ≤ n := by
        dsimp [n]; exact_mod_cast Finset.card_le_univ (covered B selected colour j)
      linarith
    · rw [if_neg hg, zero_add]
      exact le_of_not_ge fun h => hg (Finset.mem_filter.mpr ⟨hj,h⟩)
  have bonus : (∑ j ∈ labels, if j ∈ good then η*n else 0) = good.card*(η*n) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub]
    simp
  have sumUpper : (∑ j ∈ labels, ((covered B selected colour j).card : ℝ)) ≤
      good.card*(η*n)+labels.card*((1-η)*n) := calc
    _ ≤ _ := Finset.sum_le_sum each
    _ = _ := by rw [Finset.sum_add_distrib,bonus]; simp
  have row : (1-γ)*t ≤ η*good.card + (1-η)*((1+γ)*t) := by
    apply le_of_mul_le_mul_right _ npos
    have zb := mul_le_mul_of_nonneg_right zbound (mul_nonneg eta1 npos.le)
    linarith only [incidence,sumUpper,zb]
  have ge : (1-η)*t ≤ good.card := by
    apply le_of_mul_le_mul_left _ hη
    nlinarith only [row, mul_nonneg ht (sub_nonneg.mpr small), mul_nonneg (mul_nonneg ht hγ) hη.le]
  have gle : γ ≤ η := by nlinarith only [small, hγ, mul_nonneg hη.le eta1]
  refine ⟨ge, ?_, fun j hj => (Finset.mem_filter.mp hj).2⟩
  calc
    (good.card : ℝ) ≤ labels.card := by exact_mod_cast Finset.card_le_card sub
    _ ≤ (1+γ)*t := zbound
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ht

/-- Blocks in omitted classes, with the normalization used in the edge-budget
estimate: if `C * #selected ≤ (1+η)tn`, then `C * #omitted ≤ 3ηtn`. -/
theorem omitted_budget [Fintype V] (B : I → Finset V) (selected : Finset I) (colour : I → J)
    (labels good : Finset J) (active : good ⊆ labels)
    (matching : ∀ j ∈ labels, ((classBlocks selected colour j : Finset I) : Set I).PairwiseDisjoint B)
    (C : ℕ) (uniform : ∀ i ∈ selected, (B i).card = C)
    {t η : ℝ} (ht : 0 ≤ t) (hη1 : η ≤ 1)
    (many : (1-η)*t ≤ good.card)
    (large : ∀ j ∈ good, (1-η)*(Fintype.card V:ℝ) ≤ (covered B selected colour j).card)
    (total : (selected.card:ℝ)*C ≤ (1+η)*t*Fintype.card V) :
    ((selected.filter fun i => colour i ∉ good).card:ℝ)*C ≤ 3*η*t*Fintype.card V := by
  let n : ℝ := Fintype.card V
  have perClass (j) (hj : j ∈ good) :
      (covered B selected colour j).card = (classBlocks selected colour j).card*C := by
    unfold covered
    rw [Finset.card_biUnion (matching _ (active hj))]
    exact Finset.sum_const_nat fun i hi => uniform i (Finset.mem_filter.mp hi).1
  have retained : ∑ j ∈ good, (covered B selected colour j).card =
      (selected.filter (fun i => colour i ∈ good)).card*C := calc
    _ = ∑ j ∈ good, (classBlocks selected colour j).card*C := Finset.sum_congr rfl perClass
    _ = _ := by
      rw [← Finset.sum_mul]
      exact congrArg (· * C) (Finset.sum_card_fiberwise_eq_card_filter selected good colour)
  have lower : ((1-η)*t)*((1-η)*n) ≤ ((selected.filter (fun i => colour i ∈ good)).card:ℝ)*C := calc
    _ ≤ good.card*((1-η)*n) := mul_le_mul_of_nonneg_right many (mul_nonneg (sub_nonneg.mpr hη1) (Nat.cast_nonneg _))
    _ = ∑ _j ∈ good,(1-η)*n := by simp
    _ ≤ ∑ j ∈ good, ((covered B selected colour j).card:ℝ) := Finset.sum_le_sum large
    _ = _ := by exact_mod_cast retained
  have partition : ((selected.filter (fun i => colour i ∈ good)).card:ℝ) +
      (selected.filter (fun i => colour i ∉ good)).card = selected.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := selected) (fun i => colour i ∈ good)
  change _ ≤ 3*η*t*n
  have tn : 0 ≤ t*n := mul_nonneg ht (Nat.cast_nonneg _)
  nlinarith only [lower,total,congrArg (· * (C:ℝ)) partition, mul_nonneg (sq_nonneg η) tn]

end SteinerMatchingExtraction