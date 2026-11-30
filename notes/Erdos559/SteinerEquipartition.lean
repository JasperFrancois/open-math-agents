import notes.Erdos559.SteinerUpperUniform
import Mathlib.Order.Partition.Equipartition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Spread of trimmed Steiner blocks in an equipartition

Draganić and Petrova, *Size-Ramsey numbers of graphs with maximum degree three*,
Lemma 5.8, show that trimmed blocks of a Steiner pair design meet most parts of an
equipartition in many vertices. See https://arxiv.org/abs/2207.05048.

The theorem `SteinerEquipartition.lemma58` gives sufficient finite conditions.
Write `n` for the number of vertices and `t` for the number of parts. Assume
`2 ≤ C ≤ n`, `0 < β < 1`, `0 ≤ ρ ≤ β/16`, and `16t ≤ β²C`. If each block
has `C` vertices and keeps `(1 − ρ)C` of them, at least a `1 − β` fraction
of the blocks meet at least `(1 − β)t` parts in at least `C/(200t)` retained
vertices each. `equipartition_spread` also allows different blocks to lose
different numbers of vertices, up to `ρC` per block.

The proof uses the pair-design cut identity from `SteinerUpperUniform` to
compute the variance of the intersection of a block with a fixed part.
It then counts the exceptional intersections before and after trimming.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerVariance

open SteinerCut

variable {I V : Type*} [Fintype V]

noncomputable def hits (B : I → Finset V) (W : Finset V) (i : I) : ℝ :=
  ((W ∩ B i).card : ℝ)

theorem complement_hits (B : I → Finset V) (W : Finset V) (i : I) :
    hits B Wᶜ i = ((B i).card : ℝ) - hits B W i := by
  have d : Disjoint (W ∩ B i) (Wᶜ ∩ B i) :=
    disjoint_compl_right.mono Finset.inter_subset_left Finset.inter_subset_left
  have eqn : (W ∩ B i) ∪ (Wᶜ ∩ B i) = B i := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  have h : (W ∩ B i).card + (Wᶜ ∩ B i).card = (B i).card := by
    rw [← Finset.card_union_of_disjoint d, eqn]
  have hr : hits B W i + hits B Wᶜ i = ((B i).card : ℝ) := by unfold hits; exact_mod_cast h
  linarith

theorem cross_moment (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    {C : ℕ} (uniform : ∀ i ∈ s, (B i).card = C) (W : Finset V) :
    ∑ i ∈ s, hits B W i * ((C:ℝ) - hits B W i) =
      (W.card:ℝ)*((Fintype.card V:ℝ)-W.card) := by
  have cut : ∑ i ∈ s, hits B W i * hits B Wᶜ i = (W.card:ℝ)*(Wᶜ.card:ℝ) := by
    have count := congrArg (fun a : ℕ => (a:ℝ))
      (total_weight B s design W Wᶜ disjoint_compl_right)
    simpa only [hits, weight, Nat.cast_sum, Nat.cast_mul] using count
  have whole : (W.card:ℝ) + Wᶜ.card = Fintype.card V := by exact_mod_cast W.card_add_card_compl
  calc
    _ = ∑ i ∈ s, hits B W i * hits B Wᶜ i := Finset.sum_congr rfl fun i hi => by
      rw [complement_hits, uniform i hi]
    _ = _ := by rw [cut]; congr 1; linarith

omit [Fintype V] in
theorem singleton_hits (B : I → Finset V) (v : V) (i : I) :
    hits B {v} i = if v ∈ B i then 1 else 0 := by
  by_cases h : v ∈ B i
  · simp [hits, Finset.singleton_inter_of_mem h, h]
  · simp [hits, Finset.singleton_inter_of_notMem h, h]

theorem singleton_balance (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    {C : ℕ} (uniform : ∀ i ∈ s, (B i).card = C) (v : V) :
    (∑ i ∈ s, hits B {v} i)*((C:ℝ)-1) = (Fintype.card V:ℝ)-1 := calc
  _ = ∑ i ∈ s, hits B {v} i*((C:ℝ)-hits B {v} i) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : v ∈ B i <;> simp [singleton_hits,h]
  _ = _ := by simpa only [Finset.card_singleton,Nat.cast_one,one_mul] using
      (cross_moment B s design uniform {v})

theorem incidence_balance (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    {C : ℕ} (uniform : ∀ i ∈ s, (B i).card = C) (W : Finset V) :
    (∑ i ∈ s, hits B W i)*((C:ℝ)-1) = (W.card:ℝ)*((Fintype.card V:ℝ)-1) := by
  have byPoint : ∑ i ∈ s, hits B W i = ∑ v ∈ W, ∑ i ∈ s, hits B {v} i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [singleton_hits]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, hits]
  rw [byPoint, Finset.sum_mul]
  simp_rw [singleton_balance B s design uniform]
  simp
  ring

theorem second_moment (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    {C : ℕ} (uniform : ∀ i ∈ s, (B i).card = C) (W : Finset V) :
    ∑ i ∈ s, (hits B W i)^2 = (∑ i ∈ s, hits B W i) + W.card*((W.card:ℝ)-1) := by
  have h := cross_moment B s design uniform W
  have first := incidence_balance B s design uniform W
  have expand : (∑ i ∈ s, hits B W i*((C:ℝ)-hits B W i)) =
      (C:ℝ)*(∑ i ∈ s, hits B W i) - ∑ i ∈ s, (hits B W i)^2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith only [h, first, expand]

/-- The first moment and a centered second-moment bound for intersection with a vertex set. -/
theorem first_and_variance (B : I → Finset V) (s : Finset I) (design : PairDesign B s)
    {C : ℕ} (hC : 2 ≤ C) (hn : C ≤ Fintype.card V)
    (uniform : ∀ i ∈ s, (B i).card = C) (W : Finset V) :
    let μ := (C:ℝ)*W.card/Fintype.card V
    (∑ i ∈ s, hits B W i) = s.card*μ ∧
      (∑ i ∈ s, (hits B W i-μ)^2) ≤ s.card*μ := by
  let n : ℝ := Fintype.card V
  let b : ℝ := s.card
  let w : ℝ := W.card
  let c : ℝ := C
  let S : ℝ := ∑ i ∈ s, hits B W i
  let μ := c*w/n
  change S = b*μ ∧ (∑ i ∈ s, (hits B W i-μ)^2) ≤ b*μ
  have hcn : c ≤ n := by dsimp [c,n]; exact_mod_cast hn
  have hc2 : (2:ℝ) ≤ c := by dsimp [c]; exact_mod_cast hC
  have hn0 : 0 < n := by linarith
  have hc1 : 0 < c-1 := by linarith
  have balance : S*(c-1) = w*(n-1) := incidence_balance B s design uniform W
  have sum_all : (∑ i ∈ s, hits B Finset.univ i) = b*c := calc
    _ = ∑ _ ∈ s, c := Finset.sum_congr rfl fun i hi => by simp [hits,uniform i hi,c]
    _ = _ := by simp [b]
  have total : b*c*(c-1) = n*(n-1) := by
    have h := incidence_balance B s design uniform Finset.univ
    rw [sum_all, Finset.card_univ] at h
    exact h
  have rel : S*n = b*c*w := by
    apply mul_right_cancel₀ hc1.ne'
    linear_combination n*balance - w*total
  have mean : S = b*μ := by
    dsimp only [μ]
    field_simp [hn0.ne']
    linarith only [rel]
  refine ⟨mean, ?_⟩
  have factor : n^2 ≤ b*c^2 := by
    apply (le_of_mul_le_mul_right _ hc1)
    calc
      n^2*(c-1) ≤ n*(n-1)*c := by nlinarith only [mul_nonneg hn0.le (sub_nonneg.mpr hcn)]
      _ = b*c^2*(c-1) := by rw [←total]; ring
  have bounded : w^2 ≤ b*μ^2 := calc
    _ = n^2*(w/n)^2 := by field_simp [hn0.ne']
    _ ≤ (b*c^2)*(w/n)^2 := mul_le_mul_of_nonneg_right factor (sq_nonneg _)
    _ = _ := by dsimp [μ]; ring
  have second : (∑ i ∈ s, (hits B W i)^2) = S+w*(w-1) := second_moment B s design uniform W
  have expand : (∑ i ∈ s, (hits B W i-μ)^2) =
      (∑ i ∈ s, (hits B W i)^2) - 2*μ*S + b*μ^2 := calc
    _ = ∑ i ∈ s, ((hits B W i)^2 - (2*μ)*hits B W i + μ^2) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, b, S]
  rw [expand, second, mean]
  have hw : 0 ≤ w := Nat.cast_nonneg _
  nlinarith only [bounded, hw]

end SteinerVariance


/-!
# Counting cells spoiled by trimming a block

A deterministic counting step for the clique blocks in Draganić and Petrova,
*Size-Ramsey numbers of graphs with maximum degree three*, Lemma 5.8
(https://arxiv.org/abs/2207.05048). Trimming removes vertices from `B` to obtain
`B₀`. Among `t` pairwise disjoint cells, a cell that drops from cardinality at
least `C/(4t)` to less than `C/(200t)` uses at least `C/(8t)` removed vertices.
-/

open scoped BigOperators

namespace DesignTrimming
variable {I V : Type*} [DecidableEq V]

noncomputable def spoiledCells (J : Finset I) (W : I → Finset V)
    (B B₀ : Finset V) (C : ℝ) : Finset I := by
  classical
  exact J.filter fun j =>
    C/(4*(J.card:ℝ)) ≤ ((B ∩ W j).card:ℝ) ∧
    ((B₀ ∩ W j).card:ℝ) < C/(200*(J.card:ℝ))

theorem deleted_in_cell (B B₀ W : Finset V) (sub : B₀ ⊆ B) :
    ((B \ B₀) ∩ W).card + (B₀ ∩ W).card = (B ∩ W).card := by
  have diff : (B \ B₀) ∩ W = (B ∩ W) \ (B₀ ∩ W) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [diff]
  exact Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter_right sub)

/-- Disjoint cells cannot charge the same deleted vertex twice. -/
theorem deleted_sum_le (J : Finset I) (W : I → Finset V) (D : Finset V)
    (cells : (J : Set I).PairwiseDisjoint W) :
    ∑ j ∈ J, (D ∩ W j).card ≤ D.card := by
  classical
  have disj : (J : Set I).PairwiseDisjoint (fun j => D ∩ W j) := by
    intro i hi j hj hij
    exact (cells hi hj hij).mono (Finset.inter_subset_right) (Finset.inter_subset_right)
  rw [←Finset.card_biUnion disj]
  exact Finset.card_le_card (fun x hx => by
    obtain ⟨j, _, h⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp h).1)

theorem spoiled_cell_cost (J : Finset I) (W : I → Finset V) (B B₀ : Finset V)
    {C : ℝ} (hC : 0 < C) (ht : 0 < J.card) (sub : B₀ ⊆ B)
    {j : I} (hj : j ∈ spoiledCells J W B B₀ C) :
    C ≤ (8*(J.card:ℝ))*(((B \ B₀) ∩ W j).card:ℝ) := by
  classical
  obtain ⟨_,big,small⟩ := Finset.mem_filter.mp hj
  have tpos : (0 : ℝ) < J.card := by exact_mod_cast ht
  have big' := (div_le_iff₀ (by positivity : 0 < 4*(J.card:ℝ))).mp big
  have small' := (lt_div_iff₀ (by positivity : 0 < 200*(J.card:ℝ))).mp small
  have partition : (((B \ B₀) ∩ W j).card:ℝ) + (B₀ ∩ W j).card = (B ∩ W j).card := by
    exact_mod_cast deleted_in_cell B B₀ (W j) sub
  have scaled := congrArg (fun v : ℝ => v * (J.card:ℝ)) partition
  nlinarith only [scaled, big', small', hC]

theorem spoiled_count_raw (J : Finset I) (W : I → Finset V) (B B₀ : Finset V)
    {C ρ : ℝ} (hC : 0 < C) (ht : 0 < J.card) (sub : B₀ ⊆ B)
    (cells : (J : Set I).PairwiseDisjoint W) (budget : ((B \ B₀).card:ℝ) ≤ ρ*C) :
    ((spoiledCells J W B B₀ C).card:ℝ) ≤ 8*ρ*J.card := by
  classical
  let bad := spoiledCells J W B B₀ C
  have inJ : bad ⊆ J := Finset.filter_subset ..
  have dis : (bad : Set I).PairwiseDisjoint W := fun _ hi _ hj ne => cells (inJ hi) (inJ hj) ne
  have bound : (∑ j ∈ bad, (((B \ B₀) ∩ W j).card:ℝ)) ≤ ((B \ B₀).card:ℝ) := by
    exact_mod_cast deleted_sum_le bad W (B \ B₀) dis
  apply le_of_mul_le_mul_right _ hC
  calc
    (bad.card:ℝ)*C = ∑ _j ∈ bad, C := by simp
    _ ≤ ∑ j ∈ bad, (8*(J.card:ℝ))*(((B \ B₀) ∩ W j).card:ℝ) :=
      Finset.sum_le_sum (fun _ hj => spoiled_cell_cost J W B B₀ hC ht sub hj)
    _ = (8*(J.card:ℝ)) * ∑ j ∈ bad, (((B \ B₀) ∩ W j).card:ℝ) := (Finset.mul_sum ..).symm
    _ ≤ (8*(J.card:ℝ)) * (ρ*C) := mul_le_mul_of_nonneg_left (bound.trans budget) (by positivity)
    _ = _ := by ring

/-- Removing at most `ρ*C` vertices spoils at most `(β/2)*t` cells when `ρ ≤ β/16`. -/
theorem spoiled_count_le (J : Finset I) (W : I → Finset V) (B B₀ : Finset V)
    {C ρ β : ℝ} (hC : 0 < C) (ht : 0 < J.card) (sub : B₀ ⊆ B)
    (cells : (J : Set I).PairwiseDisjoint W) (budget : ((B \ B₀).card:ℝ) ≤ ρ*C)
    (small : ρ ≤ β/16) : ((spoiledCells J W B B₀ C).card:ℝ) ≤ (β/2)*J.card := by
  exact (spoiled_count_raw J W B B₀ hC ht sub cells budget).trans
    (mul_le_mul_of_nonneg_right (by linarith : 8*ρ ≤ β/2) (Nat.cast_nonneg _))

end DesignTrimming

open Finset
open scoped Classical
namespace DesignLightCount

theorem few_light {I : Type*} (s : Finset I) (a : I → ℝ) {mu C t : ℝ}
    (hC : 0 < C) (ht : 0 < t) (hmean : C ≤ 2*t*mu)
    (var : (∑ i ∈ s, (a i-mu)^2) ≤ (s.card:ℝ)*mu) :
    ((s.filter fun i => a i < C/(4*t)).card:ℝ)*C ≤ 8*(s.card:ℝ)*t := by
  let T := s.filter fun i => a i < C/(4*t)
  have hm : 0 < mu := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*t by positivity) h
    linarith
  have small (i) (hi : i ∈ T) : (mu/2)^2 ≤ (a i-mu)^2 := by
    have h := (lt_div_iff₀ (show 0 < 4*t by positivity)).mp (Finset.mem_filter.mp hi).2
    have hh : a i < mu/2 := by
      apply lt_of_mul_lt_mul_right (a := 4*t)
      · nlinarith only [h,hmean]
      · positivity
    calc
      _ ≤ (mu-a i)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  have scaled : (T.card:ℝ)*(mu/2)^2 ≤ (s.card:ℝ)*mu := calc
    _ = ∑ _i ∈ T, (mu/2)^2 := by simp
    _ ≤ ∑ i ∈ T, (a i-mu)^2 := Finset.sum_le_sum small
    _ ≤ ∑ i ∈ s, (a i-mu)^2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset ..) fun _ _ _ => sq_nonneg _
    _ ≤ _ := var
  have coeff : (T.card:ℝ)*mu ≤ 4*(s.card:ℝ) := by
    apply le_of_mul_le_mul_right _ hm
    nlinarith only [scaled]
  calc
    (T.card:ℝ)*C ≤ (T.card:ℝ)*(2*t*mu) := mul_le_mul_of_nonneg_left hmean (by positivity)
    _ = (2*t)*((T.card:ℝ)*mu) := by ring
    _ ≤ (2*t)*(4*(s.card:ℝ)) := mul_le_mul_of_nonneg_left coeff (by positivity)
    _ = _ := by ring

theorem transpose_count {I J : Type*} (s : Finset I) (t : Finset J) (bad : I → J → Prop) :
    (∑ i ∈ s, ((t.filter (bad i)).card:ℝ)) =
    ∑ j ∈ t, ((s.filter fun i => bad i j).card:ℝ) := by
  classical
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]

theorem few_bad_rows {I J : Type*} (blocks : Finset I) (cells : Finset J)
    (old new : I → J → Prop) {C β : ℝ} (hC : 0 < C) (hβ : 0 < β)
    (ht : 0 < cells.card) (largeC : 16*(cells.card:ℝ) ≤ β^2*C)
    (columns : ∀ j ∈ cells, ((blocks.filter fun i => old i j).card:ℝ)*C ≤
      8*(blocks.card:ℝ)*cells.card)
    (trim : ∀ i ∈ blocks, ((cells.filter (new i)).card:ℝ) ≤
      ((cells.filter (old i)).card:ℝ)+β*cells.card/2) :
    ((blocks.filter fun i => β*cells.card < ((cells.filter (new i)).card:ℝ)).card:ℝ)
      ≤ β*blocks.card := by
  classical
  let T := blocks.filter fun i => β*cells.card < ((cells.filter (new i)).card:ℝ)
  have ht' : (0:ℝ) < cells.card := by exact_mod_cast ht
  have left : (T.card:ℝ)*(β*cells.card/2) ≤ ∑ i ∈ blocks, ((cells.filter (old i)).card:ℝ) := calc
    _ = ∑ _i ∈ T, β*cells.card/2 := by simp
    _ ≤ ∑ i ∈ T, ((cells.filter (old i)).card:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hs,hnew⟩ := Finset.mem_filter.mp hi
      linarith [trim i hs]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => by positivity
  have total : (T.card:ℝ)*(β*cells.card/2)*C ≤ (cells.card:ℝ)*(8*(blocks.card:ℝ)*cells.card) := calc
    _ ≤ (∑ i ∈ blocks, ((cells.filter (old i)).card:ℝ))*C := mul_le_mul_of_nonneg_right left hC.le
    _ = ∑ j ∈ cells, ((blocks.filter fun i => old i j).card:ℝ)*C := by
      rw [transpose_count, Finset.sum_mul]
    _ ≤ ∑ _j ∈ cells, 8*(blocks.card:ℝ)*cells.card := Finset.sum_le_sum columns
    _ = _ := by simp
  apply le_of_mul_le_mul_right _ (show 0 < β*(cells.card:ℝ)*C by positivity)
  nlinarith only [total, mul_nonneg (show 0 ≤ (blocks.card:ℝ)*(cells.card:ℝ) by positivity)
    (sub_nonneg.mpr largeC)]
end DesignLightCount

namespace SteinerEquipartition
open Finset SteinerCut
open scoped Classical

/-- A disjoint family of sufficiently large cells retains the stated spread after trimming. -/
theorem spread {I V J : Type*} [Fintype V]
    (B B₀ : I → Finset V) (blocks : Finset I) (design : PairDesign B blocks)
    (cells : Finset J) (W : J → Finset V) (disj : (cells : Set J).PairwiseDisjoint W)
    {C : ℕ} (hC : 2 ≤ C) (hn : C ≤ Fintype.card V) (uniform : ∀ i ∈ blocks, (B i).card = C)
    (ht : 0 < cells.card) (balanced : ∀ j ∈ cells, (Fintype.card V:ℝ) ≤ 2*cells.card*(W j).card)
    {β ρ : ℝ} (hβ : 0 < β) (parameters : 16*(cells.card:ℝ) ≤ β^2*C)
    (smallρ : ρ ≤ β/16) (sub : ∀ i ∈ blocks, B₀ i ⊆ B i)
    (deleted : ∀ i ∈ blocks, (((B i) \ (B₀ i)).card:ℝ) ≤ ρ*C) :
    ∃ good ⊆ blocks, (1-β)*(blocks.card:ℝ) ≤ good.card ∧
      ∀ i ∈ good, (1-β)*(cells.card:ℝ) ≤
        ((cells.filter fun j => (C:ℝ)/(200*(cells.card:ℝ)) ≤ ((B₀ i ∩ W j).card:ℝ)).card:ℝ) := by
  classical
  let t : ℝ := cells.card
  let n : ℝ := Fintype.card V
  have cp : 0 < (C:ℝ) := by exact_mod_cast (by omega : 0<C)
  have tp : 0 < t := by dsimp [t]; exact_mod_cast ht
  have np : 0 < n := by dsimp [n]; exact_mod_cast (by omega : 0<Fintype.card V)
  let old := fun i j => ((B i ∩ W j).card:ℝ) < C/(4*t)
  let new := fun i j => ((B₀ i ∩ W j).card:ℝ) < C/(200*t)
  have columns (j) (hj : j ∈ cells) : ((blocks.filter fun i => old i j).card:ℝ)*C ≤
      8*(blocks.card:ℝ)*t := by
    let mu := (C:ℝ)*(W j).card/n
    have mean : (C:ℝ) ≤ 2*t*mu := by
      dsimp only [mu]
      rw [← mul_div_assoc, le_div_iff₀ np]
      have bal : n ≤ 2*t*(W j).card := balanced j hj
      nlinarith [mul_nonneg cp.le (sub_nonneg.mpr bal)]
    have variance := (SteinerVariance.first_and_variance B blocks design hC hn uniform (W j)).2
    apply DesignLightCount.few_light blocks (fun i => ((B i ∩ W j).card:ℝ)) cp tp mean
    simpa only [SteinerVariance.hits, Finset.inter_comm (W j)] using variance
  have each (i) (hi : i ∈ blocks) : ((cells.filter (new i)).card:ℝ) ≤
      ((cells.filter (old i)).card:ℝ)+β*t/2 := by
    let spoiled := DesignTrimming.spoiledCells cells W (B i) (B₀ i) C
    have incl : cells.filter (new i) ⊆ (cells.filter (old i)) ∪ spoiled := by
      intro j hj
      obtain ⟨mem, light⟩ := Finset.mem_filter.mp hj
      by_cases was : old i j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,was⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,le_of_not_gt was,light⟩)
    have counts := (Finset.card_le_card incl).trans (Finset.card_union_le ..)
    have realcounts : ((cells.filter (new i)).card:ℝ) ≤ ((cells.filter (old i)).card:ℝ)+spoiled.card :=
      by exact_mod_cast counts
    have hspoiled := DesignTrimming.spoiled_count_le cells W (B i) (B₀ i) cp ht
      (sub i hi) disj (deleted i hi) smallρ
    change (spoiled.card:ℝ) ≤ (β/2)*t at hspoiled
    linarith
  have badbound := DesignLightCount.few_bad_rows blocks cells old new cp hβ ht parameters columns each
  let ok := fun i => ((cells.filter (new i)).card:ℝ) ≤ β*t
  refine ⟨blocks.filter ok, Finset.filter_subset .., ?_, ?_⟩
  · have partition := Finset.card_filter_add_card_filter_not (s := blocks) ok
    have comp : ((blocks.filter fun i => ¬ok i).card:ℝ) ≤ β*blocks.card := by
      simpa only [ok, not_le] using badbound
    have realp : ((blocks.filter ok).card:ℝ) + (blocks.filter fun i => ¬ok i).card = blocks.card :=
      by exact_mod_cast partition
    linarith
  · intro i hi
    have light := (Finset.mem_filter.mp hi).2
    change ((cells.filter (new i)).card:ℝ) ≤ β*t at light
    have partition := Finset.card_filter_add_card_filter_not (s := cells) (new i)
    have realp : ((cells.filter (new i)).card:ℝ) + (cells.filter fun j => ¬new i j).card = cells.card :=
      by exact_mod_cast partition
    simp only [new, not_lt] at realp
    change (1-β)*t ≤ _
    change _ + _ = t at realp
    linarith

/-- Every part of an equipartition of the full vertex set contains at least `n/(2t)`
vertices, in the multiplicative form used by `spread`. -/
theorem balanced_card {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (equip : P.IsEquipartition)
    {A : Finset V} (member : A ∈ P.parts) :
    Fintype.card V ≤ 2 * P.parts.card * A.card := by
  let n := Fintype.card V
  let t := P.parts.card
  have ht : 0 < t := Finset.card_pos.mpr ⟨A, member⟩
  have size : t ≤ n := by simpa only [Finset.card_univ] using P.card_parts_le_card
  have floor : n / t ≤ A.card := by
    simpa only [Finset.card_univ] using equip.average_le_card_part member
  have one : 1 ≤ A.card :=
    (show 1 ≤ n / t from (Nat.le_div_iff_mul_le ht).mpr (by simpa using size)).trans floor
  have remainder := Nat.mod_lt n ht
  calc
    n = t * (n / t) + n % t := (Nat.div_add_mod n t).symm
    _ ≤ t * A.card + t * A.card :=
      Nat.add_le_add (Nat.mul_le_mul_left t floor)
        (remainder.le.trans (by simpa using Nat.mul_le_mul_left t one))
    _ = _ := by change t * A.card + t * A.card = 2*t*A.card; ring

/-- Equipartition form with at most `ρC` deletions allowed in each block. -/
theorem equipartition_spread {I V : Type*} [Fintype V] [DecidableEq V]
    (B B₀ : I → Finset V) (blocks : Finset I) (design : PairDesign B blocks)
    (P : Finpartition (Finset.univ : Finset V)) (equip : P.IsEquipartition)
    {C : ℕ} (hC : 2 ≤ C) (hn : C ≤ Fintype.card V)
    (uniform : ∀ i ∈ blocks, (B i).card = C)
    {β ρ : ℝ} (hβ : 0 < β) (parameters : 16 * (P.parts.card : ℝ) ≤ β^2 * C)
    (smallρ : ρ ≤ β/16) (sub : ∀ i ∈ blocks, B₀ i ⊆ B i)
    (deleted : ∀ i ∈ blocks, (((B i) \ (B₀ i)).card : ℝ) ≤ ρ*C) :
    ∃ good ⊆ blocks, (1-β) * (blocks.card : ℝ) ≤ good.card ∧
      ∀ i ∈ good, (1-β) * (P.parts.card : ℝ) ≤
        ((P.parts.filter fun A => (C : ℝ) / (200 * (P.parts.card : ℝ)) ≤
          ((B₀ i ∩ A).card : ℝ)).card : ℝ) := by
  have hnpos : 0 < Fintype.card V := by omega
  have univ_ne : (Finset.univ : Finset V) ≠ ⊥ := by
    intro h
    have hzero : Fintype.card V = 0 := by
      simpa only [Finset.card_univ, Finset.bot_eq_empty, Finset.card_empty] using congrArg Finset.card h
    omega
  have ht := Finset.card_pos.mpr (P.parts_nonempty univ_ne)
  have core := spread B B₀ blocks design P.parts id P.supIndep.pairwiseDisjoint
    hC hn uniform ht (fun A hA => by exact_mod_cast balanced_card P equip hA)
    hβ parameters smallρ sub
  have cohere : (fun x y : V => Classical.propDecidable (x = y)) = ‹DecidableEq V› :=
    Subsingleton.elim _ _
  rw [cohere] at core
  exact core deleted

/-- Lemma 5.8 of Draganić–Petrova under the explicit sufficient bounds
`16t ≤ β²C` and `ρ ≤ β/16`, with exactly `(1 − ρ)C` vertices retained per block. -/
theorem lemma58 {I V : Type*} [Fintype V] [DecidableEq V]
    (B B₀ : I → Finset V) (blocks : Finset I) (design : PairDesign B blocks)
    (P : Finpartition (Finset.univ : Finset V)) (equip : P.IsEquipartition)
    {C : ℕ} (hC : 2 ≤ C) (hn : C ≤ Fintype.card V)
    (uniform : ∀ i ∈ blocks, (B i).card = C)
    {β ρ : ℝ} (hβ : 0 < β ∧ β < 1) (hρ : 0 ≤ ρ ∧ ρ ≤ β/16)
    (parameters : 16 * (P.parts.card : ℝ) ≤ β^2 * C)
    (sub : ∀ i ∈ blocks, B₀ i ⊆ B i)
    (retained : ∀ i ∈ blocks, ((B₀ i).card : ℝ) = (1-ρ)*C) :
    ∃ good ⊆ blocks, (1-β) * (blocks.card : ℝ) ≤ good.card ∧
      ∀ i ∈ good, (1-β) * (P.parts.card : ℝ) ≤
        ((P.parts.filter fun A => (C : ℝ) / (200 * (P.parts.card : ℝ)) ≤
          ((B₀ i ∩ A).card : ℝ)).card : ℝ) := by
  apply equipartition_spread B B₀ blocks design P equip hC hn uniform hβ.1 parameters hρ.2 sub
  intro i hi
  rw [Finset.card_sdiff_of_subset (sub i hi), Nat.cast_sub (Finset.card_le_card (sub i hi)),
    uniform i hi, retained i hi]
  nlinarith

end SteinerEquipartition