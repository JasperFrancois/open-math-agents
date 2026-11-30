import Mathlib.Order.Partition.Equipartition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incidence counts for a densifier

Claims 4 and 5 in the proof of Lemma 5.22 of Draganić and Petrova,
*Size-Ramsey numbers of graphs with maximum degree three*
(https://arxiv.org/abs/2207.05048). The counts concern only finite vertex
sets. No graph-density or probabilistic hypotheses occur.

`claim4` counts parts of an equal-size partition that meet a densifier class
in many vertices. `claim5` counts vertices in a fixed such part that belong to
a member having a large intersection with it. `frequency_cap` bounds the
number of disjoint classes that can be frequent on the same part.
-/

open Finset
open scoped BigOperators Classical

namespace SteinerDensifierIncidence

variable {V J : Type*}

noncomputable def frequent (J₀ : Finset J) (B : J → Finset V) (cell : Finset V) (level : ℝ) :
    Finset J :=
  J₀.filter fun j => level ≤ ((cell ∩ B j).card : ℝ)

noncomputable def richVertices (J₀ : Finset J) (B : J → Finset V) (cell : Finset V)
    (level : ℝ) : Finset V :=
  cell ∩ (frequent J₀ B cell level).biUnion B

theorem mem_richVertices (J₀ : Finset J) (B : J → Finset V) (cell : Finset V) (level : ℝ) (v : V) :
    v ∈ richVertices J₀ B cell level ↔ v ∈ cell ∧
      ∃ j ∈ J₀, level ≤ ((cell ∩ B j).card : ℝ) ∧ v ∈ B j := by
  simp only [richVertices,frequent,Finset.mem_inter,Finset.mem_biUnion,Finset.mem_filter]
  aesop

theorem sum_intersections (J₀ : Finset J) (B : J → Finset V) (cell : Finset V)
    (disj : (J₀ : Set J).PairwiseDisjoint B) :
    (∑ j ∈ J₀, ((cell ∩ B j).card : ℝ)) = ((cell ∩ J₀.biUnion B).card : ℝ) := by
  have sliced : (J₀ : Set J).PairwiseDisjoint (fun j => cell ∩ B j) :=
    fun i hi j hj ne => (disj hi hj ne).mono Finset.inter_subset_right Finset.inter_subset_right
  exact_mod_cast ((Finset.card_biUnion sliced).symm.trans (congrArg Finset.card (Finset.inter_biUnion ..).symm))

/-- The nonfrequent members contribute at most one threshold per member. -/
theorem light_loss (J₀ : Finset J) (B : J → Finset V) (cell : Finset V)
    (disj : (J₀ : Set J).PairwiseDisjoint B) {level : ℝ} (pos : 0 ≤ level) :
    ((cell ∩ J₀.biUnion B).card : ℝ) ≤
      (richVertices J₀ B cell level).card + J₀.card*level := by
  let G := frequent J₀ B cell level
  have sub : G ⊆ J₀ := Finset.filter_subset ..
  have gd : (G : Set J).PairwiseDisjoint B := fun i hi j hj ne => disj (sub hi) (sub hj) ne
  have cut : (∑ j ∈ J₀, if j ∈ G then ((cell ∩ B j).card : ℝ) else 0) =
      (richVertices J₀ B cell level).card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub]
    exact sum_intersections G B cell gd
  calc
    _ = ∑ j ∈ J₀, ((cell ∩ B j).card : ℝ) := (sum_intersections J₀ B cell disj).symm
    _ ≤ ∑ j ∈ J₀, ((if j ∈ G then ((cell ∩ B j).card : ℝ) else 0) + level) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases good : j ∈ G
      · simpa only [if_pos good] using le_add_of_nonneg_right pos
      · rw [if_neg good, zero_add]
        exact le_of_not_ge fun h => good (Finset.mem_filter.mpr ⟨hj,h⟩)
    _ = _ := by rw [Finset.sum_add_distrib,cut]; simp

/-- If the union covers a set of size at least `2βtm`, at least `βt` member
sets meet it in `βm` vertices, provided each member has size at most `m`. -/
theorem many_frequent (J₀ : Finset J) (B : J → Finset V) (Z : Finset V)
    (disj : (J₀ : Set J).PairwiseDisjoint B) (cover : Z ⊆ J₀.biUnion B)
    {m : ℕ} (hm : 0 < m) (bound : ∀ j ∈ J₀, (B j).card ≤ m)
    {β : ℝ} (hβ : 0 ≤ β) (mass : 2*β*J₀.card*m ≤ (Z.card : ℝ)) :
    β*J₀.card ≤ ((frequent J₀ B Z (β*m)).card : ℝ) := by
  let G := frequent J₀ B Z (β*m)
  have sub : G ⊆ J₀ := Finset.filter_subset ..
  have gd : (G : Set J).PairwiseDisjoint B := fun i hi j hj ne => disj (sub hi) (sub hj) ne
  have loss := light_loss J₀ B Z disj (mul_nonneg hβ (Nat.cast_nonneg m))
  rw [Finset.inter_eq_left.mpr cover] at loss
  have rich : ((richVertices J₀ B Z (β*m)).card : ℝ) ≤ G.card*m := calc
    _ = ∑ j ∈ G, ((Z ∩ B j).card:ℝ) := (sum_intersections G B Z gd).symm
    _ ≤ ∑ _j ∈ G, (m:ℝ) := Finset.sum_le_sum fun j hj => by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans (bound j (sub hj))
    _ = _ := by simp
  change _ ≤ (G.card:ℝ)
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ) by exact_mod_cast hm)
  linarith only [mass,loss,rich]

/-- Claim 4 for the paper's `t` equal-sized parts of `R`, `|Z|=γn`, and `β=γ/(3α)`. -/
theorem claim4 [DecidableEq V] (R Z : Finset V) (P : Finpartition R)
    {n m : ℕ} (hm : 0 < m) (equal : ∀ cell ∈ P.parts, cell.card = m) (inside : Z ⊆ R)
    {α γ : ℝ} (ha : 0 < α) (hg : 0 ≤ γ)
    (scale : (P.parts.card:ℝ)*m = α*n) (sizeZ : (Z.card:ℝ) = γ*n) :
    let β := γ/(3*α)
    β*P.parts.card ≤ ((frequent P.parts id Z (β*m)).card : ℝ) := by
  let β := γ/(3*α)
  have beta : 0 ≤ β := div_nonneg hg (by positivity)
  have normalized : 3*β*P.parts.card*m = (Z.card:ℝ) := calc
    _ = 3*β*((P.parts.card:ℝ)*m) := by ring
    _ = γ*n := by rw [scale]; dsimp [β]; field_simp
    _ = _ := sizeZ.symm
  have mass : 2*β*P.parts.card*m ≤ (Z.card : ℝ) := by
    nlinarith only [normalized, mul_nonneg (mul_nonneg beta (Nat.cast_nonneg P.parts.card)) (Nat.cast_nonneg m)]
  have g : (P.parts : Set (Finset V)).PairwiseDisjoint id := P.supIndep.pairwiseDisjoint
  apply many_frequent P.parts id Z g _ hm (fun j hj => (equal j hj).le) beta mass
  have same : (fun a b : V => Classical.propDecidable (a = b)) = ‹DecidableEq V› := Subsingleton.elim _ _
  rwa [same, P.biUnion_parts]

/-- Claim 5 for one cell: `richVertices` counts actual vertices in that cell
belonging to a member whose intersection reaches the stated threshold. -/
theorem claim5 (J₀ : Finset J) (B : J → Finset V) (cell : Finset V)
    (disj : (J₀ : Set J).PairwiseDisjoint B) {n t C : ℕ} (ht : 0 < t)
    (uniform : ∀ j ∈ J₀, (B j).card = C) {α γ : ℝ} (ha : 0 < α) (hg : 0 ≤ γ)
    (scale : (t:ℝ)*cell.card = α*n) (sizeZ : ((J₀.biUnion B).card:ℝ) = γ*n)
    (meets : (γ/(3*α))*cell.card ≤ ((cell ∩ J₀.biUnion B).card : ℝ)) :
    let β := γ/(3*α)
    β*cell.card/2 ≤ ((richVertices J₀ B cell ((C:ℝ)/(12*t))).card : ℝ) := by
  let β := γ/(3*α)
  have beta : 0 ≤ β := div_nonneg hg (by positivity)
  have tp : 0 < (t:ℝ) := by exact_mod_cast ht
  have count : (J₀.biUnion B).card = J₀.card*C := by
    rw [Finset.card_biUnion disj]
    exact Finset.sum_const_nat uniform
  have mass : (J₀.card:ℝ)*C = 3*β*t*cell.card := calc
    _ = ((J₀.biUnion B).card : ℝ) := by exact_mod_cast count.symm
    _ = γ*n := sizeZ
    _ = 3*β*((t:ℝ)*cell.card) := by rw [scale]; dsimp [β]; field_simp
    _ = _ := by ring
  have cost : (J₀.card:ℝ)*(C/(12*(t:ℝ))) = β*cell.card/4 := by
    rw [←mul_div_assoc, mass]
    field_simp
    ring
  have loss := light_loss J₀ B cell disj (show (0:ℝ) ≤ C/(12*(t:ℝ)) by positivity)
  change β*cell.card ≤ _ at meets
  rw [cost] at loss
  have bp := mul_nonneg beta (Nat.cast_nonneg (α:=ℝ) cell.card)
  linarith only [loss,meets,bp]

/-- A fixed cell of positive size can be frequent on at most `1/β` mutually
disjoint vertex sets. -/
theorem frequency_cap (J₀ : Finset J) (B : J → Finset V) (cell : Finset V)
    (disj : (J₀ : Set J).PairwiseDisjoint B) (hm : 0 < cell.card)
    {β : ℝ} (hβ : 0 < β) :
    ((frequent J₀ B cell (β*cell.card)).card : ℝ) ≤ 1/β := by
  let G := frequent J₀ B cell (β*cell.card)
  have sub : G ⊆ J₀ := Finset.filter_subset ..
  have gd : (G : Set J).PairwiseDisjoint B := fun i hi j hj ne => disj (sub hi) (sub hj) ne
  have total : G.card*(β*(cell.card:ℝ)) ≤ cell.card := calc
    _ = ∑ _j ∈ G, β*(cell.card:ℝ) := by simp
    _ ≤ ∑ j ∈ G, ((cell ∩ B j).card:ℝ) := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
    _ = ((cell ∩ G.biUnion B).card:ℝ) := sum_intersections G B cell gd
    _ ≤ cell.card := by exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  apply (le_div_iff₀ hβ).mpr
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<cell.card by exact_mod_cast hm)
  change (G.card:ℝ)*β*cell.card ≤ 1*cell.card
  linarith only [total]

end SteinerDensifierIncidence