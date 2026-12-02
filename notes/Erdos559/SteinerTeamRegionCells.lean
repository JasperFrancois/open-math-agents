import notes.Erdos559.SteinerRegularityAdapter
import contributions.Erdos559.SparseRegularCells

/-!
# Equal regular cells in an arbitrary large region

Use the unchanged team sparse regularity and equal-cell sources at
https://github.com/brennanmceachran/open-math-agents/blob/bcb6aaffe424e45f372ff32a368ebe05e5b8a9aa/contributions/Erdos559/SparseRegularCells.lean
and convert the ordered bad indices to the actual cell pairs used by
the densifier and deletion arguments.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerTeamRegionCells

variable {V : Type*} [Fintype V] [Nonempty V]

set_option maxHeartbeats 850000 in
/-- Extract the team partition inside a large region and expose the
unordered exceptional pairs, coverage, and uniform cell scale. -/
theorem region_cells (G R : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel R.Adj]
    (red : R ≤ G) (region : Finset V) (t₀ : ℕ) (t₀pos : 0 < t₀)
    {ε α p γ μ : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (α0 : 0 < α) (α1 : α ≤ 1)
    (p0 : 0 < p) (μ0 : 0 ≤ μ)
    (regionSize : α*(Fintype.card V:ℝ) ≤ region.card)
    (room : 8*(SparseRamseySlicing.cellBase ε t₀:ℝ) ≤ α*(Fintype.card V:ℝ))
    (threshold : γ ≤ (1/(2*(SparseRamseySlicing.cellBase ε t₀:ℝ)))*α)
    (width : 8*μ*(SparseRamseySlicing.cellBase ε t₀:ℝ) ≤ α)
    (upper : ∀ X Y : Finset V, Disjoint X Y →
      γ*(Fintype.card V:ℝ) ≤ X.card → γ*(Fintype.card V:ℝ) ≤ Y.card →
      ((G.interedges X Y).card:ℝ) ≤ (1+γ)*p*(X.card:ℝ)*Y.card) :
    ∃ (T : Finset (Finset V)) (bad : Finset (Finset (Finset V))) (b : ℕ),
      t₀ ≤ T.card ∧ T.card ≤ 4*SparseRamseySlicing.cellBase ε t₀ ∧
      0 < b ∧ μ*(Fintype.card V:ℝ) ≤ b ∧
      (∀ X ∈ T, X ⊆ region ∧ X.card = b) ∧
      (T : Set (Finset V)).PairwiseDisjoint id ∧
      (region \ T.biUnion id).card = region.card % T.card ∧
      bad ⊆ T.powersetCard 2 ∧ ((bad.card:ℝ) ≤ (ε/4)*(T.card:ℝ)^2) ∧
      ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → ({X,Y}:Finset (Finset V)) ∉ bad →
        SparsePairs.Regular R ε p X Y := by
  let n := Fintype.card V
  obtain ⟨cap,g,capEq,gEq,_,result⟩ :=
    SparseRamseySlicing.red_cells G R ε α ε0 ε1 α0 α1 t₀ t₀pos
  have gBound : γ ≤ g := by simpa only [gEq] using threshold
  have teamRoom : 2*(cap:ℝ) ≤ α*((Finset.univ:Finset V).card:ℝ) := by
    rw [capEq,Finset.card_univ,Nat.cast_mul]
    norm_num
    linarith only [room]
  have allowed (X : Finset V) (_ : X ⊆ (Finset.univ:Finset V))
      (Y : Finset V) (_ : Y ⊆ (Finset.univ:Finset V)) (apart : Disjoint X Y)
      (xG : g*((Finset.univ:Finset V).card:ℝ) ≤ X.card)
      (yG : g*((Finset.univ:Finset V).card:ℝ) ≤ Y.card) :
      ((G.interedges X Y).card:ℝ) ≤ (1+g)*p*(X.card:ℝ)*Y.card := by
    rw [Finset.card_univ] at xG yG
    have cutoff := mul_le_mul_of_nonneg_right gBound (Nat.cast_nonneg n)
    exact (upper X Y apart (cutoff.trans xG) (cutoff.trans yG)).trans (by gcongr)
  obtain ⟨t,tLo,tHi,cells,bad,inRegion,apart,equal,area,remainder,few,regular⟩ :=
    result (Finset.univ:Finset V) region p p0 red (Finset.subset_univ _)
      (by simpa only [Finset.card_univ] using regionSize) teamRoom allowed
  let b := region.card/t
  have area' : α*(n:ℝ) ≤ (2*(cap:ℝ))*(b:ℝ) := by
    simpa only [Finset.card_univ] using area
  have b0 : 0 < b := Nat.pos_of_ne_zero (fun bz => by
    have n0 : (0:ℝ) < n := by exact_mod_cast Fintype.card_pos
    rw [bz,Nat.cast_zero,mul_zero] at area'
    exact (not_le_of_gt (mul_pos α0 n0)) area')
  have coeff : μ*(2*(cap:ℝ)) ≤ α := by
    rw [capEq,Nat.cast_mul]
    norm_num
    nlinarith only [width]
  have large : μ*(n:ℝ) ≤ b := by
    apply le_of_mul_le_mul_left _ α0
    calc
      _ = μ*(α*(n:ℝ)) := by ring
      _ ≤ μ*((2*(cap:ℝ))*(b:ℝ)) := mul_le_mul_of_nonneg_left area' μ0
      _ = (μ*(2*(cap:ℝ)))*(b:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg _)
  obtain ⟨count,inside,disjoint,cover,pairs,bounded,passes⟩ :=
    SteinerRegularityAdapter.ordered_to_cells R region cells bad ε p b0 ε0.le
      inRegion equal apart few regular
  refine ⟨SteinerRegularityAdapter.collection cells,SteinerRegularityAdapter.cellBad cells bad,b,
    count.symm ▸ tLo, count.symm ▸ (capEq ▸ tHi),b0,large,inside,disjoint,?_,pairs,bounded,passes⟩
  rw [cover,count]
  exact remainder

end SteinerTeamRegionCells

