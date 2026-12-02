import notes.Erdos559.SteinerBothColourExtraction
import contributions.Erdos559.SparseRegularCells

/-!
# The team equipartition in the base extraction

Use the pinned team sparse regularity source at
https://github.com/brennanmceachran/open-math-agents/blob/bcb6aaffe424e45f372ff32a368ebe05e5b8a9aa/contributions/Erdos559/SparseRegularCells.lean
with its unchanged SparseRegularity dependency at the same commit.
The whole host is the region, so the region fraction in the team
theorem is one. The base density rate remains p.
-/

open Finset SimpleGraph
open SteinerBothColourExtraction
open scoped Classical

namespace SteinerTeamBaseEquipartition

variable {V : Type*} [Fintype V] [Nonempty V]

/-- The order bounds of the team theorem supply the exact equal-width
equipartition, including a lower bound uniform in the colouring. -/
theorem of_upper_uniformity [DecidableEq V] (H R : SimpleGraph V)
    [DecidableRel H.Adj] [DecidableRel R.Adj] (red : R ≤ H) {p ε γ μ : ℝ}
    (p0 : 0 < p) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (μ0 : 0 ≤ μ)
    (room : 8*(SparseRamseySlicing.cellBase ε ramseyOrder:ℝ) ≤ Fintype.card V)
    (threshold : γ ≤ 1/(2*(SparseRamseySlicing.cellBase ε ramseyOrder:ℝ)))
    (width : 8*μ*(SparseRamseySlicing.cellBase ε ramseyOrder:ℝ) ≤ 1)
    (upper : ∀ X Y : Finset V, Disjoint X Y →
      γ*(Fintype.card V:ℝ) ≤ X.card → γ*(Fintype.card V:ℝ) ≤ Y.card →
      ((H.interedges X Y).card:ℝ) ≤ (1+γ)*p*(X.card:ℝ)*Y.card) :
    Nonempty (Equipartition R ε p μ) := by
  let n := Fintype.card V
  have t0 : 0 < ramseyOrder := by
    exact Nat.choose_pos (by decide : 21 ≤ 21+21)
  obtain ⟨T,g,tEq,gEq,_,result⟩ := SparseRamseySlicing.red_cells H R ε 1
    ε0 ε1 (by norm_num) le_rfl ramseyOrder t0
  have gBound : γ ≤ g := by simpa only [gEq,mul_one] using threshold
  have teamRoom : 2*(T:ℝ) ≤ (1:ℝ)*((Finset.univ:Finset V).card:ℝ) := by
    rw [tEq,Finset.card_univ,Nat.cast_mul]
    norm_num
    linarith only [room]
  have allowed (X : Finset V) (_ : X ⊆ (Finset.univ:Finset V))
      (Y : Finset V) (_ : Y ⊆ (Finset.univ:Finset V)) (apart : Disjoint X Y)
      (xG : g*((Finset.univ:Finset V).card:ℝ) ≤ X.card)
      (yG : g*((Finset.univ:Finset V).card:ℝ) ≤ Y.card) :
      ((H.interedges X Y).card:ℝ) ≤ (1+g)*p*(X.card:ℝ)*Y.card := by
    rw [Finset.card_univ] at xG yG
    have cutoff := mul_le_mul_of_nonneg_right gBound (Nat.cast_nonneg n)
    exact (upper X Y apart (cutoff.trans xG) (cutoff.trans yG)).trans
      (by gcongr)
  obtain ⟨t,tLo,_,cells,bad,_,apart,equal,area,_,few,regular⟩ :=
    result (Finset.univ:Finset V) (Finset.univ:Finset V) p p0 red (Finset.Subset.refl _)
      (by simp) teamRoom allowed
  let b := n/t
  have area' : (n:ℝ) ≤ (2*(T:ℝ))*(b:ℝ) := by
    simpa only [one_mul,Finset.card_univ] using area
  have b0 : 0 < b := Nat.pos_of_ne_zero (fun bz => by
    have n0 : (0:ℝ) < n := by exact_mod_cast Fintype.card_pos
    rw [bz,Nat.cast_zero,mul_zero] at area'
    exact (not_le_of_gt n0) area')
  have coeff : μ*(2*(T:ℝ)) ≤ 1 := by
    rw [tEq,Nat.cast_mul]
    norm_num
    nlinarith only [width]
  have large : μ*(n:ℝ) ≤ b := calc
    _ ≤ μ*((2*(T:ℝ))*(b:ℝ)) := mul_le_mul_of_nonneg_left area' μ0
    _ = (μ*(2*(T:ℝ)))*(b:ℝ) := by ring
    _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg b) coeff
  exact ⟨{
    t := t
    width := b
    cells := cells
    bad := bad
    tLarge := tLo
    widthPos := b0
    widthLarge := large
    equal := fun i => by simpa only [Finset.card_univ] using equal i
    apart := apart
    few := few
    regular := regular }⟩

/-- Apply the team theorem to the red subgraph of a fixed base activation
using the actual base rate and the shared two-sided window. -/
theorem base_partition {I : Type*} (B : I → Finset V) (A : Finset I)
    (red : SimpleGraph V) {p ε γ μ : ℝ}
    (p0 : 0 < p) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (μ0 : 0 ≤ μ)
    (room : 8*(SparseRamseySlicing.cellBase ε ramseyOrder:ℝ) ≤ Fintype.card V)
    (threshold : γ ≤ 1/(2*(SparseRamseySlicing.cellBase ε ramseyOrder:ℝ)))
    (width : 8*μ*(SparseRamseySlicing.cellBase ε ramseyOrder:ℝ) ≤ 1)
    (window : ¬ WindowFails B p γ A) :
    Nonempty (Equipartition (SteinerCut.blockGraph B A ⊓ red) ε p μ) := by
  refine of_upper_uniformity (SteinerCut.blockGraph B A) _ inf_le_left p0 ε0 ε1 μ0
    room threshold width ?_
  intro X Y apart xLarge yLarge
  have cap : (((SteinerCut.blockGraph B A).interedges X Y).card:ℝ) ≤
      (1+γ)*p*((X.card:ℝ)*Y.card) :=
    le_of_not_gt fun failed => window ⟨X,Y,apart,xLarge,yLarge,Or.inr failed⟩
  simpa only [← mul_assoc] using cap

end SteinerTeamBaseEquipartition

