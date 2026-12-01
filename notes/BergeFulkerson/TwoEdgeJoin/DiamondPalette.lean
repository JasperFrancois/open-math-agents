import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Finset.Card

/-!
# Aligning a perfect-matching cover on a diamond

The three one-factors of the complete graph on four vertices can be assigned
to arbitrary index classes. One prescribed set of indices uses the edge
`0--1`; its complement supplies the other two one-factors. In a cubic graph,
every edge of a matching cover is omitted by at least two of the indices.
-/

open SimpleGraph Finset
open scoped Classical

namespace DiamondPalette

abbrev K4 : SimpleGraph (Fin 4) := ⊤

/-- Partner tables for 01|23, 02|13 and 03|12, in that order. -/
def mate : Fin 3 → Fin 4 → Fin 4
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 3 | 0, _ => 2
  | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 0 | 1, _ => 1
  | _, 0 => 3 | _, 1 => 2 | _, 2 => 1 | _, _ => 0

private theorem mate_involutive : ∀ j x, mate j (mate j x) = x := by decide
private theorem mate_ne : ∀ j x, x ≠ mate j x := by decide

def factor (j : Fin 3) : K4.Subgraph where
  verts := Set.univ
  Adj x y := mate j x = y
  adj_sub := by
    rintro x y rfl
    exact mate_ne j x
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨by
    rintro x y rfl
    exact mate_involutive j x⟩

theorem factor_perfect (j : Fin 3) : (factor j).IsPerfectMatching := by
  apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
  intro x
  exact ⟨mate j x,rfl,fun y h => (show mate j x = y from h).symm⟩

theorem factors_cover : ∀ e ∈ K4.edgeSet, ∃ j, e ∈ (factor j).edgeSet := by
  have paired : ∀ x y : Fin 4, x ≠ y → ∃ j : Fin 3, mate j x = y := by decide
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y => exact paired x y he

theorem factor_uses_01 : ∀ j : Fin 3, s((0 : Fin 4),1) ∈ (factor j).edgeSet ↔ j=0 := by
  change ∀ j : Fin 3, mate j 0 = 1 ↔ j = 0
  decide

theorem aligned_k4 {k : ℕ} (S : Finset (Fin k)) (used : S.Nonempty)
    (two : 2 ≤ Sᶜ.card) :
    ∃ M : Fin k → K4.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      (∀ e ∈ K4.edgeSet, ∃ i, e ∈ (M i).edgeSet) ∧
      ∀ i, s((0 : Fin 4),1) ∈ (M i).edgeSet ↔ i ∈ S := by
  obtain ⟨p,hp⟩ := used
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp two
  have aout : a ∉ S := Finset.mem_compl.mp ha
  have bout : b ∉ S := Finset.mem_compl.mp hb
  let colour (i : Fin k) : Fin 3 := if i ∈ S then 0 else if i=a then 1 else 2
  have allColours : Function.Surjective colour := by
    intro j
    have choices : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
    rcases choices j with rfl | rfl | rfl
    · exact ⟨p,by simp [colour,hp]⟩
    · exact ⟨a,by simp [colour,aout]⟩
    · exact ⟨b,by simp [colour,bout,ab.symm]⟩
  refine ⟨fun i => factor (colour i),fun i => factor_perfect _,?_,?_⟩
  · intro e he
    obtain ⟨j,hj⟩ := factors_cover e he
    obtain ⟨i,rfl⟩ := allColours j
    exact ⟨i,hj⟩
  · intro i
    rw [factor_uses_01]
    by_cases h : i ∈ S
    · simp [colour,h]
    · simp [colour,h]
      split <;> decide

/-- A cubic star gives two distinct indices missing any specified edge. Only
the matching property of the cover is used; its members need not span. -/
theorem omits_two_of_matchings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    {k : ℕ} (M : Fin k → G.Subgraph) (matching : ∀ i, (M i).IsMatching)
    (cover : ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet)
    (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ i j : Fin k, i ≠ j ∧ e ∉ (M i).edgeSet ∧ e ∉ (M j).edgeSet := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have xy : G.Adj x y := he
    have size : ((G.neighborFinset x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr xy), G.card_neighborFinset_eq_degree, cubic]
    obtain ⟨z,hz,w,hw,zw⟩ := Finset.one_lt_card.mp (show 1 < ((G.neighborFinset x).erase y).card by omega)
    obtain ⟨zy,xz⟩ := Finset.mem_erase.mp hz
    obtain ⟨wy,xw⟩ := Finset.mem_erase.mp hw
    obtain ⟨i,zi⟩ := cover s(x,z) ((G.mem_neighborFinset x z).mp xz)
    obtain ⟨j,wj⟩ := cover s(x,w) ((G.mem_neighborFinset x w).mp xw)
    refine ⟨i,j,?_,?_,?_⟩
    · rintro rfl
      exact zw ((matching i).eq_of_adj_left zi wj)
    · exact fun h => zy ((matching i).eq_of_adj_left zi h)
    · exact fun h => wy ((matching j).eq_of_adj_left wj h)

theorem omits_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    {k : ℕ} (M : Fin k → G.Subgraph) (perfect : ∀ i, (M i).IsPerfectMatching)
    (cover : ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet)
    (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ i j : Fin k, i ≠ j ∧ e ∉ (M i).edgeSet ∧ e ∉ (M j).edgeSet :=
  omits_two_of_matchings G cubic M (fun i => (perfect i).1) cover e he

/-- Indices using the base edge form an admissible palette on the K4 side. -/
theorem cover_palette {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    {k : ℕ} (M : Fin k → G.Subgraph) (perfect : ∀ i, (M i).IsPerfectMatching)
    (cover : ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    let S := Finset.univ.filter fun i => e ∈ (M i).edgeSet
    S.Nonempty ∧ 2 ≤ Sᶜ.card := by
  classical
  dsimp only
  obtain ⟨used,hy⟩ := cover e he
  obtain ⟨a,b,ab,ha,hb⟩ := omits_two G cubic M perfect cover e he
  refine ⟨⟨used,by simp [hy]⟩, Finset.one_lt_card.mpr ⟨a,?_,b,?_,ab⟩⟩ <;> simp [ha,hb]

end DiamondPalette