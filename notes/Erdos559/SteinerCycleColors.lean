import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Ten colors for vertices at distance at most two

This prepares the assignment to ten pairs of cells in Theorem 3.11 of
Draganić and Petrova, *Size-Ramsey numbers of graphs with maximum degree
three* (https://arxiv.org/abs/2207.05048).
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerCycleColors

variable {V : Type*}

def square (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim
    (fun e => Or.inl e.symm)
    (fun ⟨z, a, b⟩ => Or.inr ⟨z, b.symm, a.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem square_degree [Fintype V] (G : SimpleGraph V)
    (subcubic : ∀ v, G.degree v ≤ 3) (v : V) :
    ((square G).neighborFinset v).card ≤ 9 := by
  let N := G.neighborFinset v
  let next (w : V) := (G.neighborFinset w).erase v
  have subset : (square G).neighborFinset v ⊆ N ∪ N.biUnion next := by
    intro w hw
    obtain ⟨different, e | ⟨z, e1, e2⟩⟩ := ((square G).mem_neighborFinset v w).mp hw
    · exact Finset.mem_union.mpr (Or.inl ((G.mem_neighborFinset v w).mpr e))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨z, (G.mem_neighborFinset v z).mpr e1,
          Finset.mem_erase.mpr ⟨different.symm, (G.mem_neighborFinset z w).mpr e2⟩⟩))
  have small : N.card ≤ 3 := subcubic v
  have two (w : V) (hw : w ∈ N) : (next w).card ≤ 2 := by
    have inBack : v ∈ G.neighborFinset w :=
      (G.mem_neighborFinset w v).mpr (((G.mem_neighborFinset v w).mp hw).symm)
    have less : (next w).card < (G.neighborFinset w).card := Finset.card_erase_lt_of_mem inBack
    have dw : (G.neighborFinset w).card ≤ 3 := subcubic w
    omega
  have bound : (N.biUnion next).card ≤ 6 := calc
    _ ≤ ∑ w ∈ N, (next w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ N, (2 : ℕ) := Finset.sum_le_sum two
    _ = N.card * 2 := by simp
    _ ≤ 6 := by omega
  exact (Finset.card_le_card subset).trans
    ((Finset.card_union_le _ _).trans (by omega))

theorem greedy [Fintype V] (G : SimpleGraph V) {k : ℕ} (hk : 0 < k)
    (degree : ∀ v, (G.neighborFinset v).card < k) :
    ∃ f : V → Fin k, ∀ ⦃v w⦄, G.Adj v w → f v ≠ f w := by
  have stage (S : Finset V) : ∃ f : V → Fin k,
      ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → f v ≠ f w := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,hk⟩, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨f, proper⟩ := ih
      let adjacent := S ∩ G.neighborFinset a
      let used := adjacent.image f
      have few : used.card < k :=
        (Finset.card_image_le.trans (Finset.card_le_card Finset.inter_subset_right)).trans_lt (degree a)
      have existsColor : ∃ c : Fin k, c ∉ used := by
        by_contra! h
        have cap := Finset.card_le_card (show (Finset.univ : Finset (Fin k)) ⊆ used from fun c _ => h c)
        simp only [Finset.card_univ, Fintype.card_fin] at cap
        omega
      obtain ⟨c, hc⟩ := existsColor
      let g := Function.update f a c
      have clash (w : V) (hw : w ∈ S) (e : G.Adj a w) : g a ≠ g w := by
        have hwa : w ≠ a := (G.ne_of_adj e).symm
        rw [show g a = c from Function.update_self .., show g w = f w from Function.update_of_ne hwa ..]
        intro same
        apply hc
        exact Finset.mem_image.mpr ⟨w, Finset.mem_inter.mpr ⟨hw,(G.mem_neighborFinset a w).mpr e⟩, same.symm⟩
      refine ⟨g, ?_⟩
      intro v hv w hw e
      rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact clash w ((Finset.mem_insert.mp hw).resolve_left (G.ne_of_adj e).symm) e
      · rcases Finset.mem_insert.mp hw with rfl | hwS
        · exact (clash v hvS e.symm).symm
        · have hvne : v ≠ a := fun e => ha (e ▸ hvS)
          have hwne : w ≠ a := fun e => ha (e ▸ hwS)
          simpa only [g, Function.update_of_ne hvne, Function.update_of_ne hwne] using proper v hvS w hwS e
  obtain ⟨f, proper⟩ := stage Finset.univ
  exact ⟨f, fun {v w} e => proper v (Finset.mem_univ _) w (Finset.mem_univ _) e⟩

/-- Adjacent vertices and distinct pairs with a common neighbor receive
different labels. Ten labels suffice for any finite subcubic graph. -/
theorem ten [Fintype V] (G : SimpleGraph V) (subcubic : ∀ v, G.degree v ≤ 3) :
    ∃ f : V → Fin 10, ∀ ⦃v w⦄, v ≠ w →
      (G.Adj v w ∨ ∃ u, G.Adj v u ∧ G.Adj u w) → f v ≠ f w := by
  obtain ⟨f, proper⟩ := greedy (square G) (by decide : 0 < 10)
    (fun v => (square_degree G subcubic v).trans_lt (by decide))
  exact ⟨f, fun {_ _} ne e => proper ⟨ne,e⟩⟩

end SteinerCycleColors
