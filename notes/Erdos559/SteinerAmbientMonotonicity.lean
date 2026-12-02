import notes.Erdos559.SteinerEqualCutInheritance

/-!
# Ambient properties under edge restriction

Equal-cut inheritance is preserved when edges are deleted. For a
condition that also has lower bounds, keep the full ambient graph
as a witness of a good extension of the restricted graph.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerEqualCutInheritance

open SteinerInheritanceConditioning SteinerInheritanceSampling

/-- Deleting ambient edges preserves the medium cut bounds and removes
possible witnesses to an inheritance failure on any equal cut. -/
theorem good_subset {V : Type*} [Fintype V] {E D : Finset (Sym2 V)}
    (sub : E ⊆ D) {r : ℕ} {q m : ℕ → ℕ} {γ ε η p : ℝ}
    (good : Good D r q m γ ε η p) : Good E r q m γ ε η p := by
  refine ⟨?_, ?_⟩
  · have graphs : fromEdgeSet (E : Set (Sym2 V)) ≤ fromEdgeSet (D : Set (Sym2 V)) :=
      SimpleGraph.fromEdgeSet_mono (fun _ hx => sub hx)
    intro U W apart hu hw
    have counts : (((fromEdgeSet (E : Set (Sym2 V))).interedges U W).card : ℝ) ≤
        (((fromEdgeSet (D : Set (Sym2 V))).interedges U W).card : ℝ) := by
      exact_mod_cast SteinerArmExpansionEvent.interedges_le graphs U W
    exact counts.trans (good.1 U W apart hu hw)
  · intro U W eligibleCut F inside regular failure
    apply good.2 U W eligibleCut F
      (inside.trans (Finset.inter_subset_inter_right sub)) regular
    intro C included cap
    obtain ⟨i, hi, ⟨X, hX, required⟩, apart⟩ := failure C included cap
    exact ⟨i, hi, ⟨X, hX, required.trans (Finset.sdiff_subset_sdiff_left (cut U W) sub)⟩,
      apart⟩

end SteinerEqualCutInheritance

namespace SteinerAmbientMonotonicity

/-- A restricted sample admits a larger ambient sample satisfying the
given property. -/
def CanExtend {α : Type*} (good : Finset α → Prop) (D : Finset α) : Prop :=
  ∃ A : Finset α, D ⊆ A ∧ good A

theorem CanExtend.of_good {α : Type*} {good : Finset α → Prop} {D A : Finset α}
    (sub : D ⊆ A) (h : good A) : CanExtend good D :=
  ⟨A, sub, h⟩

theorem CanExtend.subset {α : Type*} {good : Finset α → Prop} {E D : Finset α}
    (sub : E ⊆ D) (extend : CanExtend good D) : CanExtend good E := by
  obtain ⟨A, includes, h⟩ := extend
  exact ⟨A, sub.trans includes, h⟩

/-- A full sample satisfying a property witnesses a good extension of
any restriction. This bounds the extension failure without requiring
the property itself to be monotone. -/
theorem extension_failure_mass_le {I α : Type*} [DecidableEq I]
    (pool : Finset I) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (good : Finset α → Prop) (restrict full : Finset I → Finset α)
    (sub : ∀ S ⊆ pool, restrict S ⊆ full S) :
    FiniteBernoulli.eventMass pool p (fun S => ¬ CanExtend good (restrict S)) ≤
      FiniteBernoulli.eventMass pool p (fun S => ¬ good (full S)) := by
  apply FiniteBernoulli.event_mono pool p0 p1
  intro S inside fail h
  exact fail (CanExtend.of_good (sub S inside) h)

end SteinerAmbientMonotonicity
