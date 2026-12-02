import notes.Erdos559.SteinerParentGraph
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The tree of breadth-first layers

Vertices at the same distance from a root belong to the same part
when they are connected without going below their layer. This is the
layering-tree partition used for graphs of bounded chordality. The
construction here does not require the bound on part sizes.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerLayeringTree

variable {V : Type*}

def higher (h : V → ℕ) (i : ℕ) : Set V := {v | i ≤ h v}

def reachAt (G : SimpleGraph V) (h : V → ℕ) (i : ℕ) (u v : V) : Prop :=
  ∃ (hu : i ≤ h u) (hv : i ≤ h v),
    (G.induce (higher h i)).Reachable ⟨u,hu⟩ ⟨v,hv⟩

namespace reachAt
variable {G : SimpleGraph V} {h : V → ℕ} {i j : ℕ} {u v w : V}

theorem left (r : reachAt G h i u v) : i ≤ h u := r.choose

theorem right (r : reachAt G h i u v) : i ≤ h v := r.choose_spec.choose

theorem refl (hu : i ≤ h u) : reachAt G h i u u := ⟨hu,hu,SimpleGraph.Reachable.refl _⟩

theorem symm (r : reachAt G h i u v) : reachAt G h i v u := by
  obtain ⟨hu,hv,p⟩ := r
  exact ⟨hv,hu,p.symm⟩

theorem trans (r : reachAt G h i u v) (s : reachAt G h i v w) : reachAt G h i u w := by
  obtain ⟨hu,hv,p⟩ := r
  obtain ⟨_,hw,q⟩ := s
  exact ⟨hu,hw,p.trans q⟩

theorem edge (e : G.Adj u v) (hu : i ≤ h u) (hv : i ≤ h v) : reachAt G h i u v :=
  ⟨hu,hv,(show (G.induce (higher h i)).Adj ⟨u,hu⟩ ⟨v,hv⟩ from e).reachable⟩

theorem lower (bound : j ≤ i) (r : reachAt G h i u v) : reachAt G h j u v := by
  obtain ⟨hu,hv,⟨p⟩⟩ := r
  let f : G.induce (higher h i) →g G.induce (higher h j) :=
    ⟨fun x => ⟨x.val,bound.trans x.property⟩,fun e => e⟩
  exact ⟨bound.trans hu,bound.trans hv,⟨p.map f⟩⟩

end reachAt

noncomputable def component [Fintype V] (G : SimpleGraph V) (h : V → ℕ)
    (i : ℕ) (v : V) : Finset V :=
  Finset.univ.filter fun w => reachAt G h i v w

theorem mem_component [Fintype V] {G : SimpleGraph V} {h : V → ℕ} {i : ℕ} {v w : V} :
    w ∈ component G h i v ↔ reachAt G h i v w := by simp [component]

theorem component_eq [Fintype V] {G : SimpleGraph V} {h : V → ℕ} {i : ℕ} {u v : V}
    (r : reachAt G h i u v) : component G h i u = component G h i v := by
  ext w
  simp only [mem_component]
  exact ⟨fun p => r.symm.trans p,fun p => r.trans p⟩

noncomputable def code [Fintype V] (G : SimpleGraph V) (h : V → ℕ) (v : V) : ℕ × Finset V :=
  (h v, component G h (h v) v)

noncomputable def nodes [Fintype V] (G : SimpleGraph V) (h : V → ℕ) : Finset (ℕ × Finset V) :=
  Finset.univ.image (code G h)

abbrev Node [Fintype V] (G : SimpleGraph V) (h : V → ℕ) := ↥(nodes G h)

noncomputable def index [Fintype V] (G : SimpleGraph V) (h : V → ℕ) (v : V) : Node G h :=
  ⟨code G h v,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def rank [Fintype V] {G : SimpleGraph V} {h : V → ℕ} (a : Node G h) : ℕ :=
  a.val.1

theorem rank_index [Fintype V] (G : SimpleGraph V) (h : V → ℕ) (v : V) :
    rank (index G h v) = h v := rfl

theorem index_surjective [Fintype V] (G : SimpleGraph V) (h : V → ℕ) :
    Function.Surjective (index G h) := by
  intro a
  obtain ⟨v, _, h⟩ := Finset.mem_image.mp a.property
  exact ⟨v,Subtype.ext h⟩

theorem index_eq_iff [Fintype V] {G : SimpleGraph V} {h : V → ℕ} {u v : V} :
    index G h u = index G h v ↔ h u = h v ∧ reachAt G h (h u) u v := by
  constructor
  · intro eq
    have same : h u = h v := congrArg rank eq
    have comp : component G h (h u) u = component G h (h v) v :=
      congrArg (fun a : Node G h => a.val.2) eq
    have hv : v ∈ component G h (h v) v := mem_component.mpr (reachAt.refl le_rfl)
    rw [← comp] at hv
    exact ⟨same,mem_component.mp hv⟩
  · rintro ⟨same,reach⟩
    apply Subtype.ext
    apply Prod.ext same
    change component G h (h u) u = component G h (h v) v
    rw [← same]
    exact component_eq reach

structure Levels (G : SimpleGraph V) (h : V → ℕ) (root : V) : Prop where
  root_zero : h root = 0
  only_root : ∀ v, h v = 0 → v = root
  nearby : ∀ ⦃u v⦄, G.Adj u v → h u ≤ h v+1 ∧ h v ≤ h u+1
  descends : ∀ v, v ≠ root → ∃ w, G.Adj v w ∧ h w+1 = h v

set_option maxHeartbeats 650000 in
/-- The assigned parent is independent of which vertex or downward
edge represents the same breadth-first part. -/
theorem parents [Fintype V] (G : SimpleGraph V) (h : V → ℕ) (root : V)
    (levels : Levels G h root) :
    ∃ parent : Node G h → Node G h,
      parent (index G h root) = index G h root ∧
      (∀ a, a ≠ index G h root → rank (parent a)+1 = rank a) ∧
      (∀ ⦃u v⦄, G.Adj u v → h v+1 = h u → parent (index G h u) = index G h v) ∧
      ∀ a, a ≠ index G h root → ∃ u v, G.Adj u v ∧ index G h u = a ∧ index G h v = parent a := by
  have pick (a : Node G h) : ∃ b : Node G h,
      (a = index G h root → b = a) ∧
      (a ≠ index G h root → rank b+1 = rank a) ∧
      (∀ u v, index G h u = a → G.Adj u v → h v+1 = h u → b = index G h v) ∧
      (a ≠ index G h root → ∃ u v, G.Adj u v ∧ index G h u = a ∧ index G h v = b) := by
    by_cases atRoot : a = index G h root
    · refine ⟨a, fun _ => rfl, fun hn => (hn atRoot).elim, ?_,fun hn => (hn atRoot).elim⟩
      intro u v ui _ low
      have zero := congrArg rank (ui.trans atRoot)
      change h u = h root at zero
      have root_zero := levels.root_zero
      omega
    · obtain ⟨x,xa⟩ := index_surjective G h a
      have xr : x ≠ root := fun e => atRoot (xa.symm.trans (congrArg (index G h) e))
      obtain ⟨y,xy,down⟩ := levels.descends x xr
      refine ⟨index G h y,fun h => (atRoot h).elim,fun _ => ?_,?_,fun _ => ⟨x,y,xy,xa,rfl⟩⟩
      · rw [← xa]
        simpa only [rank_index] using down
      · intro u v ua uv descend
        obtain ⟨same,reach⟩ := index_eq_iff.mp (xa.trans ua.symm)
        have lower : h y ≤ h x := by omega
        have reachLeft : reachAt G h (h y) y x := reachAt.edge xy.symm le_rfl lower
        have reachMiddle := reachAt.lower lower reach
        have reachRight : reachAt G h (h y) u v :=
          reachAt.edge uv (by omega) (by omega)
        exact index_eq_iff.mpr ⟨by omega,reachLeft.trans (reachMiddle.trans reachRight)⟩
  choose parent rootEq lower down witness using pick
  exact ⟨parent,rootEq _ rfl,lower,fun {u v} e step => down (index G h u) u v rfl e step,witness⟩

end SteinerLayeringTree
