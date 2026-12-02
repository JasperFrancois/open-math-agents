import notes.Erdos559.SteinerLayeringBlowup
import notes.Erdos559.SteinerChordlessSeparator

/-!
# Part size in a graph of bounded chordality

For each breadth-first component above layer `i`, its neighbors in the
previous layer also attach to the connected ball of radius `i - 2`.
The two sides have no edges between them. The separator distance bound
therefore puts one whole part in a bounded-radius ball.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerLayeringTree

variable {V : Type*}

theorem connected_inside_component [Fintype V] (G : SimpleGraph V) (h : V → ℕ)
    (i : ℕ) (v : V) (hi : i ≤ h v) :
    (G.induce (component G h i v : Set V)).Connected := by
  let C := (component G h i v : Set V)
  let root : C := ⟨v,mem_component.mpr (reachAt.refl hi)⟩
  let f : G.induce (higher h i) →g G := ⟨Subtype.val, fun e => e⟩
  have reachable (w : C) : (G.induce C).Reachable root w := by
    obtain ⟨hv,hw,⟨p⟩⟩ := mem_component.mp w.property
    let lifted := p.map f
    have stays : ∀ z ∈ lifted.support, z ∈ C := by
      intro z hz
      rw [Walk.support_map] at hz
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp hz
      have inside : x.val ∈ C := mem_component.mpr ⟨hv,x.property, ⟨p.takeUntil x hx⟩⟩
      change x.val = z at eq
      exact eq ▸ inside
    exact ⟨lifted.induce C stays⟩
  let _ : Nonempty C := ⟨root⟩
  exact ⟨fun a b => (reachable a).symm.trans (reachable b)⟩

/-- All vertices below a positive level have their path to the root
inside the same lower ball. -/
theorem connected_below (G : SimpleGraph V) (h : V → ℕ) (root : V)
    (levels : Levels G h root) (i : ℕ) (two : 2 ≤ i) :
    (G.induce {v | h v+1 < i}).Connected := by
  let B : Set V := {v | h v+1 < i}
  let base : B := ⟨root, by change h root+1 < i; rw [levels.root_zero]; omega⟩
  have reach (v : B) : (G.induce B).Reachable base v := by
    induction v using (measure (fun x : B => h x.val)).wf.induction with
    | h v ih =>
      by_cases same : v.val = root
      · have : v = base := Subtype.ext same
        rw [this]
      · obtain ⟨w,edge,step⟩ := levels.descends v.val same
        have inB : w ∈ B := by
          have high := v.property
          change h v.val+1 < i at high
          change h w+1 < i
          omega
        let predecessor : B := ⟨w,inB⟩
        have lower : h predecessor.val < h v.val := by
          change h w < h v.val
          omega
        exact (ih predecessor lower).trans
          (show (G.induce B).Adj predecessor v from edge.symm).reachable
  let _ : Nonempty B := ⟨base⟩
  exact ⟨fun a b => (reach a).symm.trans (reach b)⟩

/-- A breadth-first part lies in a ball of radius `L/2+1`. -/
theorem part_radius [Fintype V] (G : SimpleGraph V) (conn : G.Connected) (root : V)
    {L : ℕ} (hL : 2 ≤ L) (bound : SteinerChordlessSeparator.ChordalityBound G L)
    (a : Node G (G.dist root)) :
    ∃ center : V, ∀ x ∈ bag (index G (G.dist root)) a, G.dist center x ≤ L/2+1 := by
  let h := G.dist root
  let part := index G h
  have levels : Levels G h root := dist_levels G conn root
  obtain ⟨v,va⟩ := index_surjective G h a
  have sameLevel {x : V} (hx : x ∈ bag part a) : h v = h x :=
    (index_eq_iff.mp (va.trans (mem_bag.mp hx).symm)).1
  by_cases shallow : h v ≤ 1
  · exact ⟨root, fun x hx => by
      change h x ≤ L/2+1
      rw [← sameLevel hx]
      omega⟩
  have two : 2 ≤ h v := by omega
  let i := h v
  let A := (component G h i v : Set V)
  let B : Set V := {z | h z+1 < i}
  have connA : (G.induce A).Connected := connected_inside_component G h i v le_rfl
  have connB : (G.induce B).Connected := connected_below G h root levels i two
  have Alevel {x : V} (hx : x ∈ A) : i ≤ h x := (mem_component.mp hx).right
  have apart : Disjoint A B := Set.disjoint_left.mpr fun x hx hy => by
    have high := Alevel hx
    change h x+1 < i at hy
    omega
  have noEdges : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy edge
    have close := (levels.nearby edge).1
    have high := Alevel hx
    change h y+1 < i at hy
    omega
  have neighborBelow (p : V) (previous : h p+1 = i) : ∃ q ∈ B, G.Adj p q := by
    have diff : p ≠ root := by
      intro eq
      rw [eq, levels.root_zero] at previous
      omega
    obtain ⟨q,e,step⟩ := levels.descends p diff
    refine ⟨q, ?_, e⟩
    change h q+1 < i
    omega
  have vne : v ≠ root := by
    intro eq
    rw [eq,levels.root_zero] at two
    omega
  obtain ⟨p,edge,previous⟩ := levels.descends v vne
  have vA : v ∈ A := mem_component.mpr (reachAt.refl le_rfl)
  refine ⟨p,fun x hx => ?_⟩
  obtain ⟨level,walk⟩ := index_eq_iff.mp (va.trans (mem_bag.mp hx).symm)
  have xA : x ∈ A := mem_component.mpr walk
  have xne : x ≠ root := by
    intro eq
    rw [eq,levels.root_zero] at level
    omega
  obtain ⟨q,xq,hq⟩ := levels.descends x xne
  have pToq := SteinerChordlessSeparator.separator_distance A B connA connB apart noEdges hL bound
    ⟨v,vA,edge.symm⟩ ⟨x,xA,xq.symm⟩ (neighborBelow p previous) (neighborBelow q (hq.trans level.symm))
  exact (conn.dist_triangle (u := p) (v := q) (w := x)).trans (by
    rw [G.dist_eq_one_iff_adj.mpr xq.symm]
    omega)

theorem ball_size [Fintype V] (G : SimpleGraph V) (conn : G.Connected)
    (D radius : ℕ) (hD : 0 < D) (degree : ∀ v, G.degree v ≤ D)
    (center : V) (S : Finset V) (inside : ∀ x ∈ S, G.dist center x ≤ radius) :
    S.card ≤ (radius+1)*D^radius := by
  let J := Finset.range (radius+1)
  have sub : S ⊆ J.biUnion (fun j => CubeBlowup.layer G j center) := by
    intro x hx
    obtain ⟨p,len⟩ := conn.exists_walk_length_eq_dist center x
    have lt : p.length < radius+1 := by
      rw [len]
      exact Nat.lt_succ_of_le (inside x hx)
    exact Finset.mem_biUnion.mpr ⟨p.length,Finset.mem_range.mpr lt,CubeBlowup.mem_layer p⟩
  have maxDegree := G.maxDegree_le_of_forall_degree_le D degree
  have caps (j : ℕ) (hj : j ∈ J) : (CubeBlowup.layer G j center).card ≤ D^radius := by
    have le : j ≤ radius := by have lt := Finset.mem_range.mp hj; omega
    exact (CubeBlowup.layer_bound G maxDegree j center).trans (Nat.pow_le_pow_right hD le)
  exact (Finset.card_le_card sub).trans (by
    simpa [J] using Finset.card_biUnion_le_card_mul J _ _ caps)

/-- A connected bounded-degree graph of bounded chordality embeds into
a bounded-sized blow-up of a tree with at most as many vertices. -/
theorem connected_of_chordality [Fintype V] (G : SimpleGraph V) (conn : G.Connected)
    (root : V) (D L : ℕ) (hD : 0 < D) (hL : 2 ≤ L)
    (degree : ∀ v, G.degree v ≤ D) (bound : SteinerChordlessSeparator.ChordalityBound G L) :
    let C := (L/2+2)*D^(L/2+1)
    ∃ T : SimpleGraph (Node G (G.dist root)), T.IsTree ∧
      Fintype.card (Node G (G.dist root)) ≤ Fintype.card V ∧
      (∀ a, T.degree a ≤ D*C) ∧ G.IsContained (SteinerCubeTransfer.cliqueBlowup T (Fin C)) := by
  apply connected_blowup G conn root D _ degree
  intro a
  obtain ⟨center,inside⟩ := part_radius G conn root hL bound a
  exact ball_size G conn D (L/2+1) hD degree center _ inside

end SteinerLayeringTree
