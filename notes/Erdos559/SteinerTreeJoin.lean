import notes.Erdos559.SteinerParentGraph

/-!
# Joining a finite family of rooted trees

Connect the roots along a path. This preserves all internal tree edges
and adds at most two neighbors to any vertex, so bounded quotient trees
for different connected components can be used together.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerTreeJoin

variable {n : ℕ} {W : Fin (n+1) → Type*}

def previous (i : Fin (n+1)) : Fin (n+1) :=
  ⟨i.val-1, (Nat.sub_le _ _).trans_lt i.isLt⟩

def following (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val+1 < n+1 then ⟨i.val+1,h⟩ else i

theorem following_of_previous {i j : Fin (n+1)} (different : j ≠ i) (eq : previous j = i) :
    following i = j := by
  have val : j.val-1 = i.val := congrArg Fin.val eq
  have pos : 0 < j.val := by
    by_contra! h
    exact different (Fin.ext (by omega))
  have succ : i.val+1 = j.val := by omega
  have bound : i.val+1 < n+1 := succ ▸ j.isLt
  simp only [following,dif_pos bound]
  exact Fin.ext succ

noncomputable def parent (root : ∀ i, W i) (localParent : ∀ i, W i → W i) :
    (Σ i, W i) → (Σ i, W i)
  | ⟨i,v⟩ => if v = root i then ⟨previous i,root (previous i)⟩ else ⟨i,localParent i v⟩

noncomputable def graph (root : ∀ i, W i) (localParent : ∀ i, W i → W i) :
    SimpleGraph (Σ i,W i) :=
  SteinerParentGraph.graph (parent root localParent)

theorem isTree [∀ i, Fintype (W i)] (root : ∀ i, W i) (localParent : ∀ i, W i → W i)
    (rank : ∀ i, W i → ℕ) (zero : ∀ i, rank i (root i) = 0)
    (down : ∀ i, ∀ v ≠ root i, rank i (localParent i v) < rank i v) :
    (graph root localParent).IsTree := by
  let r : Σ i,W i := ⟨0,root 0⟩
  let height (v : Σ i,W i) := v.1.val + rank v.1 v.2
  have atZero : previous (0 : Fin (n+1)) = 0 := Fin.ext rfl
  apply SteinerParentGraph.isTree (parent root localParent) r height
  · change parent root localParent ⟨0,root 0⟩ = ⟨0,root 0⟩
    simp only [parent, if_true]
    exact congrArg (fun i => (⟨i,root i⟩ : Σ i,W i)) atZero
  · rintro ⟨i,v⟩ ne
    by_cases isRoot : v = root i
    · subst v
      have positive : 0 < i.val := by
        by_contra! h
        have eq : i = 0 := Fin.ext (by simpa using h)
        subst i
        exact ne rfl
      simp only [parent, if_true, height, zero, Nat.add_zero]
      change i.val-1 < i.val
      omega
    · simpa only [parent,if_neg isRoot,height] using Nat.add_lt_add_left (down i v isRoot) i.val

theorem same_part (root : ∀ i, W i) (p : ∀ i, W i → W i)
    (fixed : ∀ i, p i (root i) = root i) (i : Fin (n+1)) (u v : W i) :
    (graph root p).Adj ⟨i,u⟩ ⟨i,v⟩ ↔ (SteinerParentGraph.graph (p i)).Adj u v := by
  have forward (x y : W i) (ne : x ≠ y)
      (e : parent root p ⟨i,x⟩ = ⟨i,y⟩) : p i x = y := by
    by_cases atRoot : x = root i
    · subst x
      simp only [parent] at e
      have index : previous i = i := congrArg Sigma.fst e
      rw [index] at e
      exact (ne (eq_of_heq (Sigma.mk.inj_iff.mp e).2)).elim
    · simp only [parent,if_neg atRoot] at e
      exact eq_of_heq (Sigma.mk.inj_iff.mp e).2
  have back (x y : W i) (ne : x ≠ y) (h : p i x = y) :
      parent root p ⟨i,x⟩ = ⟨i,y⟩ := by
    have away : x ≠ root i := by
      intro r
      subst x
      exact ne ((fixed i).symm.trans h)
    simp only [parent,if_neg away,h]
  constructor
  · rintro ⟨ne, left | right⟩
    · have diff : u ≠ v := fun e => ne (by rw [e])
      exact ⟨diff,Or.inl (forward u v diff left)⟩
    · have diff : u ≠ v := fun e => ne (by rw [e])
      exact ⟨diff,Or.inr (forward v u diff.symm right)⟩
  · rintro ⟨ne,left | right⟩
    · exact ⟨fun h => ne (eq_of_heq (Sigma.mk.inj_iff.mp h).2), Or.inl (back u v ne left)⟩
    · exact ⟨fun h => ne (eq_of_heq (Sigma.mk.inj_iff.mp h).2), Or.inr (back v u ne.symm right)⟩

theorem across_parts (root : ∀ i, W i) (p : ∀ i, W i → W i)
    {i j : Fin (n+1)} {u : W i} {v : W j} (different : j ≠ i)
    (edge : (graph root p).Adj ⟨i,u⟩ ⟨j,v⟩) :
    (⟨j,v⟩ : Σ l, W l) = ⟨previous i,root (previous i)⟩ ∨
    (⟨j,v⟩ : Σ l, W l) = ⟨following i,root (following i)⟩ := by
  obtain ⟨_,left | right⟩ := edge
  · by_cases atRoot : u = root i
    · simpa only [parent,if_pos atRoot] using Or.inl left.symm
    · simp only [parent,if_neg atRoot] at left
      exact (different (congrArg Sigma.fst left).symm).elim
  · by_cases atRoot : v = root j
    · have prev : previous j = i := by
        simpa only [parent,if_pos atRoot] using congrArg Sigma.fst right
      have after := following_of_previous different prev
      exact Or.inr (by cases after; rw [atRoot])
    · simp only [parent,if_neg atRoot] at right
      exact (different (congrArg Sigma.fst right)).elim

theorem degree_le [∀ i, Fintype (W i)] (root : ∀ i, W i) (p : ∀ i, W i → W i)
    (fixed : ∀ i, p i (root i) = root i) (i : Fin (n+1)) (v : W i) :
    (graph root p).degree ⟨i,v⟩ ≤ (SteinerParentGraph.graph (p i)).degree v + 2 := by
  let inclusion : W i ↪ Σ j,W j :=
    ⟨Sigma.mk i, fun _ _ e => eq_of_heq (Sigma.mk.inj_iff.mp e).2⟩
  let localNeighbors := ((SteinerParentGraph.graph (p i)).neighborFinset v).map inclusion
  let prev : Σ j,W j := ⟨previous i,root (previous i)⟩
  let next : Σ j,W j := ⟨following i,root (following i)⟩
  have cover : (graph root p).neighborFinset ⟨i,v⟩ ⊆ localNeighbors ∪ {prev,next} := by
    rintro ⟨j,w⟩ hw
    have edge := ((graph root p).mem_neighborFinset _ _).mp hw
    by_cases eq : j = i
    · subst j
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr ⟨w,
        ((SteinerParentGraph.graph (p i)).mem_neighborFinset _ _).mpr ((same_part root p fixed i v w).mp edge),rfl⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert.mpr
        ((across_parts root p eq edge).imp id Finset.mem_singleton.mpr)))
  have two : ({prev,next} : Finset (Σ j,W j)).card ≤ 2 := by
    simpa only [Finset.card_singleton] using (Finset.card_insert_le prev ({next} : Finset (Σ j,W j)))
  calc
    _ ≤ (localNeighbors ∪ {prev,next}).card := Finset.card_le_card cover
    _ ≤ localNeighbors.card + ({prev,next} : Finset (Σ j,W j)).card := Finset.card_union_le _ _
    _ ≤ (SteinerParentGraph.graph (p i)).degree v + 2 := by
      dsimp [localNeighbors]
      rw [Finset.card_map]
      exact Nat.add_le_add_left two _

end SteinerTreeJoin
