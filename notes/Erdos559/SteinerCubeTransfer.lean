import notes.Erdos559.SteinerHostBudget
import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# The indexed matching construction in the red case of Theorem 6.3

In Draganić–Petrova, https://arxiv.org/html/2207.05048v2, choose a copy
of a tree in the common domain of twice as many disjoint matchings as
the blow-up size. Use disjoint sets of matching indices for the two
parts of the tree. Each edge of the resulting blow-up joins distinct
parts of the multipartite reduced graph and follows a walk of length
at most three in the base graph.

The theorem below uses an arbitrary properly two-coloured target and the
restrictions of the matching maps to its copy. It handles the
deterministic embedding before the dense-pair transfer.
-/

open SimpleGraph

namespace SteinerCubeTransfer
variable {A V I : Type*}

def cliqueBlowup (T : SimpleGraph A) (I : Type*) : SimpleGraph (A × I) where
  Adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ T.Adj u.1 v.1
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl ⟨h.1.symm,h.2.symm⟩)
    (fun h => Or.inr h.symm)⟩
  loopless := ⟨fun u h => h.elim (fun h => h.2 rfl) (fun h => T.loopless.irrefl u.1 h)⟩

def differentParts (part : V → I) : SimpleGraph V where
  Adj x y := part x ≠ part y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- A set of disjoint matching maps and a proper two-colouring of the target
give an injective homomorphism on the entire clique blow-up. -/
def embed (G : SimpleGraph V) (T : SimpleGraph A) (center : T →g G) (k : ℕ)
    (χ : A → Bool) (different : ∀ ⦃x y⦄, T.Adj x y → χ x ≠ χ y)
    (mate : (Bool × Fin k) → A ↪ V)
    (spoke : ∀ j x, G.Adj (center x) (mate j x))
    (part : V → Bool × Fin k) (located : ∀ j x, part (mate j x) = j) :
    SimpleGraph.Copy (cliqueBlowup T (Fin k)) (CubeBlowup.cube G ⊓ differentParts part) := by
  let f (u : A × Fin k) := mate (χ u.1,u.2) u.1
  have lab (u : A × Fin k) : part (f u) = (χ u.1,u.2) := located _ _
  have hinj : Function.Injective f := by
    intro u v eq
    have same : (χ u.1,u.2) = (χ v.1,v.2) := (lab u).symm.trans ((congrArg part eq).trans (lab v))
    have same1 : u.1 = v.1 := (mate (χ u.1,u.2)).injective
      (eq.trans (congrArg (fun j => mate j v.1) same.symm))
    exact Prod.ext same1 (congrArg (fun z : Bool × Fin k => z.2) same)
  let hom : cliqueBlowup T (Fin k) →g (CubeBlowup.cube G ⊓ differentParts part) :=
    ⟨f, by
      rintro ⟨x,i⟩ ⟨y,j⟩ h
      have sep : part (f (x,i)) ≠ part (f (y,j)) := by
        rw [lab,lab]
        intro same
        rcases h with ⟨_, hij⟩ | edge
        · exact hij (congrArg (fun z : Bool × Fin k => z.2) same)
        · exact different edge (congrArg Prod.fst same)
      refine ⟨⟨fun eq => sep (congrArg part eq),?_⟩,sep⟩
      rcases h with ⟨rfl,_⟩ | adj
      · exact ⟨.cons (spoke (χ x,i) x).symm (.cons (spoke (χ x,j) x) .nil),by simp⟩
      · exact ⟨.cons (spoke (χ x,i) x).symm
          (.cons (center.map_adj adj) (.cons (spoke (χ y,j) y) .nil)),by simp⟩⟩
  exact hom.toCopy hinj

end SteinerCubeTransfer
