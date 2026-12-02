import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-!
# The graph of a decreasing parent map

A finite rooted parent map with ranks strictly decreasing away from the
root gives a tree. This lets the truncated tree in the blue lift be checked
using its parent map.
-/

open SimpleGraph Finset
open scoped Classical

namespace SteinerParentGraph
variable {V : Type*}

def graph (parent : V → V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ (parent a = b ∨ parent b = a)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem isTree [Fintype V] (parent : V → V) (r : V) (rank : V → ℕ)
    (root : parent r=r) (down : ∀ x≠r, rank (parent x) < rank x) :
    (graph parent).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  have reach (x : V) : (graph parent).Reachable r x := by
    induction x using (measure rank).wf.induction with
    | h x ih =>
      by_cases xr : x=r
      · subst x
        exact Reachable.refl _
      · have d := down x xr
        exact (ih (parent x) (show rank (parent x)<rank x from d)).trans
          (show (graph parent).Adj (parent x) x from
            ⟨fun eq => (by have same := congrArg rank eq; omega),Or.inr rfl⟩).reachable
  let _ : Nonempty V := ⟨r⟩
  refine ⟨⟨fun a b => (reach a).symm.trans (reach b)⟩,?_⟩
  let nonroot := (Finset.univ : Finset V).erase r
  let e (x : V) := s(x,parent x)
  have noSelf {x : V} (xr : x≠r) : x ≠ parent x :=
    fun eq => by have same := congrArg rank eq; have h := down x xr; omega
  have inj : Set.InjOn e (nonroot : Set V) := by
    intro x hx y hy eq
    obtain ⟨xr,_⟩ := Finset.mem_erase.mp hx
    obtain ⟨yr,_⟩ := Finset.mem_erase.mp hy
    rcases Sym2.eq_iff.mp eq with eq | swap
    · exact eq.1
    · have a := down x xr
      have b := down y yr
      rw [swap.2] at a
      rw [←swap.1] at b
      exact False.elim ((lt_asymm a) b)
  have all : (graph parent).edgeFinset = nonroot.image e := by
    ext uv
    induction uv using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨ne,h | h⟩
        · have ur : u≠r := by rintro rfl; exact ne (root.symm.trans h)
          exact Finset.mem_image.mpr ⟨u,Finset.mem_erase.mpr ⟨ur,Finset.mem_univ _⟩,
            by simp [e,h]⟩
        · have vr : v≠r := by rintro rfl; exact ne (h.symm.trans root)
          exact Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr ⟨vr,Finset.mem_univ _⟩,
            by rw [show e v=s(v,u) by simp [e,h],Sym2.eq_swap]⟩
      · rintro eq
        obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp eq
        rw [←eq]
        exact ⟨noSelf (Finset.mem_erase.mp hx).1,Or.inl rfl⟩
  have card : (graph parent).edgeFinset.card = Fintype.card V-1 := by
    rw [all,Finset.card_image_of_injOn inj]
    dsimp [nonroot]
    rw [Finset.card_erase_of_mem (Finset.mem_univ r),Finset.card_univ]
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card,card]
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

end SteinerParentGraph
