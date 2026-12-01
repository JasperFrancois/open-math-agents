import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # Aligning two indexed families of matchings at a distinguished edge -/

open Finset SimpleGraph
open scoped Classical

namespace CoverAlignment

noncomputable def indices {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (M : Fin k → G.Subgraph) (e : Sym2 V) : Finset (Fin k) :=
  Finset.univ.filter fun i => e ∈ (M i).edgeSet

@[simp] theorem mem_indices {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (M : Fin k → G.Subgraph) (e : Sym2 V) (i : Fin k) :
    i ∈ indices M e ↔ e ∈ (M i).edgeSet := by simp [indices]

theorem align {k : ℕ} (S T : Finset (Fin k)) (equal : S.card = T.card) :
    ∃ π : Equiv.Perm (Fin k), ∀ i, i ∈ S ↔ π i ∈ T := by
  let e : ↥S ≃ ↥T := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using equal)
  let f : {i : Fin k // i ∉ S} ≃ {i : Fin k // i ∉ T} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_subtype_compl,Fintype.card_coe,equal])
  refine ⟨Equiv.subtypeCongr e f,?_⟩
  intro i
  constructor
  · intro h
    simp [Equiv.subtypeCongr,h]
  · intro h
    by_contra miss
    apply (f ⟨i,miss⟩).property
    simpa [Equiv.subtypeCongr,miss] using h

theorem reindexed_card {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (M : Fin k → G.Subgraph) (π : Equiv.Perm (Fin k)) (e : Sym2 V) :
    (indices (fun i => M (π i)) e).card = (indices M e).card := by
  have eq : indices (fun i => M (π i)) e = (indices M e).map π.symm.toEmbedding := by
    ext i
    simp only [Finset.mem_map_equiv,Equiv.symm_symm,mem_indices]
  rw [eq,Finset.card_map]

end CoverAlignment
