import notes.Erdos559.SteinerAffineOrderScaling

/-!
# Affine block designs on finite ordinal vertices

Relabel the points by a bijection. The labels of the blocks are the
transported finsets themselves, so the pair design still uses identity
labels for the base sample and for every later matching.
-/

open Finset SteinerCut
open scoped Classical

namespace SteinerAffineFinDesign

variable {V W : Type*}

private theorem mem_map_iff (e : V ≃ W) (S : Finset V) (x : W) :
    x ∈ S.map e.toEmbedding ↔ e.symm x ∈ S := by
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := Finset.mem_map.mp hx
    change e y = x at eq
    rwa [←eq,e.symm_apply_apply]
  · intro hx
    exact Finset.mem_map.mpr ⟨e.symm x,hx,e.apply_symm_apply x⟩

noncomputable def relabel (e : V ≃ W) (blocks : Finset (Finset V)) : Finset (Finset W) :=
  blocks.image (fun S => S.map e.toEmbedding)

/-- Relabelling preserves the unique block containing each pair of
distinct points. -/
theorem relabel_design (e : V ≃ W) (blocks : Finset (Finset V))
    (design : PairDesign id blocks) : PairDesign id (relabel e blocks) := by
  intro x y different
  obtain ⟨S,⟨hS,hx,hy⟩,unique⟩ :=
    design (e.symm x) (e.symm y) (fun h => different (e.symm.injective h))
  refine ⟨S.map e.toEmbedding,⟨Finset.mem_image.mpr ⟨S,hS,rfl⟩,
    (mem_map_iff e S x).mpr hx,(mem_map_iff e S y).mpr hy⟩,?_⟩
  intro T hT
  obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hT.1
  have eq := unique R ⟨hR,(mem_map_iff e R x).mp hT.2.1,(mem_map_iff e R y).mp hT.2.2⟩
  rw [eq]

theorem relabel_uniform (e : V ≃ W) (blocks : Finset (Finset V)) {C : ℕ}
    (uniform : ∀ S ∈ blocks, (S : Finset V).card = C) :
    ∀ T ∈ relabel e blocks, (T : Finset W).card = C := by
  intro T hT
  obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hT
  rw [Finset.card_map,uniform S hS]

noncomputable def blocks (C d : ℕ) [Fact C.Prime] : Finset (Finset (Fin (C^d))) :=
  relabel (Fintype.equivFinOfCardEq (AffineSteiner.prime_power_design C d).2.2)
    (AffineSteiner.blocks (ZMod C) (Fin d → ZMod C))

theorem prime_power_design (C d : ℕ) [Fact C.Prime] :
    PairDesign id (blocks C d) ∧ ∀ S ∈ blocks C d, S.card = C := by
  obtain ⟨design,uniform,_⟩ := AffineSteiner.prime_power_design C d
  exact ⟨relabel_design _ _ design,relabel_uniform _ _ uniform⟩

end SteinerAffineFinDesign
