import notes.Erdos559.SteinerCoreBlowup

/-!
# Embedding the induced core in the reserved cell

A long cycle found inside an induced core is a long cycle on a subset
of the original graph. The core can therefore use the bounded tree
blow-up theorem and then any host cell that contains those blow-ups.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerLayeringTree

universe u

variable {F : Type u} {V : Type*}

theorem promote_cycle (G : SimpleGraph F) (core : Finset F) (minimum : ℕ)
    (U : Finset ↥core) (cycle : SteinerCycleDecomposition.LongCycle
      (G.induce (core : Set F)) minimum U) :
    ∃ S ⊆ core, SteinerCycleDecomposition.LongCycle G minimum S := by
  let forget : ↥core ↪ F := Function.Embedding.subtype _
  let S := U.map forget
  have within : S ⊆ core := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
    exact v.property
  let vertexMap (x : ↥U) : ↥S :=
    ⟨x.val.val, Finset.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩
  have bij : Function.Bijective vertexMap := by
    constructor
    · intro a b eq
      exact Subtype.ext (Subtype.ext (congrArg (fun q : ↥S => q.val) eq))
    · intro v
      obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp v.property
      exact ⟨⟨a,ha⟩,Subtype.ext eq⟩
  have iso : (G.induce (core : Set F)).induce (U : Set ↥core) ≃g G.induce (S : Set F) :=
    ⟨Equiv.ofBijective vertexMap bij,fun {_ _} => Iff.rfl⟩
  obtain ⟨k,long,three,⟨walk⟩⟩ := cycle
  exact ⟨S,within,k,long,three,⟨iso.symm.trans walk⟩⟩

/-- The core of the cycle decomposition has the degree- and order-bounded
tree blow-up required by the host embedding argument. -/
theorem core_blowup (G : SimpleGraph F) (core : Finset F) [Fintype F]
    (D minimum : ℕ) (hD : 0 < D) (hm : 3 ≤ minimum) (degree : ∀ x, G.degree x ≤ D)
    (short : ∀ S ⊆ core, ¬ SteinerCycleDecomposition.LongCycle G minimum S) :
    let L := minimum-1
    let C := (L/2+2)*D^(L/2+1)
    ∃ (A : Type u) (_ : Fintype A) (T : SimpleGraph A), T.IsTree ∧
      Fintype.card A ≤ max 1 core.card ∧ (∀ a, T.degree a ≤ D*C+2) ∧
        (G.induce (core : Set F)).IsContained (SteinerCubeTransfer.cliqueBlowup T (Fin C)) := by
  have bound : ∀ x : ↥core, (G.induce (core : Set F)).degree x ≤ D :=
    fun x => (induce_degree_le G (core : Set F) x).trans (degree x.val)
  have noCycle (S : Finset ↥core) :
      ¬ SteinerCycleDecomposition.LongCycle (G.induce (core : Set F)) minimum S := by
    intro cycle
    obtain ⟨A,sub,hit⟩ := promote_cycle G core minimum S cycle
    exact short A sub hit
  obtain ⟨A,finite,T,tree,order,deg,copy⟩ :=
    of_no_long_cycles (G.induce (core : Set F)) D minimum hD hm bound noCycle
  have count : Fintype.card ↥(core : Set F) = core.card :=
    Nat.card_eq_fintype_card.symm.trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe core))
  rw [count] at order
  exact ⟨A,finite,T,tree,order,deg,copy⟩

set_option maxHeartbeats 850000 in
theorem core_in_cell [Fintype F] [Nonempty V] (G : SimpleGraph F) (R : SimpleGraph V)
    (core : Finset F) (anchor : Finset V) {I : Type*} (cells : I → Finset V)
    (D minimum full : ℕ) (hD : 0 < D) (hm : 3 ≤ minimum) (degree : ∀ x, G.degree x ≤ D)
    (short : ∀ S ⊆ core, ¬ SteinerCycleDecomposition.LongCycle G minimum S)
    (apart : ∀ i, Disjoint anchor (cells i))
    (links : ∀ x ∈ anchor, ∀ i, full ≤ (SteinerRegularTrimming.links R x (cells i)).card)
    (available : let L := minimum-1
      let C := (L/2+2)*D^(L/2+1)
      ∀ (A : Type u) [Fintype A] (T : SimpleGraph A), T.IsTree →
        Fintype.card A ≤ max 1 core.card → (∀ a, T.degree a ≤ D*C+2) →
          (SteinerCubeTransfer.cliqueBlowup T (Fin C)).IsContained (R.induce (anchor : Set V))) :
    ∃ f : F → V, SteinerCycleEmbedding.ValidOn G R f core ∧
      (∀ x ∈ core, ∀ i, f x ∉ cells i) ∧
      ∀ x ∈ core, ∀ i, full ≤ (SteinerRegularTrimming.links R (f x) (cells i)).card := by
  obtain ⟨A,finite,T,tree,order,deg,⟨p⟩⟩ := core_blowup G core D minimum hD hm degree short
  obtain ⟨q⟩ := @available A finite T tree order deg
  let f (x : F) : V := if h : x ∈ core then (q (p ⟨x,h⟩)).val else Classical.choice inferInstance
  have agrees (x : F) (hx : x ∈ core) : f x = (q (p ⟨x,hx⟩)).val := dif_pos hx
  have inside (x : F) (hx : x ∈ core) : f x ∈ anchor := by
    rw [agrees x hx]
    exact (q (p ⟨x,hx⟩)).property
  refine ⟨f,⟨?_,?_⟩,fun x hx i hv => Finset.disjoint_left.mp (apart i) (inside x hx) hv,
    fun x hx => links (f x) (inside x hx)⟩
  · intro x hx y hy eq
    rw [agrees x hx,agrees y hy] at eq
    exact congrArg Subtype.val (p.injective (q.injective (Subtype.ext eq)))
  · intro x hx y hy edge
    rw [agrees x hx,agrees y hy]
    exact q.toHom.map_adj (p.toHom.map_adj (show (G.induce (core : Set F)).Adj ⟨x,hx⟩ ⟨y,hy⟩ from edge))

end SteinerLayeringTree
