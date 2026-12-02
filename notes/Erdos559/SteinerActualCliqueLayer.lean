import notes.Erdos559.SteinerLayerMonochromatic

/-!
# Monochromatic tree blow-ups in an actual clique layer

This is the deterministic transfer in Lemma 6.4 of Draganić–Petrova,
https://arxiv.org/abs/2207.05048. The vertex set is the union of a
matching's equal-size blocks, represented as an index and a slot. The
layers in the host contain each block clique and the complete cross-pair
whenever the block indices lie within three steps in the base graph.

The test set S is arbitrary. Its cardinality gives a lower bound on
the number of blocks with enough surviving slots for the Ramsey step.
-/

open SimpleGraph Finset
open scoped Classical BigOperators

namespace SteinerActualCliqueLayer

variable {I : Type*}

noncomputable def fibre {C : ℕ} (S : Finset (I × Fin C)) (i : I) : Finset (I × Fin C) :=
  S.filter fun x => x.1=i

noncomputable def rich [Fintype I] {C : ℕ} (S : Finset (I × Fin C)) (threshold : ℕ) : Finset I :=
  Finset.univ.filter fun i => threshold ≤ (fibre S i).card

private theorem slot_bound {C : ℕ} (S : Finset (I × Fin C)) (i : I) : (fibre S i).card ≤ C := by
  have inj : Set.InjOn Prod.snd ((fibre S i : Finset (I × Fin C)) : Set (I × Fin C)) := by
    intro x hx y hy eq
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) eq
  rw [← Finset.card_image_of_injOn inj]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin C)

theorem rich_count [Fintype I] {C : ℕ} (S : Finset (I × Fin C)) (t : ℕ) :
    S.card ≤ t*(Fintype.card I) + C*(rich S t).card := by
  calc
    _ = ∑ i : I, (fibre S i).card := Finset.card_eq_sum_card_fiberwise
      (f:=Prod.fst) (s:=S) (t:=Finset.univ) (by intro x _; exact Finset.mem_univ _)
    _ ≤ ∑ i : I, (t + if i ∈ rich S t then C else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases good : i∈rich S t
      · rw [if_pos good]
        exact (slot_bound S i).trans (Nat.le_add_left _ _)
      · rw [if_neg good,Nat.add_zero]
        exact Nat.le_of_not_ge (fun h => good (Finset.mem_filter.mpr ⟨hi,h⟩))
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      simp only [Finset.sum_const_nat,Finset.card_univ]
      ring

/-- The subgraph of the blown-up cube supported on the test set. -/
def host {C : ℕ} (G : SimpleGraph I) (S : Finset (I × Fin C)) :
    SimpleGraph (I × Fin C) where
  Adj u v := u∈S ∧ v∈S ∧ (SteinerCubeTransfer.cliqueBlowup (CubeBlowup.cube G) (Fin C)).Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

theorem monochromatic [Fintype I] (G : SimpleGraph I) {C : ℕ} (hC : 0<C)
    (S : Finset (I × Fin C)) (color : SimpleGraph (I × Fin C))
    (D k n t s m : ℕ) (hD : 0<D) (hk : 0<k) (hn : 0<n) (ht : 0<t)
    (blueRoom : (D+D^2)*k ≤ t)
    (leftRoom : let M := (D+1)*k; 2*(2*(16*M^2))^2*((D+D^2)*k) ≤ t)
    (rightRoom : let M := (D+1)*k;
      (2*(2*(16*M^2))*((D+D^2)*k))*2^(2*(2*(16*M^2))*((D+D^2)*k)) < t)
    (many : (t+t).choose t*(Fintype.card I) + C*(2*(20*n*D^2*(2*k+1))) ≤ S.card)
    (trimRoom : (t+t).choose t*(Fintype.card I) + C*(2*(5*D^2*(2*k+1)*m)) ≤ S.card)
    (jointRoom : 2^(2*k)*s ≤ m)
    (joint : JointExpander.Joint G Finset.univ s)
    (trees : 2*(n-1)+1 ≤ s)
    (expandRoom : 2^(2*k)*((2*(D+2)+2)*s) ≤ m) :
    SteinerMonochromaticTree.Universal (host G S \ color) n D k ∨
      SteinerMonochromaticTree.Universal (host G S ⊓ color) n D k := by
  let U := rich S ((t+t).choose t)
  have count := rich_count S ((t+t).choose t)
  have all_colored {u v} (h : (host G S).Adj u v) :
      (host G S ⊓ color).Adj u v ∨ (host G S \ color).Adj u v := by
    by_cases red : color.Adj u v
    · exact Or.inl ⟨h,red⟩
    · exact Or.inr ⟨h,red⟩
  refine SteinerLayerMonochromatic.of_joint G (host G S ⊓ color) (host G S \ color)
    (fibre S) U D k n t s m hD hk hn ht ?_ ?_ ?_ ?_ blueRoom leftRoom rightRoom ?_ ?_
    jointRoom ?_ trees expandRoom
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact ne ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2)
  · intro i _ u v hu hv ne
    obtain ⟨su,iu⟩ := Finset.mem_filter.mp hu
    obtain ⟨sv,iv⟩ := Finset.mem_filter.mp hv
    have fst := iu.trans iv.symm
    exact all_colored ⟨su,sv,Or.inl ⟨fst,fun eq => ne (Prod.ext fst eq)⟩⟩
  · intro i j edge u hu v hv
    obtain ⟨su,iu⟩ := Finset.mem_filter.mp hu
    obtain ⟨sv,iv⟩ := Finset.mem_filter.mp hv
    exact all_colored ⟨su,sv,Or.inr (iu.symm ▸ iv.symm ▸ edge)⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · have mul : C*(2*(20*n*D^2*(2*k+1))) ≤ C*U.card := by
      dsimp [U]
      omega
    exact Nat.le_of_mul_le_mul_left mul hC
  · have mul : C*(2*(5*D^2*(2*k+1)*m)) ≤ C*U.card := by
      dsimp [U]
      omega
    exact Nat.le_of_mul_le_mul_left mul hC
  · intro X _ Y _
    exact joint X (Finset.subset_univ _) Y (Finset.subset_univ _)

end SteinerActualCliqueLayer
