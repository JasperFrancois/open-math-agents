import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Tactic

/-!
# Greedy embedding from dense pairs with disjoint vertex classes

This is a deterministic dense-pair transfer for the red case of Theorem 6.3
in Draganić–Petrova, https://arxiv.org/html/2207.05048v2. It requires a
smaller missing-edge fraction than Lemma A.6. First discard rows with many
non-neighbours. Then choose one vertex per class, avoiding the non-neighbours
of all previously chosen neighbours in the target.
-/

open SimpleGraph Finset
open scoped Classical BigOperators

namespace SteinerDenseTransfer

variable {V A : Type*}

private noncomputable def misses (R : SimpleGraph V) (W : Finset V) (u : V) : Finset V :=
  W.filter fun v => ¬ R.Adj u v

private theorem sum_misses (R : SimpleGraph V) (U W : Finset V) :
    (∑ u ∈ U, (misses R W u).card) = (Rel.interedges (fun u v => ¬R.Adj u v) U W).card := by
  rw [Rel.interedges_eq_biUnion (fun u v => ¬ R.Adj u v)]
  rw [Finset.card_biUnion]
  · simp [misses]
  · intro u hu v hv different
    apply Finset.disjoint_left.mpr
    intro x xu xv
    obtain ⟨_,_,eu⟩ := Finset.mem_map.mp xu
    obtain ⟨_,_,ev⟩ := Finset.mem_map.mp xv
    exact different ((congrArg Prod.fst eu).trans (congrArg Prod.fst ev).symm)

private theorem few_bad_rows (R : SimpleGraph V) (U W : Finset V) {D t : ℕ} (ht : 0 < t)
    (dense : 16*D^2*(Rel.interedges (fun u v => ¬ R.Adj u v) U W).card ≤ t^2) :
    4*D*(U.filter (fun u => t < 4*D*(misses R W u).card)).card ≤ t := by
  let B := U.filter (fun u => t < 4*D*(misses R W u).card)
  have lower : t*B.card ≤ 4*D*(Rel.interedges (fun u v => ¬R.Adj u v) U W).card := calc
    _ = ∑ u ∈ B, t := by simp [Nat.mul_comm]
    _ ≤ ∑ u ∈ B, 4*D*(misses R W u).card :=
      Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2.le)
    _ ≤ ∑ u ∈ U, 4*D*(misses R W u).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [← Finset.mul_sum,sum_misses]
  have prod : t*(4*D*B.card) ≤ t*t := calc
    _ = (4*D)*(t*B.card) := by ring
    _ ≤ (4*D)*(4*D*(Rel.interedges (fun u v => ¬R.Adj u v) U W).card) :=
      Nat.mul_le_mul_left _ lower
    _ = 16*D^2*(Rel.interedges (fun u v => ¬R.Adj u v) U W).card := by ring
    _ ≤ _ := by simpa only [pow_two] using dense
  exact Nat.le_of_mul_le_mul_left prod ht

private theorem bounded_union {I : Type*} (N : Finset I) (B : I → Finset V) {D t : ℕ}
    (hD : 0<D) (degree : N.card ≤ D) (rows : ∀ i∈N, 4*D*(B i).card ≤ t) :
    4*(N.biUnion B).card ≤ t := by
  have prod : D*(4*(N.biUnion B).card) ≤ D*t := calc
    _ = (4*D)*(N.biUnion B).card := by ring
    _ ≤ (4*D)*(∑ i∈N, (B i).card) := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ ≤ t*N.card := by
      rw [Finset.mul_sum]
      simpa only [Finset.sum_const_nat,Nat.mul_comm] using Finset.sum_le_sum rows
    _ ≤ D*t := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left t degree
  exact Nat.le_of_mul_le_mul_left prod hD

/-- A spanning choice of one vertex per class. For each adjacent target
pair, at most a fraction 1/(16D²) of the cross-pairs may be missing. -/
theorem contains [Fintype A] (F : SimpleGraph A) (R : SimpleGraph V) (W : A → Finset V)
    (disj : Pairwise (fun i j => Disjoint (W i) (W j))) {D t : ℕ} (hD : 0<D) (ht : 0<t)
    (degree : ∀ a, F.degree a ≤ D) (size : ∀ a, t ≤ (W a).card)
    (dense : ∀ ⦃a b⦄, F.Adj a b →
      16*D^2*(Rel.interedges (fun u v => ¬ R.Adj u v) (W a) (W b)).card ≤ t^2) :
    ∃ f : F.Copy R, ∀ a, f a ∈ W a := by
  let bad (a b : A) := (W a).filter fun u => t < 4*D*(misses R (W b) u).card
  let rejected (a : A) := (F.neighborFinset a).biUnion (bad a)
  let clean (a : A) := W a \ rejected a
  have rejectSize (a) : 4*(rejected a).card ≤ t :=
    bounded_union _ _ hD (degree a) fun b hb =>
      few_bad_rows R (W a) (W b) ht (dense ((F.mem_neighborFinset a b).mp hb))
  have small (a b) (h : F.Adj a b) {u : V} (hu : u ∈ clean a) :
      4*D*(misses R (W b) u).card ≤ t := by
    obtain ⟨inside, keep⟩ := Finset.mem_sdiff.mp hu
    by_contra! exceeds
    exact keep (Finset.mem_biUnion.mpr ⟨b,(F.mem_neighborFinset a b).mpr h,Finset.mem_filter.mpr ⟨inside,exceeds⟩⟩)
  let initial (a : A) : V := Classical.choose (Finset.card_pos.mp (lt_of_lt_of_le ht (size a)))
  have choosePart (S : Finset A) :
      ∃ f : A → V, (∀ a∈S, f a ∈ clean a) ∧
        ∀ a∈S, ∀ b∈S, F.Adj a b → R.Adj (f a) (f b) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨initial,by simp,by simp⟩
    | @insert a S fresh ih =>
      obtain ⟨f,mem,adj⟩ := ih
      let N := (F.neighborFinset a).filter (· ∈ S)
      let forbidden := N.biUnion fun b => misses R (W a) (f b)
      have forbiddenSize : 4*forbidden.card ≤ t :=
        bounded_union _ _ hD ((Finset.card_filter_le _ _).trans (degree a)) fun b hb => by
          obtain ⟨ba,bs⟩ := Finset.mem_filter.mp hb
          exact small b a ((F.mem_neighborFinset a b).mp ba).symm (mem b bs)
      have remains : (W a \ (rejected a ∪ forbidden)).Nonempty := by
        have cut := Finset.card_sdiff_add_card_inter (W a) (rejected a ∪ forbidden)
        have cap := (Finset.card_le_card (Finset.inter_subset_right :
          W a ∩ (rejected a ∪ forbidden) ⊆ rejected a ∪ forbidden)).trans (Finset.card_union_le _ _)
        apply Finset.card_pos.mp
        have := rejectSize a
        have := size a
        omega
      obtain ⟨u,hu⟩ := remains
      obtain ⟨uW,uRest⟩ := Finset.mem_sdiff.mp hu
      have uclean : u ∈ clean a :=
        Finset.mem_sdiff.mpr ⟨uW,fun h => uRest (Finset.mem_union.mpr (Or.inl h))⟩
      have across (b : A) (bs : b ∈ S) (ab : F.Adj a b) : R.Adj u (f b) := by
        by_contra no
        have miss : u ∈ misses R (W a) (f b) :=
          Finset.mem_filter.mpr ⟨uW,fun back => no back.symm⟩
        exact uRest (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
          ⟨b,Finset.mem_filter.mpr ⟨(F.mem_neighborFinset a b).mpr ab,bs⟩,miss⟩)))
      refine ⟨Function.update f a u,?_,?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | xs
        · simpa only [Function.update_self] using uclean
        · have xa : x ≠ a := fun e => fresh (e ▸ xs)
          simpa only [Function.update_of_ne xa] using mem x xs
      · intro x hx y hy xy
        rcases Finset.mem_insert.mp hx with rfl | xs <;>
          rcases Finset.mem_insert.mp hy with rfl | ys
        · exact (xy.ne rfl).elim
        · have ya : y ≠ x := fun e => fresh (e ▸ ys)
          simpa only [Function.update_self,Function.update_of_ne ya] using across y ys xy
        · have xa : x ≠ y := fun e => fresh (e ▸ xs)
          simpa only [Function.update_self,Function.update_of_ne xa] using (across x xs xy.symm).symm
        · have xa : x ≠ a := fun e => fresh (e ▸ xs)
          have ya : y ≠ a := fun e => fresh (e ▸ ys)
          simpa only [Function.update_of_ne xa,Function.update_of_ne ya] using adj x xs y ys xy
  obtain ⟨f, mem, adj⟩ := choosePart Finset.univ
  have each (a : A) : f a ∈ W a := (Finset.mem_sdiff.mp (mem a (Finset.mem_univ _))).1
  let hom : F →g R := ⟨f,fun {a b} ab => adj a (Finset.mem_univ _) b (Finset.mem_univ _) ab⟩
  have inj : Function.Injective hom := by
    intro a b eq
    by_contra different
    change f a = f b at eq
    exact Finset.disjoint_left.mp (disj different) (each a) (eq ▸ each b)
  exact ⟨hom.toCopy inj,each⟩

end SteinerDenseTransfer
