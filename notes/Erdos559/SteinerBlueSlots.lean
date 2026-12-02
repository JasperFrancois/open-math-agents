import notes.Erdos559.SteinerCubeTransfer
import Mathlib.Data.Finset.Card

/-!
# Allocating disjoint slots in blue vertex classes

This is the selection used in the tree blow-up argument of
Kamčev–Liebenau–Wood–Yepremyan, Lemma 3.2, https://arxiv.org/abs/1906.09185,
and Draganić–Petrova, Appendix A.5, https://arxiv.org/abs/2207.05048.
Different classes are disjoint, and within a class each assigned vertex
has a set of allowed slots of size at least that class's total demand.
-/

open SimpleGraph Finset
open scoped Classical

namespace SteinerBlueSlots

variable {A I V : Type*}

theorem allocate [Fintype A] (home : A → I) (W : I → Finset V)
    (allowed : A → Finset V)
    (apart : Pairwise (fun i j => Disjoint (W i) (W j)))
    (inside : ∀ a, allowed a ⊆ W (home a))
    (room : ∀ a, (Finset.univ.filter fun b => home b = home a).card ≤ (allowed a).card) :
    ∃ f : A ↪ V, ∀ a, f a ∈ allowed a := by
  have positive (a : A) : 0 < (Finset.univ.filter fun b => home b = home a).card :=
    Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  let init (a : A) : V := Classical.choose (Finset.card_pos.mp ((positive a).trans_le (room a)))
  have allocateOn (S : Finset A) :
      ∃ f : A → V, Set.InjOn f (S : Set A) ∧ ∀ a∈S, f a ∈ allowed a := by
    induction S using Finset.induction_on with
    | empty => exact ⟨init,by simp,by simp⟩
    | @insert a S ha ih =>
      obtain ⟨f,inj,mem⟩ := ih
      let same := S.filter fun b => home b = home a
      let all := (Finset.univ : Finset A).filter fun b => home b = home a
      have sub : same ⊆ all := by
        intro b hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb).2⟩
      have strict : same ⊂ all := by
        apply Finset.ssubset_iff_subset_ne.mpr
        exact ⟨sub,fun eq => ha ((Finset.mem_filter.mp
          (show a∈same from eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)).1)⟩
      have short : (same.image f).card < (allowed a).card :=
        (Finset.card_image_le.trans_lt (Finset.card_lt_card strict)).trans_le (room a)
      have found : ¬ allowed a ⊆ same.image f := fun h =>
        (not_le_of_gt short) (Finset.card_le_card h)
      obtain ⟨u,ua,fresh⟩ := Finset.not_subset.mp found
      have different (b : A) (hb : b∈S) : u ≠ f b := by
        intro eq
        by_cases sh : home b = home a
        · exact fresh (eq ▸ Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hb,sh⟩))
        · exact Finset.disjoint_left.mp (apart (Ne.symm sh)) (inside a ua)
            (eq ▸ inside b (mem b hb))
      refine ⟨Function.update f a u,?_,?_⟩
      · intro x hx y hy eq
        rcases Finset.mem_insert.mp hx with rfl | xs <;>
          rcases Finset.mem_insert.mp hy with rfl | ys
        · rfl
        · have ya : y ≠ x := fun e => ha (e ▸ ys)
          rw [Function.update_self,Function.update_of_ne ya] at eq
          exact (different y ys eq).elim
        · have xa : x ≠ y := fun e => ha (e ▸ xs)
          rw [Function.update_self,Function.update_of_ne xa] at eq
          exact (different x xs eq.symm).elim
        · have xa : x ≠ a := fun e => ha (e ▸ xs)
          have ya : y ≠ a := fun e => ha (e ▸ ys)
          rw [Function.update_of_ne xa,Function.update_of_ne ya] at eq
          exact inj xs ys eq
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | xs
        · simpa only [Function.update_self] using ua
        · have xa : x ≠ a := fun e => ha (e ▸ xs)
          simpa only [Function.update_of_ne xa] using mem x xs
  obtain ⟨f,inj,mem⟩ := allocateOn Finset.univ
  exact ⟨⟨f,fun a b e => inj (Finset.mem_univ a) (Finset.mem_univ b) e⟩,
    fun a => mem a (Finset.mem_univ a)⟩

theorem contains [Fintype A] (T : SimpleGraph A) (B : SimpleGraph V) (k : ℕ)
    (home : A → I) (W : I → Finset V) (allowed : A → Finset V)
    (apart : Pairwise (fun i j => Disjoint (W i) (W j)))
    (inside : ∀ a, allowed a ⊆ W (home a))
    (room : ∀ a, (Finset.univ.filter fun b => home b = home a).card*k ≤ (allowed a).card)
    (clique : ∀ i ⦃u v⦄, u∈W i → v∈W i → u ≠ v → B.Adj u v)
    (cross : ∀ ⦃a b⦄, T.Adj a b → home a ≠ home b →
      ∀ u∈allowed a, ∀ v∈allowed b, B.Adj u v) :
    (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained B := by
  have slots (p : A × Fin k) : (Finset.univ.filter fun q : A × Fin k =>
      home q.1 = home p.1).card ≤ (allowed p.1).card := by
    have eq : (Finset.univ.filter fun q : A × Fin k => home q.1 = home p.1) =
        (Finset.univ.filter fun b : A => home b=home p.1) ×ˢ (Finset.univ : Finset (Fin k)) := by
      ext ⟨a,i⟩
      simp
    rw [eq,Finset.card_product,Finset.card_univ,Fintype.card_fin]
    exact room p.1
  obtain ⟨f,fit⟩ := allocate (fun q : A × Fin k => home q.1) W (fun q => allowed q.1)
    apart (fun q => inside q.1) slots
  let hom : SteinerCubeTransfer.cliqueBlowup T (Fin k) →g B := ⟨f,by
    intro x y h
    rcases h with ⟨same,different⟩ | edge
    · have hxy : x ≠ y := fun eq => different (congrArg Prod.snd eq)
      refine clique (home x.1) (inside x.1 (fit x)) ?_ (fun eq => hxy (f.injective eq))
      rw [same]
      exact inside y.1 (fit y)
    · by_cases same : home x.1=home y.1
      · have hxy : x ≠ y := fun eq => edge.ne (congrArg Prod.fst eq)
        refine clique (home x.1) (inside x.1 (fit x)) ?_ (fun eq => hxy (f.injective eq))
        rw [same]
        exact inside y.1 (fit y)
      · exact cross edge same _ (fit x) _ (fit y)⟩
  exact ⟨hom.toCopy f.injective⟩

end SteinerBlueSlots
