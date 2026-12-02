import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.EquivFin

/-!
# Monochromatic subcliques in many matching fibres

Take an equal-size monochromatic subclique in each complete two-coloured
fibre. A single colour then supplies the choices on at least half the
indices. This is the opening of the proof of Theorem 6.3 in
Draganić–Petrova, https://arxiv.org/abs/2207.05048.
-/

open SimpleGraph Finset
open scoped Classical

namespace SteinerRamseyFibres

theorem one {V : Type*} (R B : SimpleGraph V) (W : Finset V) (t : ℕ)
    (room : (t+t).choose t ≤ W.card)
    (complete : ∀ ⦃x y⦄, x∈W → y∈W → x≠y → R.Adj x y ∨ B.Adj x y) :
    ∃ C ⊆ W, C.card=t ∧ (R.IsClique (C : Set V) ∨ B.IsClique (C : Set V)) := by
  let e : ↥W ≃ Fin W.card := Fintype.equivFinOfCardEq (Fintype.card_coe W)
  let f : Fin W.card ↪ V := e.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let colour (P : Finset (Fin W.card)) := decide (∃ i∈P,∃ j∈P,R.Adj (f i) (f j))
  have inW (i) : f i∈W := (e.symm i).property
  have pairRed {i j : Fin W.card} (red : colour {i,j}=true) : R.Adj (f i) (f j) := by
    obtain ⟨a,ha,b,hb,ab⟩ := of_decide_eq_true red
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with ai | aj <;> rcases hb with bi | bj
    · rw [ai,bi] at ab
      exact (ab.ne rfl).elim
    · rwa [ai,bj] at ab
    · rw [aj,bi] at ab
      exact ab.symm
    · rw [aj,bj] at ab
      exact (ab.ne rfl).elim
  have pairBlue {i j : Fin W.card} (ij : i≠j) (blue : colour {i,j}=false) :
      B.Adj (f i) (f j) := by
    apply (complete (inW i) (inW j) (fun h => ij (f.injective h))).resolve_left
    intro red
    have contrary : colour {i,j}=true := decide_eq_true
      ⟨i,Finset.mem_insert_self _ _,j,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),red⟩
    rw [blue] at contrary
    contradiction
  have large : (t+t).choose t ≤ (Finset.univ : Finset (Fin W.card)).card := by simpa using room
  have Ramsey := Combinatorics.Diagonal.hasRamseyProperty_choose t t colour Finset.univ large
  have lift (S : Finset (Fin W.card)) (sc : S.card=t) :
      S.map f ⊆ W ∧ (S.map f).card=t :=
    ⟨fun _ h => by obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h; exact inW i,
      (Finset.card_map _).trans sc⟩
  rcases Ramsey with ⟨S,_,sc,blue⟩ | ⟨S,_,sc,red⟩
  · refine ⟨S.map f,(lift S sc).1,(lift S sc).2,Or.inr ?_⟩
    intro x hx y hy xy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    have diff : i≠j := fun e => xy (congrArg f e)
    exact pairBlue diff (blue {i,j} (by simp [Finset.insert_subset_iff,hi,hj])
      (Finset.card_pair diff))
  · refine ⟨S.map f,(lift S sc).1,(lift S sc).2,Or.inl ?_⟩
    intro x hx y hy xy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    have diff : i≠j := fun e => xy (congrArg f e)
    exact pairRed (red {i,j} (by simp [Finset.insert_subset_iff,hi,hj])
      (Finset.card_pair diff))

theorem majority {I V : Type*} (U : Finset I) (R B : SimpleGraph V) (W : I → Finset V)
    (t : ℕ) (large : ∀ i∈U, (t+t).choose t ≤ (W i).card)
    (complete : ∀ i∈U, ∀ ⦃x y⦄, x∈W i → y∈W i → x≠y → R.Adj x y ∨ B.Adj x y) :
    ∃ U' ⊆ U, U.card ≤ 2*U'.card ∧
      ∃ C : I → Finset V, (∀ i∈U', C i ⊆ W i ∧ (C i).card=t) ∧
        ((∀ i∈U', R.IsClique (C i : Set V)) ∨ ∀ i∈U', B.IsClique (C i : Set V)) := by
  have existsC (i : I) : ∃ C : Finset V, i∈U →
      C ⊆ W i ∧ C.card=t ∧ (R.IsClique (C : Set V) ∨ B.IsClique (C : Set V)) := by
    by_cases inside : i∈U
    · obtain ⟨C,sub,sz,mono⟩ := one R B (W i) t (large i inside) (complete i inside)
      exact ⟨C,fun _ => ⟨sub,sz,mono⟩⟩
    · exact ⟨∅,fun h => (inside h).elim⟩
  choose C properties using existsC
  let U₀ := U.filter fun i => R.IsClique (C i : Set V)
  let U₁ := U.filter fun i => ¬ R.IsClique (C i : Set V)
  have counts : U₀.card+U₁.card=U.card := Finset.card_filter_add_card_filter_not _
  by_cases many : U.card ≤ 2*U₀.card
  · exact ⟨U₀,Finset.filter_subset ..,many,C,
      fun i hi => ⟨(properties i (Finset.mem_filter.mp hi).1).1,(properties i (Finset.mem_filter.mp hi).1).2.1⟩,
      Or.inl (fun _ hi => (Finset.mem_filter.mp hi).2)⟩
  · exact ⟨U₁,Finset.filter_subset ..,by omega,C,
      fun i hi => ⟨(properties i (Finset.mem_filter.mp hi).1).1,(properties i (Finset.mem_filter.mp hi).1).2.1⟩,
      Or.inr (fun i hi => (properties i (Finset.mem_filter.mp hi).1).2.2.resolve_left
        (Finset.mem_filter.mp hi).2)⟩

end SteinerRamseyFibres
