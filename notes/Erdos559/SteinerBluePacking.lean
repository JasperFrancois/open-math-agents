import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Maximal blue-clique packings and the leftover alternative

The first step of Proposition 6.7 in Draganić–Petrova either packs many
equal-size blue cliques in the test set or deletes a bounded set leaving
no blue clique of that size. The same choice can be made in each disjoint
block before taking a majority of the two outcomes.
-/

open SimpleGraph Finset
open scoped Classical BigOperators

namespace SteinerBluePacking
variable {V I : Type*}

def Packing (B : SimpleGraph V) (W : Finset V) (c : ℕ) (P : Finset (Finset V)) : Prop :=
  (∀ U∈P, U ⊆ W ∧ U.card = c ∧ B.IsClique (U : Set V)) ∧
    (P : Set (Finset V)).PairwiseDisjoint id

theorem union_card {B : SimpleGraph V} {W : Finset V} {c : ℕ} {P : Finset (Finset V)}
    (p : Packing B W c P) : (P.biUnion id).card = P.card*c := by
  rw [Finset.card_biUnion p.2]
  exact Finset.sum_const_nat (fun U h => (p.1 U h).2.1)

theorem pack_or_delete (B : SimpleGraph V) (W : Finset V) (c q : ℕ) (hc : 0<c) :
    (∃ P, Packing B W c P ∧ q ≤ P.card) ∨
    ∃ Z ⊆ W, Z.card ≤ q*c ∧
      ¬∃ U ⊆ W \ Z, U.card = c ∧ B.IsClique (U : Set V) := by
  let choices := (W.powersetCard c).powerset.filter (Packing B W c)
  have empty : ∅ ∈ choices := by simp [choices,Packing,Set.PairwiseDisjoint,Set.Pairwise]
  obtain ⟨P,hP,maximal⟩ := Finset.exists_max_image choices Finset.card ⟨∅,empty⟩
  have fit : Packing B W c P := (Finset.mem_filter.mp hP).2
  by_cases many : q≤P.card
  · exact Or.inl ⟨P,fit,many⟩
  · let Z := P.biUnion id
    have sub : Z ⊆ W := by
      intro x hx
      obtain ⟨U,hU,xU⟩ := Finset.mem_biUnion.mp hx
      exact (fit.1 U hU).1 xU
    refine Or.inr ⟨Z,sub,(union_card fit).trans_le (Nat.mul_le_mul_right c (Nat.le_of_not_ge many)),?_⟩
    rintro ⟨U,whereU,cardU,clique⟩
    have no : Disjoint U Z := Finset.disjoint_left.mpr
      fun _ hu hz => (Finset.mem_sdiff.mp (whereU hu)).2 hz
    have unew : U ∉ P := by
      intro old
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (cardU ▸ hc)
      exact Finset.disjoint_left.mp no hv (Finset.mem_biUnion.mpr ⟨U,old,hv⟩)
    have extend : insert U P ∈ choices := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset ?_
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1)),?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨whereU.trans Finset.sdiff_subset,cardU⟩
      · constructor
        · intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hx
          · exact ⟨whereU.trans Finset.sdiff_subset,cardU,clique⟩
          · exact fit.1 X hx
        · intro X hX Y hY ne
          rcases Finset.mem_insert.mp hX with rfl | hx <;>
            rcases Finset.mem_insert.mp hY with rfl | hy
          · exact (ne rfl).elim
          · exact no.mono_right (fun v hv => Finset.mem_biUnion.mpr ⟨Y,hy,hv⟩)
          · exact no.symm.mono_left (fun v hv => Finset.mem_biUnion.mpr ⟨X,hx,hv⟩)
          · exact fit.2 hx hy ne
    have contra := maximal (insert U P) extend
    rw [Finset.card_insert_of_notMem unew] at contra
    omega

/-- Either there are many blue pieces in the disjoint blocks, or at least
half the blocks have a small deletion leaving a blue-clique-free remainder. -/
theorem majority (B : SimpleGraph V) (J : Finset I) (W : I → Finset V)
    (disj : (J : Set I).PairwiseDisjoint W) (c q : ℕ) (hc : 0<c) :
    (∃ P, Packing B (J.biUnion W) c P ∧ q*J.card ≤ 2*P.card ∧
        ∀ A∈P, ∃ i∈J, A ⊆ W i) ∨
    (∃ K ⊆ J, J.card ≤ 2*K.card ∧ ∀ i∈K, ∃ Z ⊆ W i, Z.card ≤ q*c ∧
      ¬∃ A ⊆ W i \ Z, A.card=c ∧ B.IsClique (A : Set V)) := by
  let eligible (i : I) := ∃ P, Packing B (W i) c P ∧ q ≤ P.card
  let yes := J.filter eligible
  let no := J.filter fun i => ¬eligible i
  have count : yes.card+no.card=J.card := Finset.card_filter_add_card_filter_not _
  by_cases large : J.card ≤ 2*yes.card
  · have pick (i : I) : ∃ P : Finset (Finset V), i∈yes → Packing B (W i) c P ∧ q ≤ P.card := by
      by_cases good : i∈yes
      · obtain ⟨P,props⟩ := (Finset.mem_filter.mp good).2
        exact ⟨P,fun _ => props⟩
      · exact ⟨∅,fun h => (good h).elim⟩
    choose P property using pick
    let pool := yes.biUnion P
    have parts (i) (hi : i∈yes) : i∈J := (Finset.mem_filter.mp hi).1
    have disjParts : (yes : Set I).PairwiseDisjoint P := by
      intro i hi j hj ne
      apply Finset.disjoint_left.mpr
      intro A ai aj
      have positive : 0<A.card := by rw [(property i hi).1.1 A ai |>.2.1]; exact hc
      obtain ⟨v,hv⟩ := Finset.card_pos.mp positive
      exact Finset.disjoint_left.mp (disj (parts i hi) (parts j hj) ne)
        ((property i hi).1.1 A ai |>.1 hv) ((property j hj).1.1 A aj |>.1 hv)
    have atleast : q*yes.card ≤ pool.card := calc
      _ = ∑ _i∈yes,q := by simp [Nat.mul_comm]
      _ ≤ ∑ i∈yes,(P i).card := Finset.sum_le_sum (fun i hi => (property i hi).2)
      _ = _ := (Finset.card_biUnion disjParts).symm
    have pooled : q*J.card ≤ 2*pool.card := calc
      _ ≤ q*(2*yes.card) := Nat.mul_le_mul_left _ large
      _ = 2*(q*yes.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 atleast
    refine Or.inl ⟨pool,⟨?_,?_⟩,pooled,?_⟩
    · intro A hA
      obtain ⟨i,hi,ai⟩ := Finset.mem_biUnion.mp hA
      obtain ⟨sub,sz,clique⟩ := (property i hi).1.1 A ai
      exact ⟨fun v hv => Finset.mem_biUnion.mpr ⟨i,parts i hi,sub hv⟩,sz,clique⟩
    · intro A hA U hU ne
      obtain ⟨i,hi,ai⟩ := Finset.mem_biUnion.mp hA
      obtain ⟨j,hj,uj⟩ := Finset.mem_biUnion.mp hU
      by_cases ij : i=j
      · subst j
        exact (property i hi).1.2 ai uj ne
      · exact (disj (parts i hi) (parts j hj) ij).mono
          ((property i hi).1.1 A ai |>.1) ((property j hj).1.1 U uj |>.1)
    · intro A hA
      obtain ⟨i,hi,ai⟩ := Finset.mem_biUnion.mp hA
      exact ⟨i,parts i hi,(property i hi).1.1 A ai |>.1⟩
  · refine Or.inr ⟨no,Finset.filter_subset ..,by omega,?_⟩
    intro i hi
    rcases pack_or_delete B (W i) c q hc with packed | trimmed
    · exact ((Finset.mem_filter.mp hi).2 packed).elim
    · exact trimmed

end SteinerBluePacking
