import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-!
# Counting distinct supports for labelled transversals

In a finite ground set, let each of `r` labels have at least `d` allowed cells.
At least `choose(d,r)` distinct sets of `r` cells can be assigned bijectively
to the labels, respecting all allowed-cell constraints. This is the finite
transversal estimate used for the cell choices in Claim 6 of the proof of
Lemma 5.22 of Draganić and Petrova (https://arxiv.org/abs/2207.05048).

The proof counts inclusions between admissible supports of consecutive sizes.
Every admissible `k`-support has at least `d-k` extensions for the next label;
a `(k+1)`-support can contain at most `k+1` different `k`-supports.
-/

open Finset
open scoped Classical

namespace SteinerTransversalCount
variable {V : Type*}

def HasTransversal {r : ℕ} (allowed : Fin r → Finset V) (S : Finset V) : Prop :=
  ∃ e : Fin r ≃ ↥S, ∀ i, (e i).val ∈ allowed i

noncomputable def supports {r : ℕ} (T : Finset V) (allowed : Fin r → Finset V) :
    Finset (Finset V) :=
  (T.powersetCard r).filter (HasTransversal allowed)

theorem mem_supports {r : ℕ} {T S : Finset V} {allowed : Fin r → Finset V} :
    S ∈ supports T allowed ↔ S ⊆ T ∧ S.card = r ∧ HasTransversal allowed S := by
  simp only [supports,Finset.mem_filter,Finset.mem_powersetCard,and_assoc]

/-- Add a fresh cell for label zero, shifting the previous labels by one. -/
theorem extend {r : ℕ} (allowed : Fin (r+1) → Finset V) (S : Finset V) {x : V}
    (valid : HasTransversal (fun i : Fin r => allowed i.succ) S)
    (fresh : x ∉ S) (ok : x ∈ allowed 0) : HasTransversal allowed (insert x S) := by
  classical
  obtain ⟨e,good⟩ := valid
  let f : Fin (r+1) → V := Fin.cons x (fun i => (e i).val)
  have oldinj : Function.Injective (fun i : Fin r => (e i).val) :=
    fun _ _ h => e.injective (Subtype.ext h)
  have inj : Function.Injective f := Fin.cons_injective_iff.mpr ⟨by
    rintro ⟨j,hj⟩
    exact fresh (hj ▸ (e j).property),oldinj⟩
  have inside (i : Fin (r+1)) : f i ∈ insert x S := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (e j).property
  let g : Fin (r+1) → ↥(insert x S) := fun i => ⟨f i,inside i⟩
  have bij : Function.Bijective g := by
    refine ⟨fun _ _ h => inj (congrArg Subtype.val h), ?_⟩
    rintro ⟨y,hy⟩
    rcases Finset.mem_insert.mp hy with eq | old
    · exact ⟨0, Subtype.ext eq.symm⟩
    · obtain ⟨j,hj⟩ := e.surjective ⟨y,old⟩
      exact ⟨j.succ, Subtype.ext (congrArg (fun z : ↥S => z.val) hj)⟩
  refine ⟨Equiv.ofBijective g bij, ?_⟩
  intro i
  change f i ∈ allowed i
  exact Fin.cases ok (fun j => good j) i

theorem choose_le_transversal_card {r d : ℕ} (T : Finset V) (allowed : Fin r → Finset V)
    (sub : ∀ i, allowed i ⊆ T) (size : ∀ i, d ≤ (allowed i).card) :
    d.choose r ≤ (supports T allowed).card := by
  classical
  induction r with
  | zero =>
    have empty : HasTransversal allowed ∅ :=
      ⟨Fintype.equivOfCardEq (by simp), fun i => Fin.elim0 i⟩
    have mem : ∅ ∈ supports T allowed := mem_supports.mpr ⟨Finset.empty_subset _,rfl,empty⟩
    simpa using Finset.card_pos.mpr ⟨∅,mem⟩
  | succ r ih =>
    let tail := fun i : Fin r => allowed i.succ
    let small := supports T tail
    let large := supports T allowed
    let rel := fun S U : Finset V => S ⊆ U
    have enough : d.choose r ≤ small.card := ih tail (fun i => sub i.succ) (fun i => size i.succ)
    have extensions (S : Finset V) (hS : S ∈ small) :
        d-r ≤ (large.bipartiteAbove rel S).card := by
      obtain ⟨inT,sz,transv⟩ := mem_supports.mp hS
      have count : d-r ≤ (allowed 0 \ S).card := by
        have h := Finset.card_le_card_sdiff_add_card (s:=allowed 0) (t:=S)
        have sd := size 0
        omega
      refine count.trans (Finset.card_le_card_of_injOn (fun x => insert x S) ?_ ?_)
      · intro x hx
        obtain ⟨ax,nx⟩ := Finset.mem_sdiff.mp hx
        apply (Finset.mem_bipartiteAbove rel).mpr
        refine ⟨mem_supports.mpr ⟨Finset.insert_subset (sub 0 ax) inT, ?_, extend allowed S transv nx ax⟩,
          Finset.subset_insert x S⟩
        rw [Finset.card_insert_of_notMem nx,sz]
      · intro x hx y _ eq
        change insert x S = insert y S at eq
        have hxy : x ∈ insert y S := eq ▸ Finset.mem_insert_self x S
        exact (Finset.mem_insert.mp hxy).resolve_right (Finset.mem_sdiff.mp hx).2
    have predecessors (U : Finset V) (hU : U ∈ large) :
        (small.bipartiteBelow rel U).card ≤ r+1 := by
      have inc : small.bipartiteBelow rel U ⊆ U.powersetCard r := by
        intro S h
        obtain ⟨hs,subU⟩ := (Finset.mem_bipartiteBelow rel).mp h
        exact Finset.mem_powersetCard.mpr ⟨subU,(mem_supports.mp hs).2.1⟩
      calc
        _ ≤ _ := Finset.card_le_card inc
        _ = _ := by rw [Finset.card_powersetCard, (mem_supports.mp hU).2.1, Nat.choose_succ_self_right]
    have doubleCount := Finset.card_mul_le_card_mul rel extensions predecessors
    have recurrence := Nat.choose_succ_right_eq d r
    have product : d.choose (r+1) * (r+1) ≤ large.card * (r+1) := calc
      _ = _ := recurrence
      _ ≤ small.card*(d-r) := Nat.mul_le_mul_right _ enough
      _ ≤ _ := doubleCount
    exact Nat.le_of_mul_le_mul_right product (Nat.succ_pos r)

end SteinerTransversalCount
