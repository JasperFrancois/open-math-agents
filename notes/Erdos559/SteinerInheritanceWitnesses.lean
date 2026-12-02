import notes.Erdos559.SteinerBernoulliMarkers
import notes.Erdos559.SteinerLayerThinning

/-!
# Disjoint witnesses for failures of neighborhood inheritance

A maximal disjoint family of bad anchors gives a small vertex cover.
If the cover would be too large, a prescribed number of disjoint
witnesses can be extracted, and independent edge exposures bound
the probability of seeing a witness from every member of that family.
-/

open Finset FiniteBernoulli SteinerBernoulliMarkers
open scoped BigOperators Classical

namespace SteinerInheritanceWitnesses

variable {I V E K : Type*}

theorem extract_family (S : Finset I) (anchors : I → Finset V) (X : Finset V) (d m : ℕ)
    (within : ∀ i ∈ S, anchors i ⊆ X)
    (nonempty : ∀ i ∈ S, (anchors i).Nonempty)
    (size : ∀ i ∈ S, (anchors i).card ≤ d)
    (noCover : ∀ B ⊆ X, B.card ≤ d*m → ∃ i ∈ S, Disjoint (anchors i) B) :
    ∃ J ⊆ S, J.card=m+1 ∧ (J : Set I).PairwiseDisjoint anchors := by
  let okay (J : Finset I) := (J : Set I).PairwiseDisjoint anchors
  let families := S.powerset.filter okay
  have empty : ∅ ∈ families := by simp [families,okay,Set.PairwiseDisjoint,Set.Pairwise]
  obtain ⟨J,hJ,maximal⟩ := Finset.exists_max_image families Finset.card ⟨∅,empty⟩
  obtain ⟨power,apart⟩ := Finset.mem_filter.mp hJ
  have sub : J ⊆ S := Finset.mem_powerset.mp power
  let B := J.biUnion anchors
  have BX : B ⊆ X := Finset.biUnion_subset.mpr fun i hi => within i (sub hi)
  have spare : m+1 ≤ J.card := by
    by_contra! h
    have cap : B.card ≤ d*m := by
      calc
        _ ≤ J.card*d := Finset.card_biUnion_le_card_mul _ _ _ (fun i hi => size i (sub hi))
        _ ≤ m*d := Nat.mul_le_mul_right _ (by omega)
        _ = _ := Nat.mul_comm ..
    obtain ⟨i,hi,disj⟩ := noCover B BX cap
    have fresh : i ∉ J := by
      intro inJ
      obtain ⟨x,hx⟩ := nonempty i hi
      exact Finset.disjoint_left.mp disj hx (Finset.mem_biUnion.mpr ⟨i,inJ,hx⟩)
    have canAdd : insert i J ∈ families := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi sub),?_⟩
      intro u hu v hv diff
      change u ∈ insert i J at hu
      change v ∈ insert i J at hv
      rcases Finset.mem_insert.mp hu with left | left <;> rcases Finset.mem_insert.mp hv with right | right
      · exact (diff (left.trans right.symm)).elim
      · subst u
        exact disj.mono Finset.Subset.rfl (fun x hx => Finset.mem_biUnion.mpr ⟨v,right,hx⟩)
      · subst v
        exact disj.symm.mono (fun x hx => Finset.mem_biUnion.mpr ⟨u,left,hx⟩) Finset.Subset.rfl
      · exact apart left right diff
    have le := maximal (insert i J) canAdd
    rw [Finset.card_insert_of_notMem fresh] at le
    omega
  obtain ⟨K,subK,card⟩ := Finset.exists_subset_card_eq spare
  exact ⟨K,subK.trans sub,card,fun _ hu _ hv diff => apart (subK hu) (subK hv) diff⟩

theorem contains_event [DecidableEq E] (all required : Finset E) (sub : required ⊆ all) (p : ℝ) :
    eventMass all p (fun D => required ⊆ D) = p^required.card := by
  calc
    _ = eventMass all p (fun D => D ∩ required = required) := by
      congr 1
      funext D
      exact propext (Finset.inter_eq_right.symm)
    _ = eventMass required p (fun D => D = required) :=
      BernoulliRestriction.restrict_event all required sub p (fun D => D = required)
    _ = _ := by
      rw [SteinerLayerThinning.singleton_event, if_pos Finset.Subset.rfl]
      simp [mass]

theorem independent_tests [DecidableEq E] (all : Finset E) (J : Finset I)
    (part : I → Finset E) (contained : J.biUnion part ⊆ all)
    (disj : (J : Set I).PairwiseDisjoint part) (test : I → Finset E → Prop) (p : ℝ) :
    eventMass all p (fun D => ∀ i ∈ J, test i (D ∩ part i)) =
      ∏ i ∈ J, eventMass (part i) p (test i) := by
  have eq (D : Finset E) : marked J part test D = J ↔ ∀ i ∈ J, test i (D ∩ part i) := by
    constructor
    · intro markedEq i hi
      exact ((marked_iff J part test D).mp (markedEq.symm ▸ hi)).2
    · intro tests
      apply Finset.Subset.antisymm (Finset.filter_subset ..)
      intro i hi
      exact (marked_iff J part test D).mpr ⟨hi,tests i hi⟩
  calc
    _ = eventMass all p (fun D => marked J part test (D ∩ J.biUnion part) = J) := by
      congr 1
      funext D
      rw [marked_restrict]
      exact propext (eq D).symm
    _ = eventMass (J.biUnion part) p (fun D => marked J part test D = J) :=
      BernoulliRestriction.restrict_event all (J.biUnion part) contained p (fun D => marked J part test D = J)
    _ = _ := by
      rw [point_law J part disj test p J Finset.Subset.rfl]
      exact Finset.prod_congr rfl fun i hi => if_pos hi

theorem witness_product [DecidableEq E] (all : Finset E) (J : Finset I) (part : I → Finset E)
    (contained : J.biUnion part ⊆ all) (disj : (J : Set I).PairwiseDisjoint part)
    (family : I → Finset K) (edges : I → K → Finset E) (size : I → ℕ)
    (edgeSub : ∀ i ∈ J, ∀ b ∈ family i, edges i b ⊆ part i)
    (edgeSize : ∀ i ∈ J, ∀ b ∈ family i, (edges i b).card = size i)
    {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    eventMass all p (fun D => ∀ i ∈ J, ∃ b ∈ family i, edges i b ⊆ D) ≤
      ∏ i ∈ J, ((family i).card : ℝ)*p^(size i) := by
  let test (i : I) (D : Finset E) := ∃ b ∈ family i, edges i b ⊆ D
  have equivalence (D : Finset E) :
      (∀ i ∈ J, ∃ b ∈ family i, edges i b ⊆ D) ↔ ∀ i ∈ J, test i (D ∩ part i) := by
    constructor
    · intro all i hi
      obtain ⟨b,hb,h⟩ := all i hi
      exact ⟨b,hb,Finset.subset_inter h (edgeSub i hi b hb)⟩
    · intro all i hi
      obtain ⟨b,hb,h⟩ := all i hi
      exact ⟨b,hb,h.trans Finset.inter_subset_left⟩
  have chosen : (fun D => ∀ i ∈ J, ∃ b ∈ family i, edges i b ⊆ D) =
      fun D => ∀ i ∈ J, test i (D ∩ part i) := funext fun D => propext (equivalence D)
  rw [chosen, independent_tests all J part contained disj test p]
  apply Finset.prod_le_prod (fun i _ => event_nonneg _ p0 p1 (test i))
  intro i hi
  calc
    _ ≤ ∑ b ∈ family i, eventMass (part i) p (fun D => edges i b ⊆ D) :=
      FiniteBernoulli.union_bound (part i) p0 p1 _ _
    _ = ∑ _b ∈ family i, p^(size i) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [contains_event _ _ (edgeSub i hi b hb),edgeSize i hi b hb]
    _ = _ := by simp

end SteinerInheritanceWitnesses
