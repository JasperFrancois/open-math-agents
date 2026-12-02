import notes.Erdos559.SteinerBernoulliMarkers
import notes.Erdos559.SteinerLayerThinning
import notes.Erdos559.SteinerMultipleExposure

/-!
# Common neighborhoods of disjoint anchor sets

For each vertex outside all the anchors, the candidate edge stars are
disjoint independent trials. Distinct outside vertices use disjoint
trials as well. This gives the exact common-neighborhood count law
used in Lemma 3.1 of Conlon, Nenadov and Trujić
(https://arxiv.org/abs/2110.01897).
-/

open Finset SimpleGraph FiniteBernoulli SteinerBernoulliMarkers
open scoped BigOperators Classical

namespace SteinerCommonNeighborhoods

variable {V : Type*}

noncomputable def star (x : V) (S : Finset V) : Finset (Sym2 V) :=
  S.image (fun y => s(x,y))

theorem star_card (x : V) (S : Finset V) : (star x S).card = S.card := by
  apply Finset.card_image_of_injective
  intro u v eq
  rcases Sym2.eq_iff.mp eq with h | h
  · exact h.2
  · exact h.2.trans h.1

theorem star_pairwise (x : V) (P : Finset (Finset V))
    (disj : (P : Set (Finset V)).PairwiseDisjoint id) :
    (P : Set (Finset V)).PairwiseDisjoint (star x) := by
  intro S s T t ne
  apply Finset.disjoint_left.mpr
  intro e hS hT
  obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp hS
  obtain ⟨v,hv,eq'⟩ := Finset.mem_image.mp hT
  have same : u = v := by
    rcases Sym2.eq_iff.mp (eq.trans eq'.symm) with h | h
    · exact h.2
    · exact h.2.trans h.1
  exact Finset.disjoint_left.mp (disj s t ne) hu (same.symm ▸ hv)

noncomputable def row (P : Finset (Finset V)) (x : V) : Finset (Sym2 V) :=
  P.biUnion (star x)

noncomputable def outside [Fintype V] (P : Finset (Finset V)) : Finset V :=
  Finset.univ \ P.biUnion id

theorem outside_card [Fintype V] (P : Finset (Finset V))
    (disj : (P : Set (Finset V)).PairwiseDisjoint id)
    (d : ℕ) (size : ∀ S ∈ P, S.card = d) :
    (outside P).card = Fintype.card V - P.card*d := by
  have union : (P.biUnion id).card = P.card*d := by
    rw [Finset.card_biUnion disj]
    exact Finset.sum_const_nat size
  rw [outside,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,union]

theorem row_pairwise [Fintype V] (P : Finset (Finset V)) :
    ((outside P : Finset V) : Set V).PairwiseDisjoint (row P) := by
  intro x hx y hy ne
  apply Finset.disjoint_left.mpr
  intro e xe ye
  obtain ⟨S,hS,z⟩ := Finset.mem_biUnion.mp xe
  obtain ⟨T,hT,w⟩ := Finset.mem_biUnion.mp ye
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp z
  obtain ⟨b,hb,eq'⟩ := Finset.mem_image.mp w
  rcases (Sym2.eq_iff.mp (eq.trans eq'.symm)) with direct | swap
  · exact ne direct.1
  · exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_biUnion.mpr ⟨T,hT,swap.1.symm ▸ hb⟩)

theorem row_edges [Fintype V] (P : Finset (Finset V)) {x : V} (hx : x ∈ outside P) :
    row P x ⊆ (⊤ : SimpleGraph V).edgeFinset := by
  intro e he
  obtain ⟨S,hS,h⟩ := Finset.mem_biUnion.mp he
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
  apply SimpleGraph.mem_edgeFinset.mpr
  change x ≠ y
  intro eq
  exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨S,hS,eq.symm ▸ hy⟩)

def hit (P : Finset (Finset V)) (x : V) (D : Finset (Sym2 V)) : Prop :=
  ∃ S ∈ P, star x S ⊆ D

theorem hit_law (P : Finset (Finset V)) (x : V)
    (disj : (P : Set (Finset V)).PairwiseDisjoint id)
    (d : ℕ) (size : ∀ S ∈ P, S.card = d) (p : ℝ) :
    eventMass (row P x) p (hit P x) = 1-(1-p^d)^P.card := by
  let test (S : Finset V) (A : Finset (Sym2 V)) := A = star x S
  have probs (S : Finset V) (hS : S ∈ P) : eventMass (star x S) p (test S) = p^d := by
    dsimp [test]
    rw [SteinerLayerThinning.singleton_event, if_pos Finset.Subset.rfl]
    simp [mass,star_card,size S hS]
  have equivalence (A : Finset (Sym2 V)) :
      hit P x A ↔ (marked P (star x) test A).Nonempty := by
    constructor
    · rintro ⟨S,hS,full⟩
      exact ⟨S,(marked_iff P (star x) test A).mpr ⟨hS,Finset.inter_eq_right.mpr full⟩⟩
    · rintro ⟨S,inSet⟩
      obtain ⟨hS,full⟩ := (marked_iff P (star x) test A).mp inSet
      exact ⟨S,hS,full ▸ Finset.inter_subset_left⟩
  have changeEvent : (hit P x) = fun D => (marked P (star x) test D).Nonempty :=
    funext fun A => propext (equivalence A)
  rw [changeEvent]
  change eventMass (P.biUnion (star x)) p _ = _
  rw [event_constant P (star x) (star_pairwise x P disj) test p (p^d) probs]
  refine Eq.trans ?_ (@SteinerMultipleExposure.sum_nonempty (Finset V) (Classical.decEq _) P (p^d))
  unfold eventMass
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : A.Nonempty <;> simp only [h, if_true, if_false]

noncomputable def covered [Fintype V] (G : SimpleGraph V) (P : Finset (Finset V)) : Finset V :=
  (outside P).filter fun x => ∃ S ∈ P, ∀ y ∈ S, G.Adj x y

theorem covered_iff [Fintype V] (G : SimpleGraph V) (P : Finset (Finset V)) {x : V} :
    x ∈ covered G P ↔ x ∈ outside P ∧ ∃ S ∈ P, ∀ y ∈ S, G.Adj x y := Finset.mem_filter

theorem mark_covered [Fintype V] (P : Finset (Finset V)) (D : Finset (Sym2 V)) :
    marked (outside P) (row P) (hit P) D = covered (fromEdgeSet (D : Set (Sym2 V))) P := by
  ext x
  rw [marked_iff,covered_iff]
  apply and_congr_right
  intro hx
  constructor
  · rintro ⟨S,hS,full⟩
    refine ⟨S,hS,fun y hy => ⟨?_,?_⟩⟩
    · exact (Finset.mem_inter.mp (full (Finset.mem_image_of_mem _ hy))).1
    · intro same
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨S,hS,same.symm ▸ hy⟩)
  · rintro ⟨S,hS,all⟩
    refine ⟨S,hS,?_⟩
    intro e he
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_inter.mpr ⟨(all y hy).1,Finset.mem_biUnion.mpr ⟨S,hS,he⟩⟩

/-- An arbitrary event on the covered outside vertices has exactly
the stated Bernoulli law, with no asymptotic approximation. -/
theorem covered_law [Fintype V] (P : Finset (Finset V))
    (disj : (P : Set (Finset V)).PairwiseDisjoint id)
    (d : ℕ) (size : ∀ S ∈ P, S.card = d) (p : ℝ) (Q : Finset V → Prop) :
    eventMass (⊤ : SimpleGraph V).edgeFinset p (fun A => Q (covered (fromEdgeSet (A : Set (Sym2 V))) P)) =
      eventMass (outside P) (1-(1-p^d)^P.card) Q := by
  let U := (outside P).biUnion (row P)
  have incl : U ⊆ (⊤ : SimpleGraph V).edgeFinset :=
    Finset.biUnion_subset.mpr fun _ h => row_edges P h
  let mark := fun A => marked (outside P) (row P) (hit P) A
  simp_rw [← mark_covered]
  calc
    _ = eventMass (⊤ : SimpleGraph V).edgeFinset p (fun A => Q (mark (A ∩ U))) := by
      simp only [mark, U, marked_restrict]
    _ = eventMass U p (fun A => Q (mark A)) :=
      BernoulliRestriction.restrict_event _ U incl p (fun A => Q (mark A))
    _ = _ := event_constant (outside P) (row P) (row_pairwise P) (hit P) p _
      (fun x _ => hit_law P x disj d size p) Q

end SteinerCommonNeighborhoods
