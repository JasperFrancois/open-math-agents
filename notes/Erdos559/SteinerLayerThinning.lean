import notes.Erdos559.SteinerSampling
import notes.Erdos559.SteinerDegreeConcentration

/-!
# Thinning eligible edge pools

In Definition 5.16 of Draganić and Petrova, whole complete bipartite pieces
are activated, then thinned within each active piece. This module gives the
exact outcome law for an arbitrary finite family of disjoint edge pools. An
ambient Bernoulli exposure restricted to eligible edges has the same point
masses, including the zero mass of outcomes containing an ineligible edge.
Source: https://arxiv.org/abs/2207.05048.
-/

open Finset FiniteBernoulli BlockThinning
open scoped Classical
namespace SteinerLayerThinning
variable {E J : Type*} [DecidableEq E]

noncomputable def pieceMass (cells : Finset J) (part : J → Finset E) (D : Finset E) (p q : ℝ) : ℝ :=
  if D ⊆ cells.biUnion part then
    ∑ A ∈ cells.powerset,
      (∏ i ∈ A, p * condMass (part i) (D ∩ part i) q) *
      ∏ i ∈ cells \ A, (if D ∩ part i = ∅ then 1-p else 0)
  else 0

theorem piece_law (cells : Finset J) (part : J → Finset E)
    (disj : (cells : Set J).PairwiseDisjoint part) (D : Finset E) {p q : ℝ}
    (hp : 0 < p) (active : ∀ i ∈ cells, activeProb (part i) q = p) :
    pieceMass cells part D p q =
      if D ⊆ cells.biUnion part then mass (cells.biUnion part) D q else 0 := by
  classical
  by_cases sub : D ⊆ cells.biUnion part
  · rw [pieceMass, if_pos sub, if_pos sub, ← Finset.prod_add]
    refine Eq.trans (Finset.prod_congr rfl (g := fun i => mass (part i) (D ∩ part i) q) ?_)
      (mass_block_product cells part disj D sub q)
    intro i hi
    rw [← active i hi, add_comm]
    exact mix_recovers _ _ _ ((active i hi) ▸ hp)
  · simp [pieceMass,sub]

theorem singleton_event (U D : Finset E) (q : ℝ) :
    eventMass U q (fun F => F=D) = if D ⊆ U then mass U D q else 0 := by
  classical
  unfold eventMass
  by_cases sub : D ⊆ U
  · rw [if_pos sub, Finset.sum_eq_single D]
    · simp
    · intro A _ h; simp [h]
    · intro h; exact (h (Finset.mem_powerset.mpr sub)).elim
  · rw [if_neg sub]
    apply Finset.sum_eq_zero
    intro A hA
    have ne : A ≠ D := fun eq => sub (eq ▸ Finset.mem_powerset.mp hA)
    simp [ne]

theorem restricted_law (U : Finset E) (cells : Finset J) (part : J → Finset E)
    (inside : cells.biUnion part ⊆ U) (disj : (cells : Set J).PairwiseDisjoint part)
    (D : Finset E) {p q : ℝ} (hp : 0<p) (active : ∀ i∈cells, activeProb (part i) q=p) :
    eventMass U q (fun S => S ∩ cells.biUnion part = D) = pieceMass cells part D p q := by
  rw [BernoulliRestriction.restrict_event U _ inside q (fun F => F=D),
    singleton_event, piece_law cells part disj D hp active]

/-- Equality for every event on the restricted outcome, which allows the outcome
to be mapped, for example by forgetting layer indices and taking a union. -/
theorem restrict_pushforward (U : Finset E) (cells : Finset J) (part : J → Finset E)
    (inside : cells.biUnion part ⊆ U) (disj : (cells : Set J).PairwiseDisjoint part)
    (P : Finset E → Prop) {p q : ℝ} (hp : 0<p) (active : ∀ i∈cells, activeProb (part i) q=p) :
    eventMass U q (fun S => P (S ∩ cells.biUnion part)) =
      ∑ D ∈ (cells.biUnion part).powerset, if P D then pieceMass cells part D p q else 0 := by
  classical
  rw [BernoulliRestriction.restrict_event U _ inside q P]
  unfold eventMass
  apply Finset.sum_congr rfl
  intro D hD
  rw [piece_law cells part disj D hp active, if_pos (Finset.mem_powerset.mp hD)]

end SteinerLayerThinning
