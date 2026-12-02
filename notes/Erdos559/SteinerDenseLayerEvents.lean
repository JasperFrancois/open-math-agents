import notes.Erdos559.SteinerLayerRegularityTransfer
import notes.Erdos559.SteinerDensifierRedSampling

/-!
The useful upper-uniformity, repeated-edge, and densifier estimates hold
on the same first-stage activation of the matching layers.
-/

open Filter Finset SimpleGraph FiniteBernoulli
open scoped Classical Topology
open SteinerLayerCoupling SteinerLayerMultiplicity SteinerLayerUniformRates

namespace SteinerDenseLayerEvents

variable {I J V : Type*} [Fintype V]

structure Good (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (p γ β : ℝ) (m : ℕ) (A : Finset (I × Finset J)) : Prop where
  uniform : SteinerLayerRegularityTransfer.UpperUniform B L A p γ
  repeated : ((repeatedEdges B L A).card:ℝ) ≤ (Fintype.card V:ℝ)^(3/2:ℝ)
  densifier : SteinerDensifierRedSampling.GoodOutcome B L labels p β m A

theorem Good.multiplicity {B : I → J → Finset V} {L : Finset I} {labels : I → Finset J}
    {p γ β : ℝ} {m : ℕ} {A : Finset (I × Finset J)}
    (good : Good B L labels p γ β m A) (e : Sym2 V) : (hits B L A e).card ≤ 5 :=
  (good.densifier.1 e).trans (by decide)

noncomputable def failureMass (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (p γ β : ℝ) (m : ℕ) : ℝ :=
  eventMass (cells L labels) p (fun A => ¬Good B L labels p γ β m A)

theorem failure_union (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    {p γ β : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (m : ℕ) :
    failureMass B L labels p γ β m ≤
      SteinerLayerUniformity.failureMass B L labels p γ +
        eventMass (cells L labels) p (SteinerLayerOverlap.Bad B L) +
        SteinerDensifierRedSampling.failureMass B L labels p β m := by
  let E := cells L labels
  let upperFail (A : Finset (I × Finset J)) := ∃ U W : Finset V, Disjoint U W ∧
    γ*(Fintype.card V:ℝ) ≤ U.card ∧ γ*(Fintype.card V:ℝ) ≤ W.card ∧
      SteinerLayerUniformity.Bad B L p γ U W A
  let overlapFail := SteinerLayerOverlap.Bad B L
  let lowerFail (A : Finset (I × Finset J)) := ¬SteinerDensifierRedSampling.GoodOutcome B L labels p β m A
  have split : failureMass B L labels p γ β m ≤
      eventMass E p (fun A => (upperFail A ∨ overlapFail A) ∨ lowerFail A) := by
    apply event_mono E p0 p1
    intro A _ fails
    by_contra h
    apply fails
    refine ⟨?_,?_,?_⟩
    · intro U W apart uLarge wLarge tooMany
      exact h (Or.inl (Or.inl ⟨U,W,apart,uLarge,wLarge,tooMany⟩))
    · exact le_of_not_gt fun many => h (Or.inl (Or.inr (Or.inl many)))
    · by_contra bad
      exact h (Or.inr bad)
  exact (split.trans (event_or_le E p0 p1 (fun A => upperFail A ∨ overlapFail A) lowerFail)).trans
    (add_le_add (event_or_le E p0 p1 upperFail overlapFail) le_rfl)

theorem failure_tends_to_zero {S : Type*} {l : Filter S} (I J V : S → Type*) [∀ a, Fintype (V a)]
    (B : ∀ a, I a → J a → Finset (V a)) (L : ∀ a, Finset (I a))
    (labels : ∀ a, I a → Finset (J a))
    (matching : ∀ a i, i ∈ L a → ((labels a i : Finset (J a)):Set (J a)).PairwiseDisjoint (B a i))
    {C : ℕ} (C0 : 0 < C) (size : ∀ a i, i ∈ L a → ∀ j ∈ labels a i, (B a i j).card = C)
    (grow : Tendsto (fun a => Fintype.card (V a)) l atTop)
    (m : S → ℕ) {γ β K δ μ : ℝ}
    (γ0 : 0 < γ) (γ1 : γ ≤ 1) (β0 : 0 < β) (K0 : 0 ≤ K) (δ1 : δ < 1/10) (μ0 : 0 < μ)
    (large : ∀ᶠ a in l, μ*(Fintype.card (V a):ℝ) ≤ m a)
    (layerCount : ∀ᶠ a in l, ((L a).card:ℝ) ≤ K*(Fintype.card (V a):ℝ)^(1/2+δ:ℝ)) :
    Tendsto (fun a => failureMass (B a) (L a) (labels a)
      (rate (Fintype.card (V a))) γ β (m a)) l (𝓝 0) := by
  have cuts := SteinerLayerUniformity.lemma519 I J V B L labels matching C0 size grow
    K0 (by linarith : δ < 1/2) γ0 γ1 layerCount
  have overlap := SteinerLayerOverlap.lemma520 I J V B L labels matching grow δ1 layerCount
  have dense := SteinerDensifierRedSampling.usable_whp I J V B L labels matching C0 size grow
    m β0 μ0 K0 δ1 large layerCount
  apply squeeze_zero' (Eventually.of_forall (fun a => event_nonneg _
    (rate_mem (Fintype.card (V a))).1 (rate_mem (Fintype.card (V a))).2 _)) ?_
    (by simpa only [zero_add] using (cuts.add overlap).add dense)
  exact Eventually.of_forall fun a => failure_union (B a) (L a) (labels a)
    (rate_mem _).1 (rate_mem _).2 (m a)

end SteinerDenseLayerEvents
