import notes.Erdos559.SteinerLayerOverlap
import notes.Erdos559.SteinerDensifierLower

/-!
# Simultaneously usable matching-layer samples

In the final counting step of Lemma 5.22 of Draganić and Petrova
(https://arxiv.org/abs/2207.05048), the red-density deduction uses two
properties of the uncoloured host. Every edge occurs in at most four layers,
by the overlap estimate of Lemma 5.20, and every qualifying pair of covered
sets in every layer satisfies the lower edge-count bound.

Under the paper's layer growth assumption with `δ<1/10`, the probability of
failure of this conjunction tends to zero. No independence between the two
failures is required. The conclusion controls choices made after the sample,
and supplies the host assumptions for the separate deterministic red-edge
argument.
-/

open Filter FiniteBernoulli SteinerLayerCoupling SteinerLayerMultiplicity SteinerLayerUniformRates
open scoped Classical Topology

namespace SteinerDensifierRedSampling
variable {I J V : Type*} [Fintype V]

def GoodOutcome (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (p β : ℝ) (m : ℕ) (A : Finset (I × Finset J)) : Prop :=
  (∀ e : Sym2 V, (hits B L A e).card ≤ 4) ∧
  ∀ i∈L, ∀ U W : Finset V, Disjoint U W → SteinerDensifierLower.Qualifies B labels i β m U W →
    ¬SteinerDensifierLower.Bad B p β m i U W A

noncomputable def failureMass (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (p β : ℝ) (m : ℕ) : ℝ :=
  eventMass (cells L labels) p (fun A => ¬GoodOutcome B L labels p β m A)

/-- A union bound on the same underlying sample; no repeated-edge-count hypothesis
is needed in `GoodOutcome` itself. -/
theorem failure_union (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (β : ℝ) (m : ℕ) :
    failureMass B L labels p β m ≤ eventMass (cells L labels) p (SteinerLayerOverlap.Bad B L) +
      SteinerDensifierLower.failureMass B L labels p β m := by
  let cut := fun A => ∃ i∈L, ∃ U W : Finset V, Disjoint U W ∧
    SteinerDensifierLower.Qualifies B labels i β m U W ∧ SteinerDensifierLower.Bad B p β m i U W A
  apply le_trans _ (event_or_le (cells L labels) hp hp1 (SteinerLayerOverlap.Bad B L) cut)
  apply event_mono (cells L labels) hp hp1
  intro A _ failure
  by_cases cap : ∀ e : Sym2 V, (hits B L A e).card ≤ 4
  · right
    by_contra noCut
    apply failure
    exact ⟨cap, fun i hi U W disj large missing => noCut ⟨i,hi,U,W,disj,large,missing⟩⟩
  · left
    right
    obtain ⟨e,violates⟩ := Classical.not_forall.mp cap
    exact ⟨e,by omega⟩

theorem finite_failure (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i∈L, ((labels i : Finset J):Set J).PairwiseDisjoint (B i))
    {C : ℕ} (hC : 0 < C) (size : ∀ i∈L, ∀ j∈labels i, (B i j).card=C)
    (hn : 0 < Fintype.card V) {p β : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hβ : 0 ≤ β) (m : ℕ) (large : 4*(C:ℝ) ≤ β*m) :
    let n : ℝ := Fintype.card V
    let x := (L.card:ℝ)*p
    failureMass B L labels p β m ≤ (n^2*x^2/n^(3/2:ℝ) + n^2*x^5) +
      (L.card:ℝ)*(4:ℝ)^Fintype.card V * Real.exp (-(p*β^2*(m:ℝ)^2)/(128*(C:ℝ)^2)) :=
  (failure_union B L labels hp hp1 β m).trans (add_le_add
    (SteinerLayerOverlap.finite_failure B L labels matching hn hp hp1)
    (SteinerDensifierLower.family_failure B L labels matching hC size hp hp1 hβ m large))

theorem usable_whp {D : Type*} {l : Filter D} (I J V : D → Type*) [∀ a, Fintype (V a)]
    (B : ∀ a, I a → J a → Finset (V a)) (L : ∀ a, Finset (I a)) (labels : ∀ a, I a → Finset (J a))
    (matching : ∀ a, ∀ i∈L a, ((labels a i : Finset (J a)):Set (J a)).PairwiseDisjoint (B a i))
    {C : ℕ} (hC : 0 < C) (size : ∀ a, ∀ i∈L a, ∀ j∈labels a i, (B a i j).card=C)
    (grow : Tendsto (fun a => Fintype.card (V a)) l atTop)
    (m : D → ℕ) {β μ K δ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hK : 0 ≤ K) (hδ : δ < 1/10)
    (sizes : ∀ᶠ a in l, μ*(Fintype.card (V a):ℝ) ≤ m a)
    (layers : ∀ᶠ a in l, ((L a).card:ℝ) ≤ K*(Fintype.card (V a):ℝ)^(1/2+δ:ℝ)) :
    Tendsto (fun a => failureMass (B a) (L a) (labels a)
      (rate (Fintype.card (V a))) β (m a)) l (𝓝 0) := by
  have overlap := SteinerLayerOverlap.lemma520 I J V B L labels matching grow hδ layers
  have cuts := SteinerDensifierLower.large_cuts_whp I J V B L labels matching hC size grow m
    hβ hμ hK (show δ < 1/2 by linarith) sizes layers
  apply squeeze_zero' (Eventually.of_forall (fun a => event_nonneg (cells (L a) (labels a))
    (rate_mem _).1 (rate_mem _).2 _)) _ (by simpa only [add_zero] using overlap.add cuts)
  exact Eventually.of_forall (fun a => failure_union (B a) (L a) (labels a)
    (rate_mem _).1 (rate_mem _).2 β (m a))

theorem exists_good_of_lt_one (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (p β : ℝ) (m : ℕ) (room : failureMass B L labels p β m < 1) :
    ∃ A ⊆ cells L labels, GoodOutcome B L labels p β m A := by
  classical
  by_contra none
  have all (A : Finset (I × Finset J)) (hA : A ∈ (cells L labels).powerset) :
      ¬GoodOutcome B L labels p β m A := fun good => none ⟨A,Finset.mem_powerset.mp hA,good⟩
  have full : failureMass B L labels p β m = 1 := by
    calc
      _ = ∑ A ∈ (cells L labels).powerset,mass (cells L labels) A p := by
        unfold failureMass eventMass
        exact Finset.sum_congr rfl fun A hA => if_pos (all A hA)
      _ = _ := mass_sum _ _
  linarith

end SteinerDensifierRedSampling
