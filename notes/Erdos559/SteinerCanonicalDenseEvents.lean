import notes.Erdos559.SteinerCanonicalHostPacking
import notes.Erdos559.SteinerDensifierAdaptiveSizes
import notes.Erdos559.SteinerTaggedCountBounds

/-!
# Joint dense events on the canonical activation

The matching-layer colour dichotomy and the adaptive-width densifier
are required on the same set of active tags.
-/

open Filter Finset FiniteBernoulli
open SteinerCanonicalHostPacking SteinerLayerUniformRates
open scoped Topology

namespace SteinerCanonicalDenseEvents

def Good {N C z : ℕ} {selected : Finset (Finset (Fin N))} {δ η : ℝ}
    (R : Reindexed selected C z δ η) (γ β βCut μCut : ℝ) (D k : ℕ)
    (A : Finset (Fin z × Finset (Finset (Fin N)))) : Prop :=
  SteinerCanonicalLayerMonoEvent.Good R.M γ β D k A ∧
    ∀ m : ℕ, μCut * (N : ℝ) ≤ m → m ≤ N →
      SteinerDensifierRedSampling.GoodOutcome (fun (_ : Fin z) => R.packing.blocks)
        R.packing.layers R.packing.labels (rate N) βCut m A

theorem failure_le {N C z : ℕ} {selected : Finset (Finset (Fin N))} {δ η : ℝ}
    (R : Reindexed selected C z δ η) (γ β βCut μCut : ℝ) (D k : ℕ) :
    eventMass R.packing.activations (rate N) (fun A => ¬Good R γ β βCut μCut D k A) ≤
      eventMass R.packing.activations (rate N)
        (fun A => ¬SteinerCanonicalLayerMonoEvent.Good R.M γ β D k A) +
      SteinerDensifierAdaptiveSizes.failureMass (fun (_ : Fin z) => R.packing.blocks)
        R.packing.layers R.packing.labels (rate N) βCut μCut := by
  let monoFail := fun A => ¬SteinerCanonicalLayerMonoEvent.Good R.M γ β D k A
  let cutFail := fun A => ∃ m : ℕ, μCut * (N : ℝ) ≤ m ∧ m ≤ N ∧
    ¬SteinerDensifierRedSampling.GoodOutcome (fun (_ : Fin z) => R.packing.blocks)
      R.packing.layers R.packing.labels (rate N) βCut m A
  let cutMass (dec : DecidableEq (Fin z × Finset (Finset (Fin N)))) :=
    letI := dec
    eventMass R.packing.activations (rate N) cutFail
  have cutEq : eventMass R.packing.activations (rate N) cutFail =
      SteinerDensifierAdaptiveSizes.failureMass (fun (_ : Fin z) => R.packing.blocks)
        R.packing.layers R.packing.labels (rate N) βCut μCut := by
    unfold SteinerDensifierAdaptiveSizes.failureMass
    rw [Fintype.card_fin]
    exact congrArg cutMass (Subsingleton.elim _ _)
  have p := rate_mem N
  rw [← cutEq]
  apply le_trans _ (event_or_le R.packing.activations p.1 p.2 monoFail cutFail)
  apply event_mono _ p.1 p.2
  intro A _ fail
  by_cases mono : SteinerCanonicalLayerMonoEvent.Good R.M γ β D k A
  · right
    by_contra noCut
    apply fail
    refine ⟨mono, ?_⟩
    intro m low high
    by_contra bad
    exact noCut ⟨m, low, high, bad⟩
  · exact Or.inl mono

/-- A monochromatic order fraction that works for every sufficiently large
admissible family of matching layers. -/
def MonoCertificate (C D k : ℕ) (γ β : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ z loss : ℕ, 4 * (loss : ℝ) ≤ γ * N →
    ∀ M : Fin z → Finset (Finset (Fin N)),
      (∀ i, (M i : Set (Finset (Fin N))).PairwiseDisjoint id ∧
        (∀ a ∈ M i, a.card = C) ∧ N ≤ ((M i).biUnion id).card + loss) →
      eventMass (SteinerLayerCoupling.cells Finset.univ M) (rate N)
        (fun A => ¬SteinerCanonicalLayerMonoEvent.Good M γ β D k A) ≤
        (z : ℝ) * Real.exp (-(N : ℝ))

/-- Choose the monochromatic order fraction before selecting a base or layers. -/
theorem exists_mono_certificate (C D k t : ℕ) (C0 : 0 < C) (hD : 0 < D) (hk : 0 < k) (ht : 0 < t)
    {γ : ℝ} (hγ : 0 < γ) (ramseyRoom : 4 * ((t + t).choose t : ℝ) ≤ γ * C)
    (blueRoom : (D + D^2) * k ≤ t)
    (leftRoom : let J := (D + 1) * k; 2 * (2 * (16 * J^2))^2 * ((D + D^2) * k) ≤ t)
    (rightRoom : let J := (D + 1) * k;
      (2 * (2 * (16 * J^2)) * ((D + D^2) * k)) * 2^(2 * (2 * (16 * J^2)) * ((D + D^2) * k)) < t) :
    ∃ β : ℝ, 0 < β ∧ MonoCertificate C D k γ β :=
  SteinerCanonicalLayerMonoEvent.whp_eventMass C D k t C0 hD hk ht γ hγ
    ramseyRoom blueRoom leftRoom rightRoom

/-- Join an existing monochromatic certificate with adaptive-width densification. -/
theorem whp_of_mono {S : Type*} {l : Filter S} (n z : S → ℕ)
    (selected : ∀ a, Finset (Finset (Fin (n a)))) {C D k : ℕ} (C2 : 2 ≤ C)
    {K δ δbudget η γ β βCut μCut : ℝ} (K0 : 0 ≤ K) (δ1 : δ < 1 / 10)
    (δbudgetHalf : δbudget < 1 / 2)
    (R : ∀ a, Reindexed (selected a) C (z a) δbudget η)
    (grow : Tendsto n l atTop)
    (upper : ∀ᶠ a in l, (z a : ℝ) ≤ K * (n a : ℝ)^(1/2+δ : ℝ))
    (hβCut : 0 < βCut) (hμCut : 0 < μCut) (mono : MonoCertificate C D k γ β)
    (lossRoom : ∀ᶠ a in l, 4 * (⌈η * (n a : ℝ)⌉₊ : ℝ) ≤ γ * (n a : ℝ)) :
    Tendsto (fun a =>
      letI := Classical.decEq (Fin (z a) × Finset (Finset (Fin (n a))))
      eventMass (R a).packing.activations (rate (n a))
        (fun A => ¬Good (R a) γ β βCut μCut D k A)) l (𝓝 0) := by
  have C0 : 0 < C := by omega
  have monoTail : ∀ᶠ a in l, eventMass (R a).packing.activations (rate (n a))
      (fun A => ¬SteinerCanonicalLayerMonoEvent.Good (R a).M γ β D k A) ≤
        (z a : ℝ) * Real.exp (-(n a : ℝ)) := by
    filter_upwards [grow.eventually mono, lossRoom] with a hMono hLoss
    rw [(R a).activations_eq]
    exact hMono (z a) _ hLoss (R a).M (R a).layerSpec
  have monoSmall : Tendsto (fun a => eventMass (R a).packing.activations (rate (n a))
      (fun A => ¬SteinerCanonicalLayerMonoEvent.Good (R a).M γ β D k A)) l (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro ε hε
      exact Eventually.of_forall fun a => hε.trans_le (event_nonneg _ (rate_mem (n a)).1 (rate_mem (n a)).2 _)
    · intro ε hε
      filter_upwards [monoTail, grow.eventually (eventually_mono_budget hε)] with a htight hsmall
      have legal : z a ≤ n a := by
        simpa only [(R a).tagCount, Fintype.card_fin] using
          (R a).packing.layer_card_le C2 δbudgetHalf (R a).valid
      exact htight.trans_lt (hsmall (z a) legal)
  have upper' : ∀ᶠ a in l, ((R a).packing.layers.card : ℝ) ≤
      K * (Fintype.card (Fin (n a)) : ℝ)^(1/2+δ : ℝ) := by
    filter_upwards [upper] with a ha
    simpa only [(R a).tagCount, Fintype.card_fin] using ha
  have sizedGrow : Tendsto (fun a => Fintype.card (Fin (n a))) l atTop := by
    simpa only [Fintype.card_fin] using grow
  have adaptiveSmall : Tendsto (fun a =>
      SteinerDensifierAdaptiveSizes.failureMass (fun (_ : Fin (z a)) => (R a).packing.blocks)
        (R a).packing.layers (R a).packing.labels (rate (n a)) βCut μCut) l (𝓝 0) := by
    simpa only [Fintype.card_fin] using SteinerDensifierAdaptiveSizes.adaptive_whp
      (fun a => Fin (z a)) (fun a => Finset (Fin (n a))) (fun a => Fin (n a))
      (fun a _ => (R a).packing.blocks) (fun a => (R a).packing.layers)
      (fun a => (R a).packing.labels) (fun a => (R a).packing.matching) C0
      (fun a => (R a).packing.uniform) sizedGrow hβCut hμCut K0 δ1 upper'
  have jointSmall : Tendsto (fun a =>
      eventMass (R a).packing.activations (rate (n a))
        (fun A => ¬Good (R a) γ β βCut μCut D k A)) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun a =>
      event_nonneg _ (rate_mem (n a)).1 (rate_mem (n a)).2 _) _
      (by simpa only [add_zero] using monoSmall.add adaptiveSmall)
    exact Eventually.of_forall fun a => failure_le (R a) γ β βCut μCut D k
  apply jointSmall.congr'
  apply Eventually.of_forall
  intro a
  exact congrArg (fun dec : DecidableEq (Fin (z a) × Finset (Finset (Fin (n a)))) =>
    letI := dec
    eventMass (R a).packing.activations (rate (n a))
      (fun A => ¬Good (R a) γ β βCut μCut D k A)) (Subsingleton.elim _ _)

/-- This joint event can be passed as the `mono` predicate of the host selector. -/
theorem whp {S : Type*} {l : Filter S} (n z : S → ℕ)
    (selected : ∀ a, Finset (Finset (Fin (n a)))) {C D k t : ℕ}
    (C2 : 2 ≤ C) (hD : 0 < D) (hk : 0 < k) (ht : 0 < t)
    {K δ δbudget η γ βCut μCut : ℝ} (K0 : 0 ≤ K) (δ1 : δ < 1 / 10) (δbudgetHalf : δbudget < 1 / 2)
    (R : ∀ a, Reindexed (selected a) C (z a) δbudget η)
    (grow : Tendsto n l atTop)
    (upper : ∀ᶠ a in l, (z a : ℝ) ≤ K * (n a : ℝ)^(1/2+δ : ℝ))
    (hγ : 0 < γ) (hβCut : 0 < βCut) (hμCut : 0 < μCut)
    (ramseyRoom : 4 * ((t + t).choose t : ℝ) ≤ γ * C)
    (blueRoom : (D + D^2) * k ≤ t)
    (leftRoom : let J := (D + 1) * k; 2 * (2 * (16 * J^2))^2 * ((D + D^2) * k) ≤ t)
    (rightRoom : let J := (D + 1) * k;
      (2 * (2 * (16 * J^2)) * ((D + D^2) * k)) * 2^(2 * (2 * (16 * J^2)) * ((D + D^2) * k)) < t)
    (lossRoom : ∀ᶠ a in l, 4 * (⌈η * (n a : ℝ)⌉₊ : ℝ) ≤ γ * (n a : ℝ)) :
    ∃ β : ℝ, 0 < β ∧ Tendsto (fun a =>
      letI := Classical.decEq (Fin (z a) × Finset (Finset (Fin (n a))))
      eventMass (R a).packing.activations (rate (n a))
        (fun A => ¬Good (R a) γ β βCut μCut D k A)) l (𝓝 0) := by
  have C0 : 0 < C := by omega
  obtain ⟨β, hβ, mono⟩ := exists_mono_certificate C D k t C0 hD hk ht
    hγ ramseyRoom blueRoom leftRoom rightRoom
  exact ⟨β, hβ, whp_of_mono n z selected C2 K0 δ1 δbudgetHalf R grow upper
    hβCut hμCut mono lossRoom⟩

/-- The original rounded tag count satisfies the general upper bound. -/
theorem tagged_whp {S : Type*} {l : Filter S} (n z : S → ℕ)
    (selected : ∀ a, Finset (Finset (Fin (n a)))) {C D k t : ℕ}
    (C2 : 2 ≤ C) (hD : 0 < D) (hk : 0 < k) (ht : 0 < t)
    {δ δbudget η γ βCut μCut : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1 / 10)
    (δbudgetHalf : δbudget < 1 / 2)
    (R : ∀ a, Reindexed (selected a) C (z a) δbudget η)
    (grow : Tendsto n l atTop)
    (count : ∀ᶠ a in l, z a =
      SteinerTaggedRateWindow.tagCount (C^2) (SteinerMatchingRates.probability δ (n a)) (rate (n a)))
    (hγ : 0 < γ) (hβCut : 0 < βCut) (hμCut : 0 < μCut)
    (ramseyRoom : 4 * ((t + t).choose t : ℝ) ≤ γ * C)
    (blueRoom : (D + D^2) * k ≤ t)
    (leftRoom : let J := (D + 1) * k; 2 * (2 * (16 * J^2))^2 * ((D + D^2) * k) ≤ t)
    (rightRoom : let J := (D + 1) * k;
      (2 * (2 * (16 * J^2)) * ((D + D^2) * k)) * 2^(2 * (2 * (16 * J^2)) * ((D + D^2) * k)) < t)
    (lossRoom : ∀ᶠ a in l, 4 * (⌈η * (n a : ℝ)⌉₊ : ℝ) ≤ γ * (n a : ℝ)) :
    ∃ β : ℝ, 0 < β ∧ Tendsto (fun a =>
      letI := Classical.decEq (Fin (z a) × Finset (Finset (Fin (n a))))
      eventMass (R a).packing.activations (rate (n a))
        (fun A => ¬Good (R a) γ β βCut μCut D k A)) l (𝓝 0) := by
  have b0 : 0 < C^2 := pow_pos (by omega) _
  have countBounds := grow.eventually
    (SteinerTaggedCountBounds.eventually_count_bounds b0 (le_refl (0 : ℝ)) δ0)
  have upper : ∀ᶠ a in l, (z a : ℝ) ≤ (((C^2 : ℕ) : ℝ) + 1) * (n a : ℝ)^(1/2+δ : ℝ) := by
    filter_upwards [count, countBounds] with a hcount hBounds
    simpa only [hcount] using hBounds.2
  exact whp n z selected C2 hD hk ht (by positivity) δ1 δbudgetHalf R grow upper
    hγ hβCut hμCut ramseyRoom blueRoom leftRoom rightRoom lossRoom

end SteinerCanonicalDenseEvents
