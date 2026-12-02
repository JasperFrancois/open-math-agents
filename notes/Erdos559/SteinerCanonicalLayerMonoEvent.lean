import notes.Erdos559.SteinerCanonicalMatchingLayers
import notes.Erdos559.SteinerFixedHostBudget
import notes.Erdos559.SteinerLayerUniformRates

/-!
# The universal-colour event for the canonical tagged activation

The monochromatic embedding theorem uses the same activation ground and
Bernoulli parameter as the fixed host and its selector.
-/

open Filter Finset SimpleGraph FiniteBernoulli
open scoped Classical BigOperators

namespace SteinerCanonicalLayerMonoEvent

def Good {N z : ℕ} (M : Fin z → Finset (Finset (Fin N))) (γ β : ℝ) (D k : ℕ)
    (A : Finset (SteinerLayerDegrees.Tag z (Finset (Fin N)))) : Prop :=
  ∀ i, ∀ S : Finset (Fin N), γ * (N : ℝ) ≤ S.card →
    ∀ R : SimpleGraph (Fin N), ∀ n : ℕ, 0 < n → (n : ℝ) ≤ β * N →
      SteinerMonochromaticTree.Universal
        (SteinerMatchingLayerMono.restrictTo (SteinerSampledCliqueMono.layer M A i) S \ R) n D k ∨
      SteinerMonochromaticTree.Universal
        (SteinerMatchingLayerMono.restrictTo (SteinerSampledCliqueMono.layer M A i) S ⊓ R) n D k

theorem whp_eventMass (C D k t : ℕ) (hC : 0 < C) (hD : 0 < D) (hk : 0 < k) (ht : 0 < t)
    (γ : ℝ) (hγ : 0 < γ) (ramseyRoom : 4 * ((t + t).choose t : ℝ) ≤ γ * C)
    (blueRoom : (D + D^2) * k ≤ t)
    (leftRoom : let J := (D + 1) * k; 2 * (2 * (16 * J^2))^2 * ((D + D^2) * k) ≤ t)
    (rightRoom : let J := (D + 1) * k;
      (2 * (2 * (16 * J^2)) * ((D + D^2) * k)) * 2^(2 * (2 * (16 * J^2)) * ((D + D^2) * k)) < t) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ N : ℕ in atTop, ∀ z loss : ℕ, 4 * (loss : ℝ) ≤ γ * N →
      ∀ M : Fin z → Finset (Finset (Fin N)),
        (∀ i, (M i : Set (Finset (Fin N))).PairwiseDisjoint id ∧
          (∀ a ∈ M i, a.card = C) ∧ N ≤ ((M i).biUnion id).card + loss) →
        eventMass (SteinerLayerCoupling.cells Finset.univ M) (SteinerLayerUniformRates.rate N)
          (fun A => ¬Good M γ β D k A) ≤ (z : ℝ) * Real.exp (-(N : ℝ)) := by
  obtain ⟨β, hβ, body⟩ :=
    SteinerSampledCliqueMono.whp C D k t hC hD hk ht γ hγ ramseyRoom blueRoom leftRoom rightRoom
  refine ⟨β, hβ, ?_⟩
  filter_upwards [body] with N hN
  intro z loss lossRoom M good
  obtain ⟨bad, inside, bound, healthy⟩ := hN z loss lossRoom M good
  have pm := SteinerLayerUniformRates.rate_mem N
  have mono : eventMass (SteinerLayerCoupling.cells Finset.univ M)
        (SteinerLayerUniformRates.rate N) (fun A => ¬Good M γ β D k A) ≤
      eventMass (SteinerLayerCoupling.cells Finset.univ M)
        (SteinerLayerUniformRates.rate N) (fun A => A ∈ bad) := by
    apply FiniteBernoulli.event_mono _ pm.1 pm.2
    intro A supported fail
    by_contra absent
    rw [← SteinerCanonicalMatchingLayers.ground_eq_cells M] at supported
    exact fail (healthy A (Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr supported, absent⟩))
  apply mono.trans
  rw [SteinerCanonicalMatchingLayers.dense_failure_mass_eq M bad inside]
  exact bound

variable {V : Type*} [DecidableEq V] {z C : ℕ}

def packing (M : Fin z → Finset (Finset V)) (selected : Finset (Finset V))
    (inside : ∀ i, M i ⊆ selected)
    (matching : ∀ i, (M i : Set (Finset V)).PairwiseDisjoint id)
    (size : ∀ i, ∀ a ∈ M i, a.card = C) :
    SteinerFixedHostBudget.Packing (Fin z) (Finset V) V C where
  blocks := id
  selected := selected
  layers := Finset.univ
  labels := M
  selected_labels i _ := inside i
  matching i _ := matching i
  uniform i _ := size i

section Graphs

variable (M : Fin z → Finset (Finset V)) (selected : Finset (Finset V))
  (inside : ∀ i, M i ⊆ selected)
  (matching : ∀ i, (M i : Set (Finset V)).PairwiseDisjoint id)
  (size : ∀ i, ∀ a ∈ M i, a.card = C)

theorem raw_eq (A : Finset (SteinerLayerDegrees.Tag z (Finset V))) (i : Fin z) :
    let P := packing M selected inside matching size
    let j : ↥P.layers := ⟨i, Finset.mem_univ _⟩
    P.raw A j = SteinerSampledCliqueMono.indexGraph M A i := by
  let P := packing M selected inside matching size
  let j : ↥P.layers := ⟨i, Finset.mem_univ _⟩
  change P.raw A j = SteinerSampledCliqueMono.indexGraph M A i
  ext a b
  change (a ≠ b ∧ P.label j s(a,b) ∈ A) ↔ (a ≠ b ∧ (i, {a.val,b.val}) ∈ A)
  have hlabel : P.label j s(a,b) = (i, {a.val,b.val}) := by
    refine (P.label_mk j a b).trans ?_
    apply congrArg (fun t : Finset (Finset V) => (i, t))
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [hlabel]

theorem layer_eq (A : Finset (SteinerLayerDegrees.Tag z (Finset V))) (i : Fin z) :
    let P := packing M selected inside matching size
    let j : ↥P.layers := ⟨i, Finset.mem_univ _⟩
    SteinerSampledCliqueMono.layer M A i =
      SteinerCut.blockGraph id (M i) ⊔ SteinerHostBudget.layerGraph C (P.raw A j) (P.embed j) := by
  let P := packing M selected inside matching size
  let j : ↥P.layers := ⟨i, Finset.mem_univ _⟩
  change SteinerSampledCliqueMono.layer M A i =
    SteinerCut.blockGraph id (M i) ⊔ SteinerHostBudget.layerGraph C (P.raw A j) (P.embed j)
  have rawEq : P.raw A j = SteinerSampledCliqueMono.indexGraph M A i :=
    raw_eq M selected inside matching size A i
  ext x y
  change (x ≠ y ∧ ∃ a b : ↥(M i), x ∈ a.val ∧ y ∈ b.val ∧
    (a = b ∨ (CubeBlowup.cube (SteinerSampledCliqueMono.indexGraph M A i)).Adj a b)) ↔
    (SteinerCut.blockGraph id (M i)).Adj x y ∨
      (SteinerHostBudget.layerGraph C (P.raw A j) (P.embed j)).Adj x y
  constructor
  · rintro ⟨ne, a, b, xa, yb, same | path⟩
    · exact Or.inl ⟨ne, a.val, a.property, xa, same.symm ▸ yb⟩
    · have hp : (CubeBlowup.cube (P.raw A j)).Adj a b := rawEq.symm ▸ path
      obtain ⟨u, rfl⟩ := P.exists_slot j a xa
      obtain ⟨v, rfl⟩ := P.exists_slot j b yb
      exact Or.inr (SimpleGraph.map_adj_apply.mpr hp)
  · rintro (⟨ne, a, ha, xa, ya⟩ | path)
    · exact ⟨ne, ⟨a, ha⟩, ⟨a, ha⟩, xa, ya, Or.inl rfl⟩
    · have ne := path.ne
      unfold SteinerHostBudget.layerGraph at path
      obtain ⟨a, b, edge, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp path
      have hp : (CubeBlowup.cube (P.raw A j)).Adj a.1 b.1 := edge
      exact ⟨ne, a.1, b.1, P.embed_mem j a.1 a.2, P.embed_mem j b.1 b.2, Or.inr (rawEq ▸ hp)⟩

theorem layer_le_host (A : Finset (SteinerLayerDegrees.Tag z (Finset V))) (i : Fin z) :
    SteinerSampledCliqueMono.layer M A i ≤ (packing M selected inside matching size).host A := by
  let P := packing M selected inside matching size
  let j : ↥P.layers := ⟨i, Finset.mem_univ _⟩
  change SteinerSampledCliqueMono.layer M A i ≤ P.host A
  rw [layer_eq M selected inside matching size A i]
  apply sup_le _ (P.layer_le A j)
  intro x y h
  obtain ⟨ne, a, ha, xa, ya⟩ := h
  exact P.base_le A ⟨ne, a, inside i ha, xa, ya⟩

end Graphs

end SteinerCanonicalLayerMonoEvent
