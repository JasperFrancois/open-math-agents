import notes.Erdos559.SteinerMatchingVerified
import notes.Erdos559.SteinerTaggedRateWindow
import notes.Erdos559.SteinerConditioning

/-!
# Choosing the tagged matching layers

The tagged count is small compared with the expected number of
matching classes supplied by Lemma 5.13. Choosing a subfamily preserves
the block sizes, the matching property and the coverage in every class.
-/

open Filter FiniteBernoulli
open SteinerCut SteinerDegreeConcentration SteinerMatchingExtraction
open SteinerMatchingRates SteinerAlmostPerfect
open SteinerLayerUniformRates (rate)
open SteinerTaggedRateWindow (tagCount)
open scoped Classical Topology Asymptotics

namespace SteinerTaggedLayerSelection

universe u

/-- Layer labels and the exact per-layer hypotheses needed by the tagged
selection theorem. The edge pool uses W j i = B i. -/
def HasTaggedLayers {I : Type u} {n : ℕ} (B : I → Finset (Fin n)) (A : Finset I)
    (C z : ℕ) (η : ℝ) : Prop :=
  ∃ (k : ℕ) (L : Finset (Fin k)) (labels : Fin k → Finset I),
    L.card = z ∧
    (∀ j ∈ L, labels j ⊆ A) ∧
    (L : Set (Fin k)).PairwiseDisjoint labels ∧
    (∀ j ∈ L, (labels j : Set I).PairwiseDisjoint B) ∧
    (∀ j ∈ L, ∀ i ∈ labels j, (B i).card = C) ∧
    ∀ j ∈ L, (1 - η) * (n : ℝ) ≤ ((labels j).biUnion B).card

/-- Taking exactly z good classes preserves the matching, coverage and
block size data. -/
theorem of_classes {I : Type u} {n C z : ℕ} (B : I → Finset (Fin n)) (A : Finset I)
    {t η : ℝ} (classes : HasClasses B A t η)
    (uniform : ∀ i ∈ A, (B i).card = C)
    (enough : (z : ℝ) ≤ (1 - η) * t) : HasTaggedLayers B A C z η := by
  obtain ⟨k, colour, good, matching, lower, _, coverage⟩ := classes
  have room : z ≤ good.card := by exact_mod_cast enough.trans lower
  obtain ⟨L, sub, hcard⟩ := Finset.exists_subset_card_eq room
  have memClass (j : Fin k) (i : I) : i ∈ classBlocks A colour j ↔ i ∈ A ∧ colour i = j :=
    @Finset.mem_filter I (fun a => colour a = j) (fun _ => Classical.propDecidable _) A i
  refine ⟨k, L, classBlocks A colour, hcard, ?_, ?_, ?_, ?_, ?_⟩
  · intro j _ i hi
    exact ((memClass j i).mp hi).1
  · intro i _ j _ different
    apply Finset.disjoint_left.mpr
    intro x hi hj
    exact different (((memClass i x).mp hi).2.symm.trans ((memClass j x).mp hj).2)
  · exact fun j _ => matching j
  · intro j _ i hi
    exact uniform i ((memClass j i).mp hi).1
  · intro j hj
    have inst : (Classical.decEq (Fin n)) = (inferInstance : DecidableEq (Fin n)) :=
      Subsingleton.elim _ _
    have same : covered B A colour j = (classBlocks A colour j).biUnion B :=
      congrArg (fun dec => @Finset.biUnion I (Fin n) dec (classBlocks A colour j) B) inst
    rw [← same]
    exact coverage j (sub hj)

/-- Any positive linear supply eventually fits a sublinear request. -/
theorem eventually_le_of_linear_supply {S : Type*} {l : Filter S}
    (n z available : S → ℕ) {κ : ℝ} (κ0 : 0 < κ)
    (tiny : (fun j => (z j : ℝ)) =o[l] fun j => (n j : ℝ))
    (linear : ∀ᶠ j in l, κ * (n j : ℝ) ≤ (available j : ℝ)) :
    ∀ᶠ j in l, z j ≤ available j := by
  filter_upwards [tiny.bound κ0, linear] with j hsmall hlarge
  have small : (z j : ℝ) ≤ κ * (n j : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (z j)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n j))] using hsmall
  exact_mod_cast small.trans hlarge

/-- The actual supply in Lemma 5.13 is of expected-degree scale.
The logarithmic division in the tagged count makes that supply enough. -/
theorem eventually_count_fits {C : ℕ} (hC : 2 ≤ C) {δ η : ℝ}
    (δpos : 0 < δ + 1 / 2) (η1 : η < 1) :
    ∀ᶠ N : ℕ in atTop,
      (tagCount (C ^ 2) (probability δ N) (rate N) : ℝ) ≤
        (1 - η) * expectedDegree C δ N := by
  let r : ℝ := 1 - η
  have r0 : 0 < r := sub_pos.mpr η1
  have castGrow : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have logGrow := Real.tendsto_log_atTop.comp castGrow
  have degreeGrow := degree_tendsto hC δpos
  filter_upwards [eventually_ge_atTop C, logGrow.eventually_ge_atTop (4 * (C : ℝ) ^ 3 / r),
    degreeGrow.eventually_ge_atTop (2 / r)] with N hN hlog hdegree
  let p := probability δ N
  let t := expectedDegree C δ N
  have N1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have Npos := zero_lt_one.trans N1
  have logPos := Real.log_pos N1
  have y0 : 0 < rate N := div_pos logPos Npos
  have p0 : 0 ≤ p := Real.rpow_nonneg Npos.le _
  have t0 : 0 ≤ t := mul_nonneg p0 (Nat.cast_nonneg _)
  have replicationBound : (N : ℝ) ≤ 2 * (C : ℝ) * (replication N C : ℝ) := by
    exact_mod_cast replication_lower hC hN
  have scale := mul_le_mul_of_nonneg_right replicationBound p0
  have round : (tagCount (C ^ 2) p (rate N) : ℝ) ≤ ((C ^ 2 : ℕ) : ℝ) * p / rate N + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ ((C ^ 2 : ℕ) : ℝ) * p / rate N)).le
  have first : ((C ^ 2 : ℕ) : ℝ) * p / rate N ≤ (2 * (C : ℝ) ^ 3 / Real.log N) * t := by
    calc
      _ = ((C : ℝ) ^ 2 * ((N : ℝ) * p)) / Real.log N := by
        rw [Nat.cast_pow]
        unfold rate
        field_simp [Npos.ne', logPos.ne']
      _ ≤ ((C : ℝ) ^ 2 * (2 * (C : ℝ) * (replication N C : ℝ) * p)) / Real.log N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left scale (sq_nonneg _)) logPos.le
      _ = _ := by dsimp [t, p, expectedDegree]; ring
  have logMargin : 2 * (C : ℝ) ^ 3 / Real.log N ≤ r / 2 := by
    apply (div_le_iff₀ logPos).mpr
    change 4 * (C : ℝ) ^ 3 / r ≤ Real.log N at hlog
    have pay := (div_le_iff₀ r0).mp hlog
    nlinarith only [pay]
  have degreeMargin : 1 ≤ (r / 2) * t := by
    have pay := (div_le_iff₀ r0).mp hdegree
    change 2 ≤ t * r at pay
    linarith only [pay, mul_comm t r]
  change (tagCount (C ^ 2) p (rate N) : ℝ) ≤ r * t
  calc
    _ ≤ ((C ^ 2 : ℕ) : ℝ) * p / rate N + 1 := round
    _ ≤ (2 * (C : ℝ) ^ 3 / Real.log N) * t + 1 := add_le_add first le_rfl
    _ ≤ (r / 2) * t + (r / 2) * t :=
      add_le_add (mul_le_mul_of_nonneg_right logMargin t0) degreeMargin
    _ = _ := by ring

/-- Lemma 5.13 supplies a sampled set with enough matching classes for
the rounded tagged construction, for every sufficiently large ground size
along the given sequence of Steiner designs. -/
theorem eventually_exists_layers (C : ℕ) (hC : 2 ≤ C) {δ η : ℝ}
    (δ0 : 0 < δ) (δHalf : δ < 1 / 2) (η0 : 0 < η) (η1 : η < 1)
    {I : ℕ → Type u} (n : ℕ → ℕ) (B : ∀ j, I j → Finset (Fin (n j)))
    (s : ∀ j, Finset (I j)) (design : ∀ j, PairDesign (B j) (s j))
    (uniform : ∀ j i, i ∈ s j → ((B j) i).card = C) (grow : Tendsto n atTop atTop) :
    ∀ᶠ j in atTop, ∃ A ⊆ s j, HasTaggedLayers (B j) A C
      (tagCount (C ^ 2) (probability δ (n j)) (rate (n j))) η := by
  have whp := SteinerMatchingVerified.lemma513 C hC δ0 δHalf η0 n B s design uniform grow
  have someRoom := whp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have fits := grow.eventually (eventually_count_fits hC
    (by linarith only [δ0] : 0 < δ + 1 / 2) η1)
  filter_upwards [someRoom, fits] with j room enough
  let p := probability δ (n j)
  let t := expectedDegree C δ (n j)
  have pRange := probability_mem δHalf (n j)
  have none : eventMass (s j) p (fun _ => False) = 0 := by simp [eventMass]
  have budget : eventMass (s j) p (fun _ => False) +
      eventMass (s j) p (fun A => ¬ HasClasses (B j) A t η) < 1 := by
    rw [none, zero_add]
    exact room
  obtain ⟨A, hA, _, notFail⟩ :=
    SteinerConditioning.simultaneous_witness (s j) pRange.1 pRange.2
      (fun _ => False) (fun A => ¬ HasClasses (B j) A t η) budget
  exact ⟨A, hA, of_classes (B j) A (not_not.mp notFail)
    (fun i hi => uniform j i (hA hi)) enough⟩

end SteinerTaggedLayerSelection
