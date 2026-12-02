import notes.Erdos559.SteinerDeficientExtraction
import notes.Erdos559.SteinerLayerRegularityTransfer
import notes.Erdos559.SteinerTeamRegionCells

/-!
The deficient-colour alternative with its actual regional partition. One
uniform activated-layer event supplies both the upper-cut estimate for
regularity and the densifier test at the width returned by that partition.
-/

open Finset SimpleGraph
open scoped Classical
open SteinerHostColourAssembly SteinerDeficientExtraction SteinerUniversalColourCases
open SteinerLayerUniformRates SteinerUnionRate

namespace SteinerActivatedRegionAlternative

variable {I J V : Type*} [Fintype V] [Nonempty V] [Nonempty J]

set_option maxHeartbeats 2600000 in
theorem of_activation
    (H red : SimpleGraph V) (redSub : red ≤ H) (region : Finset V) (missingColour : Bool)
    (m minimum : ℕ) (m0 : 0 < m)
    (missing : ¬SteinerMonochromaticTree.Universal (colourGraph H red region missingColour)
      m (3*coreWidth minimum+2) (coreWidth minimum))
    (W : I → J → Finset V) (labels : I → Finset J) (L : Finset I) (L0 : L.Nonempty)
    (A : Finset (I × Finset J)) (subA : A ⊆ SteinerLayerCoupling.cells L labels)
    (layerSub : SteinerLayerCuts.graph W A ≤ H)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint (W i))
    (C c groups t₀ : ℕ) (C0 : 0 < C) (c0 : 0 < c) (groups42 : 42 ≤ groups) (t₀0 : 0 < t₀)
    (size : ∀ i ∈ L, ∀ j ∈ labels i, (W i j).card = C)
    (cliqueRoom :
      ((3*coreWidth minimum+2)+(3*coreWidth minimum+2)^2)*coreWidth minimum ≤ c)
    {α ρ β ε γ μ : ℝ} (α0 : 0 < α) (α1 : α ≤ 1) (ρ0 : 0 ≤ ρ) (β0 : 0 < β)
    (ε0 : 0 < ε) (ε1 : ε ≤ 1) (μ0 : 0 ≤ μ) (N2 : 2 ≤ Fintype.card V)
    (packRoom : 2*c ≤ ρ*C)
    (layerLoss : ∀ i ∈ L,
      ((Finset.univ \ (labels i).biUnion (W i)).card:ℝ) ≤ α*Fintype.card V/4)
    (regionSize : α*(Fintype.card V:ℝ) ≤ region.card)
    (mass : 160*(m:ℝ)*((3*coreWidth minimum+2:ℕ):ℝ)^2*groups*c ≤ α*ρ*Fintype.card V)
    (incidence : 240*((3*coreWidth minimum+2:ℕ):ℝ)^2*groups*β ≤ α*ρ)
    (room : 8*(SparseRamseySlicing.cellBase ε t₀:ℝ) ≤ α*(Fintype.card V:ℝ))
    (threshold : γ ≤ (1/(2*(SparseRamseySlicing.cellBase ε t₀:ℝ)))*α)
    (width : 8*μ*(SparseRamseySlicing.cellBase ε t₀:ℝ) ≤ α)
    (lossRoom : 4*(SparseRamseySlicing.cellBase ε t₀:ℝ) ≤ β*(Fintype.card V:ℝ))
    (manyRoom : 42 ≤ β*(t₀:ℝ))
    (hierarchy : ε/4 ≤ (β/2)^21 / (2*(Nat.factorial 21:ℝ)))
    (bicliqueRoom :
      48*(SparseRamseySlicing.cellBase ε t₀:ℝ)*
        (SteinerBicliqueDensity.threshold
          (((3*coreWidth minimum+2)+(3*coreWidth minimum+2)^2)*coreWidth minimum):ℝ) ≤ c)
    (upper : SteinerLayerRegularityTransfer.UpperUniform W L A (rate (Fintype.card V)) γ)
    (adaptive : ∀ b : ℕ, μ*(Fintype.card V:ℝ) ≤ b → b ≤ Fintype.card V →
      SteinerDensifierRedSampling.GoodOutcome W L labels (rate (Fintype.card V)) β b A) :
    ∃ b : ℕ, 0 < b ∧ μ*(Fintype.card V:ℝ) ≤ b ∧ b ≤ Fintype.card V ∧
      (DenseFamily
        (SteinerConditionalRegular.baseGraph W A (colourHost H red (!missingColour)))
        region b ε (unionRate L.card (rate (Fintype.card V)))
          (SteinerDensifierRed.paperTau groups (3*β) 1 * unionRate L.card (rate (Fintype.card V))) ∨
       DeletionFamily (colourGraph H red region missingColour) W L labels region α ρ C c) := by
  let N := Fintype.card V
  let p := rate N
  let P := unionRate L.card p
  let G := SteinerLayerCuts.graph W A
  let R := SteinerConditionalRegular.baseGraph W A (colourHost H red (!missingColour))
  have pmem := rate_mem N
  have n2 : 2 ≤ N := N2
  have n1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have ppos : 0 < p := div_pos (Real.log_pos n1) (by linarith only [n1])
  have Ppos : 0 < P := ppos.trans_le
    (SteinerConditionalRate.single_le_union _ (card_pos.mpr L0) ppos.le pmem.2)
  have upper' : ∀ X Y : Finset V, Disjoint X Y → γ*(N:ℝ) ≤ X.card → γ*(N:ℝ) ≤ Y.card →
      ((G.interedges X Y).card:ℝ) ≤ (1+γ)*P*(X.card:ℝ)*Y.card := by
    intro X Y apart xLarge yLarge
    have result : ((G.interedges X Y).card:ℝ) ≤ (1+γ)*P*((X.card:ℝ)*Y.card) :=
      le_of_not_gt (upper X Y apart xLarge yLarge)
    simpa only [mul_assoc] using result
  obtain ⟨T,bad,b,tLow,tHigh,b0,bWide,inside,apart,rem,badSub,few,regular⟩ :=
    SteinerTeamRegionCells.region_cells G R inf_le_right region t₀ t₀0
      ε0 ε1 α0 α1 Ppos μ0 regionSize room threshold width upper'
  have tpos : 0 < T.card := t₀0.trans_le tLow
  obtain ⟨X,hX⟩ := card_pos.mp tpos
  have bN : b ≤ N := by simpa only [(inside X hX).2] using card_le_univ X
  have cap : (T.card:ℝ) ≤ 4*(SparseRamseySlicing.cellBase ε t₀:ℝ) := by exact_mod_cast tHigh
  have loss : ((region \ T.biUnion id).card:ℝ) ≤ β*N := by
    have rem' : (region \ T.biUnion id).card ≤ T.card := by
      rw [rem]
      exact (Nat.mod_lt _ tpos).le
    exact (by exact_mod_cast rem' : ((region \ T.biUnion id).card:ℝ) ≤ T.card).trans
      (cap.trans lossRoom)
  have many : 42 ≤ β*(T.card:ℝ) :=
    manyRoom.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast tLow) β0.le)
  let cutoff : ℝ := SteinerBicliqueDensity.threshold
    (((3*coreWidth minimum+2)+(3*coreWidth minimum+2)^2)*coreWidth minimum)
  have denseRoom : cutoff ≤ (c:ℝ)/(12*(T.card:ℝ)) := by
    have tR : (0:ℝ) < T.card := by exact_mod_cast tpos
    apply (le_div_iff₀ (by positivity : 0 < 12*(T.card:ℝ))).mpr
    have scaled := mul_le_mul_of_nonneg_left cap (show 0 ≤ 12*cutoff by positivity)
    calc
      _ = (12*cutoff)*(T.card:ℝ) := by ring
      _ ≤ (12*cutoff)*(4*(SparseRamseySlicing.cellBase ε t₀:ℝ)) := scaled
      _ = 48*(SparseRamseySlicing.cellBase ε t₀:ℝ)*cutoff := by ring
      _ ≤ _ := bicliqueRoom
  refine ⟨b,b0,bWide,bN,?_⟩
  exact dense_or_deletion H red redSub region missingColour m minimum m0 missing
    W labels L L0 A subA layerSub matching C c groups b C0 c0 groups42 size cliqueRoom
    α0.le ρ0 β0 (by positivity : 0 ≤ ε/4) pmem.1 pmem.2 packRoom layerLoss regionSize mass
    T bad badSub apart (fun X h => (inside X h).2) b0 (fun X h => (inside X h).1)
    incidence loss many few hierarchy denseRoom (adaptive b bWide bN) regular le_rfl

end SteinerActivatedRegionAlternative
