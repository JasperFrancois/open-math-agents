import notes.Erdos559.SteinerDeletionPresentBudget
import notes.Erdos559.SteinerJointRobustBase
import notes.Erdos559.SteinerRegionDeletionCells

/-!
Turn the robust base event and the covering matching family of that
same activation into the regional deletion callback.
-/

open Finset SimpleGraph
open SteinerCut SteinerHostColourAssembly SteinerUniversalColourCases
open scoped BigOperators Classical

namespace SteinerRegionDeletionFromRobust

variable {V I J : Type*}

theorem base_cells [Fintype V] [Nonempty V]
    (H red : SimpleGraph V) (redSub : red ≤ H) (region : Finset V) (missingColour : Bool)
    (W : J → Finset V) (blocks A : Finset J) (design : PairDesign W blocks)
    (subA : A ⊆ blocks) (baseSub : blockGraph W A ≤ H)
    (L : Finset I) (labels : I → Finset J)
    (activeLabels : L.biUnion labels ⊆ A)
    (labelApart : (L : Set I).PairwiseDisjoint labels)
    (matching : ∀ i ∈ L, (labels i : Set J).PairwiseDisjoint W)
    (C c r t₀ : ℕ) (C2 : 2 ≤ C) (c2 : 2 ≤ c) (r2 : 2 ≤ r)
    (ramsey : (2*c+21).choose (2*c) ≤ r) (many : 4*r+4 ≤ t₀)
    (uniform : ∀ j ∈ blocks, (W j).card = C)
    {α γHost β ρ ε p μ τ η z : ℝ} (α0 : 0 < α) (α1 : α ≤ 1) (p0 : 0 < p)
    (ε0 : 0 < ε) (ε1 : ε ≤ 1) (μ0 : 0 < μ) (β0 : 0 ≤ β)
    (betaCap : β ≤ α/3072) (rhoCap : ρ ≤ β/16)
    (ηHalf : η ≤ 1/2)
    (layerCount : p*(Fintype.card V:ℝ)/(6*(C:ℝ)) ≤ z) (majority : z/2 ≤ (L.card:ℝ))
    (coverage : ∀ i ∈ L, (1-η)*(Fintype.card V:ℝ) ≤ ((labels i).biUnion W).card)
    (regionSize : α*(Fintype.card V:ℝ) ≤ region.card)
    (room : 8*(SparseRamseySlicing.cellBase ε t₀:ℝ) ≤ α*(Fintype.card V:ℝ))
    (threshold : γHost ≤ (1/(2*(SparseRamseySlicing.cellBase ε t₀:ℝ)))*α)
    (width : 8*μ*(SparseRamseySlicing.cellBase ε t₀:ℝ) ≤ α)
    (window : ¬SteinerBothColourExtraction.WindowFails W p γHost A)
    (irregularSmall : ((2^(r+1)*r.choose 2:ℕ):ℝ)*ε ≤ 1)
    (spread : 16 ≤ β^2*(C:ℝ)*μ) (blockRoom : 400 ≤ (C:ℝ)*μ)
    (mass : 768*(C:ℝ)^2 ≤ α*p*(Fintype.card V:ℝ)^2)
    (floorDensity : τ*((10^r*(2*c-1):ℕ):ℝ) ≤ α*(1/24)/(32*400^2))
    (good : ¬SteinerJointRobustBase.Failure W blocks C β ρ p A) :
    ∃ b : ℕ, 0 < b ∧ μ*(Fintype.card V:ℝ) ≤ b ∧ b ≤ Fintype.card V ∧
      (SteinerDeficientExtraction.DeletionFamily (colourGraph H red region missingColour)
        (fun _ => W) L labels region α ρ C c →
        SteinerDeficientExtraction.DenseFamily (colourHost H red (!missingColour) ⊓ blockGraph W A)
          region b ε p (τ*p)) := by
  let N := Fintype.card V
  have size (i : I) (hi : i ∈ L) (j : J) (hj : j ∈ labels i) : (W j).card = C :=
    uniform j (subA (activeLabels (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)))
  have sumCount : (∑ j ∈ blocks, (W j).card.choose 2) = blocks.card*C.choose 2 :=
    Finset.sum_const_nat (fun j hj => by rw [uniform j hj])
  have pairCount : blocks.card*C.choose 2 = N.choose 2 :=
    sumCount.symm.trans (SteinerEdgeBudget.all_edges W blocks design)
  have designCount : blocks.card*C^2 ≤ 2*N^2 := calc
    _ ≤ blocks.card*(4*C.choose 2) :=
      Nat.mul_le_mul_left _ (SteinerLemma54.square_le_four_choose C C2)
    _ = 4*N.choose 2 := by rw [← pairCount]; ac_rfl
    _ ≤ _ := by
      have twice := SteinerLemma54.twice_choose_le_square N
      omega
  have designMass : (blocks.card:ℝ)*(C:ℝ)^2 ≤ 2*(N:ℝ)^2 := by exact_mod_cast designCount
  have C0 : 0 < C := by omega
  obtain ⟨density,presentRoom,badBudget⟩ := SteinerDeletionPresentBudget.of_matching
    L labels W N C C0 p0.le α0.le β0 ηHalf layerCount majority labelApart matching size
    coverage designMass betaCap mass
  have robust (t : ℕ) (P : SteinerRobustSampling.AdmissibleParts V (Fin t) C β) :
      (((L.biUnion labels) ∩ SteinerRobustSampling.exceptional W blocks P ρ).card:ℝ) ≤
        α*((L.biUnion labels).card:ℝ)/32 := by
    apply badBudget
    have bound := SteinerJointRobustBase.exceptional_le W blocks _ (L.biUnion labels)
      activeLabels good P
    have boundR :
        (((L.biUnion labels) ∩ SteinerRobustSampling.exceptional W blocks P ρ).card:ℝ) ≤
          (⌊2*p*β*blocks.card⌋₊:ℝ) := by exact_mod_cast bound
    exact boundR.trans (Nat.floor_le (by positivity))
  have betaSmall : β ≤ α/16 := by linarith only [betaCap,α0]
  have rhoSmall : ρ ≤ α/16 := by linarith only [rhoCap,betaCap,α0]
  exact SteinerRegionDeletionCells.base_cells H red redSub region missingColour W blocks A design
    subA baseSub L labels activeLabels labelApart matching C c r t₀ C0 c2 r2 ramsey many size
    α0 α1 p0 ε0 ε1 μ0 betaSmall rhoSmall regionSize room threshold width window irregularSmall
    spread blockRoom presentRoom density floorDensity robust

end SteinerRegionDeletionFromRobust
