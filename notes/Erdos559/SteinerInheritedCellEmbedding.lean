import notes.Erdos559.SteinerAnchoredCycleOracle
import notes.Erdos559.SteinerInitialCore

/-!
# The conditional full embedding in inherited cells

Choose the long-cycle decomposition and its distance-two labels. The
core may use extra edges of the larger monochromatic host. The
remaining blocks use the sparse graph and the anchored-cycle
construction. The stochastic and finite numerical bounds are inputs.
-/

open Finset SimpleGraph SteinerCyclePlacement
open scoped Classical

namespace SteinerInheritedCellEmbedding

variable {F V : Type*}

set_option maxHeartbeats 850000 in
theorem embed_given_inherited_cells [Fintype F] [Fintype V] [Nonempty V]
    (T : SimpleGraph F) (R H : SimpleGraph V) (bigger : R ≤ H)
    (degree : ∀ a, T.degree a ≤ 3) (minimum : ℕ)
    (cells : Bool × Fin 10 → Finset V) (apart : Pairwise fun i j => Disjoint (cells i) (cells j))
    (reserve : Finset V)
    (core : ∀ initial : Finset F,
      (∀ U ⊆ initial, ¬ SteinerCycleDecomposition.LongCycle T minimum U) →
      ∃ f : F → V, SteinerCycleEmbedding.ValidOn T H f initial ∧
        ∀ x ∈ initial, f x ∈ reserve)
    {p K α₀ ε₀ d₀ ε d α β gain δ η : ℝ} (hp : 0 < p) (hK : 0 < K)
    (sample : Finset (Sym2 V)) (host : R ≤ fromEdgeSet (sample : Set (Sym2 V)))
    (goodCuts : SteinerReserveGraph.Good p K α₀ sample)
    (goodCommon : SteinerCommonNeighborhoods.Uniform 2 p δ sample)
    (m want full charge : ℕ) (smallTarget : Fintype.card F ≤ m)
    (room : m ≤ Fintype.card V) (linear : α₀*(Fintype.card V : ℝ) ≤ m)
    (cutGap : 4*p*m < (charge:ℝ)) (chargeFit : charge ≤ full-want)
    (spare : want+3*(⌈K/p⌉₊-1) ≤ full)
    (ordinary : ∀ c, want+m ≤ (cells (false,c)).card)
    (startLinks : ∀ a ∈ reserve, ∀ i, full ≤ (SteinerRegularTrimming.links R a (cells i)).card)
    (cycleLinks : ∀ i, ∀ x ∈ cells i, ∀ j, i.2 ≠ j.2 →
      full ≤ (SteinerRegularTrimming.links R x (cells j)).card)
    (eps₀ : 0 < ε₀) (half₀ : ε₀ ≤ 1/2) (d₀nonneg : 0 ≤ d₀)
    (linkRoom : ε₀*p ≤ d₀/4)
    (reserveReg : ∀ i, SparsePairs.Regular R ε₀ p reserve (cells i))
    (reserveDense : ∀ i, d₀ ≤ SparsePairs.density R reserve (cells i))
    (removed : ∀ i, (m:ℝ) ≤ (1/4:ℝ)*(cells i).card)
    (required : ∀ i, (want:ℝ) ≤ d₀/2*(cells i).card)
    (reserveRoom : (m:ℝ) ≤ (1-ε₀)*(reserve.card:ℝ))
    (l w : ℕ) (lp : 2 ≤ l) (lengthRoom : l+l < minimum) (wp : 0 < w)
    (eps : 0 < ε) (alpha : ε < α) (alphaHalf : α ≤ 1/2)
    (beta : ε < β) (betaHalf : β ≤ 1/2)
    (sliceSize : α*(want:ℝ) ≤ w) (reserveSize : (l+l+1)*w ≤ want)
    (small : 2*(ε/α) ≤ 1/4) (densePos : 0 < d-ε*p)
    (trimRoom : (ε/α)*p ≤ (d-ε*p)/4)
    (gainPos : 0 < gain)
    (growth : 2*(ε/α)*(w:ℝ) ≤ gain^(l-2)*((d-ε*p)/2*w))
    (endRoom : β*(want:ℝ) ≤ (1-2*(ε/α))*((3/4:ℝ)*w))
    (midRoom : β*(want:ℝ) + ((l+l+1)*w:ℕ) ≤ want)
    (inherit : ∀ a b : Bool × Fin 10, a ≠ b → ∀ X Y : Finset V,
      X ⊆ cells a → Y ⊆ cells b → X.card = want → Y.card = want →
      ∀ x y : V, x ∉ cells a → x ∉ cells b → y ∉ cells a → y ∉ cells b →
      (∀ u ∈ X, R.Adj u x) → (∀ v ∈ Y, R.Adj v y) →
        SparsePairs.Regular R ε p X Y ∧ d ≤ SparsePairs.density R X Y)
    (expand : ∀ X Y : Finset V, X.Nonempty → Disjoint X Y →
      (X.card:ℝ) < 2*(ε/α)*w →
      (∀ x ∈ X, (d-ε*p)/2*w ≤ (SteinerCycleArms.nextEndpoints R {x} Y).card) →
      min (gain*X.card) (2*(ε/α)*w) ≤ (SteinerCycleArms.nextEndpoints R X Y).card)
    (smallMid : 2*(ε/β) ≤ 1/4)
    (trimRoomMid : (ε/β)*p ≤ (d-ε*p)/4)
    (L k : ℕ) (cardMargin : (L : ℝ) ≤ (3/4:ℝ)*(β*want))
    (linkMargin : (L : ℝ) ≤ (d-ε*p)/2*(β*want))
    (limit : Fin (k+1) → ℝ)
    (banks : ∀ t ≤ m, SteinerLongCycleEmbedding.PathBankBudget (Finset.univ : Finset V)
      t L 3 k p δ η limit) :
    T.IsContained H := by
  obtain ⟨last,height,ends,cycles,remaining,parents⟩ :=
    SteinerCycleDecomposition.ordered T degree minimum
  obtain ⟨label,different⟩ := SteinerCycleColors.ten T degree
  let initial := through height 0
  let sparse := SteinerInitialCore.withoutCore T initial
  obtain ⟨start,valid,inReserve⟩ := core initial remaining
  have outside : ∀ a ∈ initial, ∀ i, start a ∉ cells i := by
    intro a ha i seen
    exact Finset.disjoint_left.mp (reserveReg i).1 (inReserve a ha) seen
  have initialLinks : ∀ a ∈ initial, ∀ i,
      full ≤ (SteinerRegularTrimming.links R (start a) (cells i)).card :=
    fun a ha i => startLinks (start a) (inReserve a ha) i
  have nextEmbed (j : ℕ) (hj : j < last)
      (state : Prefix sparse R initial (through height j) label cells charge) :
      CanEmbed sparse R (through height j) (level height (j+1)) state.place label cells want := by
    have separate : Disjoint initial (level height (j+1)) :=
      (disjoint_next height j).mono_left (prefix_mono height (Nat.zero_le _))
    have long := SteinerInitialCore.longCycle_outside_core separate (cycles j hj)
    have targetSmall : (through height j).card + (level height (j+1)).card ≤ m := by
      rw [← Finset.card_union_of_disjoint (disjoint_next height j)]
      exact (Finset.card_le_univ _).trans smallTarget
    have oldSmall : (through height j).card ≤ m := by omega
    have blockSmall : (level height (j+1)).card ≤ m := by omega
    have blockPos : 0 < (level height (j+1)).card :=
      Finset.card_pos.mpr (SteinerCycleDecomposition.nonempty_of_cycle (cycles j hj))
    have midSmall : (level height (j+1)).card-(l+l)+1 ≤ m := by omega
    apply SteinerAnchoredCycleOracle.canEmbed_from_inheritance_and_banks sample host state
      (disjoint_next height j) apart
      (fun {_ _} ne near => different ne
        (near.imp And.left (fun ⟨u,e₁,e₂⟩ => ⟨u,e₁.1,e₂.1⟩)))
      reserve minimum 3 want (by decide)
      (fun a => (SteinerInitialCore.withoutCore_degree T initial a).trans (degree a))
      long eps₀ half₀ d₀nonneg linkRoom
      (fun i _ b => reserveReg (b,label i)) (fun i _ b => reserveDense (b,label i))
      (fun i _ b => (by exact_mod_cast oldSmall : ((through height j).card:ℝ) ≤ m).trans (removed (b,label i)))
      (fun i _ b => required (b,label i)) ?_ l w lp lengthRoom wp
      eps hp.le alpha alphaHalf beta betaHalf sliceSize reserveSize small densePos trimRoom gainPos
      growth endRoom midRoom ?_ expand smallMid trimRoomMid L k cardMargin linkMargin
      goodCommon limit (banks _ midSmall)
    · have h : (level height (j+1)).card + (through height j).card ≤ m := by omega
      exact (Nat.cast_le.mpr h).trans reserveRoom
    · intro a b ne X Y hx hy nx ny x y _ _ xa xb ya yb adjX adjY
      exact inherit a b ne X Y hx hy nx ny x y xa xb ya yb adjX adjY
  obtain ⟨f,valid,_⟩ := SteinerInitialCore.embed_levels_with_core T R H bigger degree height last
    ends label (fun {_ _} e => different e.ne (.inl e)) cells apart start valid outside
    hp hK sample goodCuts host m want full charge smallTarget room linear cutGap chargeFit spare
    ordinary initialLinks cycleLinks parents nextEmbed
  exact SteinerCycleEmbedding.contained_of_valid T H f valid

end SteinerInheritedCellEmbedding
