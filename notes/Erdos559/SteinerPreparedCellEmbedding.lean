import notes.Erdos559.SteinerPreparedInheritedCells
import notes.Erdos559.SteinerInheritedCellEmbedding
import notes.Erdos559.SteinerCoreUniversal
import notes.Erdos559.SteinerArmExpansionEvent
import notes.Erdos559.SteinerEmbeddingBudget
import notes.Erdos559.SteinerAdditivePair

/-!
# Embedding a subcubic graph in prepared cells

The core uses a copy in the larger monochromatic host. The cycles use
the active sparse graph, with expansion from the upper cut event and
candidate banks from geometric occupancy bounds.
-/

open Finset SimpleGraph
open SteinerPreparedInheritedCells SteinerInheritancePruning
open scoped Classical

namespace SteinerPreparedCellEmbedding

variable {V : Type*}

private theorem active_density_le_one (G : SimpleGraph V) (X Y : Finset V) :
    SparsePairs.density G X Y ≤ 1 := by
  by_cases x : 0 < X.card
  · by_cases y : 0 < Y.card
    · exact AdditiveRedCut.density_le_one G X Y x y
    · have eq : Y.card = 0 := by omega
      unfold SparsePairs.density
      simp [eq]
  · have eq : X.card = 0 := by omega
    unfold SparsePairs.density
    simp [eq]

private theorem inherited_density_le_one [Fintype V] {R : SimpleGraph V}
    {original : Cell → Finset V} {p ε₀ d₀ ε d : ℝ} {want full : ℕ}
    (data : Prepared R original p ε₀ d₀ ε d want full)
    (reserve : data.reserve.Nonempty) (fit : want ≤ full) :
    d ≤ 1 := by
  let i : Label := (false,0)
  let j : Label := (true,0)
  have different : i ≠ j := by decide
  obtain ⟨x,hx⟩ := reserve
  have xi : x ∉ data.cells i := fun hi =>
    Finset.disjoint_left.mp (data.reserveReg i).1 hx hi
  have xj : x ∉ data.cells j := fun hj =>
    Finset.disjoint_left.mp (data.reserveReg j).1 hx hj
  let G := onActive R data.active
  obtain ⟨X,xLinks,xSize⟩ := Finset.exists_subset_card_eq
    (fit.trans (data.startLinks x hx i))
  obtain ⟨Y,yLinks,ySize⟩ := Finset.exists_subset_card_eq
    (fit.trans (data.startLinks x hx j))
  have inCell {label : Label} {A : Finset V}
      (included : A ⊆ SteinerRegularTrimming.links G x (data.cells label)) :
      A ⊆ data.cells label := fun _ h => (Finset.mem_filter.mp (included h)).1
  have edge {label : Label} {A : Finset V}
      (included : A ⊆ SteinerRegularTrimming.links G x (data.cells label)) :
      ∀ a ∈ A, G.Adj a x := fun _ h => (Finset.mem_filter.mp (included h)).2.symm
  have lower := (data.inherit i j different X Y (inCell xLinks) (inCell yLinks)
    xSize ySize x x xi xj xi xj (edge xLinks) (edge yLinks)).2
  exact lower.trans (active_density_le_one G X Y)

/-- A reserved-cell universe for tree blow-ups embeds every induced
core arising in the long-cycle decomposition. -/
theorem valid_core_of_universal {F : Type} [Fintype F] [Nonempty V]
    (T : SimpleGraph F) (coreHost H : SimpleGraph V) (reserve : Finset V)
    (degree : ∀ a, T.degree a ≤ 3) (minimum m : ℕ) (minimum3 : 3 ≤ minimum) (m1 : 1 ≤ m)
    (targetRoom : Fintype.card F ≤ m)
    (universal : let L := minimum-1
      let C := (L/2+2)*3^(L/2+1)
      SteinerMonochromaticTree.Universal
        (SteinerMatchingLayerMono.restrictTo coreHost reserve ⊓ H) m (3*C+2) C)
    (initial : Finset F)
    (short : ∀ U ⊆ initial, ¬ SteinerCycleDecomposition.LongCycle T minimum U) :
    ∃ f : F → V, SteinerCycleEmbedding.ValidOn T H f initial ∧
      ∀ x ∈ initial, f x ∈ reserve := by
  let L := minimum-1
  let C := (L/2+2)*3^(L/2+1)
  have two : 2 ≤ C := by
    calc
      2 ≤ L/2+2 := by omega
      _ = (L/2+2)*1 := (Nat.mul_one _).symm
      _ ≤ C := Nat.mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 3))
  obtain ⟨A,finite,S,tree,order,deg,⟨includeCore⟩⟩ :=
    SteinerLayeringTree.core_blowup T initial 3 minimum (by decide) minimum3 degree short
  let : Fintype A := finite
  have enough : Fintype.card A ≤ m :=
    order.trans (max_le m1 ((Finset.card_le_univ initial).trans targetRoom))
  obtain ⟨place⟩ := SteinerLayeringTree.universal_in_cell coreHost H reserve two universal A S
    tree enough deg
  let f (x : F) : V := if hx : x ∈ initial then (place (includeCore ⟨x,hx⟩)).val
    else Classical.choice inferInstance
  have agrees (x : F) (hx : x ∈ initial) : f x = (place (includeCore ⟨x,hx⟩)).val :=
    dif_pos hx
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro x hx y hy same
    rw [agrees x hx,agrees y hy] at same
    exact congrArg Subtype.val (includeCore.injective (place.injective (Subtype.ext same)))
  · intro x hx y hy xy
    rw [agrees x hx,agrees y hy]
    exact place.toHom.map_adj (includeCore.toHom.map_adj
      (show (T.induce (initial : Set F)).Adj ⟨x,hx⟩ ⟨y,hy⟩ from xy))
  · intro x hx
    rw [agrees x hx]
    exact (place (includeCore ⟨x,hx⟩)).property

/-- The geometric occupancy budget supplies all bank hypotheses
uniformly for paths of at most the target order. -/
theorem geometric_path_banks [Fintype V] (m L k : ℕ) (Npos : 0 < Fintype.card V)
    {p δ η c : ℝ} (p0 : 0 < p) (η0 : 0 < η) (c0 : 0 ≤ c) (gap : 2*δ < η)
    (scale : 8 ≤ (η-2*δ)*(Fintype.card V : ℝ)*p^2)
    (small : c*(8/(η-2*δ)) + p^2 ≤ δ/4)
    (first : (m:ℝ) < c*(Fintype.card V : ℝ))
    (last : c*(Fintype.card V : ℝ)*
      (8/(η-2*δ)/((Fintype.card V : ℝ)*p^2))^k ≤ 1)
    (supply : η*(Fintype.card V : ℝ)*p^2 ≤ (L:ℝ)/(8*(k+1)))
    (split : (m:ℝ)*((Fintype.card V : ℝ)+1)*(k+1)*
      (2*Real.exp (-(L:ℝ)/(96*(k+1)))) < 1) :
    ∃ limit : Fin (k+1) → ℝ, ∀ t ≤ m,
      SteinerLongCycleEmbedding.PathBankBudget (Finset.univ : Finset V)
        t L 3 k p δ η limit := by
  let N := Fintype.card V
  let ratio := 8/(η-2*δ)/((N:ℝ)*p^2)
  let limit (b : Fin (k+1)) := c*(N:ℝ)*ratio^b.val
  have raw := SteinerEmbeddingBanks.geometric_budgets N k 4 Npos p0 c0 gap
    (by norm_num [N]; exact scale) (by norm_num [N]; exact small)
  have certified :
      limit 0 = c*N ∧
      (∀ b : Fin (k+1), 0 < b.val →
        8*limit (SteinerTreeJoin.previous b) = limit b*(η-2*δ)*N*p^2) ∧
      ∀ b : Fin (k+1), 0 < b.val → (⌈limit b⌉₊ : ℝ)*p^2 ≤ δ/4 := by
    norm_num [limit,ratio] at raw ⊢
    exact raw
  refine ⟨limit,?_⟩
  intro t tFit
  have tLe : (t:ℝ) ≤ m := by exact_mod_cast tFit
  refine {
    separation := gap.le
    positive := by positivity
    supply := supply
    splitting := ?_
    first_bank := tLe.trans_lt (certified.1.symm ▸ first)
    next_bank := ?_
    small_bank := certified.2.2
    last_bank := ?_ }
  · rw [Finset.card_univ]
    refine lt_of_le_of_lt ?_ split
    gcongr
  · intro b hb
    norm_num
    exact (certified.2.1 b hb).le
  · simpa [limit,ratio,N] using last


set_option maxHeartbeats 850000 in
/-- Prepared cells, the monochromatic reserve universe, and finite
random-host budgets yield an actual copy of the subcubic target. -/
theorem embed {F : Type} [Fintype F] [Fintype V] [Nonempty V]
    (T : SimpleGraph F) (R H coreHost : SimpleGraph V) (bigger : R ≤ H)
    (degree : ∀ a, T.degree a ≤ 3) (minimum : ℕ)
    (original : Cell → Finset V) {p K α₀ ε₀ d₀ ε d α β ell δ η c : ℝ}
    (m want full : ℕ) (data : Prepared R original p ε₀ d₀ ε d want full)
    (m1 : 1 ≤ m) (smallTarget : Fintype.card F ≤ m)
    (universal : let L := minimum-1
      let C := (L/2+2)*3^(L/2+1)
      SteinerMonochromaticTree.Universal
        (SteinerMatchingLayerMono.restrictTo coreHost data.reserve ⊓ H) m (3*C+2) C)
    (p0 : 0 < p) (K0 : 0 < K)
    (sample : Finset (Sym2 V)) (host : R ≤ fromEdgeSet (sample : Set (Sym2 V)))
    (goodCuts : SteinerReserveGraph.Good p K α₀ sample)
    (goodCommon : SteinerCommonNeighborhoods.Uniform 2 p δ sample)
    (goodArm : SteinerArmExpansionEvent.Good p ell sample)
    (linear : α₀*(Fintype.card V : ℝ) ≤ m)
    (cutGap : 4*p*m < ((full-want : ℕ) : ℝ))
    (spare : want+3*(⌈K/p⌉₊-1) ≤ full)
    (eps₀ : 0 < ε₀) (half₀ : ε₀ ≤ 1/2) (d₀nonneg : 0 ≤ d₀)
    (linkRoom : ε₀*p ≤ d₀/4)
    (targetRoom : ∀ i : Label, (m:ℝ) ≤ (1/4:ℝ)*((3/8:ℝ)*(original (some i)).card))
    (candidateRoom : ∀ i : Label, (want:ℝ) ≤ d₀/2*((3/8:ℝ)*(original (some i)).card))
    (reserveCapacity : (m:ℝ) ≤ (1-ε₀)*((3/8:ℝ)*(original none).card))
    (l w : ℕ) (lp : 2 ≤ l) (lengthRoom : l+l < minimum) (wp : 0 < w)
    (eps : 0 < ε) (alpha : ε < α) (alphaHalf : α ≤ 1/2)
    (beta : ε < β) (betaHalf : β ≤ 1/2)
    (sliceSize : α*(want:ℝ) ≤ w) (reserveSize : (l+l+1)*w ≤ want)
    (small : 2*(ε/α) ≤ 1/4) (densePos : 0 < d-ε*p)
    (trimRoom : (ε/α)*p ≤ (d-ε*p)/4)
    (ell0 : 0 < ell)
    (armDegree : ell*(Fintype.card V : ℝ)*p^2 ≤ (d-ε*p)/2*w)
    (armExit : 2*(ε/α)*(w:ℝ) ≤ ell*(Fintype.card V : ℝ)*p/2)
    (armGrowth : ell*(Fintype.card V : ℝ)*p/2 ≤
      (ell*(Fintype.card V : ℝ)*p^2/(48*Real.log (Fintype.card V)))^(l-2)*
        (ell*(Fintype.card V : ℝ)*p^2))
    (endRoom : β*(want:ℝ) ≤ (1-2*(ε/α))*((3/4:ℝ)*w))
    (midRoom : β*(want:ℝ) + ((l+l+1)*w : ℕ) ≤ want)
    (smallMid : 2*(ε/β) ≤ 1/4)
    (trimRoomMid : (ε/β)*p ≤ (d-ε*p)/4)
    (L k : ℕ) (linkMargin : (L:ℝ) ≤ (d-ε*p)/2*(β*want))
    (η0 : 0 < η) (c0 : 0 ≤ c) (bankGap : 2*δ < η)
    (bankScale : 8 ≤ (η-2*δ)*(Fintype.card V : ℝ)*p^2)
    (bankSmall : c*(8/(η-2*δ)) + p^2 ≤ δ/4)
    (bankFirst : (m:ℝ) < c*(Fintype.card V : ℝ))
    (bankLast : c*(Fintype.card V : ℝ)*
      (8/(η-2*δ)/((Fintype.card V : ℝ)*p^2))^k ≤ 1)
    (bankSupply : η*(Fintype.card V : ℝ)*p^2 ≤ (L:ℝ)/(8*(k+1)))
    (bankSplit : (m:ℝ)*((Fintype.card V : ℝ)+1)*(k+1)*
      (2*Real.exp (-(L:ℝ)/(96*(k+1)))) < 1) :
    T.IsContained H := by
  let G := onActive R data.active
  let N := Fintype.card V
  let τ := ell*(N:ℝ)*p^2
  let gain := τ/(48*Real.log N)
  have Gsub : G ≤ R := onActive_le R data.active
  have Gsample : G ≤ fromEdgeSet (sample : Set (Sym2 V)) := Gsub.trans host
  have mPos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have removed (i : Label) : (m:ℝ) ≤ (1/4:ℝ)*(data.cells i).card :=
    (targetRoom i).trans (mul_le_mul_of_nonneg_left (data.cellSizes i) (by norm_num))
  have required (i : Label) : (want:ℝ) ≤ d₀/2*(data.cells i).card :=
    (candidateRoom i).trans (mul_le_mul_of_nonneg_left (data.cellSizes i) (by positivity))
  have reserveRoom : (m:ℝ) ≤ (1-ε₀)*(data.reserve.card:ℝ) :=
    reserveCapacity.trans (mul_le_mul_of_nonneg_left data.reserveSize (by linarith))
  have reservePos : 0 < (data.reserve.card:ℝ) := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith) h))
      (mPos.trans_le reserveRoom)
  have reserveNe : data.reserve.Nonempty := Finset.card_pos.mp (by exact_mod_cast reservePos)
  have cellNe (i : Label) : (data.cells i).Nonempty := by
    apply Finset.card_pos.mp
    have cardPos : 0 < ((data.cells i).card:ℝ) := by
      linarith only [mPos, removed i]
    exact_mod_cast cardPos
  have Ntwo : 2 ≤ N := by
    let i : Label := (false,0)
    obtain ⟨x,hx⟩ := reserveNe
    obtain ⟨y,hy⟩ := cellNe i
    have ne : x ≠ y := fun eq =>
      Finset.disjoint_left.mp (data.reserveReg i).1 hx (eq.symm ▸ hy)
    simpa [N,ne] using (Finset.card_le_univ ({x,y} : Finset V))
  have Npos : 0 < N := by omega
  have NposR : 0 < (N:ℝ) := by exact_mod_cast Npos
  have room : m ≤ N := by
    have bound : (m:ℝ) ≤ data.reserve.card :=
      reserveRoom.trans (mul_le_of_le_one_left (by positivity) (by linarith))
    exact (Nat.cast_le.mp bound).trans (Finset.card_le_univ _)
  have d₀one : d₀ ≤ 1 :=
    (data.reserveDense (false,0)).trans (active_density_le_one G _ _)
  have ordinary (i : Fin 10) : want+m ≤ (data.cells (false,i)).card := by
    have cap := (required (false,i)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [d₀one] : d₀/2 ≤ 1/2)
        (Nat.cast_nonneg (data.cells (false,i)).card))
    have moved := removed (false,i)
    exact_mod_cast (show (want:ℝ)+m ≤ (data.cells (false,i)).card by linarith)
  have wantFull : want ≤ full := by omega
  have dOne : d ≤ 1 := inherited_density_le_one data reserveNe wantFull
  have cardMargin : (L:ℝ) ≤ (3/4:ℝ)*(β*want) := by
    have margin : (d-ε*p)/2 ≤ (3/4:ℝ) := by
      linarith only [dOne,mul_nonneg eps.le p0.le]
    exact linkMargin.trans (mul_le_mul_of_nonneg_right margin
      (mul_nonneg (eps.trans beta).le (Nat.cast_nonneg _)))
  have gPos : 0 < gain := by
    have logPos : 0 < Real.log N :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    dsimp [gain,τ]
    positivity
  have growth : 2*(ε/α)*(w:ℝ) ≤ gain^(l-2)*((d-ε*p)/2*w) :=
    (armExit.trans armGrowth).trans (mul_le_mul_of_nonneg_left armDegree
      (pow_nonneg gPos.le _))
  have expand : ∀ X Y : Finset V, X.Nonempty → Disjoint X Y →
      (X.card:ℝ) < 2*(ε/α)*w →
      (∀ x ∈ X, (d-ε*p)/2*w ≤ (SteinerCycleArms.nextEndpoints G {x} Y).card) →
      min (gain*X.card) (2*(ε/α)*w) ≤ (SteinerCycleArms.nextEndpoints G X Y).card := by
    intro X Y ne apart _ links
    have every (x : V) (hx : x ∈ X) :
        τ ≤ (SteinerRegularTrimming.links G x Y).card := by
      have eq : SteinerCycleArms.nextEndpoints G ({x} : Finset V) Y =
          SteinerRegularTrimming.links G x Y := by
        ext u
        simp only [SteinerCycleArms.mem_nextEndpoints,SteinerRegularTrimming.links,
          Finset.mem_filter,Finset.mem_singleton,exists_eq_left]
      exact armDegree.trans (eq ▸ links x hx)
    exact (min_le_min_left _ armExit).trans
      (SteinerArmExpansionEvent.neighbor_expand sample goodArm Ntwo G Gsample X Y ne apart every).le
  obtain ⟨limit,banks⟩ := geometric_path_banks (V:=V) m L k Npos
    p0 η0 c0 bankGap bankScale bankSmall bankFirst bankLast bankSupply bankSplit
  exact SteinerInheritedCellEmbedding.embed_given_inherited_cells T G H (Gsub.trans bigger)
    degree minimum data.cells data.apart data.reserve
    (valid_core_of_universal T coreHost H data.reserve degree minimum m (by omega)
      m1 smallTarget universal)
    p0 K0 sample Gsample goodCuts goodCommon m want full (full-want) smallTarget room linear
    cutGap le_rfl spare ordinary data.startLinks data.cycleLinks
    eps₀ half₀ d₀nonneg linkRoom data.reserveReg data.reserveDense removed required reserveRoom
    l w lp lengthRoom wp eps alpha alphaHalf beta betaHalf sliceSize reserveSize
    small densePos trimRoom gPos growth endRoom midRoom data.inherit expand
    smallMid trimRoomMid L k cardMargin linkMargin limit banks

end SteinerPreparedCellEmbedding

