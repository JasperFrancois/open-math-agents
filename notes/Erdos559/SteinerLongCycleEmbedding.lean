import notes.Erdos559.SteinerCycleArms
import notes.Erdos559.SteinerUnsplitPath

/-!
# An anchored long cycle from the finite bank bounds

The two arms supply the endpoint pools of the middle path. All middle
pools are kept inside their original anchored candidate pools.
Simultaneous degree pruning yields the links required by the finite
bank-splitting and occupancy proofs. This realizes the middle-path
oracle in the long-cycle construction.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerLongCycleEmbedding

variable {V : Type*}

/-- The quantitative inequalities used by the finite bank-splitting and
occupancy proofs. The ambient set `U` contains all candidates and no
anchor. -/
structure PathBankBudget [Fintype V] (U : Finset V) (t L Δ k : ℕ)
    (p δ η : ℝ) (limit : Fin (k+1) → ℝ) : Prop where
  separation : 2*δ ≤ η
  positive : 0 < η*(Fintype.card V : ℝ)*p^2
  supply : η*(Fintype.card V : ℝ)*p^2 ≤ (L : ℝ)/(8*(k+1))
  splitting : (t : ℝ)*((U.card : ℝ)+1)*(k+1)*
    (2*Real.exp (-(L : ℝ)/(96*(k+1)))) < 1
  first_bank : (t : ℝ) < limit 0
  next_bank : ∀ b : Fin (k+1), 0 < b.val →
    2*((Δ+1 : ℕ) : ℝ)*limit (SteinerTreeJoin.previous b) ≤
      limit b*(η-2*δ)*Fintype.card V*p^2
  small_bank : ∀ b : Fin (k+1), 0 < b.val → (⌈limit b⌉₊ : ℝ)*p^2 ≤ δ/4
  last_bank : limit (Fin.last k) ≤ 1

set_option maxHeartbeats 850000 in
/-- Prune the sparse regular path of candidates and embed the exact
path graph. The original anchor adjacencies are preserved since pruning
only removes candidates. -/
theorem path_of_regular_candidates [Fintype V] [Nonempty V] {t k : ℕ}
    (sample : Finset (Sym2 V)) (G : SimpleGraph V)
    (host : G ≤ fromEdgeSet (sample : Set (Sym2 V)))
    {p δ η ε d b : ℝ} (good : SteinerCommonNeighborhoods.Uniform 2 p δ sample)
    (p0 : 0 ≤ p) (e0 : 0 < ε) (small : 2*ε ≤ 1/4) (d0 : 0 ≤ d)
    (room : ε*p ≤ d/4) (U : Finset V)
    (candidate : Fin t → Finset V) (into : ∀ i, candidate i ⊆ U)
    (size : ∀ i, b ≤ ((candidate i).card : ℝ))
    (regular : ∀ ⦃i j⦄, (pathGraph t).Adj i j →
      SparsePairs.Regular G ε p (candidate i) (candidate j) ∧
        d ≤ SparsePairs.density G (candidate i) (candidate j))
    (anchor : Fin t → V) (Δ : ℕ)
    (outside : ∀ i, anchor i ∉ U)
    (anchored : ∀ i, ∀ x ∈ candidate i, G.Adj x (anchor i))
    (repetition : ∀ x : V, ((Finset.univ : Finset (Fin t)).filter fun i => anchor i = x).card ≤ Δ)
    (L : ℕ) (cardMargin : (L : ℝ) ≤ (3/4:ℝ)*b)
    (linkMargin : (L : ℝ) ≤ d/2*b)
    (limit : Fin (k+1) → ℝ) (banks : PathBankBudget U t L Δ k p δ η limit) :
    ∃ f : (pathGraph t).Copy G, ∀ i, f i ∈ candidate i := by
  obtain ⟨trimmed, keep, links⟩ :=
    SteinerCycleArms.trim_path_pools G t candidate e0 small p0 d0 room
      (fun {_ _} edge => (regular edge).1) (fun {_ _} edge => (regular edge).2)
  have retained (i : Fin t) : L ≤ (trimmed i).card := by
    have low := mul_le_mul_of_nonneg_left (size i) (by norm_num : (0:ℝ) ≤ 3/4)
    exact_mod_cast cardMargin.trans (low.trans (keep i).2)
  have supply (i : Fin t) (pos : 0 < i.val) (x : V)
      (hx : x ∈ trimmed (SteinerGreedyPath.predecessor i)) :
      L ≤ (SteinerRegularTrimming.links G x (trimmed i)).card := by
    have edge : (pathGraph t).Adj (SteinerGreedyPath.predecessor i) i :=
      pathGraph_adj.mpr (.inl (by change i.val-1+1=i.val; omega))
    have links' := (links edge).2.2 x hx
    have low := mul_le_mul_of_nonneg_left (size i) (by positivity : 0 ≤ d/2)
    have eq : SteinerCycleArms.nextEndpoints G {x} (trimmed i) =
        SteinerRegularTrimming.links G x (trimmed i) := by
      ext y
      simp only [SteinerCycleArms.mem_nextEndpoints, SteinerRegularTrimming.links,
        Finset.mem_filter, Finset.mem_singleton, exists_eq_left]
    rw [eq] at links'
    exact_mod_cast linkMargin.trans (low.trans links')
  obtain ⟨f, fit⟩ := SteinerEmbeddingBanks.path_of_candidates sample G host
    banks.separation good U trimmed (fun i => (keep i).1.trans (into i))
    anchor Δ repetition outside (fun i x hx => anchored i x ((keep i).1 hx))
    L retained supply banks.positive banks.supply banks.splitting limit banks.first_bank
    banks.next_bank banks.small_bank banks.last_bank
  exact ⟨f, fun i => (keep i).1 (fit i)⟩

set_option maxHeartbeats 1000000 in
/-- With explicit expansion and bank budgets, the construction
embeds an anchored long cycle in its given cyclic candidate pools. -/
theorem long_cycle_from_anchored_banks [Fintype V] [Nonempty V]
    (sample : Finset (Sym2 V)) (G : SimpleGraph V)
    (host : G ≤ fromEdgeSet (sample : Set (Sym2 V))) (pool : ℕ → Finset V)
    (l m M w : ℕ) (lp : 2 ≤ l) (mp : 0 < m) (wp : 0 < w)
    (size : ∀ i < l+m+l, (pool i).card = M)
    {ε p d α β gain δ η : ℝ}
    (eps : 0 < ε) (hp : 0 ≤ p) (alpha : ε < α) (alphaHalf : α ≤ 1/2)
    (beta : ε < β) (betaHalf : β ≤ 1/2)
    (sliceSize : α*(M:ℝ) ≤ w)
    (reserveSize : (l+l+1)*w ≤ M)
    (small : 2*(ε/α) ≤ 1/4) (densePos : 0 < d-ε*p)
    (trimRoom : (ε/α)*p ≤ (d-ε*p)/4)
    (gainPos : 0 < gain)
    (growth : 2*(ε/α)*(w:ℝ) ≤ gain^(l-2)*((d-ε*p)/2*w))
    (endRoom : β*(M:ℝ) ≤ (1-2*(ε/α))*((3/4:ℝ)*w))
    (midRoom : β*(M:ℝ) + ((l+l+1)*w:ℕ) ≤ M)
    (regular : SteinerCycleArms.CyclicRegular G pool (l+m+l) ε p d)
    (expand : ∀ X Y : Finset V, X.Nonempty → Disjoint X Y →
      (X.card:ℝ) < 2*(ε/α)*w →
      (∀ x ∈ X, (d-ε*p)/2*w ≤ (SteinerCycleArms.nextEndpoints G {x} Y).card) →
      min (gain*X.card) (2*(ε/α)*w) ≤ (SteinerCycleArms.nextEndpoints G X Y).card)
    (U : Finset V) (into : ∀ i : Fin (m+1), pool (l+i.val) ⊆ U)
    (anchor : Fin (m+1) → V) (Δ : ℕ) (outside : ∀ i, anchor i ∉ U)
    (anchored : ∀ (i : Fin (m+1)), ∀ x ∈ pool (l+i.val), G.Adj x (anchor i))
    (repetition : ∀ x : V, ((Finset.univ : Finset (Fin (m+1))).filter fun i => anchor i = x).card ≤ Δ)
    (smallMid : 2*(ε/β) ≤ 1/4)
    (trimRoomMid : (ε/β)*p ≤ (d-ε*p)/4)
    (L k : ℕ) (cardMargin : (L : ℝ) ≤ (3/4:ℝ)*(β*M))
    (linkMargin : (L : ℝ) ≤ (d-ε*p)/2*(β*M))
    (good : SteinerCommonNeighborhoods.Uniform 2 p δ sample)
    (limit : Fin (k+1) → ℝ) (banks : PathBankBudget U (m+1) L Δ k p δ η limit) :
    ∃ f : (cycleGraph (l+m+l)).Copy G, ∀ i, f i ∈ pool i.val := by
  apply SteinerCycleArms.long_cycle_from_middle_oracle G pool l m M w lp mp wp size
    eps hp alpha alphaHalf beta betaHalf sliceSize reserveSize small densePos trimRoom
    gainPos growth endRoom midRoom regular expand
  intro W fit reg
  exact path_of_regular_candidates sample G host good hp
    (div_pos eps (eps.trans beta)) smallMid densePos.le trimRoomMid
    U W (fun i => (fit i).1.trans (into i)) (fun i => (fit i).2) reg
    anchor Δ outside (fun i x hx => anchored i x ((fit i).1 hx)) repetition
    L cardMargin linkMargin limit banks

end SteinerLongCycleEmbedding
