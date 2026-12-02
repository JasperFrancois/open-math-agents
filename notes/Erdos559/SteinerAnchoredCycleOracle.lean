import notes.Erdos559.SteinerCycleDecomposition
import notes.Erdos559.SteinerCycleAnchorSupply
import notes.Erdos559.SteinerLongCycleEmbedding

/-!
# An indexed anchored-cycle solver in the outer placement

The outer placement supplies free candidates in its chosen cells.
Prepare real and artificial anchors, transport the candidate problem
to the cycle graph, and transport the resulting copy back to the
induced block. No injectivity or candidate constraint is required
outside that block.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerAnchoredCycleOracle

variable {F V C : Type*}

set_option maxHeartbeats 850000 in
theorem canEmbed_of_anchored_cycles [Fintype F] [Nonempty V]
    {T : SimpleGraph F} {G : SimpleGraph V} {initial old block : Finset F}
    {label : F → C} {cells : Bool × C → Finset V} {charge : ℕ}
    (state : SteinerCyclePlacement.Prefix T G initial old label cells charge)
    (disjoint : Disjoint old block)
    (apart : Pairwise fun i j => Disjoint (cells i) (cells j))
    (different : ∀ ⦃x y⦄, x ≠ y →
      (T.Adj x y ∨ ∃ z, T.Adj x z ∧ T.Adj z y) → label x ≠ label y)
    (reserve : Finset V) (minimum Δ want : ℕ) (deltaPos : 0 < Δ)
    (degree : ∀ i, T.degree i ≤ Δ)
    (cycle : SteinerCycleDecomposition.LongCycle T minimum block)
    {ε p d : ℝ} (eps : 0 < ε) (half : ε ≤ 1/2) (d0 : 0 ≤ d)
    (linkRoom : ε*p ≤ d/4)
    (reserveReg : ∀ i ∈ block, ∀ b : Bool, SparsePairs.Regular G ε p reserve (cells (b,label i)))
    (reserveDense : ∀ i ∈ block, ∀ b : Bool, d ≤ SparsePairs.density G reserve (cells (b,label i)))
    (removed : ∀ i ∈ block, ∀ b : Bool, (old.card:ℝ) ≤ (1/4:ℝ)*(cells (b,label i)).card)
    (required : ∀ i ∈ block, ∀ b : Bool, (want:ℝ) ≤ d/2*(cells (b,label i)).card)
    (reserveSize : ((block.card+old.card:ℕ):ℝ) ≤ (1-ε)*(reserve.card:ℝ))
    (solve : ∀ (n : ℕ) (iso : T.induce (block : Set F) ≃g cycleGraph n),
      minimum ≤ n → 3 ≤ n → ∀ (side : F → Bool) (U : Finset V)
        (anchor : Fin n → V) (pool : Fin n → Finset V),
      (∀ i, pool i ⊆ cells (side (iso.symm i).val,label (iso.symm i).val) ∧
        pool i ⊆ U ∧ (pool i).card = want ∧ anchor i ∉ U ∧
        anchor i ∈ old.image state.place ∪ reserve ∧ ∀ x ∈ pool i, G.Adj x (anchor i)) →
      (∀ ⦃i j⦄, i=j ∨ (cycleGraph n).Adj i j →
        anchor i ∉ cells (side (iso.symm j).val,label (iso.symm j).val)) →
      (∀ x : V, ((Finset.univ : Finset (Fin n)).filter fun i => anchor i = x).card ≤ Δ) →
      ∃ copy : (cycleGraph n).Copy G, ∀ i, copy i ∈ pool i) :
    SteinerCyclePlacement.CanEmbed T G old block state.place label cells want := by
  intro side supply
  let chosen (i : F) := cells (side i,label i)
  let U := block.biUnion (SteinerCycleAnchorSupply.available T G old state.place chosen)
  obtain ⟨anchor,S,fit,route,repetition⟩ :=
    SteinerCycleAnchorSupply.prepare_anchored_pools T G old block state.place state.valid.1
      chosen reserve Δ want deltaPos degree eps half d0 linkRoom
      (fun i hi => reserveReg i hi (side i)) (fun i hi => reserveDense i hi (side i))
      (fun i hi unattached => SteinerCycleAnchorSupply.retained_of_quarter T G old state.place
        chosen i unattached (removed i hi (side i)))
      (fun i hi _ => required i hi (side i)) (fun i hi _ => supply i hi) reserveSize
  obtain ⟨n,long,three,⟨iso⟩⟩ := cycle
  let vertex (i : Fin n) : F := (iso.symm i).val
  let pool (i : Fin n) := S (vertex i)
  let anchored (i : Fin n) := anchor (vertex i)
  have inBlock (i : Fin n) : vertex i ∈ block := (iso.symm i).property
  have indexed (i : Fin n) :
      pool i ⊆ cells (side (iso.symm i).val,label (iso.symm i).val) ∧
        pool i ⊆ U ∧ (pool i).card = want ∧ anchored i ∉ U ∧
        anchored i ∈ old.image state.place ∪ reserve ∧ ∀ x ∈ pool i, G.Adj x (anchored i) := by
    obtain ⟨sub,card,outside,adj⟩ := fit (vertex i) (inBlock i)
    refine ⟨sub.trans (SteinerCycleAnchorSupply.available_subset_cell T G old state.place chosen _),
      ?_,card,outside,?_,adj⟩
    · intro x hx
      exact Finset.mem_biUnion.mpr ⟨vertex i,inBlock i,sub hx⟩
    · change anchor (vertex i) ∈ old.image state.place ∪ reserve
      rcases route (vertex i) (inBlock i) with ⟨a,ha,_,eq⟩ | dummy
      · rw [eq]
        exact Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ ha))
      · exact Finset.mem_union.mpr (.inr dummy)
  have outside ⦃i j : Fin n⦄ (near : i=j ∨ (cycleGraph n).Adj i j) :
      anchored i ∉ cells (side (iso.symm j).val,label (iso.symm j).val) := by
    apply SteinerCycleAnchorSupply.outside_endpoint_cell state disjoint apart different reserve side anchor
      (fun j hj => (reserveReg j hj (side j)).1) route (inBlock i) (inBlock j)
    rcases near with eq | edge
    · exact .inl (congrArg vertex eq)
    · exact .inr ((SimpleGraph.Iso.map_adj_iff (SimpleGraph.Iso.symm iso)).mpr edge)
  have fibers (x : V) :
      ((Finset.univ : Finset (Fin n)).filter fun i => anchored i = x).card ≤ Δ := by
    rw [show ((Finset.univ : Finset (Fin n)).filter fun i => anchored i = x).card =
      (block.filter fun i => anchor i = x).card from
        SteinerCycleAnchorSupply.reindexed_repetition iso.toEquiv anchor x]
    exact repetition x
  obtain ⟨copy, fits⟩ := solve n iso long three side U anchored pool indexed outside fibers
  let g (v : F) : V :=
    if h : v ∈ block then copy (iso ⟨v,h⟩) else Classical.choice inferInstance
  have agree (v : F) (hv : v ∈ block) : g v = copy (iso ⟨v,hv⟩) := dif_pos hv
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro a ha b hb eq
    rw [agree a ha,agree b hb] at eq
    exact congrArg (fun z : (block : Set F) => z.val) (iso.injective (copy.injective eq))
  · intro a ha b hb e
    rw [agree a ha,agree b hb]
    exact copy.toHom.map_adj (iso.toHom.map_adj (show
      (T.induce (block : Set F)).Adj ⟨a,ha⟩ ⟨b,hb⟩ from e))
  · intro a ha
    rw [agree a ha]
    have use := fits (iso ⟨a,ha⟩)
    have eq : vertex (iso ⟨a,ha⟩) = a :=
      congrArg (fun z : (block : Set F) => z.val) (RelIso.symm_apply_apply iso _)
    change copy (iso ⟨a,ha⟩) ∈ S (vertex (iso ⟨a,ha⟩)) at use
    rw [eq] at use
    exact (fit a ha).1 use

set_option maxHeartbeats 850000 in
/-- Use the checked arm-and-bank construction directly on the indexed
candidate pools supplied by the outer oracle. The middle length is
`n-2l`, and restriction to the middle cannot increase the number of
times an anchor occurs. -/
theorem indexed_cycle_from_anchored_banks [Fintype V] [Nonempty V] {n : ℕ}
    (sample : Finset (Sym2 V)) (G : SimpleGraph V)
    (host : G ≤ fromEdgeSet (sample : Set (Sym2 V)))
    (pool : Fin n → Finset V) (l M w : ℕ) (lp : 2 ≤ l)
    (long : l+l < n) (wp : 0 < w) (size : ∀ i, (pool i).card = M)
    {ε p d α β gain δ η : ℝ}
    (eps : 0 < ε) (hp : 0 ≤ p) (alpha : ε < α) (alphaHalf : α ≤ 1/2)
    (beta : ε < β) (betaHalf : β ≤ 1/2)
    (sliceSize : α*(M:ℝ) ≤ w) (reserveSize : (l+l+1)*w ≤ M)
    (small : 2*(ε/α) ≤ 1/4) (densePos : 0 < d-ε*p)
    (trimRoom : (ε/α)*p ≤ (d-ε*p)/4)
    (gainPos : 0 < gain)
    (growth : 2*(ε/α)*(w:ℝ) ≤ gain^(l-2)*((d-ε*p)/2*w))
    (endRoom : β*(M:ℝ) ≤ (1-2*(ε/α))*((3/4:ℝ)*w))
    (midRoom : β*(M:ℝ) + ((l+l+1)*w:ℕ) ≤ M)
    (regular : ∀ ⦃i j⦄, (cycleGraph n).Adj i j →
      SparsePairs.Regular G ε p (pool i) (pool j) ∧ d ≤ SparsePairs.density G (pool i) (pool j))
    (expand : ∀ X Y : Finset V, X.Nonempty → Disjoint X Y →
      (X.card:ℝ) < 2*(ε/α)*w →
      (∀ x ∈ X, (d-ε*p)/2*w ≤ (SteinerCycleArms.nextEndpoints G {x} Y).card) →
      min (gain*X.card) (2*(ε/α)*w) ≤ (SteinerCycleArms.nextEndpoints G X Y).card)
    (U : Finset V) (inside : ∀ i, pool i ⊆ U)
    (anchor : Fin n → V) (Δ : ℕ) (outside : ∀ i, anchor i ∉ U)
    (anchored : ∀ i, ∀ x ∈ pool i, G.Adj x (anchor i))
    (repetition : ∀ x : V, ((Finset.univ : Finset (Fin n)).filter fun i => anchor i = x).card ≤ Δ)
    (smallMid : 2*(ε/β) ≤ 1/4)
    (trimRoomMid : (ε/β)*p ≤ (d-ε*p)/4)
    (L k : ℕ) (cardMargin : (L : ℝ) ≤ (3/4:ℝ)*(β*M))
    (linkMargin : (L : ℝ) ≤ (d-ε*p)/2*(β*M))
    (good : SteinerCommonNeighborhoods.Uniform 2 p δ sample)
    (limit : Fin (k+1) → ℝ)
    (banks : SteinerLongCycleEmbedding.PathBankBudget U ((n-(l+l))+1) L Δ k p δ η limit) :
    ∃ f : (cycleGraph n).Copy G, ∀ i, f i ∈ pool i := by
  obtain ⟨m,mp,total⟩ : ∃ m : ℕ, 0<m ∧ n=l+m+l := ⟨n-(l+l),by omega,by omega⟩
  subst n
  let extended (i : ℕ) : Finset V := if h : i<l+m+l then pool ⟨i,h⟩ else ∅
  have indexed (i : Fin (l+m+l)) : extended i.val = pool i := dif_pos i.isLt
  have size' (i : ℕ) (hi : i<l+m+l) : (extended i).card = M := by
    rw [show extended i = pool ⟨i,hi⟩ from dif_pos hi,size]
  have cyclic : SteinerCycleArms.CyclicRegular G extended (l+m+l) ε p d := by
    intro i j e
    rw [indexed i,indexed j]
    exact regular e
  let mid : Fin (m+1) ↪ Fin (l+m+l) :=
    ⟨fun i => ⟨l+i.val,by have hi := i.isLt; omega⟩,fun i j eq => by
      have h := congrArg (fun z : Fin (l+m+l) => z.val) eq
      apply Fin.ext
      change l+i.val=l+j.val at h
      omega⟩
  let parent (i : Fin (m+1)) := anchor (mid i)
  have midPool (i : Fin (m+1)) : extended (l+i.val) = pool (mid i) := indexed (mid i)
  have repeatMid (x : V) :
      ((Finset.univ : Finset (Fin (m+1))).filter fun i => parent i = x).card ≤ Δ := by
    let fiber := (Finset.univ : Finset (Fin (m+1))).filter fun i => parent i = x
    have sub : fiber.map mid ⊆ (Finset.univ : Finset (Fin (l+m+l))).filter fun i => anchor i = x := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    change fiber.card ≤ Δ
    rw [← Finset.card_map (s:=fiber) mid]
    exact (Finset.card_le_card sub).trans (repetition x)
  have eq : (l+m+l-(l+l))+1 = m+1 := by omega
  rw [eq] at banks
  obtain ⟨f,fit⟩ := SteinerLongCycleEmbedding.long_cycle_from_anchored_banks
    sample G host extended l m M w lp mp wp size' eps hp alpha alphaHalf beta betaHalf
    sliceSize reserveSize small densePos trimRoom gainPos growth endRoom midRoom cyclic expand
    U (fun i => by rw [midPool]; exact inside (mid i))
    parent Δ (fun i => outside (mid i))
    (fun i x hx => anchored (mid i) x (by rwa [← midPool]))
    repeatMid smallMid trimRoomMid L k cardMargin linkMargin good limit banks
  exact ⟨f,fun i => indexed i ▸ fit i⟩

/-- The probability budget for splitting the whole vertex set also
bounds the splitting cost for any smaller candidate population. -/
theorem bank_budget_mono [Fintype V] {U U' : Finset V} (subset : U ⊆ U')
    {t L Δ k : ℕ} {p δ η : ℝ} {limit : Fin (k+1) → ℝ}
    (banks : SteinerLongCycleEmbedding.PathBankBudget U' t L Δ k p δ η limit) :
    SteinerLongCycleEmbedding.PathBankBudget U t L Δ k p δ η limit := by
  refine ⟨banks.separation,banks.positive,banks.supply,?_,banks.first_bank,banks.next_bank,
    banks.small_bank,banks.last_bank⟩
  have count : (U.card : ℝ) ≤ U'.card := by exact_mod_cast Finset.card_le_card subset
  have small : (t : ℝ)*((U.card : ℝ)+1)*(k+1)*
      (2*Real.exp (-(L : ℝ)/(96*(k+1)))) ≤
      (t : ℝ)*((U'.card : ℝ)+1)*(k+1)*(2*Real.exp (-(L : ℝ)/(96*(k+1)))) := by
    gcongr
  exact small.trans_lt banks.splitting

set_option maxHeartbeats 850000 in
/-- Realize the outer cycle oracle using inherited regularity on
anchored candidate sets and the explicit finite arm and bank budgets.
Only the stipulated local inheritance is needed; both anchors of an
incident pair are proved to be outside both cells. -/
theorem canEmbed_from_inheritance_and_banks [Fintype F] [Fintype V] [Nonempty V]
    {T : SimpleGraph F} {G : SimpleGraph V} {initial old block : Finset F}
    {label : F → C} {cells : Bool × C → Finset V} {charge : ℕ}
    (sample : Finset (Sym2 V)) (host : G ≤ fromEdgeSet (sample : Set (Sym2 V)))
    (state : SteinerCyclePlacement.Prefix T G initial old label cells charge)
    (disjoint : Disjoint old block)
    (apart : Pairwise fun i j => Disjoint (cells i) (cells j))
    (different : ∀ ⦃x y⦄, x ≠ y →
      (T.Adj x y ∨ ∃ z, T.Adj x z ∧ T.Adj z y) → label x ≠ label y)
    (reserve : Finset V) (minimum Δ want : ℕ) (deltaPos : 0 < Δ)
    (degree : ∀ i, T.degree i ≤ Δ)
    (cycle : SteinerCycleDecomposition.LongCycle T minimum block)
    {ε₀ d₀ p ε d α β gain δ η : ℝ}
    (eps₀ : 0 < ε₀) (half₀ : ε₀ ≤ 1/2) (d₀nonneg : 0 ≤ d₀)
    (linkRoom : ε₀*p ≤ d₀/4)
    (reserveReg : ∀ i ∈ block, ∀ b : Bool, SparsePairs.Regular G ε₀ p reserve (cells (b,label i)))
    (reserveDense : ∀ i ∈ block, ∀ b : Bool, d₀ ≤ SparsePairs.density G reserve (cells (b,label i)))
    (removed : ∀ i ∈ block, ∀ b : Bool, (old.card:ℝ) ≤ (1/4:ℝ)*(cells (b,label i)).card)
    (required : ∀ i ∈ block, ∀ b : Bool, (want:ℝ) ≤ d₀/2*(cells (b,label i)).card)
    (reserveRoom : ((block.card+old.card:ℕ):ℝ) ≤ (1-ε₀)*(reserve.card:ℝ))
    (l w : ℕ) (lp : 2 ≤ l) (lengthRoom : l+l < minimum) (wp : 0 < w)
    (eps : 0 < ε) (hp : 0 ≤ p) (alpha : ε < α) (alphaHalf : α ≤ 1/2)
    (beta : ε < β) (betaHalf : β ≤ 1/2)
    (sliceSize : α*(want:ℝ) ≤ w) (reserveSize : (l+l+1)*w ≤ want)
    (small : 2*(ε/α) ≤ 1/4) (densePos : 0 < d-ε*p)
    (trimRoom : (ε/α)*p ≤ (d-ε*p)/4)
    (gainPos : 0 < gain)
    (growth : 2*(ε/α)*(w:ℝ) ≤ gain^(l-2)*((d-ε*p)/2*w))
    (endRoom : β*(want:ℝ) ≤ (1-2*(ε/α))*((3/4:ℝ)*w))
    (midRoom : β*(want:ℝ) + ((l+l+1)*w:ℕ) ≤ want)
    (inherit : ∀ a b : Bool × C, a ≠ b → ∀ X Y : Finset V,
      X ⊆ cells a → Y ⊆ cells b → X.card = want → Y.card = want →
      ∀ x y : V, x ∈ old.image state.place ∪ reserve → y ∈ old.image state.place ∪ reserve →
      x ∉ cells a → x ∉ cells b → y ∉ cells a → y ∉ cells b →
      (∀ u ∈ X, G.Adj u x) → (∀ v ∈ Y, G.Adj v y) →
        SparsePairs.Regular G ε p X Y ∧ d ≤ SparsePairs.density G X Y)
    (expand : ∀ X Y : Finset V, X.Nonempty → Disjoint X Y →
      (X.card:ℝ) < 2*(ε/α)*w →
      (∀ x ∈ X, (d-ε*p)/2*w ≤ (SteinerCycleArms.nextEndpoints G {x} Y).card) →
      min (gain*X.card) (2*(ε/α)*w) ≤ (SteinerCycleArms.nextEndpoints G X Y).card)
    (smallMid : 2*(ε/β) ≤ 1/4)
    (trimRoomMid : (ε/β)*p ≤ (d-ε*p)/4)
    (L k : ℕ) (cardMargin : (L : ℝ) ≤ (3/4:ℝ)*(β*want))
    (linkMargin : (L : ℝ) ≤ (d-ε*p)/2*(β*want))
    (good : SteinerCommonNeighborhoods.Uniform 2 p δ sample)
    (limit : Fin (k+1) → ℝ)
    (banks : SteinerLongCycleEmbedding.PathBankBudget (Finset.univ : Finset V)
      ((block.card-(l+l))+1) L Δ k p δ η limit) :
    SteinerCyclePlacement.CanEmbed T G old block state.place label cells want := by
  apply canEmbed_of_anchored_cycles state disjoint apart different reserve minimum Δ want deltaPos
    degree cycle eps₀ half₀ d₀nonneg linkRoom reserveReg reserveDense removed required reserveRoom
  intro n iso long _ side U anchor pool fit avoids repeated
  let vertex (i : Fin n) : F := (iso.symm i).val
  have regular ⦃i j : Fin n⦄ (e : (cycleGraph n).Adj i j) :
      SparsePairs.Regular G ε p (pool i) (pool j) ∧ d ≤ SparsePairs.density G (pool i) (pool j) := by
    obtain ⟨sx,_,nx,_,xsource,xlink⟩ := fit i
    obtain ⟨sy,_,ny,_,ysource,ylink⟩ := fit j
    have ij : vertex i ≠ vertex j := fun eq => e.ne (iso.symm.injective (Subtype.ext eq))
    have edge : T.Adj (vertex i) (vertex j) :=
      (SimpleGraph.Iso.map_adj_iff (SimpleGraph.Iso.symm iso)).mpr e
    have distinct : (side (vertex i),label (vertex i)) ≠ (side (vertex j),label (vertex j)) :=
      fun eq => different ij (.inl edge) (congrArg Prod.snd eq)
    exact inherit _ _ distinct _ _ sx sy nx ny _ _ xsource ysource
      (avoids (i := i) (j := i) (.inl rfl)) (avoids (.inr e))
      (avoids (.inr e.symm)) (avoids (i := j) (j := j) (.inl rfl)) xlink ylink
  have frameCard : Fintype.card ↥(block : Set F) = block.card :=
    Nat.card_eq_fintype_card.symm.trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe block))
  have card : block.card = n := by
    have eq := Fintype.card_congr iso.toEquiv
    rw [frameCard,Fintype.card_fin] at eq
    exact eq
  have smallBank : SteinerLongCycleEmbedding.PathBankBudget U ((n-(l+l))+1) L Δ k p δ η limit := by
    rw [← card]
    exact bank_budget_mono (Finset.subset_univ U) banks
  exact indexed_cycle_from_anchored_banks sample G host pool l want w lp (lengthRoom.trans_le long) wp
    (fun i => (fit i).2.2.1) eps hp alpha alphaHalf beta betaHalf sliceSize reserveSize
    small densePos trimRoom gainPos growth endRoom midRoom
    (fun {_ _} edge => regular edge) expand U (fun i => (fit i).2.1)
    anchor Δ (fun i => (fit i).2.2.2.1) (fun i => (fit i).2.2.2.2.2) repeated
    smallMid trimRoomMid L k cardMargin linkMargin good limit smallBank

end SteinerAnchoredCycleOracle
