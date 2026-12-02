import notes.Erdos559.SteinerCycleEmbedding
import notes.Erdos559.SteinerCycleCandidates
import notes.Erdos559.SteinerCyclePlacement

/-!
# Anchors for the free pools of a cycle

A vertex with an earlier neighbor uses that neighbor's image as its
anchor. The other vertices choose distinct anchors in a reserve cell,
avoiding all previously placed vertices. Regularity of each reserve
pair, including after excluding occupied vertices from its other side,
supplies enough choices for the artificial anchors.
-/

open Finset SimpleGraph
open scoped Classical

namespace SteinerCycleAnchorSupply

variable {F V : Type*}

noncomputable def eligible (G : SimpleGraph V) (reserve candidate : Finset V) (want : ℕ) :
    Finset V :=
  reserve.filter fun x => want ≤ (SteinerRegularTrimming.links G x candidate).card

theorem mem_eligible {G : SimpleGraph V} {reserve candidate : Finset V} {want : ℕ} {x : V} :
    x ∈ eligible G reserve candidate want ↔
      x ∈ reserve ∧ want ≤ (SteinerRegularTrimming.links G x candidate).card :=
  Finset.mem_filter

/-- A sufficiently large remainder of a regular cell has many
potential artificial anchors in its reserve partner. -/
theorem eligible_lower (G : SimpleGraph V) (reserve original candidate : Finset V)
    (want : ℕ) {ε p d : ℝ} (eps : 0 < ε) (half : ε ≤ 1/2) (d0 : 0 ≤ d)
    (room : ε*p ≤ d/4) (reg : SparsePairs.Regular G ε p reserve original)
    (dense : d ≤ SparsePairs.density G reserve original)
    (sub : candidate ⊆ original) (keep : (3/4:ℝ)*original.card ≤ candidate.card)
    (need : (want:ℝ) ≤ d/2*original.card) :
    (1-ε)*(reserve.card:ℝ) ≤ (eligible G reserve candidate want).card := by
  let choices := eligible G reserve candidate want
  have inside : choices ⊆ reserve := fun _ h => (mem_eligible.mp h).1
  have low (x : V) (hx : x ∈ reserve \ choices) :
      ((SteinerRegularTrimming.links G x candidate).card:ℝ) < d/2*original.card := by
    obtain ⟨inRes, miss⟩ := Finset.mem_sdiff.mp hx
    have below : (SteinerRegularTrimming.links G x candidate).card < want :=
      lt_of_not_ge (fun h => miss (mem_eligible.mpr ⟨inRes,h⟩))
    exact (by exact_mod_cast below : ((SteinerRegularTrimming.links G x candidate).card:ℝ) < want).trans_le need
  have bad := SteinerRegularTrimming.rare_low_degree G reserve original (reserve \ choices) candidate
    eps half d0 room reg dense Finset.sdiff_subset sub keep low
  have split : (((reserve \ choices).card:ℝ)) + (choices.card:ℝ) = reserve.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card inside
  change (1-ε)*(reserve.card:ℝ) ≤ (choices.card:ℝ)
  linarith only [bad,split]

/-- Choose distinct representatives when each option set, after
excluding the forbidden vertices, still has one option per request. -/
theorem distinct_representatives [Nonempty V] (requests : Finset F)
    (choices : F → Finset V) (forbidden : Finset V)
    (room : ∀ i ∈ requests, requests.card + forbidden.card ≤ (choices i).card) :
    ∃ select : F → V, Set.InjOn select (requests : Set F) ∧
      ∀ i ∈ requests, select i ∈ choices i \ forbidden := by
  let available (i : F) := choices i \ forbidden
  have size (i : F) (hi : i ∈ requests) : requests.card*1 ≤ (available i).card := by
    have loss := Finset.card_le_card_sdiff_add_card (s:=choices i) (t:=forbidden)
    have needed := room i hi
    change requests.card*1 ≤ (choices i \ forbidden).card
    omega
  obtain ⟨singleton,apart,fit⟩ := SteinerCycleCandidates.disjoint_subsets requests available 1 size
  have pick (i : F) : ∃ v, i ∈ requests → v ∈ singleton i := by
    by_cases hi : i ∈ requests
    · have large : 0 < (singleton i).card := Nat.zero_lt_one.trans_eq (fit i hi).2.symm
      obtain ⟨x,hx⟩ := Finset.card_pos.mp large
      exact ⟨x,fun _ => hx⟩
    · exact ⟨Classical.choice inferInstance,fun h => (hi h).elim⟩
  choose select selected using pick
  refine ⟨select, ?_, ?_⟩
  · intro i hi j hj eq
    by_contra ne
    exact Finset.disjoint_left.mp (apart hi hj ne) (selected i hi) (eq.symm ▸ selected j hj)
  · intro i hi
    exact (fit i hi).1 (selected i hi)

def Attached (T : SimpleGraph F) (old : Finset F) (i : F) : Prop :=
  ∃ a ∈ old, T.Adj i a

noncomputable def available (T : SimpleGraph F) (G : SimpleGraph V)
    (old : Finset F) (placed : F → V) (cell : F → Finset V) (i : F) : Finset V :=
  SteinerCycleEmbedding.candidates T G old placed i (cell i) \ old.image placed

theorem available_subset_cell (T : SimpleGraph F) (G : SimpleGraph V)
    (old : Finset F) (placed : F → V) (cell : F → Finset V) (i : F) :
    available T G old placed cell i ⊆ cell i := by
  intro x hx
  exact (SteinerCycleEmbedding.mem_candidates.mp (Finset.mem_sdiff.mp hx).1).1

theorem available_unattached (T : SimpleGraph F) (G : SimpleGraph V)
    (old : Finset F) (placed : F → V) (cell : F → Finset V) (i : F)
    (free : ¬ Attached T old i) :
    available T G old placed cell i = cell i \ old.image placed := by
  unfold available
  rw [SteinerCycleEmbedding.candidates_unattached T G old placed i (cell i)
    (fun a ha e => free ⟨a, ha, e⟩)]

set_option maxHeartbeats 850000 in
/-- Select equal-sized anchored subsets of the original free candidate
pools. Real anchors keep the target degree bound on their multiplicity.
Artificial anchors are distinct, avoid every prior placement, and
are disjoint from all candidate cells. -/
theorem prepare_anchored_pools [Fintype F] [Nonempty V]
    (T : SimpleGraph F) (G : SimpleGraph V) (old block : Finset F)
    (placed : F → V) (inj : Set.InjOn placed (old : Set F))
    (cell : F → Finset V) (reserve : Finset V)
    (Δ want : ℕ) (deltaPos : 0 < Δ) (degree : ∀ f, T.degree f ≤ Δ)
    {ε p d : ℝ} (eps : 0 < ε) (half : ε ≤ 1/2) (d0 : 0 ≤ d)
    (linkRoom : ε*p ≤ d/4)
    (reg : ∀ i ∈ block, SparsePairs.Regular G ε p reserve (cell i))
    (dense : ∀ i ∈ block, d ≤ SparsePairs.density G reserve (cell i))
    (keep : ∀ i ∈ block, ¬ Attached T old i →
      (3/4:ℝ)*(cell i).card ≤ (available T G old placed cell i).card)
    (required : ∀ i ∈ block, ¬ Attached T old i → (want:ℝ) ≤ d/2*(cell i).card)
    (enough : ∀ i ∈ block, Attached T old i → want ≤ (available T G old placed cell i).card)
    (reserveSize : ((block.card+old.card:ℕ):ℝ) ≤ (1-ε)*(reserve.card:ℝ)) :
    let U := block.biUnion (available T G old placed cell)
    ∃ (anchor : F → V) (pool : F → Finset V),
      (∀ i ∈ block, pool i ⊆ available T G old placed cell i ∧
        (pool i).card = want ∧ anchor i ∉ U ∧ ∀ x ∈ pool i, G.Adj x (anchor i)) ∧
      (∀ i ∈ block, (∃ a ∈ old, T.Adj i a ∧ anchor i = placed a) ∨ anchor i ∈ reserve) ∧
      ∀ x : V, (block.filter fun i => anchor i = x).card ≤ Δ := by
  let free := available T G old placed cell
  let U := block.biUnion free
  let loose := block.filter fun i => ¬ Attached T old i
  let options (i : F) := eligible G reserve (free i) want
  have looseSub : loose ⊆ block := Finset.filter_subset ..
  have room (i : F) (hi : i ∈ loose) : loose.card + (old.image placed).card ≤ (options i).card := by
    have looseI := (Finset.mem_filter.mp hi).2
    have sub := available_subset_cell T G old placed cell i
    have lower := eligible_lower G reserve (cell i) (free i) want eps half d0 linkRoom
      (reg i (looseSub hi)) (dense i (looseSub hi)) sub
      (keep i (looseSub hi) looseI) (required i (looseSub hi) looseI)
    have count : loose.card + (old.image placed).card ≤ block.card+old.card :=
      Nat.add_le_add (Finset.card_le_card looseSub) Finset.card_image_le
    exact_mod_cast (show ((loose.card + (old.image placed).card : ℕ):ℝ) ≤ (options i).card from
      (Nat.cast_le.mpr count).trans (reserveSize.trans lower))
  obtain ⟨dummy,distinct,goodDummy⟩ := distinct_representatives loose options (old.image placed) room
  have loose_mem (i : F) (hi : i ∈ block) (h : ¬ Attached T old i) : i ∈ loose :=
    Finset.mem_filter.mpr ⟨hi,h⟩
  have dummyFit (i : F) (hi : i ∈ loose) :
      dummy i ∈ reserve ∧ dummy i ∉ old.image placed ∧
        want ≤ (SteinerRegularTrimming.links G (dummy i) (free i)).card := by
    obtain ⟨ok,noOld⟩ := Finset.mem_sdiff.mp (goodDummy i hi)
    have chosen := mem_eligible.mp ok
    exact ⟨chosen.1,noOld,chosen.2⟩
  let anchor (i : F) : V := if h : Attached T old i then placed h.choose else dummy i
  let source (i : F) : Finset V :=
    if Attached T old i then free i else SteinerRegularTrimming.links G (dummy i) (free i)
  have old_out (v : V) (hv : v ∈ old.image placed) : v ∉ U := by
    intro inU
    obtain ⟨i,_,fit⟩ := Finset.mem_biUnion.mp inU
    exact (Finset.mem_sdiff.mp fit).2 hv
  have reserve_out (v : V) (hv : v ∈ reserve) : v ∉ U := by
    intro inU
    obtain ⟨i,inQ,fit⟩ := Finset.mem_biUnion.mp inU
    exact Finset.disjoint_left.mp (reg i inQ).1 hv
      (available_subset_cell T G old placed cell i fit)
  have shape (i : F) (hi : i ∈ block) : source i ⊆ free i ∧
      want ≤ (source i).card ∧ anchor i ∉ U ∧ ∀ x ∈ source i, G.Adj x (anchor i) := by
    by_cases h : Attached T old i
    · have hs : source i = free i := if_pos h
      have ha : anchor i = placed h.choose := dif_pos h
      rw [hs,ha]
      refine ⟨Finset.Subset.rfl,enough i hi h,old_out _ (Finset.mem_image_of_mem _ h.choose_spec.1),?_⟩
      intro x hx
      exact ((SteinerCycleEmbedding.mem_candidates.mp (Finset.mem_sdiff.mp hx).1).2
        h.choose h.choose_spec.1 h.choose_spec.2).symm
    · have found := dummyFit i (loose_mem i hi h)
      have hs : source i = SteinerRegularTrimming.links G (dummy i) (free i) := if_neg h
      have ha : anchor i = dummy i := dif_neg h
      rw [hs,ha]
      exact ⟨fun _ h => (Finset.mem_filter.mp h).1,found.2.2,reserve_out _ found.1,
        fun _ h => (Finset.mem_filter.mp h).2.symm⟩
  have choosePool (i : F) : ∃ S : Finset V, i ∈ block → S ⊆ source i ∧ S.card = want := by
    by_cases hi : i ∈ block
    · obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq (shape i hi).2.1
      exact ⟨S,fun _ => ⟨sub,card⟩⟩
    · exact ⟨∅,fun h => (hi h).elim⟩
  choose pool select using choosePool
  refine ⟨anchor,pool,?_,?_,?_⟩
  · intro i hi
    obtain ⟨sub,card⟩ := select i hi
    obtain ⟨shaped,_,outside,edges⟩ := shape i hi
    exact ⟨sub.trans shaped,card,outside, fun x hx => edges x (sub hx)⟩
  · intro i hi
    by_cases h : Attached T old i
    · exact .inl ⟨h.choose,h.choose_spec.1,h.choose_spec.2,dif_pos h⟩
    · rw [show anchor i = dummy i from dif_neg h]
      exact .inr (dummyFit i (loose_mem i hi h)).1
  · intro v
    let fiber := block.filter fun i => anchor i = v
    by_cases used : v ∈ old.image placed
    · obtain ⟨a,ha,fa⟩ := Finset.mem_image.mp used
      have bound : fiber ⊆ T.neighborFinset a := by
        intro i hi
        obtain ⟨inQ,same⟩ := Finset.mem_filter.mp hi
        by_cases h : Attached T old i
        · have eq : h.choose = a := inj h.choose_spec.1 ha
            ((show anchor i = placed h.choose from dif_pos h).symm.trans (same.trans fa.symm))
          exact (T.mem_neighborFinset a i).mpr (eq ▸ h.choose_spec.2.symm)
        · have notImage := (dummyFit i (loose_mem i inQ h)).2.1
          have eq : dummy i = v := (show anchor i = dummy i from dif_neg h).symm.trans same
          exact (notImage (eq.symm ▸ used)).elim
      exact (Finset.card_le_card bound).trans (degree a)
    · have onDummy (i : F) (hi : i ∈ fiber) : i ∈ loose ∧ dummy i = v := by
        obtain ⟨inQ,same⟩ := Finset.mem_filter.mp hi
        by_cases h : Attached T old i
        · have whereOld : placed h.choose ∈ old.image placed :=
            Finset.mem_image_of_mem _ h.choose_spec.1
          have eq : placed h.choose = v := (show anchor i = placed h.choose from dif_pos h).symm.trans same
          exact (used (eq ▸ whereOld)).elim
        · exact ⟨loose_mem i inQ h,(show anchor i = dummy i from dif_neg h).symm.trans same⟩
      by_cases inhabited : fiber.Nonempty
      · obtain ⟨i,hi⟩ := inhabited
        have sub : fiber ⊆ {i} := by
          intro j hj
          obtain ⟨iL,iVal⟩ := onDummy i hi
          obtain ⟨jL,jVal⟩ := onDummy j hj
          exact Finset.mem_singleton.mpr (distinct jL iL (jVal.trans iVal.symm))
        have bound : fiber.card ≤ 1 := by simpa only [Finset.card_singleton] using Finset.card_le_card sub
        exact bound.trans deltaPos
      · rw [show block.filter (fun i => anchor i = v) = ∅ from Finset.not_nonempty_iff_eq_empty.mp inhabited]
        simp

/-- The area cutoff for removing the previous placements from an
unattached cell follows from the simpler bound on their total count. -/
theorem retained_of_quarter (T : SimpleGraph F) (G : SimpleGraph V) (old : Finset F)
    (placed : F → V) (cell : F → Finset V) (i : F) (free : ¬ Attached T old i)
    (bound : (old.card:ℝ) ≤ (1/4:ℝ)*(cell i).card) :
    (3/4:ℝ)*(cell i).card ≤ (available T G old placed cell i).card := by
  rw [available_unattached T G old placed cell i free]
  have loss : ((cell i).card:ℝ) ≤ ((cell i \ old.image placed).card:ℝ) + (old.image placed).card := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card (s:=cell i) (t:=old.image placed)
  have count : ((old.image placed).card:ℝ) ≤ old.card := by exact_mod_cast Finset.card_image_le
  linarith only [loss,count,bound]

/-- Distance-two labels place every real anchor outside the cells
of its attached vertex and either adjacent vertex of that block.
Artificial anchors in the reserve cell satisfy the same condition. -/
theorem outside_endpoint_cell {C : Type*} {T : SimpleGraph F} {G : SimpleGraph V}
    {initial old block : Finset F} {label : F → C} {cells : Bool × C → Finset V} {charge : ℕ}
    (state : SteinerCyclePlacement.Prefix T G initial old label cells charge)
    (disjoint : Disjoint old block)
    (apart : Pairwise fun i j => Disjoint (cells i) (cells j))
    (different : ∀ ⦃x y⦄, x ≠ y →
      (T.Adj x y ∨ ∃ z, T.Adj x z ∧ T.Adj z y) → label x ≠ label y)
    (reserve : Finset V) (side : F → Bool) (anchor : F → V)
    (reserveApart : ∀ j ∈ block, Disjoint reserve (cells (side j,label j)))
    (route : ∀ i ∈ block,
      (∃ a ∈ old, T.Adj i a ∧ anchor i = state.place a) ∨ anchor i ∈ reserve)
    {i j : F} (hi : i ∈ block) (hj : j ∈ block)
    (adjacent : i=j ∨ T.Adj i j) :
    anchor i ∉ cells (side j,label j) := by
  rcases route i hi with ⟨a,ha,edge,eq⟩ | dummy
  · rw [eq]
    by_cases h : a ∈ initial
    · exact state.outside a ha h _
    · have aj : a ≠ j := by
        intro same
        exact Finset.disjoint_left.mp disjoint ha (same.symm ▸ hj)
      have separated : label a ≠ label j := by
        apply different aj
        rcases adjacent with same | next
        · exact .inl (same ▸ edge.symm)
        · exact .inr ⟨i,edge.symm,next⟩
      have lne : (state.bank a,label a) ≠ (side j,label j) :=
        fun e => separated (congrArg Prod.snd e)
      intro inside
      exact Finset.disjoint_left.mp (apart lne)
        (state.located a (Finset.mem_sdiff.mpr ⟨ha,h⟩)) inside
  · exact fun inside => Finset.disjoint_left.mp (reserveApart j hj) dummy inside

/-- Bijection with the indexed cycle preserves the sizes of all anchor
fibers. -/
theorem reindexed_repetition {block : Finset F} {n : ℕ}
    (e : ↥block ≃ Fin n) (anchor : F → V) (x : V) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => anchor (e.symm i).val = x)).card =
      (block.filter fun v => anchor v = x).card := by
  let fiber : Finset (Fin n) := Finset.univ.filter fun i => anchor (e.symm i).val = x
  let value (i : Fin n) : F := (e.symm i).val
  have nodeInj : Function.Injective value :=
    fun _ _ h => e.symm.injective (Subtype.ext h)
  have found : fiber.image value = block.filter fun v => anchor v = x := by
    ext v
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨(e.symm i).property,(Finset.mem_filter.mp hi).2⟩
    · intro h
      obtain ⟨hv,eq⟩ := Finset.mem_filter.mp h
      let i := e ⟨v,hv⟩
      have content : value i = v := by simp [value,i]
      have fit : anchor (e.symm i).val = x := by
        change anchor (value i) = x
        rwa [content]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fit⟩,content⟩
  change fiber.card = _
  rw [← found, Finset.card_image_of_injective _ nodeInj]

end SteinerCycleAnchorSupply
