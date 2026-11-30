import notes.Erdos559.SteinerSampling
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Red edge counts between a pair of classes

Draganić and Petrova use a Turán argument in Claim 2 of the proof of Lemma 5.9
of *Size-Ramsey numbers of graphs with maximum degree three*
(https://arxiv.org/abs/2207.05048).

Fix `2*h` disjoint vertex classes. Inside every selected Steiner block, suppose
a core contains no blue `K_h` and contains at least `s` vertices from each class.
Theorem `SteinerDensePair.many_blocks_dense_pair` finds two distinct classes
with at least `|selected| * s² / (2*h-1)` red edges between them, expressed
by an integer inequality. The count is of unordered edges; the two orientations
of an edge contribute once. Its proof lifts at least `h*s²` cross-class edges
from each core and uses the disjointness of different blocks' edge sets before
choosing the class pair.
-/

open SimpleGraph Finset
open scoped Classical BigOperators

/-! ## Unordered edges and aggregation over block witnesses -/

namespace CrossPairCount

/-- Pigeonhole for disjoint sets of witnesses covered by finitely many pools. -/
theorem covered_witnesses {I J E : Type*} [DecidableEq E]
    (blocks : Finset I) (labels : Finset J) (nonempty : labels.Nonempty)
    (witnesses : I → Finset E) (pool : J → Finset E) (L : ℕ)
    (distinct : (blocks : Set I).PairwiseDisjoint witnesses)
    (enough : ∀ i ∈ blocks, L ≤ (witnesses i).card)
    (covered : ∀ i ∈ blocks, witnesses i ⊆ labels.biUnion pool) :
    ∃ j ∈ labels, blocks.card * L ≤ labels.card * ((blocks.biUnion witnesses) ∩ pool j).card := by
  classical
  let U := blocks.biUnion witnesses
  let part := fun j => U ∩ pool j
  have low : blocks.card * L ≤ U.card := by
    calc
      _ = ∑ _i ∈ blocks,L := by simp
      _ ≤ ∑ i ∈ blocks,(witnesses i).card := Finset.sum_le_sum enough
      _ = _ := (Finset.card_biUnion distinct).symm
  have incl : U ⊆ labels.biUnion part := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp (covered i hi hxi)
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_inter.mpr ⟨hx,hxj⟩⟩
  obtain ⟨j,hj,largest⟩ := Finset.exists_max_image labels (fun j => (part j).card) nonempty
  refine ⟨j,hj,?_⟩
  calc
    _ ≤ U.card := low
    _ ≤ (labels.biUnion part).card := Finset.card_le_card incl
    _ ≤ ∑ k ∈ labels,(part k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ labels,(part j).card := Finset.sum_le_sum largest
    _ = _ := by simp [part,U]

variable {I V J : Type*}

noncomputable def across (R : SimpleGraph V) (U W : Finset V) : Finset (Sym2 V) :=
  (R.interedges U W).image fun xy => s(xy.1,xy.2)

theorem across_swap_subset (R : SimpleGraph V) (U W : Finset V) :
    across R U W ⊆ across R W U := by
  rintro e he
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hx,hy,h⟩ := R.mk_mem_interedges_iff.mp hxy
  exact Finset.mem_image.mpr ⟨(y,x),R.mk_mem_interedges_iff.mpr ⟨hy,hx,h.symm⟩,Sym2.eq_swap⟩

theorem across_swap (R : SimpleGraph V) (U W : Finset V) :
    across R U W = across R W U :=
  Finset.Subset.antisymm (across_swap_subset R U W) (across_swap_subset R W U)

theorem across_card (R : SimpleGraph V) (U W : Finset V) (disj : Disjoint U W) :
    (across R U W).card = (R.interedges U W).card := by
  refine Finset.card_image_of_injOn ?_
  rintro ⟨x,y⟩ hxy ⟨z,v⟩ hzv eq
  have hx := (R.mk_mem_interedges_iff.mp hxy).1
  have hv := (R.mk_mem_interedges_iff.mp hzv).2.1
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨h,_⟩
  · rfl
  · exact False.elim (disj.forall_ne_finset hx hv h)

theorem across_card_inst (R : SimpleGraph V) (d : DecidableRel R.Adj) (U W : Finset V)
    (disj : Disjoint U W) : (across R U W).card = (@SimpleGraph.interedges V R d U W).card := by
  have inst : @SimpleGraph.interedges V R (fun a b => Classical.propDecidable (R.Adj a b)) U W =
      @SimpleGraph.interedges V R d U W := by
    rw [Subsingleton.elim (fun a b => Classical.propDecidable (R.Adj a b)) d]
  exact (across_card R U W disj).trans (congrArg Finset.card inst)

/-- Unordered red cross-edges for a class pair of size two. -/
noncomputable def pairEdges (R : SimpleGraph V) (W : J → Finset V) (q : Finset J) :
    Finset (Sym2 V) := q.biUnion fun a => (q.erase a).biUnion fun b => across R (W a) (W b)

theorem pairEdges_pair (R : SimpleGraph V) (W : J → Finset V) {a b : J} (hab : a ≠ b) :
    pairEdges R W {a,b} = across R (W a) (W b) := by
  classical
  simp [pairEdges,hab]
  intro x hx h
  rcases h with rfl | h
  · exact across_swap_subset R (W b) (W x)
  · exact (hx h).elim

theorem mem_across (R : SimpleGraph V) (U W : Finset V) (e : Sym2 V) :
    e ∈ across R U W ↔ ∃ x ∈ U, ∃ y ∈ W, R.Adj x y ∧ s(x,y) = e := by
  constructor
  · intro he
    obtain ⟨⟨x,y⟩,cut,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hx,hy,red⟩ := R.mk_mem_interedges_iff.mp cut
    exact ⟨x,hx,y,hy,red,rfl⟩
  · rintro ⟨x,hx,y,hy,red,rfl⟩
    exact Finset.mem_image.mpr ⟨(x,y),R.mk_mem_interedges_iff.mpr ⟨hx,hy,red⟩,rfl⟩

theorem edge_in_pair_union (R : SimpleGraph V) (W : J → Finset V) (cells : Finset J)
    {a b : J} (ha : a ∈ cells) (hb : b ∈ cells) (ab : a ≠ b)
    {x y : V} (hx : x ∈ W a) (hy : y ∈ W b) (red : R.Adj x y) :
    s(x,y) ∈ (cells.powersetCard 2).biUnion (pairEdges R W) := by
  classical
  have pair : {a,b} ∈ cells.powersetCard 2 := Finset.mem_powersetCard.mpr
    ⟨by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro ha hb,
     by simp [ab]⟩
  apply Finset.mem_biUnion.mpr ⟨{a,b},pair,?_⟩
  rw [pairEdges_pair R W ab]
  exact (mem_across R (W a) (W b) _).mpr ⟨x,hx,y,hy,red,rfl⟩

open SteinerCut SteinerEdgeBudget SteinerEdgePartition
variable [Fintype V]

theorem in_selected_graph (B : I → Finset V) (selected : Finset I) {i : I} (hi : i ∈ selected)
    {e : Sym2 V} (he : e ∈ blockEdges B i) : e ∈ (blockGraph B selected).edgeSet := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have localEdge := (cliqueOn_adj (B i) x y).mp ((cliqueOn (B i)).mem_edgeFinset.mp he)
    exact ⟨localEdge.1, i, hi, localEdge.2⟩

/-- A block may split its `L` red cross-edges arbitrarily among distinct pairs. The
pigeonhole loss is a single factor `choose(b,2)` for the entire collection. -/
theorem steiner_cross_pair_total (B : I → Finset V) (blocks selected : Finset I)
    (design : PairDesign B blocks) (sel : selected ⊆ blocks)
    (cells : Finset J) (W : J → Finset V) (hcells : 2 ≤ cells.card)
    (disj : (cells : Set J).PairwiseDisjoint W) (R : SimpleGraph V) (L : ℕ)
    (localEdges : ∀ i ∈ selected, L ≤
      (blockEdges B i ∩ (cells.powersetCard 2).biUnion (pairEdges R W)).card) :
    ∃ a ∈ cells, ∃ b ∈ cells, a ≠ b ∧ selected.card * L ≤
      (cells.card.choose 2) * ((R ⊓ blockGraph B selected).interedges (W a) (W b)).card := by
  classical
  let G := R ⊓ blockGraph B selected
  let Q := cells.powersetCard 2
  let pools := pairEdges R W
  let witness := fun i => blockEdges B i ∩ Q.biUnion pools
  have distinct : (selected : Set I).PairwiseDisjoint witness := by
    intro i hi j hj hne
    exact ((disjoint_edges B blocks design) (sel hi) (sel hj) hne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  obtain ⟨q,hq,bound⟩ := covered_witnesses selected Q (Finset.powersetCard_nonempty.mpr hcells)
    witness pools L distinct localEdges (fun _ _ => Finset.inter_subset_right)
  obtain ⟨subset,card⟩ := Finset.mem_powersetCard.mp hq
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp card
  have ha : a ∈ cells := subset (by simp)
  have hb : b ∈ cells := subset (by simp)
  refine ⟨a,ha,b,hb,ab,?_⟩
  have keep : (selected.biUnion witness) ∩ pools {a,b} ⊆ across G (W a) (W b) := by
    intro e he
    obtain ⟨hu,hp⟩ := Finset.mem_inter.mp he
    obtain ⟨i,hi,hwi⟩ := Finset.mem_biUnion.mp hu
    have hhost := in_selected_graph B selected hi (Finset.mem_inter.mp hwi).1
    change e ∈ pairEdges R W {a,b} at hp
    rw [pairEdges_pair R W ab] at hp
    obtain ⟨x,hx,y,hy,red,rfl⟩ := (mem_across R (W a) (W b) e).mp hp
    exact (mem_across G (W a) (W b) _).mpr ⟨x,hx,y,hy,⟨red,hhost⟩,rfl⟩
  have cross := bound.trans (Nat.mul_le_mul_left Q.card (Finset.card_le_card keep))
  rw [show Q.card = cells.card.choose 2 from Finset.card_powersetCard ..] at cross
  exact cross.trans_eq (congrArg (fun n => cells.card.choose 2 * n)
    (across_card_inst (R ⊓ blockGraph B selected) _ (W a) (W b) (disj ha hb ab)))

/-- In particular, each block may have one witnessing pair, varying from block to block. -/
theorem steiner_cross_pair (B : I → Finset V) (blocks selected : Finset I)
    (design : PairDesign B blocks) (sel : selected ⊆ blocks)
    (cells : Finset J) (W : J → Finset V) (hcells : 2 ≤ cells.card)
    (disj : (cells : Set J).PairwiseDisjoint W) (R : SimpleGraph V) (L : ℕ)
    (localEdges : ∀ i ∈ selected, ∃ a ∈ cells, ∃ b ∈ cells, a ≠ b ∧
      L ≤ ((R ⊓ cliqueOn (B i)).interedges (W a) (W b)).card) :
    ∃ a ∈ cells, ∃ b ∈ cells, a ≠ b ∧ selected.card * L ≤
      (cells.card.choose 2) * ((R ⊓ blockGraph B selected).interedges (W a) (W b)).card := by
  classical
  apply steiner_cross_pair_total B blocks selected design sel cells W hcells disj R L
  intro i hi
  obtain ⟨a,ha,b,hb,ab,count⟩ := localEdges i hi
  let F := R ⊓ cliqueOn (B i)
  have start : L ≤ (across F (W a) (W b)).card :=
    count.trans_eq (across_card_inst (R ⊓ cliqueOn (B i)) _ (W a) (W b) (disj ha hb ab)).symm
  refine start.trans (Finset.card_le_card ?_)
  intro e he
  obtain ⟨x,hx,y,hy,adj,rfl⟩ := (mem_across F (W a) (W b) e).mp he
  exact Finset.mem_inter.mpr ⟨(cliqueOn (B i)).mem_edgeFinset.mpr adj.2,
    edge_in_pair_union R W cells ha hb ab hx hy adj.1⟩

end CrossPairCount

/-! ## Turán count on a grid of equal cells -/

namespace CrossCellRamsey

def between (b s : ℕ) : SimpleGraph (Fin b × Fin s) :=
  (⊤ : SimpleGraph (Fin b)).comap Prod.fst

def crossRed {b s : ℕ} (R : SimpleGraph (Fin b × Fin s)) := R ⊓ between b s

theorem crossRed_adj {b s : ℕ} (R : SimpleGraph (Fin b × Fin s)) (x y : Fin b × Fin s) :
    (crossRed R).Adj x y ↔ R.Adj x y ∧ x.1 ≠ y.1 := Iff.rfl

theorem between_degree {b s : ℕ} (v : Fin b × Fin s) : (between b s).degree v = (b-1)*s := by
  have nb : (between b s).neighborFinset v = (Finset.univ.erase v.1) ×ˢ (Finset.univ : Finset (Fin s)) := by
    ext ⟨j,y⟩
    rw [SimpleGraph.mem_neighborFinset]
    change v.1 ≠ j ↔ _
    simp [ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, nb, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem twice_between_edges (b s : ℕ) :
    2*(between b s).edgeFinset.card = b*s*((b-1)*s) := calc
  _ = ∑ v : Fin b × Fin s, (between b s).degree v := (between b s).sum_degrees_eq_twice_card_edges.symm
  _ = ∑ _v : Fin b × Fin s, (b-1)*s := Finset.sum_congr rfl fun v _ => between_degree v
  _ = _ := by simp

theorem weak_turan {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (cf : G.CliqueFree (r+1)) :
    2*r*G.edgeFinset.card ≤ (r-1)*(Fintype.card V)^2 := by
  have maxE : G.edgeFinset.card ≤ (turanGraph (Fintype.card V) r).edgeFinset.card := by
    rw [card_edgeFinset_turanGraph]
    exact cf.card_edgeFinset_le
  exact (Nat.mul_le_mul_left (2*r) maxE).trans mul_card_edgeFinset_turanGraph_le

theorem red_blue_cover {b s : ℕ} (R : SimpleGraph (Fin b × Fin s)) :
    (between b s).edgeFinset.card ≤ (crossRed R).edgeFinset.card + Rᶜ.edgeFinset.card := by
  have cover : (between b s).edgeFinset ⊆ (crossRed R).edgeFinset ∪ Rᶜ.edgeFinset := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      have hxy : (between b s).Adj x y := (between b s).mem_edgeFinset.mp h
      by_cases red : R.Adj x y
      · exact Finset.mem_union_left _ ((crossRed R).mem_edgeFinset.mpr ⟨red,hxy⟩)
      · exact Finset.mem_union_right _ (Rᶜ.mem_edgeFinset.mpr ⟨hxy.ne, red⟩)
  exact (Finset.card_le_card cover).trans (Finset.card_union_le ..)

/-- With `2h` cells and a blue graph free of `K_h`, at least `h*s²` unordered
red edges join different cells. The estimate includes empty cells (`s = 0`). -/
theorem cross_red_lower (h s : ℕ) (hh : 2 ≤ h) (R : SimpleGraph (Fin (2*h) × Fin s))
    (cf : Rᶜ.CliqueFree h) : h*s^2 ≤ (crossRed R).edgeSet.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  change h*s^2 ≤ (crossRed R).edgeFinset.card
  obtain ⟨r,rfl⟩ : ∃ r, h = r+2 := ⟨h-2, by omega⟩
  have blue : 2*(r+1)*Rᶜ.edgeFinset.card ≤ r * (2*(r+2)*s)^2 := by
    simpa using weak_turan Rᶜ (r := r+1) cf
  have de := twice_between_edges (2*(r+2)) s
  rw [show 2*(r+2)-1 = 2*r+3 by omega] at de
  have count : 2*(r+1)*(between (2*(r+2)) s).edgeFinset.card =
      (r+1)*(2*(r+2)*s*((2*r+3)*s)) := by
    rw [←de]
    ring
  have allEdges := Nat.mul_le_mul_left (2*(r+1)) (red_blue_cover R)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(r+1) by positivity)
  nlinarith only [allEdges, count, blue, Nat.zero_le ((r+2)*s^2)]

end CrossCellRamsey

/-! ## Transport from a core to the ambient graph -/

namespace AmbientCrossCell
open CrossCellRamsey

variable {V : Type*}

/-- Choose `s` vertices in each row and retain the ambient vertex injection. -/
theorem choose_array {b s : ℕ} (B₀ : Finset V) (W : Fin b → Finset V)
    (disj : Pairwise fun i j => Disjoint (W i) (W j))
    (large : ∀ j, s ≤ (B₀ ∩ W j).card) :
    ∃ f : Fin b × Fin s ↪ V, ∀ p, f p ∈ B₀ ∧ f p ∈ W p.1 := by
  have room (j : Fin b) : Fintype.card (Fin s) ≤ Fintype.card ↥(B₀ ∩ W j) := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using large j
  let row (j : Fin b) : Fin s ↪ ↥(B₀ ∩ W j) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (room j))
  let pick (p : Fin b × Fin s) : V := (row p.1 p.2).val
  have loc (p : Fin b × Fin s) : pick p ∈ B₀ ∧ pick p ∈ W p.1 :=
    Finset.mem_inter.mp (row p.1 p.2).prop
  refine ⟨⟨pick, ?_⟩,loc⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have ij : i = j := by
    by_contra neq
    exact (Finset.disjoint_left.mp (disj neq) (loc (i,x)).2) (he ▸ (loc (j,y)).2)
  subst j
  exact congrArg (Prod.mk i) ((row i).injective (Subtype.ext he))

theorem no_blue_pullback {U : Type*} {h : ℕ} (R : SimpleGraph V) (B₀ : Finset V)
    (f : U ↪ V) (loc : ∀ u, f u ∈ B₀) (avoid : Rᶜ.CliqueFreeOn (B₀ : Set V) h) :
    (R.comap f)ᶜ.CliqueFree h := by
  intro t ht
  apply avoid (t := t.map f) (fun x hx => ?_)
  · refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      have localEdge := ht.isClique ha hb (fun e => hxy (congrArg f e))
      exact ⟨hxy,localEdge.2⟩
    · simpa using ht.card_eq
  · obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    exact loc a

theorem array_witness {h s : ℕ} (hh : 2 ≤ h) (R : SimpleGraph V) (B₀ : Finset V)
    (W : Fin (2*h) → Finset V) (f : Fin (2*h) × Fin s ↪ V)
    (loc : ∀ p, f p ∈ B₀ ∧ f p ∈ W p.1) (avoid : Rᶜ.CliqueFreeOn (B₀ : Set V) h) :
    ∃ E : Finset (Sym2 V), h*s^2 ≤ E.card ∧
      ∀ e ∈ E, ∃ x y : V, ∃ i j : Fin (2*h), e = s(x,y) ∧ R.Adj x y ∧
        x ∈ B₀ ∧ y ∈ B₀ ∧ i ≠ j ∧ x ∈ W i ∧ y ∈ W j := by
  let G := R.comap f
  let L := crossRed G
  have noBlue : Gᶜ.CliqueFree h := no_blue_pullback R B₀ f (fun p => (loc p).1) avoid
  refine ⟨L.edgeFinset.map f.sym2Map, ?_, ?_⟩
  · rw [Finset.card_map]
    exact (cross_red_lower h s hh G noBlue).trans_eq (Set.ncard_eq_toFinset_card' _)
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    induction a using Sym2.inductionOn with
    | _ u v =>
      have hadj : L.Adj u v := L.mem_edgeFinset.mp ha
      obtain ⟨red,diff⟩ := (crossRed_adj G u v).mp hadj
      exact ⟨f u,f v,u.1,v.1,rfl,red,(loc u).1,(loc v).1,diff,(loc u).2,(loc v).2⟩

/-- A single block supplies this many witnesses to the very same ambient edge
pool used by the unordered-pair pigeonhole argument. -/
theorem block_pool_lower {I J : Type*} [Fintype V] {h s : ℕ} (hh : 2 ≤ h)
    (B : I → Finset V) (i : I) (B₀ : Finset V) (sub : B₀ ⊆ B i)
    (R : SimpleGraph V) (avoid : Rᶜ.CliqueFreeOn (B₀ : Set V) h)
    (cells : Finset J) (W : J → Finset V) (disj : (cells : Set J).PairwiseDisjoint W)
    (labels : Fin (2*h) ↪ J) (listed : ∀ j, labels j ∈ cells)
    (large : ∀ j, s ≤ (B₀ ∩ W (labels j)).card) :
    h*s^2 ≤ ((SteinerEdgePartition.blockEdges B i) ∩
      ((cells.powersetCard 2).biUnion (CrossPairCount.pairEdges R W))).card := by
  have distinct : Pairwise fun j k : Fin (2*h) => Disjoint (W (labels j)) (W (labels k)) :=
    fun j k hjk => disj (listed j) (listed k) (labels.injective.ne hjk)
  obtain ⟨f,loc⟩ := choose_array B₀ (fun j => W (labels j)) distinct large
  obtain ⟨E,count,props⟩ := array_witness hh R B₀ (fun j => W (labels j)) f loc avoid
  apply count.trans (Finset.card_le_card ?_)
  intro e he
  obtain ⟨x,y,j,k,rfl,hxy,hx,hy,ne,hjx,hky⟩ := props e he
  apply Finset.mem_inter.mpr
  refine ⟨(SteinerEdgeBudget.cliqueOn (B i)).mem_edgeFinset.mpr
    ((SteinerEdgeBudget.cliqueOn_adj _ _ _).mpr ⟨hxy.ne,sub hx,sub hy⟩), ?_⟩
  have hne := labels.injective.ne ne
  refine Finset.mem_biUnion.mpr ⟨{labels j,labels k}, Finset.mem_powersetCard.mpr ⟨?_,?_⟩, ?_⟩
  · exact Finset.insert_subset (listed j) (Finset.singleton_subset_iff.mpr (listed k))
  · simp [hne]
  · rw [CrossPairCount.pairEdges_pair R W hne]
    exact Finset.mem_image.mpr ⟨(x,y),R.mk_mem_interedges_iff.mpr ⟨hjx,hky,hxy⟩,rfl⟩

end AmbientCrossCell

namespace SteinerDensePair
open SteinerCut CrossPairCount

theorem across_mono {V : Type*} {F R : SimpleGraph V} (le : F ≤ R) (U W : Finset V) :
    across F U W ⊆ across R U W := by
  intro e he
  obtain ⟨x,hx,y,hy,adj,rfl⟩ := (mem_across F U W e).mp he
  exact (mem_across R U W _).mpr ⟨x,hx,y,hy,le adj,rfl⟩

/-- The dense class pair forced by the selected blue-clique-free cores. -/
theorem many_blocks_dense_pair {I J V : Type*} [Fintype V] {h s : ℕ} (hh : 2 ≤ h)
    (B : I → Finset V) (blocks selected : Finset I) (design : PairDesign B blocks)
    (sel : selected ⊆ blocks) (cells : Finset J) (shape : cells.card = 2*h)
    (W : J → Finset V) (disj : (cells : Set J).PairwiseDisjoint W) (R : SimpleGraph V)
    (core : I → Finset V) (sub : ∀ i ∈ selected, core i ⊆ B i)
    (blueFree : ∀ i ∈ selected, Rᶜ.CliqueFreeOn (core i : Set V) h)
    (large : ∀ i ∈ selected, ∀ j ∈ cells, s ≤ (core i ∩ W j).card) :
    ∃ a ∈ cells, ∃ b ∈ cells, a ≠ b ∧
      selected.card * s^2 ≤ (2*h-1) * (pairEdges R W {a,b}).card := by
  classical
  let e : (↥cells) ≃ Fin (2*h) := Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using shape)
  let labels : Fin (2*h) ↪ J := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ cells))
  have listed (j : Fin (2*h)) : labels j ∈ cells := (e.symm j).property
  have localBound (i) (hi : i ∈ selected) := AmbientCrossCell.block_pool_lower hh B i (core i)
    (sub i hi) R (blueFree i hi) cells W disj labels listed (fun j => large i hi _ (listed j))
  obtain ⟨a,ha,b,hb,ne,bound⟩ := steiner_cross_pair_total B blocks selected design sel
    cells W (by omega) disj R (h*s^2) localBound
  refine ⟨a,ha,b,hb,ne,?_⟩
  have count : ((R ⊓ blockGraph B selected).interedges (W a) (W b)).card ≤
      (pairEdges R W {a,b}).card := calc
    _ = (across (R ⊓ blockGraph B selected) (W a) (W b)).card :=
      (across_card_inst (R ⊓ blockGraph B selected) _ (W a) (W b) (disj ha hb ne)).symm
    _ ≤ (across R (W a) (W b)).card :=
      Finset.card_le_card (across_mono inf_le_left (W a) (W b))
    _ = _ := by rw [pairEdges_pair R W ne]
  have choose : cells.card.choose 2 = h * (2*h-1) := by
    rw [shape, Nat.choose_two_right, Nat.mul_assoc]
    omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < h)
  calc
    h * (selected.card*s^2) = selected.card*(h*s^2) := by ac_rfl
    _ ≤ _ := bound
    _ ≤ cells.card.choose 2 * (pairEdges R W {a,b}).card := Nat.mul_le_mul_left _ count
    _ = _ := by rw [choose,Nat.mul_assoc]

end SteinerDensePair
