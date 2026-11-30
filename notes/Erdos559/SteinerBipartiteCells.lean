import notes.Erdos559.SteinerDensePair

/-!
# Unordered edge pools between matching blocks

In Draganić and Petrova, *Size-Ramsey numbers of graphs with maximum degree
three*, Definition 5.16 and Lemmas 5.17–5.18, each pair of blocks in a fixed
matching supports a complete bipartite graph. This module identifies the
partition of the eligible ambient edges before any random choices. See
https://arxiv.org/abs/2207.05048.

The labels in a pair form a two-element finset. Hence the same ambient edge
has a unique pool, independently of the order of its endpoints. For blocks
of size `C`, each pool contains exactly `C²` unordered edges.
-/

open SimpleGraph Finset
open scoped Classical BigOperators

namespace SteinerBipartiteCells

variable {V J : Type*} [Fintype V]

noncomputable def pool (W : J → Finset V) (P : Finset J) : Finset (Sym2 V) :=
  CrossPairCount.pairEdges ⊤ W P

omit [Fintype V] in
theorem pool_pair (W : J → Finset V) {a b : J} (ne : a ≠ b) :
    pool W {a,b} = CrossPairCount.across ⊤ (W a) (W b) :=
  CrossPairCount.pairEdges_pair _ W ne

/-- Only vertices in different listed blocks can be adjacent. -/
def eligibleGraph (W : J → Finset V) (labels : Finset J) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ a ∈ labels, ∃ b ∈ labels, a ≠ b ∧ x ∈ W a ∧ y ∈ W b
  symm := ⟨by
    rintro x y ⟨ne,a,ha,b,hb,ab,hx,hy⟩
    exact ⟨ne.symm,b,hb,a,ha,ab.symm,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem mem_eligible (W : J → Finset V) (labels : Finset J)
    (matching : (labels : Set J).PairwiseDisjoint W) (x y : V) :
    s(x,y) ∈ (eligibleGraph W labels).edgeFinset ↔
      ∃ a ∈ labels, ∃ b ∈ labels, a ≠ b ∧ x ∈ W a ∧ y ∈ W b := by
  rw [SimpleGraph.mem_edgeFinset]
  constructor
  · exact fun h => h.2
  · rintro ⟨a,ha,b,hb,ne,hx,hy⟩
    exact ⟨(matching ha hb ne).forall_ne_finset hx hy,a,ha,b,hb,ne,hx,hy⟩

omit [Fintype V] in
/-- Recover labelled blocks and an orientation of any unordered edge in a pool. -/
theorem witnesses (W : J → Finset V) (labels : Finset J) {P : Finset J} {e : Sym2 V}
    (pair : P ∈ labels.powersetCard 2) (member : e ∈ pool W P) :
    ∃ a ∈ labels, ∃ b ∈ labels, a ≠ b ∧ P = {a,b} ∧
      ∃ x ∈ W a, ∃ y ∈ W b, x ≠ y ∧ s(x,y) = e := by
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp pair
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp card
  rw [pool_pair W ab] at member
  refine ⟨a,sub (by simp),b,sub (by simp),ab,rfl,?_⟩
  exact (CrossPairCount.mem_across ⊤ (W a) (W b) _).mp member

omit [Fintype V] in
theorem pairwise_disjoint (W : J → Finset V) (labels : Finset J)
    (matching : (labels : Set J).PairwiseDisjoint W) :
    ((labels.powersetCard 2 : Finset (Finset J)) : Set (Finset J)).PairwiseDisjoint (pool W) := by
  have unique {a b : J} {x : V} (ha : a ∈ labels) (hb : b ∈ labels) (hx : x ∈ W a) (hy : x ∈ W b) :
      a = b := by
    by_contra ne
    exact Finset.disjoint_left.mp (matching ha hb ne) hx hy
  intro P hP Q hQ ne
  apply Finset.disjoint_left.mpr
  intro e ep eq
  obtain ⟨a,ha,b,hb,_,rfl,x,hx,y,hy,_,exy⟩ := witnesses W labels hP ep
  obtain ⟨c,hc,d,hd,_,rfl,z,hz,w,hw,_,ezw⟩ := witnesses W labels hQ eq
  rcases Sym2.eq_iff.mp (exy.trans ezw.symm) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ne (by rw [unique ha hc hx hz, unique hb hd hy hw])
  · exact ne (by rw [unique ha hd hx hw, unique hb hc hy hz, Finset.pair_comm])

omit [Fintype V] in
theorem pool_card (W : J → Finset V) (labels : Finset J)
    (matching : (labels : Set J).PairwiseDisjoint W) {C : ℕ}
    (sizes : ∀ a ∈ labels, (W a).card = C) {P : Finset J} (pair : P ∈ labels.powersetCard 2) :
    (pool W P).card = C^2 := by
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp pair
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp card
  have ha := sub (Finset.mem_insert_self a {b})
  have hb : b ∈ labels := sub (by simp)
  have dis := matching ha hb ab
  have rect : (⊤ : SimpleGraph V).interedges (W a) (W b) = (W a) ×ˢ (W b) := by
    ext ⟨x,y⟩
    rw [SimpleGraph.mk_mem_interedges_iff, Finset.mem_product]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,dis.forall_ne_finset h.1 h.2⟩⟩
  rw [pool_pair W ab]
  calc
    _ = ((⊤ : SimpleGraph V).interedges (W a) (W b)).card :=
      CrossPairCount.across_card_inst _ _ _ _ dis
    _ = _ := by rw [rect, Finset.card_product, sizes a ha, sizes b hb, pow_two]

theorem union_eq_eligible (W : J → Finset V) (labels : Finset J) :
    (labels.powersetCard 2).biUnion (pool W) = (eligibleGraph W labels).edgeFinset := by
  ext e
  constructor
  · intro h
    obtain ⟨P,hP,ep⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,ha,b,hb,ne,_,x,hx,y,hy,diff,rfl⟩ := witnesses W labels hP ep
    exact (eligibleGraph W labels).mem_edgeFinset.mpr ⟨diff,a,ha,b,hb,ne,hx,hy⟩
  · induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      obtain ⟨xy,a,ha,b,hb,ab,hx,hy⟩ := (eligibleGraph W labels).mem_edgeFinset.mp h
      exact CrossPairCount.edge_in_pair_union ⊤ W labels ha hb ab hx hy xy

theorem unique_pool (W : J → Finset V) (labels : Finset J)
    (matching : (labels : Set J).PairwiseDisjoint W) {e : Sym2 V}
    (eligible : e ∈ (eligibleGraph W labels).edgeFinset) :
    ∃! P, P ∈ labels.powersetCard 2 ∧ e ∈ pool W P := by
  rw [← union_eq_eligible] at eligible
  obtain ⟨P,hP,ep⟩ := Finset.mem_biUnion.mp eligible
  refine ⟨P,⟨hP,ep⟩,?_⟩
  rintro Q ⟨hQ,eq⟩
  by_contra ne
  exact Finset.disjoint_left.mp (pairwise_disjoint W labels matching hQ hP ne) eq ep

theorem eligible_card (W : J → Finset V) (labels : Finset J)
    (matching : (labels : Set J).PairwiseDisjoint W) {C : ℕ}
    (sizes : ∀ a ∈ labels, (W a).card = C) :
    (eligibleGraph W labels).edgeFinset.card = labels.card.choose 2 * C^2 := by
  rw [← union_eq_eligible, Finset.card_biUnion (pairwise_disjoint W labels matching)]
  calc
    _ = ∑ _P ∈ labels.powersetCard 2, C^2 :=
      Finset.sum_congr rfl fun _ hP => pool_card W labels matching sizes hP
    _ = _ := by simp

end SteinerBipartiteCells