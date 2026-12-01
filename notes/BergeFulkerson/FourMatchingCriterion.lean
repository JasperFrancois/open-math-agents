import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Fin.Basic

/-!
# Extending a matching through its unmatched vertices

A perfect matching of the graph induced by the unmatched vertices extends a
prescribed matching of the ambient graph. Tutte's criterion supplies the
residual perfect matching when there is no violating set.
-/

open SimpleGraph

namespace BergeMatchingExtension

variable {V : Type*} {G : SimpleGraph V}

theorem extend_of_residual_perfect (F : G.Subgraph) (hF : F.IsMatching)
    (N : (G.induce F.vertsᶜ).Subgraph) (hN : N.IsPerfectMatching) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ F ≤ M := by
  let emb : G.induce F.vertsᶜ ↪g G := SimpleGraph.Embedding.induce F.vertsᶜ
  let T := N.map emb.toHom
  have matching : T.IsMatching := SimpleGraph.Subgraph.IsMatching.map emb.toHom emb.injective hN.1
  have verts : T.verts = F.vertsᶜ := by
    ext v
    constructor
    · rintro ⟨x, _, rfl⟩
      exact x.property
    · intro hv
      exact ⟨⟨v,hv⟩, hN.2 ⟨v,hv⟩, rfl⟩
  have disjoint : Disjoint F.support T.support := by
    rw [hF.support_eq_verts, matching.support_eq_verts, verts]
    exact disjoint_compl_right
  refine ⟨F ⊔ T, ⟨hF.sup matching disjoint, ?_⟩, le_sup_left⟩
  apply SimpleGraph.Subgraph.isSpanning_iff.mpr
  rw [SimpleGraph.Subgraph.verts_sup, verts, Set.union_compl_self]

theorem extend_of_no_tutte_violator [Finite V] (F : G.Subgraph) (hF : F.IsMatching)
    (no : ∀ u, ¬ (G.induce F.vertsᶜ).IsTutteViolator u) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ F ≤ M := by
  obtain ⟨N,hN⟩ := SimpleGraph.tutte.mpr no
  exact extend_of_residual_perfect F hF N hN

theorem edges_extend_of_no_tutte_violator [Finite V] (F : G.Subgraph) (hF : F.IsMatching)
    (no : ∀ u, ¬ (G.induce F.vertsᶜ).IsTutteViolator u) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ F.edgeSet ⊆ M.edgeSet := by
  obtain ⟨M,hM,sub⟩ := extend_of_no_tutte_violator F hF no
  exact ⟨M,hM,SimpleGraph.Subgraph.edgeSet_mono sub⟩

end BergeMatchingExtension

/-!
# Necessity of the four-matching residual criterion

Start with any five perfect matchings covering every edge. Keep the first four
and construct the graph of all edges they miss, on exactly the endpoints of
those edges. It is a matching. Removing its vertices from the ambient graph
leaves a perfect matching, obtained by restricting the original fifth one.
Consequently the residual graph has no Tutte violator. The missed graph is
defined solely from the first four matchings.
-/

open SimpleGraph

namespace BergeNecessity
variable {V : Type*} {G : SimpleGraph V}

/-- Omit isolated vertices when taking the edges missed by a family of subgraphs. -/
def missed {ι : Type*} (M : ι → G.Subgraph) : G.Subgraph where
  verts := {x | ∃ y, G.Adj x y ∧ ∀ i, ¬ (M i).Adj x y}
  Adj x y := G.Adj x y ∧ ∀ i, ¬ (M i).Adj x y
  adj_sub := fun h => h.1
  edge_vert := fun {_ y} h => ⟨y,h⟩
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun i rev => h.2 i rev.symm⟩⟩

theorem missed_edge_iff {ι : Type*} (M : ι → G.Subgraph) (e : Sym2 V) :
    e ∈ (missed M).edgeSet ↔ e ∈ G.edgeSet ∧ ∀ i, e ∉ (M i).edgeSet := by
  induction e using Sym2.inductionOn with
  | _ x y => rfl

theorem missed_support {ι : Type*} (M : ι → G.Subgraph) :
    (missed M).support = (missed M).verts := by rfl

abbrev firstFour (M : Fin 5 → G.Subgraph) : Fin 4 → G.Subgraph := fun i => M i.castSucc

theorem missed_le_last (M : Fin 5 → G.Subgraph)
    (cover : ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet) :
    missed (firstFour M) ≤ M (Fin.last 4) := by
  have adj {x y : V} (h : (missed (firstFour M)).Adj x y) : (M (Fin.last 4)).Adj x y := by
    obtain ⟨i,hi⟩ := cover s(x,y) h.1
    rcases (Fin.eq_castSucc_or_eq_last i) with ⟨j,rfl⟩ | rfl
    · exact (h.2 j hi).elim
    · exact hi
  constructor
  · intro x hx
    obtain ⟨y,hy⟩ := hx
    exact (adj hy).fst_mem
  · exact fun {_ _} h => adj h

theorem missed_matching (M : Fin 5 → G.Subgraph) (perfect : ∀ i, (M i).IsPerfectMatching)
    (cover : ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet) :
    (missed (firstFour M)).IsMatching := by
  have contain := missed_le_last M cover
  intro x hx
  obtain ⟨y,edge⟩ := hx
  refine ⟨y,edge,fun z other => ?_⟩
  exact (perfect (Fin.last 4)).1.eq_of_adj_left (contain.2 other) (contain.2 edge)

/-- Restrict the edge relation of `M` to an induced graph without discarding any
vertices of that smaller ambient graph. -/
def restricted (M : G.Subgraph) (S : Set V) : (G.induce S).Subgraph where
  verts := Set.univ
  Adj x y := M.Adj x.val y.val
  adj_sub := fun h => h.adj_sub
  edge_vert := fun {_ _} _ => Set.mem_univ _
  symm := ⟨fun _ _ h => h.symm⟩

/-- Deleting the endpoints of a submatching of a perfect matching preserves
a perfect matching on the remaining induced graph. -/
theorem restrict_perfect {F M : G.Subgraph} (full : M.IsPerfectMatching)
    (small : F.IsMatching) (contain : F ≤ M) :
    (restricted M F.vertsᶜ).IsPerfectMatching := by
  apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
  intro u
  obtain ⟨y,edge,unique⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp full u.val
  have outside : y ∉ F.verts := by
    intro hy
    obtain ⟨z,fedge,_⟩ := small hy
    have eq : z = u.val := full.1.eq_of_adj_left (contain.2 fedge) edge.symm
    exact u.property (eq ▸ fedge.snd_mem)
  refine ⟨⟨y,outside⟩,edge,fun z hz => ?_⟩
  exact Subtype.ext (unique z.val hz)

theorem residual_perfect (M : Fin 5 → G.Subgraph) (perfect : ∀ i, (M i).IsPerfectMatching)
    (cover : ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet) :
    ∃ N : (G.induce (missed (firstFour M)).vertsᶜ).Subgraph, N.IsPerfectMatching :=
  ⟨_, restrict_perfect (perfect (Fin.last 4)) (missed_matching M perfect cover) (missed_le_last M cover)⟩

/-- Necessary four-matching certificate for any finite graph with a five-cover. -/
theorem five_cover_necessity [Finite V] (M : Fin 5 → G.Subgraph)
    (perfect : ∀ i, (M i).IsPerfectMatching) (cover : ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet) :
    ∃ four : Fin 4 → G.Subgraph, (∀ i, (four i).IsPerfectMatching) ∧
      (∀ e : Sym2 V, e ∈ (missed four).edgeSet ↔ e ∈ G.edgeSet ∧ ∀ i, e ∉ (four i).edgeSet) ∧
      (missed four).IsMatching ∧
      ∀ u, ¬(G.induce (missed four).vertsᶜ).IsTutteViolator u := by
  exact ⟨firstFour M,fun i => perfect i.castSucc,missed_edge_iff _,
    missed_matching M perfect cover,SimpleGraph.tutte.mp (residual_perfect M perfect cover)⟩

end BergeNecessity

/-!
# Missed edges of perfect matchings in a cubic graph

At a vertex of degree three, two neighbours can be missed precisely when all
the perfect matchings use the same remaining neighbour. Applied at all
vertices, this says that the canonical graph of missed edges is a matching
exactly when no edge belongs to every perfect matching in the family.

The argument applies to any nonempty family, with four matchings as the case
used in the residual Tutte criterion for Berge's five-cover problem.
-/

open SimpleGraph BergeNecessity

namespace BergeCubicMissed
variable {ι V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable def used (M : ι → G.Subgraph) (v : V) : Finset V := by
  classical
  exact (G.neighborFinset v).filter (fun w => ∃ i, (M i).Adj v w)

noncomputable def unused (M : ι → G.Subgraph) (v : V) : Finset V :=
  G.neighborFinset v \ used M v

omit [DecidableEq V] in
theorem mem_used (M : ι → G.Subgraph) (v w : V) :
    w ∈ used M v ↔ ∃ i, (M i).Adj v w := by
  classical
  simp only [used, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  constructor
  · exact And.right
  · rintro ⟨i,hi⟩
    exact ⟨hi.adj_sub, i, hi⟩

theorem mem_unused (M : ι → G.Subgraph) (v w : V) :
    w ∈ unused M v ↔ (missed M).Adj v w := by
  classical
  rw [unused,Finset.mem_sdiff,mem_used,SimpleGraph.mem_neighborFinset]
  change ((G.Adj v w ∧ ¬∃ i, (M i).Adj v w) ↔ G.Adj v w ∧ ∀ i, ¬(M i).Adj v w)
  simp only [not_exists]

theorem incident_partition (M : ι → G.Subgraph) (v : V) :
    (unused M v).card + (used M v).card = G.degree v := by
  have sub : used M v ⊆ G.neighborFinset v := fun w hw => by
    obtain ⟨i,hi⟩ := (mem_used M v w).mp hw
    exact (G.mem_neighborFinset v w).mpr hi.adj_sub
  exact (Finset.card_sdiff_add_card_eq_card sub).trans (G.card_neighborFinset_eq_degree v)

theorem matching_iff_unused (M : ι → G.Subgraph) :
    (missed M).IsMatching ↔ ∀ v, (unused M v).card ≤ 1 := by
  constructor
  · intro hm v
    exact Finset.card_le_one.mpr (fun x hx y hy =>
      hm.eq_of_adj_left ((mem_unused M v x).mp hx) ((mem_unused M v y).mp hy))
  · intro small v hv
    obtain ⟨w,hw⟩ := hv
    refine ⟨w,hw,fun x hx => ?_⟩
    exact Finset.card_le_one.mp (small v) x ((mem_unused M v x).mpr hx) w ((mem_unused M v w).mpr hw)

omit [DecidableEq V] in
theorem shared_neighbour_iff [Nonempty ι] (M : ι → G.Subgraph)
    (perfect : ∀ i, (M i).IsPerfectMatching) (v : V) :
    (∃ w, ∀ i, (M i).Adj v w) ↔ (used M v).card ≤ 1 := by
  classical
  constructor
  · rintro ⟨w,all⟩
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨i,xi⟩ := (mem_used M v x).mp hx
    obtain ⟨j,yj⟩ := (mem_used M v y).mp hy
    exact ((perfect i).1.eq_of_adj_left xi (all i)).trans ((perfect j).1.eq_of_adj_left yj (all j)).symm
  · intro few
    let i₀ := Classical.choice (inferInstance : Nonempty ι)
    obtain ⟨w,hw,_⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp (perfect i₀) v
    have inW := (mem_used M v w).mpr ⟨i₀,hw⟩
    refine ⟨w,?_⟩
    intro i
    obtain ⟨x,hx,_⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp (perfect i) v
    have eq := Finset.card_le_one.mp few x ((mem_used M v x).mpr ⟨i,hx⟩) w inW
    exact eq ▸ hx

theorem matching_iff [Nonempty ι] (cubic : ∀ v, G.degree v = 3) (M : ι → G.Subgraph)
    (perfect : ∀ i, (M i).IsPerfectMatching) :
    (missed M).IsMatching ↔ ¬ ∃ e ∈ G.edgeSet, ∀ i, e ∈ (M i).edgeSet := by
  classical
  rw [matching_iff_unused]
  constructor
  · intro localBound
    rintro ⟨e,_,all⟩
    induction e using Sym2.inductionOn with
    | _ v w =>
      have usedBound := (shared_neighbour_iff M perfect v).mp ⟨w,all⟩
      have deg := (incident_partition M v).trans (cubic v)
      have missedBound := localBound v
      omega
  · intro noCommon v
    by_contra! h
    have deg := (incident_partition M v).trans (cubic v)
    have usedBound : (used M v).card ≤ 1 := by omega
    obtain ⟨w,all⟩ := (shared_neighbour_iff M perfect v).mpr usedBound
    let i₀ := Classical.choice (inferInstance : Nonempty ι)
    exact noCommon ⟨s(v,w), (all i₀).adj_sub, all⟩

/-- Four perfect matchings in a cubic graph leave a matching of missed edges
if and only if their common edge intersection is empty. -/
theorem four_matching_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (cubic : ∀ v, G.degree v = 3) (M : Fin 4 → G.Subgraph)
    (perfect : ∀ i, (M i).IsPerfectMatching) :
    (missed M).IsMatching ↔ ¬ ∃ e ∈ G.edgeSet, ∀ i, e ∈ (M i).edgeSet :=
  matching_iff cubic M perfect

end BergeCubicMissed

/-!
# An exact four-matching criterion for five-coverability

In a finite cubic simple graph, four perfect matchings can be completed to a
five-cover precisely when they have no common edge and the graph remaining
after the endpoints of all missed edges are removed satisfies Tutte's
criterion. The test applies to a specified quartet.
-/

open SimpleGraph BergeNecessity
namespace BergeFourCriterion

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem completion_iff (cubic : ∀ v, G.degree v = 3) (M : Fin 4 → G.Subgraph)
    (perfect : ∀ i, (M i).IsPerfectMatching) :
    (∃ N : G.Subgraph, N.IsPerfectMatching ∧
      ∀ e ∈ G.edgeSet, (∃ i, e ∈ (M i).edgeSet) ∨ e ∈ N.edgeSet) ↔
    (¬ ∃ e ∈ G.edgeSet, ∀ i, e ∈ (M i).edgeSet) ∧
      ∀ u, ¬ (G.induce (missed M).vertsᶜ).IsTutteViolator u := by
  constructor
  · rintro ⟨N,hn,cover⟩
    let five : Fin 5 → G.Subgraph := Fin.lastCases N M
    have perf : ∀ i, (five i).IsPerfectMatching := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [five,Fin.lastCases_last] using hn
      · simpa only [five,Fin.lastCases_castSucc] using perfect j
    have cov : ∀ e ∈ G.edgeSet, ∃ i, e ∈ (five i).edgeSet := by
      intro e he
      rcases cover e he with ⟨i,hi⟩ | last
      · exact ⟨i.castSucc,by simpa only [five,Fin.lastCases_castSucc] using hi⟩
      · exact ⟨Fin.last 4,by simpa only [five,Fin.lastCases_last] using last⟩
    have first : firstFour five = M := by funext j; simp only [firstFour,five,Fin.lastCases_castSucc]
    have m := missed_matching five perf cov
    have residual := SimpleGraph.tutte.mp (residual_perfect five perf cov)
    rw [first] at m residual
    exact ⟨(BergeCubicMissed.four_matching_iff G cubic M perfect).mp m,residual⟩
  · rintro ⟨empty,tutte⟩
    have m := (BergeCubicMissed.four_matching_iff G cubic M perfect).mpr empty
    obtain ⟨N,hn,included⟩ := BergeMatchingExtension.extend_of_no_tutte_violator (missed M) m tutte
    refine ⟨N,hn,?_⟩
    intro e he
    by_cases covered : ∃ i, e ∈ (M i).edgeSet
    · exact Or.inl covered
    · exact Or.inr (SimpleGraph.Subgraph.edgeSet_mono included ((missed_edge_iff M e).mpr
        ⟨he,fun i h => covered ⟨i,h⟩⟩))

theorem five_cover_iff (cubic : ∀ v, G.degree v = 3) :
    (∃ five : Fin 5 → G.Subgraph, (∀ i, (five i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (five i).edgeSet) ↔
    ∃ four : Fin 4 → G.Subgraph, (∀ i, (four i).IsPerfectMatching) ∧
      (¬ ∃ e ∈ G.edgeSet, ∀ i, e ∈ (four i).edgeSet) ∧
      ∀ u, ¬ (G.induce (missed four).vertsᶜ).IsTutteViolator u := by
  constructor
  · rintro ⟨five,perfect,cover⟩
    obtain ⟨four,pm,_,matching,no⟩ := five_cover_necessity five perfect cover
    exact ⟨four,pm,(BergeCubicMissed.four_matching_iff G cubic four pm).mp matching,no⟩
  · rintro ⟨four,pm,common,no⟩
    obtain ⟨N,hn,cover⟩ := (completion_iff G cubic four pm).mpr ⟨common,no⟩
    refine ⟨Fin.lastCases N four,?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.lastCases_last] using hn
      · simpa only [Fin.lastCases_castSucc] using pm j
    · intro e he
      rcases cover e he with ⟨i,hi⟩ | last
      · exact ⟨i.castSucc,by simpa only [Fin.lastCases_castSucc] using hi⟩
      · exact ⟨Fin.last 4,by simpa only [Fin.lastCases_last] using last⟩

end BergeFourCriterion
