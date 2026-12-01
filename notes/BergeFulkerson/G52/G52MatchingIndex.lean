import G52Reference
import FormalConjectures.Wikipedia.BergeFulkersonConjecture
import Mathlib.Data.Fin.VecNotation

/-!
# The perfect matching index of G52 is four

Explicit certificates on the original 52-vertex graph of Goedgebeur et al.
give a cover by four perfect matchings and an exact double cover by six.
A three-matching cover would contradict its checked Petersen-colouring
obstruction. See https://arxiv.org/abs/2608.10028, Section 5.5.
-/

/-
# Matching witnesses for the 52-vertex graph G52

The rows are mate functions on the vertex numbering in `OMA.PetersenDisproof.graphEdges`.
The four rows cover every edge; the six rows cover every edge exactly twice.
The graph is the counterexample of Goedgebeur et al., arXiv:2608.10028.
-/

namespace G52Witness

def four : Fin 4 → Fin 52 → Fin 52 :=
  ![![1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 11, 10, 15,
       16, 45, 12, 13, 18, 17, 20, 19, 23, 24, 21, 22, 26,
       25, 28, 27, 31, 32, 29, 30, 51, 38, 39, 40, 41, 34,
       35, 36, 37, 43, 42, 48, 14, 49, 50, 44, 46, 47, 33],
    ![4, 2, 1, 7, 0, 17, 8, 3, 6, 10, 9, 31, 14,
       15, 12, 13, 51, 5, 22, 23, 33, 24, 18, 19, 21, 29,
       27, 26, 48, 25, 32, 11, 30, 20, 35, 34, 37, 36, 40,
       41, 38, 39, 46, 44, 43, 49, 42, 50, 28, 45, 47, 16],
    ![39, 5, 6, 16, 7, 1, 2, 4, 12, 13, 14, 15, 8,
       9, 10, 11, 3, 21, 19, 18, 24, 17, 34, 25, 20, 23,
       27, 26, 32, 31, 33, 29, 28, 30, 22, 36, 35, 41, 40,
       0, 38, 37, 43, 42, 45, 44, 48, 49, 46, 47, 51, 50],
    ![39, 5, 6, 16, 7, 1, 2, 4, 12, 13, 14, 15, 8,
       9, 10, 11, 3, 21, 19, 18, 24, 17, 34, 25, 20, 23,
       30, 31, 48, 32, 26, 27, 29, 51, 22, 36, 35, 50, 41,
       0, 42, 38, 40, 47, 45, 44, 49, 43, 28, 46, 37, 33]]

def six : Fin 6 → Fin 52 → Fin 52 :=
  ![![1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 11, 10, 14,
       15, 12, 13, 51, 18, 17, 20, 19, 23, 24, 21, 22, 26,
       25, 31, 48, 32, 33, 27, 29, 30, 35, 34, 37, 36, 40,
       41, 38, 39, 43, 42, 45, 44, 49, 50, 28, 46, 47, 16],
    ![1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 11, 10, 14,
       15, 12, 13, 51, 18, 17, 20, 19, 24, 34, 25, 21, 23,
       27, 26, 32, 31, 33, 29, 28, 30, 22, 36, 35, 50, 40,
       41, 38, 39, 43, 42, 45, 44, 48, 49, 46, 47, 37, 16],
    ![4, 2, 1, 7, 0, 17, 8, 3, 6, 10, 9, 31, 15,
       16, 45, 12, 13, 5, 19, 18, 33, 23, 24, 21, 22, 29,
       27, 26, 48, 25, 32, 11, 30, 20, 38, 39, 40, 41, 34,
       35, 36, 37, 46, 44, 43, 14, 42, 49, 28, 47, 51, 50],
    ![4, 2, 1, 7, 0, 17, 8, 3, 6, 10, 9, 31, 15,
       16, 45, 12, 13, 5, 19, 18, 33, 24, 34, 25, 21, 23,
       30, 28, 27, 32, 26, 11, 29, 20, 22, 39, 37, 36, 41,
       35, 42, 38, 40, 47, 48, 14, 49, 43, 44, 46, 51, 50],
    ![39, 5, 6, 16, 7, 1, 2, 4, 12, 13, 14, 15, 8,
       9, 10, 11, 3, 21, 22, 23, 24, 17, 18, 19, 20, 29,
       30, 31, 32, 25, 26, 27, 28, 51, 35, 34, 40, 50, 41,
       0, 36, 38, 46, 47, 48, 49, 42, 43, 44, 45, 37, 33],
    ![39, 5, 6, 16, 7, 1, 2, 4, 12, 13, 14, 15, 8,
       9, 10, 11, 3, 21, 22, 23, 24, 17, 18, 19, 20, 26,
       25, 28, 27, 31, 32, 29, 30, 51, 38, 36, 35, 41, 34,
       0, 42, 37, 40, 44, 43, 49, 48, 50, 46, 45, 47, 33]]

end G52Witness

/-
# From a three-cover to a Petersen colouring

Colour each edge by one of the three matchings containing it. Edges in the
same matching cannot meet, so at each cubic vertex the three colours occur
exactly once. Relabel them using the three edges of a single Petersen star.
-/

open SimpleGraph PetersenColoringConjecture

namespace BergeThreeCover

theorem petersen_of_three_cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (M : Fin 3 → G.Subgraph) (matching : ∀ i, (M i).IsMatching)
    (cover : ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet) :
    ∃ φ : Sym2 V → Sym2 PetersenVertex, IsPetersenColoring G φ := by
  classical
  let colour (e : Sym2 V) : Fin 3 := if he : e ∈ G.edgeSet then (cover e he).choose else 0
  have chosen (e : Sym2 V) (he : e ∈ G.edgeSet) : e ∈ (M (colour e)).edgeSet := by
    simpa only [colour, dif_pos he] using (cover e he).choose_spec
  have proper (v : V) : Set.InjOn colour (G.incidenceFinset v : Set (Sym2 V)) := by
    intro e he f hf same
    have pe := (G.mem_incidenceFinset v e).mp he
    have pf := (G.mem_incidenceFinset v f).mp hf
    have em := chosen e pe.1
    have fm : f ∈ (M (colour e)).edgeSet := same ▸ chosen f pf.1
    obtain ⟨x,rfl⟩ := Sym2.mem_iff_exists.mp pe.2
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp pf.2
    have eq : x = y := (matching _).eq_of_adj_left em fm
    exact congrArg (fun z => s(v,z)) eq
  let star := petersenGraph.incidenceFinset petersenVertex01
  have size : star.card = 3 :=
    (petersenGraph.card_incidenceFinset_eq_degree petersenVertex01).trans (petersenGraph_degree _)
  let palette : Fin 3 ≃ ↥star := (Fintype.equivFinOfCardEq ((Fintype.card_coe star).trans size)).symm
  let φ (e : Sym2 V) : Sym2 PetersenVertex := (palette (colour e)).val
  have inject (v : V) : Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V)) :=
    fun e he f hf same => proper v he hf (palette.injective (Subtype.ext same))
  refine ⟨φ, fun v => ⟨petersenVertex01, ?_, inject v⟩⟩
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ha
    exact (palette (colour e)).property
  · rw [Finset.card_image_of_injOn (inject v), G.card_incidenceFinset_eq_degree, cubic v]
    exact size.le


open OMA.PetersenDisproof in
/-- Specialization of the last computation in the accepted Petersen disproof.
The row checks and the no-ring theorem are imported from the original proof
of the Goedgebeur et al. counterexample (arXiv:2608.10028).
Source: lefttosolve2/open-math-agents,
`proofs/PetersenColoringConjecture.petersen_coloring_conjecture.lean`,
Git blob `2329432e2442e08401f9893f15c080408ed77122`. -/
theorem g52_no_petersen : ¬ ∃ φ : Col, IsPetersenColoring G52 φ := by
  rintro ⟨φ,hφ⟩
  let red (k : Fin 3) : CP := (paint φ (up k 0) (up (k + 2) 5), paint φ (lo k 6) (lo (k + 2) 3))
  have cf (k : Fin 3) : ⟨red k, red (k + 1), paint φ (junc k) 51⟩ ∈ fRows := by
    have ht := col_w hφ (up_n k); have hb := col_w hφ (lo_n k); have hg := v_star hφ (ju_n k)
    rw [paint_comm φ (lo k 0) (up k 6)] at hb
    rw [paint_comm φ (junc k) (up k 3), paint_comm φ (junc k) (lo k 5)] at hg
    simpa only [red, (by decide : ∀ k : Fin 3, k + 1 + 2 = k),
      paint_comm φ (up k 5) (up (k + 1) 0), paint_comm φ (lo k 3) (lo (k + 1) 6)] using f_mem ht hb hg
  exact no_ring (cf 0) (cf 1) (cf 2)

open OMA.PetersenDisproof in
theorem g52_no_three_matchings :
    ¬ ∃ M : Fin 3 → G52.Subgraph, (∀ i, (M i).IsMatching) ∧
      ∀ e ∈ G52.edgeSet, ∃ i, e ∈ (M i).edgeSet := by
  rintro ⟨M, matching, cover⟩
  exact g52_no_petersen (petersen_of_three_cover G52 cubic M matching cover)

open OMA.PetersenDisproof in
theorem g52_no_three_perfect_cover :
    ¬ ∃ M : Fin 3 → G52.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G52.edgeSet, ∃ i, e ∈ (M i).edgeSet := by
  rintro ⟨M, perfect, cover⟩
  exact g52_no_three_matchings ⟨M, fun i => (perfect i).1, cover⟩

end BergeThreeCover

/-
# Four- and six-matching certificates on the 52-vertex Petersen-colouring counterexample

The graph is the existing `OMA.PetersenDisproof.G52` from the upstream proof
of the Petersen-colouring disproof. For the original graphs and their known
matching properties see Goedgebeur et al., https://arxiv.org/abs/2608.10028.
The tables specify a mate for each vertex in each perfect matching.
All checks below are performed by the Lean kernel.
-/

open SimpleGraph OMA.PetersenDisproof

namespace G52Covers

def matching (f : V → V) (edge : ∀ x, G52.Adj x (f x)) (invol : ∀ x, f (f x) = x) :
    G52.Subgraph where
  verts := Set.univ
  Adj x y := f x = y
  adj_sub := by intro x y h; subst y; exact edge x
  edge_vert := by simp
  symm := ⟨by intro x y h; subst y; exact invol x⟩

theorem perfect (f : V → V) (edge : ∀ x, G52.Adj x (f x)) (invol : ∀ x, f (f x) = x) :
    (matching f edge invol).IsPerfectMatching :=
  ⟨fun x _ => ⟨f x,rfl,fun w h => Eq.symm (show f x = w from h)⟩,fun _ => Set.mem_univ _⟩

def hits {k : ℕ} (f : Fin k → V → V) (x y : V) : Finset (Fin k) :=
  Finset.univ.filter fun i => f i x = y

theorem hits_swap {k : ℕ} (f : Fin k → V → V) (inv : ∀ i x, f i (f i x)=x) (x y : V) :
    hits f x y = hits f y x := by
  ext i
  simp only [hits,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor <;> intro eq
  · rw [←eq]; exact inv i x
  · rw [←eq]; exact inv i y

theorem all_edge_counts {k : ℕ} (f : Fin k → V → V) (inv : ∀ i x, f i (f i x)=x)
    (test : ℕ → Bool) (passed : graphEdges.all (fun e => test (hits f e.1 e.2).card) = true)
    (x y : V) (edge : G52.Adj x y) : test (hits f x y).card = true := by
  rcases edge with forward | backward
  · exact List.all_eq_true.mp passed (x,y) forward
  · rw [hits_swap f inv x y]
    exact List.all_eq_true.mp passed (y,x) backward

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem four_valid : ∀ i x, G52.Adj x (G52Witness.four i x) ∧
    G52Witness.four i (G52Witness.four i x)=x := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem six_valid : ∀ i x, G52.Adj x (G52Witness.six i x) ∧
    G52Witness.six i (G52Witness.six i x)=x := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem four_counts : graphEdges.all (fun e => decide (0 < (hits G52Witness.four e.1 e.2).card)) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem six_counts : graphEdges.all (fun e => decide ((hits G52Witness.six e.1 e.2).card = 2)) = true := by
  decide +kernel

def four (i : Fin 4) : G52.Subgraph :=
  matching (G52Witness.four i) (fun x => (four_valid i x).1) (fun x => (four_valid i x).2)

def six (i : Fin 6) : G52.Subgraph :=
  matching (G52Witness.six i) (fun x => (six_valid i x).1) (fun x => (six_valid i x).2)

theorem four_cover : (∀ i, (four i).IsPerfectMatching) ∧
    ∀ e ∈ G52.edgeSet, ∃ i, e ∈ (four i).edgeSet := by
  refine ⟨fun i => perfect _ _ _,?_⟩
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    have pos := all_edge_counts G52Witness.four (fun i v => (four_valid i v).2)
      (fun z => decide (0 < z)) four_counts x y he
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (of_decide_eq_true pos)
    exact ⟨i,(Finset.mem_filter.mp hi).2⟩

theorem six_double_cover : BergeFulkersonConjecture.IsPerfectMatchingCover G52 6 2 six := by
  classical
  refine ⟨fun i => perfect _ _ _,?_⟩
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    have eq := all_edge_counts G52Witness.six (fun i v => (six_valid i v).2)
      (fun z => decide (z=2)) six_counts x y he
    have same : (Finset.univ.filter (fun i => s(x,y) ∈ (six i).edgeSet)) = hits G52Witness.six x y := by
      ext i
      simp only [hits,Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    exact (congrArg Finset.card same).trans (of_decide_eq_true eq)

/-- Four is the least possible size of a covering family of perfect matchings. -/
theorem exact_index : IsLeast {k : ℕ | ∃ M : Fin k → G52.Subgraph,
    (∀ i, (M i).IsPerfectMatching) ∧ ∀ e ∈ G52.edgeSet, ∃ i, e ∈ (M i).edgeSet} 4 := by
  refine ⟨⟨four, four_cover⟩,?_⟩
  rintro k ⟨M,perfectM,covered⟩
  by_contra! less
  let N (j : Fin 3) : G52.Subgraph := if h : j.val < k then M ⟨j.val,h⟩ else ⊥
  apply BergeThreeCover.g52_no_three_matchings
  refine ⟨N,?_,?_⟩
  · intro j
    by_cases h : j.val < k
    · simpa only [N,dif_pos h] using (perfectM ⟨j.val,h⟩).1
    · simp only [N,dif_neg h]
      intro x hx
      exact False.elim hx
  · intro e he
    obtain ⟨i,hi⟩ := covered e he
    refine ⟨⟨i.val,by omega⟩,?_⟩
    simpa only [N,dif_pos i.isLt] using hi

end G52Covers
