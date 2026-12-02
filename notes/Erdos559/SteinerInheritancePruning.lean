import notes.Erdos559.SteinerInheritanceConditioning
import notes.Erdos559.SteinerRegularTrimming
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Removing the bad anchors of inherited pairs

A cover for each original cell pair gives one global discarded set.
Inducing on the vertices retained after trimming preserves candidate
densities and isolates every discarded vertex.
-/

open Finset SimpleGraph
open SteinerInheritanceSampling SteinerInheritancePairs SteinerInheritanceConditioning
open scoped Classical

namespace SteinerInheritancePruning

variable {V I : Type*}

def onActive (R : SimpleGraph V) (active : Finset V) : SimpleGraph V :=
  (R.induce (active : Set V)).spanningCoe

theorem onActive_le (R : SimpleGraph V) (active : Finset V) : onActive R active ≤ R :=
  R.spanningCoe_induce_le (active : Set V)

@[simp] theorem onActive_adj {R : SimpleGraph V} {active : Finset V} {u v : V} :
    (onActive R active).Adj u v ↔ u ∈ active ∧ v ∈ active ∧ R.Adj u v := by
  unfold onActive
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    exact ⟨x.property,y.property,h⟩
  · rintro ⟨ha,hb,h⟩
    exact ⟨⟨u,ha⟩,⟨v,hb⟩,h,rfl,rfl⟩

/-- Restricting to the active graph preserves links whose endpoints
were both retained. -/
theorem links_onActive (R : SimpleGraph V) (active Y : Finset V) {u : V}
    (keepU : u ∈ active) (keepY : Y ⊆ active) :
    SteinerRegularTrimming.links (onActive R active) u Y =
      SteinerRegularTrimming.links R u Y := by
  ext v
  simp only [SteinerRegularTrimming.links,Finset.mem_filter,onActive_adj]
  exact ⟨fun h => ⟨h.1,h.2.2.2⟩,fun h => ⟨h.1,keepU,keepY h.1,h.2⟩⟩

private theorem density_congr_on (G H : SimpleGraph V) (X Y : Finset V)
    (same : ∀ u ∈ X, ∀ v ∈ Y, G.Adj u v ↔ H.Adj u v) :
    SparsePairs.density G X Y = SparsePairs.density H X Y := by
  have edges : G.interedges X Y = H.interedges X Y := by
    ext a
    obtain ⟨u,v⟩ := a
    rw [G.mk_mem_interedges_iff,H.mk_mem_interedges_iff]
    exact and_congr_right fun hu => and_congr_right fun hv => same u hu v hv
  rw [SteinerSubcutTransfer.density_inst G
    (fun x y => Classical.propDecidable (G.Adj x y)) X Y,
    SteinerSubcutTransfer.density_inst H
    (fun x y => Classical.propDecidable (H.Adj x y)) X Y, edges]

theorem quality_congr_on (G H : SimpleGraph V) (X Y : Finset V) (ε p d : ℝ)
    (same : ∀ u ∈ X, ∀ v ∈ Y, G.Adj u v ↔ H.Adj u v) :
    (SparsePairs.Regular G ε p X Y ∧ d ≤ SparsePairs.density G X Y) ↔
      (SparsePairs.Regular H ε p X Y ∧ d ≤ SparsePairs.density H X Y) := by
  have whole := density_congr_on G H X Y same
  have transfer (U W : Finset V) (uX : U ⊆ X) (wY : W ⊆ Y) :
      SparsePairs.density G U W = SparsePairs.density H U W :=
    density_congr_on G H U W (fun u hu v hv => same u (uX hu) v (wY hv))
  constructor
  · rintro ⟨⟨apart,reg⟩,dense⟩
    refine ⟨⟨apart,?_⟩,whole ▸ dense⟩
    intro U uX W wY sizeU sizeW
    rw [← whole, ← transfer U W uX wY]
    exact reg U uX W wY sizeU sizeW
  · rintro ⟨⟨apart,reg⟩,dense⟩
    refine ⟨⟨apart,?_⟩,whole.symm ▸ dense⟩
    intro U uX W wY sizeU sizeW
    rw [whole, transfer U W uX wY]
    exact reg U uX W wY sizeU sizeW

theorem quality_onActive (R : SimpleGraph V) (active X Y : Finset V) (ε p d : ℝ)
    (xActive : X ⊆ active) (yActive : Y ⊆ active) :
    (SparsePairs.Regular (onActive R active) ε p X Y ∧
        d ≤ SparsePairs.density (onActive R active) X Y) ↔
      (SparsePairs.Regular R ε p X Y ∧ d ≤ SparsePairs.density R X Y) :=
  quality_congr_on _ _ _ _ _ _ _ (fun u hu v hv => by
    simp [xActive hu,yActive hv])

theorem quality_onCut [Fintype V] (R : SimpleGraph V) (U W X Y : Finset V) (ε p d : ℝ)
    (xU : X ⊆ U) (yW : Y ⊆ W) :
    let F := R.edgeFinset ∩ cut U W
    (SparsePairs.Regular (fromEdgeSet (F : Set (Sym2 V))) ε p X Y ∧
        d ≤ SparsePairs.density (fromEdgeSet (F : Set (Sym2 V))) X Y) ↔
      (SparsePairs.Regular R ε p X Y ∧ d ≤ SparsePairs.density R X Y) := by
  dsimp only
  apply quality_congr_on
  intro u hu v hv
  have memCut : s(u,v) ∈ cut U W :=
    Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr ⟨xU hu,yW hv⟩,rfl⟩
  rw [fromEdgeSet_adj]
  change ((s(u,v) ∈ R.edgeFinset ∩ cut U W) ∧ u ≠ v) ↔ R.Adj u v
  constructor
  · intro h
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_inter.mp h.1).1
  · intro h
    exact ⟨Finset.mem_inter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr h,memCut⟩,h.ne⟩

/-- Failure of the large-cover event gives a small vertex cover of all
bad pairs of exterior anchors. -/
theorem cover_exists [Fintype V] (U W : Finset V) (bad : Finset (Finset V × Finset V))
    (m : ℕ) (D : Finset (Sym2 V)) (small : ¬ largeCover U W bad m D) :
    ∃ C ⊆ exterior U W, C.card ≤ 2*m ∧
      ∀ a ∈ allPairs U W, realizes bad a D →
        ¬ Disjoint (anchors Prod.fst Prod.snd a) C := by
  by_contra absent
  apply small
  intro C sub cap
  by_contra! no
  exact absent ⟨C,sub,cap,no⟩

/-- Taking the union over all ordered cell pairs removes every bad
anchor pair while using at most the sum of the individual budgets. -/
theorem covers_union [Fintype V] [Fintype I] (cells : I → Finset V)
    (bad : I → I → Finset (Finset V × Finset V)) (m : ℕ) (D : Finset (Sym2 V))
    (small : ∀ i j, i ≠ j →
      ¬ largeCover (cells i) (cells j) (bad i j) m (D \ cut (cells i) (cells j))) :
    ∃ C : Finset V, C.card ≤ (Fintype.card I)^2*(2*m) ∧
      ∀ i j, i ≠ j → ∀ a ∈ allPairs (cells i) (cells j),
        realizes (bad i j) a (D \ cut (cells i) (cells j)) →
        ¬ Disjoint (anchors Prod.fst Prod.snd a) C := by
  have localCover (ij : I × I) : ∃ C : Finset V, C.card ≤ 2*m ∧
      (ij.1 ≠ ij.2 → ∀ a ∈ allPairs (cells ij.1) (cells ij.2),
        realizes (bad ij.1 ij.2) a (D \ cut (cells ij.1) (cells ij.2)) →
        ¬ Disjoint (anchors Prod.fst Prod.snd a) C) := by
    by_cases different : ij.1 ≠ ij.2
    · obtain ⟨C,_,cap,cover⟩ := cover_exists _ _ _ _ _ (small _ _ different)
      exact ⟨C,cap,fun _ => cover⟩
    · exact ⟨∅,by simp,fun ne => (different ne).elim⟩
  choose picked cap cover using localCover
  let C := (Finset.univ : Finset (I × I)).biUnion picked
  refine ⟨C,?_,?_⟩
  · calc
      _ ≤ (Finset.univ : Finset (I × I)).card*(2*m) :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun ij _ => cap ij)
      _ = _ := by simp [pow_two]
  · intro i j ne a outside realizes apart
    have localSubset : picked (i,j) ⊆ C :=
      Finset.subset_biUnion_of_mem picked (Finset.mem_univ _)
    exact cover (i,j) ne a outside realizes (apart.mono_right localSubset)

/-- The retained part of each original cell can be prescribed
independently, as long as it avoids the common discarded set. -/
theorem active_of_trimmed [Fintype V] [Fintype I] (cells trimmed : I → Finset V) (C : Finset V)
    (apart : Pairwise fun i j => Disjoint (cells i) (cells j))
    (retain : ∀ i, trimmed i ⊆ cells i) (survive : ∀ i, Disjoint (trimmed i) C) :
    ∃ active : Finset V, Disjoint active C ∧
      (∀ i, trimmed i = cells i ∩ active) ∧
      (∀ v, (∀ i, v ∉ cells i) → v ∉ C → v ∈ active) := by
  let removed := (Finset.univ : Finset I).biUnion fun i => cells i \ trimmed i
  let active := Finset.univ \ (C ∪ removed)
  refine ⟨active,?_ ,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun v ha hc =>
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_union.mpr (Or.inl hc))
  · intro i
    ext v
    rw [Finset.mem_inter]
    constructor
    · intro vt
      refine ⟨retain i vt,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩⟩
      intro discarded
      rcases Finset.mem_union.mp discarded with vc | vr
      · exact Finset.disjoint_left.mp (survive i) vt vc
      · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp vr
        obtain ⟨vj,no⟩ := Finset.mem_sdiff.mp hj
        by_cases eq : i = j
        · exact no (eq ▸ vt)
        · exact Finset.disjoint_left.mp (apart eq) (retain i vt) vj
    · rintro ⟨vc,va⟩
      by_contra vt
      apply (Finset.mem_sdiff.mp va).2
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨vc,vt⟩⟩))
  · intro v outside no
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hv
    rcases Finset.mem_union.mp hv with h | h
    · exact no h
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
      exact outside i (Finset.mem_sdiff.mp hi).1

private theorem exterior_pair [Fintype V] {U W : Finset V} {x y : V}
    (xU : x ∉ U) (xW : x ∉ W) (yU : y ∉ U) (yW : y ∉ W) :
    (x,y) ∈ allPairs U W := by
  apply Finset.mem_product.mpr
  exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_union.mp h).elim xU xW⟩,
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_union.mp h).elim yU yW⟩⟩

/-- A bad sample pair linked to exterior anchors realizes their witness
using only edges outside the exposed base cut. -/
theorem realizes_of_adjacency [Fintype V] (R : SimpleGraph V) (D : Finset (Sym2 V))
    (host : R ≤ fromEdgeSet (D : Set (Sym2 V))) {U W X Y : Finset V} {x y : V}
    {bad : Finset (Finset V × Finset V)}
    (outside : (x,y) ∈ allPairs U W) (xU : X ⊆ U) (yW : Y ⊆ W)
    (listed : (X,Y) ∈ bad)
    (left : ∀ u ∈ X, R.Adj u x) (right : ∀ v ∈ Y, R.Adj v y) :
    realizes bad (x,y) (D \ cut U W) := by
  refine ⟨(X,Y),listed,?_⟩
  intro e he
  have ext := exposure_outside_cut outside
    (requirements_subset Prod.fst Prod.snd (x,y) (X,Y) xU yW he)
  refine Finset.mem_sdiff.mpr ⟨?_,(Finset.mem_sdiff.mp ext).2⟩
  rcases Finset.mem_union.mp he with le | ri
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp le
    exact (host (left u hu).symm).1
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ri
    exact (host (right v hv).symm).1

/-- After taking all covers and inducing on the active vertices, every
eligible anchored candidate pair inherits regularity and density.
A positive candidate size forces the anchors to be active. -/
theorem inherit_after_covers [Fintype V] [Fintype I] (R : SimpleGraph V) (D : Finset (Sym2 V))
    (host : R ≤ fromEdgeSet (D : Set (Sym2 V))) (cells : I → Finset V)
    (apart : Pairwise fun i j => Disjoint (cells i) (cells j))
    (bad : I → I → Finset (Finset V × Finset V)) (m want : ℕ) (wantPos : 0 < want)
    (ε p d : ℝ)
    (detect : ∀ i j, i ≠ j → ∀ X ⊆ cells i, ∀ Y ⊆ cells j,
      X.card = want → Y.card = want →
      ¬ (SparsePairs.Regular R ε p X Y ∧ d ≤ SparsePairs.density R X Y) →
      (X,Y) ∈ bad i j)
    (small : ∀ i j, i ≠ j →
      ¬ largeCover (cells i) (cells j) (bad i j) m (D \ cut (cells i) (cells j))) :
    ∃ C : Finset V, C.card ≤ (Fintype.card I)^2*(2*m) ∧
      ∀ trimmed : I → Finset V,
        (∀ i, trimmed i ⊆ cells i) → (∀ i, Disjoint (trimmed i) C) →
      ∃ active : Finset V, Disjoint active C ∧
        (∀ i, trimmed i = cells i ∩ active) ∧
        (∀ v, (∀ i, v ∉ cells i) → v ∉ C → v ∈ active) ∧
        ∀ i j, i ≠ j → ∀ X ⊆ trimmed i, ∀ Y ⊆ trimmed j,
          X.card = want → Y.card = want → ∀ x y : V,
          x ∉ trimmed i → x ∉ trimmed j → y ∉ trimmed i → y ∉ trimmed j →
          (∀ u ∈ X, (onActive R active).Adj u x) →
          (∀ v ∈ Y, (onActive R active).Adj v y) →
          SparsePairs.Regular (onActive R active) ε p X Y ∧
            d ≤ SparsePairs.density (onActive R active) X Y := by
  obtain ⟨C,cap,cover⟩ := covers_union cells bad m D small
  refine ⟨C,cap,?_⟩
  intro trimmed retained survive
  obtain ⟨active,activeC,trim,kept⟩ := active_of_trimmed cells trimmed C apart retained survive
  refine ⟨active,activeC,trim,kept,?_⟩
  intro i j diff X xtrim Y ytrim xsize ysize x y xTi xTj yTi yTj left right
  have xActive : X ⊆ active := by
    intro u hu
    exact (Finset.mem_inter.mp (trim i ▸ xtrim hu)).2
  have yActive : Y ⊆ active := by
    intro v hv
    exact (Finset.mem_inter.mp (trim j ▸ ytrim hv)).2
  apply (quality_onActive R active X Y ε p d xActive yActive).mpr
  by_contra fail
  have xCells : X ⊆ cells i := xtrim.trans (retained i)
  have yCells : Y ⊆ cells j := ytrim.trans (retained j)
  have xn : X.Nonempty := Finset.card_pos.mp (xsize.symm ▸ wantPos)
  have yn : Y.Nonempty := Finset.card_pos.mp (ysize.symm ▸ wantPos)
  obtain ⟨u,hu⟩ := xn
  obtain ⟨v,hv⟩ := yn
  have ax : x ∈ active := (onActive_adj.mp (left u hu)).2.1
  have ay : y ∈ active := (onActive_adj.mp (right v hv)).2.1
  have exterior_of_active (w : V) (aw : w ∈ active) (k : I) (outside : w ∉ trimmed k) :
      w ∉ cells k := fun inside => outside ((trim k).symm ▸ Finset.mem_inter.mpr ⟨inside,aw⟩)
  have exterior := exterior_pair (exterior_of_active x ax i xTi) (exterior_of_active x ax j xTj)
    (exterior_of_active y ay i yTi) (exterior_of_active y ay j yTj)
  have realized := realizes_of_adjacency R D host exterior xCells yCells
    (detect i j diff X xCells Y yCells xsize ysize fail)
    (fun w hw => onActive_le R active (left w hw))
    (fun w hw => onActive_le R active (right w hw))
  apply cover i j diff (x,y) exterior realized
  apply Finset.disjoint_left.mpr
  intro w hw hc
  apply Finset.disjoint_left.mp activeC _ hc
  rcases Finset.mem_insert.mp hw with hx | hy
  · exact hx.symm ▸ ax
  · exact (Finset.mem_singleton.mp hy).symm ▸ ay

end SteinerInheritancePruning

