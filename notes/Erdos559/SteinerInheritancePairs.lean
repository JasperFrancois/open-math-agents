import notes.Erdos559.SteinerInheritanceWitnesses
import notes.Erdos559.SteinerCommonNeighborhoods

/-!
# Bad neighborhoods from disjoint anchor pairs

After a bipartite cut is exposed, bad pairs of subsets are fixed data.
A family of disjoint outside anchor pairs uses disjoint edge exposures,
including when the left and right anchor of one pair coincide.
-/

open Finset SimpleGraph FiniteBernoulli
open SteinerCommonNeighborhoods SteinerInheritanceWitnesses
open scoped BigOperators Classical

namespace SteinerInheritancePairs

variable {V I : Type*}

theorem separated_stars (x y : V) (U W : Finset V)
    (out : x ∉ W) (same : x = y → Disjoint U W) :
    Disjoint (star x U) (star y W) := by
  apply Finset.disjoint_left.mpr
  intro e h h'
  obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp h
  obtain ⟨w,hw,eq'⟩ := Finset.mem_image.mp h'
  rcases Sym2.eq_iff.mp (eq.trans eq'.symm) with direct | swap
  · exact Finset.disjoint_left.mp (same direct.1) hu (direct.2.symm ▸ hw)
  · exact out (swap.1.symm ▸ hw)

noncomputable def anchors (s t : I → V) (i : I) : Finset V := {s i,t i}

noncomputable def exposure (s t : I → V) (U W : Finset V) (i : I) : Finset (Sym2 V) :=
  star (s i) U ∪ star (t i) W

theorem mem_exposure (s t : I → V) (U W : Finset V) {i : I} {e : Sym2 V}
    (h : e ∈ exposure s t U W i) :
    ∃ a ∈ anchors s t i, ∃ x ∈ U ∪ W, s(a,x) = e := by
  rcases Finset.mem_union.mp h with left | right
  · obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp left
    exact ⟨s i,Finset.mem_insert_self _ _,x,Finset.mem_union.mpr (Or.inl hx),eq⟩
  · obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp right
    exact ⟨t i,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),x,Finset.mem_union.mpr (Or.inr hx),eq⟩

theorem exposure_disjoint (J : Finset I) (s t : I → V) (U W : Finset V)
    (pairwise : (J : Set I).PairwiseDisjoint (anchors s t))
    (outside : ∀ i ∈ J, Disjoint (anchors s t i) (U ∪ W)) :
    (J : Set I).PairwiseDisjoint (exposure s t U W) := by
  intro i hi j hj ne
  apply Finset.disjoint_left.mpr
  intro e ei ej
  obtain ⟨a,ha,x,hx,eq⟩ := mem_exposure s t U W ei
  obtain ⟨b,hb,y,hy,eq'⟩ := mem_exposure s t U W ej
  rcases Sym2.eq_iff.mp (eq.trans eq'.symm) with direct | swap
  · exact Finset.disjoint_left.mp (pairwise hi hj ne) ha (direct.1.symm ▸ hb)
  · exact Finset.disjoint_left.mp (outside i hi) ha (swap.1.symm ▸ hy)

theorem exposure_supported [Fintype V] (J : Finset I) (s t : I → V) (U W : Finset V)
    (outside : ∀ i ∈ J, Disjoint (anchors s t i) (U ∪ W)) :
    J.biUnion (exposure s t U W) ⊆ (⊤ : SimpleGraph V).edgeFinset := by
  intro e he
  obtain ⟨i,hi,inside⟩ := Finset.mem_biUnion.mp he
  obtain ⟨a,ha,x,hx,rfl⟩ := mem_exposure s t U W inside
  apply SimpleGraph.mem_edgeFinset.mpr
  change a ≠ x
  exact fun eq => Finset.disjoint_left.mp (outside i hi) ha (eq.symm ▸ hx)

noncomputable def requirements (s t : I → V) (i : I) (X : Finset V × Finset V) : Finset (Sym2 V) :=
  star (s i) X.1 ∪ star (t i) X.2

theorem requirements_subset (s t : I → V) (i : I) (X : Finset V × Finset V)
    {U W : Finset V} (left : X.1 ⊆ U) (right : X.2 ⊆ W) :
    requirements s t i X ⊆ exposure s t U W i := by
  apply Finset.union_subset_union
  · exact Finset.image_mono _ left
  · exact Finset.image_mono _ right

theorem requirements_card (s t : I → V) (i : I) (X : Finset V × Finset V)
    (disj : Disjoint X.1 X.2) (out : s i ∉ X.2) :
    (requirements s t i X).card = X.1.card + X.2.card := by
  unfold requirements
  rw [Finset.card_union_of_disjoint (separated_stars _ _ _ _ out (fun _ => disj)),star_card,star_card]

/-- Probability of the prescribed number of disjoint outside anchor
pairs simultaneously realizing some bad pair of subset witnesses. -/
theorem witness_probability (E : Finset (Sym2 V)) (J : Finset I) (s t : I → V)
    (U W : Finset V) (disj : Disjoint U W)
    (pairwise : (J : Set I).PairwiseDisjoint (anchors s t))
    (outside : ∀ i ∈ J, Disjoint (anchors s t i) (U ∪ W))
    (supported : J.biUnion (exposure s t U W) ⊆ E)
    (bad : Finset (Finset V × Finset V)) (k l : ℕ)
    (size : ∀ X ∈ bad, X.1 ⊆ U ∧ X.2 ⊆ W ∧ X.1.card = k ∧ X.2.card = l)
    {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    eventMass E p (fun D => ∀ i ∈ J, ∃ X ∈ bad, requirements s t i X ⊆ D) ≤
      (((bad.card : ℝ)*p^(k+l))^J.card) := by
  have requiredInside (i : I) (_ : i ∈ J) (X : Finset V × Finset V) (hx : X ∈ bad) :
      requirements s t i X ⊆ exposure s t U W i :=
    requirements_subset s t i X (size X hx).1 (size X hx).2.1
  have requiredSize (i : I) (hi : i ∈ J) (X : Finset V × Finset V) (hx : X ∈ bad) :
      (requirements s t i X).card = k+l := by
    obtain ⟨xU,xW,xk,xl⟩ := size X hx
    have out : s i ∉ X.2 := fun hit => Finset.disjoint_left.mp (outside i hi)
      (Finset.mem_insert_self _ _) (Finset.mem_union.mpr (Or.inr (xW hit)))
    rw [requirements_card s t i X (disj.mono xU xW) out,xk,xl]
  have bound := witness_product E J (exposure s t U W) supported
    (exposure_disjoint J s t U W pairwise outside) (fun _ => bad) (requirements s t)
    (fun _ => k+l) requiredInside requiredSize p0 p1
  simpa only [Finset.prod_const] using bound

end SteinerInheritancePairs
