import notes.Erdos559.SteinerParentGraph
import notes.Erdos559.SteinerBlueTree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Structure of the rooted truncation

The parent map on the retained vertices skips one level whenever the odd
vertex is not a child of the root. It again defines a tree, with at most
the original number of vertices. The degree bound comes from counting
children of the root and grandchildren of the other retained vertices.
-/

open SimpleGraph Finset
open scoped Classical

namespace SteinerTruncationTree
open SteinerBlueTreeLift SteinerBlueTruncation

variable {A : Type*} {T : SimpleGraph A} {r : A}
variable (d : SteinerTreeRoot.Data T r)

private theorem odd_ne_root {x : A} (xo : d.odd x=true) : x≠r := by
  rintro rfl
  simp [d.rootEven] at xo

private theorem parent_even {x : A} (xo : d.odd x=true) : d.odd (d.parent x)=false := by
  simp [d.alternates x (odd_ne_root d xo),xo]

private theorem classKept {x : A} (xo : d.odd x=true) :
    parentClass r d.parent x = r ∨ d.odd (parentClass r d.parent x)=true := by
  by_cases pr : d.parent x=r
  · exact Or.inl (by simp [parentClass,pr])
  · exact Or.inr (by simp [parentClass,pr,d.alternates (d.parent x) pr,parent_even d xo])

private noncomputable def predecessor (x : Kept r d.odd) : Kept r d.odd :=
  if xo : d.odd x.val=true then ⟨parentClass r d.parent x.val,classKept d xo⟩
    else ⟨r,Or.inl rfl⟩

private theorem reachRoot : predecessor d ⟨r,Or.inl rfl⟩ = ⟨r,Or.inl rfl⟩ := by
  simp [predecessor,d.rootEven]

private theorem decreaseKept (x : Kept r d.odd) (h : x ≠ ⟨r,Or.inl rfl⟩) :
    d.rank (predecessor d x).val < d.rank x.val := by
  have nr : x.val≠r := fun eq => h (Subtype.ext eq)
  have xo : d.odd x.val=true := x.property.resolve_left nr
  have drop := d.decreases x.val nr
  by_cases pr : d.parent x.val=r
  · rw [pr] at drop
    simpa [predecessor,xo,parentClass,pr] using drop
  · simpa [predecessor,xo,parentClass,pr] using
      (d.decreases (d.parent x.val) pr).trans drop

private theorem predecessor_matches {x y : Kept r d.odd} (ne : x≠y) :
    predecessor d x = y ↔ d.odd x.val=true ∧ parentClass r d.parent x.val=y.val := by
  by_cases xo : d.odd x.val=true
  · simp [predecessor,xo,Subtype.ext_iff]
  · have eq : x=⟨r,Or.inl rfl⟩ := Subtype.ext (x.property.resolve_right xo)
    have diff : (⟨r,Or.inl rfl⟩ : Kept r d.odd) ≠ y := by simpa only [eq] using ne
    simp [predecessor,xo,diff]

theorem isTree [Fintype A] : (truncation r d.parent d.odd).IsTree := by
  have same : truncation r d.parent d.odd = SteinerParentGraph.graph (predecessor d) := by
    ext x y
    change (x ≠ y ∧
      ((d.odd y.val=true ∧ parentClass r d.parent y.val=x.val) ∨
       (d.odd x.val=true ∧ parentClass r d.parent x.val=y.val))) ↔
      (x ≠ y ∧ (predecessor d x=y ∨ predecessor d y=x))
    by_cases ne : x≠y
    · rw [predecessor_matches d ne,predecessor_matches d ne.symm]
      tauto
    · simp [ne]
  rw [same]
  exact SteinerParentGraph.isTree (predecessor d) ⟨r,Or.inl rfl⟩
    (fun x => d.rank x.val) (reachRoot d) (decreaseKept d)

theorem order_le [Fintype A] : Fintype.card (Kept r d.odd) ≤ Fintype.card A :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- The truncation has maximum degree at most the square of a positive
degree bound on the original tree. -/
theorem degree_le [Fintype A] {D : ℕ} (hD : 0 < D) (degree : ∀ a, T.degree a ≤ D)
    (a : Kept r d.odd) : (truncation r d.parent d.odd).degree a ≤ D^2 := by
  let G := truncation r d.parent d.odd
  let child (i : A) := Finset.univ.filter fun x => x≠r ∧ d.parent x=i
  let grand (i : A) := (child i).biUnion child
  have inNeighbors (i : A) : child i ⊆ T.neighborFinset i := by
    intro x hx
    obtain ⟨nr, eq⟩ := (Finset.mem_filter.mp hx).2
    exact (T.mem_neighborFinset i x).mpr (eq ▸ d.edges x nr)
  have reduced (i : A) (ir : i≠r) : (child i).card ≤ D-1 := by
    have absent : d.parent i ∉ child i := by
      intro yes
      obtain ⟨nr,eq⟩ := (Finset.mem_filter.mp yes).2
      have down := d.decreases i ir
      have up := d.decreases (d.parent i) nr
      rw [eq] at up
      omega
    have p : d.parent i ∈ T.neighborFinset i := (T.mem_neighborFinset i _).mpr (d.edges i ir).symm
    have bound := (Finset.card_le_card (Finset.insert_subset p (inNeighbors i))).trans (degree i)
    rw [Finset.card_insert_of_notMem absent] at bound
    omega
  have via (S : Finset A) (fit : ∀ x∈G.neighborFinset a,x.val∈S) : G.degree a ≤ S.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact fit v hv
  change G.degree a ≤ D^2
  by_cases ar : a.val=r
  · have fit (x : Kept r d.odd) (hx : x∈G.neighborFinset a) : x.val ∈ child r := by
      have adj := (G.mem_neighborFinset a x).mp hx
      rcases adj.2 with ⟨xo,pa⟩ | ⟨ao,_⟩
      · have xr := odd_ne_root d xo
        have pr : d.parent x.val=r := by
          by_contra pn
          have oddParent : d.odd (d.parent (d.parent x.val))=true := by
            simp [d.alternates (d.parent x.val) pn,parent_even d xo]
          have gp : d.parent (d.parent x.val)=r := by simpa [parentClass,pn,ar] using pa
          rw [gp,d.rootEven] at oddParent
          contradiction
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,xr,pr⟩
      · simp [ar,d.rootEven] at ao
    have rootDegree := (Finset.card_le_card (inNeighbors r)).trans (degree r)
    exact (via _ fit).trans (rootDegree.trans (by
      have h := Nat.mul_le_mul_left D (show 1≤D from hD)
      simpa only [Nat.mul_one, pow_two] using h))
  · have fit (x : Kept r d.odd) (hx : x∈G.neighborFinset a) :
        x.val ∈ insert (parentClass r d.parent a.val) (grand a.val) := by
      have adj := (G.mem_neighborFinset a x).mp hx
      rcases adj.2 with ⟨xo,pa⟩ | ⟨_,pa⟩
      · have xr := odd_ne_root d xo
        have pr : d.parent x.val≠r := by
          intro pr
          exact ar (by simpa [parentClass,pr] using pa.symm)
        have gp : d.parent (d.parent x.val)=a.val := by simpa [parentClass,pr] using pa
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨d.parent x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pr,gp⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,xr,rfl⟩⟩)
      · rw [←pa]
        exact Finset.mem_insert_self _ _
    have grandchildren : (grand a.val).card ≤ (D-1)^2 := calc
      _ ≤ (child a.val).card*(D-1) := Finset.card_biUnion_le_card_mul _ _ _
        (fun i hi => reduced i (Finset.mem_filter.mp hi).2.1)
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (reduced _ ar)
    have plus := (via _ fit).trans (Finset.card_insert_le _ _)
    have square : (D-1)^2+1 ≤ D^2 := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
      simp only [Nat.succ_sub_one]
      nlinarith
    omega

end SteinerTruncationTree
