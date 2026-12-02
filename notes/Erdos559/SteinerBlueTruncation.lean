import notes.Erdos559.SteinerBlueTreeLift

/-!
# Blue copies from the truncated graph

The reduced graph marks two classes as blue when they contain a sufficiently
large blue biclique. A copy of the rooted truncation in this reduced graph
provides every biclique witness required by the blue tree lift.
-/

open SimpleGraph Finset
open scoped Classical

namespace SteinerBlueTruncation
open SteinerBlueTreeLift

variable {A I V : Type*}

abbrev Kept (r : A) (odd : A → Bool) := {a : A // a = r ∨ odd a = true}

noncomputable def truncation (r : A) (parent : A → A) (odd : A → Bool) :
    SimpleGraph (Kept r odd) where
  Adj a b := a ≠ b ∧ ((odd b.val = true ∧ parentClass r parent b.val = a.val) ∨
    (odd a.val = true ∧ parentClass r parent a.val = b.val))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def auxiliary (B : SimpleGraph V) (W : I → Finset V) (s : ℕ) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ L ⊆ W i, ∃ U ⊆ W j, s ≤ L.card ∧ s ≤ U.card ∧
    ∀ x∈L, ∀ y∈U, B.Adj x y
  symm := ⟨by
    rintro i j ⟨ne,L,li,U,uj,ls,us,edge⟩
    exact ⟨ne.symm,U,uj,L,li,us,ls,fun y hy x hx => (edge x hx y hy).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem parent_kept (r : A) (parent : A → A) (odd : A → Bool)
    (rootEven : odd r = false) (alternates : ∀ x ≠ r, odd (parent x) = !odd x)
    {a : A} (ao : odd a = true) : parentClass r parent a = r ∨
      odd (parentClass r parent a) = true := by
  by_cases pr : parent a=r
  · exact Or.inl (by simp [parentClass,pr])
  · have ar : a≠r := by rintro rfl; simp [rootEven] at ao
    have pe : odd (parent a) = false := by simp [alternates a ar,ao]
    exact Or.inr (by simp [parentClass,pr,alternates (parent a) pr,pe])

/-- Lift from the actual auxiliary graph whose edges assert blue bicliques.
A decreasing rank and alternating parity describe the rooted orientation
supplied by the tree. -/
theorem contains [Fintype A] (T : SimpleGraph A) (B : SimpleGraph V) (W : I → Finset V)
    (r : A) (parent : A → A) (odd : A → Bool) (rank : A → ℕ)
    (rootFixed : parent r = r) (rootEven : odd r = false)
    (alternates : ∀ x ≠ r, odd (parent x) = !odd x)
    (decreases : ∀ x ≠ r, rank (parent x) < rank x)
    (parentEdge : ∀ ⦃a b⦄, T.Adj a b → a = parent b ∨ b = parent a)
    (edges : ∀ x ≠ r, T.Adj (parent x) x)
    (apart : Pairwise (fun i j => Disjoint (W i) (W j)))
    (clique : ∀ i ⦃u v⦄, u∈W i → v∈W i → u ≠ v → B.Adj u v)
    (k D : ℕ) (hD : 0 < D) (degree : ∀ a, T.degree a ≤ D)
    (room : ∀ i, (D+D^2)*k ≤ (W i).card)
    (reduced : (truncation r parent odd).IsContained (auxiliary B W ((D+D^2)*k))) :
    (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained B := by
  obtain ⟨g⟩ := reduced
  let blocks (a : A) := if h : a=r ∨ odd a=true then W (g ⟨a,h⟩) else ∅
  have dblocks : Pairwise (fun i j => Disjoint (blocks i) (blocks j)) := by
    intro i j ne
    by_cases pi : i=r ∨ odd i=true <;> by_cases pj : j=r ∨ odd j=true
    · simp only [blocks,dif_pos pi,dif_pos pj]
      apply apart
      intro eq
      exact ne (congrArg Subtype.val (g.injective eq))
    · simp [blocks,pi,pj]
    · simp [blocks,pi,pj]
    · simp [blocks,pi,pj]
  have blockClique (i : A) ⦃u v⦄ (hu : u∈blocks i) (hv : v∈blocks i) (ne : u≠v) :
      B.Adj u v := by
    by_cases pi : i=r ∨ odd i=true
    · exact clique (g ⟨i,pi⟩) (by simpa only [blocks,dif_pos pi] using hu)
        (by simpa only [blocks,dif_pos pi] using hv) ne
    · simp [blocks,pi] at hu
  have witnesses (a : A) : ∃ L U : Finset V, odd a=true →
      L ⊆ blocks (parentClass r parent a) ∧ U ⊆ blocks a ∧
      (D+D^2)*k ≤ L.card ∧ (D+D^2)*k ≤ U.card ∧
      ∀ x∈L, ∀ y∈U, B.Adj x y := by
    by_cases ao : odd a=true
    · have ar : a≠r := by rintro rfl; simp [rootEven] at ao
      have nr : parentClass r parent a ≠ a := by
        by_cases pr : parent a=r
        · simpa [parentClass,pr] using ar.symm
        · have drop := (decreases (parent a) pr).trans (decreases a ar)
          intro eq
          have same : parent (parent a)=a := by simpa [parentClass,pr] using eq
          rw [same] at drop
          exact (lt_irrefl _ drop)
      have pk := parent_kept r parent odd rootEven alternates ao
      have ak : a=r ∨ odd a=true := Or.inr ao
      have arc : (truncation r parent odd).Adj ⟨parentClass r parent a,pk⟩ ⟨a,ak⟩ :=
        ⟨fun eq => nr (congrArg Subtype.val eq),Or.inl ⟨ao,rfl⟩⟩
      obtain ⟨_,L,li,U,uj,ls,us,adj⟩ := g.toHom.map_adj arc
      exact ⟨L,U,fun _ => ⟨by simpa only [blocks,dif_pos pk,SimpleGraph.Copy.coe_toHom] using li,
        by simpa only [blocks,dif_pos ak,SimpleGraph.Copy.coe_toHom] using uj,ls,us,adj⟩⟩
    · exact ⟨∅,∅,fun h => (ao h).elim⟩
  choose L U properties using witnesses
  exact SteinerBlueTreeLift.contains_of_degree T B r parent odd blocks L U rootFixed rootEven
    alternates parentEdge edges dblocks blockClique
    (fun a h => (properties a h).1) (fun a h => (properties a h).2.1)
    (fun a h => (properties a h).2.2.2.2) k D hD degree
    (by simpa only [blocks,dif_pos (Or.inl (rfl : r=r) : r=r ∨ odd r=true)]
      using room (g ⟨r,Or.inl rfl⟩)) (fun a h => ⟨(properties a h).2.2.1,(properties a h).2.2.2.1⟩)

end SteinerBlueTruncation
