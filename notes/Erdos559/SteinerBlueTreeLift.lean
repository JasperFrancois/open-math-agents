import notes.Erdos559.SteinerBlueSlots

/-!
# Lifting a blue truncation through its biclique witnesses

A rooted tree has an even root. Each non-root even vertex uses the clique
class of its odd parent. Each odd vertex uses the root class if it is a
child of the root, and otherwise uses its odd grandparent's class. As a
result, only edges from odd parents to their even children run between
classes. A single blue biclique supports all these edges for one parent.

This formalizes the allocation and adjacency step in Lemma A.5 of
Draganić–Petrova, https://arxiv.org/abs/2207.05048, and Lemma 3.2 of
Kamčev–Liebenau–Wood–Yepremyan, https://arxiv.org/abs/1906.09185.
-/

open SimpleGraph Finset
open scoped Classical

namespace SteinerBlueTreeLift
variable {A V : Type*}

noncomputable def parentClass (r : A) (parent : A → A) (x : A) : A :=
  if parent x = r then r else parent (parent x)

noncomputable def home (r : A) (parent : A → A) (odd : A → Bool) (x : A) : A :=
  if x = r then r else if odd x = true then parentClass r parent x else parent x

private noncomputable def available (r : A) (parent : A → A) (odd : A → Bool)
    (W left right : A → Finset V) (x : A) : Finset V :=
  if x = r then W r else if odd x = true then left x else right (parent x)

private theorem parent_is_odd {r : A} {parent : A → A} {odd : A → Bool}
    (alternates : ∀ x ≠ r, odd (parent x) = !odd x)
    {x : A} (nonroot : x ≠ r) (even : odd x ≠ true) :
    odd (parent x) = true := by
  have zero : odd x=false := by cases h : odd x <;> simp_all
  simp [alternates x nonroot,zero]

private theorem oriented {A V : Type*} (B : SimpleGraph V)
    (r : A) (parent : A → A) (odd : A → Bool) (W left right : A → Finset V)
    (rootFixed : parent r = r) (rootEven : odd r = false)
    (alternates : ∀ x ≠ r, odd (parent x) = !odd x)
    (complete : ∀ a, odd a = true → ∀ u∈left a, ∀ v∈right a, B.Adj u v)
    {a b : A} (different : a ≠ b) (eq : a = parent b)
    (crossing : home r parent odd a ≠ home r parent odd b)
    {u v : V} (hu : u∈available r parent odd W left right a)
    (hv : v∈available r parent odd W left right b) : B.Adj u v := by
  have br : b ≠ r := by
    rintro rfl
    exact different (eq.trans rootFixed)
  have parity := alternates b br
  rw [←eq] at parity
  by_cases ar : a = r
  · subst a
    have bo : odd b = true := by cases h : odd b <;> simp_all
    exact (crossing (by simp [home,parentClass,br,bo,ar])).elim
  · by_cases ao : odd a = true
    · have be : odd b ≠ true := by cases h : odd b <;> simp_all
      have ula : u∈left a := by simpa [available,ar,ao] using hu
      have vra : v∈right a := by simpa [available,br,be,←eq] using hv
      exact complete a ao u ula v vra
    · have bo : odd b = true := by cases h : odd b <;> simp_all
      exact (crossing (by simp [home,parentClass,ar,br,ao,bo,←eq])).elim

/-- The root class receives the root and its children. Each other class
receives at most its children and grandchildren. -/
theorem degree_occupancy [Fintype A] (T : SimpleGraph A)
    (r : A) (parent : A → A) (odd : A → Bool)
    (rootEven : odd r = false) (alternates : ∀ x ≠ r, odd (parent x) = !odd x)
    (edges : ∀ x ≠ r, T.Adj (parent x) x)
    (D : ℕ) (hD : 0 < D) (degree : ∀ a, T.degree a ≤ D) (i : A) :
    (Finset.univ.filter fun x => home r parent odd x = i).card ≤ D+D^2 := by
  let child (i : A) := Finset.univ.filter fun x => x≠r ∧ parent x=i
  let grand (i : A) := (child i).biUnion child
  have childSize (i : A) : (child i).card ≤ D := by
    refine (Finset.card_le_card (show child i ⊆ T.neighborFinset i from ?_)).trans (degree i)
    intro x hx
    obtain ⟨nr, eq⟩ := (Finset.mem_filter.mp hx).2
    exact (T.mem_neighborFinset i x).mpr (eq ▸ edges x nr)
  by_cases ir : i=r
  · subst i
    have rootSub : (Finset.univ.filter fun x => home r parent odd x=r) ⊆ insert r (child r) := by
      intro x hx
      by_cases xr : x=r
      · simp [xr]
      · have assigned := (Finset.mem_filter.mp hx).2
        by_cases pr : parent x=r
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,xr,pr⟩)
        · by_cases xo : odd x=true
          · have gp : parent (parent x)=r := by simpa [home,parentClass,xr,pr,xo] using assigned
            have pe : odd (parent x) ≠ true := by simp [alternates x xr,xo]
            have := parent_is_odd alternates pr pe
            simp [gp,rootEven] at this
          · have eq : parent x=r := by simpa [home,xr,xo] using assigned
            exact (pr eq).elim
    have hcard := (Finset.card_le_card rootSub).trans (Finset.card_insert_le _ _)
    have one : 1 ≤ D^2 := by
      have : 0 < D^2 := by positivity
      omega
    have children := childSize r
    omega
  · have sub : (Finset.univ.filter fun x => home r parent odd x=i) ⊆ child i ∪ grand i := by
      intro x hx
      have assigned := (Finset.mem_filter.mp hx).2
      have xr : x≠r := by
        rintro rfl
        exact ir (by simpa [home] using assigned.symm)
      by_cases xo : odd x=true
      · have pr : parent x≠r := by
          intro h
          exact ir (by simpa [home,parentClass,xr,xo,h] using assigned.symm)
        have gp : parent (parent x)=i := by simpa [home,parentClass,xr,xo,pr] using assigned
        apply Finset.mem_union.mpr
        exact Or.inr (Finset.mem_biUnion.mpr
          ⟨parent x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pr,gp⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,xr,rfl⟩⟩)
      · have eq : parent x=i := by simpa [home,xr,xo] using assigned
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,xr,eq⟩))
    have second : (grand i).card ≤ D^2 := calc
      _ ≤ (child i).card*D := Finset.card_biUnion_le_card_mul _ _ _ (by intro j _; exact childSize j)
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (childSize i)
    exact (Finset.card_le_card sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (childSize i) second))

/-- The excluded vertices are represented by their parents, and each
truncation edge carries a blue biclique. 'occupancy' is the quantitative
bound on how many original vertices each clique class must accommodate. -/
theorem contains [Fintype A] (T : SimpleGraph A) (B : SimpleGraph V)
    (r : A) (parent : A → A) (odd : A → Bool) (W left right : A → Finset V)
    (rootFixed : parent r = r) (rootEven : odd r = false)
    (alternates : ∀ x ≠ r, odd (parent x) = !odd x)
    (parentEdge : ∀ ⦃a b⦄, T.Adj a b → a = parent b ∨ b = parent a)
    (apart : Pairwise (fun i j => Disjoint (W i) (W j)))
    (clique : ∀ i ⦃u v⦄, u∈W i → v∈W i → u ≠ v → B.Adj u v)
    (leftIn : ∀ a, odd a = true → left a ⊆ W (parentClass r parent a))
    (rightIn : ∀ a, odd a = true → right a ⊆ W a)
    (complete : ∀ a, odd a = true → ∀ u∈left a, ∀ v∈right a, B.Adj u v)
    (k C : ℕ) (occupancy : ∀ i, (Finset.univ.filter fun x => home r parent odd x = i).card ≤ C)
    (rootRoom : C*k ≤ (W r).card)
    (room : ∀ a, odd a=true → C*k ≤ (left a).card ∧ C*k ≤ (right a).card) :
    (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained B := by
  let loc := home r parent odd
  let allowed := available r parent odd W left right
  have inside (a) : allowed a ⊆ W (loc a) := by
    by_cases ar : a=r
    · simp [allowed,loc,available,home,ar]
    · by_cases ao : odd a=true
      · simpa [allowed,loc,available,home,ar,ao] using leftIn a ao
      · simpa [allowed,loc,available,home,ar,ao] using rightIn (parent a) (parent_is_odd alternates ar ao)
  have wide (a) : C*k ≤ (allowed a).card := by
    by_cases ar : a=r
    · simpa [allowed,available,ar] using rootRoom
    · by_cases ao : odd a=true
      · simpa [allowed,available,ar,ao] using (room a ao).1
      · simpa [allowed,available,ar,ao] using (room (parent a) (parent_is_odd alternates ar ao)).2
  apply SteinerBlueSlots.contains T B k loc W allowed apart inside
    (fun a => (Nat.mul_le_mul_right k (occupancy (loc a))).trans (wide a)) clique
  intro a b edge cross u hu v hv
  rcases parentEdge edge with forward | backward
  · exact oriented B r parent odd W left right rootFixed rootEven alternates complete
      edge.ne forward cross hu hv
  · exact (oriented B r parent odd W left right rootFixed rootEven alternates complete
      edge.ne.symm backward cross.symm hv hu).symm

/-- The blue lift with the explicit constant from the rooted-tree argument. -/
theorem contains_of_degree [Fintype A] (T : SimpleGraph A) (B : SimpleGraph V)
    (r : A) (parent : A → A) (odd : A → Bool) (W left right : A → Finset V)
    (rootFixed : parent r = r) (rootEven : odd r = false)
    (alternates : ∀ x ≠ r, odd (parent x) = !odd x)
    (parentEdge : ∀ ⦃a b⦄, T.Adj a b → a = parent b ∨ b = parent a)
    (edges : ∀ x ≠ r, T.Adj (parent x) x)
    (apart : Pairwise (fun i j => Disjoint (W i) (W j)))
    (clique : ∀ i ⦃u v⦄, u∈W i → v∈W i → u ≠ v → B.Adj u v)
    (leftIn : ∀ a, odd a = true → left a ⊆ W (parentClass r parent a))
    (rightIn : ∀ a, odd a = true → right a ⊆ W a)
    (complete : ∀ a, odd a = true → ∀ u∈left a, ∀ v∈right a, B.Adj u v)
    (k D : ℕ) (hD : 0 < D) (degree : ∀ a, T.degree a ≤ D)
    (rootRoom : (D+D^2)*k ≤ (W r).card)
    (room : ∀ a, odd a=true → (D+D^2)*k ≤ (left a).card ∧ (D+D^2)*k ≤ (right a).card) :
    (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained B :=
  contains T B r parent odd W left right rootFixed rootEven alternates parentEdge
    apart clique leftIn rightIn complete k (D+D^2)
    (degree_occupancy T r parent odd rootEven alternates edges D hD degree) rootRoom room

end SteinerBlueTreeLift
