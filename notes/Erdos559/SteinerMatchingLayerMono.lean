import notes.Erdos559.SteinerActualCliqueLayer

/-!
# Transporting a matching layer to its original vertices

A family of disjoint equal-size blocks can be identified with the
index-by-slot representation of a clique layer. For an arbitrary
ambient test set its surviving slots count exactly the covered vertices.
This transports the monochromatic embedding to the ambient two-colouring.
-/

open SimpleGraph Finset
open scoped Classical

namespace SteinerMatchingLayerMono

variable {I V : Type*}

private noncomputable def slotsEquiv {C : ℕ} (W : I → Finset V)
    (size : ∀ i, (W i).card=C) (i : I) : Fin C ≃ ↥(W i) :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe (W i)).trans (size i))).symm

noncomputable def vertexMap {C : ℕ} (W : I → Finset V)
    (disj : Pairwise fun i j => Disjoint (W i) (W j))
    (size : ∀ i, (W i).card=C) : (I × Fin C) ↪ V where
  toFun p := (slotsEquiv W size p.1 p.2).val
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    change (slotsEquiv W size i a).val = (slotsEquiv W size j b).val at eq
    have ij : i=j := by
      by_contra ne
      exact Finset.disjoint_left.mp (disj ne) (slotsEquiv W size i a).property
        (eq ▸ (slotsEquiv W size j b).property)
    subst j
    exact Prod.ext rfl ((slotsEquiv W size i).injective (Subtype.ext eq))

theorem vertex_mem {C : ℕ} (W : I → Finset V)
    (disj : Pairwise fun i j => Disjoint (W i) (W j))
    (size : ∀ i, (W i).card=C) (p : I × Fin C) :
    vertexMap W disj size p ∈ W p.1 := (slotsEquiv W size p.1 p.2).property

noncomputable def restrictedSlots [Fintype I] [DecidableEq V] {C : ℕ} (W : I → Finset V)
    (disj : Pairwise fun i j => Disjoint (W i) (W j))
    (size : ∀ i, (W i).card=C) (S : Finset V) : Finset (I × Fin C) :=
  Finset.univ.filter fun p => vertexMap W disj size p ∈ S

theorem slot_count [Fintype I] [DecidableEq V] {C : ℕ} (W : I → Finset V)
    (disj : Pairwise fun i j => Disjoint (W i) (W j))
    (size : ∀ i, (W i).card=C) (S : Finset V) :
    (restrictedSlots W disj size S).card = (S ∩ Finset.univ.biUnion W).card := by
  let f := vertexMap W disj size
  have eq : (restrictedSlots W disj size S).image f = S ∩ Finset.univ.biUnion W := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp).2,
        Finset.mem_biUnion.mpr ⟨p.1,Finset.mem_univ _,vertex_mem W disj size p⟩⟩
    · intro hx
      obtain ⟨sx,hx⟩ := Finset.mem_inter.mp hx
      obtain ⟨i,_,xi⟩ := Finset.mem_biUnion.mp hx
      let p : I × Fin C := (i,(slotsEquiv W size i).symm ⟨x,xi⟩)
      have ex : f p=x := by
        change ((slotsEquiv W size i) ((slotsEquiv W size i).symm ⟨x,xi⟩)).val=x
        simp
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex ▸ sx⟩,ex⟩
  rw [← eq,Finset.card_image_of_injective _ f.injective]

/-- The matching’s uncovered-vertex budget works for every test set
simultaneously. -/
theorem coverage [Fintype V] [DecidableEq V] (S covered : Finset V) {loss need : ℕ}
    (cover : Fintype.card V ≤ covered.card+loss)
    (room : need+loss ≤ S.card) : need ≤ (S ∩ covered).card := by
  have sub : S \ covered ⊆ Finset.univ \ covered :=
    Finset.sdiff_subset_sdiff_left covered (Finset.subset_univ _)
  have miss := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] at miss
  have sum := Finset.card_inter_add_card_sdiff S covered
  omega

/-- Retain only the edges of the original graph supported on the test set. -/
def restrictTo (H : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := u∈S ∧ v∈S ∧ H.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

/-- Monochromaticity for the entire tree family, for an actual two-coloured
matching layer on arbitrary ambient vertices. -/
theorem monochromatic [Fintype I] [DecidableEq V] (G : SimpleGraph I) (H R : SimpleGraph V)
    (W : I → Finset V) (S : Finset V) {C : ℕ}
    (disj : Pairwise fun i j => Disjoint (W i) (W j))
    (sizes : ∀ i, (W i).card=C) (hC : 0<C)
    (within : ∀ i, H.IsClique (W i : Set V))
    (between : ∀ ⦃i j⦄, (CubeBlowup.cube G).Adj i j →
      ∀ u∈W i,∀ v∈W j,H.Adj u v)
    (D k n t s m : ℕ) (hD : 0<D) (hk : 0<k) (hn : 0<n) (ht : 0<t)
    (blueRoom : (D+D^2)*k ≤ t)
    (leftRoom : let M := (D+1)*k; 2*(2*(16*M^2))^2*((D+D^2)*k) ≤ t)
    (rightRoom : let M := (D+1)*k;
      (2*(2*(16*M^2))*((D+D^2)*k))*2^(2*(2*(16*M^2))*((D+D^2)*k)) < t)
    (many : (t+t).choose t*(Fintype.card I) + C*(2*(20*n*D^2*(2*k+1))) ≤
      (S ∩ Finset.univ.biUnion W).card)
    (trimRoom : (t+t).choose t*(Fintype.card I) + C*(2*(5*D^2*(2*k+1)*m)) ≤
      (S ∩ Finset.univ.biUnion W).card)
    (jointRoom : 2^(2*k)*s ≤ m)
    (joint : JointExpander.Joint G Finset.univ s)
    (trees : 2*(n-1)+1 ≤ s)
    (expandRoom : 2^(2*k)*((2*(D+2)+2)*s) ≤ m) :
    SteinerMonochromaticTree.Universal (restrictTo H S \ R) n D k ∨
      SteinerMonochromaticTree.Universal (restrictTo H S ⊓ R) n D k := by
  let f := vertexMap W disj sizes
  let Q := restrictedSlots W disj sizes S
  let C₀ := R.comap f
  let G₀ := SteinerActualCliqueLayer.host G Q
  have forward {x y} (e : G₀.Adj x y) : (restrictTo H S).Adj (f x) (f y) := by
    obtain ⟨qx,qy,h⟩ := e
    refine ⟨(Finset.mem_filter.mp qx).2,(Finset.mem_filter.mp qy).2,?_⟩
    have mx := vertex_mem W disj sizes x
    have my := vertex_mem W disj sizes y
    rcases h with ⟨same,different⟩ | cross
    · apply within x.1 mx (by rwa [same])
      intro eq
      exact different (congrArg (fun z : I × Fin C => z.2) (f.injective eq))
    · exact between cross _ mx _ my
  have mapBlue : (G₀ \ C₀).Copy (restrictTo H S \ R) :=
    (show (G₀ \ C₀) →g (restrictTo H S \ R) from
      ⟨f,fun {_ _} e => ⟨forward e.1,e.2⟩⟩).toCopy f.injective
  have mapRed : (G₀ ⊓ C₀).Copy (restrictTo H S ⊓ R) :=
    (show (G₀ ⊓ C₀) →g (restrictTo H S ⊓ R) from
      ⟨f,fun {_ _} e => ⟨forward e.1,e.2⟩⟩).toCopy f.injective
  have cq : Q.card=(S ∩ Finset.univ.biUnion W).card := slot_count W disj sizes S
  rcases SteinerActualCliqueLayer.monochromatic G hC Q C₀ D k n t s m hD hk hn ht
    blueRoom leftRoom rightRoom (cq.symm ▸ many) (cq.symm ▸ trimRoom) jointRoom joint trees expandRoom with blue | red
  · left
    intro A _ T tree order degree
    obtain ⟨x⟩ := blue A T tree order degree
    exact ⟨mapBlue.comp x⟩
  · right
    intro A _ T tree order degree
    obtain ⟨x⟩ := red A T tree order degree
    exact ⟨mapRed.comp x⟩

/-- Use a global coverage estimate and the size of the test set. -/
theorem monochromatic_of_coverage [Fintype I] [DecidableEq V] [Fintype V] (G : SimpleGraph I) (H R : SimpleGraph V)
    (W : I → Finset V) (S : Finset V) {C : ℕ}
    (disj : Pairwise fun i j => Disjoint (W i) (W j))
    (sizes : ∀ i, (W i).card=C) (hC : 0<C)
    (within : ∀ i, H.IsClique (W i : Set V))
    (between : ∀ ⦃i j⦄, (CubeBlowup.cube G).Adj i j →
      ∀ u∈W i,∀ v∈W j,H.Adj u v)
    (D k n t s m : ℕ) (hD : 0<D) (hk : 0<k) (hn : 0<n) (ht : 0<t)
    (blueRoom : (D+D^2)*k ≤ t)
    (leftRoom : let M := (D+1)*k; 2*(2*(16*M^2))^2*((D+D^2)*k) ≤ t)
    (rightRoom : let M := (D+1)*k;
      (2*(2*(16*M^2))*((D+D^2)*k))*2^(2*(2*(16*M^2))*((D+D^2)*k)) < t)
    (cover : Fintype.card V ≤ (Finset.univ.biUnion W).card+loss)
    (many : (t+t).choose t*(Fintype.card I) + C*(2*(20*n*D^2*(2*k+1)))+loss ≤ S.card)
    (trimRoom : (t+t).choose t*(Fintype.card I) + C*(2*(5*D^2*(2*k+1)*m))+loss ≤ S.card)
    (jointRoom : 2^(2*k)*s ≤ m)
    (joint : JointExpander.Joint G Finset.univ s)
    (trees : 2*(n-1)+1 ≤ s)
    (expandRoom : 2^(2*k)*((2*(D+2)+2)*s) ≤ m) :
    SteinerMonochromaticTree.Universal (restrictTo H S \ R) n D k ∨
      SteinerMonochromaticTree.Universal (restrictTo H S ⊓ R) n D k := by
  exact monochromatic G H R W S disj sizes hC within between D k n t s m hD hk hn ht
    blueRoom leftRoom rightRoom (coverage S _ cover many) (coverage S _ cover trimRoom)
    jointRoom joint trees expandRoom

/-- A fixed fibre size absorbs the finite Ramsey threshold and leaves
room for the tree and its satellite classes on a linear-sized test set. -/
theorem monochromatic_at_scale [Fintype I] [DecidableEq V] [Fintype V] (G : SimpleGraph I) (H R : SimpleGraph V)
    (W : I → Finset V) (S : Finset V) {C : ℕ}
    (disj : Pairwise fun i j => Disjoint (W i) (W j))
    (sizes : ∀ i, (W i).card=C) (hC : 0<C)
    (within : ∀ i, H.IsClique (W i : Set V))
    (between : ∀ ⦃i j⦄, (CubeBlowup.cube G).Adj i j →
      ∀ u∈W i,∀ v∈W j,H.Adj u v)
    (D k n t s m : ℕ) (hD : 0<D) (hk : 0<k) (hn : 0<n) (ht : 0<t)
    (blueRoom : (D+D^2)*k ≤ t)
    (leftRoom : let M := (D+1)*k; 2*(2*(16*M^2))^2*((D+D^2)*k) ≤ t)
    (rightRoom : let M := (D+1)*k;
      (2*(2*(16*M^2))*((D+D^2)*k))*2^(2*(2*(16*M^2))*((D+D^2)*k)) < t)
    (cover : Fintype.card V ≤ (Finset.univ.biUnion W).card+loss)
    (γ : ℝ) (hg : 0 ≤ γ)
    (ramseyRoom : 4*((t+t).choose t:ℝ) ≤ γ*C)
    (lossRoom : 4*(loss:ℝ) ≤ γ*Fintype.card V)
    (largeS : γ*Fintype.card V ≤ (S.card:ℝ))
    (many : 4*(C:ℝ)*(2*(20*n*D^2*(2*k+1))) ≤ γ*Fintype.card V)
    (trimRoom : 4*(C:ℝ)*(2*(5*D^2*(2*k+1)*m)) ≤ γ*Fintype.card V)
    (jointRoom : 2^(2*k)*s ≤ m)
    (joint : JointExpander.Joint G Finset.univ s)
    (trees : 2*(n-1)+1 ≤ s)
    (expandRoom : 2^(2*k)*((2*(D+2)+2)*s) ≤ m) :
    SteinerMonochromaticTree.Universal (restrictTo H S \ R) n D k ∨
      SteinerMonochromaticTree.Universal (restrictTo H S ⊓ R) n D k := by
  let f := vertexMap W disj sizes
  have count : (Fintype.card I:ℝ)*(C:ℝ) ≤ Fintype.card V := by
    exact_mod_cast (show Fintype.card I*C ≤ Fintype.card V from by
      simpa only [Fintype.card_prod,Fintype.card_fin] using
        Fintype.card_le_of_injective f f.injective)
  have ramsey : 4*((t+t).choose t:ℝ)*Fintype.card I ≤ γ*Fintype.card V := calc
    _ ≤ (γ*C)*Fintype.card I := mul_le_mul_of_nonneg_right ramseyRoom (Nat.cast_nonneg _)
    _ = γ*((Fintype.card I:ℝ)*C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left count hg
  have reserve (q : ℕ) (given : 4*(C:ℝ)*q ≤ γ*Fintype.card V) :
      (t+t).choose t*(Fintype.card I) + C*q + loss ≤ S.card := by
    exact_mod_cast (show ((t+t).choose t:ℝ)*(Fintype.card I) + C*q + loss ≤ S.card from by
      linarith only [ramsey,given,lossRoom,largeS])
  refine monochromatic_of_coverage G H R W S disj sizes hC within between D k n t s m hD hk hn ht
    blueRoom leftRoom rightRoom cover (reserve _ ?_) (reserve _ ?_) jointRoom joint trees expandRoom
  · push_cast
    exact many
  · push_cast
    exact trimRoom

end SteinerMatchingLayerMono
