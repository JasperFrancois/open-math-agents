import notes.Erdos559.SteinerRamseyFibres
import notes.Erdos559.SteinerMonochromaticTree

/-!
# Selecting the common fibre colour in Theorem 6.3

The fibres may start with both colours. Finite Ramsey theory supplies
equal-size monochromatic subcliques on a majority of indices. Restrict the
index graph to that majority and use the uniform tree-embedding result.
-/

open SimpleGraph Finset
open scoped Classical

namespace SteinerLayerMonochromatic

variable {I A : Type*}

private theorem cube_sub (G : SimpleGraph I) (S : Finset I) {i j : ↥S}
    (edge : (CubeBlowup.cube (G.induce (S : Set I))).Adj i j) :
    (CubeBlowup.cube G).Adj i.val j.val := by
  obtain ⟨ne,p,short⟩ := edge
  let incl : G.induce (S : Set I) →g G := (SimpleGraph.Embedding.induce (S : Set I)).toHom
  refine ⟨fun eq => ne (Subtype.ext eq),p.map incl,?_⟩
  change (p.map incl).length ≤ 3
  rw [Walk.length_map incl p]
  exact short

private theorem target_sub (T : SimpleGraph A) (G : SimpleGraph I) (S : Finset I)
    (X : Finset ↥S) (source : T.IsContained (G.induce (X.image Subtype.val : Set I))) :
    T.IsContained ((G.induce (S : Set I)).induce (X : Set ↥S)) := by
  obtain ⟨c⟩ := source
  have pre (x : ↥(X.image Subtype.val)) : ∃ y∈X, (y : I)=x.val :=
    Finset.mem_image.mp x.property
  let equiv (x : ↥(X.image Subtype.val)) : ↥X := ⟨(pre x).choose,(pre x).choose_spec.1⟩
  have back (x : ↥(X.image Subtype.val)) : (equiv x).val.val=x.val := (pre x).choose_spec.2
  let hom : G.induce (X.image Subtype.val : Set I) →g
      (G.induce (S : Set I)).induce (X : Set ↥S) := ⟨equiv,by
    intro x y xy
    change G.Adj (equiv x).val.val (equiv y).val.val
    rw [back,back]
    exact xy⟩
  have inj : Function.Injective hom := by
    intro x y eq
    apply Subtype.ext
    rw [← back x,← back y]
    exact congrArg (fun v : ↥X => v.val.val) eq
  exact ⟨(hom.toCopy inj).comp c⟩

/-- An equal-size, same-colour selection on at least half the indices is
enough to use the uniform monochromatic embedding on the restricted cube. -/
theorem uniform {I V : Type*} (G : SimpleGraph I) (R B : SimpleGraph V)
    (W : I → Finset V) (U : Finset I) (D k n t s m : ℕ)
    (hD : 0<D) (hk : 0<k) (hn : 0<n) (ht : 0<t)
    (apart : Pairwise (fun i j => Disjoint (W i) (W j)))
    (fibre : ∀ i∈U, ∀ ⦃u v⦄, u∈W i → v∈W i → u≠v → R.Adj u v ∨ B.Adj u v)
    (complete : ∀ ⦃i j⦄, (CubeBlowup.cube G).Adj i j →
      ∀ u∈W i, ∀ v∈W j, R.Adj u v ∨ B.Adj u v)
    (large : ∀ i∈U, (t+t).choose t ≤ (W i).card)
    (blueRoom : (D+D^2)*k ≤ t)
    (leftRoom : let M := (D+1)*k; 2*(2*(16*M^2))^2*((D+D^2)*k) ≤ t)
    (rightRoom : let M := (D+1)*k;
      (2*(2*(16*M^2))*((D+D^2)*k))*2^(2*(2*(16*M^2))*((D+D^2)*k)) < t)
    (many : 2*(20*n*D^2*(2*k+1)) ≤ U.card)
    (trimRoom : 2*(5*D^2*(2*k+1)*m) ≤ U.card)
    (jointRoom : 2^(2*k)*s ≤ m)
    (joint : ∀ X ⊆ U, ∀ Y ⊆ U, Disjoint X Y → s ≤ X.card → s ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (target : ∀ (A : Type) [Fintype A] (T : SimpleGraph A), T.IsTree → Fintype.card A ≤ n →
      (∀ a, T.degree a ≤ D) → ∀ X : Finset I, X ⊆ U → m ≤ 2^(2*k)*X.card →
      T.IsContained (G.induce (X : Set I))) :
    SteinerMonochromaticTree.Universal B n D k ∨ SteinerMonochromaticTree.Universal R n D k := by
  obtain ⟨S,sub,major,C,cs,mono⟩ := SteinerRamseyFibres.majority U R B W t large fibre
  let H := G.induce (S : Set I)
  let L (i : ↥S) := C i.val
  have across (Red Blue : SimpleGraph V)
      (colors : ∀ ⦃i j⦄, (CubeBlowup.cube G).Adj i j →
        ∀ u∈W i, ∀ v∈W j, Red.Adj u v ∨ Blue.Adj u v)
      (cliques : ∀ i∈S, Blue.IsClique (C i : Set V)) :
      SteinerMonochromaticTree.Universal Blue n D k ∨ SteinerMonochromaticTree.Universal Red n D k := by
    refine SteinerMonochromaticTree.uniform H Red Blue L Finset.univ D k n t s m hD hk hn ht
      ?_ ?_ ?_ (fun i => (cs i.val i.property).2) blueRoom leftRoom rightRoom ?_ ?_ jointRoom ?_ ?_
    · intro i j ne
      exact (apart (fun eq => ne (Subtype.ext eq))).mono (cs _ i.property).1 (cs _ j.property).1
    · intro i u v hu hv eq
      exact cliques _ i.property hu hv eq
    · intro i j e u hu v hv
      exact colors (cube_sub G S e) u ((cs _ i.property).1 hu) v ((cs _ j.property).1 hv)
    · have h : 20*n*D^2*(2*k+1) ≤ S.card :=
        Nat.le_of_mul_le_mul_left (many.trans major) (by decide)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact h
    · have h : 5*D^2*(2*k+1)*m ≤ S.card :=
        Nat.le_of_mul_le_mul_left (trimRoom.trans major) (by decide)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact h
    · intro X _ Y _ sep xbig ybig
      have xi : X.image Subtype.val ⊆ U := by
        intro x hx
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
        exact sub v.property
      have yi : Y.image Subtype.val ⊆ U := by
        intro y hy
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
        exact sub v.property
      have disj : Disjoint (X.image Subtype.val) (Y.image Subtype.val) := by
        apply Finset.disjoint_left.mpr
        intro z zx zy
        obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp zx
        obtain ⟨y,hy,eq'⟩ := Finset.mem_image.mp zy
        exact Finset.disjoint_left.mp sep hx ((Subtype.ext (eq.trans eq'.symm)) ▸ hy)
      obtain ⟨u,ux,v,vy,edge⟩ := joint _ xi _ yi disj
        (by simpa only [Finset.card_image_of_injective _ Subtype.val_injective] using xbig)
        (by simpa only [Finset.card_image_of_injective _ Subtype.val_injective] using ybig)
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ux
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp vy
      exact ⟨x,hx,y,hy,edge⟩
    · intro A _ T tree order degree X _ wide
      apply target_sub T G S X
      apply target A T tree order degree
      · intro x hx
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
        exact sub v.property
      · simpa only [Finset.card_image_of_injective _ Subtype.val_injective] using wide
  rcases mono with red | blue
  · exact (across B R (fun {i j} e u hu v hv => (complete e u hu v hv).symm) red).symm
  · exact across R B complete blue

/-- The uniform tree-placement hypothesis follows from the joint-set
expansion theorem at the same finite cut threshold. -/
theorem of_joint {I V : Type*} (G : SimpleGraph I) (R B : SimpleGraph V)
    (W : I → Finset V) (U : Finset I) (D k n t s m : ℕ)
    (hD : 0<D) (hk : 0<k) (hn : 0<n) (ht : 0<t)
    (apart : Pairwise (fun i j => Disjoint (W i) (W j)))
    (fibre : ∀ i∈U, ∀ ⦃u v⦄, u∈W i → v∈W i → u≠v → R.Adj u v ∨ B.Adj u v)
    (complete : ∀ ⦃i j⦄, (CubeBlowup.cube G).Adj i j →
      ∀ u∈W i, ∀ v∈W j, R.Adj u v ∨ B.Adj u v)
    (large : ∀ i∈U, (t+t).choose t ≤ (W i).card)
    (blueRoom : (D+D^2)*k ≤ t)
    (leftRoom : let M := (D+1)*k; 2*(2*(16*M^2))^2*((D+D^2)*k) ≤ t)
    (rightRoom : let M := (D+1)*k;
      (2*(2*(16*M^2))*((D+D^2)*k))*2^(2*(2*(16*M^2))*((D+D^2)*k)) < t)
    (many : 2*(20*n*D^2*(2*k+1)) ≤ U.card)
    (trimRoom : 2*(5*D^2*(2*k+1)*m) ≤ U.card)
    (jointRoom : 2^(2*k)*s ≤ m)
    (joint : ∀ X ⊆ U, ∀ Y ⊆ U, Disjoint X Y → s ≤ X.card → s ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (trees : 2*(n-1)+1 ≤ s)
    (expandRoom : 2^(2*k)*((2*(D+2)+2)*s) ≤ m) :
    SteinerMonochromaticTree.Universal B n D k ∨ SteinerMonochromaticTree.Universal R n D k := by
  refine uniform G R B W U D k n t s m hD hk hn ht apart fibre complete large blueRoom
    leftRoom rightRoom many trimRoom jointRoom joint ?_
  intro A _ T tree order degree X sub hX
  have size : 2*(Fintype.card A-1)+1 ≤ s := (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right order 1)) 1).trans trees
  have room : (2*(D+2)+2)*s ≤ X.card :=
    Nat.le_of_mul_le_mul_left (expandRoom.trans hX) (by positivity)
  have inherit : JointExpander.Joint G X s :=
    fun P p Q q => joint P (p.trans sub) Q (q.trans sub)
  obtain ⟨f,whereF,adj⟩ := JointTreeRamsey.embed G T X s D tree degree size room inherit
  let hom : T →g G.induce (X : Set I) :=
    ⟨fun a => ⟨f a,whereF a⟩,fun {a b} edge => adj a b edge⟩
  exact ⟨hom.toCopy (fun a b eq => f.injective (congrArg Subtype.val eq))⟩

end SteinerLayerMonochromatic
