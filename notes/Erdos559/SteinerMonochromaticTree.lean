import notes.Erdos559.SteinerBlueOrMultipartite
import notes.Erdos559.SteinerRedFromParts

/-!
# Monochromatic tree blow-ups under finite host conditions

This assembles the two branches of the embedding in Draganić–Petrova,
Theorem 6.3. The host inputs are jointness, a uniform tree-embedding
guarantee on sufficiently large subsets, and blue cliques in the selected
host fibres. The theorem supplies a single-copy conclusion for each
specified tree and preserves the paper's red/blue construction.
-/

open SimpleGraph Finset
open scoped Classical

namespace SteinerMonochromaticTree

private theorem red_of_parts {A : Type} {I V : Type*} [Fintype A] (T : SimpleGraph A) (tree : T.IsTree)
    (r : A) (G : SimpleGraph I) (R B : SimpleGraph V) (W : I → Finset V) (U : Finset I)
    (D k t s m : ℕ) (hD : 0<D) (hk : 0<k) (ht : 0<t)
    (degree : ∀ a, T.degree a ≤ D)
    (apart : Pairwise (fun i j => Disjoint (W i) (W j)))
    (complete : ∀ ⦃i j⦄, (CubeBlowup.cube G).Adj i j →
      ∀ u∈W i, ∀ v∈W j, R.Adj u v ∨ B.Adj u v)
    (blocks : ∀ i, (W i).card = t)
    (leftRoom : let M := (D+1)*k; 2*(2*(16*M^2))^2*((D+D^2)*k) ≤ t)
    (rightRoom : let M := (D+1)*k;
      (2*(2*(16*M^2))*((D+D^2)*k))*2^(2*(2*(16*M^2))*((D+D^2)*k)) < t)
    (trimRoom : 5*D^2*(2*k+1)*m ≤ U.card)
    (jointRoom : 2^(2*k)*s ≤ m)
    (joint : ∀ X ⊆ U, ∀ Y ⊆ U, Disjoint X Y → s ≤ X.card → s ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (target : ∀ X : Finset I, X ⊆ U → m ≤ 2^(2*k)*X.card →
      T.IsContained (G.induce (X : Set I)))
    (partition : ∃ P : Fin (2*k+1) → Finset I,
      (∀ i, P i ⊆ U ∧ U.card ≤ 5*D^2*(2*k+1)*(P i).card) ∧
        ∀ i j, i ≠ j → Disjoint (P i) (P j) ∧
          ∀ a∈P i, ∀ b∈P j, ¬ (SteinerBlueTruncation.auxiliary B W ((D+D^2)*k)).Adj a b) :
    (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained R := by
  obtain ⟨P,parts,red⟩ := partition
  let C := 5*D^2*(2*k+1)
  have fit (i) : m ≤ (P i).card := by
    exact Nat.le_of_mul_le_mul_left (show C*m ≤ C*(P i).card from trimRoom.trans (parts i).2)
      (by dsimp [C]; positivity)
  choose Q sub eq using fun i => Finset.exists_subset_card_eq (fit i)
  let e : (Bool × Fin k) ≃ Fin (2*k) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])
  let slot (j : Bool × Fin k) : Fin (2*k+1) := (e j).succ
  have si : Function.Injective slot := fun _ _ h => e.injective (Fin.succ_injective _ h)
  let data := SteinerTreeRoot.ofTree T tree r
  have impossible : ∀ b : Bool, b ≠ !b := by decide
  have parity : ∀ ⦃a b⦄, T.Adj a b → data.odd a ≠ data.odd b := by
    intro a b edge same
    rcases data.parentEdge edge with ab | ba
    · have br : b ≠ r := by
        rintro rfl
        exact edge.ne (ab.trans data.rootFixed)
      have h := data.alternates b br
      rw [←ab,same] at h
      exact impossible _ h
    · have ar : a ≠ r := by
        rintro rfl
        exact edge.ne.symm (ba.trans data.rootFixed)
      have h := data.alternates a ar
      rw [←ba,←same] at h
      exact impossible _ h
  apply SteinerRedFromParts.contains T G R B W (Q 0) k D s ((D+D^2)*k) t hk
    (by positivity) ht (fun j => Q (slot j)) _ apart (by rwa [eq])
    (fun j => by rw [eq,eq]) _ data.odd parity _ degree blocks complete _ leftRoom rightRoom
  · intro a b ne
    exact (red (slot a) (slot b) (fun h => ne (si h))).1.mono (sub _) (sub _)
  · intro j X xQ Y yQ xbig ybig
    have sep : Disjoint X Y := (red 0 (slot j) (Fin.succ_ne_zero (e j)).symm).1.mono
      (xQ.trans (sub _)) (yQ.trans (sub _))
    exact joint X (xQ.trans ((sub _).trans (parts _).1)) Y
      (yQ.trans ((sub _).trans (parts _).1)) sep xbig ybig
  · intro X hX card
    exact target X (hX.trans ((sub _).trans (parts _).1)) (by simpa only [eq] using card)
  · intro i j ne u hu v hv
    exact (red (slot i) (slot j) (fun h => ne (si h))).2 u (sub _ hu) v (sub _ hv)

theorem contains {A : Type} {I V : Type*} [Fintype A] (T : SimpleGraph A) (tree : T.IsTree)
    (r : A) (G : SimpleGraph I) (R B : SimpleGraph V) (W : I → Finset V) (U : Finset I)
    (D k n t s m : ℕ) (hD : 0<D) (hk : 0<k) (hn : 0<n) (ht : 0<t)
    (degree : ∀ a, T.degree a ≤ D) (sizeT : Fintype.card A ≤ n)
    (apart : Pairwise (fun i j => Disjoint (W i) (W j)))
    (clique : ∀ i ⦃u v⦄, u∈W i → v∈W i → u ≠ v → B.Adj u v)
    (complete : ∀ ⦃i j⦄, (CubeBlowup.cube G).Adj i j →
      ∀ u∈W i, ∀ v∈W j, R.Adj u v ∨ B.Adj u v)
    (blocks : ∀ i, (W i).card = t)
    (blueRoom : (D+D^2)*k ≤ t)
    (leftRoom : let M := (D+1)*k; 2*(2*(16*M^2))^2*((D+D^2)*k) ≤ t)
    (rightRoom : let M := (D+1)*k;
      (2*(2*(16*M^2))*((D+D^2)*k))*2^(2*(2*(16*M^2))*((D+D^2)*k)) < t)
    (many : 20*n*D^2*(2*k+1) ≤ U.card)
    (trimRoom : 5*D^2*(2*k+1)*m ≤ U.card)
    (jointRoom : 2^(2*k)*s ≤ m)
    (joint : ∀ X ⊆ U, ∀ Y ⊆ U, Disjoint X Y → s ≤ X.card → s ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (target : ∀ X : Finset I, X ⊆ U → m ≤ 2^(2*k)*X.card →
      T.IsContained (G.induce (X : Set I))) :
    (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained B ∨
      (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained R := by
  rcases SteinerBlueOrMultipartite.dichotomy T tree r B W U apart clique k D n (2*k+1)
    hD hn (by omega) degree sizeT (fun i => (blocks i) ▸ blueRoom) many with blue | red
  · exact Or.inl blue
  · exact Or.inr (red_of_parts T tree r G R B W U D k t s m hD hk ht degree apart
      complete blocks leftRoom rightRoom trimRoom jointRoom joint target red)

/-- All bounded-degree target trees use a common colour on the same host. -/
def Universal (R : SimpleGraph V) (n D k : ℕ) : Prop :=
  ∀ (A : Type) [Fintype A] (T : SimpleGraph A), T.IsTree → Fintype.card A ≤ n →
    (∀ a, T.degree a ≤ D) → (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained R

theorem uniform {I V : Type*} (G : SimpleGraph I) (R B : SimpleGraph V)
    (W : I → Finset V) (U : Finset I) (D k n t s m : ℕ)
    (hD : 0<D) (hk : 0<k) (hn : 0<n) (ht : 0<t)
    (apart : Pairwise (fun i j => Disjoint (W i) (W j)))
    (clique : ∀ i ⦃u v⦄, u∈W i → v∈W i → u ≠ v → B.Adj u v)
    (complete : ∀ ⦃i j⦄, (CubeBlowup.cube G).Adj i j →
      ∀ u∈W i, ∀ v∈W j, R.Adj u v ∨ B.Adj u v)
    (blocks : ∀ i, (W i).card = t)
    (blueRoom : (D+D^2)*k ≤ t)
    (leftRoom : let M := (D+1)*k; 2*(2*(16*M^2))^2*((D+D^2)*k) ≤ t)
    (rightRoom : let M := (D+1)*k;
      (2*(2*(16*M^2))*((D+D^2)*k))*2^(2*(2*(16*M^2))*((D+D^2)*k)) < t)
    (many : 20*n*D^2*(2*k+1) ≤ U.card)
    (trimRoom : 5*D^2*(2*k+1)*m ≤ U.card)
    (jointRoom : 2^(2*k)*s ≤ m)
    (joint : ∀ X ⊆ U, ∀ Y ⊆ U, Disjoint X Y → s ≤ X.card → s ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (target : ∀ (A : Type) [Fintype A] (T : SimpleGraph A), T.IsTree → Fintype.card A ≤ n →
      (∀ a, T.degree a ≤ D) → ∀ X : Finset I, X ⊆ U → m ≤ 2^(2*k)*X.card →
      T.IsContained (G.induce (X : Set I))) :
    Universal B n D k ∨ Universal R n D k := by
  let G' := SteinerBlueTruncation.auxiliary B W ((D+D^2)*k)
  rcases TreeRamseyDichotomy.dichotomy G' U n (D^2) (2*k+1)
    (by positivity) (by omega) hn many with blue | red
  · left
    intro A _ T tree order degree
    let r : A := tree.connected.nonempty.some
    let d := SteinerTreeRoot.ofTree T tree r
    let H := SteinerBlueTruncation.truncation r d.parent d.odd
    have sizeH : Fintype.card (SteinerBlueTruncation.Kept r d.odd) ≤ n :=
      (SteinerTruncationTree.order_le d).trans order
    obtain ⟨f,_,edge⟩ := blue (SteinerBlueTruncation.Kept r d.odd) H sizeH
      (SteinerTruncationTree.isTree d) (SteinerTruncationTree.degree_le d hD degree)
    let hom : H →g G' := ⟨f,fun {a b} h => edge a b h⟩
    exact SteinerBlueTree.contains T tree r B W apart clique k D hD degree
      (fun i => (blocks i) ▸ blueRoom) ⟨hom.toCopy f.injective⟩
  · right
    intro A _ T tree order degree
    let r : A := tree.connected.nonempty.some
    exact red_of_parts T tree r G R B W U D k t s m hD hk ht degree apart
      complete blocks leftRoom rightRoom trimRoom jointRoom joint (target A T tree order degree) red

end SteinerMonochromaticTree
