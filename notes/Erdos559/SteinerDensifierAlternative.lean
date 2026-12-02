import notes.Erdos559.SteinerBluePacking
import notes.Erdos559.SteinerBlueOrMultipartite
import notes.Erdos559.SteinerBicliqueDensity

/-!
# The blue-packing and red-densifier alternatives

This is the deterministic packing argument of Proposition 6.7 in
Draganić–Petrova, https://arxiv.org/abs/2207.05048. All blocks have already
been intersected with the test set. Large blue packings supply the
auxiliary graph. Excluding the blue target forces a multipartite family
whose cross-pairs contain no blue biclique. If many blocks have only a
small packing, the corresponding small deletions give the other case.
-/

open SimpleGraph Finset
open scoped Classical BigOperators

namespace SteinerDensifierAlternative
open SteinerBluePacking SteinerBlueTruncation

variable {V I : Type*}

def BlueFree (B : SimpleGraph V) (X Y : Finset V) (s : ℕ) : Prop :=
  ¬∃ L ⊆ X, ∃ U ⊆ Y, L.card=s ∧ U.card=s ∧ ∀ x∈L,∀ y∈U,B.Adj x y

structure Densifier (B : SimpleGraph V) (S : Finset V) (c s q : ℕ) where
  pool : Finset (Finset V)
  packed : Packing B S c pool
  groups : Fin q → Finset (Finset V)
  sub : ∀ i, groups i ⊆ pool
  across : ∀ i j, i≠j → Disjoint (groups i) (groups j) ∧
    ∀ A∈groups i,∀ D∈groups j,BlueFree B A D s

theorem member_card {B : SimpleGraph V} {S : Finset V} {c s q : ℕ}
    (d : Densifier B S c s q) (i : Fin q) {A : Finset V} (hA : A∈d.groups i) :
    A.card=c := (d.packed.1 A (d.sub i hA)).2.1

theorem group_union_card {B : SimpleGraph V} {S : Finset V} {c s q : ℕ}
    (d : Densifier B S c s q) (i : Fin q) :
    ((d.groups i).biUnion id).card=(d.groups i).card*c := by
  apply SteinerBluePacking.union_card (B:=B) (W:=S)
  exact ⟨fun A hA => d.packed.1 A (d.sub i hA),fun _ a _ b ne => d.packed.2 (d.sub i a) (d.sub i b) ne⟩

theorem pieces_disjoint {B : SimpleGraph V} {S : Finset V} {c s q : ℕ}
    (d : Densifier B S c s q) {i j : Fin q} (ne : i≠j)
    {A D : Finset V} (ha : A∈d.groups i) (hd : D∈d.groups j) : Disjoint A D :=
  d.packed.2 (d.sub _ ha) (d.sub _ hd)
    (fun eq => Finset.disjoint_left.mp (d.across i j ne).1 ha (eq ▸ hd))

/-- The nonred biclique terminology used by the red-density module agrees
with the blue condition when red and blue partition a complete pair. -/
theorem blueFree_to_red {B R : SimpleGraph V} {X Y : Finset V} {s : ℕ}
    (colored : ∀ x∈X, ∀ y∈Y, R.Adj x y ∨ B.Adj x y)
    (free : BlueFree B X Y s) : SteinerBicliqueDensity.NoBlueBiclique R.Adj X Y s := by
  rintro ⟨L,ls,U,us,lc,uc,missing⟩
  apply free
  exact ⟨L,ls,U,us,lc,uc,fun x hx y hy => (colored x (ls hx) y (us hy)).resolve_left
    (missing x hx y hy)⟩

/-- Turn any sufficiently large blue packing into a red densifier when
the auxiliary blue alternative is excluded. -/
theorem densifier_of_packing {A : Type} [Fintype A] (T : SimpleGraph A)
    (tree : T.IsTree) (r : A) (B : SimpleGraph V) (S : Finset V)
    (P : Finset (Finset V)) (c k D n q : ℕ)
    (hD : 0<D) (hn : 0<n) (hq : 0<q) (degree : ∀ a, T.degree a ≤ D)
    (order : Fintype.card A ≤ n) (room : (D+D^2)*k ≤ c)
    (many : 20*n*D^2*q ≤ P.card) (packing : Packing B S c P)
    (exclude : ¬ (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained B) :
    ∃ d : Densifier B S c ((D+D^2)*k) q, d.pool=P ∧
      ∀ i, P.card ≤ 5*D^2*q*(d.groups i).card := by
  have apart : Pairwise (fun i j : ↥P => Disjoint i.val j.val) :=
    fun a b ne => packing.2 a.property b.property (fun e => ne (Subtype.ext e))
  have card : (Finset.univ : Finset ↥P).card = P.card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact Nat.card_eq_fintype_card.trans (Fintype.card_coe P)
  have budget : 20*n*D^2*q ≤ (Finset.univ : Finset ↥P).card := card ▸ many
  rcases SteinerBlueOrMultipartite.dichotomy T tree r B Subtype.val Finset.univ apart
    (fun i _ _ hx hy ne => (packing.1 i.val i.property).2.2 hx hy ne)
    k D n q hD hn hq degree order
      (fun i => (packing.1 i.val i.property).2.1 ▸ room) budget with blue | red
  · exact (exclude blue).elim
  · obtain ⟨Q,large,red⟩ := red
    let groups (i : Fin q) := (Q i).image Subtype.val
    have find (i : Fin q) {X : Finset V} (hX : X∈groups i) :
        ∃ x∈Q i, x.val=X := Finset.mem_image.mp hX
    let d : Densifier B S c ((D+D^2)*k) q := {
      pool := P
      packed := packing
      groups := groups
      sub := by
        intro i X hX
        obtain ⟨x,_,rfl⟩ := find i hX
        exact x.property
      across := by
        intro i j ij
        obtain ⟨disj,noEdges⟩ := red i j ij
        refine ⟨?_,?_⟩
        · apply Finset.disjoint_left.mpr
          intro X hi hj
          obtain ⟨x,hx,eqx⟩ := find i hi
          obtain ⟨y,hy,eqy⟩ := find j hj
          exact Finset.disjoint_left.mp disj hx ((Subtype.ext (eqx.trans eqy.symm)) ▸ hy)
        · intro X hi Y hj
          obtain ⟨x,hx,rfl⟩ := find i hi
          obtain ⟨y,hy,rfl⟩ := find j hj
          rintro ⟨L,lx,U,uy,lc,uc,links⟩
          apply noEdges x hx y hy
          exact ⟨fun eq => Finset.disjoint_left.mp disj hx (eq ▸ hy),L,lx,U,uy,lc.ge,uc.ge,links⟩
    }
    refine ⟨d,rfl,fun i => ?_⟩
    change P.card ≤ 5*D^2*q*((Q i).image Subtype.val).card
    rw [Finset.card_image_of_injective _ Subtype.val_injective, ← card]
    exact (large i).2

/-- Trim every densifier class to a common number of pieces. This
preserves the original packing and all blue-biclique exclusions. -/
theorem trim_uniform {B : SimpleGraph V} {S : Finset V} {c s q : ℕ}
    (d : Densifier B S c s q) (m : ℕ) (large : ∀ i, m≤(d.groups i).card) :
    ∃ e : Densifier B S c s q, e.pool=d.pool ∧
      ∀ i, e.groups i ⊆ d.groups i ∧ (e.groups i).card=m ∧ ((e.groups i).biUnion id).card=m*c := by
  choose T sub size using fun i => Finset.exists_subset_card_eq (large i)
  let e : Densifier B S c s q := {
    pool := d.pool
    packed := d.packed
    groups := T
    sub := fun i => (sub i).trans (d.sub i)
    across := by
      intro i j ij
      obtain ⟨sep,free⟩ := d.across i j ij
      exact ⟨sep.mono (sub i) (sub j),fun a ha b hb => free a (sub _ ha) b (sub _ hb)⟩
  }
  refine ⟨e,rfl,fun i => ⟨sub i,size i,?_⟩⟩
  rw [group_union_card e i,show (e.groups i).card=m from size i]

/-- The finite statement for a single matching layer in Proposition 6.7,
including the parent block of every chosen blue piece. -/
theorem in_layer {A : Type} [Fintype A] (T : SimpleGraph A) (tree : T.IsTree) (r : A)
    (B : SimpleGraph V) (J : Finset I) (W : I → Finset V)
    (disj : (J : Set I).PairwiseDisjoint W)
    (c k D n q packingSize : ℕ) (hc : 0<c) (hD : 0<D) (hn : 0<n) (hq : 0<q)
    (degree : ∀ a, T.degree a ≤ D) (order : Fintype.card A ≤ n)
    (room : (D+D^2)*k ≤ c)
    (enough : 2*(20*n*D^2*q) ≤ packingSize*J.card)
    (exclude : ¬ (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained B) :
    (∃ d : Densifier B (J.biUnion W) c ((D+D^2)*k) q,
      (∀ U∈d.pool, ∃ i∈J, U⊆W i) ∧
      ∀ i, packingSize*J.card ≤ 2*(5*D^2*q*(d.groups i).card)) ∨
    (∃ K ⊆ J, J.card ≤ 2*K.card ∧ ∀ i∈K, ∃ Z ⊆ W i, Z.card≤packingSize*c ∧
      ¬∃ A ⊆ W i \ Z, A.card=c ∧ B.IsClique (A : Set V)) := by
  rcases majority B J W disj c packingSize hc with ⟨P,packed,many,parents⟩ | deletion
  · have budget : 20*n*D^2*q ≤ P.card :=
      Nat.le_of_mul_le_mul_left (enough.trans many) (by decide)
    obtain ⟨d,eq,lower⟩ := densifier_of_packing T tree r B (J.biUnion W) P c k D n q
      hD hn hq degree order room budget packed exclude
    exact Or.inl ⟨d,eq.symm ▸ parents,fun i => many.trans (Nat.mul_le_mul_left 2 (lower i))⟩
  · exact Or.inr deletion

end SteinerDensifierAlternative
