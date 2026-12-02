import notes.Erdos559.SteinerLayerMonoScale
import notes.Erdos559.SteinerMatchingLayerMono
import contributions.Erdos559.SteinerJointScale

/-!
# Monochromatic tree blow-ups in all sampled matching layers

This is the high-probability conclusion of Lemma 6.4 for the union of the
matching cliques and the blow-ups of their sampled third powers. The
original paper adds other edges to its host. The smaller graph suffices
for this monochromatic embedding.
-/

open Filter Finset SimpleGraph
open scoped Classical BigOperators

namespace SteinerSampledCliqueMono
open SteinerLayerDegrees SteinerSampling

variable {V : Type*} [DecidableEq V] {z : ℕ}

def indexGraph (M : Fin z → Finset (Finset V)) (X : Finset (Tag z (Finset V)))
    (i : Fin z) : SimpleGraph ↥(M i) where
  Adj a b := a≠b ∧ (i,({a.val,b.val} : Finset (Finset V)))∈X
  symm := ⟨fun _ _ e => ⟨e.1.symm,by simpa only [Finset.pair_comm] using e.2⟩⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

/-- The cliques and the third-power cross-pairs of just one matching layer. -/
def layer (M : Fin z → Finset (Finset V)) (X : Finset (Tag z (Finset V)))
    (i : Fin z) : SimpleGraph V where
  Adj u v := u≠v ∧ ∃ a b : ↥(M i), u∈a.val ∧ v∈b.val ∧
    (a=b ∨ (CubeBlowup.cube (indexGraph M X i)).Adj a b)
  symm := ⟨by
    rintro u v ⟨ne,a,b,ua,vb,same|edge⟩
    · exact ⟨ne.symm,b,a,vb,ua,Or.inl same.symm⟩
    · exact ⟨ne.symm,b,a,vb,ua,Or.inr edge.symm⟩⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

private theorem to_joint (M : Fin z → Finset (Finset V)) (X : Finset (Tag z (Finset V))) (i : Fin z)
    (s : ℕ) {q : ℝ} (small : q ≤ s)
    (hit : ∀ A⊆M i, ∀ B⊆M i, Disjoint A B → q≤(A.card:ℝ) → q≤(B.card:ℝ) →
      ∃ a∈A, ∃ b∈B,(i,({a,b}:Finset (Finset V)))∈X) :
    JointExpander.Joint (indexGraph M X i) Finset.univ s := by
  intro A _ B _ apart la lb
  have asub : A.image Subtype.val ⊆ M i := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    exact x.property
  have bsub : B.image Subtype.val ⊆ M i := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
    exact x.property
  have disj : Disjoint (A.image Subtype.val) (B.image Subtype.val) := by
    apply Finset.disjoint_left.mpr
    intro t ht hs
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp ht
    obtain ⟨y,hy,eq'⟩ := Finset.mem_image.mp hs
    exact Finset.disjoint_left.mp apart hx ((Subtype.ext (eq.trans eq'.symm)) ▸ hy)
  obtain ⟨a,ha,b,hb,edge⟩ := hit _ asub _ bsub disj
    (by rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact small.trans (by exact_mod_cast la))
    (by rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact small.trans (by exact_mod_cast lb))
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  exact ⟨x,hx,y,hy,fun eq => Finset.disjoint_left.mp apart hx (eq ▸ hy),edge⟩

theorem whp (C D k t : ℕ) (hC : 0<C) (hD : 0<D) (hk : 0<k) (ht : 0<t)
    (γ : ℝ) (hg : 0<γ)
    (ramseyRoom : 4*((t+t).choose t:ℝ) ≤ γ*C)
    (blueRoom : (D+D^2)*k ≤ t)
    (leftRoom : let J := (D+1)*k; 2*(2*(16*J^2))^2*((D+D^2)*k) ≤ t)
    (rightRoom : let J := (D+1)*k;
      (2*(2*(16*J^2))*((D+D^2)*k))*2^(2*(2*(16*J^2))*((D+D^2)*k)) < t) :
    ∃ β:ℝ, 0<β ∧ ∀ᶠ N : ℕ in atTop, ∀ z loss : ℕ, 4*(loss:ℝ) ≤ γ*N →
      ∀ M : Fin z → Finset (Finset (Fin N)),
        (∀ i, (M i : Set (Finset (Fin N))).PairwiseDisjoint id ∧
          (∀ a∈M i, a.card=C) ∧ N ≤ ((M i).biUnion id).card+loss) →
      ∃ E ⊆ (ground M).powerset,
        (∑ X∈E, wt (ground M) X (Real.log N/N)) ≤ (z:ℝ)*Real.exp (-(N:ℝ)) ∧
        ∀ X∈(ground M).powerset \ E, ∀ i, ∀ S : Finset (Fin N), γ*N≤S.card →
          ∀ R : SimpleGraph (Fin N), ∀ n : ℕ, 0<n → (n:ℝ)≤β*N →
          SteinerMonochromaticTree.Universal (SteinerMatchingLayerMono.restrictTo (layer M X i) S \ R) n D k ∨
            SteinerMonochromaticTree.Universal (SteinerMatchingLayerMono.restrictTo (layer M X i) S ⊓ R) n D k := by
  obtain ⟨α,ha,β,hb,arith⟩ := SteinerLayerMonoScale.parameters D k C hC hg
  refine ⟨β,hb,?_⟩
  filter_upwards [arith,SteinerJointScale.uniform_joints α ha] with N params bounds
  intro z loss lossRoom M good
  have disj (i : Fin z) : Pairwise (fun a b : ↥(M i) => Disjoint a.val b.val) :=
    fun a b ne => (good i).1 a.property b.property (fun e => ne (Subtype.ext e))
  have size (i : Fin z) (a : ↥(M i)) : a.val.card=C := (good i).2.1 a.val a.property
  have slots (i : Fin z) : (M i).card*C ≤ N := by
    let f := SteinerMatchingLayerMono.vertexMap (fun a : ↥(M i) => a.val) (disj i) (size i)
    have h := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_prod,Fintype.card_fin] at h
    have same : Fintype.card ↥(M i) = (M i).card := Fintype.card_coe _
    rw [same] at h
    exact h
  have bounded (i : Fin z) : (M i).card ≤ N := calc
    _ ≤ (M i).card*C := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((M i).card) (show 1≤C from hC)
    _ ≤ N := slots i
  obtain ⟨E,sub,prob,hit⟩ := bounds (Finset (Fin N)) z M bounded
  refine ⟨E,sub,prob,?_⟩
  intro X hx i S largeS R n hn hnβ
  obtain ⟨ale,trees,jointRoom,many,trimRoom⟩ := params n hnβ
  let s := ⌈α*N⌉₊
  let m := 2^(2*k)*((2*(D+2)+2)*s)
  have covers : Fintype.card (Fin N) ≤
      ((Finset.univ : Finset ↥(M i)).biUnion fun a => a.val).card+loss := by
    rw [Fintype.card_fin]
    have same : ((Finset.univ : Finset ↥(M i)).biUnion fun a => a.val) = (M i).biUnion id := by
      ext v
      constructor
      · intro hv
        obtain ⟨a,_,va⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_biUnion.mpr ⟨a.val,a.property,va⟩
      · intro hv
        obtain ⟨a,ha,va⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_biUnion.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,va⟩
    rw [same]
    exact (good i).2.2
  refine SteinerMatchingLayerMono.monochromatic_at_scale (indexGraph M X i) (layer M X i) R
    (fun a => a.val) S (disj i) (size i) hC ?_ ?_ D k n t s m hD hk hn ht
    blueRoom leftRoom rightRoom covers γ hg.le ramseyRoom ?_ ?_ ?_ ?_ jointRoom
    (to_joint M X i s ale (hit X hx i)) trees le_rfl
  · intro a u hu v hv ne
    exact ⟨ne,a,a,hu,hv,Or.inl rfl⟩
  · intro a b edge u hu v hv
    have ne : u≠v := fun eq => Finset.disjoint_left.mp (disj i edge.1) hu (eq ▸ hv)
    exact ⟨ne,a,b,hu,hv,Or.inr edge⟩
  · simpa only [Fintype.card_fin] using lossRoom
  · simpa only [Fintype.card_fin] using largeS
  · simpa only [Fintype.card_fin] using many
  · simpa only [Fintype.card_fin] using trimRoom

end SteinerSampledCliqueMono
