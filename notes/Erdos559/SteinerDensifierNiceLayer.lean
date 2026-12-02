import notes.Erdos559.SteinerDensifierRectangles
import notes.Erdos559.SteinerBicliqueDensity

/-!
# Red cut contributed by a nice densifier layer

This is the per-layer calculation after Claim 6 in Lemma 5.22 of
Draganić and Petrova, *Size-Ramsey numbers of graphs with maximum degree
three* (https://arxiv.org/abs/2207.05048).

A witness records the actual members of each of two densifier classes and
their parent matching blocks. Claim 5 supplies enough vertices after slicing
by the two partition cells. An activated pair of distinct parents contains
the complete rectangle on its two slices; blue biclique exclusion and the
finite density bound force at least half the edges of that rectangle red.
The simultaneous good sampling event can be fixed before the witnesses.
-/

open Finset SimpleGraph SteinerDensifierIncidence SteinerDensifierRectangles
open SteinerLayerMultiplicity SteinerLayerCoupling SteinerBicliqueDensity
open scoped Classical BigOperators

namespace SteinerDensifierNiceLayer

variable {V I J : Type*}

/-- Members of one densifier class and the label of their containing block. -/
structure Class (V J : Type*) where
  members : Finset (Finset V)
  parent : Finset V → J

structure Class.Valid (D : Class V J) (blocks : J → Finset V) (labels : Finset J)
    (n C' : ℕ) (γ : ℝ) : Prop where
  disjoint : (D.members : Set (Finset V)).PairwiseDisjoint id
  uniform : ∀ a ∈ D.members, a.card = C'
  unionSize : ((D.members.biUnion id).card : ℝ) = γ*n
  parent_mem : ∀ a ∈ D.members, D.parent a ∈ labels ∧ a ⊆ blocks (D.parent a)

def Class.Frequent (D : Class V J) (U : Finset V) (m : ℕ) (β : ℝ) : Prop :=
  β*m ≤ ((U ∩ D.members.biUnion id).card : ℝ)

/-- Two class witnesses for a nice layer. The blue-rectangle exclusion is
required only for pairs whose distinct parent blocks were activated. -/
def NiceLayer (B : I → J → Finset V) (labels : I → Finset J) (A : Finset (I × Finset J))
    (i : I) (R : SimpleGraph V) (U W : Finset V) (n m C' s : ℕ) (β γ : ℝ) : Prop :=
  ∃ D E : Class V J, D.Valid (B i) (labels i) n C' γ ∧ E.Valid (B i) (labels i) n C' γ ∧
    D.Frequent U m β ∧ E.Frequent W m β ∧
    ∀ a∈D.members, ∀ b∈E.members, D.parent a ≠ E.parent b → (i,{D.parent a,E.parent b}) ∈ A →
      NoBlueBiclique R.Adj a b s

/-- The good outcome for the same family of cuts used in `SteinerDensifierLower.failureMass`. -/
def GoodSample [Fintype V] (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (p β : ℝ) (m : ℕ) (A : Finset (I × Finset J)) : Prop :=
  ¬ ∃ i ∈ L, ∃ U W : Finset V, Disjoint U W ∧
      SteinerDensifierLower.Qualifies B labels i β m U W ∧ SteinerDensifierLower.Bad B p β m i U W A

theorem no_blue_mono {R : V → V → Prop} {U W X Y : Finset V} {s : ℕ}
    (free : NoBlueBiclique R X Y s) (subU : U ⊆ X) (subW : W ⊆ Y) :
    NoBlueBiclique R U W s := by
  rintro ⟨a,ha,b,hb,ca,cb,blue⟩
  exact free ⟨a,ha.trans subU,b,hb.trans subW,ca,cb,blue⟩

/-- The union of the substantial slices of a frequent class supplies a
qualifying side of the covered-cut event. -/
theorem rich_side (D : Class V J) (blocks : J → Finset V) (labels : Finset J)
    (U : Finset V) {n m t C' : ℕ} (ht : 0 < t) (cm : U.card = m)
    {α γ β : ℝ} (ha : 0 < α) (hg : 0 ≤ γ) (beta : β = γ/(3*α))
    (scale : (t:ℝ)*m = α*n) (valid : D.Valid blocks labels n C' γ) (freq : D.Frequent U m β) :
    let level := (C':ℝ)/(12*t)
    let T := (frequent D.members id U level).biUnion (fun a => U ∩ a)
    T ⊆ U ∧ T ⊆ labels.biUnion blocks ∧ β*m/2 ≤ (T.card : ℝ) := by
  let level := (C':ℝ)/(12*t)
  have hc : (t:ℝ)*U.card = α*n := by rw [cm,scale]
  have meets : (γ/(3*α))*U.card ≤ ((U ∩ D.members.biUnion id).card:ℝ) := by
    rw [← beta,cm]
    exact freq
  have count := claim5 D.members id U valid.disjoint ht valid.uniform ha hg hc valid.unionSize meets
  dsimp only
  constructor
  · intro x hx
    obtain ⟨a,_,h⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp h).1
  constructor
  · intro x hx
    obtain ⟨a,ha',h⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨parent,inside⟩ := valid.parent_mem a (Finset.mem_filter.mp ha').1
    exact Finset.mem_biUnion.mpr ⟨D.parent a,parent,inside (Finset.mem_inter.mp h).2⟩
  · calc
      β*(m:ℝ)/2 = (γ/(3*α))*U.card/2 := by rw [beta,cm]
      _ ≤ ((richVertices D.members id U level).card:ℝ) := count
      _ = _ := congrArg (fun Z : Finset V => (Z.card : ℝ)) (rich_union D.members id U level).symm

/-- A fixed sampling threshold may be smaller than the incidence threshold
of the chosen partition. Each nice layer still contributes the edge bound
at that fixed sampling threshold. -/
theorem nice_layer_cut_at [Fintype V] (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i∈L, ((labels i : Finset J):Set J).PairwiseDisjoint (B i))
    (A : Finset (I × Finset J)) (sub : A ⊆ cells L labels) (i : I) (hi : i∈L)
    (R : SimpleGraph V) (U W : Finset V) (disj : Disjoint U W)
    {n m t C' s : ℕ} (hmU : U.card = m) (hmW : W.card = m) (ht : 0 < t) (hs : 0 < s)
    (room : (threshold s : ℝ) ≤ (C':ℝ)/(12*t))
    {p α γ β : ℝ} (ha : 0 < α) (hg : 0 ≤ γ) (beta : β = γ/(3*α))
    (scale : (t:ℝ)*m = α*n) (nice : NiceLayer B labels A i R U W n m C' s β γ)
    {βCut : ℝ} (cut_le : βCut ≤ β)
    (sample : GoodSample B L labels p βCut m A) :
    βCut^2*(m:ℝ)^2*p/32 ≤ (((R ⊓ layerGraph B A i).interedges U W).card:ℝ) := by
  obtain ⟨D,E,vd,ve,fd,fe,free⟩ := nice
  let c := (C':ℝ)/(12*t)
  let S := frequent D.members id U c
  let T := frequent E.members id W c
  let X (a : Finset V) := U ∩ a
  let Y (b : Finset V) := W ∩ b
  obtain ⟨sx,cx,lx⟩ := rich_side D (B i) (labels i) U ht hmU ha hg beta scale vd fd
  obtain ⟨sy,cy,ly⟩ := rich_side E (B i) (labels i) W ht hmW ha hg beta scale ve fe
  have enough : βCut * (m : ℝ) / 2 ≤ β * (m : ℝ) / 2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cut_le (Nat.cast_nonneg m)) (by norm_num)
  have bad : ¬ SteinerDensifierLower.Bad B p βCut m i (S.biUnion X) (T.biUnion Y) A :=
    fun h => sample ⟨i,hi,S.biUnion X,T.biUnion Y,disj.mono sx sy,⟨cx,cy,enough.trans lx,enough.trans ly⟩,h⟩
  refine red_layer_cut B L labels matching A sub i hi R U W S T X Y D.parent E.parent
      (rich_disjoint D.members id U c vd.disjoint) (rich_disjoint E.members id W c ve.disjoint) ?_ ?_ sx sy p βCut m bad ?_
  · intro a ha'
    have h := vd.parent_mem a (Finset.mem_filter.mp ha').1
    exact ⟨h.1,Finset.inter_subset_right.trans h.2⟩
  · intro b hb'
    have h := ve.parent_mem b (Finset.mem_filter.mp hb').1
    exact ⟨h.1,Finset.inter_subset_right.trans h.2⟩
  · intro a ha' b hb' ne on
    have ax : (threshold s : ℝ) ≤ (X a).card := room.trans (rich_size (X := id) (U := U) (t := c) (S := D.members) (a := a) ha')
    have by' : (threshold s : ℝ) ≤ (Y b).card := room.trans (rich_size (X := id) (U := W) (t := c) (S := E.members) (a := b) hb')
    have omitBlue := free a (Finset.mem_filter.mp ha').1 b (Finset.mem_filter.mp hb').1 ne on
    apply graph_red_half R (X a) (Y b) s hs (Nat.cast_le.mp ax) (Nat.cast_le.mp by')
    exact no_blue_mono omitBlue Finset.inter_subset_right Finset.inter_subset_right


/-- The incidence and sampling thresholds agree in the paper's formulation. -/
theorem nice_layer_cut [Fintype V] (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i∈L, ((labels i : Finset J):Set J).PairwiseDisjoint (B i))
    (A : Finset (I × Finset J)) (sub : A ⊆ cells L labels) (i : I) (hi : i∈L)
    (R : SimpleGraph V) (U W : Finset V) (disj : Disjoint U W)
    {n m t C' s : ℕ} (hmU : U.card = m) (hmW : W.card = m) (ht : 0 < t) (hs : 0 < s)
    (room : (threshold s : ℝ) ≤ (C':ℝ)/(12*t))
    {p α γ β : ℝ} (ha : 0 < α) (hg : 0 ≤ γ) (beta : β = γ/(3*α))
    (scale : (t:ℝ)*m = α*n) (nice : NiceLayer B labels A i R U W n m C' s β γ)
    (sample : GoodSample B L labels p β m A) :
    β^2*(m:ℝ)^2*p/32 ≤ (((R ⊓ layerGraph B A i).interedges U W).card:ℝ) :=
  nice_layer_cut_at B L labels matching A sub i hi R U W disj hmU hmW ht hs room
    ha hg beta scale nice le_rfl sample

end SteinerDensifierNiceLayer
