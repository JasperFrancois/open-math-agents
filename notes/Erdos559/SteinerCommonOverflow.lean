import notes.Erdos559.SteinerCommonUniform
import notes.Erdos559.SteinerAnchorPacking

/-!
# Controlling overflow in the staged embedding

An occupied vertex in a later bank has a pair of anchors whose previous
candidate set was exhausted. A disjoint sample of these anchor pairs
forces many occupied vertices in the previous bank by common-neighborhood
concentration. This is the counting step of Lemma 4.1.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerCommonNeighborhoods

variable {V I : Type*}

noncomputable def common [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset V :=
  Finset.univ.filter fun x => ∀ y ∈ S, G.Adj x y

theorem mem_common [Fintype V] (G : SimpleGraph V) (S : Finset V) {x : V} :
    x ∈ common G S ↔ ∀ y ∈ S, G.Adj x y := by simp [common]

theorem total_image [Fintype V] (G : SimpleGraph V) (J : Finset I) (anchor : I → Finset V) :
    total G (J.image anchor) = J.biUnion (fun i => common G (anchor i)) := by
  ext x
  rw [total_iff,Finset.mem_biUnion]
  constructor
  · rintro ⟨S,hS,h⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hS
    exact ⟨i,hi,(mem_common G _).mpr h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨anchor i,Finset.mem_image_of_mem anchor hi,(mem_common G _).mp h⟩

theorem total_singleton [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    total G {S} = common G S := by
  ext x
  simp only [total_iff,Finset.mem_singleton,exists_eq_left,mem_common]

set_option maxHeartbeats 850000 in
theorem overflow_size [Fintype V] (A : Finset (Sym2 V)) {p δ η : ℝ}
    (margin : 2*δ ≤ η) (good : Uniform 2 p δ A)
    (U : Finset I) (anchor : I → Finset V) (candidates : I → Finset V)
    (used : Finset V) (Δ : ℕ) (size : ∀ i ∈ U, (anchor i).card = 2)
    (multiplicity : ∀ x : V, (U.filter fun i => x ∈ anchor i).card ≤ Δ)
    (few : (U.card : ℝ)*p^2 ≤ δ/4)
    (exhausted : ∀ i ∈ U, candidates i ⊆ used)
    (attached : ∀ i ∈ U, candidates i ⊆ common (fromEdgeSet (A : Set (Sym2 V))) (anchor i))
    (large : ∀ i ∈ U, η*(Fintype.card V : ℝ)*p^2 ≤ (candidates i).card) :
    (U.card : ℝ)*(η-2*δ)*Fintype.card V*p^2 ≤ 2*(Δ : ℝ)*used.card := by
  let G := fromEdgeSet (A : Set (Sym2 V))
  let M := (Fintype.card V : ℝ)*p^2
  obtain ⟨J,sub,pairwise,big⟩ :=
    SteinerAnchorPacking.disjoint_subfamily U anchor 2 Δ (fun i hi => (size i hi).le)
      (fun i hi => Finset.card_pos.mp (by rw [size i hi]; decide)) multiplicity
  let F := J.image anchor
  have families : (F : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT diff
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hT
    exact pairwise hi hj (fun e => diff (congrArg anchor e))
  have card : F.card = J.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj eq
    by_contra ne
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [size i (sub hi)]; decide)
    exact Finset.disjoint_left.mp (pairwise hi hj ne) hx (eq ▸ hx)
  have length (S : Finset V) (hS : S ∈ F) : S.card = 2 := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hS
    exact size i (sub hi)
  have msmall : (F.card : ℝ)*p^2 ≤ δ/4 := by
    rw [card]
    have n : (J.card : ℝ) ≤ U.card := by exact_mod_cast Finset.card_le_card sub
    exact (mul_le_mul_of_nonneg_right n (sq_nonneg p)).trans few
  have union : (J.card : ℝ)*((1-δ)*M) ≤
      ((J.biUnion fun i => common G (anchor i)).card : ℝ) := by
    have low := le_of_not_gt (not_or.mp (good F families length msmall)).1
    rw [← total_image G J anchor]
    change (1-δ)*((F.card : ℝ)*Fintype.card V*p^2) ≤ (total G F).card at low
    rw [card] at low
    dsimp [M]
    linarith only [low]
  have upper (i : I) (hi : i ∈ J) : ((common G (anchor i)).card : ℝ) ≤ (1+δ)*M := by
    have Upos : (1 : ℝ) ≤ U.card := by exact_mod_cast Finset.card_pos.mpr ⟨i,sub hi⟩
    have atMost : (({anchor i} : Finset (Finset V)).card : ℝ)*p^2 ≤ δ/4 := by
      simpa only [Finset.card_singleton,Nat.cast_one] using (mul_le_mul_of_nonneg_right Upos (sq_nonneg p)).trans few
    have one : (({anchor i} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id :=
      fun _ hs _ ht ne => (ne ((Finset.mem_singleton.mp hs).trans (Finset.mem_singleton.mp ht).symm)).elim
    have r := le_of_not_gt (not_or.mp (good {anchor i} one
      (fun S hS => (Finset.mem_singleton.mp hS).symm ▸ size i (sub hi)) atMost)).2
    change ((total G {anchor i}).card : ℝ) ≤ (1+δ)*((({anchor i} : Finset (Finset V)).card : ℝ)*
      Fintype.card V*p^2) at r
    rw [total_singleton,Finset.card_singleton,Nat.cast_one,one_mul] at r
    simpa only [M,mul_assoc] using r
  have usedLow := SteinerAnchorPacking.occupied_bound J (fun i => common G (anchor i)) candidates used
    (fun i hi => attached i (sub hi)) (fun i hi => exhausted i (sub hi))
    (fun i hi => by simpa only [M,mul_assoc] using large i (sub hi)) upper union
  have packed : (U.card : ℝ) ≤ 2*(Δ : ℝ)*J.card := by exact_mod_cast big
  have nonneg : 0 ≤ (η-2*δ)*M := mul_nonneg (sub_nonneg.mpr margin) (by dsimp [M]; positivity)
  have step := mul_le_mul_of_nonneg_right packed nonneg
  have count := mul_le_mul_of_nonneg_left usedLow (show 0 ≤ 2*(Δ : ℝ) by positivity)
  dsimp [M] at step count
  nlinarith only [step,count]

/-- A proposed overflow threshold can be tested after taking exactly that
many indices. This avoids applying concentration to a large family. -/
theorem overflow_below [Fintype V] (A : Finset (Sym2 V)) {p δ η : ℝ}
    (margin : 2*δ ≤ η) (good : Uniform 2 p δ A)
    (U : Finset I) (anchor : I → Finset V) (candidates : I → Finset V)
    (used : Finset V) (Δ limit : ℕ) (size : ∀ i ∈ U, (anchor i).card = 2)
    (multiplicity : ∀ x : V, (U.filter fun i => x ∈ anchor i).card ≤ Δ)
    (few : (limit : ℝ)*p^2 ≤ δ/4)
    (exhausted : ∀ i ∈ U, candidates i ⊆ used)
    (attached : ∀ i ∈ U, candidates i ⊆ common (fromEdgeSet (A : Set (Sym2 V))) (anchor i))
    (large : ∀ i ∈ U, η*(Fintype.card V : ℝ)*p^2 ≤ (candidates i).card)
    (enough : 2*(Δ : ℝ)*used.card < (limit : ℝ)*(η-2*δ)*Fintype.card V*p^2) :
    U.card < limit := by
  by_contra! h
  obtain ⟨J,sub,card⟩ := Finset.exists_subset_card_eq h
  have mult (x : V) : (J.filter fun i => x ∈ anchor i).card ≤ Δ :=
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (multiplicity x)
  have lower := overflow_size A margin good J anchor candidates used Δ
    (fun i hi => size i (sub hi)) mult (card.symm ▸ few) (fun i hi => exhausted i (sub hi))
    (fun i hi => attached i (sub hi)) (fun i hi => large i (sub hi))
  rw [card] at lower
  exact (not_lt_of_ge lower) enough

end SteinerCommonNeighborhoods
