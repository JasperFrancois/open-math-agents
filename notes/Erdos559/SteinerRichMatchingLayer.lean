import notes.Erdos559.SteinerDensifierAlternative
import notes.Erdos559.SteinerDensifierIncidence
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Rich blocks in a nearly covering matching layer

The counting and rounding estimates in Proposition 6.7 of Draganić and
Petrova, *Size-Ramsey numbers of graphs with maximum degree three*
(https://arxiv.org/abs/2207.05048).
-/

open Finset
open scoped BigOperators Classical

namespace SteinerRichMatchingLayer

variable {V I : Type*}

noncomputable def rich (J : Finset I) (W : I → Finset V) (S : Finset V)
    (γ : ℝ) (C : ℕ) : Finset I :=
  SteinerDensifierIncidence.frequent J W S (γ * C / 8)

theorem mem_rich {J : Finset I} {W : I → Finset V} {S : Finset V} {γ : ℝ} {C : ℕ}
    {i : I} : i ∈ rich J W S γ C ↔ i ∈ J ∧ γ * C / 8 ≤ ((S ∩ W i).card : ℝ) :=
  Finset.mem_filter

theorem rich_count [Fintype V] (J : Finset I) (W : I → Finset V) (S : Finset V)
    (γ : ℝ) (C : ℕ) (hγ : 0 ≤ γ) (disj : (J : Set I).PairwiseDisjoint W)
    (size : ∀ i ∈ J, (W i).card = C)
    (loss : ((Finset.univ \ J.biUnion W).card : ℝ) ≤ γ * Fintype.card V / 4)
    (dense : γ * Fintype.card V ≤ (S.card : ℝ)) :
    γ * Fintype.card V ≤ 2 * C * (rich J W S γ C).card := by
  let G := rich J W S γ C
  have sub : G ⊆ J := fun _ h => (mem_rich.mp h).1
  have count (K : Finset I) (hk : K ⊆ J) : (K.biUnion W).card = K.card * C := by
    rw [Finset.card_biUnion (fun _ hi _ hj ne => disj (hk hi) (hk hj) ne)]
    rw [Finset.sum_congr rfl fun i hi => size i (hk hi)]
    simp
  have budget : (J.card : ℝ) * C ≤ Fintype.card V := by
    exact_mod_cast (count J Finset.Subset.rfl).symm.le.trans (Finset.card_le_univ _)
  have miss : ((S \ J.biUnion W).card : ℝ) ≤ ((Finset.univ \ J.biUnion W).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ S))
  have split : ((S \ J.biUnion W).card : ℝ) + ((S ∩ J.biUnion W).card : ℝ) = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter S (J.biUnion W)
  have light := SteinerDensifierIncidence.light_loss J W S disj
    (show 0 ≤ γ * C / 8 by positivity)
  have good : (SteinerDensifierIncidence.richVertices J W S (γ * C / 8)).card ≤ G.card * C :=
    (Finset.card_le_card Finset.inter_subset_right).trans (count G sub).le
  have good' : ((SteinerDensifierIncidence.richVertices J W S (γ * C / 8)).card : ℝ) ≤
      (G.card : ℝ) * C := by exact_mod_cast good
  have light' : (J.card : ℝ) * (γ * C / 8) ≤ γ * Fintype.card V / 8 := by
    calc
      _ = γ * ((J.card : ℝ) * C) / 8 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left budget hγ) (by norm_num)
  change γ * Fintype.card V ≤ 2 * C * G.card
  have nonneg : 0 ≤ γ * (Fintype.card V : ℝ) := by positivity
  linarith

noncomputable def packingSize (ρ : ℝ) (C c : ℕ) : ℕ := ⌊ρ * C / c⌋₊

theorem packingSize_bounds {ρ : ℝ} {C c : ℕ} (hρ : 0 ≤ ρ) (hc : 0 < c)
    (room : 2 * c ≤ ρ * C) :
    (packingSize ρ C c : ℝ) * c ≤ ρ * C ∧ ρ * C ≤ 2 * c * packingSize ρ C c := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have nonneg : 0 ≤ ρ * C / c := by positivity
  have hfloor : (packingSize ρ C c : ℝ) ≤ ρ * C / c := Nat.floor_le nonneg
  have lower : ρ * C / c < (packingSize ρ C c : ℝ) + 1 := Nat.lt_floor_add_one _
  have floorpos : (1 : ℝ) ≤ packingSize ρ C c := by
    exact_mod_cast Nat.le_floor (n := 1) (a := ρ * C / c)
      ((le_div_iff₀ hc').2 (by push_cast; linarith))
  refine ⟨(le_div_iff₀ hc').1 hfloor, ?_⟩
  have lt := (div_lt_iff₀ hc').1 lower
  have floorpos' := mul_le_mul_of_nonneg_right floorpos hc'.le
  nlinarith only [lt, floorpos']

/-- Apply the finite packing dichotomy to the rich slices of a dense test set. -/
theorem alternative {A : Type} [Fintype A] [Fintype V] (T : SimpleGraph A)
    (tree : T.IsTree) (r : A) (B : SimpleGraph V) (J : Finset I) (W : I → Finset V)
    (S : Finset V) (γ ρ : ℝ) (C c k D n q : ℕ)
    (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hC : 0 < C) (hc : 0 < c)
    (hD : 0 < D) (hn : 0 < n) (hq : 0 < q)
    (disj : (J : Set I).PairwiseDisjoint W) (size : ∀ i ∈ J, (W i).card = C)
    (loss : ((Finset.univ \ J.biUnion W).card : ℝ) ≤ γ * Fintype.card V / 4)
    (dense : γ * Fintype.card V ≤ (S.card : ℝ))
    (degree : ∀ a, T.degree a ≤ D) (order : Fintype.card A ≤ n)
    (room : (D + D^2) * k ≤ c) (packRoom : 2 * c ≤ ρ * C)
    (mass : 160 * (n : ℝ) * D^2 * q * c ≤ γ * ρ * Fintype.card V)
    (exclude : ¬ (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained B) :
    (∃ d : SteinerDensifierAlternative.Densifier B S c ((D+D^2)*k) q,
      (∀ U ∈ d.pool, ∃ i ∈ rich J W S γ C, U ⊆ S ∩ W i) ∧
      ∀ i, γ * ρ * Fintype.card V ≤ 40 * (D : ℝ)^2 * q * ((d.groups i).biUnion id).card) ∨
    (∃ K ⊆ rich J W S γ C, γ * Fintype.card V ≤ 4 * C * K.card ∧
      ∀ i ∈ K, ∃ Z ⊆ S ∩ W i, (Z.card : ℝ) ≤ ρ * C ∧
        ¬∃ U ⊆ (S ∩ W i) \ Z, U.card = c ∧ B.IsClique (U : Set V)) := by
  let G := rich J W S γ C
  let p := packingSize ρ C c
  have large : γ * Fintype.card V ≤ 2 * (C : ℝ) * G.card :=
    rich_count J W S γ C hγ disj size loss dense
  have sliced : (G : Set I).PairwiseDisjoint (fun i => S ∩ W i) := by
    intro i hi j hj ne
    exact (disj (mem_rich.mp hi).1 (mem_rich.mp hj).1 ne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  obtain ⟨floor_le, le_floor⟩ := packingSize_bounds hρ hc packRoom
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have prod : γ * ρ * (Fintype.card V : ℝ) ≤ 4 * c * p * G.card := by
    apply le_of_mul_le_mul_right _ hC'
    have h := mul_le_mul large le_floor (by positivity) (by positivity)
    convert h using 1 <;> ring
  have enough : 2 * (20 * n * D^2 * q) ≤ p * G.card := by
    have h : (40 : ℝ) * n * D^2 * q ≤ (p : ℝ) * G.card := by
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 4 * c by positivity)
      convert mass.trans prod using 1 <;> ring
    rw [show 2 * (20 * n * D^2 * q) = 40 * n * D^2 * q by ring]
    exact_mod_cast h
  rcases SteinerDensifierAlternative.in_layer T tree r B G (fun i => S ∩ W i) sliced
    c k D n q p hc hD hn hq degree order room enough exclude with good | bad
  · obtain ⟨d, parents, group⟩ := good
    have ambient : G.biUnion (fun i => S ∩ W i) ⊆ S :=
      Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left
    let e : SteinerDensifierAlternative.Densifier B S c ((D+D^2)*k) q := {
      pool := d.pool
      packed := ⟨fun U hU => ⟨(d.packed.1 U hU).1.trans ambient, (d.packed.1 U hU).2⟩, d.packed.2⟩
      groups := d.groups
      sub := d.sub
      across := d.across
    }
    refine Or.inl ⟨e, parents, fun i => ?_⟩
    have h : (p : ℝ) * G.card ≤ 2 * (5 * (D : ℝ)^2 * q * (d.groups i).card) := by
      exact_mod_cast group i
    change γ * ρ * Fintype.card V ≤ 40 * (D : ℝ)^2 * q * ((d.groups i).biUnion id).card
    rw [SteinerDensifierAlternative.group_union_card d i, Nat.cast_mul]
    refine prod.trans ?_
    convert mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 4 * c by positivity) using 1 <;> ring
  · obtain ⟨K, sub, many, cuts⟩ := bad
    have many' : (G.card : ℝ) ≤ 2 * K.card := by exact_mod_cast many
    refine Or.inr ⟨K, sub, large.trans ?_, fun i hi => ?_⟩
    · convert mul_le_mul_of_nonneg_left many' (show (0 : ℝ) ≤ 2 * C by positivity) using 1
      ring
    · obtain ⟨Z, subZ, sizeZ, free⟩ := cuts i hi
      have sizeZ' : (Z.card : ℝ) ≤ (p : ℝ) * c := by exact_mod_cast sizeZ
      exact ⟨Z, subZ, sizeZ'.trans floor_le, free⟩

/-- A common class size preserves each piece's placement in its source block. -/
theorem trim_of_mass {B : SimpleGraph V} {S : Finset V} {c s q m : ℕ}
    (d : SteinerDensifierAlternative.Densifier B S c s q) (hc : 0 < c)
    {mass : ℝ} (enough : (m : ℝ) * c ≤ mass)
    (large : ∀ i, mass ≤ ((d.groups i).biUnion id).card) :
    ∃ e : SteinerDensifierAlternative.Densifier B S c s q, e.pool = d.pool ∧
      ∀ i, e.groups i ⊆ d.groups i ∧ (e.groups i).card = m ∧
        ((e.groups i).biUnion id).card = m * c := by
  apply SteinerDensifierAlternative.trim_uniform d m
  intro i
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h := enough.trans (large i)
  rw [SteinerDensifierAlternative.group_union_card, Nat.cast_mul] at h
  exact_mod_cast le_of_mul_le_mul_right h hc'

/-- Choose at least half the layers with the same outcome, retaining the
local witnesses for every chosen index. -/
theorem matching_majority (L : Finset I) (P Q : I → Prop)
    (cases : ∀ i ∈ L, P i ∨ Q i) :
    (∃ G ⊆ L, L.card ≤ 2 * G.card ∧ ∀ i ∈ G, P i) ∨
    (∃ G ⊆ L, L.card ≤ 2 * G.card ∧ ∀ i ∈ G, Q i) := by
  let G := L.filter P
  let H := L.filter fun i => ¬ P i
  have part : G.card + H.card = L.card := Finset.card_filter_add_card_filter_not _
  by_cases many : L.card ≤ 2 * G.card
  · exact Or.inl ⟨G, Finset.filter_subset .., many, fun _ hi => (Finset.mem_filter.mp hi).2⟩
  · exact Or.inr ⟨H, Finset.filter_subset .., by omega, fun i hi => by
      obtain ⟨hL, hP⟩ := Finset.mem_filter.mp hi
      exact (cases i hL).resolve_left hP⟩

end SteinerRichMatchingLayer
