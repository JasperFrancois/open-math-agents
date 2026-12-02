import notes.Erdos559.SteinerRichMatchingLayer

/-!
# Uniform alternatives across matching layers

The matching-layer output of Proposition 6.7. The densifier branch
supplies the witnesses, parent blocks, and uniform class counts used in
Lemma 5.22. The deletion branch keeps individual cuts in the test set.
-/

open Finset
open scoped Classical

namespace SteinerMatchingLayerAlternatives

open SteinerRichMatchingLayer SteinerDensifierAlternative

variable {V I J : Type*}

theorem uniform {A : Type} [Fintype A] [Fintype V] (T : SimpleGraph A)
    (tree : T.IsTree) (root : A) (B : SimpleGraph V)
    (L : Finset I) (labels : I → Finset J) (W : I → J → Finset V)
    (S : Finset V) (γ ρ : ℝ) (C c k D n q m : ℕ)
    (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hC : 0 < C) (hc : 0 < c)
    (hD : 0 < D) (hn : 0 < n) (hq : 0 < q)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint (W i))
    (size : ∀ i ∈ L, ∀ j ∈ labels i, (W i j).card = C)
    (loss : ∀ i ∈ L,
      ((Finset.univ \ (labels i).biUnion (W i)).card : ℝ) ≤ γ * Fintype.card V / 4)
    (dense : γ * Fintype.card V ≤ (S.card : ℝ))
    (degree : ∀ a, T.degree a ≤ D) (order : Fintype.card A ≤ n)
    (room : (D + D^2) * k ≤ c) (packRoom : 2 * c ≤ ρ * C)
    (mass : 160 * (n : ℝ) * D^2 * q * c ≤ γ * ρ * Fintype.card V)
    (groupRoom : 40 * (D : ℝ)^2 * q * (m * c : ℕ) ≤ γ * ρ * Fintype.card V)
    (exclude : ¬ (SteinerCubeTransfer.cliqueBlowup T (Fin k)).IsContained B) :
    (∃ (G : Finset I), G ⊆ L ∧ L.card ≤ 2 * G.card ∧
      ∃ data : ↥G → Densifier B S c ((D+D^2)*k) q,
        (∀ i, ∀ U ∈ (data i).pool, ∃ j ∈ labels i.val, U ⊆ W i.val j) ∧
        ∀ i j, ((data i).groups j).card = m) ∨
    (∃ G ⊆ L, L.card ≤ 2 * G.card ∧ ∀ i ∈ G,
      ∃ K ⊆ rich (labels i) (W i) S γ C, γ * Fintype.card V ≤ 4 * C * K.card ∧
        ∀ j ∈ K, ∃ Z ⊆ S ∩ W i j, (Z.card : ℝ) ≤ ρ * C ∧
          ¬∃ U ⊆ (S ∩ W i j) \ Z, U.card = c ∧ B.IsClique (U : Set V)) := by
  let P (i : I) := ∃ d : Densifier B S c ((D+D^2)*k) q,
    (∀ U ∈ d.pool, ∃ j ∈ labels i, U ⊆ W i j) ∧ ∀ j, (d.groups j).card = m
  let Q (i : I) := ∃ K ⊆ rich (labels i) (W i) S γ C,
    γ * Fintype.card V ≤ 4 * C * K.card ∧
      ∀ j ∈ K, ∃ Z ⊆ S ∩ W i j, (Z.card : ℝ) ≤ ρ * C ∧
        ¬∃ U ⊆ (S ∩ W i j) \ Z, U.card = c ∧ B.IsClique (U : Set V)
  have both (i : I) (hi : i ∈ L) : P i ∨ Q i := by
    rcases alternative T tree root B (labels i) (W i) S γ ρ C c k D n q
      hγ hρ hC hc hD hn hq (matching i hi) (size i hi) (loss i hi) dense degree order
      room packRoom mass exclude with ⟨d, parents, group⟩ | cuts
    · have large (j : Fin q) : (m : ℝ) * c ≤ ((d.groups j).biUnion id).card := by
        apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 40 * (D : ℝ)^2 * q by positivity)
        rw [← Nat.cast_mul]
        exact groupRoom.trans (group j)
      obtain ⟨e, pool, counts⟩ := trim_of_mass d hc (le_refl ((m : ℝ) * c)) large
      refine Or.inl ⟨e, ?_, fun j => (counts j).2.1⟩
      intro U hU
      rw [pool] at hU
      obtain ⟨j, hj, sub⟩ := parents U hU
      exact ⟨j, (mem_rich.mp hj).1, sub.trans Finset.inter_subset_right⟩
    · exact Or.inr cuts
  rcases matching_majority L P Q both with ⟨G, sub, many, gd⟩ | cuts
  · choose data parents counts using fun i : ↥G => gd i.val i.property
    exact Or.inl ⟨G, sub, many, data, parents, counts⟩
  · exact Or.inr cuts

/-- Collect whole-block trims across the deletion layers. Keeping each trim
before restriction to the test set allows the same witness to be used in
the block sampling argument. -/
theorem deletion_trims [Fintype V] (B R : SimpleGraph V)
    (G : Finset I) (labels : I → Finset J) (W : J → Finset V)
    (S : Finset V) (γ ρ : ℝ) (C c : ℕ)
    (apart : (G : Set I).PairwiseDisjoint labels) (small : ρ ≤ γ / 16)
    (colored : ∀ i ∈ G, ∀ j ∈ labels i, ∀ ⦃x y⦄, x ∈ W j → y ∈ W j →
      x ≠ y → R.Adj x y ∨ B.Adj x y)
    (cuts : ∀ i ∈ G, ∃ K ⊆ rich (labels i) W S γ C,
      γ * Fintype.card V ≤ 4 * C * K.card ∧
        ∀ j ∈ K, ∃ Z ⊆ S ∩ W j, (Z.card : ℝ) ≤ ρ * C ∧
          ¬∃ U ⊆ (S ∩ W j) \ Z, U.card = c ∧ B.IsClique (U : Set V)) :
    ∃ blocks ⊆ G.biUnion labels, (G.card : ℝ) * (γ * Fintype.card V) ≤ 4 * C * blocks.card ∧
      ∃ trim : J → Finset V, ∀ j ∈ blocks, trim j ⊆ W j ∧
        (((W j) \ trim j).card : ℝ) ≤ ρ * C ∧
        γ * C / 16 ≤ ((S ∩ trim j).card : ℝ) ∧ Rᶜ.CliqueFreeOn (↑(S ∩ trim j) : Set V) c := by
  choose K incl enough trim using fun i : ↥G => cuts i.val i.property
  let J₀ : Finset ↥G := Finset.univ
  let blocks := J₀.biUnion K
  have within {i : ↥G} {j} (hj : j ∈ K i) : j ∈ labels i.val := (mem_rich.mp (incl i hj)).1
  have kd : (J₀ : Set ↥G).PairwiseDisjoint K := by
    intro i _ j _ ne
    exact (apart i.property j.property (fun e => ne (Subtype.ext e))).mono
      (fun _ h => within h) (fun _ h => within h)
  have size : (G.card : ℝ) * (γ * Fintype.card V) ≤ 4 * C * blocks.card := by
    calc
      _ = ∑ i ∈ J₀, γ * (Fintype.card V : ℝ) := by simp [J₀]
      _ ≤ ∑ i ∈ J₀, 4 * C * ((K i).card : ℝ) := Finset.sum_le_sum fun i _ => enough i
      _ = _ := by rw [← Finset.mul_sum, Finset.card_biUnion kd, Nat.cast_sum]
  have area : blocks ⊆ G.biUnion labels := by
    intro j hj
    obtain ⟨i, _, hj⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_biUnion.mpr ⟨i.val, i.property, within hj⟩
  have existsTrim (j : J) : ∃ F : Finset V, j ∈ blocks → F ⊆ W j ∧
      (((W j) \ F).card : ℝ) ≤ ρ * C ∧
      γ * C / 16 ≤ ((S ∩ F).card : ℝ) ∧ Rᶜ.CliqueFreeOn (↑(S ∩ F) : Set V) c := by
    by_cases hj : j ∈ blocks
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨Z, sub, bound, free⟩ := trim i j hi
      let U := (S ∩ W j) \ Z
      have uSub : U ⊆ S ∩ W j := Finset.sdiff_subset
      have balance : (U.card : ℝ) + Z.card = (S ∩ W j).card := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
      have richSize := (mem_rich.mp (incl i hi)).2
      have shrunk : ρ * C ≤ γ * C / 16 := by
        simpa only [div_mul_eq_mul_div] using
          mul_le_mul_of_nonneg_right small (show (0 : ℝ) ≤ C by positivity)
      let F := W j \ Z
      have removed : W j \ F ⊆ Z := by
        intro x hx
        by_contra hn
        obtain ⟨inW, outside⟩ := Finset.mem_sdiff.mp hx
        exact outside (Finset.mem_sdiff.mpr ⟨inW, hn⟩)
      have removedSize : (((W j) \ F).card : ℝ) ≤ (Z.card : ℝ) := by
        exact_mod_cast Finset.card_le_card removed
      have coreEq : S ∩ F = U := by
        ext x
        simp only [F, U, Finset.mem_inter, Finset.mem_sdiff, and_assoc]
      refine ⟨F, fun _ => ⟨Finset.sdiff_subset, removedSize.trans bound, ?_⟩⟩
      rw [coreEq]
      refine ⟨by linarith, ?_⟩
      intro A hA clique
      apply free
      refine ⟨A, fun _ h => hA h, clique.2, ?_⟩
      intro x hx y hy ne
      exact (colored i.val i.property j (within hi)
        (Finset.inter_subset_right (uSub (hA hx))) (Finset.inter_subset_right (uSub (hA hy))) ne)
        |>.resolve_left (((R.compl_adj x y).mp (clique.1 hx hy ne)).2)
    · exact ⟨∅, fun h => (hj h).elim⟩
  choose F props using existsTrim
  exact ⟨blocks, area, size, F, props⟩

/-- The portions of the trimmed blocks inside the test set. -/
theorem deletion_cores [Fintype V] (B R : SimpleGraph V)
    (G : Finset I) (labels : I → Finset J) (W : J → Finset V)
    (S : Finset V) (γ ρ : ℝ) (C c : ℕ)
    (apart : (G : Set I).PairwiseDisjoint labels) (small : ρ ≤ γ / 16)
    (colored : ∀ i ∈ G, ∀ j ∈ labels i, ∀ ⦃x y⦄, x ∈ W j → y ∈ W j →
      x ≠ y → R.Adj x y ∨ B.Adj x y)
    (cuts : ∀ i ∈ G, ∃ K ⊆ rich (labels i) W S γ C,
      γ * Fintype.card V ≤ 4 * C * K.card ∧
        ∀ j ∈ K, ∃ Z ⊆ S ∩ W j, (Z.card : ℝ) ≤ ρ * C ∧
          ¬∃ U ⊆ (S ∩ W j) \ Z, U.card = c ∧ B.IsClique (U : Set V)) :
    ∃ blocks ⊆ G.biUnion labels, (G.card : ℝ) * (γ * Fintype.card V) ≤ 4 * C * blocks.card ∧
      ∃ core : J → Finset V, ∀ j ∈ blocks, core j ⊆ S ∩ W j ∧
        γ * C / 16 ≤ ((core j).card : ℝ) ∧ Rᶜ.CliqueFreeOn (core j : Set V) c := by
  obtain ⟨blocks, sub, count, trim, props⟩ :=
    deletion_trims B R G labels W S γ ρ C c apart small colored cuts
  refine ⟨blocks, sub, count, fun j => S ∩ trim j, fun j hj => ?_⟩
  obtain ⟨sub, _, size, free⟩ := props j hj
  refine ⟨?_, size, free⟩
  intro x hx
  obtain ⟨hs, ht⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨hs, sub ht⟩

/-- A majority of deletion layers supplies at least a `γ/8` fraction of
all present blocks when the layers cover their labels. -/
theorem deletion_fraction [Fintype V] (L G : Finset I) (labels : I → Finset J)
    (W : J → Finset V) (present good : Finset J) (γ : ℝ) (C : ℕ)
    (hc : 0 < C) (hγ : 0 ≤ γ) (majority : L.card ≤ 2 * G.card)
    (cover : present ⊆ L.biUnion labels)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint W)
    (size : ∀ i ∈ L, ∀ j ∈ labels i, (W j).card = C)
    (count : (G.card : ℝ) * (γ * Fintype.card V) ≤ 4 * C * good.card) :
    γ / 8 * present.card ≤ (good.card : ℝ) := by
  have cap (i : I) (hi : i ∈ L) : (labels i).card * C ≤ Fintype.card V := by
    have card : ((labels i).biUnion W).card = (labels i).card * C := by
      rw [Finset.card_biUnion (matching i hi)]
      simpa using Finset.sum_const_nat (size i hi)
    rw [← card]
    exact Finset.card_le_univ _
  have unionCap : present.card * C ≤ L.card * Fintype.card V := calc
    _ ≤ (∑ i ∈ L, (labels i).card) * C := Nat.mul_le_mul_right _
      ((Finset.card_le_card cover).trans Finset.card_biUnion_le)
    _ = ∑ i ∈ L, (labels i).card * C := Finset.sum_mul ..
    _ ≤ ∑ _i ∈ L, Fintype.card V := Finset.sum_le_sum cap
    _ = _ := by simp
  have unionCap' : (present.card : ℝ) * C ≤ L.card * Fintype.card V := by exact_mod_cast unionCap
  have majority' : (L.card : ℝ) ≤ 2 * G.card := by exact_mod_cast majority
  have hc' : (0 : ℝ) < C := by exact_mod_cast hc
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 8 * C by positivity)
  calc
    γ / 8 * present.card * (8 * C) = γ * ((present.card : ℝ) * C) := by ring
    _ ≤ γ * ((L.card : ℝ) * Fintype.card V) := mul_le_mul_of_nonneg_left unionCap' hγ
    _ ≤ γ * (2 * G.card * Fintype.card V) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right majority' (by positivity)) hγ
    _ = 2 * (G.card * (γ * Fintype.card V)) := by ring
    _ ≤ 2 * (4 * C * good.card) := mul_le_mul_of_nonneg_left count (by norm_num)
    _ = _ := by ring

/-- Choose one positive class size for all densifiers, with an explicit
two-sided bound after taking the natural floor. -/
theorem choose_class_size {target : ℝ} {D q c : ℕ}
    (hD : 0 < D) (hq : 0 < q) (hc : 0 < c)
    (room : 80 * (D : ℝ)^2 * q * c ≤ target) :
    ∃ m : ℕ, 0 < m ∧ 40 * (D : ℝ)^2 * q * (m * c : ℕ) ≤ target ∧
      target ≤ 80 * (D : ℝ)^2 * q * (m * c : ℕ) := by
  let den : ℝ := 40 * (D : ℝ)^2 * q
  have denpos : 0 < den := by dsimp [den]; positivity
  have budget : 2 * c ≤ target / den := by
    apply (le_div_iff₀ denpos).2
    calc
      (2 * c : ℝ) * den = 80 * (D : ℝ)^2 * q * c := by dsimp [den]; ring
      _ ≤ target := room
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have rate : 0 ≤ target / den := by linarith
  let m := packingSize (target / den) 1 c
  obtain ⟨floor, upper⟩ := packingSize_bounds (C := 1) rate hc (by simpa only [Nat.cast_one, mul_one] using budget)
  simp only [Nat.cast_one, mul_one] at floor upper
  change (m : ℝ) * c ≤ target / den at floor
  change target / den ≤ 2 * c * m at upper
  refine ⟨m, ?_, ?_, ?_⟩
  · by_contra! h
    have zero : m = 0 := by omega
    rw [zero, Nat.cast_zero, mul_zero] at upper
    linarith
  · rw [Nat.cast_mul]
    have h := (le_div_iff₀ denpos).1 floor
    change den * ((m : ℝ) * c) ≤ target
    rwa [mul_comm]
  · rw [Nat.cast_mul]
    have h := (div_le_iff₀ denpos).1 upper
    calc
      target ≤ (2 * c * (m : ℝ)) * den := h
      _ = 80 * (D : ℝ)^2 * q * ((m : ℝ) * c) := by dsimp [den]; ring

end SteinerMatchingLayerAlternatives
