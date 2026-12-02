import notes.Erdos559.SteinerArmExpansionEvent

/-!
# Upper uniformity for medium cuts

For each pair of side sizes, the number of cuts is bounded by the
corresponding power of the vertex count. The Bernoulli tail pays for
these choices as soon as the minimum side size times p is logarithmic.
-/

open Finset SimpleGraph FiniteBernoulli
open scoped BigOperators Classical

namespace SteinerMediumCutUniformity

variable {V : Type*}

/-- Every eligible disjoint cut has at most twice its expected edge count
in the complete-graph Bernoulli model. -/
def Good (p : ℝ) (s : ℕ) (A : Finset (Sym2 V)) : Prop :=
  ∀ U W : Finset V, Disjoint U W → s ≤ U.card → s ≤ W.card →
    (((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card : ℝ)
      ≤ 2 * p * ((U.card : ℝ) * W.card)

private theorem size_cost (N s u w : ℕ) {p : ℝ} (hN : 2 ≤ N) (hs : 1 ≤ s)
    (hu : s ≤ u) (hw : s ≤ w) (hp : 0 ≤ p) (rate : 42 * Real.log N ≤ p * s) :
    (N : ℝ) ^ (u + w) * Real.exp (-(p * ((u : ℝ) * w)) / 6) ≤ 1 / (N : ℝ) ^ 5 := by
  have Npos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have log_nonneg := Real.log_nonneg N1
  have u1 : (1 : ℝ) ≤ u := by exact_mod_cast (hs.trans hu)
  have w1 : (1 : ℝ) ≤ w := by exact_mod_cast (hs.trans hw)
  have us : (s : ℝ) ≤ u := by exact_mod_cast hu
  have ws : (s : ℝ) ≤ w := by exact_mod_cast hw
  have pu := mul_le_mul_of_nonneg_left us hp
  have pw := mul_le_mul_of_nonneg_left ws hp
  have costU := mul_le_mul_of_nonneg_right (rate.trans pw) (Nat.cast_nonneg (α := ℝ) u)
  have costW := mul_le_mul_of_nonneg_right (rate.trans pu) (Nat.cast_nonneg (α := ℝ) w)
  have ulo := mul_le_mul_of_nonneg_right u1 log_nonneg
  have wlo := mul_le_mul_of_nonneg_right w1 log_nonneg
  have exponent :
      (((u + w : ℕ) : ℝ) * Real.log N) - p * ((u : ℝ) * w) / 6 ≤ -5 * Real.log N := by
    rw [Nat.cast_add]
    nlinarith only [costU, costW, ulo, wlo]
  calc
    _ = Real.exp ((((u + w : ℕ) : ℝ) * Real.log N) - p * ((u : ℝ) * w) / 6) := by
      rw [show (N : ℝ) ^ (u + w) = Real.exp (((u + w : ℕ) : ℝ) * Real.log N) by
        rw [Real.exp_nat_mul, Real.exp_log Npos], ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-5 * Real.log N) := Real.exp_le_exp.mpr exponent
    _ = _ := by
      rw [show -5 * Real.log N = -((5 : ℕ) * Real.log N) by ring, Real.exp_neg,
        Real.exp_nat_mul, Real.exp_log Npos, one_div]

private noncomputable def cutsOfSize [Fintype V] (u w : ℕ) : Finset (Finset V × Finset V) :=
  (((Finset.univ : Finset V).powersetCard u) ×ˢ
    ((Finset.univ : Finset V).powersetCard w)).filter fun C => Disjoint C.1 C.2

private theorem cutsOfSize_card [Fintype V] (u w : ℕ) :
    (cutsOfSize (V := V) u w).card ≤ (Fintype.card V) ^ (u + w) := by
  unfold cutsOfSize
  calc
    _ ≤ (((Finset.univ : Finset V).powersetCard u) ×ˢ
        ((Finset.univ : Finset V).powersetCard w)).card :=
      Finset.card_le_card (Finset.filter_subset ..)
    _ = (Fintype.card V).choose u * (Fintype.card V).choose w := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_univ]
    _ ≤ (Fintype.card V) ^ u * (Fintype.card V) ^ w :=
      Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)
    _ = _ := (pow_add ..).symm

private def Bad (p : ℝ) (C : Finset V × Finset V) (A : Finset (Sym2 V)) : Prop :=
  2 * p * ((C.1.card : ℝ) * C.2.card) <
    (((fromEdgeSet (A : Set (Sym2 V))).interedges C.1 C.2).card : ℝ)

private theorem fixed_cut [Fintype V] (E : Finset (Sym2 V)) {p : ℝ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) {u w : ℕ} {C : Finset V × Finset V}
    (hc : C ∈ cutsOfSize u w) :
    eventMass E p (Bad p C) ≤ Real.exp (-(p * ((u : ℝ) * w)) / 6) := by
  obtain ⟨prod, apart⟩ := Finset.mem_filter.mp hc
  obtain ⟨uc, wc⟩ := Finset.mem_product.mp prod
  have hu := (Finset.mem_powersetCard.mp uc).2
  have hw := (Finset.mem_powersetCard.mp wc).2
  have tail := SteinerArmExpansionEvent.cut_tail E C.1 C.2 apart p0 p1
    (show (0 : ℝ) ≤ (C.1.card : ℝ) * C.2.card by positivity) le_rfl
  calc
    _ ≤ eventMass E p (fun A => 2 * p * ((C.1.card : ℝ) * C.2.card) ≤
        (((fromEdgeSet (A : Set (Sym2 V))).interedges C.1 C.2).card : ℝ)) := by
      apply event_mono E p0 p1
      intro A _ hA
      exact (show 2 * p * ((C.1.card : ℝ) * C.2.card) <
        (((fromEdgeSet (A : Set (Sym2 V))).interedges C.1 C.2).card : ℝ) from hA).le
    _ ≤ _ := by simpa only [hu, hw] using tail

set_option maxHeartbeats 850000 in
/-- Uniform failure mass for the medium cuts of a Bernoulli graph. The
ambient eligible edge set can be restricted arbitrarily. -/
theorem failure_mass [Fintype V] (E : Finset (Sym2 V)) {p : ℝ} {s : ℕ}
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (Ntwo : 2 ≤ Fintype.card V) (hs : 1 ≤ s)
    (rate : 42 * Real.log (Fintype.card V) ≤ p * s) :
    eventMass E p (fun A => ¬ Good p s A) ≤ 1 / (Fintype.card V : ℝ) ^ 3 := by
  let N := Fintype.card V
  let sizes := Finset.Icc s N ×ˢ Finset.Icc s N
  let fails (k : ℕ × ℕ) (A : Finset (Sym2 V)) :=
    ∃ C ∈ cutsOfSize k.1 k.2, Bad p C A
  have project : eventMass E p (fun A => ¬ Good p s A) ≤
      eventMass E p (fun A => ∃ k ∈ sizes, fails k A) := by
    apply event_mono E p0 p1
    intro A _ h
    by_contra absent
    apply h
    intro U W apart hu hw
    apply le_of_not_gt
    intro bad
    have huI : U.card ∈ Finset.Icc s N :=
      Finset.mem_Icc.mpr ⟨hu, Finset.card_le_univ U⟩
    have hwI : W.card ∈ Finset.Icc s N :=
      Finset.mem_Icc.mpr ⟨hw, Finset.card_le_univ W⟩
    have select : (U, W) ∈ cutsOfSize U.card W.card := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩, apart⟩
    exact absent ⟨(U.card, W.card), Finset.mem_product.mpr ⟨huI, hwI⟩,
      (U, W), select, bad⟩
  have perSize (k : ℕ × ℕ) (hk : k ∈ sizes) :
      eventMass E p (fails k) ≤ 1 / (N : ℝ) ^ 5 := by
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp hk
    let tail := Real.exp (-(p * ((k.1 : ℝ) * k.2)) / 6)
    calc
      _ ≤ ∑ C ∈ cutsOfSize k.1 k.2, eventMass E p (Bad p C) :=
        FiniteBernoulli.union_bound E p0 p1 _ _
      _ ≤ ∑ _C ∈ cutsOfSize (V := V) k.1 k.2, tail :=
        Finset.sum_le_sum (fun C hC => fixed_cut E p0 p1 hC)
      _ = ((cutsOfSize (V := V) k.1 k.2).card : ℝ) * tail := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ (k.1 + k.2) * tail :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast cutsOfSize_card (V := V) k.1 k.2)
          (Real.exp_pos _).le
      _ ≤ _ := size_cost N s k.1 k.2 Ntwo hs (Finset.mem_Icc.mp hu).1
        (Finset.mem_Icc.mp hw).1 p0 rate
  have sizeCount : sizes.card ≤ N ^ 2 := by
    change (Finset.Icc s N ×ˢ Finset.Icc s N).card ≤ _
    rw [Finset.card_product, Nat.card_Icc, pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have Npos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    _ ≤ _ := project
    _ ≤ ∑ k ∈ sizes, eventMass E p (fails k) := FiniteBernoulli.union_bound E p0 p1 _ _
    _ ≤ ∑ _k ∈ sizes, 1 / (N : ℝ) ^ 5 := Finset.sum_le_sum perSize
    _ = (sizes.card : ℝ) * (1 / (N : ℝ) ^ 5) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ 2 * (1 / (N : ℝ) ^ 5) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast sizeCount) (by positivity)
    _ = _ := by
      change (N : ℝ) ^ 2 * (1 / (N : ℝ) ^ 5) = 1 / (N : ℝ) ^ 3
      field_simp

/-- On the good event the requested density bound holds on every cut,
and it is inherited by every subgraph of the sampled graph. -/
theorem density_le {p : ℝ} {s : ℕ} {A : Finset (Sym2 V)} (good : Good p s A)
    (hs : 1 ≤ s) (G : SimpleGraph V) (sub : G ≤ fromEdgeSet (A : Set (Sym2 V)))
    (U W : Finset V) (apart : Disjoint U W) (hu : s ≤ U.card) (hw : s ≤ W.card) :
    SparsePairs.density G U W ≤ 2 * p := by
  have up : (0 : ℝ) < U.card := by exact_mod_cast (show 0 < U.card by omega)
  have wp : (0 : ℝ) < W.card := by exact_mod_cast (show 0 < W.card by omega)
  rw [SteinerSubcutTransfer.density_inst G
    (fun x y => Classical.propDecidable (G.Adj x y)) U W,
    div_le_iff₀ (mul_pos up wp)]
  have gm := SteinerArmExpansionEvent.interedges_le sub U W
  exact (by exact_mod_cast gm : ((G.interedges U W).card : ℝ) ≤
    (((fromEdgeSet (A : Set (Sym2 V))).interedges U W).card : ℝ)).trans (good U W apart hu hw)

end SteinerMediumCutUniformity
