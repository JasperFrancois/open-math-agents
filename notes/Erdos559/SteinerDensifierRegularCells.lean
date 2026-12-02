import notes.Erdos559.SteinerDensifierAlignment
import notes.Erdos559.SteinerRegularSupports
import notes.Erdos559.SteinerMatchingLayerAlternatives

/-!
# Regular cells at a fixed sampling threshold

Lemma 5.22 of Draganić and Petrova, *Size-Ramsey numbers of graphs with
maximum degree three* (https://arxiv.org/abs/2207.05048). A partition can be
chosen after sampling. Only a fixed lower bound on its incidence threshold
is needed for the uncoloured lower-tail event and the final red density.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerDensifierRegularCells

open SteinerDensifierAlternative SteinerDensifierRed

variable {V I J : Type*}

theorem lambda_le {q γ α β₀ : ℝ} (hq : 0 ≤ q) (ha : 0 < α) (hβ₀ : 0 ≤ β₀)
    (under : β₀ ≤ γ / (3 * α)) :
    paperLambda q (3 * β₀) 1 ≤ paperLambda q γ α := by
  let β := γ / (3 * α)
  have he : 0 < 800 * Real.exp 1 := by positivity
  have sq : β₀^2 ≤ β^2 := pow_le_pow_left₀ hβ₀ under 2
  have normalized : q * γ^2 / (800 * α^2 * Real.exp 1) =
      q * (9 * β^2) / (800 * Real.exp 1) := by
    dsimp [β]
    field_simp [ha.ne', (Real.exp_pos 1).ne']
    ring
  unfold paperLambda
  rw [normalized]
  apply pow_le_pow_left₀ (by positivity)
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left sq (by norm_num : (0 : ℝ) ≤ 9)) hq) he.le
  convert h using 1
  ring

private theorem good_subset {X : Type*} (T : Finset X) (bad : Finset (Finset X)) (r : ℕ) :
    SteinerRegularSupports.good T bad r ⊆ T.powersetCard r :=
  Finset.filter_subset ..

private theorem avoids_bad {X : Type*} {T S : Finset X} {bad : Finset (Finset X)} {r : ℕ}
    (good : S ∈ SteinerRegularSupports.good T bad r) {u : Finset X} (hu : u ∈ bad) :
    ¬ u ⊆ S := (Finset.mem_filter.mp good).2 u hu

set_option maxHeartbeats 900000 in
/-- A majority of uniform densifiers yields a regular support of 21 cells.
The partition can discard up to a third of one densifier class from the
whole test region. `β₀` can be fixed in the sampling run. -/
theorem regular_cells [Fintype V] [Nonempty V] [Nonempty J]
    (W : I → J → Finset V) (labels : I → Finset J)
    (L G : Finset I) (subG : G ⊆ L) (major : L.card ≤ 2 * G.card) (someLayer : G.Nonempty)
    (A : Finset (I × Finset J)) (subA : A ⊆ SteinerLayerCoupling.cells L labels)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint (W i))
    (B R : SimpleGraph V) (region : Finset V) (c s q r m : ℕ)
    (data : ↥G → Densifier B region c s q)
    (parents : ∀ i, ∀ P ∈ (data i).pool, ∃ j ∈ labels i.val, P ⊆ W i.val j)
    (counts : ∀ i j, ((data i).groups j).card = r)
    (T : Finset (Finset V)) (bad : Finset (Finset (Finset V)))
    (badPairs : bad ⊆ T.powersetCard 2)
    (cellApart : (T : Set (Finset V)).PairwiseDisjoint id)
    (cellSize : ∀ X ∈ T, X.card = m)
    (hm : 0 < m) (hc : 0 < c) (hr : 0 < r) (hs : 0 < s) (hq : 42 ≤ q)
    {β₀ ε p : ℝ} (hβ₀ : 0 < β₀) (hε : 0 ≤ ε) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (incidence : 3 * β₀ * (T.card : ℝ) * m ≤ (r : ℝ) * c)
    (loss : ((region \ T.biUnion id).card : ℝ) ≤ (r : ℝ) * c / 3)
    (many : 42 ≤ β₀ * T.card)
    (few : (bad.card : ℝ) ≤ ε * (T.card : ℝ)^2)
    (hierarchy : ε ≤ (β₀/2)^21 / (2 * (Nat.factorial 21 : ℝ)))
    (room : (SteinerBicliqueDensity.threshold s : ℝ) ≤ (c : ℝ) / (12 * T.card))
    (sample : SteinerDensifierRedSampling.GoodOutcome W L labels p β₀ m A)
    (colored : ∀ i ∈ G, ∀ a b : Finset V, ∀ h ∈ labels i, ∀ l ∈ labels i,
      a ⊆ W i h → b ⊆ W i l → h ≠ l → (i, {h,l}) ∈ A →
      ∀ x ∈ a, ∀ y ∈ b, R.Adj x y ∨ B.Adj x y) :
    ∃ S ⊆ T, S.card = 21 ∧ ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y →
      {X,Y} ∉ bad ∧
        paperTau q (3 * β₀) 1 * SteinerUnionRate.unionRate L.card p ≤
          SparsePairs.density (R ⊓ SteinerLayerCuts.graph W A) X Y := by
  have nt : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have tpos : (0 : ℝ) < T.card := by
    by_contra! h
    linarith only [many, mul_nonpos_of_nonneg_of_nonpos hβ₀.le h]
  have tm : (0 : ℝ) < m := by exact_mod_cast hm
  let α : ℝ := ((T.card : ℝ) * m) / (Fintype.card V : ℝ)
  let γ : ℝ := ((r : ℝ) * c) / (Fintype.card V : ℝ)
  have ha : 0 < α := div_pos (mul_pos tpos tm) nt
  have hg : 0 < γ := by dsimp [γ]; positivity
  have scale : (T.card : ℝ) * m = α * Fintype.card V := (div_mul_cancel₀ _ nt.ne').symm
  have mass : (r : ℝ) * c = γ * Fintype.card V := (div_mul_cancel₀ _ nt.ne').symm
  let β := γ / (3 * α)
  have hrMass : 3 * β * (T.card : ℝ) * m = (r : ℝ) * c := calc
    _ = (3 * β) * ((T.card : ℝ) * m) := by ring
    _ = γ * Fintype.card V := by rw [scale]; dsimp [β]; field_simp [ha.ne']
    _ = _ := mass.symm
  have βfit : β₀ ≤ β := by
    apply le_of_mul_le_mul_right _ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) tpos) tm)
    nlinarith only [hrMass, incidence]
  have inside (i : ↥G) (j : Fin q) : ((data i).groups j).biUnion id ⊆ region := by
    intro x hx
    obtain ⟨P, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact ((data i).packed.1 P ((data i).sub j hp)).1 hx
  have classLoss (i : ↥G) (j : Fin q) :
      ((((data i).groups j).biUnion id \ T.biUnion id).card : ℝ) ≤ β * T.card * m := by
    have cardLe : ((((data i).groups j).biUnion id \ T.biUnion id).card : ℝ) ≤
        ((region \ T.biUnion id).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff_left _ (inside i j))
    nlinarith only [hrMass, loss, cardLe]
  have βsmall : β ≤ 1 := by
    let i : ↥G := ⟨someLayer.choose, someLayer.choose_spec⟩
    let j : Fin q := ⟨0, by omega⟩
    let U := ((data i).groups j).biUnion id
    let cover := T.biUnion id
    have shape : U.card = r*c := by
      dsimp [U]
      rw [SteinerDensifierAlternative.group_union_card, counts]
    have shapeR : (U.card : ℝ) = (r : ℝ)*c := by exact_mod_cast shape
    have coverCard : cover.card = T.card*m := by
      dsimp [cover]
      rw [Finset.card_biUnion cellApart]
      exact Finset.sum_const_nat cellSize
    have cap : ((U ∩ cover).card : ℝ) ≤ (T.card : ℝ)*m := by
      exact_mod_cast ((Finset.card_le_card Finset.inter_subset_right).trans coverCard.le)
    have split : ((U ∩ cover).card : ℝ) + ((U \ cover).card : ℝ) = (U.card : ℝ) := by
      exact_mod_cast Finset.card_inter_add_card_sdiff U cover
    have lose : ((U \ cover).card : ℝ) ≤ β * (T.card : ℝ) * m := classLoss i j
    apply le_of_mul_le_mul_right _ (mul_pos tpos tm)
    nlinarith only [shapeR, cap, split, lose, hrMass]
  have βpos : 0 < β := hβ₀.trans_le βfit
  have enough : (42 : ℝ) ≤ β * T.card :=
    many.trans (mul_le_mul_of_nonneg_right βfit (Nat.cast_nonneg _))
  have card42 : 42 ≤ T.card := by
    have bound : β * (T.card : ℝ) ≤ T.card := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right βsmall (Nat.cast_nonneg T.card)
    exact_mod_cast enough.trans bound
  have hier : ε ≤ (β/2)^21 / (2 * (Nat.factorial 21 : ℝ)) :=
    hierarchy.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right βfit (by norm_num)) 21) (by positivity))
  let good := SteinerRegularSupports.good T bad 21
  have miss := SteinerRegularSupports.claim6_miss T bad badPairs hε βpos.le few hier
  have nonempty : good.Nonempty := SteinerRegularSupports.good_nonempty T bad βpos.le βsmall card42 miss
  have valid : good ⊆ T.powersetCard 21 := good_subset T bad 21
  obtain ⟨S, hS, hsize, red⟩ := SteinerDensifierAlignment.aligned_cells_at W labels L G subG major
    A subA matching B R region c s q r m data parents counts T good nonempty valid cellApart
    cellSize hm hs hq ha hg hp hp1 scale mass classLoss βsmall enough miss room βfit sample colored
  refine ⟨S, (Finset.mem_powersetCard.mp (valid hS)).1, hsize, fun X hx Y hy ne => ⟨?_, ?_⟩⟩
  · intro hb
    exact avoids_bad hS hb (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
  · have u0 := rate_nonneg L.card hp hp1
    have start := paper_bound (γ := 3 * β₀) (Nat.cast_nonneg q) (by norm_num : (0 : ℝ) < 1) u0
    rw [show 3 * β₀ / (3 * (1 : ℝ)) = β₀ by ring] at start
    have comp := lambda_le (Nat.cast_nonneg q) ha hβ₀.le βfit
    exact start.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right comp (sq_nonneg β₀)) u0) (by norm_num)).trans (red X hx Y hy ne))

set_option maxHeartbeats 850000 in
/-- The matching-layer dichotomy gives either 21 regular dense cells in
the layered red graph or a majority of layers with bounded deletions. -/
theorem from_matching {X : Type} [Fintype X] [Fintype V] [Nonempty V] [Nonempty J]
    (treeGraph : SimpleGraph X) (tree : treeGraph.IsTree) (root : X)
    (W : I → J → Finset V) (labels : I → Finset J)
    (L : Finset I) (layers : L.Nonempty)
    (A : Finset (I × Finset J)) (subA : A ⊆ SteinerLayerCoupling.cells L labels)
    (matching : ∀ i ∈ L, ((labels i : Finset J) : Set J).PairwiseDisjoint (W i))
    (B R : SimpleGraph V) (region : Finset V) (C c k D n q m : ℕ)
    (hC : 0 < C) (hc : 0 < c) (hk : 0 < k) (hD : 0 < D) (hn : 0 < n) (hq : 42 ≤ q)
    (size : ∀ i ∈ L, ∀ j ∈ labels i, (W i j).card = C)
    (degree : ∀ x, treeGraph.degree x ≤ D) (order : Fintype.card X ≤ n)
    (cliqueRoom : (D + D^2) * k ≤ c)
    {γ ρ β₀ ε p : ℝ} (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hβ₀ : 0 < β₀) (hε : 0 ≤ ε)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (packRoom : 2 * c ≤ ρ * C)
    (layerLoss : ∀ i ∈ L,
      ((Finset.univ \ (labels i).biUnion (W i)).card : ℝ) ≤ γ * Fintype.card V / 4)
    (regionSize : γ * Fintype.card V ≤ (region.card : ℝ))
    (mass : 160 * (n : ℝ) * D^2 * q * c ≤ γ * ρ * Fintype.card V)
    (exclude : ¬ (SteinerCubeTransfer.cliqueBlowup treeGraph (Fin k)).IsContained B)
    (T : Finset (Finset V)) (bad : Finset (Finset (Finset V)))
    (badPairs : bad ⊆ T.powersetCard 2)
    (cellApart : (T : Set (Finset V)).PairwiseDisjoint id)
    (cellSize : ∀ X ∈ T, X.card = m) (hm : 0 < m)
    (incidence : 240 * (D : ℝ)^2 * q * β₀ ≤ γ * ρ)
    (partitionLoss : ((region \ T.biUnion id).card : ℝ) ≤ β₀ * Fintype.card V)
    (many : 42 ≤ β₀ * T.card)
    (few : (bad.card : ℝ) ≤ ε * (T.card : ℝ)^2)
    (hierarchy : ε ≤ (β₀/2)^21 / (2 * (Nat.factorial 21 : ℝ)))
    (room : (SteinerBicliqueDensity.threshold ((D + D^2)*k) : ℝ) ≤ (c : ℝ) / (12 * T.card))
    (sample : SteinerDensifierRedSampling.GoodOutcome W L labels p β₀ m A)
    (colored : ∀ i ∈ L, ∀ a b : Finset V, ∀ h ∈ labels i, ∀ l ∈ labels i,
      a ⊆ W i h → b ⊆ W i l → h ≠ l → (i, {h,l}) ∈ A →
      ∀ x ∈ a, ∀ y ∈ b, R.Adj x y ∨ B.Adj x y) :
    (∃ S ⊆ T, S.card = 21 ∧ ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y →
      {X,Y} ∉ bad ∧ paperTau q (3 * β₀) 1 * SteinerUnionRate.unionRate L.card p ≤
        SparsePairs.density (R ⊓ SteinerLayerCuts.graph W A) X Y) ∨
    (∃ G ⊆ L, L.card ≤ 2 * G.card ∧ ∀ i ∈ G,
      ∃ K ⊆ SteinerRichMatchingLayer.rich (labels i) (W i) region γ C,
        γ * Fintype.card V ≤ 4 * C * K.card ∧
        ∀ j ∈ K, ∃ Z ⊆ region ∩ W i j, (Z.card : ℝ) ≤ ρ * C ∧
          ¬∃ U ⊆ (region ∩ W i j) \ Z, U.card = c ∧ B.IsClique (U : Set V)) := by
  have qpos : 0 < q := by omega
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have budget : 80 * (D : ℝ)^2 * q * c ≤ γ * ρ * Fintype.card V := by
    refine le_trans ?_ mass
    calc
      _ = 80 * ((D : ℝ)^2 * q * c) := by ring
      _ ≤ (160 * (n : ℝ)) * ((D : ℝ)^2 * q * c) :=
        mul_le_mul_of_nonneg_right (by linarith only [nR]) (by positivity)
      _ = _ := by ring
  obtain ⟨r, hr, rRoom, rMass⟩ :=
    SteinerMatchingLayerAlternatives.choose_class_size hD qpos hc budget
  rcases SteinerMatchingLayerAlternatives.uniform treeGraph tree root B L labels W region γ ρ
    C c k D n q r hγ hρ hC hc hD hn qpos matching size layerLoss regionSize degree order cliqueRoom
    packRoom mass rRoom exclude with ⟨G, subG, major, data, parents, counts⟩ | cuts
  · have gpos : G.Nonempty := by
      have lpos := Finset.card_pos.mpr layers
      exact Finset.card_pos.mp (by omega)
    have coverCard : (T.biUnion id).card = T.card*m := by
      rw [Finset.card_biUnion cellApart]
      exact Finset.sum_const_nat cellSize
    have cap : (T.card : ℝ) * m ≤ Fintype.card V := by
      exact_mod_cast coverCard.symm.le.trans (Finset.card_le_univ (T.biUnion id))
    have rMass' : γ * ρ * Fintype.card V ≤ 80 * (D : ℝ)^2 * q * ((r : ℝ) * c) := by
      simpa only [Nat.cast_mul] using rMass
    have large : 3 * β₀ * Fintype.card V ≤ (r : ℝ) * c := by
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 80 * (D : ℝ)^2 * q by positivity)
      calc
        _ = (240 * (D : ℝ)^2 * q * β₀) * Fintype.card V := by ring
        _ ≤ γ * ρ * Fintype.card V := mul_le_mul_of_nonneg_right incidence (Nat.cast_nonneg _)
        _ ≤ _ := rMass'
    have fit : 3 * β₀ * (T.card : ℝ) * m ≤ (r : ℝ) * c := calc
      _ = (3 * β₀) * ((T.card : ℝ) * m) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 3 * β₀)).trans large
    have loss' : ((region \ T.biUnion id).card : ℝ) ≤ (r : ℝ) * c / 3 := by
      linarith only [partitionLoss, large]
    have hs : 0 < (D + D^2)*k := Nat.mul_pos (Nat.add_pos_left hD _) hk
    exact Or.inl (regular_cells W labels L G subG major gpos A subA matching B R region
      c ((D+D^2)*k) q r m data parents counts T bad badPairs cellApart cellSize
      hm hc hr hs hq hβ₀ hε hp hp1 fit loss' many few hierarchy room sample
      (fun i hi => colored i (subG hi)))
  · exact Or.inr cuts

end SteinerDensifierRegularCells
