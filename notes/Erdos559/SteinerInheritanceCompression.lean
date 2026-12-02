import notes.Erdos559.SteinerRegularTrimming

/-!
# Degree witnesses for sparse regularity inheritance

A deviation in the density of a cut forces many deviations in the degrees
on either side, provided the ambient graph bounds the edges incident
to a small exceptional set.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace SteinerInheritanceCompression

variable {V : Type*}

local notation "links" => SteinerRegularTrimming.links

private theorem sum_degrees (G : SimpleGraph V) (U W : Finset V) :
    (∑ x ∈ U, ((links G x W).card : ℝ)) = (G.interedges U W).card := by
  rw [← Nat.cast_sum, SteinerRegularTrimming.sum_links]

/-- A cut with significantly high density has many high-degree vertices,
even when a few exceptional degrees are much larger than the mean. -/
theorem high_degree_witnesses (G : SimpleGraph V) (U W : Finset V) (h : ℕ)
    {d a C : ℝ} (upperThreshold : 0 ≤ d+a) (up : U.Nonempty) (wp : W.Nonempty)
    (room : h ≤ U.card) (gap : C*h ≤ a*U.card)
    (cut : ∀ Z ⊆ U, Z.card = h →
      ((G.interedges Z W).card : ℝ) ≤ C*h*W.card)
    (high : d+2*a < SparsePairs.density G U W) :
    h < (U.filter fun x => (d+a)*W.card < ((links G x W).card : ℝ)).card := by
  let E := U.filter fun x => (d+a)*W.card < ((links G x W).card : ℝ)
  change h < E.card
  by_contra! few
  have sub : E ⊆ U := Finset.filter_subset _ _
  obtain ⟨Z, ez, zu, hz⟩ := Finset.exists_subsuperset_card_eq sub few room
  have disj : Disjoint (U \ E) E := Finset.sdiff_disjoint
  have union : (U \ E) ∪ E = U := Finset.sdiff_union_of_subset sub
  have split : ((G.interedges U W).card : ℝ) =
      (∑ x ∈ U \ E, ((links G x W).card : ℝ)) + ((G.interedges E W).card : ℝ) := by
    conv_lhs => rw [← sum_degrees, ← union, Finset.sum_union disj]
    rw [sum_degrees G E W]
  have typical : (∑ x ∈ U \ E, ((links G x W).card : ℝ)) ≤
      (U.card : ℝ)*((d+a)*W.card) := by
    calc
      _ ≤ ∑ _x ∈ U \ E, (d+a)*W.card := by
        apply Finset.sum_le_sum
        intro x hx
        have hxU := (Finset.mem_sdiff.mp hx).1
        exact le_of_not_gt fun hd => (Finset.mem_sdiff.mp hx).2
          (Finset.mem_filter.mpr ⟨hxU, hd⟩)
      _ = ((U \ E).card : ℝ)*((d+a)*W.card) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) (by positivity)
  have exceptional : ((G.interedges E W).card : ℝ) ≤ C*h*W.card := by
    refine le_trans ?_ (cut Z zu hz)
    exact_mod_cast Finset.card_le_card (G.interedges_mono ez (Subset.refl W))
  have Wpos : 0 < (W.card : ℝ) := by exact_mod_cast wp.card_pos
  have Upos : 0 < (U.card : ℝ) := by exact_mod_cast up.card_pos
  have grow := mul_le_mul_of_nonneg_right gap Wpos.le
  rw [SteinerSubcutTransfer.density_inst G
    (fun x y => Classical.propDecidable (G.Adj x y)) U W,
    lt_div_iff₀ (mul_pos Upos Wpos)] at high
  linarith only [high, split, typical, exceptional, grow, mul_assoc (U.card : ℝ) (d+a) W.card,
    (show (d+2*a)*((U.card : ℝ)*W.card) =
      (U.card : ℝ)*((d+a)*W.card)+(a*U.card)*W.card by ring)]

/-- A cut with significantly low density has many low-degree vertices. -/
theorem low_degree_witnesses (G : SimpleGraph V) (U W : Finset V) (h : ℕ)
    {d a C : ℝ} (a0 : 0 ≤ a) (densityCap : d ≤ C) (up : U.Nonempty) (wp : W.Nonempty)
    (gap : C*h ≤ a*U.card)
    (low : SparsePairs.density G U W < d-2*a) :
    h < (U.filter fun x => ((links G x W).card : ℝ) < (d-a)*W.card).card := by
  let E := U.filter fun x => ((links G x W).card : ℝ) < (d-a)*W.card
  change h < E.card
  by_contra! few
  have sub : E ⊆ U := Finset.filter_subset _ _
  have disj : Disjoint (U \ E) E := Finset.sdiff_disjoint
  have union : (U \ E) ∪ E = U := Finset.sdiff_union_of_subset sub
  have split : ((G.interedges U W).card : ℝ) =
      (∑ x ∈ U \ E, ((links G x W).card : ℝ)) + ((G.interedges E W).card : ℝ) := by
    conv_lhs => rw [← sum_degrees, ← union, Finset.sum_union disj]
    rw [sum_degrees G E W]
  have threshold : 0 ≤ d-a := by
    have nonneg := SparsePairs.density_nonneg G U W
    linarith
  have exceptional : (E.card : ℝ) ≤ h := by exact_mod_cast few
  have count : (U.card : ℝ) = ((U \ E).card : ℝ) + E.card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card sub).symm
  have typical : ((U.card : ℝ) - h)*((d-a)*W.card) ≤
      ∑ x ∈ U \ E, ((links G x W).card : ℝ) := by
    calc
      _ ≤ ((U \ E).card : ℝ)*((d-a)*W.card) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ∑ _x ∈ U \ E, (d-a)*W.card := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        have hxU := (Finset.mem_sdiff.mp hx).1
        exact le_of_not_gt fun hd => (Finset.mem_sdiff.mp hx).2
          (Finset.mem_filter.mpr ⟨hxU, hd⟩)
  have aCap : (d-a)*(h : ℝ) ≤ C*h :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg h)
  have Wpos : 0 < (W.card : ℝ) := by exact_mod_cast wp.card_pos
  have Upos : 0 < (U.card : ℝ) := by exact_mod_cast up.card_pos
  have grow := mul_le_mul_of_nonneg_right (aCap.trans gap) Wpos.le
  have edgeNonneg : (0 : ℝ) ≤ (G.interedges E W).card := by positivity
  rw [SteinerSubcutTransfer.density_inst G
    (fun x y => Classical.propDecidable (G.Adj x y)) U W,
    div_lt_iff₀ (mul_pos Upos Wpos)] at low
  linarith only [low, split, typical, grow, edgeNonneg,
    (show ((U.card : ℝ)-h)*((d-a)*W.card) =
      (d-2*a)*((U.card : ℝ)*W.card)+(a*U.card)*W.card-((d-a)*h)*W.card by ring)]


/-- If every degree exceeds the threshold, the cut density does too. -/
theorem density_gt_of_all_high (G : SimpleGraph V) (U W : Finset V) {d : ℝ}
    (up : U.Nonempty) (wp : W.Nonempty)
    (high : ∀ x ∈ U, d*W.card < ((links G x W).card : ℝ)) :
    d < SparsePairs.density G U W := by
  have Upos : 0 < (U.card : ℝ) := by exact_mod_cast up.card_pos
  have Wpos : 0 < (W.card : ℝ) := by exact_mod_cast wp.card_pos
  have total : (U.card : ℝ)*(d*W.card) < ((G.interedges U W).card : ℝ) := by
    rw [← sum_degrees]
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty up high
  rw [SteinerSubcutTransfer.density_inst G
    (fun x y => Classical.propDecidable (G.Adj x y)) U W,
    lt_div_iff₀ (mul_pos Upos Wpos)]
  calc
    _ = (U.card : ℝ)*(d*W.card) := by ring
    _ < _ := total

/-- If every degree is below the threshold, the cut density is below it. -/
theorem density_lt_of_all_low (G : SimpleGraph V) (U W : Finset V) {d : ℝ}
    (up : U.Nonempty) (wp : W.Nonempty)
    (low : ∀ x ∈ U, ((links G x W).card : ℝ) < d*W.card) :
    SparsePairs.density G U W < d := by
  have Upos : 0 < (U.card : ℝ) := by exact_mod_cast up.card_pos
  have Wpos : 0 < (W.card : ℝ) := by exact_mod_cast wp.card_pos
  have total : ((G.interedges U W).card : ℝ) < (U.card : ℝ)*(d*W.card) := by
    rw [← sum_degrees]
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty up low
  rw [SteinerSubcutTransfer.density_inst G
    (fun x y => Classical.propDecidable (G.Adj x y)) U W,
    div_lt_iff₀ (mul_pos Upos Wpos)]
  calc
    _ < (U.card : ℝ)*(d*W.card) := total
    _ = _ := by ring

noncomputable def exceptional (G : SimpleGraph V) (X W : Finset V) (d a : ℝ) : Finset V :=
  X.filter fun x => a < |((links G x W).card : ℝ)/W.card - d|

/-- All but a small fraction of a regular pair's vertices have typical
degree into any sufficiently large subset of the other side. -/
theorem few_exceptional_of_regular (G : SimpleGraph V) (X Y W : Finset V) {ε p : ℝ}
    (εpos : 0 < ε) (wp : W.Nonempty) (subW : W ⊆ Y) (largeW : ε*(Y.card : ℝ) ≤ W.card)
    (reg : SparsePairs.Regular G ε p X Y) :
    ((exceptional G X W (SparsePairs.density G X Y) (ε*p)).card : ℝ) ≤ 2*ε*X.card := by
  let d := SparsePairs.density G X Y
  let L := X.filter fun x => ((links G x W).card : ℝ) < (d-ε*p)*W.card
  let H := X.filter fun x => (d+ε*p)*W.card < ((links G x W).card : ℝ)
  have Wpos : 0 < (W.card : ℝ) := by exact_mod_cast wp.card_pos
  have lows : (L.card : ℝ) ≤ ε*X.card := by
    by_contra! contra
    have cardPos : 0 < (L.card : ℝ) := (by positivity : 0 ≤ ε*(X.card : ℝ)).trans_lt contra
    have lp : L.Nonempty := Finset.card_pos.mp (by exact_mod_cast cardPos)
    have tooLow := density_lt_of_all_low G L W lp wp
      (fun x hx => (Finset.mem_filter.mp hx).2)
    have regular := (abs_le.mp (reg.2 L (Finset.filter_subset _ _)
      W subW contra.le largeW)).1
    change - (ε*p) ≤ SparsePairs.density G L W - d at regular
    linarith only [tooLow,regular]
  have highs : (H.card : ℝ) ≤ ε*X.card := by
    by_contra! contra
    have cardPos : 0 < (H.card : ℝ) := (by positivity : 0 ≤ ε*(X.card : ℝ)).trans_lt contra
    have hp : H.Nonempty := Finset.card_pos.mp (by exact_mod_cast cardPos)
    have tooHigh := density_gt_of_all_high G H W hp wp
      (fun x hx => (Finset.mem_filter.mp hx).2)
    have regular := (abs_le.mp (reg.2 H (Finset.filter_subset _ _)
      W subW contra.le largeW)).2
    change SparsePairs.density G H W - d ≤ ε*p at regular
    linarith only [tooHigh,regular]
  have contain : exceptional G X W d (ε*p) ⊆ L ∪ H := by
    intro x hx
    obtain ⟨xX, deviation⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_union.mpr
    by_contra! neither
    apply (not_lt_of_ge (abs_le.mpr ⟨?_,?_⟩)) deviation
    · have lo : (d-ε*p)*W.card ≤ ((links G x W).card : ℝ) :=
        le_of_not_gt fun h => neither.1 (Finset.mem_filter.mpr ⟨xX,h⟩)
      have norm := (le_div_iff₀ Wpos).mpr lo
      linarith only [norm]
    · have hi : ((links G x W).card : ℝ) ≤ (d+ε*p)*W.card :=
        le_of_not_gt fun h => neither.2 (Finset.mem_filter.mpr ⟨xX,h⟩)
      have norm := (div_le_iff₀ Wpos).mpr hi
      linarith only [norm]
  calc
    _ ≤ ((L ∪ H).card : ℝ) := by exact_mod_cast Finset.card_le_card contain
    _ ≤ (L.card : ℝ) + H.card := by exact_mod_cast Finset.card_union_le L H
    _ ≤ _ := by linarith only [lows,highs]

/-- A deviating cut forces many exceptional degrees on its source side. -/
theorem exceptional_count_of_deviation (G : SimpleGraph V) (X U W : Finset V) (h : ℕ)
    {d a C : ℝ} (d0 : 0 ≤ d) (a0 : 0 ≤ a)
    (up : U.Nonempty) (wp : W.Nonempty) (subU : U ⊆ X)
    (room : h ≤ U.card) (gap : C*h ≤ a*U.card) (densityCap : d ≤ C)
    (cut : ∀ Z ⊆ U, Z.card = h →
      ((G.interedges Z W).card : ℝ) ≤ C*h*W.card)
    (deviation : 2*a < |SparsePairs.density G U W - d|) :
    h < (U ∩ exceptional G X W d a).card := by
  have Wpos : 0 < (W.card : ℝ) := by exact_mod_cast wp.card_pos
  by_cases above : d+2*a < SparsePairs.density G U W
  · have many := high_degree_witnesses G U W h (add_nonneg d0 a0) up wp room gap cut above
    apply many.trans_le (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨xU,high⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_inter.mpr ⟨xU,Finset.mem_filter.mpr ⟨subU xU,?_⟩⟩
    have normalized := (lt_div_iff₀ Wpos).mpr high
    have abs := le_abs_self (((links G x W).card : ℝ)/W.card-d)
    linarith only [normalized,abs]
  · have below : SparsePairs.density G U W < d-2*a := by
      by_contra! no
      have close : |SparsePairs.density G U W-d| ≤ 2*a :=
        abs_le.mpr ⟨by linarith only [no], by linarith only [above]⟩
      exact (not_lt_of_ge close) deviation
    have many := low_degree_witnesses G U W h a0 densityCap up wp gap below
    apply many.trans_le (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨xU,low⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_inter.mpr ⟨xU,Finset.mem_filter.mpr ⟨subU xU,?_⟩⟩
    have normalized := (div_lt_iff₀ Wpos).mpr low
    have abs := neg_le_abs (((links G x W).card : ℝ)/W.card-d)
    linarith only [normalized,abs]

/-- A small test set preserving typical degrees certifies that a
deviating source set meets a small, test-dependent exceptional set. -/
theorem compressed_source_witness (G : SimpleGraph V) (X Y U W W₀ : Finset V) (h : ℕ)
    {ε p a b C : ℝ} (εpos : 0 < ε) (a0 : 0 ≤ a)
    (up : U.Nonempty) (wp : W.Nonempty) (w0p : W₀.Nonempty)
    (subU : U ⊆ X) (subW : W ⊆ Y) (largeW : ε*(Y.card : ℝ) ≤ W.card)
    (room : h ≤ U.card) (gap : C*h ≤ a*U.card) (slack : ε*p+b ≤ a)
    (reg : SparsePairs.Regular G ε p X Y)
    (densityCap : SparsePairs.density G X Y ≤ C)
    (cut : ∀ Z ⊆ U, Z.card = h →
      ((G.interedges Z W₀).card : ℝ) ≤ C*h*W₀.card)
    (preserve : ∀ x ∈ X,
      |((links G x W).card : ℝ)/W.card - SparsePairs.density G X Y| ≤ ε*p →
      |((links G x W₀).card : ℝ)/W₀.card - ((links G x W).card : ℝ)/W.card| ≤ b)
    (deviation : 2*a < |SparsePairs.density G U W₀ - SparsePairs.density G X Y|) :
    ((exceptional G X W₀ (SparsePairs.density G X Y) a).card : ℝ) ≤ 2*ε*X.card ∧
      h < (U ∩ exceptional G X W₀ (SparsePairs.density G X Y) a).card := by
  let d := SparsePairs.density G X Y
  let E := exceptional G X W₀ d a
  change 2*a < |SparsePairs.density G U W₀ - d| at deviation
  change (E.card : ℝ) ≤ 2*ε*X.card ∧ h < (U ∩ E).card
  have contained : E ⊆ exceptional G X W d (ε*p) := by
    intro x hx
    obtain ⟨xX, far⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨xX,?_⟩
    by_contra! typical
    have saved := preserve x xX typical
    have triangle := abs_sub_le (((links G x W₀).card : ℝ)/W₀.card)
      (((links G x W).card : ℝ)/W.card) d
    linarith only [far,saved,typical,triangle,slack]
  constructor
  · refine le_trans ?_ (few_exceptional_of_regular G X Y W εpos wp subW largeW reg)
    exact_mod_cast Finset.card_le_card contained
  · exact exceptional_count_of_deviation G X U W₀ h (SparsePairs.density_nonneg G X Y)
      a0 up w0p subU room gap densityCap cut deviation


private theorem density_comm (G : SimpleGraph V) (U W : Finset V) :
    SparsePairs.density G U W = SparsePairs.density G W U := by
  unfold SparsePairs.density SimpleGraph.interedges
  rw [@Rel.card_interedges_comm V G.Adj _ G.symm U W, mul_comm ((U.card : ℝ))]

/-- If a source sample contains no compressed witness, each large
subset of that sample has few atypical-degree vertices in the entire
target cell. The tests may come from any family with the stated
degree-preservation property. -/
theorem small_target_of_no_source_witness
    (G : SimpleGraph V) (X Y A U : Finset V) (tests : Finset (Finset V)) (h : ℕ)
    {ε p a b C α : ℝ} (εpos : 0 < ε) (a0 : 0 ≤ a) (αpos : 0 < α)
    (up : U.Nonempty) (yp : Y.Nonempty) (subU : U ⊆ A) (subA : A ⊆ X)
    (room : h ≤ U.card) (gap : C*h ≤ a*U.card) (slack : ε*p+b ≤ a) (smallEps : ε ≤ α)
    (reg : SparsePairs.Regular G ε p X Y)
    (densityCap : SparsePairs.density G X Y ≤ C)
    (cut : ∀ T ∈ tests, ∀ Z ⊆ U, Z.card = h →
      ((G.interedges Z T).card : ℝ) ≤ C*h*T.card)
    (hasTest : ∀ W ⊆ Y, α*(Y.card : ℝ) ≤ W.card →
      ∃ T ∈ tests, T ⊆ W ∧ T.Nonempty ∧ ∀ x ∈ X,
        |((links G x W).card : ℝ)/W.card - SparsePairs.density G X Y| ≤ ε*p →
        |((links G x T).card : ℝ)/T.card - ((links G x W).card : ℝ)/W.card| ≤ b)
    (clean : ∀ T ∈ tests,
      ((exceptional G X T (SparsePairs.density G X Y) a).card : ℝ) ≤ 2*ε*X.card →
      (A ∩ exceptional G X T (SparsePairs.density G X Y) a).card ≤ h) :
    ((exceptional G Y U (SparsePairs.density G X Y) (2*a)).card : ℝ) ≤ 2*α*Y.card := by
  let d := SparsePairs.density G X Y
  let L := Y.filter fun y => ((links G y U).card : ℝ) < (d-2*a)*U.card
  let H := Y.filter fun y => (d+2*a)*U.card < ((links G y U).card : ℝ)
  have Ypos : 0 < (Y.card : ℝ) := by exact_mod_cast yp.card_pos
  have Upos : 0 < (U.card : ℝ) := by exact_mod_cast up.card_pos
  have impossible (W : Finset V) (wY : W ⊆ Y) (large : α*(Y.card : ℝ) ≤ W.card)
      (deviates : ∀ T ⊆ W, T.Nonempty → 2*a < |SparsePairs.density G U T - d|) : False := by
    obtain ⟨T, inTests, subT, tp, preserve⟩ := hasTest W wY large
    have Wpos : 0 < (W.card : ℝ) := (mul_pos αpos Ypos).trans_le large
    have wp : W.Nonempty := Finset.card_pos.mp (by exact_mod_cast Wpos)
    have enough : ε*(Y.card : ℝ) ≤ W.card :=
      (mul_le_mul_of_nonneg_right smallEps Ypos.le).trans large
    obtain ⟨rare,many⟩ := compressed_source_witness G X Y U W T h εpos a0
      up wp tp (subU.trans subA) wY enough room gap slack reg densityCap
      (cut T inTests) preserve (deviates T subT tp)
    have mono : U ∩ exceptional G X T d a ⊆ A ∩ exceptional G X T d a :=
      Finset.inter_subset_inter subU (Subset.refl _)
    exact (not_lt_of_ge (clean T inTests rare)) (many.trans_le (Finset.card_le_card mono))
  have lows : (L.card : ℝ) ≤ α*Y.card := by
    by_contra! contra
    refine impossible L (Finset.filter_subset _ _) contra.le ?_
    intro T subT tp
    have low := density_lt_of_all_low G T U tp up fun y hy =>
      (Finset.mem_filter.mp (subT hy)).2
    rw [density_comm] at low
    have abs := neg_le_abs (SparsePairs.density G U T - d)
    linarith only [low,abs]
  have highs : (H.card : ℝ) ≤ α*Y.card := by
    by_contra! contra
    refine impossible H (Finset.filter_subset _ _) contra.le ?_
    intro T subT tp
    have high := density_gt_of_all_high G T U tp up fun y hy =>
      (Finset.mem_filter.mp (subT hy)).2
    rw [density_comm] at high
    have abs := le_abs_self (SparsePairs.density G U T - d)
    linarith only [high,abs]
  have contain : exceptional G Y U d (2*a) ⊆ L ∪ H := by
    intro x hx
    obtain ⟨xY, deviation⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_union.mpr
    by_contra! neither
    apply (not_lt_of_ge (abs_le.mpr ⟨?_,?_⟩)) deviation
    · have lo : (d-2*a)*U.card ≤ ((links G x U).card : ℝ) :=
        le_of_not_gt fun h => neither.1 (Finset.mem_filter.mpr ⟨xY,h⟩)
      have norm := (le_div_iff₀ Upos).mpr lo
      linarith only [norm]
    · have hi : ((links G x U).card : ℝ) ≤ (d+2*a)*U.card :=
        le_of_not_gt fun h => neither.2 (Finset.mem_filter.mpr ⟨xY,h⟩)
      have norm := (div_le_iff₀ Upos).mpr hi
      linarith only [norm]
  calc
    _ ≤ ((L ∪ H).card : ℝ) := by exact_mod_cast Finset.card_le_card contain
    _ ≤ (L.card : ℝ) + H.card := by exact_mod_cast Finset.card_union_le L H
    _ ≤ _ := by linarith only [lows,highs]

/-- Avoiding the target degree-exception sets gives a uniform density
window on all large subcuts, and hence both regularity and density
inheritance for the sampled pair. -/
theorem regular_of_few_target_exceptions (G : SimpleGraph V) (A B Y : Finset V) (h : ℕ)
    {η p d a C : ℝ} (ηpos : 0 < η) (η1 : η ≤ 1) (d0 : 0 ≤ d) (a0 : 0 ≤ a)
    (margin : 8*a ≤ η*p) (densityCap : d ≤ C)
    (ap : A.Nonempty) (bp : B.Nonempty) (by' : B ⊆ Y) (apart : Disjoint A B)
    (room : (h : ℝ) ≤ η*B.card) (gap : C*h ≤ 2*a*(η*B.card))
    (cut : ∀ U ⊆ A, η*(A.card : ℝ) ≤ U.card → ∀ Z ⊆ B, Z.card = h →
      ((G.interedges Z U).card : ℝ) ≤ C*h*U.card)
    (clean : ∀ U ⊆ A, η*(A.card : ℝ) ≤ U.card →
      (B ∩ exceptional G Y U d (2*a)).card ≤ h) :
    SparsePairs.Regular G η p A B ∧ |SparsePairs.density G A B - d| ≤ 4*a := by
  have Apos : 0 < (A.card : ℝ) := by exact_mod_cast ap.card_pos
  have Bpos : 0 < (B.card : ℝ) := by exact_mod_cast bp.card_pos
  have window (U T : Finset V) (uA : U ⊆ A) (tB : T ⊆ B)
      (largeU : η*(A.card : ℝ) ≤ U.card) (largeT : η*(B.card : ℝ) ≤ T.card) :
      |SparsePairs.density G U T - d| ≤ 4*a := by
    by_contra! far
    have Upos := (mul_pos ηpos Apos).trans_le largeU
    have Tpos := (mul_pos ηpos Bpos).trans_le largeT
    have up : U.Nonempty := Finset.card_pos.mp (by exact_mod_cast Upos)
    have tp : T.Nonempty := Finset.card_pos.mp (by exact_mod_cast Tpos)
    have fit : h ≤ T.card := by exact_mod_cast room.trans largeT
    have gapT := gap.trans (mul_le_mul_of_nonneg_left largeT (by positivity : 0 ≤ 2*a))
    have deviation : 2*(2*a) < |SparsePairs.density G T U - d| := by
      rw [density_comm]
      linarith only [far]
    have many := exceptional_count_of_deviation G Y T U h d0 (by positivity : 0 ≤ 2*a)
      tp up (tB.trans by') fit gapT densityCap
      (fun Z zT card => cut U uA largeU Z (zT.trans tB) card) deviation
    have mono : T ∩ exceptional G Y U d (2*a) ⊆ B ∩ exceptional G Y U d (2*a) :=
      Finset.inter_subset_inter tB (Subset.refl _)
    exact (not_lt_of_ge (clean U uA largeU)) (many.trans_le (Finset.card_le_card mono))
  have inherited : |SparsePairs.density G A B - d| ≤ 4*a :=
    window A B (Subset.refl _) (Subset.refl _)
      (by simpa using mul_le_mul_of_nonneg_right η1 Apos.le)
      (by simpa using mul_le_mul_of_nonneg_right η1 Bpos.le)
  refine ⟨⟨apart,?_⟩,inherited⟩
  intro U subU W subW largeU largeW
  have near := window U W subU subW largeU largeW
  have triangle := abs_sub_le (SparsePairs.density G U W) d (SparsePairs.density G A B)
  rw [abs_sub_comm d (SparsePairs.density G A B)] at triangle
  linarith only [triangle, near, inherited, margin]

end SteinerInheritanceCompression

