import notes.Erdos559.SteinerCanonicalDenseEvents
import notes.Erdos559.SteinerCanonicalHostPackingFromLayers
import notes.Erdos559.SteinerDeletionLayerRate
import notes.Erdos559.SteinerSelectedLayerHostRates
import notes.Erdos559.SteinerSparseAmbientRates
import notes.Erdos559.SteinerAmbientAccuracy

/-!
# Canonical host selection for the deletion argument

The matching supply gives a fixed positive fraction of the expected degree.
At this layer count, the dense events, edge budget and compatible sparse
draws can use one canonical host.
-/

open Filter Topology Finset SimpleGraph FiniteBernoulli
open scoped Classical
open SteinerCanonicalHostPacking SteinerDeletionLayerRate SteinerLayerUniformRates
open SteinerTaggedRateCalibration SteinerUnionRate SteinerSelectedLayerHost
open SteinerInheritanceCanonicalParameters SteinerInheritanceIntegerParameters

namespace SteinerCanonicalDeletionSelection

/-- Convert any available family of matching layers at the deletion count
to the canonical packing. The layer budget follows from the count. -/
theorem eventually_pack {S : Type*} {l : Filter S} (n : S → ℕ)
    {C : ℕ} (C2 : 2 ≤ C) {δ η : ℝ} (δ0 : 0 < δ)
    (blocks selected : ∀ a, Finset (Finset (Fin (n a))))
    (design : ∀ a, SteinerCut.PairDesign id (blocks a))
    (uniform : ∀ a, ∀ b ∈ blocks a, b.card = C) (grow : Tendsto n l atTop)
    (sub : ∀ᶠ a in l, selected a ⊆ blocks a)
    (chosen : ∀ᶠ a in l,
      SteinerTaggedLayerSelection.HasTaggedLayers id (selected a) C (layerCount C δ (n a)) η)
    (baseFit : ∀ᶠ a in l, ((SteinerCut.blockGraph id (selected a)).edgeSet.ncard : ℝ) ≤
      (n a : ℝ)^2 * SteinerMatchingRates.probability δ (n a)) :
    ∀ᶠ a in l, Nonempty (Reindexed (selected a) C (layerCount C δ (n a)) δ η) := by
  have counts := grow.eventually (eventually_count_bounds C2 δ0)
  filter_upwards [sub, chosen, baseFit, counts] with a ha hc hb hcount
  exact SteinerCanonicalHostPackingFromLayers.of_layers (blocks a) (selected a)
    ha C2 (design a) (uniform a) hc hb hcount.2.2.2.2

set_option maxHeartbeats 1300000 in
/-- Select the canonical activation using the monochromatic order fraction
already chosen before the base. -/
theorem eventually_choose_of_mono {S : Type*} {l : Filter S} (n : S → ℕ)
    (selected : ∀ a, Finset (Finset (Fin (n a)))) {C D k : ℕ}
    (C15 : 15 ≤ C)
    {δ ε γMono γTransfer μ ηMatch γUpper β βCut μCut : ℝ}
    (δ0 : 0 < δ) (δ1 : δ < 1 / 10)
    (μ0 : 0 < μ) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (gap : ε < γTransfer)
    (γUpper0 : 0 < γUpper) (γUpper1 : γUpper ≤ 1) (scale : γUpper ≤ μ)
    (βCut0 : 0 < βCut) (μCut0 : 0 < μCut)
    (grow : Tendsto n l atTop)
    (available : ∀ᶠ a in l, Nonempty (Reindexed (selected a) C (layerCount C δ (n a)) δ ηMatch))
    (monoCertificate : SteinerCanonicalDenseEvents.MonoCertificate C D k γMono β)
    (lossRoom : ∀ᶠ a in l, 4 * (⌈ηMatch * (n a : ℝ)⌉₊ : ℝ) ≤ γMono * (n a : ℝ))
    (mCut : S → ℕ) (large : ∀ᶠ a in l, μCut * (n a : ℝ) ≤ mCut a)
    (ambient : ∀ a, Finset (Sym2 (Fin (n a))) → Prop)
    (ambientSmall : Tendsto (fun a => eventMass (⊤ : SimpleGraph (Fin (n a))).edgeFinset
      (unionRate (layerCount C δ (n a)) (tagRate (C^2) (rate (n a))))
      (fun E => ¬ambient a E)) l (𝓝 0)) :
    ∀ᶠ a in l,
      ∃ R : Reindexed (selected a) C (layerCount C δ (n a)) δ ηMatch, ∃ A ⊆ R.packing.activations,
        GoodActivation R.packing δ γUpper βCut (mCut a)
          (SteinerCanonicalDenseEvents.Good R γMono β βCut μCut D k) A ∧
        ∀ red : SimpleGraph (Fin (n a)), red ≤ R.packing.host A →
          ∃ T, Compatible R.packing A (tagRate (C^2) (rate (n a))) ε γTransfer μ (ambient a) red T := by
  let U := {a : S // Nonempty (Reindexed (selected a) C (layerCount C δ (n a)) δ ηMatch)}
  let π : U → S := Subtype.val
  let l' : Filter U := l.comap π
  let N (a : U) := n (π a)
  let z (a : U) := layerCount C δ (N a)
  let q (a : U) := tagRate (C^2) (rate (N a))
  let R (a : U) : Reindexed (selected (π a)) C (z a) δ ηMatch := a.property.some
  have lift : Tendsto π l' l := tendsto_comap
  have grow' : Tendsto N l' atTop := grow.comp lift
  have growCard : Tendsto (fun a => Fintype.card (Fin (N a))) l' atTop := by
    simpa only [Fintype.card_fin] using grow'
  have C2 : 2 ≤ C := by omega
  have C0 : 0 < C := by omega
  have Cpos : 0 < (C : ℝ) := by exact_mod_cast C0
  have δHalf : δ < 1 / 2 := δ1.trans (by norm_num)
  have counts := grow'.eventually (eventually_count_bounds C2 δ0)
  have low : ∀ᶠ a in l', (1 / (6 * (C : ℝ))) * (N a : ℝ)^(1/2+δ : ℝ) ≤
      ((R a).packing.layers.card : ℝ) := by
    filter_upwards [counts] with a hc
    rw [(R a).tagCount]
    simpa only [z, one_div, div_eq_mul_inv, one_mul, mul_comm] using hc.2.2.1
  have high : ∀ᶠ a in l', (z a : ℝ) ≤ (1 : ℝ) * (N a : ℝ)^(1/2+δ : ℝ) := by
    filter_upwards [counts] with a hc
    simpa only [z, one_mul] using hc.2.2.2.1
  have highLayers : ∀ᶠ a in l', ((R a).packing.layers.card : ℝ) ≤
      (1 : ℝ) * (N a : ℝ)^(1/2+δ : ℝ) := by
    filter_upwards [high] with a ha
    simpa only [(R a).tagCount] using ha
  have mono := SteinerCanonicalDenseEvents.whp_of_mono N z (fun a => selected (π a))
    C2 (by norm_num : (0 : ℝ) ≤ 1) δ1 δHalf R grow' high
      βCut0 μCut0 monoCertificate (lossRoom.comap π)
  have qMem (a : U) : q a ∈ Set.Icc (0 : ℝ) 1 :=
    SteinerTaggedCountBounds.tag_rate_mem (C^2) (N a)
  have act (a : U) : rate (Fintype.card (Fin (N a))) = unionRate (C^2) (q a) := by
    simpa only [Fintype.card_fin, q] using
      (SteinerTaggedRateWindow.exact_activation (pow_pos C0 2) (N a)).symm
  have edge : Tendsto (fun a =>
      eventMass (R a).packing.activations (rate (N a)) (fun A => ¬(R a).packing.EdgeBound δ A))
      l' (𝓝 0) := by
    have inverse := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop.comp grow')
    have inverse' : Tendsto (fun a => 1 / (N a : ℝ)) l' (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using inverse
    apply squeeze_zero' (Eventually.of_forall fun a => event_nonneg _
      (rate_mem (N a)).1 (rate_mem (N a)).2 _) ?_ inverse'
    filter_upwards [grow'.eventually (SteinerFixedHostBudget.eventually_failure_bound C C15 δ0 δHalf)]
      with a bound
    convert bound (R a).packing (Fintype.card_fin _) (R a).valid using 1
    exact congrArg (fun dec : DecidableEq (Fin (z a) × Finset (Finset (Fin (N a)))) =>
      @eventMass _ dec (R a).packing.activations (rate (N a))
        (fun A => ¬(R a).packing.EdgeBound δ A)) (Subsingleton.elim _ _)
  let ambientMass (a : U) (dec : DecidableEq (Fin (N a))) : ℝ :=
    letI := dec
    eventMass (⊤ : SimpleGraph (Fin (N a))).edgeFinset
      (unionRate (z a) (q a)) (fun E => ¬ambient (π a) E)
  have ambient' : Tendsto (fun a =>
      letI := Classical.decEq (Fin (N a))
      eventMass (⊤ : SimpleGraph (Fin (N a))).edgeFinset
        (unionRate (R a).packing.layers.card (q a)) (fun E => ¬ambient (π a) E)) l' (𝓝 0) := by
    apply (ambientSmall.comp lift).congr'
    apply Eventually.of_forall
    intro a
    simp only [Function.comp_apply, (R a).tagCount]
    exact congrArg (ambientMass a) (Subsingleton.elim _ _)
  let activationMass (a : U) (dec : DecidableEq (Fin (z a) × Finset (Finset (Fin (N a)))))
      (P : Finset (Fin (z a) × Finset (Finset (Fin (N a)))) → Prop) : ℝ :=
    letI := dec
    eventMass (R a).packing.activations (rate (N a)) P
  have good := SteinerSelectedLayerHost.eventually_choose
    (fun a => Fin (z a)) (fun a => Finset (Fin (N a))) (fun a => Fin (N a))
    C0 (fun a => (R a).packing) q growCard
    (by positivity : 0 < 1 / (6 * (C : ℝ))) (by norm_num : (0 : ℝ) ≤ 1)
    δ0.le δ1 μ0 ε0 ε1 gap γUpper0 γUpper1 scale βCut0 μCut0
    (fun a => (qMem a).1) (fun a => (qMem a).2) act
    (by simpa only [Fintype.card_fin] using low)
    (by simpa only [Fintype.card_fin] using highLayers) (fun a => mCut (π a))
    (by simpa only [Fintype.card_fin] using large.comap π)
    (fun a => SteinerCanonicalDenseEvents.Good (R a) γMono β βCut μCut D k)
    (fun a => ambient (π a))
    (by
      simp only [Fintype.card_fin]
      apply mono.congr'
      exact Eventually.of_forall fun a =>
        congrArg (fun dec => activationMass a dec _) (Subsingleton.elim _ _))
    (by
      simp only [Fintype.card_fin]
      apply edge.congr'
      exact Eventually.of_forall fun a =>
        congrArg (fun dec => activationMass a dec _) (Subsingleton.elim _ _))
    ambient'
  have forIndex := Filter.eventually_comap.mp good
  filter_upwards [available, forIndex] with a ha hgood
  let u : U := ⟨a, ha⟩
  obtain ⟨A, hA, dense, draws⟩ := hgood u rfl
  exact ⟨R u, A, hA, dense, draws⟩

/-- Select one dense activation at the deletion count. Every colouring of
its host admits compatible sparse draws for both colours. -/
theorem eventually_choose {S : Type*} {l : Filter S} (n : S → ℕ)
    (selected : ∀ a, Finset (Finset (Fin (n a)))) {C D k t : ℕ}
    (C15 : 15 ≤ C) (hD : 0 < D) (hk : 0 < k) (ht : 0 < t)
    {δ ε γ μ η βCut μCut : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1 / 10)
    (μ0 : 0 < μ) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (gap : ε < γ)
    (η0 : 0 < η) (η1 : η ≤ 1) (scale : η ≤ μ) (βCut0 : 0 < βCut) (μCut0 : 0 < μCut)
    (grow : Tendsto n l atTop)
    (available : ∀ᶠ a in l, Nonempty (Reindexed (selected a) C (layerCount C δ (n a)) δ η))
    (ramseyRoom : 4 * ((t + t).choose t : ℝ) ≤ γ * C)
    (blueRoom : (D + D^2) * k ≤ t)
    (leftRoom : let J := (D + 1) * k; 2 * (2 * (16 * J^2))^2 * ((D + D^2) * k) ≤ t)
    (rightRoom : let J := (D + 1) * k;
      (2 * (2 * (16 * J^2)) * ((D + D^2) * k)) * 2^(2 * (2 * (16 * J^2)) * ((D + D^2) * k)) < t)
    (lossRoom : ∀ᶠ a in l, 4 * (⌈η * (n a : ℝ)⌉₊ : ℝ) ≤ γ * (n a : ℝ))
    (mCut : S → ℕ) (large : ∀ᶠ a in l, μCut * (n a : ℝ) ≤ mCut a)
    (ambient : ∀ a, Finset (Sym2 (Fin (n a))) → Prop)
    (ambientSmall : Tendsto (fun a => eventMass (⊤ : SimpleGraph (Fin (n a))).edgeFinset
      (unionRate (layerCount C δ (n a)) (tagRate (C^2) (rate (n a))))
      (fun E => ¬ambient a E)) l (𝓝 0)) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ a in l,
      ∃ R : Reindexed (selected a) C (layerCount C δ (n a)) δ η, ∃ A ⊆ R.packing.activations,
        GoodActivation R.packing δ η βCut (mCut a)
          (SteinerCanonicalDenseEvents.Good R γ β βCut μCut D k) A ∧
        ∀ red : SimpleGraph (Fin (n a)), red ≤ R.packing.host A →
          ∃ T, Compatible R.packing A (tagRate (C^2) (rate (n a))) ε γ μ (ambient a) red T := by
  have C0 : 0 < C := by omega
  obtain ⟨β, β0, mono⟩ := SteinerCanonicalDenseEvents.exists_mono_certificate C D k t C0 hD hk ht
    (ε0.trans gap) ramseyRoom blueRoom leftRoom rightRoom
  exact ⟨β, β0, eventually_choose_of_mono n selected C15 δ0 δ1 μ0 ε0 ε1 gap
    η0 η1 scale βCut0 μCut0 grow available mono lossRoom mCut large ambient ambientSmall⟩

/-- The four local ambient properties at the exact sparse union rate. -/
def LocalAmbient (C : ℕ) (δ κ ξ γ ε η K α slack a : ℝ) (N : ℕ)
    (E : Finset (Sym2 (Fin N))) : Prop :=
  let p := unionRate (layerCount C δ N) (tagRate (C^2) (rate N))
  SteinerSparseAmbient.Good E (trialSize N p)
    (fun M => candidates κ M p) (cellSize ξ) γ ε η p K α slack a

set_option maxHeartbeats 4500000 in
/-- The actual layer count stays in the certified ambient rate window.
The tolerance may be capped before it is used for both sparse draws. -/
theorem exists_local_tolerance {C : ℕ} (C2 : 2 ≤ C)
    {δlo δ δhi κ ξ γ η K α slack a cap : ℝ}
    (δlo0 : 0 < δlo) (δloδ : δlo < δ) (δδhi : δ < δhi) (δhiHalf : δhi < 1 / 2)
    (κ0 : 0 < κ) (ξ0 : 0 < ξ) (γ0 : 0 < γ) (η0 : 0 < η) (η1 : η ≤ 1)
    (a0 : 0 < a) (α0 : 0 ≤ α) (reserve : 6 * (Real.log 4 + 1) ≤ K * α)
    (slack0 : 0 < slack) (slack1 : slack ≤ 1) (cap0 : 0 < cap) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ cap ∧ Tendsto (fun N : ℕ =>
      eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset
        (unionRate (layerCount C δ N) (tagRate (C^2) (rate N)))
        (fun E => ¬LocalAmbient C δ κ ξ γ ε η K α slack a N E)) atTop (𝓝 0) := by
  obtain ⟨ε', ε'0, sparse⟩ := SteinerSparseAmbientRates.exists_tolerance_on_window
    δlo0 δhiHalf κ0 ξ0 η0 η1
  let ε := min ε' cap
  refine ⟨ε, lt_min ε'0 cap0, min_le_right _ _, ?_⟩
  let p (N : ℕ) := unionRate (layerCount C δ N) (tagRate (C^2) (rate N))
  have pMem (N : ℕ) : p N ∈ Set.Icc (0 : ℝ) 1 := by
    have qMem := SteinerTaggedCountBounds.tag_rate_mem (C^2) N
    unfold p unionRate
    exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr qMem.2) (by linarith only [qMem.1])),
      sub_le_self _ (pow_nonneg (sub_nonneg.mpr qMem.2) _)⟩
  apply squeeze_zero' (Eventually.of_forall fun N => event_nonneg _ (pMem N).1 (pMem N).2 _) ?_
    SteinerSparseAmbientRates.error_tendsto_zero
  have window := eventually_sparse_rate_window C2 δlo0 δloδ δδhi δhiHalf
  have tail := sparse γ0 a0 α0 reserve slack0 slack1
  filter_upwards [window, tail] with N hRate tailN
  have wide := tailN (p N) hRate.1 hRate.2
  have narrow := SteinerAmbientAccuracy.failure_le
    (⊤ : SimpleGraph (Fin N)).edgeFinset (pMem N).1 (pMem N).2
    (min_le_left ε' cap) (r := trialSize N (p N)) (want := fun M => candidates κ M (p N))
    (covers := cellSize ξ) (γ := γ) (η := η) (K := K) (α := α) (slack := slack) (a := a)
  have decEq : (fun x y : Fin N => Classical.propDecidable (x = y)) =
      instDecidableEqFin N := Subsingleton.elim _ _
  try rw [decEq] at narrow
  exact narrow.trans wide

set_option maxHeartbeats 4500000 in
/-- Choose the sparse ambient tolerance before fixing the block size,
sampling exponent and minimum regional fraction. -/
theorem exists_local_tolerance_before_geometry
    {δlo δhi κ ξ η cap : ℝ} (δlo0 : 0 < δlo) (δhiHalf : δhi < 1 / 2)
    (κ0 : 0 < κ) (ξ0 : 0 < ξ) (η0 : 0 < η) (η1 : η ≤ 1) (cap0 : 0 < cap) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ cap ∧ ∀ {C : ℕ}, 2 ≤ C → ∀ {δ γ K α slack a : ℝ},
      δlo < δ → δ < δhi → 0 < γ → 0 < a → 0 ≤ α → 6 * (Real.log 4 + 1) ≤ K * α →
      0 < slack → slack ≤ 1 → Tendsto (fun N : ℕ =>
        eventMass (⊤ : SimpleGraph (Fin N)).edgeFinset
          (unionRate (layerCount C δ N) (tagRate (C^2) (rate N)))
          (fun E => ¬LocalAmbient C δ κ ξ γ ε η K α slack a N E)) atTop (𝓝 0) := by
  obtain ⟨ε', ε'0, sparse⟩ := SteinerSparseAmbientRates.exists_tolerance_on_window
    δlo0 δhiHalf κ0 ξ0 η0 η1
  let ε := min ε' cap
  refine ⟨ε, lt_min ε'0 cap0, min_le_right _ _, ?_⟩
  intro C C2 δ γ K α slack a δloδ δδhi γ0 a0 α0 reserve slack0 slack1
  let p (N : ℕ) := unionRate (layerCount C δ N) (tagRate (C^2) (rate N))
  have pMem (N : ℕ) : p N ∈ Set.Icc (0 : ℝ) 1 := by
    have qMem := SteinerTaggedCountBounds.tag_rate_mem (C^2) N
    unfold p unionRate
    exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr qMem.2) (by linarith only [qMem.1])),
      sub_le_self _ (pow_nonneg (sub_nonneg.mpr qMem.2) _)⟩
  apply squeeze_zero' (Eventually.of_forall fun N => event_nonneg _ (pMem N).1 (pMem N).2 _) ?_
    SteinerSparseAmbientRates.error_tendsto_zero
  have window := eventually_sparse_rate_window C2 δlo0 δloδ δδhi δhiHalf
  have tail := sparse γ0 a0 α0 reserve slack0 slack1
  filter_upwards [window, tail] with N hRate tailN
  have wide := tailN (p N) hRate.1 hRate.2
  have narrow := SteinerAmbientAccuracy.failure_le
    (⊤ : SimpleGraph (Fin N)).edgeFinset (pMem N).1 (pMem N).2
    (min_le_left ε' cap) (r := trialSize N (p N)) (want := fun M => candidates κ M (p N))
    (covers := cellSize ξ) (γ := γ) (η := η) (K := K) (α := α) (slack := slack) (a := a)
  have decEq : (fun x y : Fin N => Classical.propDecidable (x = y)) =
      instDecidableEqFin N := Subsingleton.elim _ _
  try rw [decEq] at narrow
  exact narrow.trans wide

/-- The exact deletion activation has the dense, edge and ambient
guarantees simultaneously on a single canonical host. -/
theorem eventually_choose_local {S : Type*} {l : Filter S} (n : S → ℕ)
    (selected : ∀ a, Finset (Finset (Fin (n a)))) {C D k t : ℕ}
    (C15 : 15 ≤ C) (hD : 0 < D) (hk : 0 < k) (ht : 0 < t)
    {δlo δ δhi γ μ η βCut μCut : ℝ}
    (δlo0 : 0 < δlo) (δloδ : δlo < δ) (δδhi : δ < δhi) (δhiHalf : δhi < 1 / 2)
    (δ1 : δ < 1 / 10) (γ0 : 0 < γ) (μ0 : 0 < μ)
    (η0 : 0 < η) (η1 : η ≤ 1) (scale : η ≤ μ) (βCut0 : 0 < βCut) (μCut0 : 0 < μCut)
    (grow : Tendsto n l atTop)
    (available : ∀ᶠ a in l, Nonempty (Reindexed (selected a) C (layerCount C δ (n a)) δ η))
    (ramseyRoom : 4 * ((t + t).choose t : ℝ) ≤ γ * C)
    (blueRoom : (D + D^2) * k ≤ t)
    (leftRoom : let J := (D + 1) * k; 2 * (2 * (16 * J^2))^2 * ((D + D^2) * k) ≤ t)
    (rightRoom : let J := (D + 1) * k;
      (2 * (2 * (16 * J^2)) * ((D + D^2) * k)) * 2^(2 * (2 * (16 * J^2)) * ((D + D^2) * k)) < t)
    (lossRoom : ∀ᶠ a in l, 4 * (⌈η * (n a : ℝ)⌉₊ : ℝ) ≤ γ * (n a : ℝ))
    (mCut : S → ℕ) (large : ∀ᶠ a in l, μCut * (n a : ℝ) ≤ mCut a)
    {κ ξ γAmbient ηAmbient K α slack r cap : ℝ}
    (κ0 : 0 < κ) (ξ0 : 0 < ξ) (γAmbient0 : 0 < γAmbient)
    (ηAmbient0 : 0 < ηAmbient) (ηAmbient1 : ηAmbient ≤ 1)
    (r0 : 0 < r) (α0 : 0 ≤ α) (reserve : 6 * (Real.log 4 + 1) ≤ K * α)
    (slack0 : 0 < slack) (slack1 : slack ≤ 1) (cap0 : 0 < cap) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ cap ∧ ε < γ ∧ ∃ β : ℝ, 0 < β ∧ ∀ᶠ a in l,
      0 < layerCount C δ (n a) ∧
      ∃ R : Reindexed (selected a) C (layerCount C δ (n a)) δ η, ∃ A ⊆ R.packing.activations,
        GoodActivation R.packing δ η βCut (mCut a)
          (SteinerCanonicalDenseEvents.Good R γ β βCut μCut D k) A ∧
        ∀ red : SimpleGraph (Fin (n a)), red ≤ R.packing.host A →
          ∃ T, Compatible R.packing A (tagRate (C^2) (rate (n a))) ε γ μ
            (LocalAmbient C δ κ ξ γAmbient ε ηAmbient K α slack r (n a)) red T := by
  have C2 : 2 ≤ C := by omega
  have δ0 := δlo0.trans δloδ
  let cap' := min cap (min 1 (γ / 2))
  have cap'0 : 0 < cap' := lt_min cap0 (lt_min zero_lt_one (by positivity))
  obtain ⟨ε, ε0, εcap, small⟩ := exists_local_tolerance C2 δlo0 δloδ δδhi δhiHalf
    κ0 ξ0 γAmbient0 ηAmbient0 ηAmbient1 r0 α0 reserve slack0 slack1 cap'0
  have last : ε ≤ min 1 (γ / 2) := εcap.trans (min_le_right _ _)
  have ε1 : ε ≤ 1 := last.trans (min_le_left _ _)
  have gap : ε < γ := (last.trans (min_le_right _ _)).trans_lt (by linarith only [γ0])
  let ambient a := LocalAmbient C δ κ ξ γAmbient ε ηAmbient K α slack r (n a)
  have ambientSmall : Tendsto (fun a => eventMass (⊤ : SimpleGraph (Fin (n a))).edgeFinset
      (unionRate (layerCount C δ (n a)) (tagRate (C^2) (rate (n a))))
      (fun E => ¬ambient a E)) l (𝓝 0) := small.comp grow
  obtain ⟨β, β0, chosen⟩ := eventually_choose n selected C15 hD hk ht δ0 δ1
    μ0 ε0 ε1 gap η0 η1 scale βCut0 μCut0 grow available ramseyRoom blueRoom leftRoom rightRoom
    lossRoom mCut large ambient ambientSmall
  refine ⟨ε, ε0, εcap.trans (min_le_left _ _), gap, β, β0, ?_⟩
  filter_upwards [chosen, grow.eventually (eventually_count_bounds C2 δ0), grow.eventually_ge_atTop 1]
    with a hchoose hcount hn
  have n0 : 0 < (n a : ℝ) := by exact_mod_cast (show 0 < n a by omega)
  have c0 : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have positive : (0 : ℝ) < layerCount C δ (n a) :=
    (div_pos (Real.rpow_pos_of_pos n0 _) (by positivity)).trans_le hcount.2.2.1
  exact ⟨by exact_mod_cast positive, hchoose⟩

set_option maxHeartbeats 1300000 in
/-- Choose both tolerances before the geometry and the monochromatic order
fraction before the base. Then select the activation on large affine orders. -/
theorem exists_tolerances_then_choose_affine
    {δlo δhi κ ξ ηAmbient sparseCap : ℝ} (δlo0 : 0 < δlo) (δhiHalf : δhi < 1 / 2)
    (κ0 : 0 < κ) (ξ0 : 0 < ξ) (ηAmbient0 : 0 < ηAmbient) (ηAmbient1 : ηAmbient ≤ 1)
    (sparseCap0 : 0 < sparseCap) :
    ∃ εSparse : ℝ, 0 < εSparse ∧ εSparse ≤ sparseCap ∧ ∀ {denseCap : ℝ}, 0 < denseCap →
      ∃ εDense : ℝ, 0 < εDense ∧ εDense ≤ denseCap ∧ εDense ≤ 1 ∧ 4 * εDense ≤ εSparse ∧
        ∀ {γTransfer : ℝ}, εDense < γTransfer →
        ∀ {C minimum t : ℕ}, 15 ≤ C →
        ∀ {γMono : ℝ}, 0 < γMono →
        let k := SteinerHostColourAssembly.coreWidth minimum
        let D := 3 * k + 2
        4 * ((t + t).choose t : ℝ) ≤ γMono * C →
        (D + D^2) * k ≤ t →
        (let J := (D + 1) * k; 2 * (2 * (16 * J^2))^2 * ((D + D^2) * k) ≤ t) →
        (let J := (D + 1) * k;
          (2 * (2 * (16 * J^2)) * ((D + D^2) * k)) * 2^(2 * (2 * (16 * J^2)) * ((D + D^2) * k)) < t) →
        ∃ β : ℝ, 0 < β ∧
        ∀ {δ μ ηMatch γUpper βCut μCut γAmbient K α slack r : ℝ},
        δlo < δ → δ < δhi → δ < 1 / 10 → 0 < μ →
        0 ≤ ηMatch → 4 * ηMatch < γMono →
        0 < γUpper → γUpper ≤ 1 → γUpper ≤ μ → 0 < βCut → 0 < μCut →
        0 < γAmbient → 0 < r → 0 ≤ α → 6 * (Real.log 4 + 1) ≤ K * α →
        0 < slack → slack ≤ 1 →
        ∀ (selected : ∀ d : ℕ, Finset (Finset (Fin (C^d)))),
        (∀ᶠ d : ℕ in atTop, Nonempty (Reindexed (selected d) C (layerCount C δ (C^d)) δ ηMatch)) →
        ∀ᶠ d : ℕ in atTop,
          let N := C^d
          let z := layerCount C δ N
          0 < z ∧ ∃ R : Reindexed (selected d) C z δ ηMatch, ∃ A ⊆ R.packing.activations,
            GoodActivation R.packing δ γUpper βCut ⌈μCut * (N : ℝ)⌉₊
              (SteinerCanonicalDenseEvents.Good R γMono β βCut μCut D k) A ∧
            ∀ red : SimpleGraph (Fin N), red ≤ R.packing.host A →
              ∃ T, Compatible R.packing A (tagRate (C^2) (rate N)) εDense γTransfer μ
                (LocalAmbient C δ κ ξ γAmbient εSparse ηAmbient K α slack r N) red T := by
  obtain ⟨εSparse, εSparse0, εSparseCap, sparse⟩ := exists_local_tolerance_before_geometry
    δlo0 δhiHalf κ0 ξ0 ηAmbient0 ηAmbient1 sparseCap0
  refine ⟨εSparse, εSparse0, εSparseCap, ?_⟩
  intro denseCap denseCap0
  let εDense := min denseCap (min 1 (εSparse / 4))
  have εDense0 : 0 < εDense := lt_min denseCap0 (lt_min zero_lt_one (by positivity))
  have εDense1 : εDense ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have εDenseSparse : 4 * εDense ≤ εSparse := by
    have small : εDense ≤ εSparse / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [small]
  refine ⟨εDense, εDense0, min_le_left _ _, εDense1, εDenseSparse, ?_⟩
  intro γTransfer gap C minimum t C15 γMono γMono0 k D ramseyRoom blueRoom leftRoom rightRoom
  have C2 : 2 ≤ C := by omega
  have C0 : 0 < C := by omega
  have k0 : 0 < k := by dsimp [k, SteinerHostColourAssembly.coreWidth]; positivity
  have D0 : 0 < D := by dsimp [D]; omega
  have t0 : 0 < t := (show 0 < (D + D^2) * k by positivity).trans_le blueRoom
  obtain ⟨β, β0, mono⟩ := SteinerCanonicalDenseEvents.exists_mono_certificate C D k t C0 D0 k0 t0
    γMono0 ramseyRoom blueRoom leftRoom rightRoom
  refine ⟨β, β0, ?_⟩
  intro δ μ ηMatch γUpper βCut μCut γAmbient K α slack r
    δloδ δδhi δ1 μ0 ηMatch0 lossGap γUpper0 γUpper1 scale βCut0 μCut0
    γAmbient0 r0 α0 reserve slack0 slack1 selected available
  have grow : Tendsto (fun d : ℕ => C^d) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (show 1 < C by omega)
  have growR : Tendsto (fun d : ℕ => ((C^d : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grow
  have lossRoom : ∀ᶠ d : ℕ in atTop, 4 * (⌈ηMatch * ((C^d : ℕ) : ℝ)⌉₊ : ℝ) ≤
      γMono * ((C^d : ℕ) : ℝ) := by
    filter_upwards [growR.eventually_ge_atTop (4 / (γMono - 4 * ηMatch))] with d hd
    have room := (div_le_iff₀ (sub_pos.mpr lossGap)).mp hd
    have ceiling := Nat.ceil_lt_add_one
      (mul_nonneg ηMatch0 (Nat.cast_nonneg (C^d)) : 0 ≤ ηMatch * ((C^d : ℕ) : ℝ))
    nlinarith only [room, ceiling]
  let ambient (d : ℕ) := LocalAmbient C δ κ ξ γAmbient εSparse ηAmbient K α slack r (C^d)
  have ambientSmall := (sparse C2 δloδ δδhi γAmbient0 r0 α0 reserve slack0 slack1).comp grow
  have δ0 := δlo0.trans δloδ
  have activation := eventually_choose_of_mono (ε := εDense) (fun d : ℕ => C^d) selected
    C15 δ0 δ1 μ0 εDense0 εDense1 gap γUpper0 γUpper1 scale βCut0 μCut0 grow available
    mono lossRoom (fun d => ⌈μCut * ((C^d : ℕ) : ℝ)⌉₊)
    (Eventually.of_forall fun _ => Nat.le_ceil _) ambient ambientSmall
  filter_upwards [activation, grow.eventually (eventually_count_bounds C2 δ0)] with d chosen count
  have N0 : 0 < ((C^d : ℕ) : ℝ) := by exact_mod_cast (pow_pos C0 d)
  have Cpos : 0 < (C : ℝ) := by exact_mod_cast C0
  have z0 : (0 : ℝ) < layerCount C δ (C^d) :=
    (div_pos (Real.rpow_pos_of_pos N0 _) (by positivity)).trans_le count.2.2.1
  exact ⟨by exact_mod_cast z0, chosen⟩

end SteinerCanonicalDeletionSelection
