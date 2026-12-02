import notes.Erdos559.SteinerSelectedLayerHost
import notes.Erdos559.SteinerTaggedCountBounds

/-!
The dense and sparse probability bounds select one edge-budgeted activation
on which every colouring has compatible sparse draws for both colours.
-/

open Filter Topology Finset SimpleGraph FiniteBernoulli
open scoped Classical
open SteinerFixedHostBudget SteinerLayerCoupling SteinerLayerUniformRates SteinerUnionRate

namespace SteinerSelectedLayerHost

set_option maxHeartbeats 3200000 in
theorem eventually_choose {S : Type*} {l : Filter S} (I J V : S → Type*) [∀ a, Fintype (V a)]
    {C : ℕ} (C0 : 0 < C) (D : ∀ a, Packing (I a) (J a) (V a) C)
    (q : S → ℝ) (grow : Tendsto (fun a => Fintype.card (V a)) l atTop)
    {k K δlo δhi δbudget ε γ μ η β μCut : ℝ} (k0 : 0 < k) (K0 : 0 ≤ K)
    (δlo0 : 0 ≤ δlo) (δhi1 : δhi < 1/10) (μ0 : 0 < μ)
    (ε0 : 0 < ε) (ε1 : ε ≤ 1) (gap : ε < γ) (η0 : 0 < η) (η1 : η ≤ 1)
    (scale : η ≤ μ) (β0 : 0 < β) (μCut0 : 0 < μCut)
    (q0 : ∀ a, 0 ≤ q a) (q1 : ∀ a, q a ≤ 1)
    (activation : ∀ a, rate (Fintype.card (V a)) = unionRate (C^2) (q a))
    (lower : ∀ᶠ a in l, k*(Fintype.card (V a):ℝ)^(1/2+δlo:ℝ) ≤ (D a).layers.card)
    (upper : ∀ᶠ a in l, ((D a).layers.card:ℝ) ≤ K*(Fintype.card (V a):ℝ)^(1/2+δhi:ℝ))
    (mCut : S → ℕ) (large : ∀ᶠ a in l, μCut*(Fintype.card (V a):ℝ) ≤ mCut a)
    (mono : ∀ a, Finset (I a × Finset (J a)) → Prop)
    (ambient : ∀ a, Finset (Sym2 (V a)) → Prop)
    (monoSmall : Tendsto (fun a => eventMass (D a).activations
      (rate (Fintype.card (V a))) (fun A => ¬mono a A)) l (𝓝 0))
    (edgeSmall : Tendsto (fun a => eventMass (D a).activations
      (rate (Fintype.card (V a))) (fun A => ¬(D a).EdgeBound δbudget A)) l (𝓝 0))
    (ambientSmall : Tendsto (fun a => eventMass (⊤ : SimpleGraph (V a)).edgeFinset
      (unionRate (D a).layers.card (q a)) (fun E => ¬ambient a E)) l (𝓝 0)) :
    ∀ᶠ a in l, ∃ A ⊆ (D a).activations,
      GoodActivation (D a) δbudget η β (mCut a) (mono a) A ∧
      ∀ red : SimpleGraph (V a), red ≤ (D a).host A →
        ∃ S, Compatible (D a) A (q a) ε γ μ (ambient a) red S := by
  let n (a : S) := Fintype.card (V a)
  let W (a : S) := fun (_ : I a) j => (D a).blocks j
  let L (a : S) := (D a).layers
  let labels (a : S) := (D a).labels
  let θ : ℝ := 1/4
  let dMass (a : S) := SteinerDenseLayerEvents.failureMass (W a) (L a) (labels a)
    (rate (n a)) η β (mCut a)
  let mMass (a : S) := eventMass (D a).activations (rate (n a)) (fun A => ¬mono a A)
  let eMass (a : S) := eventMass (D a).activations (rate (n a)) (fun A => ¬(D a).EdgeBound δbudget A)
  let aMass (a : S) := eventMass (⊤ : SimpleGraph (V a)).edgeFinset
    (unionRate (L a).card (q a)) (fun E => ¬ambient a E)
  let tail (a : S) := 2*Real.exp (-(n a:ℝ))
  have denseSmall : Tendsto dMass l (𝓝 0) :=
    SteinerDenseLayerEvents.failure_tends_to_zero I J V W L labels
      (fun a => (D a).matching) C0 (fun a => (D a).uniform) grow
      mCut η0 η1 β0 K0 δhi1 μCut0 large upper
  have transfer := SteinerColourDependentSelection.eventually_uniform_transfer_window
    I J V W L labels (fun a => (D a).matching) C0 (fun a => (D a).uniform) q grow
    k0 K0 δlo0 δhi1 μ0 ε0 ε1 gap η1 scale q0 q1 activation lower upper
  have allSmall : Tendsto (fun a => dMass a+mMass a+eMass a+aMass a/θ) l (𝓝 0) := by
    simpa only [zero_add,zero_div] using (((denseSmall.add monoSmall).add edgeSmall).add
      (ambientSmall.div_const θ))
  have tailSmall : Tendsto tail l (𝓝 0) := by
    change Tendsto (fun a => 2*Real.exp (-(n a:ℝ))) l (𝓝 0)
    simpa only [mul_zero,Function.comp_apply,n] using (tendsto_const_nhds (x := (2:ℝ))).mul
      (SteinerUniformExponent.exp_neg_nat_tendsto.comp grow)
  have room := allSmall.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have slack := tailSmall.eventually (gt_mem_nhds (show (0:ℝ) < 3/4 by norm_num))
  filter_upwards [room,slack,transfer,grow.eventually_ge_atTop 2] with a room slack transfer N2
  change 2 ≤ n a at N2
  have N1 : (1:ℝ) < n a := by exact_mod_cast (show 1 < n a by omega)
  have N0 : (0:ℝ) < n a := zero_lt_one.trans N1
  have rate0 : 0 < rate (n a) := div_pos (Real.log_pos N1) N0
  have rate1 : rate (n a) < 1 := (div_lt_iff₀ N0).mpr (by
    have sub := Real.log_le_sub_one_of_pos N0
    linarith only [sub])
  have slack' : θ+tail a < 1 := by
    have cap : tail a < 3/4 := slack
    dsimp [θ]
    linarith only [cap]
  exact choose (D a) δbudget η β (mCut a) (mono a) (ambient a)
    (q0 a) (q1 a) (by norm_num : 0 < θ) rate0 rate1 (activation a)
    (layerBound := dMass a) (monoBound := mMass a) (edgeBound := eMass a)
    (ambientBound := aMass a) (tail := tail a) le_rfl le_rfl le_rfl le_rfl room slack' transfer

set_option maxHeartbeats 2300000 in
/-- The actual tag count and calibrated tag rate satisfy the selection
requirements. The only event estimates left as inputs are monochromatic
layer control and ambient control. -/
theorem eventually_choose_tagged {S : Type*} {l : Filter S} (I J : S → Type*) (n : S → ℕ)
    (grow : Tendsto n l atTop) {C : ℕ} (C15 : 15 ≤ C)
    (D : ∀ a, Packing (I a) (J a) (Fin (n a)) C)
    {δlo δ δbudget ε γ μ η β μCut : ℝ} (δlo0 : 0 ≤ δlo) (δgap : δlo < δ) (δ1 : δ < 1/10)
    (δbudget0 : 0 < δbudget) (δbudget1 : δbudget < 1/2)
    (μ0 : 0 < μ) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (gap : ε < γ)
    (η0 : 0 < η) (η1 : η ≤ 1) (scale : η ≤ μ) (β0 : 0 < β) (μCut0 : 0 < μCut)
    (valid : ∀ᶠ a in l, (D a).Valid δbudget)
    (count : ∀ᶠ a in l, (D a).layers.card =
      SteinerTaggedRateWindow.tagCount (C^2) (SteinerMatchingRates.probability δ (n a)) (rate (n a)))
    (mCut : S → ℕ) (large : ∀ᶠ a in l, μCut*(n a:ℝ) ≤ mCut a)
    (mono : ∀ a, Finset (I a × Finset (J a)) → Prop)
    (ambient : ∀ a, Finset (Sym2 (Fin (n a))) → Prop)
    (monoSmall : Tendsto (fun a => eventMass (D a).activations
      (rate (n a)) (fun A => ¬mono a A)) l (𝓝 0))
    (ambientSmall : Tendsto (fun a => eventMass (⊤ : SimpleGraph (Fin (n a))).edgeFinset
      (unionRate (D a).layers.card (SteinerTaggedRateCalibration.tagRate (C^2) (rate (n a))))
      (fun E => ¬ambient a E)) l (𝓝 0)) :
    ∀ᶠ a in l, ∃ A ⊆ (D a).activations,
      GoodActivation (D a) δbudget η β (mCut a) (mono a) A ∧
      ∀ red : SimpleGraph (Fin (n a)), red ≤ (D a).host A →
        ∃ S, Compatible (D a) A (SteinerTaggedRateCalibration.tagRate (C^2) (rate (n a)))
          ε γ μ (ambient a) red S := by
  let V (a : S) := Fin (n a)
  let q (a : S) := SteinerTaggedRateCalibration.tagRate (C^2) (rate (n a))
  have C0 : 0 < C := by omega
  have b0 : 0 < C^2 := pow_pos C0 _
  have g : Tendsto (fun a => Fintype.card (V a)) l atTop := by simpa [V] using grow
  have qmem (a : S) : q a ∈ Set.Icc (0:ℝ) 1 :=
    SteinerTaggedCountBounds.tag_rate_mem (C^2) (n a)
  have exactActivation (a : S) : rate (Fintype.card (V a)) = unionRate (C^2) (q a) := by
    simpa [q,V] using (SteinerTaggedRateWindow.exact_activation b0 (n a)).symm
  have countBounds := grow.eventually (SteinerTaggedCountBounds.eventually_count_bounds b0 δlo0 δgap)
  have lower : ∀ᶠ a in l, (1:ℝ)*(Fintype.card (V a):ℝ)^(1/2+δlo:ℝ) ≤ (D a).layers.card := by
    filter_upwards [count,countBounds] with a equal bounds
    simpa only [V,Fintype.card_fin,one_mul,equal] using bounds.1
  have upper : ∀ᶠ a in l, ((D a).layers.card:ℝ) ≤
      (((C^2:ℕ):ℝ)+1)*(Fintype.card (V a):ℝ)^(1/2+δ:ℝ) := by
    filter_upwards [count,countBounds] with a equal bounds
    simpa only [V,Fintype.card_fin,equal] using bounds.2
  have edgeSmall : Tendsto (fun a => eventMass (D a).activations (rate (n a))
      (fun A => ¬(D a).EdgeBound δbudget A)) l (𝓝 0) := by
    have inverse := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop.comp grow)
    have inverse' : Tendsto (fun a => 1/(n a:ℝ)) l (𝓝 0) := by
      simpa only [Function.comp_def,one_div] using inverse
    apply squeeze_zero' (Eventually.of_forall fun a => event_nonneg _
      (rate_mem (n a)).1 (rate_mem (n a)).2 _) ?_ inverse'
    filter_upwards [grow.eventually (SteinerFixedHostBudget.eventually_failure_bound C C15 δbudget0 δbudget1),
      valid] with a bound admissible
    exact bound (D a) (Fintype.card_fin _) admissible
  have decEq (a : S) :
      (fun x y : Fin (n a) => Classical.propDecidable (x=y)) = instDecidableEqFin (n a) :=
    Subsingleton.elim _ _
  let sampledMass (a : S) (eq : DecidableEq (Fin (n a))) : ℝ :=
    letI := eq
    eventMass (⊤ : SimpleGraph (Fin (n a))).edgeFinset
      (unionRate (D a).layers.card (q a)) (fun E => ¬ambient a E)
  have ambient' : Tendsto (fun a => sampledMass a
      (fun x y => Classical.propDecidable (x=y))) l (𝓝 0) := by
    apply ambientSmall.congr'
    exact Eventually.of_forall (fun a => (congrArg (sampledMass a) (decEq a)).symm)
  exact eventually_choose I J V C0 D q g
    (by norm_num : (0:ℝ) < 1) (by positivity : 0 ≤ (((C^2:ℕ):ℝ)+1))
    δlo0 δ1 μ0 ε0 ε1 gap η0 η1 scale β0 μCut0
    (fun a => (qmem a).1) (fun a => (qmem a).2) exactActivation lower upper mCut
    (by simpa [V] using large) mono ambient (by simpa [V] using monoSmall)
    (by simpa [V] using edgeSmall) ambient'

end SteinerSelectedLayerHost
