import notes.Erdos559.SteinerDensifierRedSampling
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Simultaneously usable outcomes for all linear-sized cells

In the final step of Lemma 5.22 of Draganić and Petrova
(https://arxiv.org/abs/2207.05048), the size of the partition classes can depend
on the colouring and thus on the realized host. The event here allows an
adversarial integer `m` between `μn` and `n` after the sample.

The overlap failure applies to the whole host and is counted once. Only the
cut failure is summed over the at most `n+1` possible sizes; its exponential
bound is uniform from `ceil(μn)` upward. This gives a single high-probability
sample usable for every allowed size under the layer constraint `δ<1/10`.
-/

open Filter FiniteBernoulli SteinerLayerCoupling SteinerLayerMultiplicity SteinerLayerUniformRates
open scoped Classical Topology

namespace SteinerDensifierAdaptiveSizes
variable {I J V : Type*} [Fintype V]

noncomputable def allowedSizes (n : ℕ) (μ : ℝ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun m => μ*(n:ℝ) ≤ m

noncomputable def failureMass (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (p β μ : ℝ) : ℝ :=
  eventMass (cells L labels) p (fun A => ∃ m : ℕ, μ*(Fintype.card V:ℝ) ≤ m ∧
    m ≤ Fintype.card V ∧ ¬ SteinerDensifierRedSampling.GoodOutcome B L labels p β m A)

/-- Only the layer-cut event varies with the choice of cell size. -/
theorem split_failure (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (β μ : ℝ) :
    failureMass B L labels p β μ ≤ eventMass (cells L labels) p (SteinerLayerOverlap.Bad B L) +
      ∑ m ∈ allowedSizes (Fintype.card V) μ, SteinerDensifierLower.failureMass B L labels p β m := by
  classical
  let sizes := allowedSizes (Fintype.card V) μ
  let P := fun (m:ℕ) (A : Finset (I × Finset J)) => ∃ i∈L, ∃ U W : Finset V, Disjoint U W ∧
    SteinerDensifierLower.Qualifies B labels i β m U W ∧ SteinerDensifierLower.Bad B p β m i U W A
  have split : failureMass B L labels p β μ ≤ eventMass (cells L labels) p
      (fun A => SteinerLayerOverlap.Bad B L A ∨ ∃ m∈sizes, P m A) := by
    apply event_mono (cells L labels) hp hp1
    rintro A _ ⟨m,lower,upper,failed⟩
    by_cases cap : ∀ e : Sym2 V, (hits B L A e).card ≤ 4
    · right
      have mem : m∈sizes := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),lower⟩
      refine ⟨m,mem,?_⟩
      by_contra noCut
      exact failed ⟨cap, fun i hi U W disj large missing => noCut ⟨i,hi,U,W,disj,large,missing⟩⟩
    · left
      right
      obtain ⟨e,violates⟩ := Classical.not_forall.mp cap
      exact ⟨e,by omega⟩
  calc
    _ ≤ _ := split
    _ ≤ _ := event_or_le (cells L labels) hp hp1 (SteinerLayerOverlap.Bad B L) (fun A => ∃ m∈sizes, P m A)
    _ ≤ _ := add_le_add le_rfl (FiniteBernoulli.union_bound (cells L labels) hp hp1 sizes P)

theorem finite_failure (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i∈L, ((labels i : Finset J):Set J).PairwiseDisjoint (B i))
    {C : ℕ} (hC : 0 < C) (size : ∀ i∈L, ∀ j∈labels i, (B i j).card=C)
    {p β μ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hβ : 0 ≤ β)
    (large : 4*(C:ℝ) ≤ β*(⌈μ*(Fintype.card V:ℝ)⌉₊:ℕ)) :
    let n := Fintype.card V
    let m₀ := ⌈μ*(n:ℝ)⌉₊
    failureMass B L labels p β μ ≤ eventMass (cells L labels) p (SteinerLayerOverlap.Bad B L) +
      ((n:ℝ)+1)*((L.card:ℝ)*(4:ℝ)^n*Real.exp (-(p*β^2*(m₀:ℝ)^2)/(128*(C:ℝ)^2))) := by
  classical
  let n := Fintype.card V
  let sizes := allowedSizes n μ
  let m₀ := ⌈μ*(n:ℝ)⌉₊
  let bound := (L.card:ℝ)*(4:ℝ)^n*Real.exp (-(p*β^2*(m₀:ℝ)^2)/(128*(C:ℝ)^2))
  have one (m) (hm : m∈sizes) : SteinerDensifierLower.failureMass B L labels p β m ≤ bound := by
    have low : m₀ ≤ m := Nat.ceil_le.mpr (Finset.mem_filter.mp hm).2
    have lowR : (m₀:ℝ) ≤ m := by exact_mod_cast low
    have sep := large.trans (mul_le_mul_of_nonneg_left lowR hβ)
    apply (SteinerDensifierLower.family_failure B L labels matching hC size hp hp1 hβ m sep).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) lowR 2)
      (mul_nonneg hp (sq_nonneg β)))
  have count : sizes.card ≤ n+1 := by
    have sub : sizes ⊆ Finset.range (n+1) := Finset.filter_subset ..
    simpa only [Finset.card_range] using Finset.card_le_card sub
  apply (split_failure B L labels hp hp1 β μ).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ _m∈sizes,bound := Finset.sum_le_sum one
    _ = (sizes.card:ℝ)*bound := by simp
    _ ≤ ((n:ℝ)+1)*bound := mul_le_mul_of_nonneg_right (by exact_mod_cast count)
      (by dsimp only [bound]; positivity)

theorem adaptive_whp {D : Type*} {l : Filter D} (I J V : D → Type*) [∀ a, Fintype (V a)]
    (B : ∀ a, I a → J a → Finset (V a)) (L : ∀ a, Finset (I a)) (labels : ∀ a, I a → Finset (J a))
    (matching : ∀ a, ∀ i∈L a, ((labels a i : Finset (J a)):Set (J a)).PairwiseDisjoint (B a i))
    {C : ℕ} (hC : 0 < C) (size : ∀ a, ∀ i∈L a, ∀ j∈labels a i, (B a i j).card=C)
    (grow : Tendsto (fun a => Fintype.card (V a)) l atTop)
    {β μ K δ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hK : 0 ≤ K) (hδ : δ < 1/10)
    (layers : ∀ᶠ a in l, ((L a).card:ℝ) ≤ K*(Fintype.card (V a):ℝ)^(1/2+δ:ℝ)) :
    Tendsto (fun a => failureMass (B a) (L a) (labels a)
      (rate (Fintype.card (V a))) β μ) l (𝓝 0) := by
  let n := fun a => Fintype.card (V a)
  let m₀ := fun a => ⌈μ*(n a:ℝ)⌉₊
  have lower (a) : μ*(n a:ℝ) ≤ (m₀ a:ℝ) := Nat.le_ceil _
  have unionBound := SteinerDensifierLowerRates.eventual_power_failure_bound n (fun a => (L a).card)
    m₀ grow hC hβ hμ hK (show δ < 1/2 by linarith) (Eventually.of_forall lower) layers
  have realGrow : Tendsto (fun a => (n a:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp grow
  have expSmall := SteinerUniformExponent.exp_neg_nat_tendsto.comp grow
  have linearSmall : Tendsto (fun a => (n a:ℝ)*Real.exp (-(n a:ℝ))) l (𝓝 0) := by
    simpa only [Function.comp_def,pow_one] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp realGrow
  have error : Tendsto (fun a => ((n a:ℝ)+1)*Real.exp (-(n a:ℝ))) l (𝓝 0) := by
    simpa only [add_mul,one_mul,add_zero,Function.comp_def] using linearSmall.add expSmall
  have overlap := SteinerLayerOverlap.lemma520 I J V B L labels matching grow hδ layers
  apply squeeze_zero' (Eventually.of_forall (fun a => event_nonneg (cells (L a) (labels a))
    (rate_mem _).1 (rate_mem _).2 _)) _ (by simpa only [add_zero] using overlap.add error)
  filter_upwards [unionBound, realGrow.eventually_ge_atTop (4*(C:ℝ)/(β*μ))] with a cutBound threshold
  have sep : 4*(C:ℝ) ≤ β*(m₀ a:ℝ) := calc
    _ ≤ (n a:ℝ)*(β*μ) := (div_le_iff₀ (mul_pos hβ hμ)).mp threshold
    _ = β*(μ*(n a:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (lower a) hβ.le
  exact (finite_failure (B a) (L a) (labels a) (matching a) hC (size a)
    (rate_mem _).1 (rate_mem _).2 hβ.le sep).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left cutBound (by positivity)))

end SteinerDensifierAdaptiveSizes
