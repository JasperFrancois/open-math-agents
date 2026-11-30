import notes.Erdos559.SteinerDensifierRedUnion
import notes.Erdos559.SteinerDensifierAdaptiveSizes
import notes.Erdos559.SteinerDensifierNiceLayer

/-!
# The red density after selecting the common cells in Lemma 5.22

Draganić and Petrova, *Size-Ramsey numbers of graphs with maximum degree
three*, https://arxiv.org/abs/2207.05048. The alignment of the cells in
Claim 6 and the sparse regularity partition are inputs to this step.
-/
open Finset SimpleGraph SteinerLayerMultiplicity SteinerLayerCoupling
open scoped Classical Topology
namespace SteinerDensifierRed

noncomputable def paperLambda (q γ α : ℝ) : ℝ :=
  (q*γ^2/(800*α^2*Real.exp 1))^21

noncomputable def paperTau (q γ α : ℝ) : ℝ :=
  paperLambda q γ α * γ^2 / (10^5*α^2)

theorem paper_bound {q γ α u : ℝ} (hq : 0 ≤ q) (ha : 0 < α) (hu : 0 ≤ u) :
    paperTau q γ α*u ≤ paperLambda q γ α*(γ/(3*α))^2*u/320 := by
  have lam : 0 ≤ paperLambda q γ α := by unfold paperLambda; positivity
  have numerator : 0 ≤ paperLambda q γ α*γ^2*u := mul_nonneg (mul_nonneg lam (sq_nonneg _)) hu
  unfold paperTau
  field_simp
  nlinarith only [numerator]

theorem rate_nonneg (z : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ SteinerUnionRate.unionRate z p :=
  sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith))

open SteinerDensifierNiceLayer SteinerDensifierRedSampling

variable {I J V : Type*} [Fintype V]

/-- Every equal-sized pair which shares enough nice layers meets the density
threshold from the paper. All colourings, cells and class witnesses inside
this statement may be chosen after the layer activations are revealed. -/
def AfterAlignment (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (p α γ q : ℝ) (m : ℕ) (A : Finset (I × Finset J)) : Prop :=
  ∀ (R : SimpleGraph V) (U W : Finset V), Disjoint U W → U.card = m → W.card = m → 0 < m →
  ∀ (t C' s : ℕ), 0 < t → 0 < s → (SteinerBicliqueDensity.threshold s:ℝ) ≤ (C':ℝ)/(12*t) →
    (t:ℝ)*m = α*(Fintype.card V) →
  ∀ good : Finset I, good ⊆ L → paperLambda q γ α*(L.card:ℝ)/2 ≤ good.card →
    (∀ i∈good, NiceLayer B labels A i R U W (Fintype.card V) m C' s (γ/(3*α)) γ) →
    paperTau q γ α*SteinerUnionRate.unionRate L.card p ≤
      SparsePairs.density (R ⊓ SteinerLayerCuts.graph B A) U W

theorem after_alignment (B : I → J → Finset V) (L : Finset I) (labels : I → Finset J)
    (matching : ∀ i∈L, ((labels i : Finset J):Set J).PairwiseDisjoint (B i))
    (A : Finset (I × Finset J)) (sub : A ⊆ cells L labels) (m : ℕ)
    {p α γ q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 < α) (hg : 0 ≤ γ) (hq : 0 ≤ q)
    (sample : GoodOutcome B L labels p (γ/(3*α)) m A) :
    AfterAlignment B L labels p α γ q m A := by
  intro R U W disj xu yw hm t C' s ht hs room scale good included many nice
  have clean : GoodSample B L labels p (γ/(3*α)) m A := by
    rintro ⟨i,hi,U',W',d,qual,bad⟩
    exact sample.2 i hi U' W' d qual bad
  refine (paper_bound hq ha (rate_nonneg L.card hp hp1)).trans ?_
  apply SteinerDensifierRedUnion.red_density B A L good included R U W sample.1 (by decide)
    m hm xu yw (by unfold paperLambda; positivity) hp hp1 many
  intro i hi
  exact nice_layer_cut B L labels matching A sub i (included hi) R U W disj
    xu yw ht hs room ha hg rfl scale (nice i hi) clean

open Filter FiniteBernoulli SteinerLayerUniformRates

/-- The probability that the density conclusion fails for some admissible
choice of cell size, red colouring, cells and nice-layer witnesses tends to
zero. The exceptional set is fixed before making any of these choices. -/
theorem after_alignment_whp {D : Type*} {l : Filter D} (I J V : D → Type*) [∀ a, Fintype (V a)]
    (B : ∀ a, I a → J a → Finset (V a)) (L : ∀ a, Finset (I a)) (labels : ∀ a, I a → Finset (J a))
    (matching : ∀ a, ∀ i∈L a, ((labels a i : Finset (J a)):Set (J a)).PairwiseDisjoint (B a i))
    {C : ℕ} (hC : 0 < C) (size : ∀ a, ∀ i∈L a, ∀ j∈labels a i, (B a i j).card=C)
    (grow : Tendsto (fun a => Fintype.card (V a)) l atTop)
    {α γ q μ K δ : ℝ} (ha : 0 < α) (hg : 0 < γ) (hq : 0 ≤ q)
    (hμ : 0 < μ) (hK : 0 ≤ K) (hδ : δ < 1/10)
    (layers : ∀ᶠ a in l, ((L a).card:ℝ) ≤ K*(Fintype.card (V a):ℝ)^(1/2+δ:ℝ)) :
    Tendsto (fun a => eventMass (cells (L a) (labels a)) (rate (Fintype.card (V a)))
      (fun A => ∃ m : ℕ, μ*(Fintype.card (V a):ℝ) ≤ m ∧ m ≤ Fintype.card (V a) ∧
        ¬AfterAlignment (B a) (L a) (labels a) (rate (Fintype.card (V a))) α γ q m A)) l (𝓝 0) := by
  let β := γ/(3*α)
  have tail := SteinerDensifierAdaptiveSizes.adaptive_whp I J V B L labels matching hC size grow
    (show 0 < β by dsimp [β]; positivity) hμ hK hδ layers
  apply squeeze_zero' (Eventually.of_forall (fun a => event_nonneg (cells (L a) (labels a))
    (rate_mem _).1 (rate_mem _).2 _)) _ tail
  apply Eventually.of_forall
  intro a
  apply event_mono (cells (L a) (labels a)) (rate_mem _).1 (rate_mem _).2
  rintro A sub ⟨m,large,small,fail⟩
  refine ⟨m,large,small,fun usable => fail ?_⟩
  exact after_alignment (B a) (L a) (labels a) (matching a) A sub m
    (rate_mem _).1 (rate_mem _).2 ha hg.le hq usable

end SteinerDensifierRed
