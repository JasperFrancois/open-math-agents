import notes.Erdos559.SteinerConditionalUniform
import notes.Erdos559.SteinerConditionalThreshold

/-!
# Large red cuts after the second exposure

For the fixed first-stage hosts in Claim 7 of Draganić and Petrova,
*Size-Ramsey numbers of graphs with maximum degree three*,
https://arxiv.org/abs/2207.05048, condition on the activated bicliques.
Every retained red cut whose parent has at least a constant times
the union rate times n² edges is concentrated at the exact ratio of
the thinned and unthinned union rates. All cuts are controlled together.
-/

open Filter SimpleGraph Finset SteinerLayerCoupling SteinerLayerMultiplicity
open SteinerLayerUniformRates SteinerUnionRate SteinerProjectedCutTail
open scoped Classical Topology

namespace SteinerConditionalClaimSeven

variable {I J V : Type*} [Fintype V]

noncomputable def failureMass (B : I → J → Finset V) (L : Finset I)
    (A : Finset (I × Finset J)) (R : SimpleGraph V) (q κ ν : ℝ) : ℝ :=
  let n := Fintype.card V
  let P := unionRate L.card (rate n)
  let Q := unionRate L.card q
  SteinerConditionalPieces.eventMass (taggedPool B) A q
    (SteinerConditionalUniform.Bad B A R (κ*P*(n:ℝ)^2) (Q/P) ν)

/-- Positivity of the conditional kernel for any Bernoulli parameter, including
the degenerate zero-activation cases outside the asymptotic range. -/
theorem outcome_nonneg {E T : Type*} [DecidableEq E] (part : T → Finset E) (A : Finset T)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (D : Finset E) :
    0 ≤ SteinerConditionalPieces.outcomeMass part A q D := by
  apply Finset.prod_nonneg
  intro j _
  unfold BlockThinning.condMass
  split_ifs
  · exact le_rfl
  · apply div_nonneg (FiniteBernoulli.mass_nonneg _ _ hq hq1)
    exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith))

theorem claim7 {S : Type*} {l : Filter S} (I J V : S → Type*) [∀ a, Fintype (V a)]
    (B : ∀ a, I a → J a → Finset (V a)) (L : ∀ a, Finset (I a)) (labels : ∀ a, I a → Finset (J a))
    (matching : ∀ a, ∀ i∈L a, ((labels a i : Finset (J a)):Set (J a)).PairwiseDisjoint (B a i))
    {C : ℕ} (hC : 0 < C) (size : ∀ a, ∀ i∈L a, ∀ j∈labels a i, (B a i j).card=C)
    (A : ∀ a, Finset (I a × Finset (J a))) (sub : ∀ a, A a ⊆ cells (L a) (labels a))
    (R : ∀ a, SimpleGraph (V a)) (q : S → ℝ)
    (grow : Tendsto (fun a => Fintype.card (V a)) l atTop)
    {k K δ κ ν : ℝ} (hk : 0 < k) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hδ1 : δ < 1/10)
    (hκ : 0 < κ) (hν : 0 < ν) (hq : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    (activation : ∀ a, rate (Fintype.card (V a)) = unionRate (C^2) (q a))
    (lower : ∀ᶠ a in l, k*(Fintype.card (V a):ℝ)^(1/2+δ:ℝ) ≤ (L a).card)
    (upper : ∀ᶠ a in l, ((L a).card:ℝ) ≤ K*(Fintype.card (V a):ℝ)^(1/2+δ:ℝ))
    (overlap : ∀ᶠ a in l, ((repeatedEdges (B a) (L a) (A a)).card:ℝ) ≤ (Fintype.card (V a):ℝ)^(3/2:ℝ))
    (cap : ∀ᶠ a in l, ∀ e : Sym2 (V a), (hits (B a) (L a) (A a) e).card ≤ 5) :
    (∀ᶠ a in l, failureMass (B a) (L a) (A a) (R a) (q a) κ ν ≤
      2*Real.exp (-(Fintype.card (V a):ℝ))) ∧
    Tendsto (fun a => failureMass (B a) (L a) (A a) (R a) (q a) κ ν) l (𝓝 0) := by
  let n := fun a => Fintype.card (V a)
  let z := fun a => (L a).card
  let M := fun a => loss (B a) (L a) (A a) 5
  have lossBound : ∀ᶠ a in l, M a ≤ 4*(n a:ℝ)^(3/2:ℝ) := by
    filter_upwards [overlap] with a small
    dsimp [M,loss]
    push_cast
    norm_num
    linarith only [small]
  have thresholds := SteinerConditionalThreshold.along n z q M grow hC hk hK hδ hδ1 hκ hν hq hq1
    activation lower upper lossBound
  have tail : ∀ᶠ a in l, failureMass (B a) (L a) (A a) (R a) (q a) κ ν ≤ 2*Real.exp (-(n a:ℝ)) := by
    filter_upwards [thresholds,cap,grow.eventually_ge_atTop 2] with a good bounded hn
    have one : (1:ℝ) < n a := by exact_mod_cast hn
    have hp : 0 < rate (n a) := div_pos (Real.log_pos one) (by linarith)
    have qp := (SteinerConditionalRate.single_le_union _ (pow_pos hC 2) (hq a) (hq1 a)).trans_eq (activation a).symm
    exact SteinerConditionalUniform.finite_claim7 (B a) (L a) (labels a) (matching a) C hC (size a)
      (A a) (sub a) (R a) 5 bounded hp (hq a) (hq1 a) qp (activation a)
      (SteinerConditionalThreshold.eta_bounds hν).1 (SteinerConditionalThreshold.eta_bounds hν).2.1
      good.1 good.2.1 good.2.2
  refine ⟨tail,squeeze_zero' (Eventually.of_forall (fun a =>
    SteinerConditionalUniform.event_nonneg _ _ _ (outcome_nonneg _ _ (hq a) (hq1 a)) _)) tail ?_⟩
  simpa only [n, Function.comp_apply, mul_zero] using
    (SteinerUniformExponent.exp_neg_nat_tendsto.comp grow).const_mul (2:ℝ)

end SteinerConditionalClaimSeven
