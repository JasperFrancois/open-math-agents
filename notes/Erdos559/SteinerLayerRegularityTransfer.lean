import notes.Erdos559.SteinerConditionalClaimSeven
import notes.Erdos559.SteinerConditionalRegular

/-!
# Regularity transfer in the projected union of matching layers

Lemma 5.23 in Draganić and Petrova, *Size-Ramsey numbers of graphs with maximum
degree three*, https://arxiv.org/abs/2207.05048. Condition on the first-stage
matching layers and their activated block pairs, then fix their red edge
colouring. The two density scales are the exact union probabilities
`P = 1-(1-p)^z` and `Q = 1-(1-q)^z`, with `p = log(n)/n = 1-(1-q)^(C²)`.

`lemma523` controls every regular red parent pair whose sides have size at least
`μn` and whose density is at least `γP`. With conditional failure mass at most
`2 exp(-n)` for all sufficiently large orders, every such pair is
`(4ε,Q)`-regular after thinning, with red density at least `γQ/2`.
In particular this covers all pairs in any fixed collection of the paper's
linear-size vertex sets.

The hypotheses describe the first stage: upper-uniformity at a scale no larger
than `μ`, a fixed block size, the layer growth regime `0 ≤ δ < 1/10`, and the
bounds on repeated edges and their multiplicities. Only the second-stage
edge sample is random in the conclusion.
-/

open Filter SimpleGraph Finset SteinerLayerCoupling SteinerLayerMultiplicity
open SteinerLayerUniformRates SteinerUnionRate SteinerConditionalRegular SparsePairs
open scoped Classical Topology

namespace SteinerLayerRegularityTransfer

variable {I J V : Type*} [Fintype V]

/-- Upper-uniformity of the actual first-stage host at the indicated scale. -/
def UpperUniform (B : I → J → Finset V) (L : Finset I) (A : Finset (I × Finset J))
    (p η : ℝ) : Prop :=
  ∀ X Y : Finset V, Disjoint X Y → η*(Fintype.card V : ℝ) ≤ X.card →
    η*(Fintype.card V : ℝ) ≤ Y.card → ¬SteinerLayerUniformity.Bad B L p η X Y A

/-- Some eligible pair fails regularity or the density lower bound after thinning. -/
def BadPair (B : I → J → Finset V) (A : Finset (I × Finset J)) (R : SimpleGraph V)
    (ε γ μ P Q : ℝ) (D : Finset (I × Sym2 V)) : Prop :=
  ∃ X Y : Finset V, μ*(Fintype.card V : ℝ) ≤ X.card ∧ μ*(Fintype.card V : ℝ) ≤ Y.card ∧
    Regular (baseGraph B A R) ε P X Y ∧ γ*P ≤ density (baseGraph B A R) X Y ∧
    ¬ (Regular (thinGraph R D) (4*ε) Q X Y ∧ (γ/2)*Q ≤ density (thinGraph R D) X Y)

noncomputable def failureMass (B : I → J → Finset V) (L : Finset I) (A : Finset (I × Finset J))
    (R : SimpleGraph V) (q ε γ μ : ℝ) : ℝ :=
  let P := unionRate L.card (rate (Fintype.card V))
  let Q := unionRate L.card q
  SteinerConditionalPieces.eventMass (taggedPool B) A q (BadPair B A R ε γ μ P Q)

/-- A violating parent in an upper-uniform host has the density cap needed
to apply the deterministic regularity transfer. -/
theorem compare (B : I → J → Finset V) (L : Finset I) (A : Finset (I × Finset J))
    (R : SimpleGraph V) (q : ℝ) {ε γ μ η : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (gap : ε < γ) (hη : η ≤ 1) (scale : η ≤ μ) (hn : 0 < Fintype.card V)
    (hP : 0 < unionRate L.card (rate (Fintype.card V))) (hQ : 0 ≤ unionRate L.card q)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (upper : UpperUniform B L A (rate (Fintype.card V)) η) :
    failureMass B L A R q ε γ μ ≤
      SteinerConditionalClaimSeven.failureMass B L A R q ((γ-ε)*ε^2*μ^2) (ε/2) := by
  let n := Fintype.card V
  let P := unionRate L.card (rate n)
  let Q := unionRate L.card q
  have pos := SteinerConditionalClaimSeven.outcome_nonneg (taggedPool B) A hq hq1
  have incl : ∀ D, BadPair B A R ε γ μ P Q D → BadRegular B A R n ε γ μ P Q D := by
    rintro D ⟨X,Y,x,y,reg,low,fail⟩
    have sx := (mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg (α:=ℝ) n)).trans x
    have sy := (mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg (α:=ℝ) n)).trans y
    have larg : 0 < μ*(n:ℝ) := mul_pos hμ (by exact_mod_cast hn)
    have cap := parent_upper_of_uniform B L A R X Y hη hP.le
      (by exact_mod_cast larg.trans_le x) (by exact_mod_cast larg.trans_le y) (upper X Y reg.1 sx sy)
    exact ⟨X,Y,x,y,reg,low,cap,fail⟩
  have first := SteinerConditionalUniform.event_mono (taggedPool B) A q pos (fun D _ => incl D)
  exact first.trans (bad_regular_le B A R n hn hμ hε hε1 gap hP hQ
    (by linarith : 0 ≤ ε/2) le_rfl q pos)

/-- Conditional regularity transfer in Lemma 5.23, simultaneously over all
qualifying pairs for each fixed first-stage red colouring. -/
theorem lemma523 {S : Type*} {l : Filter S} (I J V : S → Type*) [∀ a, Fintype (V a)]
    (B : ∀ a, I a → J a → Finset (V a)) (L : ∀ a, Finset (I a)) (labels : ∀ a, I a → Finset (J a))
    (matching : ∀ a, ∀ i∈L a, ((labels a i : Finset (J a)):Set (J a)).PairwiseDisjoint (B a i))
    {C : ℕ} (hC : 0 < C) (size : ∀ a, ∀ i∈L a, ∀ j∈labels a i, (B a i j).card=C)
    (A : ∀ a, Finset (I a × Finset (J a))) (sub : ∀ a, A a ⊆ cells (L a) (labels a))
    (R : ∀ a, SimpleGraph (V a)) (q : S → ℝ)
    (grow : Tendsto (fun a => Fintype.card (V a)) l atTop)
    {k K δ ε γ μ η : ℝ} (hk : 0 < k) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hδ1 : δ < 1/10)
    (hμ : 0 < μ) (hε : 0 < ε) (hε1 : ε ≤ 1) (gap : ε < γ) (hη : η ≤ 1) (scale : η ≤ μ)
    (hq : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    (activation : ∀ a, rate (Fintype.card (V a)) = unionRate (C^2) (q a))
    (lower : ∀ᶠ a in l, k*(Fintype.card (V a):ℝ)^(1/2+δ:ℝ) ≤ (L a).card)
    (upper : ∀ᶠ a in l, ((L a).card:ℝ) ≤ K*(Fintype.card (V a):ℝ)^(1/2+δ:ℝ))
    (overlap : ∀ᶠ a in l, ((repeatedEdges (B a) (L a) (A a)).card:ℝ) ≤ (Fintype.card (V a):ℝ)^(3/2:ℝ))
    (cap : ∀ᶠ a in l, ∀ e : Sym2 (V a), (hits (B a) (L a) (A a) e).card ≤ 5)
    (host : ∀ᶠ a in l, UpperUniform (B a) (L a) (A a) (rate (Fintype.card (V a))) η) :
    (∀ᶠ a in l, failureMass (B a) (L a) (A a) (R a) (q a) ε γ μ ≤
      2*Real.exp (-(Fintype.card (V a):ℝ))) ∧
    Tendsto (fun a => failureMass (B a) (L a) (A a) (R a) (q a) ε γ μ) l (𝓝 0) := by
  let κ := (γ-ε)*ε^2*μ^2
  have hκ : 0 < κ := mul_pos (mul_pos (sub_pos.mpr gap) (pow_pos hε 2)) (pow_pos hμ 2)
  have tail := SteinerConditionalClaimSeven.claim7 I J V B L labels matching hC size A sub R q
    grow hk hK hδ hδ1 hκ (by linarith : 0 < ε/2) hq hq1 activation lower upper overlap cap
  have comp : ∀ᶠ a in l, failureMass (B a) (L a) (A a) (R a) (q a) ε γ μ ≤
      SteinerConditionalClaimSeven.failureMass (B a) (L a) (A a) (R a) (q a) κ (ε/2) := by
    filter_upwards [grow.eventually_ge_atTop 2, lower, host] with a hn hlo uniform
    let n := Fintype.card (V a)
    have one : (1:ℝ) < n := by exact_mod_cast (show 1 < Fintype.card (V a) by omega)
    have np : 0 < (n : ℝ) := zero_lt_one.trans one
    have zp : 0 < (L a).card := by exact_mod_cast (mul_pos hk (Real.rpow_pos_of_pos np _)).trans_le hlo
    have pp : 0 < rate n := div_pos (Real.log_pos one) np
    have posP := pp.trans_le (SteinerConditionalRate.single_le_union _ zp (rate_mem n).1 (rate_mem n).2)
    have posQ := (hq a).trans (SteinerConditionalRate.single_le_union _ zp (hq a) (hq1 a))
    exact compare (B a) (L a) (A a) (R a) (q a) hμ hε hε1 gap hη scale (by omega)
      posP posQ (hq a) (hq1 a) uniform
  exact ⟨comp.and tail.1 |>.mono (fun _ z => z.1.trans z.2),
    squeeze_zero' (Eventually.of_forall (fun a => SteinerConditionalUniform.event_nonneg _ _ _
      (SteinerConditionalClaimSeven.outcome_nonneg _ _ (hq a) (hq1 a)) _)) comp tail.2⟩

end SteinerLayerRegularityTransfer