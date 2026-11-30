import notes.Erdos559.SteinerAlmostPerfect
import notes.Erdos559.SteinerMatchingRates
import proofs.«Erdos19.erdos_19.variants.large_n.R1.H1.R1.H1.R1.H1»

/-!
# Almost-perfect block matchings from the checked linear-family colouring theorem

The proof of Erdős 19 step `large_n.R1.H1.R1.H1.R1.H1` proves the exact linear
hypergraph colouring statement needed here. The result below applies that proof
to sampled Steiner designs and removes the colouring hypothesis from the
near-perfect matching conclusion. It does not assume a proof for general
hypergraphs of nonzero small codegree.

The imported proof is used unchanged. Its Git blob at upstream commit
`dd440133ad2360979b9059a984847273a7550b0f` is
`5961164161d778c4b07b368d25f026f05c770e52`. See the original code and its
attribution at https://github.com/lefttosolve2/open-math-agents/blob/dd440133ad2360979b9059a984847273a7550b0f/proofs/Erdos19.erdos_19.variants.large_n.R1.H1.R1.H1.R1.H1.lean.
-/

open Filter
open scoped Classical Topology
open FiniteBernoulli SteinerCut SteinerDegreeConcentration SteinerLinearColouring SteinerAlmostPerfect

namespace SteinerMatchingVerified
universe u

theorem linear_colouring : LinearFamilyColouring := OMA.solution

theorem matching_whp (C : ℕ) (hC : 2≤C) (η : ℝ) (hη : 0<η) (half : η≤1/2)
    {I : ℕ → Type u} (n : ℕ → ℕ) (B : ∀ j, I j → Finset (Fin (n j))) (s : ∀ j, Finset (I j))
    (p : ℕ → ℝ) (design : ∀ j, PairDesign (B j) (s j))
    (uniform : ∀ j i, i∈s j → ((B j) i).card=C) (hp : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (vertices : Tendsto n atTop atTop)
    (expectation : Tendsto (fun j => p j*(replication (n j) C:ℝ)) atTop atTop)
    (threshold : ∀ᶠ j in atTop, 12*Real.log (n j:ℝ) ≤ (tolerance (η^3))^2*p j*(replication (n j) C)) :
    Tendsto (fun j => eventMass (s j) (p j) (fun A => ¬HasClasses (B j) A (p j*(replication (n j) C)) η))
      atTop (𝓝 0) :=
  whp linear_colouring C hC η hη half n B s p design uniform hp hp1 vertices expectation threshold

end SteinerMatchingVerified

namespace SteinerMatchingVerified
open SteinerMatchingRates
universe v

theorem classes_mono {I : Type v} {n : ℕ} (B : I → Finset (Fin n)) (A : Finset I)
    {t η' η : ℝ} (ht : 0 ≤ t) (le : η' ≤ η) (h : HasClasses B A t η') : HasClasses B A t η := by
  obtain ⟨z,c,T,disj,lo,hi,large⟩ := h
  refine ⟨z,c,T,disj,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith : 1-η ≤ 1-η') ht).trans lo
  · exact hi.trans (mul_le_mul_of_nonneg_right (by linarith : 1+η' ≤ 1+η) ht)
  · intro j hj
    exact (mul_le_mul_of_nonneg_right (by linarith : 1-η ≤ 1-η') (Nat.cast_nonneg n)).trans (large j hj)

/-- Lemma 5.13 for the density in Definition 5.5: failure of the requested
collection of almost-perfect block matchings tends to zero. -/
theorem lemma513 (C : ℕ) (hC : 2 ≤ C) {δ η : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1/2)
    (hη : 0 < η) {I : ℕ → Type v} (n : ℕ → ℕ) (B : ∀ j, I j → Finset (Fin (n j)))
    (s : ∀ j, Finset (I j)) (design : ∀ j, PairDesign (B j) (s j))
    (uniform : ∀ j i, i ∈ s j → ((B j) i).card = C) (grow : Tendsto n atTop atTop) :
    Tendsto (fun j => eventMass (s j) (probability δ (n j)) (fun A =>
      ¬HasClasses (B j) A (expectedDegree C δ (n j)) η)) atTop (𝓝 0) := by
  let e := min η (1/2:ℝ)
  have ep : 0 < e := lt_min hη (by norm_num)
  have half : e ≤ 1/2 := min_le_right _ _
  have e_le : e ≤ η := min_le_left _ _
  have tol : 0 < tolerance (e^3) := lt_min (by positivity) (by norm_num)
  obtain ⟨pr,expected,th⟩ := along n grow hC hδ hδ1 tol
  have stronger := matching_whp C hC e ep half n B s (fun j => probability δ (n j))
    design uniform (fun j => (pr j).1) (fun j => (pr j).2) grow expected th
  apply squeeze_zero' (Eventually.of_forall (fun j => event_nonneg _ (pr j).1 (pr j).2 _)) _ stronger
  filter_upwards with j
  apply event_mono _ (pr j).1 (pr j).2
  intro A _ fails good
  exact fails (classes_mono (B j) A (mul_nonneg (pr j).1 (Nat.cast_nonneg _)) e_le good)

end SteinerMatchingVerified
