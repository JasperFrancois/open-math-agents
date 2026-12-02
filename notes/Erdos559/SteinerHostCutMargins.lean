import notes.Erdos559.SteinerSparseAmbientRates
import notes.Erdos559.SteinerBaseRateWindow

/-!
For fixed positive tolerances, the two-edge sampling budget covers all
linear-width cells. The medium-cut threshold is eventually smaller than
any fixed positive fraction of the ambient order.
-/

open Filter Topology
open SteinerMatchingRates SteinerInheritanceIntegerParameters
open SteinerTaggedRateCalibration

namespace SteinerHostCutMargins

theorem eventually_two_rates {δ B μ : ℝ} (δ0 : 0 < δ) (B0 : 0 < B) (μ0 : 0 < μ)
    (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ {p q : ℝ},
      probability δ N ≤ p → probability δ N ≤ q →
      ∀ b : ℕ, μ*(N:ℝ) ≤ b → A*(N:ℝ) ≤ B*p*q*(b:ℝ)^2 := by
  have positive : 0 < B*μ^2 := mul_pos B0 (sq_pos_of_pos μ0)
  have grows := SteinerSparseAmbientRates.eventually_degrees δ0
    (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 1 by norm_num) (A/(B*μ^2))
  filter_upwards [grows] with N estimate
  intro p q lowerP lowerQ b wide
  have N0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have lo : 0 ≤ probability δ N := Real.rpow_nonneg N0 _
  have p0 := lo.trans lowerP
  have q0 := lo.trans lowerQ
  have product : (probability δ N)^2 ≤ p*q := by
    rw [pow_two]
    exact mul_le_mul lowerP lowerQ lo p0
  have degree := (estimate.2 (probability δ N) le_rfl).1
  have large : A/(B*μ^2) ≤ (N:ℝ)*(p*q) :=
    degree.trans (mul_le_mul_of_nonneg_left product N0)
  have ready := (div_le_iff₀ positive).mp large
  have area := pow_le_pow_left₀ (mul_nonneg μ0.le N0) wide 2
  calc
    _ ≤ ((N:ℝ)*(p*q)*(B*μ^2))*(N:ℝ) := mul_le_mul_of_nonneg_right ready N0
    _ = B*p*q*(μ*(N:ℝ))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left area (by positivity)

theorem eventually_base_thinning_threshold {C : ℕ} (C2 : 2 ≤ C) {δlo δ δhi ε μ : ℝ}
    (δlo0 : 0 < δlo) (lowerMargin : δlo < δ) (upperMargin : δ < δhi)
    (δhiHalf : δhi < 1/2) (ε0 : 0 < ε) (μ0 : 0 < μ) :
    ∀ᶠ N : ℕ in atTop,
      let p := probability δ N
      let q := tagRate (C.choose 2) p
      ∀ b : ℕ, μ*(N:ℝ) ≤ b →
        6*(C.choose 2:ℝ)*(N:ℝ)*(Real.log 4+1) ≤ ε^4*p*q*(b:ℝ)^2 := by
  have cb : 0 < C.choose 2 := Nat.choose_pos C2
  have qWindow := SteinerBaseRateWindow.eventually_rate_window cb lowerMargin upperMargin δhiHalf
  have grows := eventually_two_rates δlo0 (pow_pos ε0 4) μ0 (6*(C.choose 2:ℝ)*(Real.log 4+1))
  filter_upwards [qWindow,grows,eventually_ge_atTop (1:ℕ)] with N qWindow grows N1
  dsimp only
  intro b wide
  have pLower : probability δlo N ≤ probability δ N := by
    unfold probability
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast N1) (by linarith only [lowerMargin])
  simpa only [mul_assoc,mul_left_comm,mul_comm] using grows pLower qWindow.1 b wide

theorem eventually_medium_width {δ γ : ℝ} (δ0 : 0 < δ) (γ0 : 0 < γ) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, probability δ N ≤ p → p ≤ 1 →
      (trialSize N p:ℝ) ≤ γ*(N:ℝ) := by
  have params := eventually_parameters (kappa := 1) (K := 86) (eta := 1) (alpha := γ)
    (beta := 1) (D := 16) δ0 zero_lt_one (by norm_num) zero_lt_one le_rfl γ0 zero_lt_one
    (by norm_num)
  filter_upwards [params] with N params
  intro p pLower p1
  have lower : (N:ℝ)^(-(1/2)+δ:ℝ) ≤ p := by
    simpa [probability,sub_eq_add_neg,add_comm] using pLower
  have enough : (1:ℝ)*(N:ℝ)*p ≤ N := by
    simpa only [one_mul,mul_one] using mul_le_mul_of_nonneg_left p1 (Nat.cast_nonneg N)
  obtain ⟨_,_,two,_,_,_,_,_,fits,_⟩ :=
    params (p := p) (q := N) (m := N) lower p1 enough (by simp)
  have rs : trialSize N p ≤ witnessSize 86 N p := by omega
  exact (by exact_mod_cast rs : (trialSize N p:ℝ) ≤ witnessSize 86 N p).trans fits

end SteinerHostCutMargins
