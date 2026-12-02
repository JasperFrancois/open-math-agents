import notes.Erdos559.SteinerCycleProcess

/-!
# Quantitative margins for the two-bank cycle placement

The target has at most `m` vertices. The parameter `M` represents
the guaranteed scale of an anchor's neighborhoods, usually `μγpn`.
The inequality `60 K ≤ p M` makes the reserve bound fit after rounding.
-/

open scoped Classical

namespace SteinerCyclePlacement

theorem rounded_budget (p K M : ℝ) (m : ℕ) (hp : 0 < p) (hK : 0 < K)
    (large : 20 ≤ M) (reserve : 60*K ≤ p*M) (target : 40*p*m ≤ M) :
    let want := ⌊M/20⌋₊
    let full := ⌊M/4⌋₊
    let charge := full - want
    0 < want ∧ (want : ℝ) ≤ M/20 ∧ (full : ℝ) ≤ M/4 ∧
      want + 3*(⌈K/p⌉₊ - 1) ≤ full ∧ 4*p*m < (charge : ℝ) := by
  let want := ⌊M/20⌋₊
  let full := ⌊M/4⌋₊
  have pos : 0 < M := by linarith
  have wantUp : (want : ℝ) ≤ M/20 := Nat.floor_le (by positivity)
  have fullUp : (full : ℝ) ≤ M/4 := Nat.floor_le (by positivity)
  have fullDown : M/4 < (full : ℝ)+1 := Nat.lt_floor_add_one _
  have wantPos : 0 < want := by
    have h : (1 : ℕ) ≤ want := Nat.le_floor (by norm_num; linarith only [large])
    exact h
  have ceilPos : (1 : ℕ) ≤ ⌈K/p⌉₊ := Nat.ceil_pos.mpr (div_pos hK hp)
  have left : ((⌈K/p⌉₊ - 1 : ℕ) : ℝ) ≤ K/p := by
    rw [Nat.cast_sub ceilPos, Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one ((div_pos hK hp).le)]
  have right : K/p ≤ M/60 := (div_le_iff₀ hp).mpr (by nlinarith only [reserve])
  have sum : (want : ℝ) + 3*((⌈K/p⌉₊ - 1 : ℕ) : ℝ) ≤ (full : ℝ) := by
    linarith only [wantUp, left.trans right, fullDown, large]
  have spare : want + 3*(⌈K/p⌉₊ - 1) ≤ full := by exact_mod_cast sum
  have want_le : want ≤ full := (Nat.le_add_right ..).trans spare
  refine ⟨wantPos, wantUp, fullUp, spare, ?_⟩
  rw [Nat.cast_sub want_le]
  linarith only [fullDown, wantUp, large, target]

theorem primary_room {p γ μ : ℝ} {n m : ℕ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hμ : 0 ≤ μ)
    (target : 40*p*m ≤ μ*γ*p*n) :
    ((⌊μ*γ*p*n/20⌋₊ + m : ℕ) : ℝ) ≤ μ*n := by
  have w : (⌊μ*γ*p*n/20⌋₊ : ℝ) ≤ μ*γ*p*n/20 := Nat.floor_le (by positivity)
  have d : μ * γ * (n : ℝ) ≤ μ*n := by
    calc
      _ = γ * (μ*n) := by ring
      _ ≤ 1*(μ*n) := mul_le_mul_of_nonneg_right hγ1 (by positivity)
      _ = _ := by ring
  have pd : μ*γ*p*(n : ℝ) ≤ μ*n := by
    calc
      _ = p*(μ*γ*n) := by ring
      _ ≤ 1*(μ*γ*n) := mul_le_mul_of_nonneg_right hp1 (by positivity)
      _ = μ*γ*n := by ring
      _ ≤ _ := d
  have small : 40 * m ≤ μ*γ*(n : ℝ) := by
    apply le_of_mul_le_mul_left _ hp
    calc
      p * (40 * m) = 40*p*m := by ring
      _ ≤ μ*γ*p*n := target
      _ = p * (μ*γ*n) := by ring
  rw [Nat.cast_add]
  linarith only [w, pd, small, d, mul_nonneg hμ (Nat.cast_nonneg n)]

end SteinerCyclePlacement
