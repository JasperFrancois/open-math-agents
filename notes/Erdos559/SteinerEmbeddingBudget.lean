import notes.Erdos559.SteinerEmbeddingBanks

/-!
# Geometric occupancy bounds

The bank budgets decay by a constant divided by `n p²`. Natural ceilings
are used only when extracting a witness family, so no rounding error
accumulates from one bank to the next.
-/

open scoped Classical

namespace SteinerEmbeddingBanks

set_option maxHeartbeats 650000 in
theorem geometric_budgets (N k Δ : ℕ) {p c δ η : ℝ} (Npos : 0 < N)
    (hp : 0 < p) (c0 : 0 ≤ c) (gap : 2*δ < η)
    (scale : 2*(Δ : ℝ) ≤ (η-2*δ)*(N : ℝ)*p^2)
    (small : c*(2*(Δ : ℝ)/(η-2*δ)) + p^2 ≤ δ/4) :
    let ratio := (2*(Δ : ℝ)/(η-2*δ))/((N : ℝ)*p^2)
    let limit (b : Fin (k+1)) := c*(N : ℝ)*ratio^b.val
    limit 0 = c*N ∧
      (∀ b : Fin (k+1), 0 < b.val →
        2*(Δ : ℝ)*limit (SteinerTreeJoin.previous b) = limit b*(η-2*δ)*N*p^2) ∧
      ∀ b : Fin (k+1), 0 < b.val → (⌈limit b⌉₊ : ℝ)*p^2 ≤ δ/4 := by
  let M := (N : ℝ)*p^2
  let h := η-2*δ
  let gain := 2*(Δ : ℝ)/h
  let ratio := gain/M
  let limit (b : Fin (k+1)) := c*(N : ℝ)*ratio^b.val
  have hpos : 0 < h := by dsimp [h]; linarith
  have NposR : (0 : ℝ) < N := by exact_mod_cast Npos
  have Mpos : 0 < M := by dsimp [M]; positivity
  have gain0 : 0 ≤ gain := by dsimp [gain]; positivity
  have ratio0 : 0 ≤ ratio := div_nonneg gain0 Mpos.le
  have ratio1 : ratio ≤ 1 := by
    apply (div_le_one Mpos).mpr
    apply (div_le_iff₀ hpos).mpr
    dsimp [h,M]
    linarith only [scale]
  have cancellation : ratio*h*M = 2*(Δ : ℝ) := calc
    _ = (ratio*M)*h := by ring
    _ = gain*h := by rw [show ratio*M = gain from div_mul_cancel₀ _ Mpos.ne']
    _ = _ := div_mul_cancel₀ _ hpos.ne'
  have step (b : Fin (k+1)) (pos : 0 < b.val) :
      ratio^b.val = ratio^(SteinerTreeJoin.previous b).val * ratio := calc
    _ = ratio^((SteinerTreeJoin.previous b).val+1) := by
      have eq : b.val = (SteinerTreeJoin.previous b).val+1 := by
        change b.val = b.val-1+1
        omega
      exact congrArg (fun t : ℕ => ratio^t) eq
    _ = _ := pow_succ ..
  change limit 0 = c*N ∧
    (∀ b : Fin (k+1), 0 < b.val →
      2*(Δ : ℝ)*limit (SteinerTreeJoin.previous b) = limit b*h*N*p^2) ∧
    ∀ b : Fin (k+1), 0 < b.val → (⌈limit b⌉₊ : ℝ)*p^2 ≤ δ/4
  refine ⟨by simp [limit], ?_, ?_⟩
  · intro b pos
    dsimp only [limit]
    rw [step b pos]
    calc
      _ = c*(N : ℝ)*ratio^(SteinerTreeJoin.previous b).val*(ratio*h*M) := by rw [cancellation]; ring
      _ = _ := by dsimp [M]; ring
  · intro b pos
    have low : 0 ≤ limit b := by dsimp [limit]; positivity
    have cap : limit b ≤ c*(N : ℝ)*ratio := by
      dsimp only [limit]
      rw [step b pos]
      have h := mul_le_mul_of_nonneg_right
        (pow_le_one₀ ratio0 ratio1 (n := (SteinerTreeJoin.previous b).val)) ratio0
      exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using h) (by positivity)
    have ceil := (Nat.ceil_lt_add_one low).le
    have effective : (⌈limit b⌉₊ : ℝ) ≤ c*(N : ℝ)*ratio+1 :=
      ceil.trans (add_le_add cap le_rfl)
    calc
      _ ≤ (c*(N : ℝ)*ratio+1)*p^2 := mul_le_mul_of_nonneg_right effective (sq_nonneg _)
      _ = c*gain+p^2 := by
        have eq : ratio*M = gain := div_mul_cancel₀ _ Mpos.ne'
        dsimp [M] at eq
        linear_combination c*eq
      _ ≤ _ := small

end SteinerEmbeddingBanks
