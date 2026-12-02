import notes.Erdos559.SteinerAffineCubicHosts

/-!
The fixed-host selectors can run along the exponent variable. Their
eventual conclusion then gives the affine-order premise of the cubic
host bound.
-/

open Filter SimpleGraph
open scoped Classical Topology

namespace SteinerAffineCubicHosts

theorem affine_growth {C : ℕ} (C2 : 2 ≤ C) :
    Tendsto (fun d : ℕ => C^d) atTop atTop := by
  have lower (d : ℕ) : d ≤ C^d := by
    induction d with
    | zero => simp
    | succ d ih =>
      have cp : 0 < C^d := pow_pos (by omega) _
      calc
        d+1 ≤ C^d+1 := Nat.succ_le_succ ih
        _ ≤ C^d*2 := by omega
        _ ≤ C^d*C := Nat.mul_le_mul_left _ C2
        _ = C^(d+1) := (pow_succ _ _).symm
  exact tendsto_atTop.2 fun k =>
    (eventually_ge_atTop k).mono fun d hd => hd.trans (lower d)

theorem onAffineOrders_of_exponents {C : ℕ} {μ δ : ℝ} (C2 : 2 ≤ C)
    (hosts : ∀ᶠ d : ℕ in atTop,
      ∀ (V : Type) [Fintype V] (H : SimpleGraph V), (Fintype.card V:ℝ) ≤ μ*(C^d:ℕ) →
        (∀ a, H.degree a ≤ 3) →
        ∃ F : SimpleGraph (Fin (C^d)),
          (F.edgeSet.ncard : ℝ) ≤ ((C^d:ℕ):ℝ)^(3/2+2*δ:ℝ) ∧
          ∀ R : SimpleGraph (Fin (C^d)), R ≤ F → H.IsContained R ∨ H.IsContained (F \ R)) :
    OnAffineOrders C μ δ := by
  obtain ⟨d₀,ready⟩ := eventually_atTop.1 hosts
  unfold OnAffineOrders
  filter_upwards [eventually_ge_atTop (C^d₀)] with N large
  rintro ⟨d,rfl⟩
  have order : d₀ ≤ d := by
    by_contra! h
    exact (not_lt_of_ge large) (Nat.pow_lt_pow_right (by omega) h)
  exact ready d order

end SteinerAffineCubicHosts
