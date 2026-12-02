import notes.Erdos559.SteinerInheritanceVertexTests
import notes.Erdos559.SteinerInheritanceAsymptotic

/-! Explicit accuracy and simultaneous-test probability margins. -/

namespace SteinerInheritanceTestParameters

theorem accuracy {η ε p : ℝ} (η0 : 0 < η) (η1 : η ≤ 1) (p0 : 0 ≤ p)
    (εsmall : ε ≤ (η/32)/4) :
    let γ := η/32
    let z := γ/32
    let g := γ/32
    let a := η*p/8
    let b := (γ+ε)*p
    0 < γ ∧ 0 < z ∧ z ≤ 1/2 ∧ 0 < g ∧ g ≤ 1 ∧
      g*3+ε+z*3 ≤ γ*(1-z) ∧ ε*p+b ≤ a ∧ 8*a ≤ η*p := by
  dsimp only
  have γ0 : 0 < η/32 := by positivity
  have z0 : 0 < (η/32)/32 := by positivity
  have zcap : (η/32)/32 ≤ 1/2 := by linarith only [η1]
  have zle : (η/32)/32 ≤ 1 := zcap.trans (by norm_num)
  have improve := mul_le_mul_of_nonneg_left zcap γ0.le
  have epsp := mul_le_mul_of_nonneg_right εsmall p0
  exact ⟨γ0,z0,zcap,z0,zle,by linarith only [εsmall,improve,γ0],
    by nlinarith only [epsp,mul_nonneg η0.le p0],by ring_nf; rfl⟩

theorem failure_budget {N X s p g z : ℝ} (N2 : 2 ≤ N) (Xcap : X ≤ N)
    (sz : 4*Real.log N ≤ z^2*s/6) (sp : 4*Real.log N ≤ g^2*(3*s*p)/6) :
    2*Real.exp (-(z^2*s)/6) + X*(2*Real.exp (-(g^2*(3*s*p))/6)) < 1 := by
  have N0 : 0 < N := by linarith only [N2]
  have inv : Real.exp (-(4*Real.log N)) = 1/N^4 := by
    rw [Real.exp_neg]
    have pow : Real.exp (4*Real.log N) = N^4 := by
      simpa only [Nat.cast_ofNat,Real.exp_log N0] using Real.exp_nat_mul (Real.log N) 4
    rw [pow,one_div]
  have hz : Real.exp (-(z^2*s)/6) ≤ 1/N^4 := by
    rw [← inv]
    exact Real.exp_le_exp.mpr (by linarith only [sz])
  have hg : Real.exp (-(g^2*(3*s*p))/6) ≤ 1/N^4 := by
    rw [← inv]
    exact Real.exp_le_exp.mpr (by linarith only [sp])
  have reduce : 2*Real.exp (-(z^2*s)/6) + X*(2*Real.exp (-(g^2*(3*s*p))/6)) ≤
      (2+N*2)/N^4 := by
    have alongside := mul_le_mul Xcap (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) N0.le
    have total := add_le_add (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2)) alongside
    exact total.trans_eq (by ring)
  apply reduce.trans_lt
  apply (div_lt_iff₀ (by positivity : 0 < N^4)).mpr
  have cube : (8:ℝ) ≤ N^3 := by
    norm_num at *
    nlinarith only [N2,sq_nonneg (N-2),mul_nonneg (sq_nonneg N) (sub_nonneg.mpr N2)]
  have scale := mul_le_mul_of_nonneg_right cube N0.le
  nlinarith only [scale,N2]

end SteinerInheritanceTestParameters
