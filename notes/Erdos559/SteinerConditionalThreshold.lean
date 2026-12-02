import notes.Erdos559.SteinerConditionalRate

/-!
# Choosing the conditional thinning threshold for Claim 7

In the projected count of Draganić and Petrova, *Size-Ramsey numbers of
graphs with maximum degree three*, Lemma 5.23, a tagged cut is thinned by
a factor `r`, while the projected target density uses a factor `h`. If
the two approach the same positive limit, a single relative tolerance
absorbs both the discrepancy and the duplicates. The second inequality
below makes the individual tail strong enough for the union over subcuts.

The final theorem specializes both estimates to the rates of Definition 5.16.
See https://arxiv.org/abs/2207.05048.
-/

open Filter Real SteinerLayerUniformRates SteinerUnionRate
open scoped Topology

namespace SteinerConditionalThreshold

/-- Fixed tolerance for the tagged-cut tail estimate. -/
noncomputable def eta (ν : ℝ) : ℝ := min 1 (ν/4)

theorem eta_bounds {ν : ℝ} (hν : 0 < ν) : 0 < eta ν ∧ eta ν ≤ 1 ∧ eta ν < ν := by
  refine ⟨lt_min (by norm_num) (by linarith),min_le_left _ _,?_⟩
  exact (min_le_right _ _).trans_lt (by linarith)

/-- Abstract numerical implication; `overlap` only needs an eventual upper
bound, since smaller overlap can only improve the threshold. -/
theorem eventual_thresholds {S : Type*} {l : Filter S} (n : S → ℕ) (H r h M : S → ℝ)
    {r₀ C ν : ℝ} (hr₀ : 0 < r₀) (_hC : 0 < C) (hν : 0 < ν)
    (positive : ∀ᶠ j in l, 0 < H j)
    (rLimit : Tendsto r l (𝓝 r₀)) (hLimit : Tendsto h l (𝓝 r₀))
    (dupScale : Tendsto (fun j => (n j:ℝ)^(3/2:ℝ)/H j) l (𝓝 0))
    (unionScale : Tendsto (fun j => (n j:ℝ)/H j) l (𝓝 0))
    (overlap : ∀ᶠ j in l, M j ≤ 4*(n j:ℝ)^(3/2:ℝ)) :
    ∀ᶠ j in l, 0 < H j ∧
      eta ν * r j + |r j - h j| + 2*M j/H j ≤ ν*h j ∧
      6*C^2*(n j:ℝ)*(Real.log 4+1) ≤ (eta ν)^2*(r j*H j) := by
  obtain ⟨epos,_,eless⟩ := eta_bounds hν
  have lhs : Tendsto (fun j => eta ν*r j + |r j-h j| + 8*((n j:ℝ)^(3/2:ℝ)/H j))
      l (𝓝 (eta ν*r₀)) := by
    simpa only [sub_self, abs_zero, mul_zero, add_zero, Pi.sub_apply] using
      (((rLimit.const_mul (eta ν)).add (rLimit.sub hLimit).abs).add (dupScale.const_mul 8))
  have cmp := lhs.eventually_lt (hLimit.const_mul ν) (mul_lt_mul_of_pos_right eless hr₀)
  let a := 6*C^2*(Real.log 4+1)
  have tail : Tendsto (fun j => a*((n j:ℝ)/H j)) l (𝓝 0) := by
    simpa only [mul_zero] using unionScale.const_mul a
  have room := tail.eventually_lt (rLimit.const_mul ((eta ν)^2)) (mul_pos (pow_pos epos 2) hr₀)
  filter_upwards [positive, overlap, cmp, room] with j Hpos bound close gap
  refine ⟨Hpos, ?_, ?_⟩
  · have dup : 2*M j/H j ≤ 8*((n j:ℝ)^(3/2:ℝ)/H j) := calc
      _ ≤ (2*(4*(n j:ℝ)^(3/2:ℝ)))/H j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by norm_num)) Hpos.le
      _ = _ := by ring
    exact (add_le_add le_rfl dup).trans close.le
  · have scaled : (6*C^2*(n j:ℝ)*(Real.log 4+1))/H j ≤ (eta ν)^2*r j := calc
      _ = a*((n j:ℝ)/H j) := by dsimp [a]; ring
      _ ≤ _ := gap.le
    simpa only [mul_assoc] using (div_le_iff₀ Hpos).mp scaled

/-- For the paper's rates, `H = κ u n²` with `u = 1-(1-p)^z` and
`p = log(n)/n`. The two threshold inequalities use the same fixed `eta ν`.
Positivity of the cut scale follows from growth and the lower layer count. -/
theorem along_window {S : Type*} {l : Filter S} (n z : S → ℕ) (q M : S → ℝ)
    (grow : Tendsto n l atTop) {C : ℕ} (hC : 0 < C)
    {k K δlo δhi κ ν : ℝ} (hk : 0 < k) (hK : 0 ≤ K) (hδlo : 0 ≤ δlo) (hδhi : δhi < 1/10)
    (hκ : 0 < κ) (hν : 0 < ν) (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (activation : ∀ j, rate (n j) = unionRate (C^2) (q j))
    (lower : ∀ᶠ j in l, k*(n j:ℝ)^(1/2+δlo:ℝ) ≤ z j)
    (upper : ∀ᶠ j in l, (z j:ℝ) ≤ K*(n j:ℝ)^(1/2+δhi:ℝ))
    (overlap : ∀ᶠ j in l, M j ≤ 4*(n j:ℝ)^(3/2:ℝ)) :
    let p := fun j => rate (n j)
    let u := fun j => unionRate (z j) (p j)
    let H := fun j => κ*u j*(n j:ℝ)^2
    let r := fun j => q j/p j
    let h := fun j => unionRate (z j) (q j)/u j
    ∀ᶠ j in l, 0 < H j ∧
      eta ν*r j + |r j-h j| + 2*M j/H j ≤ ν*h j ∧
      6*(C:ℝ)^2*(n j:ℝ)*(Real.log 4+1) ≤ (eta ν)^2*(r j*H j) := by
  let p := fun j => rate (n j)
  let u := fun j => unionRate (z j) (p j)
  let H := fun j => κ*u j*(n j:ℝ)^2
  obtain ⟨rhs, unions, _, tiny, small⟩ := SteinerConditionalRate.along_window n z q grow hC hk hK hδlo hδhi
    hq hq1 activation lower upper
  have pos : ∀ᶠ j in l, 0 < H j := by
    filter_upwards [grow.eventually_ge_atTop 2, lower] with j hj hz
    have n1 : (1:ℝ) < n j := by exact_mod_cast (show 1<n j by omega)
    have np : 0 < (n j:ℝ) := zero_lt_one.trans n1
    have zp : 0 < z j := by exact_mod_cast (mul_pos hk (Real.rpow_pos_of_pos np _)).trans_le hz
    have pp : 0 < p j := div_pos (Real.log_pos n1) np
    have pu : p j ≤ u j := SteinerConditionalRate.single_le_union (z j) zp (rate_mem (n j)).1 (rate_mem (n j)).2
    exact mul_pos (mul_pos hκ (pp.trans_le pu)) (pow_pos np 2)
  have scale {f : S → ℝ} (t : Tendsto (fun j => f j/(u j*(n j:ℝ)^2)) l (𝓝 0)) :
      Tendsto (fun j => f j/H j) l (𝓝 0) := by
    have divided := t.div_const κ
    simpa only [zero_div, div_div, H, mul_comm _ κ, mul_assoc] using divided
  apply eventual_thresholds n H _ _ M (r₀ := 1/(C:ℝ)^2) (by positivity) (by exact_mod_cast hC)
      hν pos rhs unions _ _ overlap
  · exact scale tiny
  · exact scale small

/-- The common-exponent specialization of the window bound. -/
theorem along {S : Type*} {l : Filter S} (n z : S → ℕ) (q M : S → ℝ)
    (grow : Tendsto n l atTop) {C : ℕ} (hC : 0 < C)
    {k K δ κ ν : ℝ} (hk : 0 < k) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hδ1 : δ < 1/10)
    (hκ : 0 < κ) (hν : 0 < ν) (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (activation : ∀ j, rate (n j) = unionRate (C^2) (q j))
    (lower : ∀ᶠ j in l, k*(n j:ℝ)^(1/2+δ:ℝ) ≤ z j)
    (upper : ∀ᶠ j in l, (z j:ℝ) ≤ K*(n j:ℝ)^(1/2+δ:ℝ))
    (overlap : ∀ᶠ j in l, M j ≤ 4*(n j:ℝ)^(3/2:ℝ)) :
    let p := fun j => rate (n j)
    let u := fun j => unionRate (z j) (p j)
    let H := fun j => κ*u j*(n j:ℝ)^2
    let r := fun j => q j/p j
    let h := fun j => unionRate (z j) (q j)/u j
    ∀ᶠ j in l, 0 < H j ∧
      eta ν*r j + |r j-h j| + 2*M j/H j ≤ ν*h j ∧
      6*(C:ℝ)^2*(n j:ℝ)*(Real.log 4+1) ≤ (eta ν)^2*(r j*H j) :=
  along_window n z q M grow hC hk hK hδ hδ1 hκ hν hq hq1 activation lower upper overlap

end SteinerConditionalThreshold
